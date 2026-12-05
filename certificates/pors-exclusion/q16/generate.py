#!/usr/bin/env python3
"""Generator: PORS+FP strict gas exclusion certificate at q_s = 2^16.

Claim certified (see PROOF.md): no PorsAdmissible tuple (FloorStudy/Model.lean) at
p = 16 has trackGas(B, H) < GCUT = 127520.

Standard library only.  Deterministic.  Writes data/q16.json and data/manifest.json.

The certificate is a tree of covering intervals over the variable order
k, a, d, u, m, l, w, s.  Every level covers its whole natural domain (k,a,d,u,l >= 1,
w >= 2, m,s >= 0) up to infinity; each interval is [lo, hi] (hi = null means
infinity) with a rejection reason, or the reason "split" with children for the
next variable.  Reason semantics are fixed in PROOF.md and replayed by check.py.

Credit: the reduction follows the pinned prior integer search of Hrishikesh
Huilgolkar (hrishikeshio/post-quantum-signatures@7022c7f9, certificates/
all-radix-gas/pors/min_gas.py, vendored in vendor/), re-derived for the Lean
model of FloorStudy/Prior.lean (exact Octopus tree `PorsModel.tree`, truncated
natural subtraction in the chooser start, clipped expectation).
"""
import argparse
import hashlib
import json
import sys
from functools import lru_cache
from math import comb
from pathlib import Path

P_LOG = 16
Q = 1 << P_LOG
GCUT = 127520            # strict: exclude G < GCUT
SIGN_CAP = 10_000_000
H_CAP = 450
CAP_BITS = 128
FIX = 512                # fixed-point bits for the directed (1-p)^q lower bound
RISK_UPPER_TERMS = 160   # head length of the exact risk upper bound for feasible points
RISK_TERMS = 2000        # maximal number of binomial terms tried by the risk lower bound

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------- model (Lean)
def exec_gas(H):
    """FloorStudy.execGas: round_half_even((36117580 + 194204 H)/1000)."""
    n = 36117580 + 194204 * H
    q, r = divmod(n, 1000)
    if r < 500:
        return q
    if r > 500:
        return q + 1
    return q if q % 2 == 0 else q + 1


def track_gas(B, H):
    return max(16 * B + exec_gas(H), 40 * B)


def chooser_start(k, a):
    """b = (k-1)*a - 22 with Lean natural (truncated) subtraction."""
    return max((k - 1) * a - 22, 0)


def pors_bytes(d, u, k, m, l):
    return 32 + 16 * (k + m) + d * ((l + u) * 16 + 4)


def pors_verifier(d, u, k, m, w, l, s):
    return 1 + k + m + d * ((w - 1) * l - s + 2) + d * u


def wmin(l):
    """least w >= 2 with w^l >= 2^128."""
    lo, hi = 1, 2
    while hi ** l < (1 << CAP_BITS):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** l >= (1 << CAP_BITS):
            hi = mid
        else:
            lo = mid
    return max(hi, 2)


def layer_card(w, l, s):
    """#{x in [0,w)^l : sum x = s} by inclusion-exclusion."""
    if s < 0 or s > (w - 1) * l:
        return 0
    return sum((-1) ** j * comb(l, j) * comb(s - j * w + l - 1, l - 1)
               for j in range(min(l, s // w) + 1))


def attempts(w, l, s):
    c = layer_card(w, l, s)
    return (w ** l + c - 1) // c


# Octopus shape of PorsModel.tree and its subset generating polynomial.
# Shapes: ('full', h) or ('fork', L, R).
def grow(a, n, e):
    if n == 0:
        return ('full', a) if e == 0 else ('full', a + 1)
    n1 = n - 1
    if e == 0:
        return ('full', a + n)
    if (1 << n) <= e:
        return ('full', a + n + 1)
    return ('fork', grow(a, n1, min(e, 1 << n1)), grow(a, n1, max(e - (1 << n1), 0)))  # ℕ subtraction


def tree(k, a):
    lg = k.bit_length() - 1  # Nat.log2 for k >= 1
    return grow(a, lg, k - (1 << lg))


def shape_leaves(T):
    return (1 << T[1]) if T[0] == 'full' else shape_leaves(T[1]) + shape_leaves(T[2])


class Poly:
    """Generating polynomial sum over `choices T` of x^j y^c, truncated to j<=K, c<=M.
    Coefficients for fixed j are packed into one integer, slot width SW (Kronecker)."""

    def __init__(self, K, M, SW):
        self.K, self.M, self.SW = K, M, SW
        self.mask = (1 << (SW * (M + 1))) - 1
        self.memo = {}

    def leaf(self):
        return {1: 1}

    def fork(self, L, R):
        out = {}
        SW, mask, K = self.SW, self.mask, self.K
        for j, v in L.items():                       # y * L
            out[j] = out.get(j, 0) + ((v << SW) & mask)
        for j, v in R.items():                       # y * R
            out[j] = out.get(j, 0) + ((v << SW) & mask)
        for j1, v1 in L.items():                     # L * R
            for j2, v2 in R.items():
                if j1 + j2 <= K:
                    out[j1 + j2] = out.get(j1 + j2, 0) + ((v1 * v2) & mask)
        return {j: v & mask for j, v in out.items() if v}

    def of(self, T):
        if T in self.memo:
            return self.memo[T]
        if T[0] == 'full':
            h = T[1]
            P = self.leaf() if h == 0 else self.fork(self.of(('full', h - 1)), self.of(('full', h - 1)))
        else:
            P = self.fork(self.of(T[1]), self.of(T[2]))
        self.memo[T] = P
        return P


@lru_cache(maxsize=None)
def counts(k, a, M):
    """[count(tree k a, k, c) cumulative for c = 0..M] (PorsCdf.count)."""
    t = k << a
    SW = comb(t, k).bit_length() + 2
    P = Poly(k, M, SW).of(tree(k, a)).get(k, 0)
    out, acc, msk = [], 0, (1 << SW) - 1
    for c in range(M + 1):
        acc += (P >> (SW * c)) & msk
        out.append(acc)
    return out


def octo_cost(k, a, m):
    """PorsModel.cost = ceil(C(k 2^a, k) / count(T,k,m)); None if count = 0."""
    c = counts(k, a, m)[m]
    if c == 0:
        return None
    return (comb(k << a, k) + c - 1) // c


# ------------------------------------------------------- directed risk bound
@lru_cache(maxsize=None)
def one_minus_p_pow_q_low(h):
    """integer x with x / 2^FIX <= (1 - 2^-h)^(2^16)."""
    x = (1 << FIX) - (1 << (FIX - h)) if h <= FIX else (1 << FIX) - 1
    for _ in range(P_LOG):
        x = (x * x) >> FIX
    return x


@lru_cache(maxsize=None)
def risk_exceeds(h, k, a):
    """Least R such that the truncated lower bound
        LB_R = (1-p)^q_low * sum_{r=1}^{R} C(q,r) p^r C(min(r,A)k,k)/C(Ak,k)
    proves expectation(16,h,k,a) > 2^-128, or 0 if none within the term budget."""
    A = 1 << a
    den_c = comb(A * k, k)
    x = one_minus_p_pow_q_low(h)
    N = 0
    budget = min(Q, 4 * (Q >> h) + 400, RISK_TERMS)
    for r in range(1, budget + 1):
        N = (N << h) + comb(Q, r) * comb(min(r, A) * k, k)
        if (x * N) << CAP_BITS > den_c << (FIX + h * r):
            return r
    return 0


@lru_cache(maxsize=None)
def hcert(k, a):
    """(h, R): a large h with certified exceedance (binary search), (0, 0) if none."""
    lo, hi = 0, 64
    if not risk_exceeds(8, k, a):
        return (0, 0)
    lo = 8
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if risk_exceeds(mid, k, a):
            lo = mid
        else:
            hi = mid
    return (lo, risk_exceeds(lo, k, a))


def th(l):
    return 30 + 6 * ((28 + 16 * l + 31) // 32)


def tree_gas(d, u, w, l, s):
    return 42 * (d * ((1 << u) * (l * w + 2) - 1 + attempts(w, l, s))) + (th(l) - 42) * (d << u)


def accepts(d, u, k, a, w, l, s, m):
    c = counts(k, a, m)[m]
    if c == 0:
        return False
    cost = (comb(k << a, k) + c - 1) // c
    G = tree_gas(d, u, w, l, s)
    return 100 * (G + 42 * (3 * (k << a) - 1) + 96 * cost) < \
        111 * (G + 42 * (k - 1) * (3 * (1 << a) - 1) + th(k - 1) + 96 * (1 << a))


def chosen_m(d, u, k, a, w, l, s):
    """the unique m with PorsModel.choice, or None."""
    b = chooser_start(k, a)
    if counts(k, a, b)[b] == 0:
        return None
    for m in range(b, b + 20):
        if accepts(d, u, k, a, w, l, s, m):
            return m
    return b + 19


def risk_upper(h, k, a, R):
    """exact rational upper bound (num, den) of expectation(16,h,k,a):
    head sum_{r<=R} mass(r) clip(r) exactly, plus tail <= mass(R+1)/(1-rho),
    rho = q p / ((R+2)(1-p)) bounding mass(r+1)/mass(r) for r >= R+1."""
    from fractions import Fraction
    A = 1 << a
    H = 1 << h
    den_c = comb(A * k, k)
    head = 0
    for r in range(0, R + 1):
        head += comb(Q, r) * (H - 1) ** (Q - r) * comb(min(r, A) * k, k)
    head = Fraction(head, den_c * H ** Q)
    mass_next = Fraction(comb(Q, R + 1) * (H - 1) ** (Q - R - 1), H ** Q)
    rho = Fraction(Q, (R + 2) * (H - 1))
    assert rho < 1
    return head + mass_next / (1 - rho)


def lmin_sign(d, u):
    """least l >= 1 for which some w >= 2 has w^l >= 2^128 and d 2^u (l w + 2) <= cap."""
    L = SIGN_CAP // (d << u) - 2
    l = 1
    while l <= max(L, 0):
        if (L // l) >= 2 and (L // l) ** l >= (1 << CAP_BITS):
            return l
        l += 1
    return None


def u_gas_rejects(k, a, d, u):
    b = chooser_start(k, a)
    lm = lmin_sign(d, u)
    if lm is None:
        return True
    B = pors_bytes(d, u, k, b, lm)
    Hmin = 1 + k + b + 2 * d + d * u
    return Hmin > H_CAP or track_gas(B, Hmin) >= GCUT


# --------------------------------------------------------------- bounds
def hcap_for(B):
    """largest H with H <= 450 and 16B + exec(H) < GCUT, or -1."""
    H = -1
    while H + 1 <= H_CAP and 16 * B + exec_gas(H + 1) < GCUT:
        H += 1
    return H


def dmax_for(k, a, d, u, m, l):
    B = pors_bytes(d, u, k, m, l)
    if 40 * B >= GCUT:
        return -1
    H = hcap_for(B)
    if H < 0:
        return -1
    v = H - 1 - k - m - d * u
    if v < 0:
        return -1
    return v // d - 2


def sign_lb(k, a, d, u, m, l, w, Dmax):
    cost = octo_cost(k, a, m)
    att = max(w, (w ** l + comb(Dmax + l - 1, l - 1) - 1) // comb(Dmax + l - 1, l - 1))
    return d * ((1 << u) * (l * w + 2) - 1 + att) + 3 * (k << a) - 1 + 2 * cost


B_MAX = (GCUT - 1) // 40


# --------------------------------------------------------------- generator
def gen(stats, survivors):
    def node(lo, hi, reason, kids=None):
        stats[reason] = stats.get(reason, 0) + 1
        return [lo, hi, reason] + ([kids] if kids is not None else [])

    root = []
    k = 1
    while 32 + 16 * k + 36 <= B_MAX:
        root.append(node(k, k, 'split', gen_a(k, node, survivors)))
        print('k', k, len(survivors), file=sys.stderr, flush=True)
        k += 1
    root.append(node(k, None, 'B'))
    return root


def gen_a(k, node, survivors):
    out = []
    a = 1
    while True:
        if 3 * (k << a) - 1 + 2 + 2 * 245 > SIGN_CAP:
            out.append(node(a, None, 'S'))
            return out
        b = chooser_start(k, a)
        if 32 + 16 * (k + b) + 36 > B_MAX:
            out.append(node(a, None, 'B'))
            return out
        if counts(k, a, b)[b] == 0:
            out.append(node(a, a, 'C'))
        else:
            out.append(node(a, a, 'split', gen_d(k, a, node, survivors)))
        a += 1


def gen_d(k, a, node, survivors):
    b = chooser_start(k, a)
    out = []
    d = 1
    while 32 + 16 * (k + b) + 36 * d <= B_MAX:
        out.append(node(d, d, 'split', gen_u(k, a, d, node, survivors)))
        d += 1
    out.append(node(d, None, 'B'))
    return out


def gen_u(k, a, d, node, survivors):
    b = chooser_start(k, a)
    out = []
    hc, _ = hcert(k, a)
    u = 1
    ur = hc // d
    while ur >= 1 and not risk_exceeds(d * ur, k, a):
        ur -= 1
    if ur >= 1:
        out.append(node(1, ur, 'R', risk_exceeds(d * ur, k, a)))
        u = ur + 1
    while True:
        if 32 + 16 * (k + b) + d * (16 * (1 + u) + 4) > B_MAX:
            out.append(node(u, None, 'B'))
            return out
        if d * ((1 << u) * 245 - 1 + 1) + 3 * (k << a) - 1 + 2 > SIGN_CAP:
            out.append(node(u, None, 'S'))
            return out
        if u_gas_rejects(k, a, d, u):
            out.append(node(u, None, 'U'))
            return out
        out.append(node(u, u, 'split', gen_m(k, a, d, u, node, survivors)))
        u += 1


def gen_m(k, a, d, u, node, survivors):
    b = chooser_start(k, a)
    out = []
    if b > 0:
        out.append(node(0, b - 1, 'M'))
    m = b
    while m <= b + 19:
        if 32 + 16 * (k + m) + d * (16 * (1 + u) + 4) > B_MAX:
            out.append(node(m, None, 'B'))
            return out
        out.append(node(m, m, 'split', gen_l(k, a, d, u, m, node, survivors)))
        m += 1
    out.append(node(b + 20, None, 'M'))
    return out


def l_glow_rejects(k, d, u, m, l):
    B = pors_bytes(d, u, k, m, l)
    Hmin = 1 + k + m + 2 * d + d * u
    return Hmin > H_CAP or track_gas(B, Hmin) >= GCUT


def l_whole_sign(k, a, d, u, m, l):
    Dm = dmax_for(k, a, d, u, m, l)
    W = wmin(l)
    return Dm >= 0 and sign_lb(k, a, d, u, m, l, W, Dm) > SIGN_CAP


def gen_l(k, a, d, u, m, node, survivors):
    out = []
    l = 1
    run = None
    while not l_glow_rejects(k, d, u, m, l):
        if l_whole_sign(k, a, d, u, m, l):
            run = l if run is None else run
        else:
            if run is not None:
                out.append(node(run, l - 1, 'W'))
                run = None
            out.append(node(l, l, 'split', gen_w(k, a, d, u, m, l, node, survivors)))
        l += 1
    if run is not None:
        out.append(node(run, l - 1, 'W'))
    out.append(node(l, None, 'G'))
    return out


def gen_w(k, a, d, u, m, l, node, survivors):
    out = []
    W = wmin(l)
    Dm = dmax_for(k, a, d, u, m, l)
    if W > 2:
        out.append(node(2, W - 1, 'K'))
    w = W
    while sign_lb(k, a, d, u, m, l, w, Dm) <= SIGN_CAP:
        out.append(node(w, w, 'split', gen_s(k, a, d, u, m, l, w, Dm, node, survivors)))
        w += 1
    out.append(node(w, None, 'S'))
    return out


def gen_s(k, a, d, u, m, l, w, Dm, node, survivors):
    out = []
    top = (w - 1) * l
    s0 = top - Dm            # smallest s with D <= Dmax
    if s0 > 0:
        out.append(node(0, s0 - 1, 'G'))
    lo = max(s0, 0)
    fixed = d * ((1 << u) * (l * w + 2) - 1) + 3 * (k << a) - 1 + 2 * octo_cost(k, a, m)
    run = None
    for s in range(lo, top + 1):
        if fixed + d * attempts(w, l, s) > SIGN_CAP:
            run = s if run is None else run
        else:
            if run is not None:
                out.append(node(run, s - 1, 'X'))
                run = None
            if chosen_m(d, u, k, a, w, l, s) != m:
                out.append(node(s, s, 'O'))
            else:
                survivors.append(dict(k=k, a=a, d=d, u=u, m=m, l=l, w=w, s=s))
                out.append(node(s, s, 'F'))
    if run is not None:
        out.append(node(run, top, 'X'))
    out.append(node(top + 1, None, 'E'))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--output-dir', type=Path, default=HERE / 'data')
    opts = ap.parse_args()
    stats, survivors = {}, []
    tree_ = gen(stats, survivors)
    feasible = []
    for sv in survivors:
        k, a, d, u, m, l, w, s = (sv[x] for x in ('k', 'a', 'd', 'u', 'm', 'l', 'w', 's'))
        B = pors_bytes(d, u, k, m, l)
        H = pors_verifier(d, u, k, m, w, l, s)
        cost = octo_cost(k, a, m)
        sign = d * ((1 << u) * (l * w + 2) - 1 + attempts(w, l, s)) + 3 * (k << a) - 1 + 2 * cost
        rb = risk_upper(d * u, k, a, RISK_UPPER_TERMS)
        feasible.append(dict(params=dict(p=P_LOG, h=d * u, d=d, u=u, k=k, a=a, w=w, l=l, s=s, m=m),
                             B=B, H=H, G=track_gas(B, H), signing=sign, q_s=Q,
                             layer_card=layer_card(w, l, s), attempts=attempts(w, l, s),
                             octopus_count=counts(k, a, m)[m], octopus_cost=cost,
                             chooser_start=chooser_start(k, a),
                             risk_upper_terms=RISK_UPPER_TERMS,
                             risk_upper_le_2pow_minus128=bool(rb * (1 << CAP_BITS) <= 1)))
    feasible.sort(key=lambda f: (f['G'], f['B'], f['H']))
    cert = dict(
        schema='pors-exclusion-q16/v1',
        claim='no PorsAdmissible tuple at p=16 has trackGas(B,H) < 127520',
        constants=dict(p=P_LOG, q_s=Q, gcut=GCUT, sign_cap=SIGN_CAP, h_cap=H_CAP,
                       capacity_bits=CAP_BITS, fixed_point_bits=FIX, risk_terms=RISK_TERMS),
        order=['k', 'a', 'd', 'u', 'm', 'l', 'w', 's'],
        node_format='[lo, hi|null, reason, children?]',
        reason_counts=dict(sorted(stats.items())),
        feasible_below_cut=feasible,
        tree=tree_,
    )
    opts.output_dir.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(cert, separators=(',', ':'), sort_keys=False) + '\n').encode()
    (opts.output_dir / 'q16.json').write_bytes(data)
    manifest = dict(file='q16.json', sha256=hashlib.sha256(data).hexdigest(), bytes=len(data),
                    reason_counts=cert['reason_counts'], feasible_below_cut=len(feasible),
                    min_feasible=feasible[0] if feasible else None)
    (opts.output_dir / 'manifest.json').write_text(json.dumps(manifest, indent=1, sort_keys=True) + '\n')
    print(json.dumps(manifest, sort_keys=True))


if __name__ == '__main__':
    main()
