#!/usr/bin/env python3
"""Independent replay of the PORS+FP q_s = 2^16 strict-gas certificate.

Does not import generate.py.  Re-implements the Lean model of FloorStudy/Prior.lean
(see PROOF.md for the line map), re-derives every rejection reason, checks that the
interval tree covers every level's whole natural domain up to infinity, re-verifies
every surviving point as an admissible tuple with exact feasibility evidence, checks
recorded hashes/counts, and finally runs tamper tests that must be rejected.

Exit 0 iff everything holds.  Standard library only.  Assertions are explicit
(`fail`), so `python3 -O` does not disable them.
"""
import copy
import hashlib
import json
import sys
from fractions import Fraction
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
DATA = HERE / 'data' / 'q16.json'
MANIFEST = HERE / 'data' / 'manifest.json'
PRIOR_SHA = '029f285a94d25602a04e10039d40add292cfb5b36197faa4cf70bcd06a27a9b1'

PL, Q, GCUT, CAP, HCAP = 16, 1 << 16, 127520, 10_000_000, 450
TWO128 = 1 << 128
BMAX = (GCUT - 1) // 40          # 40 B <= G < GCUT
FIXB = 512


class Fail(Exception):
    pass


def fail(msg):
    raise Fail(msg)


# ------------------------------------------------------------------ Lean model
def egas(H):                     # FloorStudy.execGas / roundHalfEvenMilli
    q, r = divmod(36117580 + 194204 * H, 1000)
    return q + (1 if r > 500 or (r == 500 and q & 1) else 0)


def G(B, H):                     # FloorStudy.trackGas
    return max(16 * B + egas(H), 40 * B)


def bstart(k, a):                # (k-1)*a-22 in ℕ
    v = (k - 1) * a - 22
    return v if v > 0 else 0


def nbytes(d, u, k, m, l):       # PorsRadix.bytes
    return 32 + 16 * (k + m) + d * ((l + u) * 16 + 4)


def nver(d, u, k, m, w, l, s):   # PorsRadix.verifier ((w-1)l - s truncated; s <= (w-1)l here)
    return 1 + k + m + d * ((w - 1) * l - s + 2) + d * u


def card(w, l, s):               # Fintype.card (layer w l s), stars and bars with exclusion
    top = (w - 1) * l
    if s < 0 or s > top:
        return 0
    if s > top - s:              # symmetry x -> w-1-x
        s = top - s
    tot, j, sign = 0, 0, 1
    while j <= l and j * w <= s:
        tot += sign * comb(l, j) * comb(s - j * w + l - 1, l - 1)
        j += 1
        sign = -sign
    return tot


def att(w, l, s):                # PorsRadix.attempts
    c = card(w, l, s)
    return (w ** l + c - 1) // c


def least_full_radix(l):
    w = max(2, int(round(2 ** (128 / l))) - 2)
    while w > 2 and (w - 1) ** l >= TWO128:
        w -= 1
    while w ** l < TWO128:
        w += 1
    return w


# Octopus tree of PorsModel.tree / grow, as nested tuples ('F',h) | ('J',L,R)
def grow(a, n, e):
    if n == 0:
        return ('F', a + (0 if e == 0 else 1))
    if e == 0:
        return ('F', a + n)
    if e >= 1 << n:
        return ('F', a + n + 1)
    half = 1 << (n - 1)
    return ('J', grow(a, n - 1, min(e, half)), grow(a, n - 1, max(e - half, 0)))  # ℕ subtraction


def octotree(k, a):
    return grow(a, k.bit_length() - 1, k - (1 << (k.bit_length() - 1)))


_cdf = {}


def cdf(k, a, M):
    """list c -> count(tree k a, k, c), c = 0..M.  Bivariate Kronecker packing of
    the generating polynomial of `choices`: leaf = x, fork = y L + y R + L R."""
    key = (k, a)
    if key in _cdf and len(_cdf[key]) > M:
        return _cdf[key][:M + 1]
    SW = comb(k << a, k).bit_length() + 4
    YS = 2 * (M + 1)                       # y slots per x slot (room for products)
    XW = YS * SW                           # bits per x slot
    ymask_one = sum(((1 << SW) - 1) << (SW * c) for c in range(M + 1))
    keep = sum(ymask_one << (XW * j) for j in range(k + 1))
    memo = {}

    def poly(T):
        if T in memo:
            return memo[T]
        if T[0] == 'F':
            if T[1] == 0:
                P = 1 << XW                      # x^1 y^0
            else:
                S = poly(('F', T[1] - 1))
                P = ((S << (SW + 1)) + S * S) & keep
        else:
            L, R = poly(T[1]), poly(T[2])
            P = (((L + R) << SW) + L * R) & keep
        memo[T] = P
        return P

    P = poly(octotree(k, a)) >> (XW * k)
    out, acc = [], 0
    for c in range(M + 1):
        acc += (P >> (SW * c)) & ((1 << SW) - 1)
        out.append(acc)
    _cdf[key] = out
    return out


def ocost(k, a, m):              # PorsModel.cost
    c = cdf(k, a, m)[m]
    if c <= 0:
        fail(f'cost undefined at {(k, a, m)}')
    return (comb(k << a, k) + c - 1) // c


def th(l):
    return 30 + 6 * ((28 + 16 * l + 31) // 32)


def accepts(d, u, k, a, w, l, s, m):      # PorsModel.accepts
    c = cdf(k, a, m)[m]
    if c == 0:
        return False
    tg = 42 * (d * ((1 << u) * (l * w + 2) - 1 + att(w, l, s))) + (th(l) - 42) * (d << u)
    return 100 * (tg + 42 * (3 * (k << a) - 1) + 96 * ocost(k, a, m)) < \
        111 * (tg + 42 * (k - 1) * (3 * (1 << a) - 1) + th(k - 1) + 96 * (1 << a))


def choice(d, u, k, a, w, l, s, m):       # PorsModel.choice, literally
    b = bstart(k, a)
    if not (b <= m <= b + 19 and cdf(k, a, b)[b] > 0):
        return False
    if not (accepts(d, u, k, a, w, l, s, m) or m == b + 19):
        return False
    return not any(accepts(d, u, k, a, w, l, s, j) for j in range(b, m))


def signer(d, u, k, a, w, l, s, m):       # porsSigning
    return d * ((1 << u) * (l * w + 2) - 1 + att(w, l, s)) + 3 * (k << a) - 1 + 2 * ocost(k, a, m)


# ----------------------------------------------------------- directed risk
_q1 = {}


def qlow(h):
    """x/2^512 <= (1-2^-h)^(2^16), by floor-rounded repeated squaring."""
    if h not in _q1:
        x = (1 << FIXB) - (1 << (FIXB - h))
        for _ in range(PL):
            x = x * x >> FIXB
        _q1[h] = x
    return _q1[h]


_rx = {}


def risk_exceeds_at(h, k, a, R):
    """lower bound with terms r = 1..R exceeds 2^-128 (expectation(16,h,k,a) > 2^-128)."""
    key = (h, k, a, R)
    if key not in _rx:
        if not (1 <= R <= Q):
            fail('bad R')
        A = 1 << a
        num = 0
        for r in range(1, R + 1):
            num = (num << h) + comb(Q, r) * comb(min(r, A) * k, k)
        # qlow/2^512 * num / (2^{hR} C(Ak,k)) > 2^-128
        _rx[key] = (qlow(h) * num) << 128 > comb(A * k, k) << (FIXB + h * R)
    return _rx[key]


def risk_upper(h, k, a, R):
    """exact rational >= expectation(16,h,k,a): exact head r <= R plus geometric tail."""
    A, Hh = 1 << a, 1 << h
    head = sum(comb(Q, r) * (Hh - 1) ** (Q - r) * comb(min(r, A) * k, k) for r in range(R + 1))
    rho = Fraction(Q, (R + 2) * (Hh - 1))
    if rho >= 1:
        fail('tail ratio not < 1')
    tail = Fraction(comb(Q, R + 1) * (Hh - 1) ** (Q - R - 1), Hh ** Q) / (1 - rho)
    return Fraction(head, comb(A * k, k) * Hh ** Q) + tail


# --------------------------------------------------------- derived bounds
def hcap(B):
    H = -1
    while H < HCAP and 16 * B + egas(H + 1) < GCUT:
        H += 1
    return H


def dmax(k, d, u, m, l):
    B = nbytes(d, u, k, m, l)
    if 40 * B >= GCUT:
        return -1
    v = hcap(B) - 1 - k - m - d * u
    return -1 if v < 0 else v // d - 2


def sign_lb(k, a, d, u, m, l, w, D):
    c = comb(D + l - 1, l - 1)
    return d * ((1 << u) * (l * w + 2) - 1 + max(w, (w ** l + c - 1) // c)) + 3 * (k << a) - 1 + 2 * ocost(k, a, m)


def lmin(d, u):
    L = CAP // (d << u) - 2
    for l in range(1, max(L, 0) + 1):
        if L // l >= 2 and (L // l) ** l >= TWO128:
            return l
    return None


# ------------------------------------------------------------- tree replay
LEVELS = ['k', 'a', 'd', 'u', 'm', 'l', 'w', 's']
DOMAIN_MIN = {'k': 1, 'a': 1, 'd': 1, 'u': 1, 'm': 0, 'l': 1, 'w': 2, 's': 0}


class Replay:
    def __init__(self, feasible):
        self.counts = {}
        self.feasible = {tuple(sorted(f['params'].items())): f for f in feasible}
        self.seen_feasible = set()

    def level(self, depth, ctx, nodes):
        var = LEVELS[depth]
        if not isinstance(nodes, list) or not nodes:
            fail(f'{var}: empty level at {ctx}')
        nxt = DOMAIN_MIN[var]
        for i, nd in enumerate(nodes):
            lo, hi, reason = nd[0], nd[1], nd[2]
            if lo != nxt:
                fail(f'{var}: gap/overlap at {ctx}: expected lo {nxt}, got {lo}')
            if hi is None:
                if i != len(nodes) - 1:
                    fail(f'{var}: infinite interval not last at {ctx}')
                nxt = None
            else:
                if hi < lo:
                    fail(f'{var}: empty interval at {ctx}')
                nxt = hi + 1
        if nxt is not None:
            fail(f'{var}: domain not covered to infinity at {ctx}')
        for nd in nodes:
            self.node(depth, ctx, nd)

    def node(self, depth, ctx, nd):
        var = LEVELS[depth]
        lo, hi, reason = nd[0], nd[1], nd[2]
        self.counts[reason] = self.counts.get(reason, 0) + 1
        c = dict(ctx)
        ok = getattr(self, 'r_' + var)(c, lo, hi, reason, nd)
        if ok == 'split':
            if hi != lo or len(nd) != 4:
                fail(f'split must be a single value with children: {var}={lo} {ctx}')
            c[var] = lo
            self.level(depth + 1, c, nd[3])
        elif ok is not True:
            fail(f'reason {reason} invalid for {var} in [{lo},{hi}] at {ctx}')

    # each r_<var> returns True (valid rejection), 'split', or False
    def r_k(self, c, lo, hi, R, nd):
        if R == 'split':
            return 'split'
        if R == 'B':
            return 32 + 16 * lo + 36 > BMAX
        return False

    def r_a(self, c, lo, hi, R, nd):
        k = c['k']
        if R == 'split':
            return 'split'
        if R == 'S':
            return 3 * (k << lo) + 1 + 490 > CAP
        if R == 'B':
            return 32 + 16 * (k + bstart(k, lo)) + 36 > BMAX
        if R == 'C':
            return hi is not None and all(cdf(k, a, bstart(k, a))[bstart(k, a)] == 0 for a in range(lo, hi + 1))
        return False

    def r_d(self, c, lo, hi, R, nd):
        k, a = c['k'], c['a']
        if R == 'split':
            return 'split'
        if R == 'B':
            return 32 + 16 * (k + bstart(k, a)) + 36 * lo > BMAX
        return False

    def r_u(self, c, lo, hi, R, nd):
        k, a, d = c['k'], c['a'], c['d']
        b = bstart(k, a)
        if R == 'split':
            return 'split'
        if R == 'R':
            return hi is not None and len(nd) == 4 and risk_exceeds_at(d * hi, k, a, nd[3])
        if R == 'B':
            return 32 + 16 * (k + b) + d * (16 * (1 + lo) + 4) > BMAX
        if R == 'S':
            return d * ((1 << lo) * 245) + 3 * (k << a) + 1 > CAP
        if R == 'U':
            lm = lmin(d, lo)
            if lm is None:
                return True
            Hm = 1 + k + b + 2 * d + d * lo
            return Hm > HCAP or G(nbytes(d, lo, k, b, lm), Hm) >= GCUT
        return False

    def r_m(self, c, lo, hi, R, nd):
        k, a, d, u = c['k'], c['a'], c['d'], c['u']
        b = bstart(k, a)
        if R == 'split':
            return 'split'
        if R == 'M':
            return (hi is not None and hi < b) or lo > b + 19
        if R == 'B':
            return 32 + 16 * (k + lo) + d * (16 * (1 + u) + 4) > BMAX
        return False

    def r_l(self, c, lo, hi, R, nd):
        k, a, d, u, m = c['k'], c['a'], c['d'], c['u'], c['m']
        if R == 'split':
            return 'split'
        if R == 'G':
            Hm = 1 + k + m + 2 * d + d * u
            return Hm > HCAP or G(nbytes(d, u, k, m, lo), Hm) >= GCUT
        if R == 'W':
            if hi is None:
                return False
            for l in range(lo, hi + 1):
                D = dmax(k, d, u, m, l)
                if D < 0:
                    continue        # no admissible s: H exceeds its cap (same as 'G' pointwise)
                if sign_lb(k, a, d, u, m, l, least_full_radix(l), D) <= CAP:
                    return False
            return True
        return False

    def r_w(self, c, lo, hi, R, nd):
        k, a, d, u, m, l = c['k'], c['a'], c['d'], c['u'], c['m'], c['l']
        if R == 'split':
            return 'split'
        if R == 'K':
            return hi is not None and hi ** l < TWO128
        if R == 'S':
            D = dmax(k, d, u, m, l)
            return D >= 0 and lo ** l >= TWO128 and sign_lb(k, a, d, u, m, l, lo, D) > CAP
        return False

    def r_s(self, c, lo, hi, R, nd):
        k, a, d, u, m, l, w = c['k'], c['a'], c['d'], c['u'], c['m'], c['l'], c['w']
        top = (w - 1) * l
        if R == 'E':
            return lo > top
        if R == 'G':
            return hi is not None and top - hi > dmax(k, d, u, m, l)
        if R == 'X':
            return hi is not None and hi <= top and \
                all(signer(d, u, k, a, w, l, s, m) > CAP for s in range(lo, hi + 1))
        if R == 'O':
            return hi is not None and hi <= top and \
                all(not choice(d, u, k, a, w, l, s, m) for s in range(lo, hi + 1))
        if R == 'F':
            if hi != lo:
                return False
            key = tuple(sorted(dict(p=PL, h=d * u, d=d, u=u, k=k, a=a, w=w, l=l, s=lo, m=m).items()))
            if key not in self.feasible:
                fail(f'survivor {dict(key)} is not listed with feasibility evidence')
            self.seen_feasible.add(key)
            return True
        return False


def verify_feasible(f):
    """Full PorsAdmissible check at p = 16 plus G < GCUT; returns nothing, fails loudly."""
    p = f['params']
    d, u, k, a, w, l, s, m = (p[x] for x in ('d', 'u', 'k', 'a', 'w', 'l', 's', 'm'))
    if p['p'] != PL or p['h'] != d * u or f['q_s'] != Q:
        fail('feasible: bad p/h/q_s')
    if not (d > 0 and u > 0 and k > 0 and a > 0 and w >= 2 and l > 0 and w ** l >= TWO128):
        fail('feasible: positivity/capacity')
    if card(w, l, s) <= 0 or card(w, l, s) != f['layer_card']:
        fail('feasible: layer')
    if not choice(d, u, k, a, w, l, s, m):
        fail('feasible: chooser')
    B, H, sg = nbytes(d, u, k, m, l), nver(d, u, k, m, w, l, s), signer(d, u, k, a, w, l, s, m)
    if (B, H, sg, G(B, H)) != (f['B'], f['H'], f['signing'], f['G']):
        fail('feasible: recorded B/H/signing/G mismatch')
    if not (sg <= CAP and H <= HCAP and G(B, H) < GCUT):
        fail('feasible: caps or cut')
    if risk_upper(d * u, k, a, f['risk_upper_terms']) * TWO128 > 1:
        fail('feasible: risk upper bound above 2^-128')


def replay(cert, manifest_bytes=None, data_bytes=None):
    if cert.get('schema') != 'pors-exclusion-q16/v1' or cert.get('order') != LEVELS:
        fail('schema/order')
    cst = cert['constants']
    if (cst['p'], cst['q_s'], cst['gcut'], cst['sign_cap'], cst['h_cap']) != (PL, Q, GCUT, CAP, HCAP):
        fail('constants')
    if manifest_bytes is not None:
        man = json.loads(manifest_bytes)
        if hashlib.sha256(data_bytes).hexdigest() != man['sha256'] or len(data_bytes) != man['bytes']:
            fail('certificate sha256/size differs from manifest')
        if man['reason_counts'] != cert['reason_counts'] or man['feasible_below_cut'] != len(cert['feasible_below_cut']):
            fail('manifest counts differ from certificate')
    rp = Replay(cert['feasible_below_cut'])
    rp.level(0, {}, cert['tree'])
    if dict(sorted(rp.counts.items())) != cert['reason_counts']:
        fail(f'recomputed reason counts {rp.counts} differ from recorded')
    if rp.seen_feasible != set(rp.feasible):
        fail('feasible list and F leaves differ')
    for f in cert['feasible_below_cut']:
        verify_feasible(f)
    return rp


def find(nodes, v):
    for nd in nodes:
        if nd[0] <= v and (nd[1] is None or v <= nd[1]):
            return nd
    fail('find')


def tamper_tests(cert, recomputed):
    """Each mutation must be rejected.  Deep mutations are replayed on the k=9 subtree."""
    results = []

    def expect_fail(name, fn):
        try:
            fn()
        except Fail as e:
            results.append((name, 'rejected', str(e)[:120]))
            return
        fail(f'tamper test {name!r} was NOT rejected')

    def sub_replay(c2):
        rp = Replay(c2['feasible_below_cut'])
        k9 = find(c2['tree'], 9)
        rp.level(1, {'k': 9}, k9[3])
        if rp.seen_feasible != set(rp.feasible):
            fail('feasible list and F leaves differ')

    sub_replay(cert)                              # control: the untouched subtree passes

    def path(c2, *vals):
        nodes = c2['tree']
        nd = None
        for v in vals:
            nd = find(nodes, v)
            nodes = nd[3] if len(nd) == 4 and nd[2] == 'split' else None
        return nd

    c2 = copy.deepcopy(cert)                      # 1 deleted root interval
    del c2['tree'][5]
    expect_fail('delete root interval k=6', lambda: Replay([]).level(0, {}, c2['tree']))

    c2 = copy.deepcopy(cert)                      # 2 deleted deep interval
    lv = path(c2, 9, 17, 1, 14, 117)[3]
    del lv[0]
    expect_fail('delete l-interval at (9,17,1,14,117)', lambda: sub_replay(c2))

    def first(nodes, depth, want, pred, trail=()):
        """first (trail, level list) at `want` depth inside the k=9 subtree with pred(level)."""
        if depth == want:
            return (trail, nodes) if pred(nodes) else None
        for nd in nodes:
            if nd[2] == 'split':
                r = first(nd[3], depth + 1, want, pred, trail + (nd[0],))
                if r:
                    return r
        return None

    c2 = copy.deepcopy(cert)                      # 3 altered risk boundary (shifted, still contiguous)
    un = path(c2, 9, 17, 1)[3]
    if un[0][2] != 'R':
        fail('expected a risk interval first at (9,17,1)')
    if un[1][2] != 'split' or un[1][0] != un[0][1] + 1:
        fail('expected a split right after the risk interval')
    un[0][1] += 1
    del un[1]
    expect_fail('risk interval u in [1,hc+1]', lambda: sub_replay(c2))

    c2 = copy.deepcopy(cert)                      # 4 risk evidence weakened (R = 1 term)
    path(c2, 9, 17, 1)[3][0][3] = 1
    expect_fail('risk term count set to 1', lambda: sub_replay(c2))

    c2 = copy.deepcopy(cert)                      # 5 w-signing tail moved down by one radix
    k9 = find(c2['tree'], 9)[3]
    _, wl = first(k9, 1, 6, lambda lv: lv[-1][2] == 'S' and lv[-2][2] == 'split')
    wl.pop(-2)
    wl[-1][0] -= 1
    expect_fail('w-tail moved down by one', lambda: sub_replay(c2))

    c2 = copy.deepcopy(cert)                      # 6 rejected point relabelled as a feasible survivor
    k9 = find(c2['tree'], 9)[3]
    single = lambda nd: nd[2] in ('O', 'X') and nd[0] == nd[1]
    _, sl = first(k9, 1, 7, lambda lv: any(single(nd) for nd in lv))
    nd = next(nd for nd in sl if single(nd))
    nd[2] = 'F'
    expect_fail('O/X leaf relabelled F', lambda: sub_replay(c2))

    c2 = copy.deepcopy(cert)                      # 7 exact-signing interval relabelled as chooser
    k9 = find(c2['tree'], 9)[3]
    r = first(k9, 1, 7, lambda lv: any(nd[2] == 'X' and nd[1] - nd[0] >= 3 for nd in lv))
    if r:
        nd = next(nd for nd in r[1] if nd[2] == 'X' and nd[1] - nd[0] >= 3)
        nd[2] = 'G'
        expect_fail('X interval relabelled G', lambda: sub_replay(c2))

    c2 = copy.deepcopy(cert)                      # 8 altered recorded count
    key = sorted(c2['reason_counts'])[0]
    c2['reason_counts'][key] += 1

    def count_check():
        if dict(sorted(recomputed.items())) != c2['reason_counts']:
            fail(f'recorded count of {key} differs from the recomputed count')
    expect_fail('altered reason count', count_check)

    data = DATA.read_bytes()                      # 9 altered byte vs manifest hash
    bad = data.replace(b'"gcut":127520', b'"gcut":127521')
    expect_fail('certificate bytes vs manifest sha256', lambda: replay(json.loads(bad), MANIFEST.read_bytes(), bad))
    return results


def source_checks():
    out = {}
    prior = ROOT / 'FloorStudy' / 'Prior.lean'
    if prior.is_file():
        txt = prior.read_bytes()
        if hashlib.sha256(txt).hexdigest() != PRIOR_SHA:
            fail('FloorStudy/Prior.lean sha256 differs from the credited copy')
        t = txt.decode()
        for frag in ['def bytes (d u k m l : ℕ) := 32 + 16*(k+m) + d*((l+u)*16+4)',
                     '1 + k + m + d*((w-1)*l-s+2) + d*u',
                     'd * (2^u*(l*w+2)-1 + attempts w l s) + (3*(k*2^a)-1) + 2*o',
                     '(w^l + Fintype.card (layer w l s) - 1) / Fintype.card (layer w l s)',
                     'def tree (k a : ℕ) := grow a k.log2 (k-2^k.log2)',
                     '(binom (k*2^a) k+c-1)/c',
                     'let b := (k-1)*a-22',
                     'def th (l : ℕ) := 30+6*((28+16*l+31)/32)',
                     '42*(d*(2^u*(l*w+2)-1+attempts w l s))+(th l-42)*(d*2^u)',
                     'average (2^p) (1/(2:ℚ)^h) (fun r ↦ ((min (r*k) t).choose k : ℚ)) / t.choose k']:
            if frag not in t:
                fail(f'Prior.lean no longer contains: {frag}')
        out['prior_lean'] = 'sha256 ok, 10 definition fragments found'
    else:
        out['prior_lean'] = 'absent (offline copy in vendor/PriorDefs.lean.txt)'
    # brute-force Octopus counts against the literal `choices` list on small trees
    def choices(T):
        if T[0] == 'F':
            if T[1] == 0:
                return [(1, 0)]
            S = choices(('F', T[1] - 1))
            return choices(('J', ('F', T[1] - 1), ('F', T[1] - 1)))
        Ls, Rs = choices(T[1]), choices(T[2])
        return [(x, y + 1) for x, y in Ls] + [(x, y + 1) for x, y in Rs] + \
            [(x1 + x2, y1 + y2) for x1, y1 in Ls for x2, y2 in Rs]
    for k in range(1, 6):
        for a in range(1, 3):
            ch = choices(octotree(k, a))
            for M in range(0, 12):
                brute = sum(1 for x, y in ch if x == k and y <= M)
                _cdf.pop((k, a), None)
                if cdf(k, a, M)[M] != brute:
                    fail(f'Kronecker count differs from literal choices at {(k, a, M)}')
            if sum(1 for x, y in ch if x == k) != comb(k << a, k):
                fail('choices total')
    _cdf.clear()
    out['octopus_bruteforce'] = 'k<=5, a<=2, M<=11 equal to literal choices; totals = C(k2^a,k)'
    for w, l in [(3, 5), (4, 4), (7, 3)]:
        for s in range(0, (w - 1) * l + 2):
            brute = sum(1 for x in range(w ** l) if sum((x // w ** i) % w for i in range(l)) == s)
            if card(w, l, s) != brute:
                fail('layer card')
    out['layer_card_bruteforce'] = 'ok'
    if G(3188, 208) != 127520 or G(3204, 316) != 148750 or G(2792, 449) != 167987:
        fail('gas calibration')
    if not (choice(1, 14, 9, 17, 5, 56, 160, 118) and not choice(1, 14, 9, 17, 5, 56, 160, 117)):
        fail('attainment witness chooser')
    _cdf.clear()
    out['witness_chooser'] = 'exact choice selects m=118 for (1,14,9,17,5,56,160)'
    out['gas_calibration'] = 'trackGas 3188/208=127520, 3204/316=148750, 2792/449=167987'
    return out


def main():
    data = DATA.read_bytes()
    man = MANIFEST.read_bytes()
    cert = json.loads(data)
    src = source_checks()
    rp = replay(cert, man, data)
    tt = tamper_tests(cert, rp.counts)
    fe = cert['feasible_below_cut']
    print(json.dumps(dict(sources=src, sha256=hashlib.sha256(data).hexdigest(),
                          reason_counts=dict(sorted(rp.counts.items())),
                          tamper_tests=[t[0] + ': ' + t[1] for t in tt]), indent=1))
    if fe:
        print('RESULT: the strict exclusion G < 127520 is FALSE in the Lean model; '
              f'{len(fe)} admissible PORS+FP tuples below the cut, all verified exactly:')
        for f in fe:
            print(' ', json.dumps(dict(params=f['params'], B=f['B'], H=f['H'], G=f['G'],
                                       signing=f['signing'], q_s=f['q_s']), sort_keys=True))
        print(f"least G among them: {fe[0]['G']}; the coverage is complete, so these are all "
              'PORS+FP points at q_s=2^16 with G < 127520.')
    else:
        print('RESULT: no PORS+FP admissible tuple at q_s=2^16 has G < 127520.')
    print('CHECK OK')


if __name__ == '__main__':
    try:
        main()
    except Fail as e:
        print('CHECK FAILED:', e)
        sys.exit(1)
