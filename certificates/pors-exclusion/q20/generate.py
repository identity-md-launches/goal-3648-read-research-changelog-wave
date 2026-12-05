#!/usr/bin/env python3
"""Generator: PORS+FP strict exclusion certificate, q_s = 2^20, G < 147693.

Stdlib only, deterministic, exact integers.  It writes data/certificate.json
and data/MANIFEST.json (sha256 + counts).  `check.py` replays the certificate
with its own, separately written model code and never imports this file.

Model = FloorStudy/Model.lean `PorsAdmissible 20 d u k a w l s m` (via the
credited prior proof FloorStudy/Prior.lean by Hrishikesh Huilgolkar):
  bytes    B = 32 + 16(k+m) + d(16(l+u)+4)
  raw H      = 1 + k + m + d((w-1)l - s + 2) + d u
  signing    = d(2^u(lw+2) - 1 + attempts(w,l,s)) + 3k2^a - 1 + 2 cost(T,k,a,m)
  attempts   = ceil(w^l / N(w,l,s)),  N = #{x in [0,w)^l : sum x = s}
  cost       = ceil(C(k2^a,k) / count(T,k,m)),  T = PorsModel.tree k a
  chooser    = PorsModel.choice (b = (k-1)a -. 22, first accepting m in [b,b+19], else b+19)
  risk       = PorsOrder.expectation 20 (d u) k a  <= 2^-128
  G          = max(16B + round_half_even((36117580 + 194204 H)/1000), 40B)
"""
import argparse, hashlib, json, math, os, sys
from functools import lru_cache

P = 20
Q = 1 << P
GT = 147693            # exclude G < GT, i.e. G <= GT-1
GMAX = GT - 1
SIGN = 10_000_000
VER = 450
FULL = 1 << 128
LMIN = 7               # lemma short_length: l <= 6 impossible (see PROOF.md)
UMAX = 15              # lemma height: u >= 16 impossible
AMAX = 21              # lemma width: a >= 22 impossible
PREC = 768             # mantissa bits of directed pseudo-floats

def exec_gas(H):
    n = 36117580 + 194204 * H
    q, r = divmod(n, 1000)
    if r < 500: return q
    if r > 500: return q + 1
    return q if q % 2 == 0 else q + 1

def gas(B, H):
    return max(16 * B + exec_gas(H), 40 * B)

def bfun(k, a):
    return max(0, (k - 1) * a - 22)

def nbytes(d, u, k, m, l):
    return 32 + 16 * (k + m) + d * ((l + u) * 16 + 4)

def wmin(l):
    w = max(2, int(round(2 ** (128 / l))) - 2)
    while w ** l >= FULL and w > 2: w -= 1
    while w ** l < FULL: w += 1
    return w

def words(w, l, D):
    """N(w,l,D): words with deficit D = (w-1)l - s (inclusion-exclusion)."""
    if D < 0 or D > (w - 1) * l: return 0
    t = 0
    for j in range(0, min(l, D // w) + 1):
        t += (-1) ** j * math.comb(l, j) * math.comb(D - j * w + l - 1, l - 1)
    return t

# ---------------- Octopus tree (PorsModel.tree) ----------------
def grow(a, n, e):
    if n == 0:
        return ('full', a) if e == 0 else ('full', a + 1)
    if e == 0: return ('full', a + n)
    if (1 << n) <= e: return ('full', a + n + 1)
    return ('fork', grow(a, n - 1, min(e, 1 << (n - 1))), grow(a, n - 1, max(0, e - (1 << (n - 1)))))  # Lean nat subtraction

def tree(k, a):
    n = k.bit_length() - 1
    return grow(a, n, k - (1 << n))

def _fork_poly(L, R, K, M):
    # polys: dict j -> list over s (s<=M) ; counts nonempty subsets
    out = [[0] * (M + 1) for _ in range(K + 1)]
    for src in (L, R):
        for j in range(1, K + 1):
            row = src[j]
            o = out[j]
            for s in range(M):
                if row[s]: o[s + 1] += row[s]
    for j1 in range(1, K):
        r1 = L[j1]
        nz1 = [(s, v) for s, v in enumerate(r1) if v]
        if not nz1: continue
        for j2 in range(1, K - j1 + 1):
            r2 = R[j2]
            nz2 = [(s, v) for s, v in enumerate(r2) if v]
            if not nz2: continue
            o = out[j1 + j2]
            for s1, v1 in nz1:
                for s2, v2 in nz2:
                    if s1 + s2 <= M: o[s1 + s2] += v1 * v2
    return out

def subset_poly(T, K, M):
    memo = {}
    def go(t):
        key = t
        if key in memo: return memo[key]
        if t[0] == 'full':
            h = t[1]
            if h == 0:
                res = [[0] * (M + 1) for _ in range(K + 1)]
                res[1][0] = 1
            else:
                c = go(('full', h - 1))
                res = _fork_poly(c, c, K, M)
        else:
            res = _fork_poly(go(t[1]), go(t[2]), K, M)
        memo[key] = res
        return res
    return go(T)

def min_auth(T, K):
    """min Octopus auth size of a j-subset, j<=K (min-plus DP)."""
    INF = 10 ** 9
    memo = {}
    def go(t):
        if t in memo: return memo[t]
        if t[0] == 'full' and t[1] == 0:
            res = [INF] * (K + 1); res[1] = 0
        else:
            L, R = (go(('full', t[1] - 1)),) * 2 if t[0] == 'full' else (go(t[1]), go(t[2]))
            res = [INF] * (K + 1)
            for j in range(1, K + 1):
                res[j] = min(res[j], L[j] + 1, R[j] + 1)
            for j1 in range(1, K):
                if L[j1] >= INF: continue
                for j2 in range(1, K - j1 + 1):
                    if R[j2] < INF:
                        res[j1 + j2] = min(res[j1 + j2], L[j1] + R[j2])
        memo[t] = res
        return res
    return go(T)[K]

@lru_cache(maxsize=None)
def counts(k, a, M):
    poly = subset_poly(tree(k, a), k, M)[k]
    out, acc = [], 0
    for s in range(M + 1):
        acc += poly[s]; out.append(acc)
    return out  # out[m] = count(T,k,m)

def cost(k, a, m):
    c = counts(k, a, m)[m]
    n = math.comb(k << a, k)
    return (n + c - 1) // c

def th(l):
    return 30 + 6 * ((28 + 16 * l + 31) // 32)

def attempts(w, l, D):
    N = words(w, l, D)
    return (w ** l + N - 1) // N

def tgas(d, u, w, l, D):
    return 42 * (d * ((1 << u) * (l * w + 2) - 1 + attempts(w, l, D))) + (th(l) - 42) * (d << u)

def accepts(d, u, k, a, w, l, D, m):
    c = counts(k, a, m)[m]
    if c == 0: return False
    g = tgas(d, u, w, l, D)
    A = 1 << a
    return 100 * (g + 42 * (3 * (k * A) - 1) + 96 * cost(k, a, m)) < \
        111 * (g + 42 * (k - 1) * (3 * A - 1) + th(k - 1) + 96 * A)

def choose_m(d, u, k, a, w, l, D):
    b = bfun(k, a)
    if counts(k, a, b)[b] == 0: return None
    for j in range(b, b + 19):
        if accepts(d, u, k, a, w, l, D, j): return j
    return b + 19

# ---------------- directed pseudo-floats (value = M * 2^E) ----------------
def norm(M, E):
    n = M.bit_length() - PREC
    if n > 0: return (M >> n, E + n)
    return (M, E)

def pf_mul(x, y): return norm(x[0] * y[0], x[1] + y[1])

def pf_pow(x, e):
    r = (1, 0)
    while e:
        if e & 1: r = pf_mul(r, x)
        x = pf_mul(x, x); e >>= 1
    return r

def pf_divint(x, n):  # floor(x/n), lower bound
    return norm((x[0] << PREC) // n, x[1] - PREC)

def pf_add(x, y):
    if x[0] == 0: return y
    if y[0] == 0: return x
    if x[1] > y[1]: x, y = y, x
    return norm(x[0] + (y[0] << (y[1] - x[1])), x[1])

def pf_gt_pow2(x, e):  # x > 2^e ?
    M, E = x
    if M == 0: return False
    return M.bit_length() - 1 + E > e or (M.bit_length() - 1 + E == e and M & (M - 1) != 0)

def risk_lower(h, k, a, need=-128):
    """Directed lower bound of PorsOrder.expectation 20 h k a; returns True when
    it certifies expectation > 2^need."""
    A = 1 << a
    den = math.comb(A * k, k)
    mean = Q / 2 ** h
    r0 = max(1, int(mean - 40 * math.sqrt(mean) - 5))
    r1 = min(Q, int(mean + 40 * math.sqrt(mean) + 400))
    # mass(r0) = C(Q,r0) (2^h-1)^(Q-r0) / 2^(hQ)
    base = norm((1 << h) - 1, 0)
    m = pf_mul((math.comb(Q, r0), 0), pf_pow(base, Q - r0))
    m = (m[0], m[1] - h * Q)
    m = norm(*m)
    s = (0, 0)
    r = r0
    while True:
        t = min(r, A) * k
        clip = pf_divint((math.comb(t, k), 0), den)
        s = pf_add(s, pf_mul(m, clip))
        if pf_gt_pow2(s, need): return True
        if r >= r1: return False
        m = pf_divint(pf_mul(m, (Q - r, 0)), (r + 1) * ((1 << h) - 1))
        r += 1

def first_unc(k, a, hcap):
    """smallest h in [1,hcap+1] whose risk is NOT certified above 2^-128,
    assuming certified(h0-1)."""
    lo, hi = 0, hcap + 1   # certified(lo) treated True for lo=0
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if risk_lower(mid, k, a): lo = mid
        else: hi = mid
    return hi

def hmax_for(Bl, Hbase):
    """largest H with 16 Bl + exec(H) <= GMAX and H <= VER; -1 if none."""
    if 40 * Bl > GMAX: return -1
    lo = -1
    for H in range(Hbase, VER + 1):
        if 16 * Bl + exec_gas(H) <= GMAX: lo = H
        else: break
    return lo

def dmax_gas(d, u, k, b, l):
    Bl = nbytes(d, u, k, b, l)
    Hb = 1 + k + b + 2 * d + d * u
    Hm = hmax_for(Bl, Hb)
    if Hm < 0: return -1
    return (Hm - 1 - k - b - d * u) // d - 2

def generate():
    stats = dict(ka_pairs=0, ka_rejected={}, shapes=0, shape_rejected={}, lengths=0,
                 length_rejected={}, radices_explicit=0, radix_rejected={}, deficits=0,
                 deficit_rejected={}, exact_evaluated=0, counterexamples=0)
    def bump(dct, key, n=1): dct[key] = dct.get(key, 0) + n
    KMAX = (3692 - 32 - (16 * (LMIN + 1) + 4)) // 16  # k+b <= KMAX at d=u=1,l=7
    ka = []
    counterexamples = []
    for k in range(1, KMAX + 1):
        for a in range(1, AMAX + 1):
            stats['ka_pairs'] += 1
            A = 1 << a
            b = bfun(k, a)
            fixed = 3 * k * A - 1 + 2
            if nbytes(1, 1, k, b, LMIN) > 3692 or dmax_gas(1, 1, k, b, LMIN) < 0:
                ka.append([k, a, 'gas']); bump(stats['ka_rejected'], 'gas'); continue
            if fixed + 2 * 245 - 1 + 2 > SIGN:
                ka.append([k, a, 'sign']); bump(stats['ka_rejected'], 'sign'); continue
            if min_auth(tree(k, a), k) > b:
                ka.append([k, a, 'chooser']); bump(stats['ka_rejected'], 'chooser'); continue
            # largest reachable h = d u  (gas at l=7, any d,u)
            hreach = 0
            d = 1
            while dmax_gas(d, 1, k, b, LMIN) >= 0:
                u = 1
                while u <= UMAX and dmax_gas(d, u, k, b, LMIN) >= 0:
                    hreach = max(hreach, d * u); u += 1
                d += 1
            dcap = d - 1
            h0 = first_unc(k, a, hreach)
            if h0 > hreach:
                ka.append([k, a, 'risk', hreach]); bump(stats['ka_rejected'], 'risk'); continue
            drows = []
            for d in range(1, dcap + 1):
                urows = []
                for u in range(1, UMAX + 1):
                    stats['shapes'] += 1
                    if d * u < h0:
                        urows.append([u, 'risk']); bump(stats['shape_rejected'], 'risk'); continue
                    if dmax_gas(d, u, k, b, LMIN) < 0:
                        urows.append([u, 'gas']); bump(stats['shape_rejected'], 'gas'); continue
                    if fixed + d * ((1 << u) * 245 - 1 + 2) > SIGN:
                        urows.append([u, 'sign']); bump(stats['shape_rejected'], 'sign'); continue
                    lrows = []
                    l = LMIN
                    while True:
                        Dm = dmax_gas(d, u, k, b, l)
                        if Dm < 0:
                            lrows.append([l, None, 'gas_tail']); break
                        stats['lengths'] += 1
                        W = wmin(l)
                        C = math.comb(Dm + l - 1, l - 1)
                        def tail(w):
                            amax = (SIGN - fixed - d * ((1 << u) * (l * w + 2) - 1)) // d
                            return amax < w or w ** l > amax * C
                        if tail(W):
                            if lrows and lrows[-1][2] == 'tail' and lrows[-1][1] == l - 1:
                                lrows[-1][1] = l
                            else:
                                lrows.append([l, l, 'tail'])
                            bump(stats['length_rejected'], 'tail'); l += 1; continue
                        wrows = []
                        w = W
                        while not tail(w):
                            stats['radices_explicit'] += 1
                            amax = (SIGN - fixed - d * ((1 << u) * (l * w + 2) - 1)) // d
                            Dw = min(Dm, (w - 1) * l)
                            # largest Dx with composition rejection of [0,Dx]
                            Dx = -1
                            while Dx + 1 <= Dw and w ** l > amax * math.comb(Dx + 1 + l - 1, l - 1):
                                Dx += 1
                            drow = []
                            for D in range(Dx + 1, Dw + 1):
                                stats['deficits'] += 1
                                att = attempts(w, l, D)
                                if att > amax:
                                    drow.append([D, 'sign_exact']); bump(stats['deficit_rejected'], 'sign_exact'); continue
                                stats['exact_evaluated'] += 1
                                m = choose_m(d, u, k, a, w, l, D)
                                s = (w - 1) * l - D
                                if m is None:
                                    drow.append([D, 'exact', None]); bump(stats['deficit_rejected'], 'exact'); continue
                                B = nbytes(d, u, k, m, l)
                                H = 1 + k + m + d * (D + 2) + d * u
                                sg = d * ((1 << u) * (l * w + 2) - 1 + att) + 3 * k * A - 1 + 2 * cost(k, a, m)
                                G = gas(B, H)
                                if G < GT and sg <= SIGN and H <= VER:
                                    counterexamples.append(dict(d=d, u=u, h=d * u, k=k, a=a, w=w, l=l, s=s, m=m,
                                                               B=B, H=H, G=G, signing=sg, q_s=Q))
                                    stats['counterexamples'] += 1
                                drow.append([D, 'exact', m]); bump(stats['deficit_rejected'], 'exact')
                            wrows.append([w, Dx, Dw, drow])
                            w += 1
                        lrows.append([l, l, 'radix', w, wrows]); bump(stats['length_rejected'], 'radix')
                        l += 1
                    urows.append([u, 'lengths', lrows]); bump(stats['shape_rejected'], 'lengths')
                drows.append([d, urows])
            ka.append([k, a, 'split', h0, dcap, drows]); bump(stats['ka_rejected'], 'split')
    cert = dict(schema='pors-exclusion-q20/v1', log2_qs=P, q_s=Q, gas_threshold=GT,
                sign_cap=SIGN, raw_verifier_cap=VER, kmax=KMAX, amax=AMAX, umax=UMAX, lmin=LMIN,
                ka=ka, counterexamples=counterexamples)
    return cert, stats

def main():
    ap = argparse.ArgumentParser()
    here = os.path.dirname(os.path.abspath(__file__))
    ap.add_argument('--output-dir', default=os.path.join(here, 'data'))
    o = ap.parse_args()
    cert, stats = generate()
    os.makedirs(o.output_dir, exist_ok=True)
    body = (json.dumps(cert, separators=(',', ':'), sort_keys=True) + '\n').encode()
    with open(os.path.join(o.output_dir, 'certificate.json'), 'wb') as f: f.write(body)
    man = dict(certificate='certificate.json', sha256=hashlib.sha256(body).hexdigest(),
               bytes=len(body), counts=stats)
    with open(os.path.join(o.output_dir, 'MANIFEST.json'), 'w') as f:
        json.dump(man, f, indent=1, sort_keys=True); f.write('\n')
    print(json.dumps(man, indent=1, sort_keys=True))

if __name__ == '__main__':
    main()
