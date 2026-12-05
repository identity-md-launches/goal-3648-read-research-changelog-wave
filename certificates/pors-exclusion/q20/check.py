#!/usr/bin/env python3
"""Independent replay of the PORS+FP strict-exclusion certificate (q_s=2^20, G<147693).

Run from the repository root:  python3 -B certificates/pors-exclusion/q20/check.py
Stdlib only, offline.  It does NOT import generate.py: every model function below is
re-implemented (different algorithms where practical: digit-sum counts by polynomial
DP instead of inclusion-exclusion, Octopus counts by dictionary convolution, directed
risk bound by fixed-point arithmetic with an explicit exponent).

It verifies, in order:
  1. data/certificate.json bytes match data/MANIFEST.json sha256, and recomputed counts
     match the manifest counts;
  2. numeric side conditions of the unbounded-to-finite lemmas (PROOF.md section 2);
  3. complete, ordered coverage of every (k,a) pair, every d up to a gas-certified
     cutoff, every u in 1..15, every length l >= 7 up to a gas tail, every radix w >= 2
     (capacity gap / explicit radices / monotone tail) and every deficit D >= 0, with each
     interval's rejection reason re-evaluated;
  4. every exactly evaluated point (exact chooser m, B, H, G, signing) and that no
     feasible point with G < 147693 survives unless listed as a counterexample;
  5. positive control: the prior's attaining witness has G = 147693 exactly;
  6. tamper tests: deleting an interval, moving a boundary, or altering a count makes
     the replay fail.
Exit code 0 iff all pass.  Checks use explicit `raise`, so they stay active under -O.
"""
import copy, hashlib, json, math, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')

QLOG = 20
QS = 2 ** QLOG
G_EXCL = 147693
SIGN_CAP = 10 ** 7
H_CAP = 450
CAPACITY = 2 ** 128
L_LO = 7
U_HI = 15
A_HI = 21
BYTE_CAP = (G_EXCL - 1) // 40          # 3692: 40 B <= G <= 147692


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


# ---------------------------------------------------------------- model (independent)
def round_even_milli(n):
    q, r = n // 1000, n % 1000
    if 2 * r < 1000:
        return q
    if 2 * r > 1000:
        return q + 1
    return q + (q & 1)


def headline(B, H):
    return max(16 * B + round_even_milli(36117580 + 194204 * H), 40 * B)


def bmin(k, a):
    t = (k - 1) * a
    return t - 22 if t > 22 else 0


def sig_bytes(d, u, k, m, l):
    return 32 + 16 * (k + m) + d * (16 * (l + u) + 4)


def raw_h(d, u, k, m, D):
    return 1 + k + m + d * (D + 2) + d * u


def least_radix(l):
    lo, hi = 2, 2
    while hi ** l < CAPACITY:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if mid ** l >= CAPACITY:
            hi = mid
        else:
            lo = mid + 1
    return lo


_poly_cache = {}


def digit_counts(w, l):
    """coefficients of (1+x+...+x^(w-1))^l by repeated convolution (prefix sums)."""
    key = (w, l)
    if key in _poly_cache:
        return _poly_cache[key]
    c = [1]
    for _ in range(l):
        n = len(c) + w - 1
        pre = [0]
        for v in c:
            pre.append(pre[-1] + v)
        c = [pre[min(i, len(c) - 1) + 1] - pre[max(0, i - w + 1)] if i - w + 1 <= len(c) - 1 else 0
             for i in range(n)]
    _poly_cache[key] = c
    return c


def layer_card(w, l, D):
    c = digit_counts(w, l)
    return c[D] if 0 <= D < len(c) else 0     # symmetric: #sum=s equals #deficit=D


def attempts_exact(w, l, D):
    n = layer_card(w, l, D)
    return -(-(w ** l) // n)


def octo_tree(k, a):
    """PorsModel.tree k a = grow a (log2 k) (k - 2^log2 k); nat subtraction is truncated."""
    def grow(n, e):
        if n == 0:
            return ('F', a) if e == 0 else ('F', a + 1)
        if e == 0:
            return ('F', a + n)
        if 2 ** n <= e:
            return ('F', a + n + 1)
        half = 2 ** (n - 1)
        return ('N', grow(n - 1, min(e, half)), grow(n - 1, e - half if e > half else 0))
    lg = k.bit_length() - 1
    return grow(lg, k - 2 ** lg)


def octo_dist(T, K, M):
    """dict (j,s)->#nonempty leaf subsets with j<=K leaves and Octopus auth size s<=M."""
    memo = {}

    def kids(t):
        if t[0] == 'F':
            return ('F', t[1] - 1), ('F', t[1] - 1)
        return t[1], t[2]

    def f(t):
        if t in memo:
            return memo[t]
        if t == ('F', 0):
            res = {(1, 0): 1}
        else:
            L, R = (f(x) for x in kids(t))
            res = {}
            for (j, s), v in list(L.items()) + list(R.items()):
                if s + 1 <= M:
                    res[(j, s + 1)] = res.get((j, s + 1), 0) + v
            for (j1, s1), v1 in L.items():
                for (j2, s2), v2 in R.items():
                    if j1 + j2 <= K and s1 + s2 <= M:
                        res[(j1 + j2, s1 + s2)] = res.get((j1 + j2, s1 + s2), 0) + v1 * v2
        memo[t] = res
        return res
    return f(T)


def leaves(T):
    return 2 ** T[1] if T[0] == 'F' else leaves(T[1]) + leaves(T[2])


_cnt = {}


def octo_count(k, a, M):
    key = (k, a)
    if key not in _cnt or _cnt[key][0] < M:
        dist = octo_dist(octo_tree(k, a), k, M)
        row = [0] * (M + 1)
        for (j, s), v in dist.items():
            if j == k:
                row[s] += v
        for i in range(1, M + 1):
            row[i] += row[i - 1]
        _cnt[key] = (M, row)
    return _cnt[key][1][M]


_minauth = {}


def min_auth_k(k, a):
    """least M with count(T,k,M) > 0, found by growing M (independent of a min-plus DP)."""
    if (k, a) not in _minauth:
        M = 0
        while octo_count(k, a, M) == 0:
            M += 1
        _minauth[(k, a)] = M
    return _minauth[(k, a)]


def octo_cost(k, a, m):
    c = octo_count(k, a, m)
    n = math.comb(k * 2 ** a, k)
    return (n + c - 1) // c


def thash(l):
    return 30 + 6 * ((16 * l + 59) // 32)


def accepts(d, u, k, a, w, l, D, m):
    if octo_count(k, a, m) == 0:
        return False
    A = 2 ** a
    g = 42 * (d * (2 ** u * (l * w + 2) - 1 + attempts_exact(w, l, D))) + (thash(l) - 42) * (d * 2 ** u)
    lhs = 100 * (g + 42 * (3 * k * A - 1) + 96 * octo_cost(k, a, m))
    rhs = 111 * (g + 42 * (k - 1) * (3 * A - 1) + thash(k - 1) + 96 * A)
    return lhs < rhs


def chooser(d, u, k, a, w, l, D):
    b = bmin(k, a)
    if octo_count(k, a, b) == 0:
        return None
    m = b
    while m < b + 19 and not accepts(d, u, k, a, w, l, D, m):
        m += 1
    return m


# ------------------------------------------------ directed lower bound on PORS risk
FX = 900   # fixed-point fraction bits; values are (mantissa, exp2) with floor rounding


def _trim(m, e):
    extra = m.bit_length() - FX
    return (m >> extra, e + extra) if extra > 0 else (m, e)


def _times(x, y):
    return _trim(x[0] * y[0], x[1] + y[1])


def _over(x, n):
    return _trim((x[0] << FX) // n, x[1] - FX)


def _plus(x, y):
    if x[0] == 0:
        return y
    lo, hi = (x, y) if x[1] <= y[1] else (y, x)
    return _trim(lo[0] + (hi[0] << (hi[1] - lo[1])), lo[1])


def _power(x, n):
    acc = (1, 0)
    sq = x
    while n:
        if n & 1:
            acc = _times(acc, sq)
        n >>= 1
        if n:
            sq = _times(sq, sq)
    return acc


def _above(x, e):
    """x > 2^e strictly"""
    if x[0] == 0:
        return False
    top = x[0].bit_length() - 1 + x[1]
    return top > e or (top == e and (x[0] & (x[0] - 1)) != 0)


_risk_memo = {}


def risk_exceeds(h, k, a):
    """True only if PorsOrder.expectation 20 h k a > 2^-128 is certified:
    sum over a window r0..r1 of floor-rounded mass(r) * clip(r) (all terms >= 0)."""
    key = (h, k, a)
    if key in _risk_memo:
        return _risk_memo[key]
    A = 2 ** a
    den = math.comb(k * A, k)
    mu = QS / 2 ** h
    r0 = max(1, int(mu - 40 * math.sqrt(mu) - 5))
    r1 = min(QS, int(mu + 40 * math.sqrt(mu) + 400))
    odds = 2 ** h - 1
    mass = _times((math.comb(QS, r0), 0), _power((odds, 0), QS - r0))
    mass = _trim(mass[0], mass[1] - h * QS)
    tot = (0, 0)
    ok = False
    r = r0
    while True:
        tot = _plus(tot, _times(mass, _over((math.comb(min(r, A) * k, k), 0), den)))
        if _above(tot, -128):
            ok = True
            break
        if r >= r1:
            break
        mass = _over(_times(mass, (QS - r, 0)), (r + 1) * odds)
        r += 1
    _risk_memo[key] = ok
    return ok


# --------------------------------------------------------------- reason predicates
def h_window(Bl, Hl):
    """largest H >= Hl with 16 Bl + exec(H) <= G_EXCL-1 and H <= 450, else -1."""
    if 40 * Bl >= G_EXCL or Hl > H_CAP or 16 * Bl + round_even_milli(36117580 + 194204 * Hl) >= G_EXCL:
        return -1
    H = Hl
    while H + 1 <= H_CAP and 16 * Bl + round_even_milli(36117580 + 194204 * (H + 1)) < G_EXCL:
        H += 1
    return H


def deficit_cap(d, u, k, b, l):
    """largest deficit D allowed by bytes/gas/H-cap with m>=b; negative = none."""
    Hm = h_window(sig_bytes(d, u, k, b, l), raw_h(d, u, k, b, 0))
    if Hm < 0:
        return -1
    return (Hm - 1 - k - b - d * u) // d - 2


def fixed_sign(k, a):
    return 3 * k * 2 ** a - 1 + 2          # + 2*cost with cost >= 1


def att_room(d, u, k, a, l, w):
    return (SIGN_CAP - fixed_sign(k, a) - d * (2 ** u * (l * w + 2) - 1)) // d


def radix_tail(d, u, k, a, l, w, Dm):
    room = att_room(d, u, k, a, l, w)
    return room < w or w ** l > room * math.comb(Dm + l - 1, l - 1)


def reach_h(k, a):
    """largest d*u with any l>=7 passing the gas/bytes bound (monotone in d,u,l)."""
    b = bmin(k, a)
    best, d = 0, 1
    while deficit_cap(d, 1, k, b, L_LO) >= 0:
        for u in range(1, U_HI + 1):
            if deficit_cap(d, u, k, b, L_LO) >= 0:
                best = max(best, d * u)
        d += 1
    return best


# ---------------------------------------------------------------- verification
def lemma_checks():
    # short_length: l<=6 impossible, since l*w <= signing <= 1e7 forces w <= 1e7//l.
    for l in range(1, L_LO):
        need((SIGN_CAP // l) ** l < CAPACITY, 'short length lemma at l=%d' % l)
    # capacity chain (Prior.lean capacity_chain): l*w >= 243 when w^l >= 2^128, w >= 2.
    need(min(l * least_radix(l) for l in range(1, 129)) >= 243, 'capacity chain')
    # height: u >= 16 impossible: d(2^u(lw+2)-1+w)+3k2^a-1+2 with lw>=243, w>=2.
    need(2 ** 16 * 245 - 1 + 2 + 3 * 2 - 1 + 2 > SIGN_CAP, 'height lemma')
    # width: a >= 22 impossible: 3k2^a - 1 > 1e7 for k>=1.
    need(3 * 2 ** (A_HI + 1) - 1 > SIGN_CAP, 'width lemma')


def verify(cert, manifest, raw):
    need(hashlib.sha256(raw).hexdigest() == manifest['sha256'], 'certificate sha256 mismatch')
    need(cert.get('schema') == 'pors-exclusion-q20/v1', 'schema')
    need((cert['log2_qs'], cert['q_s'], cert['gas_threshold'], cert['sign_cap'],
          cert['raw_verifier_cap'], cert['amax'], cert['umax'], cert['lmin']) ==
         (QLOG, QS, G_EXCL, SIGN_CAP, H_CAP, A_HI, U_HI, L_LO), 'domain constants')
    kmax = cert['kmax']
    need(sig_bytes(1, 1, kmax + 1, 0, L_LO) > BYTE_CAP, 'k tail: k=kmax+1 must exceed the byte cap')
    st = dict(ka_pairs=0, ka_rejected={}, shapes=0, shape_rejected={}, lengths=0,
              length_rejected={}, radices_explicit=0, radix_rejected={}, deficits=0,
              deficit_rejected={}, exact_evaluated=0, counterexamples=0)

    def inc(dct, key):
        dct[key] = dct.get(key, 0) + 1
    found = []
    rows = cert['ka']
    expect = [(k, a) for k in range(1, kmax + 1) for a in range(1, A_HI + 1)]
    need(len(rows) == len(expect), 'number of (k,a) rows %d != %d' % (len(rows), len(expect)))
    for row, (k, a) in zip(rows, expect):
        need((row[0], row[1]) == (k, a), 'row order/coverage at (%d,%d)' % (k, a))
        st['ka_pairs'] += 1
        reason = row[2]
        b = bmin(k, a)
        inc(st['ka_rejected'], reason)
        if reason == 'gas':
            need(deficit_cap(1, 1, k, b, L_LO) < 0, 'ka gas (%d,%d)' % (k, a))
            continue
        if reason == 'sign':
            need(fixed_sign(k, a) + 2 * 245 - 1 + 2 > SIGN_CAP, 'ka sign (%d,%d)' % (k, a))
            continue
        if reason == 'chooser':
            need(min_auth_k(k, a) > b, 'ka chooser (%d,%d)' % (k, a))
            continue
        hr = reach_h(k, a)
        if reason == 'risk':
            need(row[3] == hr and risk_exceeds(hr, k, a), 'ka risk (%d,%d)' % (k, a))
            continue
        need(reason == 'split', 'unknown ka reason')
        h0, dcap, drows = row[3], row[4], row[5]
        need(1 <= h0 <= hr, 'h0 range')
        need(h0 == 1 or risk_exceeds(h0 - 1, k, a), 'risk certificate at h0-1 (%d,%d,%d)' % (k, a, h0))
        need(deficit_cap(dcap + 1, 1, k, b, L_LO) < 0, 'd tail at dcap+1 (%d,%d)' % (k, a))
        need([x[0] for x in drows] == list(range(1, dcap + 1)), 'd coverage (%d,%d)' % (k, a))
        for d, urows in drows:
            need([x[0] for x in urows] == list(range(1, U_HI + 1)), 'u coverage')
            for ur in urows:
                u, why = ur[0], ur[1]
                st['shapes'] += 1
                inc(st['shape_rejected'], why)
                if why == 'risk':
                    need(d * u < h0, 'shape risk'); continue
                if why == 'gas':
                    need(deficit_cap(d, u, k, b, L_LO) < 0, 'shape gas'); continue
                if why == 'sign':
                    need(fixed_sign(k, a) + d * (2 ** u * 245 - 1 + 2) > SIGN_CAP, 'shape sign'); continue
                need(why == 'lengths', 'unknown shape reason')
                lrows = ur[2]
                nxt = L_LO
                need(len(lrows) >= 1 and lrows[-1][2] == 'gas_tail', 'length list must end in a gas tail')
                for lr in lrows:
                    lo, hi, lw = lr[0], lr[1], lr[2]
                    need(lo == nxt, 'length gap/overlap at l=%d (expected %d)' % (lo, nxt))
                    if lw == 'gas_tail':
                        need(hi is None and deficit_cap(d, u, k, b, lo) < 0, 'length gas tail')
                        nxt = None
                        break
                    need(hi >= lo, 'length interval')
                    nxt = hi + 1
                    for l in range(lo, hi + 1):
                        Dm = deficit_cap(d, u, k, b, l)
                        need(Dm >= 0, 'length row should be gas tail')
                        st['lengths'] += 1
                        inc(st['length_rejected'], lw)
                        W = least_radix(l)
                        if lw == 'tail':
                            need(radix_tail(d, u, k, a, l, W, Dm), 'radix tail at least radix l=%d' % l)
                            continue
                        need(lw == 'radix' and lo == hi, 'unknown length reason')
                        wend, wrows = lr[3], lr[4]
                        need(radix_tail(d, u, k, a, l, wend, Dm), 'radix tail at wend')
                        need([x[0] for x in wrows] == list(range(W, wend)), 'radix coverage')
                        for w, Dx, Dw, drow in wrows:
                            st['radices_explicit'] += 1
                            room = att_room(d, u, k, a, l, w)
                            need(Dw == min(Dm, (w - 1) * l), 'deficit cap')
                            need(Dx < 0 or w ** l > room * math.comb(Dx + l - 1, l - 1), 'composition')
                            need([x[0] for x in drow] == list(range(Dx + 1, Dw + 1)), 'deficit coverage')
                            for D, *rest in drow:
                                st['deficits'] += 1
                                inc(st['deficit_rejected'], rest[0])
                                att = attempts_exact(w, l, D)
                                if rest[0] == 'sign_exact':
                                    need(att > room, 'exact signing'); continue
                                need(rest[0] == 'exact', 'unknown deficit reason')
                                st['exact_evaluated'] += 1
                                m = chooser(d, u, k, a, w, l, D)
                                need(m == rest[1], 'chooser m mismatch at %r' % ((d, u, k, a, w, l, D),))
                                if m is None:
                                    continue
                                B = sig_bytes(d, u, k, m, l)
                                H = raw_h(d, u, k, m, D)
                                S = d * (2 ** u * (l * w + 2) - 1 + att) + 3 * k * 2 ** a - 1 + 2 * octo_cost(k, a, m)
                                G = headline(B, H)
                                if G < G_EXCL and S <= SIGN_CAP and H <= H_CAP:
                                    st['counterexamples'] += 1
                                    found.append(dict(d=d, u=u, h=d * u, k=k, a=a, w=w, l=l,
                                                      s=(w - 1) * l - D, m=m, B=B, H=H, G=G,
                                                      signing=S, q_s=QS))
                need(nxt is None, 'length coverage incomplete')
    need(sorted(json.dumps(x, sort_keys=True) for x in found) ==
         sorted(json.dumps(x, sort_keys=True) for x in cert['counterexamples']),
         'counterexample list mismatch')
    need(st == manifest['counts'], 'recomputed counts differ from manifest')
    return st, found


def positive_control():
    # prior witness (hrishikeshio all-radix-gas/pors results.json, q=2^20 headline):
    # h=26,d=2,k=9,a=14,w=6,l=50,S=180 -> m=92, B=3672, H=272, G=147693, signing 8717353.
    d, u, k, a, w, l, S = 2, 13, 9, 14, 6, 50, 180
    D = (w - 1) * l - S
    m = chooser(d, u, k, a, w, l, D)
    B, H = sig_bytes(d, u, k, m, l), raw_h(d, u, k, m, D)
    sg = d * (2 ** u * (l * w + 2) - 1 + attempts_exact(w, l, D)) + 3 * k * 2 ** a - 1 + 2 * octo_cost(k, a, m)
    need((m, B, H, headline(B, H), sg) == (92, 3672, 272, 147693, 8717353),
         'positive control %r' % ((m, B, H, headline(B, H), sg),))
    need(leaves(octo_tree(9, 14)) == 9 * 2 ** 14, 'tree leaves')
    return dict(m=m, B=B, H=H, G=headline(B, H), signing=sg)


def tamper_tests(cert, manifest, raw):
    """Each mutation must make verify() fail (counts/hash are rechecked after the
    mutation is re-serialised with a *recomputed* sha256, so only coverage/count
    logic can catch it)."""
    def reject(mut, label):
        c = copy.deepcopy(cert)
        man = copy.deepcopy(manifest)
        mut(c, man)
        body = (json.dumps(c, separators=(',', ':'), sort_keys=True) + '\n').encode()
        man['sha256'] = hashlib.sha256(body).hexdigest()
        try:
            verify(c, man, body)
        except Fail:
            return label
        raise Fail('tamper test not detected: ' + label)
    split = next(i for i, r in enumerate(cert['ka']) if r[2] == 'split')

    def first_radix(c):
        for r in c['ka']:
            if r[2] != 'split':
                continue
            for d, urows in r[5]:
                for ur in urows:
                    if ur[1] == 'lengths':
                        for lr in ur[2]:
                            if lr[2] == 'radix':
                                return lr
        raise Fail('no radix row')

    def first_tail(c):
        for r in c['ka']:
            if r[2] == 'split':
                for d, urows in r[5]:
                    for ur in urows:
                        if ur[1] == 'lengths' and ur[2][0][2] == 'tail' and ur[2][0][1] > ur[2][0][0]:
                            return ur[2]
        raise Fail('no tail row')
    done = []
    done.append(reject(lambda c, m: c['ka'].pop(0), 'delete (k,a) row'))
    done.append(reject(lambda c, m: c['ka'][split][5][0][1].pop(), 'delete u interval'))
    done.append(reject(lambda c, m: first_tail(c).pop(0), 'delete length interval'))
    done.append(reject(lambda c, m: first_tail(c)[0].__setitem__(1, first_tail(c)[0][1] - 1),
                       'move length boundary'))
    done.append(reject(lambda c, m: c['ka'][split].__setitem__(3, c['ka'][split][3] + 1),
                       'raise risk boundary h0'))
    done.append(reject(lambda c, m: c['ka'][split].__setitem__(4, c['ka'][split][4] - 1),
                       'lower d cutoff'))
    done.append(reject(lambda c, m: first_radix(c).__setitem__(3, first_radix(c)[3] - 1),
                       'lower radix tail start'))
    done.append(reject(lambda c, m: first_radix(c)[4][0][3].pop(), 'delete deficit'))
    done.append(reject(lambda c, m: m['counts'].__setitem__('shapes', m['counts']['shapes'] + 1),
                       'alter manifest count'))
    done.append(reject(lambda c, m: c.__setitem__('gas_threshold', G_EXCL + 1), 'alter threshold'))
    return done


def main():
    lemma_checks()
    with open(os.path.join(DATA, 'MANIFEST.json')) as f:
        manifest = json.load(f)
    with open(os.path.join(DATA, manifest['certificate']), 'rb') as f:
        raw = f.read()
    cert = json.loads(raw)
    st, found = verify(cert, manifest, raw)
    pc = positive_control()
    tampers = tamper_tests(cert, manifest, raw)
    print('certificate sha256', manifest['sha256'])
    print('counts', json.dumps(st, sort_keys=True))
    print('positive control (prior witness, not below threshold):', json.dumps(pc, sort_keys=True))
    print('tamper tests rejected:', len(tampers), '/', len(tampers))
    if found:
        print('FEASIBLE POINTS WITH G < %d (no exclusion):' % G_EXCL)
        for x in found:
            print(json.dumps(x, sort_keys=True))
        print('RESULT: exclusion FAILS; counterexamples listed')
        return 1
    print('RESULT: no PORS+FP point with G < %d at q_s = 2^20 in the stated domain' % G_EXCL)
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Fail as e:
        print('CHECK FAILED:', e)
        sys.exit(1)
