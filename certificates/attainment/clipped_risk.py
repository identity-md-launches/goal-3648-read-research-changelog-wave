"""Clipped binomial risk bound for the PORS+FP forgery predicate
(`p_forge_pors_fp`, `qhitprob`, `compute_security` in
nconsigny/EVM-SPHINCs-Parameters@00d4244 `security.sage`), evaluated under
the EF SPHINCS- study's ConditionalSec128-style predicate:

    Risk(q_s) = sum_{r=1}^{q_s} qhitprob(q_s, r, leaves) * p_forge_pors_fp(r, k, t)

where
    qhitprob(q_s, r, leaves) = C(q_s, r) * (1/leaves)^r * (1 - 1/leaves)^(q_s-r)
    p_forge_pors_fp(r, k, t) = C(min(r*k, t), k) / C(t, k)
    leaves = 2^h, t = k * 2^a

Summing exactly to r = q_s (up to 2^20) is not needed: the summand decays
super-exponentially past r ~ a few multiples of the mean mu = q_s/leaves, so
we CLIP the sum at r_max and bound the discarded tail rigorously with a
multiplicative Chernoff bound on Binomial(q_s, 1/leaves):

    Pr[X >= t] <= exp(-mu) * (e*mu/t)^t      for t > mu,  X ~ Binomial(q_s, 1/leaves)

using p_forge_pors_fp <= 1 for every discarded term. This is a genuine upper
bound in both directions that matter:
  - the clipped partial sum under-counts the true sum (it is a sum of
    non-negative terms with some terms dropped), so
  - partial_sum + chernoff_tail(r_max+1) >= Risk(q_s)   (>= not ==: DIRECTED, not exact)

`first_accepted_cutoff` returns the SMALLEST r_max for which this directed
upper bound is itself <= 2^-128; that upper bound is therefore also a proof
that Risk(q_s) <= 2^-128, for that witness's (h, k, a, q_s).

qhitprob is evaluated in log-space (math.lgamma) in double precision for
tractability at q_s up to 2^20; p_forge_pors_fp is computed as an exact
Fraction via math.comb and converted to float only at the final multiply.
This keeps the combinatorial factors exact and confines floating-point
error to the well-conditioned log-binomial-pmf evaluation, which is a
standard numerically stable approach for pmf tails of this size.
"""

import math
from fractions import Fraction


def p_forge_pors_fp(r: int, k: int, t: int) -> Fraction:
    return Fraction(math.comb(min(r * k, t), k), math.comb(t, k))


def qhitprob(q_s: int, r: int, leaves: int) -> float:
    log_binom = math.lgamma(q_s + 1) - math.lgamma(r + 1) - math.lgamma(q_s - r + 1)
    log_prob = -r * math.log(leaves) + (q_s - r) * math.log1p(-1.0 / leaves)
    return math.exp(log_binom + log_prob)


def chernoff_tail_upper(n: int, p: float, t_cut: int) -> float:
    """Rigorous upper bound on Pr[X >= t_cut] for X ~ Binomial(n, p), t_cut > n*p."""
    mu = n * p
    if t_cut <= mu:
        return 1.0  # bound not valid / not useful in this regime
    log_bound = -mu + t_cut * (1.0 + math.log(mu) - math.log(t_cut))
    return math.exp(log_bound)


def clipped_risk_bound(h: int, k: int, a: int, q_s: int, r_max: int) -> dict:
    leaves = 2 ** h
    t = k * (2 ** a)
    partial = 0.0
    for r in range(1, r_max + 1):
        partial += qhitprob(q_s, r, leaves) * float(p_forge_pors_fp(r, k, t))
    tail = chernoff_tail_upper(q_s, 1.0 / leaves, r_max + 1)
    return {"r_max": r_max, "clipped_sum": partial, "tail_bound": tail,
            "risk_upper_bound": partial + tail}


def first_accepted_cutoff(h: int, k: int, a: int, q_s: int, threshold: float = 2.0 ** -128,
                           r_max_limit: int = 5000):
    """Smallest r_max for which clipped_risk_bound(...)['risk_upper_bound'] <= threshold."""
    for r_max in range(1, r_max_limit + 1):
        result = clipped_risk_bound(h, k, a, q_s, r_max)
        if result["risk_upper_bound"] <= threshold:
            return r_max, result
    return None, None
