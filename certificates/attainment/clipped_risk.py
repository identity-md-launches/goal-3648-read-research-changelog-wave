"""Exact rational upper certificates for the clipped binomial expectation."""

from fractions import Fraction
from math import comb


def ratio(value):
    return [value.numerator, value.denominator]


def risk_record(p, h, k, a, head_last, survival_degree):
    q, leaves, t = 2**p, 2**h, k * 2**a
    if not (0 <= head_last < q and 0 <= survival_degree <= q - head_last):
        raise ValueError("invalid risk head or survival truncation")

    # For r <= R, the survival factor is bounded by (1 - 1/leaves)^(q-R).
    # Invert a truncated binomial expansion of its reciprocal.
    inverse_lower = sum(
        Fraction(comb(q - head_last, j), (leaves - 1)**j)
        for j in range(survival_degree + 1)
    )
    survival_upper = 1 / inverse_lower
    subset_total = comb(t, k)
    head_terms = [
        Fraction(comb(q, r) * comb(min(r * k, t), k), leaves**r * subset_total)
        for r in range(head_last + 1)
    ]
    head_upper = survival_upper * sum(head_terms)
    # P[X >= R+1] <= E[choose(X, R+1)] by the factorial moment.
    tail_index = head_last + 1
    tail_upper = Fraction(comb(q, tail_index), leaves**tail_index)
    return {
        "head_last": head_last, "survival_degree": survival_degree,
        "survival_upper": ratio(survival_upper),
        "head_terms_before_survival": [ratio(term) for term in head_terms],
        "head_upper": ratio(head_upper), "tail_upper": ratio(tail_upper),
        "upper": ratio(head_upper + tail_upper),
    }
