"""Boundary, independent arithmetic, coverage, and non-vacuity tests."""

from collections import Counter
import copy
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path
import unittest

import generate
from model import (
    CAPACITY, SIGN_CAP, TARGETS, UNIT, ceildiv, compositions, derive_bounds,
    digit_count, down_power, execution_gas, gas, maximum_hashes, metrics,
    minimum_radix, necessary_z, risk_interval, round_even, up_power,
)
import replay

HERE = Path(__file__).resolve().parent

# Published prior-art tuples, under the TASK's raw-H, short-decimal metric.
# parameters = (h,d,k,a,z,w,l,S), result = (B,H,G,T,q_s).
FIXTURES = [
    (16, [14, 1, 9, 17, 17, 6, 50, 180], [3364, 232, 134997, 9741510, 65536]),
    (16, [13, 1, 9, 17, 20, 6, 50, 181], [3348, 230, 134352, 9813885, 65536]),
    (20, [24, 2, 7, 18, 18, 7, 46, 198], [3720, 300, 153899, 9582537, 1048576]),
    (20, [26, 2, 8, 15, 19, 7, 46, 199], [3720, 298, 153510, 9455908, 1048576]),
]


def exact_risk(q, h, m, a):
    p, t = Fraction(1, 1 << h), Fraction(1, 1 << a)
    return sum(comb(q, r) * p**r * (1 - p)**(q - r)
               * (1 - (1 - t)**r)**m for r in range(1, q + 1))


class IntegerBoundaries(unittest.TestCase):
    def test_round_even_and_regression_ties(self):
        for n in range(-100, 101):
            for d in range(1, 25):
                self.assertEqual(round_even(n, d), round(Fraction(n, d)))
        # H=230 hits an even downward tie within the actual verifier cap.
        self.assertEqual(execution_gas(230), 80784)
        self.assertEqual(execution_gas(480), 129336)  # odd upward tie
        self.assertEqual(gas(3348, 230), 134352)

    def test_strict_gas_edges_and_inversion(self):
        self.assertEqual(maximum_hashes(127520, 3188), -1)
        self.assertEqual(gas(3188, 0), 127520)
        self.assertEqual(gas(3692, 0), 147680)
        for strict in TARGETS.values():
            for size in (0, 68, 2792, 3000, (strict - 1) // 40, (strict - 1) // 40 + 1):
                actual = maximum_hashes(strict, size)
                self.assertEqual(actual, replay.hash_limit(strict, size))
                if actual >= 0:
                    self.assertLess(gas(size, actual), strict)
                if actual < 450:
                    self.assertGreaterEqual(gas(size, actual + 1), strict)

    def test_full_capacity_and_excluded_short_lengths(self):
        for length in range(1, 228):
            w = minimum_radix(length)
            self.assertLess((w - 1)**length, CAPACITY)
            self.assertGreaterEqual(w**length, CAPACITY)
        self.assertEqual(minimum_radix(128), 2)
        self.assertEqual(minimum_radix(1), CAPACITY)
        self.assertLess(8**42, CAPACITY)
        self.assertGreaterEqual(8**43, CAPACITY)
        for logq, strict in TARGETS.items():
            b = derive_bounds(strict)
            self.assertEqual(b["min_length"], 19)
            self.assertEqual(b["min_length_times_radix"], 243)
            self.assertEqual(b["height_max"], {16: 72, 20: 84}[logq])
            self.assertIn([1, 15], b["pairs"])
            self.assertFalse(any(u > 15 for d, u in b["pairs"]))
            for length in range(1, 19):
                self.assertGreater(minimum_radix(length)**length,
                                   SIGN_CAP * compositions(445, length))

    def test_caps_and_ceil_boundary(self):
        self.assertLessEqual(2 * (1 << 22), SIGN_CAP)
        self.assertGreater(2 * (1 << 23), SIGN_CAP)
        for attempts, nu in product((1, 2, 450, SIGN_CAP), (1, 3, 125)):
            n = attempts * nu
            self.assertEqual(ceildiv(n, nu), attempts)
            self.assertEqual(ceildiv(n + 1, nu), attempts + 1)
        with self.assertRaises(ValueError):
            metrics(65536, 14, 1, 9, 17, 17, 8, 42, 180)
        with self.assertRaises(ValueError):
            metrics(65536, 15, 2, 9, 17, 17, 6, 50, 180)

    def test_digit_count_by_brute_words_and_independent_dp(self):
        for w in range(2, 6):
            for length in range(1, 6):
                brute = Counter(map(sum, product(range(w), repeat=length)))
                end = length * (w - 1)
                dp = replay.digit_counts(w, length, end)
                for e in range(end + 1):
                    self.assertEqual(digit_count(w, length, e), brute[e])
                    self.assertEqual(dp[e], brute[e])
                    self.assertEqual(brute[e], brute[end - e])
                    self.assertLessEqual(brute[e], compositions(e, length))
                self.assertEqual(sum(dp), w**length)
                self.assertEqual(digit_count(w, length, -1), 0)
                self.assertEqual(digit_count(w, length, end + 1), 0)


class DirectedRisk(unittest.TestCase):
    def test_powers_against_exact_rationals(self):
        for bits in (4, 8, 16):
            unit = 1 << bits
            for x in (0, 1, unit // 3, unit // 2, unit - 1, unit):
                for exponent in (0, 1, 2, 3, 7, 32):
                    exact = Fraction(x, unit)**exponent
                    self.assertLessEqual(Fraction(down_power(x, exponent, unit), unit), exact)
                    self.assertGreaterEqual(Fraction(up_power(x, exponent, unit), unit), exact)

    def test_intervals_against_full_fraction_binomial_sum(self):
        for q, h, m, a in product((1, 2, 3, 7, 16), (1, 2, 4, 8), (0, 1, 2, 4, 8), (1, 2, 5)):
            exact = exact_risk(q, h, m, a)
            for bits in (16, 512):
                lo, hi = risk_interval(q, h, m, a, bits)
                self.assertLessEqual(Fraction(lo, 1 << bits), exact)
                self.assertGreaterEqual(Fraction(hi, 1 << bits), exact)

    def test_k1_excludes_zero_collision_term(self):
        self.assertEqual(exact_risk(1, 3, 0, 1), Fraction(1, 8))
        low, high = risk_interval(1, 3, 0, 1)
        self.assertEqual(low, high)
        self.assertEqual(low * 8, UNIT)
        for logq, strict in TARGETS.items():
            b = derive_bounds(strict)
            self.assertLess(b["height_max"] + 22, 128)

    def test_security_equality_and_neighbor(self):
        low, high = risk_interval(1, 1, 1, 1)  # exactly 1/4 before grinding
        self.assertEqual(low, UNIT // 4)
        self.assertEqual(high, low)
        self.assertEqual(necessary_z(low, 1), 126)
        self.assertEqual(high * CAPACITY, UNIT << 126)
        self.assertGreater(low * CAPACITY, UNIT << 125)

    def test_risk_monotonicity_on_exact_small_cases(self):
        for q, h, m, a in product((2, 5), (1, 3), (0, 1, 3), (1, 3)):
            value = exact_risk(q, h, m, a)
            self.assertGreaterEqual(value, exact_risk(q, h + 1, m, a))
            self.assertGreaterEqual(value, exact_risk(q, h, m + 1, a))
            self.assertGreaterEqual(value, exact_risk(q, h, m, a + 1))

    def test_all_certificate_intervals_at_higher_precision(self):
        for logq in TARGETS:
            data = json.loads((HERE / "data" / f"q{logq}.json").read_text())
            points = {(r[0], r[1], r[2]) for r in data["risk_corners"]}
            points |= {(r["shape"][0] * r["shape"][1], r["shape"][2] - 1, r["shape"][3])
                       for r in data["terminals"]}
            for h, m, a in sorted(points):
                lo, hi = risk_interval(1 << logq, h, m, a)
                lo2, hi2 = risk_interval(1 << logq, h, m, a, 768)
                self.assertLessEqual(lo << 256, lo2)
                self.assertLessEqual(lo2, hi2)
                self.assertLessEqual(hi2, hi << 256)


class Certificates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = {n: json.loads((HERE / "data" / f"q{n}.json").read_text()) for n in TARGETS}

    def test_complete_replays(self):
        for certificate in self.data.values():
            self.assertTrue(replay.verify(certificate)["excluded"])

    def test_nonvacuous_prior_art_fixtures(self):
        for logq, params, expected in FIXTURES:
            self.assertEqual(metrics(1 << logq, *params), expected)
            h, d, k, a, z, w, length, target = params
            lo, hi = risk_interval(1 << logq, h, k - 1, a)
            self.assertLessEqual(hi * CAPACITY, UNIT << z)
            self.assertLessEqual(expected[3], SIGN_CAP)
            self.assertLessEqual(expected[1], 450)
            self.assertGreaterEqual(expected[2], TARGETS[logq])
            if z > a:
                self.assertGreater(lo * CAPACITY, UNIT << (z - 1))
                fixed = params.copy()
                fixed[4] = a
                self.assertEqual(expected[3] - metrics(1 << logq, *fixed)[3],
                                 2 * ((1 << z) - (1 << a)))

    def test_exact_digit_fallback_and_strict_witness_boundary(self):
        # Exercise the otherwise-unused exact-digit branch with a known
        # secure witness just above the TASK's target (never a counterexample).
        for strict, should_find in ((134352, False), (134353, True)):
            bounds = derive_bounds(strict)
            shapes, _ = generate.cost_shapes(strict, bounds)
            shape = next(s for s in shapes if s["shape"] == [1, 13, 9, 17])
            term, candidates = generate.terminal(65536, strict, bounds, shape)
            stats = Counter()
            checked = replay.check_terminal(term, shape, 65536, strict, bounds, stats)
            self.assertEqual(candidates, checked)
            self.assertEqual(bool(candidates), should_find)
            if should_find:
                self.assertIn(FIXTURES[1][2], [r["tuple"] for r in candidates])
                self.assertGreater(stats["exact_deficits"], 0)

    def test_reject_tampering_and_missing_coverage(self):
        bad = copy.deepcopy(self.data[16])
        bad["raw_hash_cap"] = 449
        with self.assertRaisesRegex(ValueError, "raw_hash_cap"):
            replay.verify(bad)
        bad = copy.deepcopy(self.data[16])
        bad["risk_corners"][0][4] = hex(int(bad["risk_corners"][0][4], 16) + 1)
        with self.assertRaisesRegex(ValueError, "risk-corner lower"):
            replay.verify(bad)
        bad = copy.deepcopy(self.data[16])
        bad["terminals"] = []
        with self.assertRaisesRegex(ValueError, "uncovered cost shape"):
            replay.verify(bad)
        bad = copy.deepcopy(self.data[16])
        bad["terminals"][0]["lengths"].pop()
        with self.assertRaisesRegex(ValueError, "terminal length"):
            replay.verify(bad)
        bad = copy.deepcopy(self.data[16])
        bad["terminals"][0]["z_min"] -= 1
        with self.assertRaisesRegex(ValueError, "not proved secure"):
            replay.verify(bad)
        bad = copy.deepcopy(self.data[16])
        bad["terminals"][0]["lengths"][0][2] += 1
        with self.assertRaisesRegex(ValueError, "missing or duplicate radix"):
            replay.verify(bad)
        bad = copy.deepcopy(self.data[16])
        bad["counts"]["counterexamples"] = 1
        with self.assertRaisesRegex(ValueError, "counts mismatch"):
            replay.verify(bad)


if __name__ == "__main__":
    unittest.main(verbosity=2)
