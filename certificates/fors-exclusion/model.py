"""Integer model and directed rational bounds; Python standard library only.

See PROOF.md for the domain, source correspondence, and each implication.
No floating point, Sage, numerical security cutoff, or external service is used.
"""

from functools import cache
from math import comb

SIGN_CAP = 10_000_000
HASH_CAP = 450
CAPACITY = 1 << 128
PRECISION = 512
UNIT = 1 << PRECISION
TARGETS = {16: 127520, 20: 147693}
MODEL = "effective-fors-full-capacity-raw-H-short-decimals-v1"


def ceildiv(n, d):
    return -(-n // d)


def round_even(n, d):
    """Nearest integer to n/d; exact ties go to the even integer."""
    whole, rem = divmod(n, d)
    return whole + int(2 * rem > d or (2 * rem == d and whole % 2 == 1))


def execution_gas(hashes):
    return round_even(36_117_580 + 194_204 * hashes, 1000)


def gas(size, hashes):
    return max(40 * size, 16 * size + execution_gas(hashes))


@cache
def maximum_hashes(strict_gas, size):
    """Largest H in [0,450] with G(size,H)<strict_gas, or -1."""
    lo, hi = -1, HASH_CAP + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if gas(size, mid) < strict_gas:
            lo = mid
        else:
            hi = mid
    return lo


@cache
def minimum_radix(length):
    if length < 1:
        raise ValueError("positive WOTS length required")
    lo, hi = 1, 1 << ceildiv(128, length)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**length >= CAPACITY:
            hi = mid
        else:
            lo = mid
    return hi


def compositions(deficit, length):
    """Unbounded nonnegative compositions; an upper bound on digit words."""
    if deficit < 0 or length < 1:
        return 0
    return comb(deficit + length - 1, length - 1)


@cache
def digit_count(radix, length, deficit):
    """[x^deficit](1+x+...+x^(radix-1))^length, inclusion-exclusion."""
    if radix < 2 or length < 1:
        raise ValueError("invalid digit alphabet")
    if not 0 <= deficit <= (radix - 1) * length:
        return 0
    return sum(
        (-1)**j * comb(length, j) * comb(deficit - j * radix + length - 1, length - 1)
        for j in range(min(length, deficit // radix) + 1)
    )


def down_power(x, exponent, unit=UNIT):
    """Lower fixed-point enclosure for (x/unit)^exponent."""
    y = unit
    while exponent:
        if exponent & 1:
            y = y * x // unit
        exponent //= 2
        x = x * x // unit
    return y


def up_power(x, exponent, unit=UNIT):
    """Upper fixed-point enclosure for (x/unit)^exponent."""
    y = unit
    while exponent:
        if exponent & 1:
            y = ceildiv(y * x, unit)
        exponent //= 2
        x = ceildiv(x * x, unit)
    return y


@cache
def risk_interval(q, height, effective_trees, a, precision=PRECISION):
    """Enclose E[1_(R>=1) (1-(1-2^-a)^R)^m], R~Bin(q,2^-h).

    The expectation is BEFORE the factor 2^-z. For m=0 the R=0 term
    must be removed explicitly. For m>=1 the finite binomial expansion
    has exactly m+1 terms, irrespective of q. Negative coefficients
    reverse the endpoints. Every rounding is outwards.
    """
    if q < 1 or height < 1 or effective_trees < 0 or a < 1 or precision < 1:
        raise ValueError("invalid risk domain")
    unit = 1 << precision
    population, leaves = 1 << height, 1 << a
    if effective_trees == 0:
        n = population - 1
        lo = down_power(unit * n // population, q, unit)
        hi = up_power(ceildiv(unit * n, population), q, unit)
        return max(0, unit - hi), min(unit, unit - lo)
    low = high = 0
    for j in range(effective_trees + 1):
        aj = leaves**j
        denom = population * aj
        numer = denom - aj + (leaves - 1)**j
        lo = down_power(unit * numer // denom, q, unit)
        hi = up_power(ceildiv(unit * numer, denom), q, unit)
        coefficient = comb(effective_trees, j)
        if j & 1:
            low -= coefficient * hi
            high -= coefficient * lo
        else:
            low += coefficient * lo
            high += coefficient * hi
    return max(0, low), min(unit, high)


def necessary_z(lower, a):
    z = a
    while lower * CAPACITY > UNIT << z:
        z += 1
    return z


def tree_work(d, u, length, radix):
    return d * ((1 << u) * (length * radix + 2) - 1)


def fors_work(k, a):
    return (k - 1) * (3 * (1 << a) - 1) + 1


def metrics(q, h, d, k, a, z, w, length, target):
    if not (h >= d >= 1 and h % d == 0 and k >= 1 and z >= a >= 1
            and w >= 2 and length >= 1 and w**length >= CAPACITY
            and 0 <= target <= (w - 1) * length):
        raise ValueError("tuple outside the declared domain")
    e = (w - 1) * length - target
    nu = digit_count(w, length, e)
    if not nu:
        raise ValueError("unattainable WOTS sum")
    f = (k - 1) * (a + 1)
    size = 32 + 4 * d + 16 * (f + h + d * length)
    hashes = 2 + h + f + d * (e + 2)
    signing = (tree_work(d, h // d, length, w) + fors_work(k, a)
               + 2 * (1 << z) + d * ceildiv(w**length, nu))
    return [size, hashes, gas(size, hashes), signing, q]


def derive_bounds(strict_gas):
    """Finite coverage bounds. The implications are proved in PROOF.md."""
    bmax = (strict_gas - 1) // 40
    dmax = (bmax - 32) // 36
    lmax = (bmax - 52) // 16
    emax = HASH_CAP - 5
    lengths = []
    for length in range(1, lmax + 1):
        radix = minimum_radix(length)
        if radix**length <= SIGN_CAP * compositions(emax, length):
            lengths.append([length, radix])
    if not lengths:
        raise ValueError("this profile requires a nonempty relaxed length set")
    min_l = min(l for l, w in lengths)
    min_lw = min(l * w for l, w in lengths)
    pairs = []
    for d in range(1, dmax + 1):
        for u in range(1, 23):
            least_size = 32 + 4 * d + 16 * d * (u + min_l)
            least_sign = d * ((1 << u) * (min_lw + 2) - 1) + d + 5
            if least_size <= bmax and least_sign <= SIGN_CAP:
                pairs.append([d, u])
    return {
        "bytes_max": bmax, "d_max": dmax, "u_max": 22,
        "k_max": 1 + (bmax - 68) // 32, "length_max": lmax,
        "radix_max": SIGN_CAP, "deficit_max": emax,
        "a_z_max": 22, "lengths": lengths,
        "min_length": min_l, "min_length_times_radix": min_lw,
        "pairs": pairs, "height_max": max(d * u for d, u in pairs),
    }


def dominates(corner, point):
    return all(x >= y for x, y in zip(corner, point))


def maximal_points(points):
    """Componentwise maxima; reverse lexicographic order fixes determinism."""
    frontier = []
    for point in sorted(set(points), reverse=True):
        if not any(dominates(c, point) for c in frontier):
            frontier.append(point)
    return frontier
