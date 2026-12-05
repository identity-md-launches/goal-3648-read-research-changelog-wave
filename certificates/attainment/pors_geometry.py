"""PORS+FP tree geometry, signature size, verifier hash count, and the
exact (non-Octopus) part of expected signer work, for the W+C_P+FP variant
in nconsigny/EVM-SPHINCs-Parameters@00d4244 `costs.sage`.

Parameter order fixed by the task: (h, d, k, a, w, l, S, m), where `m` is the
Octopus authentication-set cutoff `mmax` carried directly in the published
parameter tuple (confirmed below: it is not re-derived from a PMF table for
these two witnesses -- it is itself the FTS witness-size cutoff).

Formulas (all exact integer arithmetic):

  t                 = k * 2^a                      -- PORS leaf count
  subtree_height sh = floor(log2 t)
  extra_leaves      = t - 2^sh                      -- "left-filled" excess
  sig_bytes B       = 32 + 4*d + 16*(h + d*l + k + m)
  h_wots (WOTS+C)   = (w-1)*l - S + 2
  verifier_hashes   = 1 + (k + m) + d*h_wots + h      -- 1 + FTS(PORS+FP) + d*WOTS + h
  h_pors_fixed      = 2*t + (2^sh - 1) + extra_leaves
  h_hyper_exp(ws)   = d*( 2^(h/d)*(l + l*(w-1) + 1) + (2^(h/d) - 1) ) + ws
                       where ws = d * expected_grinding_attempts_per_layer(w,l,S)

Every one of these formulas was confirmed by exact replay against the two
published PR-142 / hrishikeshio witnesses (sig_bytes and verifier_hashes
match bit-for-bit for both; see certify.py). h_pors_fixed and h_hyper_exp(ws)
are exact given (h,d,k,a,w,l,S); they do not involve mmax.
"""

import math
from wots_digitsum import expected_grinding_attempts_per_layer


def pors_tree_geometry(k: int, a: int):
    t = k * (2 ** a)
    sh = t.bit_length() - 1  # floor(log2 t), exact for positive int
    extra = t - (2 ** sh)
    return t, sh, extra


def sig_bytes(h: int, d: int, k: int, a: int, w: int, l: int, S: int, m: int) -> int:
    return 32 + 4 * d + 16 * (h + d * l + k + m)


def verifier_hashes(h: int, d: int, k: int, a: int, w: int, l: int, S: int, m: int) -> int:
    h_wots = (w - 1) * l - S + 2
    h_fts = k + m
    return 1 + h_fts + d * h_wots + h


def h_pors_fixed(k: int, a: int) -> int:
    t, sh, extra = pors_tree_geometry(k, a)
    return 2 * t + (2 ** sh - 1) + extra


def h_hyper_exp(h: int, d: int, w: int, l: int, S: int) -> dict:
    assert h % d == 0, "h/d must be an integer layer height"
    hp = h // d
    per_layer_tree_term = 2 ** hp * (l + l * (w - 1) + 1) + (2 ** hp - 1)
    wots_attempts_per_layer = expected_grinding_attempts_per_layer(w, l, S)
    wots_search_total = d * wots_attempts_per_layer
    return {
        "per_layer_tree_term": per_layer_tree_term,
        "wots_attempts_per_layer": wots_attempts_per_layer,
        "wots_search_total": wots_search_total,
        "h_hyper_exp": d * per_layer_tree_term + wots_search_total,
    }
