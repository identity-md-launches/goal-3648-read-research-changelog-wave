#!/usr/bin/env python3
"""Reproducible witness-certificate generator for the two PR-142 PORS+FP gas
candidates (item "attainment-data", batch "floor-certificates").

Entry point:  python3 certify.py

For each of the two witnesses
    W1: (h,d,k,a,w,l,S,m) = (14,1, 9,17,5,56,160,118), q_s = 2^16
    W2: (h,d,k,a,w,l,S,m) = (26,2, 9,14,6,50,180, 92), q_s = 2^20
this script:
  1. computes sig_bytes, verifier_hashes, and both branches of the EIP-7623
     gas floor G(B,H) exactly, and checks them against the published
     witnesses at
     github.com/hrishikeshio/post-quantum-signatures/tree/7022c7f/
       certificates/all-radix-gas/pors  (results.json rows 1 and 7);
  2. computes the exact WOTS+C digit-sum count nu(w,l,S) and the exact
     expected per-layer/grinding attempt counts it implies;
  3. computes the exact non-Octopus part of expected signer work
     (h_pors_fixed + h_hyper_exp, including the WOTS+C grinding term), and
     reports the Octopus grinding sub-term implied by the published total
     signing_hashes as a REPLAY-DERIVED quantity (not independently
     re-derived from the octopus_pmf.py recursion -- see result.md for the
     open proof obligation this leaves);
  4. computes a rigorous clipped-binomial upper bound on the PORS+FP
     forgery risk predicate and finds the first accepted clipping cutoff
     r_max for which the bound certifies Risk(q_s) <= 2^-128;
  5. runs a detection test: perturbs S (WOTS target sum) and m (Octopus
     cutoff) by +/-1 and confirms the certificate machinery reports a
     different verifier_hashes / sig_bytes / accepted-cutoff outcome.

Output: prints a human-readable report and writes witnesses.json next to
this file (both inside certificates/attainment/).
"""

import json
import os
import sys

from gas_model import total_gas
from wots_digitsum import nu, expected_grinding_attempts_per_layer
from pors_geometry import pors_tree_geometry, sig_bytes, verifier_hashes, h_pors_fixed, h_hyper_exp
from clipped_risk import first_accepted_cutoff, clipped_risk_bound

WITNESSES = {
    "q_s=2^16": dict(h=14, d=1, k=9, a=17, w=5, l=56, S=160, m=118, q_s=65536,
                      published=dict(sig_bytes=3188, verifier_hashes=208,
                                      eip7623_total_gas=127520, signing_hashes=9980271)),
    "q_s=2^20": dict(h=26, d=2, k=9, a=14, w=6, l=50, S=180, m=92, q_s=1048576,
                      published=dict(sig_bytes=3672, verifier_hashes=272,
                                      eip7623_total_gas=147693, signing_hashes=8717353)),
}


def build_witness(label, p):
    h, d, k, a, w, l, S, m, q_s = p["h"], p["d"], p["k"], p["a"], p["w"], p["l"], p["S"], p["m"], p["q_s"]

    B = sig_bytes(h, d, k, a, w, l, S, m)
    H = verifier_hashes(h, d, k, a, w, l, S, m)
    gas = total_gas(B, H)

    t, sh, extra = pors_tree_geometry(k, a)
    n = nu(w, l, S)
    per_layer_attempts = expected_grinding_attempts_per_layer(w, l, S)
    hpf = h_pors_fixed(k, a)
    hexp = h_hyper_exp(h, d, w, l, S)

    non_octopus_signing_hashes = hpf + hexp["h_hyper_exp"]
    pub = p["published"]
    # Octopus grinding sub-term implied by the published total (replay-derived,
    # not independently computed -- flagged explicitly as an open obligation).
    implied_remainder = pub["signing_hashes"] - non_octopus_signing_hashes
    implied_grind_term = implied_remainder / 2 if implied_remainder % 2 == 0 else None

    cutoff, cutoff_detail = first_accepted_cutoff(h, k, a, q_s)

    witness = {
        "label": label,
        "params": {"h": h, "d": d, "k": k, "a": a, "w": w, "l": l, "S": S, "m": m},
        "q_s": q_s,
        "sig_bytes": B,
        "verifier_hashes": H,
        "eip7623_total_gas": gas["eip7623_total_gas"],
        "gas_branches": {"compute_branch": gas["compute_branch"], "calldata_branch": gas["calldata_branch"]},
        "replay_checks": {
            "sig_bytes_matches_published": B == pub["sig_bytes"],
            "verifier_hashes_matches_published": H == pub["verifier_hashes"],
            "eip7623_total_gas_matches_published": gas["eip7623_total_gas"] == pub["eip7623_total_gas"],
        },
        "pors_tree_geometry": {"t": t, "subtree_height": sh, "extra_leaves": extra},
        "wots_digitsum": {
            "nu": n,
            "nu_bitlength": n.bit_length(),
            "w_pow_l_bitlength": (w ** l).bit_length(),
            "expected_grinding_attempts_per_layer": per_layer_attempts,
        },
        "signer_work": {
            "h_pors_fixed": hpf,
            "h_hyper_exp_breakdown": hexp,
            "non_octopus_signing_hashes": non_octopus_signing_hashes,
            "published_signing_hashes": pub["signing_hashes"],
            "implied_octopus_grind_term": implied_grind_term,
            "note": "implied_octopus_grind_term is solved exactly from the validated "
                    "decomposition and the published total; it is NOT independently "
                    "re-derived from the octopus_pmf.py PMF recursion (open obligation).",
        },
        "clipped_binomial_risk": {
            "first_accepted_cutoff_r_max": cutoff,
            "at_cutoff": cutoff_detail,
            "threshold": 2.0 ** -128,
            "accepted": cutoff_detail["risk_upper_bound"] <= 2.0 ** -128 if cutoff_detail else False,
            "note": "risk_upper_bound is a DIRECTED (>=) bound on the true clipped-r "
                     "forgery predicate sum; it does not depend on m.",
        },
    }
    return witness


def detection_test(p):
    """Perturb S and m by +/-1 and confirm the certificate detects the change."""
    base_H = verifier_hashes(**{k: p[k] for k in ("h", "d", "k", "a", "w", "l", "S", "m")})
    base_B = sig_bytes(**{k: p[k] for k in ("h", "d", "k", "a", "w", "l", "S", "m")})

    perturbed_S = dict(p, S=p["S"] + 1)
    H_dS = verifier_hashes(**{k: perturbed_S[k] for k in ("h", "d", "k", "a", "w", "l", "S", "m")})
    n_base = nu(p["w"], p["l"], p["S"])
    n_dS = nu(p["w"], p["l"], p["S"] + 1)

    perturbed_m = dict(p, m=p["m"] - 1)
    H_dm = verifier_hashes(**{k: perturbed_m[k] for k in ("h", "d", "k", "a", "w", "l", "S", "m")})
    B_dm = sig_bytes(**{k: perturbed_m[k] for k in ("h", "d", "k", "a", "w", "l", "S", "m")})

    cutoff_base, _ = first_accepted_cutoff(p["h"], p["k"], p["a"], p["q_s"])
    cutoff_detail_short = clipped_risk_bound(p["h"], p["k"], p["a"], p["q_s"], max(1, cutoff_base - 1))

    return {
        "S_plus_1": {"verifier_hashes_changed": H_dS != base_H, "H_before": base_H, "H_after": H_dS,
                     "nu_changed": n_dS != n_base, "nu_before": n_base, "nu_after": n_dS},
        "m_minus_1": {"verifier_hashes_changed": H_dm != base_H, "H_before": base_H, "H_after": H_dm,
                      "sig_bytes_changed": B_dm != base_B, "B_before": base_B, "B_after": B_dm},
        "cutoff_minus_1_rejected": {
            "r_max_tested": max(1, cutoff_base - 1),
            "risk_upper_bound": cutoff_detail_short["risk_upper_bound"],
            "still_accepted": cutoff_detail_short["risk_upper_bound"] <= 2.0 ** -128,
        },
    }


def main():
    out = {}
    for label, p in WITNESSES.items():
        w = build_witness(label, p)
        w["detection_test"] = detection_test(p)
        out[label] = w
        print(f"=== {label} ===")
        print(" params:", w["params"])
        print(" sig_bytes:", w["sig_bytes"], "verifier_hashes:", w["verifier_hashes"],
              "eip7623_total_gas:", w["eip7623_total_gas"], "q_s:", w["q_s"])
        print(" replay_checks:", w["replay_checks"])
        print(" nu:", w["wots_digitsum"]["nu"], "expected_grind_attempts/layer:",
              w["wots_digitsum"]["expected_grinding_attempts_per_layer"])
        print(" non_octopus_signing_hashes:", w["signer_work"]["non_octopus_signing_hashes"],
              "published:", w["signer_work"]["published_signing_hashes"],
              "implied_octopus_grind_term:", w["signer_work"]["implied_octopus_grind_term"])
        print(" first_accepted_cutoff r_max:", w["clipped_binomial_risk"]["first_accepted_cutoff_r_max"],
              "risk_upper_bound:", w["clipped_binomial_risk"]["at_cutoff"]["risk_upper_bound"],
              "accepted<=2^-128:", w["clipped_binomial_risk"]["accepted"])
        print(" detection_test:", json.dumps(w["detection_test"], indent=2))
        print()

        all_replay_ok = all(w["replay_checks"].values())
        if not all_replay_ok:
            print(f"FAIL: replay mismatch for {label}", file=sys.stderr)
            sys.exit(1)

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "witnesses.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2, default=str)
    print("wrote", out_path)


if __name__ == "__main__":
    main()
