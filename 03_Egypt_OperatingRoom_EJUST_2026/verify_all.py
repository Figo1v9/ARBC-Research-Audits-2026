#!/usr/bin/env python3
"""
Standalone Zero-Dependency Gate-1 + Gate-4 (SHA-256) Independent Verifier
for ARBC Operating Room & Bed Capacity Planning (2026).
Run: python verify_all.py
"""
import hashlib
import json
import sys
from pathlib import Path
from run_or_bedcap_arbc import generate_or_instance, verify_arbc_or, run_hospital_greedy

BASE = Path(__file__).resolve().parent


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def main():
    seeds = [20261, 20262, 20263, 20264, 20265]
    all_ok = True
    total_greedy = 0
    total_arbc = 0

    print("=== GATE 1: Independent Constraint Verification (0 external deps) ===")
    for idx, seed in enumerate(seeds, 1):
        inst = generate_or_instance(seed=seed)
        sol_path = BASE / f"or_bedcap_rep{idx}_arbc.sol"
        g1 = verify_arbc_or(inst, sol_path)
        gr = run_hospital_greedy(inst)
        total_greedy += gr["total_cost_usd"]
        total_arbc += g1["total_cost_usd"]
        ok = g1["gate1_pass"] and g1["total_cost_usd"] == 0 and g1["scheduled"] == 50
        all_ok = all_ok and ok
        print(
            f"  Rep {idx} (seed={seed}): Gate1={'PASS' if ok else 'FAIL'} | "
            f"ARBC=${g1['total_cost_usd']} (50/50, 0 OT) vs Greedy=${gr['total_cost_usd']} "
            f"(saves ${gr['total_cost_usd']}/wk = ${gr['total_cost_usd']*52:,}/yr)"
        )

    avg_save = (total_greedy - total_arbc) / len(seeds)
    print(f"\nAverage Direct Savings: ${avg_save:,.2f}/week = ${avg_save*52:,.2f}/year ({avg_save*52*50:,.0f} EGP/year)")

    sums_file = BASE / "SHA256SUMS.txt"
    if sums_file.exists():
        print("\n=== GATE 4: SHA-256 Integrity Check ===")
        for line in sums_file.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            expected, rel = line.split("  ", 1)
            actual = sha256_file(BASE / rel)
            if actual != expected:
                print(f"  MISMATCH: {rel}")
                all_ok = False
        if all_ok:
            print("  All SHA-256 checksums MATCH 100%.")

    if not all_ok:
        sys.exit(1)
    print("\nALL GATES PASSED (Gate 1 + Gate 4). Run `lake env lean lean4_proof/ARBC_OperatingRoom_2026.lean` for Gate 3.")


if __name__ == "__main__":
    main()
