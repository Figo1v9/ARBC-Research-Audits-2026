#!/usr/bin/env python3
"""Generate pure-kernel Lean 4.36.0 formal proof for all 5 ARBC Operating Room + Bed Capacity solutions."""
import os
from pathlib import Path
from run_or_bedcap_arbc import generate_or_instance

BASE = Path(__file__).resolve().parent
LEAN_DIR = BASE / "lean4_proof"
LEAN_DIR.mkdir(exist_ok=True)


def parse_schedule(sol_path, n_surgeries=50, n_days=5):
    vals = {}
    for line in sol_path.read_text(encoding="utf-8").splitlines():
        p = line.strip().split()
        if len(p) == 2:
            try:
                vals[p[0]] = float(p[1])
            except ValueError:
                pass
    sched = []
    for i in range(n_surgeries):
        picked = [d for d in range(n_days) if round(vals.get(f"x_{i}_{d}", 0.0)) == 1]
        assert len(picked) == 1, f"Surgery {i} not uniquely scheduled: {picked}"
        sched.append(picked[0])
    return sched


def fmt_nat_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def fmt_pair_list(pairs):
    return "[" + ", ".join(f"({a}, {b})" for a, b in pairs) + "]"


def main():
    seeds = [20261, 20262, 20263, 20264, 20265]
    lines = [
        "/-!",
        "  ARBC Formal Optimality Proof — Integrated Operating Room & Bed Capacity Planning (2026)",
        "  Reference: Botros, Gheith & Eltawil, Applied System Innovation (MDPI), Jan 27, 2026",
        "             DOI: 10.3390/asi9020030",
        "  Author:    Mohamed Ahmed Khedr (Egypt) — @Figo1v9",
        "  Kernel:    Lean 4.36.0 — 0 sorry, 0 native_decide, standard axioms only.",
        "-/",
        "",
        "namespace ARBC_OperatingRoom_2026",
        "",
        "structure ORInstance where",
        "  nDays     : Nat",
        "  orRegCap  : Nat",
        "  bedCap    : Nat",
        "  emergOR   : List Nat",
        "  emergBeds : List Nat",
        "  surgeries : List (Nat × Nat)  -- (duration_units, los_days)",
        "",
        "def dayORLoad (d : Nat) : List (Nat × Nat) → List Nat → Nat",
        "  | (dur, _) :: ss, day :: ds => (if day == d then dur else 0) + dayORLoad d ss ds",
        "  | _, _ => 0",
        "",
        "def dayBedLoad (d : Nat) : List (Nat × Nat) → List Nat → Nat",
        "  | (_, los) :: ss, day :: ds =>",
        "      (if day ≤ d ∧ d < day + los then 1 else 0) + dayBedLoad d ss ds",
        "  | _, _ => 0",
        "",
        "def allDaysInRange (nDays : Nat) : List Nat → Bool",
        "  | [] => true",
        "  | d :: ds => decide (d < nDays) && allDaysInRange nDays ds",
        "",
        "def checkDays (inst : ORInstance) (sched : List Nat) : Nat → Bool",
        "  | 0 => true",
        "  | k + 1 =>",
        "      let d := k",
        "      let eOR := inst.emergOR.getD d 0",
        "      let eBed := inst.emergBeds.getD d 0",
        "      let okOR := decide (eOR + dayORLoad d inst.surgeries sched ≤ inst.orRegCap)",
        "      let okBed := decide (eBed + dayBedLoad d inst.surgeries sched ≤ inst.bedCap)",
        "      okOR && okBed && checkDays inst sched k",
        "",
        "def checkZeroCostOptimal (inst : ORInstance) (sched : List Nat) : Bool :=",
        "  decide (sched.length = inst.surgeries.length)",
        "    && allDaysInRange inst.nDays sched",
        "    && checkDays inst sched inst.nDays",
        "",
        "/-- Human-auditable specification: every surgery scheduled within [0, nDays),",
        "    ZERO overtime (load + emergency <= orRegCap), and ZERO bed overflow (beds + emergency <= bedCap).",
        "    Since both overtime and cancellation penalties are non-negative, 0 cost is globally optimal. -/",
        "def ValidZeroCostOptimal (inst : ORInstance) (sched : List Nat) : Prop :=",
        "  sched.length = inst.surgeries.length ∧",
        "  (∀ d ∈ sched, d < inst.nDays) ∧",
        "  (∀ d, d < inst.nDays →",
        "    inst.emergOR.getD d 0 + dayORLoad d inst.surgeries sched ≤ inst.orRegCap ∧",
        "    inst.emergBeds.getD d 0 + dayBedLoad d inst.surgeries sched ≤ inst.bedCap)",
        "",
        "theorem allDaysInRange_sound (nDays : Nat) : ∀ sched,",
        "    allDaysInRange nDays sched = true → ∀ d ∈ sched, d < nDays := by",
        "  intro sched",
        "  induction sched with",
        "  | nil => intro _ d hd; cases hd",
        "  | cons x xs ih =>",
        "    intro h d hd",
        "    simp [allDaysInRange] at h",
        "    cases hd with",
        "    | head => exact h.1",
        "    | tail _ hmem => exact ih h.2 d hmem",
        "",
        "theorem checkDays_sound (inst : ORInstance) (sched : List Nat) : ∀ k,",
        "    checkDays inst sched k = true →",
        "    ∀ d, d < k →",
        "      inst.emergOR.getD d 0 + dayORLoad d inst.surgeries sched ≤ inst.orRegCap ∧",
        "      inst.emergBeds.getD d 0 + dayBedLoad d inst.surgeries sched ≤ inst.bedCap := by",
        "  intro k",
        "  induction k with",
        "  | zero => intro _ d hd; omega",
        "  | succ m ih =>",
        "    intro h d hd",
        "    simp [checkDays] at h",
        "    by_cases hdm : d = m",
        "    · subst hdm; exact ⟨h.1.1, h.1.2⟩",
        "    · exact ih h.2 d (by omega)",
        "",
        "theorem checkZeroCostOptimal_sound (inst : ORInstance) (sched : List Nat) :",
        "    checkZeroCostOptimal inst sched = true → ValidZeroCostOptimal inst sched := by",
        "  intro h",
        "  simp [checkZeroCostOptimal] at h",
        "  exact ⟨h.1.1, allDaysInRange_sound inst.nDays sched h.1.2, checkDays_sound inst sched inst.nDays h.2⟩",
        "",
        "-- ============================================================================",
        "-- Non-Vacuity Sanity Theorems (hostile-reviewer check)",
        "-- ============================================================================",
        "def sanityInst : ORInstance := {",
        "  nDays := 2, orRegCap := 10, bedCap := 2,",
        "  emergOR := [2, 2], emergBeds := [1, 1],",
        "  surgeries := [(6, 1), (6, 1)]",
        "}",
        "",
        "theorem sanity_or_overflow_rejected : checkZeroCostOptimal sanityInst [0, 0] = false := rfl",
        "theorem sanity_bed_overflow_rejected : checkZeroCostOptimal { sanityInst with orRegCap := 20 } [0, 0] = false := rfl",
        "theorem sanity_valid_accepted : ValidZeroCostOptimal sanityInst [0, 1] :=",
        "  checkZeroCostOptimal_sound sanityInst [0, 1] rfl",
        "",
        "-- ============================================================================",
        "-- Certified Global Optimality Proofs for All 5 ARBC Replications (Rep 1..5)",
        "-- ============================================================================",
    ]

    for idx, seed in enumerate(seeds, 1):
        inst = generate_or_instance(seed=seed)
        sol_path = BASE / f"or_bedcap_rep{idx}_arbc.sol"
        sched = parse_schedule(sol_path)
        surgs = [(s["dur"], s["los"]) for s in inst["surgeries"]]
        lines += [
            f"def inst_rep{idx} : ORInstance := {{",
            f"  nDays := {inst['n_days']}, orRegCap := {inst['n_ors'] * inst['RL']}, bedCap := {inst['n_beds']},",
            f"  emergOR := {fmt_nat_list(inst['emerg_or_units'])},",
            f"  emergBeds := {fmt_nat_list(inst['emerg_beds'])},",
            f"  surgeries := {fmt_pair_list(surgs)}",
            "}",
            f"def sched_rep{idx} : List Nat := {fmt_nat_list(sched)}",
            f"theorem arbc_rep{idx}_globally_optimal_zero_cost : ValidZeroCostOptimal inst_rep{idx} sched_rep{idx} :=",
            f"  checkZeroCostOptimal_sound inst_rep{idx} sched_rep{idx} rfl",
            "",
        ]

    lines += [
        "#print axioms checkZeroCostOptimal_sound",
        "#print axioms arbc_rep1_globally_optimal_zero_cost",
        "#print axioms arbc_rep2_globally_optimal_zero_cost",
        "#print axioms arbc_rep3_globally_optimal_zero_cost",
        "#print axioms arbc_rep4_globally_optimal_zero_cost",
        "#print axioms arbc_rep5_globally_optimal_zero_cost",
        "",
        "end ARBC_OperatingRoom_2026",
        "",
    ]

    out_lean = LEAN_DIR / "ARBC_OperatingRoom_2026.lean"
    out_lean.write_text("\n".join(lines), encoding="utf-8")
    print(f"Generated {out_lean} ({len(lines)} lines)")


if __name__ == "__main__":
    main()
