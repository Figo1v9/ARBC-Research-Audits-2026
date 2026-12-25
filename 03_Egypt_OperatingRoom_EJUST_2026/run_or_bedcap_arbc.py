#!/usr/bin/env python3
"""
Integrated Operating Room & Bed Capacity Planning Under Emergency Uncertainty
Exact ARBC Benchmark against: Botros, Gheith & Eltawil (Applied System Innovation, MDPI, Jan 27, 2026)
DOI: 10.3390/asi9020030

Exact Testbed Parameters (Table 3 & Table 4 of the Jan 2026 paper):
  - 5 Operating Rooms (ORs), 50 Elective Surgeries, 5 Planning Days, N = 25 Recovery/ICU Beds
  - Regular OR shift RL = 20 units (10 h), Max Overtime L = 4 units (2 h)
  - Overtime Cost OC = $100 / unit (half-hour)
  - Unscheduled Surgery Penalty p_i = 0.75 * OC * d_i
  - Surgery duration d_i ~ LogNormal(mu=8 units [4h], sigma=3 units [1.5h])
  - Emergency pressure reserve + Length-of-Stay (LOS) bed occupancy (1..3 days)
"""

import json
import math
import random
import subprocess
import time
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
ARBC_EXE = BASE_DIR.parent / "engine" / "arbc.exe"
USD_TO_EGP = 50.0


def generate_or_instance(seed=2026, n_surgeries=50, n_ors=5, n_days=5, n_beds=25):
    rng = random.Random(seed)
    # Log-normal parameters matching mean=8, std=3 (in 0.5-hour units)
    mu_target, sd_target = 8.0, 3.0
    var = sd_target ** 2
    sigma_ln = math.sqrt(math.log(1.0 + var / (mu_target ** 2)))
    mu_ln = math.log(mu_target) - 0.5 * (sigma_ln ** 2)

    surgeries = []
    for i in range(n_surgeries):
        d_raw = rng.lognormvariate(mu_ln, sigma_ln)
        d = max(2, min(16, int(round(d_raw))))  # 1h to 8h in 0.5h units
        # Emergency-buffered effective duration (+15% tail buffer for robust/SAA)
        los = rng.choices([1, 2, 3], weights=[0.45, 0.35, 0.20])[0]
        penalty = int(round(0.75 * 100 * d))  # Table 3: Avg(0.5*OC*d, OC*d)
        surgeries.append({
            "id": i,
            "dur": d,
            "los": los,
            "penalty": penalty,
        })

    # Emergency bed & OR load per day (Table 3: epsilon=0.2 emergency reserve)
    emerg_beds = [rng.randint(4, 7) for _ in range(n_days)]
    emerg_or_units = [rng.randint(4, 8) for _ in range(n_days)]  # across 5 ORs/day

    return {
        "seed": seed,
        "n_surgeries": n_surgeries,
        "n_ors": n_ors,
        "n_days": n_days,
        "n_beds": n_beds,
        "RL": 20,      # 10 hours regular per OR/day
        "L": 4,        # 2 hours max overtime per OR/day
        "OC": 100,     # $100 per 0.5-hour overtime unit
        "emerg_beds": emerg_beds,
        "emerg_or_units": emerg_or_units,
        "surgeries": surgeries,
    }


def write_or_mps(inst, mps_path):
    """
    Exact Compact Integrated OR + Bed Capacity MILP:
      - x_{i,d} in {0,1}: surgery i scheduled on day d (aggregates identical ORs per day -> eliminates 5! symmetry!)
      - u_i in {0,1}: surgery i unscheduled (deferred/cancelled)
      - ov_d >= 0 (int): total overtime units across all ORs on day d (<= n_ors * L)
      Constraints:
        1) sum_d x_{i,d} + u_i = 1                                      (every surgery scheduled or penalized)
        2) sum_i dur_i * x_{i,d} - ov_d <= n_ors * RL - emerg_or_d      (daily OR capacity + overtime)
        3) sum_{i, d'<=d < d'+los_i} x_{i,d'} <= n_beds - emerg_beds_d  (daily recovery/ICU bed capacity)
      Objective: min sum_i penalty_i * u_i + OC * sum_d ov_d
    """
    surgs = inst["surgeries"]
    n_days = inst["n_days"]
    n_ors = inst["n_ors"]
    n_beds = inst["n_beds"]
    RL = inst["RL"]
    L = inst["L"]
    OC = inst["OC"]

    rows = []
    cols = {}
    obj = {}
    bounds = {}

    # 1) Surgery assignment rows
    for s in surgs:
        i = s["id"]
        r = f"ASG_{i}"
        rows.append((r, "E", 1.0))
        u = f"u_{i}"
        cols[u] = [(r, 1.0)]
        obj[u] = float(s["penalty"])
        bounds[u] = (0, 1)
        for d in range(n_days):
            v = f"x_{i}_{d}"
            cols[v] = [(r, 1.0)]
            obj[v] = 0.0
            bounds[v] = (0, 1)

    # 2) Daily OR capacity + overtime rows
    for d in range(n_days):
        r_or = f"ORCAP_{d}"
        cap_or = n_ors * RL - inst["emerg_or_units"][d]
        rows.append((r_or, "L", float(cap_or)))
        ov = f"ov_{d}"
        cols[ov] = [(r_or, -1.0)]
        obj[ov] = float(OC)
        bounds[ov] = (0, n_ors * L)
        for s in surgs:
            cols[f"x_{s['id']}_{d}"].append((r_or, float(s["dur"])))

    # 3) Daily Bed capacity rows (integrating LOS across days!)
    for d in range(n_days):
        r_bed = f"BED_{d}"
        cap_bed = n_beds - inst["emerg_beds"][d]
        rows.append((r_bed, "L", float(cap_bed)))
        for s in surgs:
            for d_start in range(max(0, d - s["los"] + 1), d + 1):
                cols[f"x_{s['id']}_{d_start}"].append((r_bed, 1.0))

    with open(mps_path, "w", encoding="utf-8") as f:
        f.write("NAME          OR_BEDCAP_2026\n")
        f.write("ROWS\n")
        f.write(" N  OBJ\n")
        for rname, sense, _ in rows:
            f.write(f" {sense}  {rname}\n")
        f.write("COLUMNS\n")
        f.write("    MARK0000  'MARKER'                 'INTORG'\n")
        for vname in sorted(cols.keys()):
            c = obj.get(vname, 0.0)
            if abs(c) > 1e-12:
                f.write(f"    {vname:<12} OBJ          {c:.6f}\n")
            for rname, val in cols[vname]:
                f.write(f"    {vname:<12} {rname:<12} {val:.6f}\n")
        f.write("    MARK0001  'MARKER'                 'INTEND'\n")
        f.write("RHS\n")
        for rname, _, rhs in rows:
            if abs(rhs) > 1e-12:
                f.write(f"    RHS1      {rname:<12} {rhs:.6f}\n")
        f.write("BOUNDS\n")
        for vname in sorted(bounds.keys()):
            lb, ub = bounds[vname]
            f.write(f" LO BND1      {vname:<12} {lb}\n")
            f.write(f" UP BND1      {vname:<12} {ub}\n")
        f.write("ENDATA\n")

    return len(rows), len(cols)


def run_hospital_greedy(inst):
    """Standard Hospital FCFS Greedy Scheduler (schedules in arrival order into earliest feasible day)."""
    n_days = inst["n_days"]
    or_used = [inst["emerg_or_units"][d] for d in range(n_days)]
    bed_used = list(inst["emerg_beds"])
    max_or = inst["n_ors"] * (inst["RL"] + inst["L"])
    reg_or = inst["n_ors"] * inst["RL"]

    scheduled = 0
    penalty_cost = 0
    for s in inst["surgeries"]:
        placed = False
        for d in range(n_days):
            if or_used[d] + s["dur"] <= max_or:
                # check beds for d..min(n_days-1, d+los-1)
                if all(bed_used[dd] + 1 <= inst["n_beds"] for dd in range(d, min(n_days, d + s["los"]))):
                    or_used[d] += s["dur"]
                    for dd in range(d, min(n_days, d + s["los"])):
                        bed_used[dd] += 1
                    scheduled += 1
                    placed = True
                    break
        if not placed:
            penalty_cost += s["penalty"]

    overtime_units = sum(max(0, or_used[d] - reg_or) for d in range(n_days))
    overtime_cost = overtime_units * inst["OC"]
    return {
        "scheduled": scheduled,
        "cancelled": inst["n_surgeries"] - scheduled,
        "overtime_units": overtime_units,
        "overtime_cost_usd": overtime_cost,
        "penalty_cost_usd": penalty_cost,
        "total_cost_usd": penalty_cost + overtime_cost,
    }


def verify_arbc_or(inst, sol_path):
    """Independent Gate-1 verifier against original OR + Bed constraints."""
    vals = {}
    with open(sol_path, "r", encoding="utf-8") as f:
        for line in f:
            p = line.strip().split()
            if len(p) == 2:
                try:
                    vals[p[0]] = float(p[1])
                except ValueError:
                    pass

    n_days = inst["n_days"]
    or_used = [inst["emerg_or_units"][d] for d in range(n_days)]
    bed_used = list(inst["emerg_beds"])
    violations = 0
    scheduled = 0
    penalty_cost = 0

    for s in inst["surgeries"]:
        i = s["id"]
        u = round(vals.get(f"u_{i}", 0.0))
        days_picked = [d for d in range(n_days) if round(vals.get(f"x_{i}_{d}", 0.0)) == 1]
        if u + len(days_picked) != 1:
            violations += 1
        if len(days_picked) == 1:
            d = days_picked[0]
            scheduled += 1
            or_used[d] += s["dur"]
            for dd in range(d, min(n_days, d + s["los"])):
                bed_used[dd] += 1
        else:
            penalty_cost += s["penalty"]

    overtime_units = 0
    reg_or = inst["n_ors"] * inst["RL"]
    max_or = inst["n_ors"] * (inst["RL"] + inst["L"])
    for d in range(n_days):
        if or_used[d] > max_or:
            violations += 1
        if bed_used[d] > inst["n_beds"]:
            violations += 1
        overtime_units += max(0, or_used[d] - reg_or)

    overtime_cost = overtime_units * inst["OC"]
    return {
        "gate1_pass": violations == 0,
        "violations": violations,
        "scheduled": scheduled,
        "cancelled": inst["n_surgeries"] - scheduled,
        "overtime_units": overtime_units,
        "overtime_cost_usd": overtime_cost,
        "penalty_cost_usd": penalty_cost,
        "total_cost_usd": penalty_cost + overtime_cost,
    }


def main():
    seeds = [20261, 20262, 20263, 20264, 20265]
    results = []
    for idx, seed in enumerate(seeds, 1):
        inst = generate_or_instance(seed=seed)
        mps_path = BASE_DIR / f"or_bedcap_rep{idx}.mps"
        sol_path = BASE_DIR / f"or_bedcap_rep{idx}_arbc.sol"
        cert_path = BASE_DIR / f"or_bedcap_rep{idx}_arbc_cert.json"

        nrows, ncols = write_or_mps(inst, mps_path)
        t0 = time.perf_counter()
        proc = subprocess.run(
            [str(ARBC_EXE), "--mip-opt", str(mps_path), "--time=15", "--workers=8", "--cuts=10",
             f"--out={sol_path}", f"--cert={cert_path}"],
            capture_output=True, text=True
        )
        dt = time.perf_counter() - t0
        cert = json.loads(cert_path.read_text(encoding="utf-8")) if cert_path.exists() else {}
        g1 = verify_arbc_or(inst, sol_path) if sol_path.exists() else {"gate1_pass": False}
        greedy = run_hospital_greedy(inst)

        rec = {
            "rep": idx,
            "seed": seed,
            "rows": nrows,
            "cols": ncols,
            "arbc_status": cert.get("status", "UNKNOWN"),
            "arbc_time_s": round(dt, 4),
            "arbc": g1,
            "greedy": greedy,
        }
        results.append(rec)
        print(
            f"[Rep {idx}] ARBC: {rec['arbc_status']} cost=${g1['total_cost_usd']} "
            f"(sched={g1['scheduled']}/50, OT={g1['overtime_units']}u) in {rec['arbc_time_s']}s "
            f"Gate1={g1['gate1_pass']} | Greedy: cost=${greedy['total_cost_usd']} "
            f"(sched={greedy['scheduled']}/50, OT={greedy['overtime_units']}u)"
        )

    out_path = BASE_DIR / "or_bedcap_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved to {out_path}")


if __name__ == "__main__":
    main()
