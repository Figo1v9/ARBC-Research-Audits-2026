# ARBC Zero-Trust Independent Proof Verification System (Lean 4.36.0)

## Architecture (Zero Trust in the Solver)
This architecture treats `engine/arbc.exe` as **completely UNTRUSTED**. Even if the solver had a subtle bug or were adversarially compromised, it **cannot** pass verification unless the solution is mathematically feasible and globally optimal over the original `.mps` problem.

```
[User's Original .mps] ──► engine/arbc.exe --mip-opt <file.mps> --proof-out=<file.arbcproof>
         │                                          │
         └──────────────► arbc_verify.exe ◄─────────┘
                      (Compiled directly from Lean 4.36.0)
               1. Independently parses <file.mps> in exact rational arithmetic (0 floats)
               2. Proves 100% exact equivalence between .mps and .arbcproof
               3. Executes formally proven `ARBC.Kernel.verifyOptimalCert`
                  (Backed by `master_exact_global_optimum`, 0 sorry, 0 native_decide)
```

## Formal Soundness Theorems (`proofs/ARBC_Independent_Kernel.lean`)
- `ARBC.Kernel.master_verifyOptimalCert_sound`: Standard Lean axioms `[propext, Classical.choice, Quot.sound]` ONLY (`0 sorry`, `0 native_decide`).
- `ARBC.Kernel.master_exact_global_optimum`: Proves mathematically that when `verifyOptimalCert ... 0 = true`, `x*` satisfies every constraint, bound, and integrality rule AND `∀ x, Feasible x → obj(x*) ≤ obj(x)`.

## Verified Real-World Benchmarks (100% Live `MPS_MATCH=EXACT`, `eps=0`)
| Benchmark | Vars / Rows | Proof Tree Nodes | Result |
| :--- | :---: | :---: | :--- |
| Feb 2026 Egypt Water & Crop-Mix LP (25 Crops) | 26 / 2 | 1 (Exact `big.Rat` Dual) | `[LEAN4-ZERO-TRUST-VERIFIED] EXACT_GLOBAL_OPTIMUM (eps=0)` |
| Feb 2026 Egypt Water Pareto (-200M m³) | 26 / 2 | 1 (Exact `big.Rat` Dual) | `[LEAN4-ZERO-TRUST-VERIFIED] EXACT_GLOBAL_OPTIMUM (eps=0)` |
| Egypt Tamween 2026/2027 MILP | 144 / 181 | 521 (Full B&B + Dual/Farkas) | `[LEAN4-ZERO-TRUST-VERIFIED] EXACT_GLOBAL_OPTIMUM (eps=0)` |
| Suez Canal Hub Location Binary MILP | 116 / 117 | 33,093 (Full B&B + Dual/Farkas) | `[LEAN4-ZERO-TRUST-VERIFIED] EXACT_GLOBAL_OPTIMUM (eps=0)` |

## Adversarial Red-Team Tamper Audit (`run_redteam_audit.py`)
**6/6 Attacks Rejected (`exit=1`, `0 holes`):**
1. Solver lies about MPS water RHS (+1 scaled unit) -> `REJECTED (MODEL_MISMATCH_WITH_MPS)`
2. Primal violates water cap by `1.3e-6` -> `REJECTED (primalFeasible=false)`
3. Objective coefficient altered by `-1` -> `REJECTED (MODEL_MISMATCH_WITH_MPS)`
4. Dual multiplier sign flipped on `<=` row -> `REJECTED (proofTreeValid=false)`
5. Illegal B&B branch on continuous variable -> `REJECTED (proofTreeValid=false)`
6. Zeroing 1 dual multiplier inside 521-node MILP tree -> `REJECTED (proofTreeValid=false)`
