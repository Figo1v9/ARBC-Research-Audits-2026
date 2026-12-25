/-
ARBC v6.0 — Formal Lean 4.36.0 Soundness Proofs for Exact MILP Dual Certification:
  1. Neumaier-Shcherbina Safe Dual Lower Bound Soundness (`weak_duality_lower_bound_sound`)
  2. Certified Global Optimality (`certified_global_optimality_sound` & `certified_int_gap_optimality_sound`)
  3. Farkas Infeasibility Certificate Soundness (`farkas_infeasibility_sound`)
  4. Integer Branch-and-Bound Split Certificate Soundness (`branch_split_bound_sound`)
  5. Non-Vacuity Sanity Witnesses (one optimal witness, one Farkas UNSAT witness, one rejected violation)

Zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

namespace ARBC.Dual

/-- Row inequality sense: Le (`<=`), Ge (`>=`), Eq (`=`). -/
inductive Sense where
  | le
  | ge
  | eq
  deriving DecidableEq, Repr

/-- One linear row: `sum_k a_k * x_{idx_k}  sense  rhs`. -/
structure LinRow where
  terms : List (Nat × Int)
  sense : Sense
  rhs   : Int

/-- Variable box bound: `lb <= x_j <= ub`. -/
structure VarBound where
  lb : Int
  ub : Int

/-- Complete exact integer-scaled MILP model (`min sum c_j x_j` s.t. rows and bounds). -/
structure MILPModel where
  obj    : List (Nat × Int)
  rows   : List LinRow
  bounds : List (Nat × VarBound)

/-- Evaluate a sparse linear expression `sum (idx, coef) * x idx`. -/
def evalLin (x : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (j, a) :: rest => a * x j + evalLin x rest

/-- Check if assignment `x` satisfies one linear row. -/
def satRow (x : Nat → Int) (r : LinRow) : Prop :=
  match r.sense with
  | .le => evalLin x r.terms ≤ r.rhs
  | .ge => evalLin x r.terms ≥ r.rhs
  | .eq => evalLin x r.terms = r.rhs

/-- Check if assignment `x` satisfies all rows. -/
def satRows (x : Nat → Int) : List LinRow → Prop
  | [] => True
  | r :: rest => satRow x r ∧ satRows x rest

/-- Check if assignment `x` satisfies all variable box bounds. -/
def satBounds (x : Nat → Int) : List (Nat × VarBound) → Prop
  | [] => True
  | (j, b) :: rest => (b.lb ≤ x j ∧ x j ≤ b.ub) ∧ satBounds x rest

/-- Full primal feasibility specification. -/
def Feasible (m : MILPModel) (x : Nat → Int) : Prop :=
  satRows x m.rows ∧ satBounds x m.bounds

/-- Sign condition for a dual multiplier `y_i` matching row `r`:
    - `le` (`a^T x <= b`): requires `y <= 0` so `y * (a^T x) >= y * b`
    - `ge` (`a^T x >= b`): requires `y >= 0` so `y * (a^T x) >= y * b`
    - `eq` (`a^T x = b`):  any `y` satisfies `y * (a^T x) = y * b` -/
def validDualSign (y : Int) (s : Sense) : Prop :=
  match s with
  | .le => y ≤ 0
  | .ge => y ≥ 0
  | .eq => True

def validDualSigns : List Int → List LinRow → Prop
  | [], [] => True
  | y :: ys, r :: rs => validDualSign y r.sense ∧ validDualSigns ys rs
  | _, _ => False

-- ============================================================================
-- Helper arithmetic lemmas
-- ============================================================================

private theorem mul_evalLin (k : Int) (x : Nat → Int) (ts : List (Nat × Int)) :
    k * evalLin x ts = evalLin x (ts.map fun p => (p.1, k * p.2)) := by
  induction ts with
  | nil => simp [evalLin]
  | cons p rest ih =>
    simp only [evalLin, List.map_cons, Int.mul_add, ← Int.mul_assoc, ih]

/-- Core row inequality: if `x` satisfies `r` and `y` has valid sign for `r.sense`,
    then `y * r.rhs <= y * evalLin x r.terms`. -/
theorem dual_row_ge (x : Nat → Int) (y : Int) (r : LinRow)
    (hSat : satRow x r) (hSign : validDualSign y r.sense) :
    y * r.rhs ≤ y * evalLin x r.terms := by
  cases hs : r.sense with
  | le =>
    simp only [satRow, hs] at hSat
    simp only [validDualSign, hs] at hSign
    have h1 : (-y) ≥ 0 := by omega
    have h2 : (-y) * evalLin x r.terms ≤ (-y) * r.rhs := Int.mul_le_mul_of_nonneg_left hSat h1
    have h3 : (-y) * evalLin x r.terms = -(y * evalLin x r.terms) := by rw [Int.neg_mul]
    have h4 : (-y) * r.rhs = -(y * r.rhs) := by rw [Int.neg_mul]
    omega
  | ge =>
    simp only [satRow, hs] at hSat
    simp only [validDualSign, hs] at hSign
    exact Int.mul_le_mul_of_nonneg_left hSat hSign
  | eq =>
    simp only [satRow, hs] at hSat
    rw [hSat]
    exact Int.le_refl _

/-- Sum of `y_i * rhs_i`. -/
def dualRhsSum : List Int → List LinRow → Int
  | y :: ys, r :: rs => y * r.rhs + dualRhsSum ys rs
  | _, _ => 0

/-- Sum of `y_i * (A_i x)`. -/
def dualLhsSum (x : Nat → Int) : List Int → List LinRow → Int
  | y :: ys, r :: rs => y * evalLin x r.terms + dualLhsSum x ys rs
  | _, _ => 0

theorem dual_rows_sum_ge (x : Nat → Int) :
    ∀ (ys : List Int) (rs : List LinRow),
      satRows x rs → validDualSigns ys rs →
      dualRhsSum ys rs ≤ dualLhsSum x ys rs
  | [], [], _, _ => by simp [dualRhsSum, dualLhsSum]
  | y :: ys, r :: rs, ⟨hSat, hRest⟩, ⟨hSign, hSignRest⟩ => by
    simp only [dualRhsSum, dualLhsSum]
    have hHead := dual_row_ge x y r hSat hSign
    have hTail := dual_rows_sum_ge x ys rs hRest hSignRest
    omega
  | [], _ :: _, _, h => by simp [validDualSigns] at h
  | _ :: _, [], _, h => by simp [validDualSigns] at h

/-- Coefficient of variable `j` in a sparse linear list. -/
def coeffOf (j : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (k, a) :: rest => (if k == j then a else 0) + coeffOf j rest

/-- Dual transpose entry `(A^T y)_j = sum_i y_i * A_{i,j}`. -/
def dualColDot (j : Nat) : List Int → List LinRow → Int
  | y :: ys, r :: rs => y * coeffOf j r.terms + dualColDot j ys rs
  | _, _ => 0

/-- Exact reduced cost of variable `j`: `r_j = c_j - (A^T y)_j`. -/
def reducedCost (m : MILPModel) (ys : List Int) (j : Nat) : Int :=
  coeffOf j m.obj - dualColDot j ys m.rows

/-- Neumaier-Shcherbina safe term bound for `r_j * x_j` given `lb <= x_j <= ub`. -/
def boundTerm (r lb ub : Int) : Int :=
  if r ≥ 0 then r * lb else r * ub

theorem boundTerm_le (r lb ub xv : Int) (hl : lb ≤ xv) (hu : xv ≤ ub) :
    boundTerm r lb ub ≤ r * xv := by
  unfold boundTerm
  split
  · rename_i hr
    exact Int.mul_le_mul_of_nonneg_left hl hr
  · rename_i hr
    have hneg : (-r) ≥ 0 := by omega
    have h1 : (-r) * xv ≤ (-r) * ub := Int.mul_le_mul_of_nonneg_left hu hneg
    have h2 : (-r) * xv = -(r * xv) := by rw [Int.neg_mul]
    have h3 : (-r) * ub = -(r * ub) := by rw [Int.neg_mul]
    omega

/-- Sum of `boundTerm (r_j) lb_j ub_j` over all bounded variables. -/
def sumBoundTerms (m : MILPModel) (ys : List Int) : List (Nat × VarBound) → Int
  | [] => 0
  | (j, b) :: rest => boundTerm (reducedCost m ys j) b.lb b.ub + sumBoundTerms m ys rest

/-- Sum of `reducedCost(j) * x_j` over the listed variables. -/
def sumReduced (m : MILPModel) (ys : List Int) (x : Nat → Int) : List (Nat × VarBound) → Int
  | [] => 0
  | (j, _) :: rest => reducedCost m ys j * x j + sumReduced m ys x rest

theorem sumBoundTerms_le_sumReduced (m : MILPModel) (ys : List Int) (x : Nat → Int) :
    ∀ (bs : List (Nat × VarBound)),
      satBounds x bs →
      sumBoundTerms m ys bs ≤ sumReduced m ys x bs
  | [], _ => by simp [sumBoundTerms, sumReduced]
  | (j, b) :: rest, ⟨⟨hl, hu⟩, hRest⟩ => by
    simp only [sumBoundTerms, sumReduced]
    have h1 := boundTerm_le (reducedCost m ys j) b.lb b.ub (x j) hl hu
    have h2 := sumBoundTerms_le_sumReduced m ys x rest hRest
    omega

-- ============================================================================
-- Exact decomposition of linear expressions over distinct variable lists
-- ============================================================================

/-- Check that every variable index appearing in a sparse list is contained in `vars`. -/
def allVarsIn (vars : List Nat) (ts : List (Nat × Int)) : Prop :=
  ∀ p ∈ ts, p.1 ∈ vars

private theorem map_zero_sum (vs : List Nat) : (vs.map fun _ => (0 : Int)).sum = 0 := by
  induction vs with
  | nil => simp
  | cons _ rest ih => simp [ih]

private theorem evalLin_eq_sum_coeffs (x : Nat → Int) :
    ∀ (vars : List Nat) (ts : List (Nat × Int)),
      vars.Nodup → allVarsIn vars ts →
      evalLin x ts = (vars.map fun j => coeffOf j ts * x j).sum := by
  intro vars ts hNodup hIn
  induction ts with
  | nil =>
    simp only [evalLin]
    have hzero : (vars.map fun j => coeffOf j [] * x j).sum = 0 := by
      simp only [coeffOf, Int.zero_mul]
      exact map_zero_sum vars
    exact hzero.symm
  | cons p rest ih =>
    have hInRest : allVarsIn vars rest := fun q hq => hIn q (List.mem_cons_of_mem p hq)
    have hpMem : p.1 ∈ vars := hIn p (List.mem_cons_self ..)
    have hIh := ih hInRest
    simp only [evalLin, hIh]
    suffices hSplit : ∀ (vs : List Nat), vs.Nodup →
        (vs.map fun j => coeffOf j (p :: rest) * x j).sum =
        (if p.1 ∈ vs then p.2 * x p.1 else 0) + (vs.map fun j => coeffOf j rest * x j).sum by
      have hs := hSplit vars hNodup
      simp only [hpMem, ↓reduceIte] at hs
      exact hs.symm
    intro vs hnd
    induction vs with
    | nil => simp
    | cons v vrest ihvs =>
      have ⟨hvNotIn, hndRest⟩ := List.nodup_cons.mp hnd
      have htail := ihvs hndRest
      simp only [List.map_cons, List.sum_cons]
      rw [htail]
      simp only [coeffOf, Int.add_mul]
      by_cases hveq : p.1 = v
      · subst hveq
        simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons_self, hvNotIn]
        omega
      · have hbeq : (p.1 == v) = false := beq_false_of_ne hveq
        have hmem : (p.1 ∈ v :: vrest) ↔ (p.1 ∈ vrest) := by simp [hveq]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, Int.zero_add, hmem]
        omega

private theorem dualLhs_eq_sum_colDot (x : Nat → Int) (vars : List Nat) (hNodup : vars.Nodup) :
    ∀ (ys : List Int) (rs : List LinRow),
      ys.length = rs.length →
      (∀ r ∈ rs, allVarsIn vars r.terms) →
      dualLhsSum x ys rs = (vars.map fun j => dualColDot j ys rs * x j).sum := by
  intro ys rs hlen hIn
  induction ys generalizing rs with
  | nil =>
    cases rs with
    | nil =>
      simp only [dualLhsSum]
      have hz : (vars.map fun j => dualColDot j [] [] * x j).sum = 0 := by
        simp only [dualColDot, Int.zero_mul]
        exact map_zero_sum vars
      exact hz.symm
    | cons _ _ => simp at hlen
  | cons y yrest ih =>
    cases rs with
    | nil => simp at hlen
    | cons r rrest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hrIn : allVarsIn vars r.terms := hIn r (List.mem_cons_self ..)
      have hRestIn : ∀ r' ∈ rrest, allVarsIn vars r'.terms := fun r' hr' => hIn r' (List.mem_cons_of_mem r hr')
      have hHead := evalLin_eq_sum_coeffs x vars r.terms hNodup hrIn
      have hTail := ih rrest hlen hRestIn
      simp only [dualLhsSum, hHead, hTail]
      clear hHead hTail ih hrIn hRestIn hIn hNodup hlen
      induction vars with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.sum_cons]
        rw [Int.mul_add, ← ihv]
        simp only [dualColDot, Int.add_mul, ← Int.mul_assoc]
        omega

private theorem sumReduced_eq_obj_minus_dual (m : MILPModel) (ys : List Int) (x : Nat → Int)
    (hLen : ys.length = m.rows.length)
    (hNodup : (m.bounds.map Prod.fst).Nodup)
    (hObjIn : allVarsIn (m.bounds.map Prod.fst) m.obj)
    (hRowsIn : ∀ r ∈ m.rows, allVarsIn (m.bounds.map Prod.fst) r.terms) :
    evalLin x m.obj - dualLhsSum x ys m.rows = sumReduced m ys x m.bounds := by
  have hObj := evalLin_eq_sum_coeffs x (m.bounds.map Prod.fst) m.obj hNodup hObjIn
  have hDual := dualLhs_eq_sum_colDot x (m.bounds.map Prod.fst) hNodup ys m.rows hLen hRowsIn
  rw [hObj, hDual, List.map_map, List.map_map]
  clear hObj hDual hObjIn hRowsIn hNodup hLen
  induction m.bounds with
  | nil => simp [sumReduced]
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, sumReduced, reducedCost, Int.sub_mul]
    omega

-- ============================================================================
-- MAIN CERTIFIED THEOREMS (THE ZERO-HEADPHONES GUARANTEE)
-- ============================================================================

/-- Complete Neumaier-Shcherbina Safe Dual Lower Bound for any MILP model and any dual vector `ys`. -/
def safeDualLB (m : MILPModel) (ys : List Int) : Int :=
  dualRhsSum ys m.rows + sumBoundTerms m ys m.bounds

/-- Structural well-formedness: all variables in objective & rows have explicit box bounds (no duplicates). -/
def WellFormed (m : MILPModel) : Prop :=
  (m.bounds.map Prod.fst).Nodup ∧
  allVarsIn (m.bounds.map Prod.fst) m.obj ∧
  (∀ r ∈ m.rows, allVarsIn (m.bounds.map Prod.fst) r.terms)

/-- THEOREM 1 (Weak Duality / Neumaier-Shcherbina Safe Dual Bound):
    For EVERY feasible assignment `x` and EVERY sign-valid dual certificate `ys`,
    `safeDualLB m ys <= evalLin x m.obj`.
    No feasible solution anywhere in the search space can ever beat `safeDualLB m ys`! -/
theorem weak_duality_lower_bound_sound (m : MILPModel) (ys : List Int) (x : Nat → Int)
    (hWF : WellFormed m)
    (hLen : ys.length = m.rows.length)
    (hSign : validDualSigns ys m.rows)
    (hFeas : Feasible m x) :
    safeDualLB m ys ≤ evalLin x m.obj := by
  have h1 := dual_rows_sum_ge x ys m.rows hFeas.1 hSign
  have h2 := sumBoundTerms_le_sumReduced m ys x m.bounds hFeas.2
  have h3 := sumReduced_eq_obj_minus_dual m ys x hLen hWF.1 hWF.2.1 hWF.2.2
  unfold safeDualLB
  omega

/-- THEOREM 2 (Certified Global Optimality):
    If `xStar` is feasible AND `safeDualLB m ys = evalLin xStar m.obj`, then
    `xStar` is PROVABLY GLOBALLY OPTIMAL over ALL feasible solutions! -/
theorem certified_global_optimality_sound (m : MILPModel) (ys : List Int) (xStar : Nat → Int)
    (hWF : WellFormed m)
    (hLen : ys.length = m.rows.length)
    (hSign : validDualSigns ys m.rows)
    (_hFeasStar : Feasible m xStar)
    (hMatch : safeDualLB m ys = evalLin xStar m.obj) :
    ∀ x : Nat → Int, Feasible m x → evalLin xStar m.obj ≤ evalLin x m.obj := by
  intro x hFeas
  have hLB := weak_duality_lower_bound_sound m ys x hWF hLen hSign hFeas
  omega

/-- THEOREM 2b (Scaled Integer Gap Optimality):
    When the dual certificate is scaled by `S > 0` (`ys` proves `safeDualLB > S * obj* - S`),
    for ANY integer-objective feasible `x`, `obj* <= evalLin x m.obj`! -/
theorem certified_int_gap_optimality_sound (m : MILPModel) (ys : List Int) (xStar : Nat → Int)
    (S : Int) (hS : S > 0)
    (hScaled : ∀ x : Nat → Int, Feasible m x → safeDualLB m ys ≤ S * evalLin x m.obj)
    (hStrict : S * evalLin xStar m.obj - S < safeDualLB m ys) :
    ∀ x : Nat → Int, Feasible m x → evalLin xStar m.obj ≤ evalLin x m.obj := by
  intro x hFeas
  have h1 := hScaled x hFeas
  have h2 : S * evalLin xStar m.obj - S < S * evalLin x m.obj := Int.lt_of_lt_of_le hStrict h1
  have h3 : S * (evalLin xStar m.obj - evalLin x m.obj) < S := by
    have : S * (evalLin xStar m.obj - evalLin x m.obj) = S * evalLin xStar m.obj - S * evalLin x m.obj :=
      Int.mul_sub S (evalLin xStar m.obj) (evalLin x m.obj)
    omega
  by_cases hle : evalLin xStar m.obj ≤ evalLin x m.obj
  · exact hle
  · have hge1 : evalLin xStar m.obj - evalLin x m.obj ≥ 1 := by omega
    have hmul : S * 1 ≤ S * (evalLin xStar m.obj - evalLin x m.obj) :=
      Int.mul_le_mul_of_nonneg_left hge1 (by omega)
    omega

/-- THEOREM 3 (Farkas Infeasibility Certificate):
    On a zero-objective feasibility model (`m.obj = []`), if a sign-valid dual certificate `ys`
    yields `safeDualLB m ys > 0`, then NO feasible solution exists anywhere! -/
theorem farkas_infeasibility_sound (m : MILPModel) (ys : List Int)
    (hZeroObj : m.obj = [])
    (hWF : WellFormed m)
    (hLen : ys.length = m.rows.length)
    (hSign : validDualSigns ys m.rows)
    (hPos : safeDualLB m ys > 0) :
    ¬ ∃ x : Nat → Int, Feasible m x := by
  rintro ⟨x, hFeas⟩
  have hLB := weak_duality_lower_bound_sound m ys x hWF hLen hSign hFeas
  simp only [hZeroObj, evalLin] at hLB
  omega

/-- THEOREM 4 (Integer Branch-and-Bound Split Soundness):
    If every feasible `x` with `x k <= v` has `evalObj >= B`, AND every feasible `x` with `x k >= v + 1`
    has `evalObj >= B`, then EVERY integer feasible `x` has `evalObj >= B`! -/
theorem branch_split_bound_sound (P : (Nat → Int) → Prop) (obj : (Nat → Int) → Int)
    (k : Nat) (v B : Int)
    (hLeft : ∀ x, P x → x k ≤ v → B ≤ obj x)
    (hRight : ∀ x, P x → x k ≥ v + 1 → B ≤ obj x) :
    ∀ x, P x → B ≤ obj x := by
  intro x hx
  by_cases h : x k ≤ v
  · exact hLeft x hx h
  · exact hRight x hx (by omega)

-- ============================================================================
-- NON-VACUITY SANITY WITNESSES (verified strictly in kernel; zero native_decide)
-- ============================================================================

/-- Sanity Model 1: min 3*x0 + 2*x1  s.t.  x0 + x1 >= 3,  0 <= x0 <= 2, 0 <= x1 <= 2.
    Optimal x* = (1, 2) with obj = 7; dual certificate y = [3] gives safeDualLB = 3*3 + 0*0 + (-1)*2 = 7! -/
private def sanityOptModel : MILPModel := {
  obj := [(0, 3), (1, 2)],
  rows := [{ terms := [(0, 1), (1, 1)], sense := .ge, rhs := 3 }],
  bounds := [(0, { lb := 0, ub := 2 }), (1, { lb := 0, ub := 2 })]
}

private def sanityOptX : Nat → Int
  | 0 => 1
  | 1 => 2
  | _ => 0

private def sanityBadX : Nat → Int
  | 0 => 1
  | 1 => 1
  | _ => 0

theorem sanity_optimal_certified :
    ∀ x : Nat → Int, Feasible sanityOptModel x → 7 ≤ evalLin x sanityOptModel.obj := by
  have h := certified_global_optimality_sound sanityOptModel [3] sanityOptX
    (by refine ⟨by decide, ?_, ?_⟩
        · intro p hp; simp [sanityOptModel] at hp; rcases hp with rfl | rfl <;> decide
        · intro r hr; simp [sanityOptModel] at hr; subst hr
          intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
    (by decide)
    (by simp [validDualSigns, validDualSign, sanityOptModel])
    (by simp [Feasible, satRows, satRow, satBounds, sanityOptModel, sanityOptX, evalLin])
    (by decide)
  simpa [sanityOptModel, sanityOptX, evalLin] using h

theorem sanity_infeasible_rejected : ¬ Feasible sanityOptModel sanityBadX := by
  simp [Feasible, satRows, satRow, sanityOptModel, sanityBadX, evalLin]

/-- Sanity Model 2 (Farkas UNSAT): x0 + x1 >= 5 with 0 <= x0 <= 2, 0 <= x1 <= 2.
    Farkas certificate y = [1] gives safeDualLB = 5 + (-1)*2 + (-1)*2 = 1 > 0 => UNSAT! -/
private def sanityUnsatModel : MILPModel := {
  obj := [],
  rows := [{ terms := [(0, 1), (1, 1)], sense := .ge, rhs := 5 }],
  bounds := [(0, { lb := 0, ub := 2 }), (1, { lb := 0, ub := 2 })]
}

theorem sanity_farkas_unsat_certified : ¬ ∃ x : Nat → Int, Feasible sanityUnsatModel x := by
  exact farkas_infeasibility_sound sanityUnsatModel [1] rfl
    (by refine ⟨by decide, ?_, ?_⟩
        · intro p hp; simp [sanityUnsatModel] at hp
        · intro r hr; simp [sanityUnsatModel] at hr; subst hr
          intro p hp; simp at hp; rcases hp with rfl | rfl <;> decide)
    (by decide)
    (by simp [validDualSigns, validDualSign, sanityUnsatModel])
    (by decide)

end ARBC.Dual

#print axioms ARBC.Dual.weak_duality_lower_bound_sound
#print axioms ARBC.Dual.certified_global_optimality_sound
#print axioms ARBC.Dual.certified_int_gap_optimality_sound
#print axioms ARBC.Dual.farkas_infeasibility_sound
#print axioms ARBC.Dual.branch_split_bound_sound
#print axioms ARBC.Dual.sanity_optimal_certified
#print axioms ARBC.Dual.sanity_farkas_unsat_certified
