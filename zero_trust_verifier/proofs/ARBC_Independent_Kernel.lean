import proofs.ARBC_Dual_Optimality

/-!
# ARBC Independent Certified MILP Proof Kernel (Lean 4.36.0)
## Zero-Trust, Zero-`sorry`, Zero-`native_decide` Independent Verifier

Treats the solver (`engine/arbc.exe`) as completely UNTRUSTED.
Verifies ANY scaled-rational Linear Program (LP) or Mixed-Integer Linear Program (MILP)
independently against the ORIGINAL constraint matrix `(A, b, c, lb, ub, isInt)` using:
  1. Exact Primal Feasibility & Integrality check (`checkPrimalFeasible`)
  2. Exact Neumaier-Shcherbina Scaled Weak-Duality leaf check (`dualBound`)
  3. Exact Farkas Infeasibility leaf check (`farkas`)
  4. Recursive VIPR-style Integer Branch-and-Bound Proof Tree (`branch`)

Master Soundness Theorem (`master_verifyOptimalCert_sound`):
  If `verifyOptimalCert m Sx xVals tree eps = true`, then:
    (a) `xVals` is mathematically feasible for EVERY constraint, bound, and integrality rule of `m`; AND
    (b) For EVERY feasible point `x` in the entire search space:
        `obj(xVals) - eps <= obj(x)` (when `eps = 0`: PROVABLY GLOBALLY OPTIMAL!).

Standard Lean axioms `[propext, Classical.choice, Quot.sound]` ONLY (zero `sorry`, zero `native_decide`).
-/

namespace ARBC.Kernel

open ARBC.Dual

/-- Variable specification: index, lower bound, upper bound (in `Sx` units), and integrality flag. -/
structure VarSpec where
  idx   : Nat
  lb    : Int
  ub    : Int
  isInt : Bool
  deriving DecidableEq, Repr

/-- Complete exact scaled-rational MILP model (all coefficients & bounds are exact integers;
    continuous/integer variables `x_j` are represented in units of `1 / Sx` for `Sx > 0`,
    so integer variables MUST satisfy `Sx ∣ x_j`). -/
structure MILPCertModel where
  obj  : List (Nat × Int)
  rows : List LinRow
  vars : List VarSpec

/-- Project `MILPCertModel` + a node-local box `bs` into `ARBC.Dual.MILPModel`. -/
def toDualModel (m : MILPCertModel) (bs : List (Nat × VarBound)) : MILPModel :=
  { obj := m.obj, rows := m.rows, bounds := bs }

/-- Extract the root box bounds from `m.vars`. -/
def rootBounds (m : MILPCertModel) : List (Nat × VarBound) :=
  m.vars.map fun v => (v.idx, { lb := v.lb, ub := v.ub })

/-- Lookup value of variable `j` from a dense list `xVals` (0 if out of range). -/
def lookupX (xVals : List Int) (j : Nat) : Int :=
  xVals.getD j 0

/-- Integrality predicate: every variable with `isInt = true` must be divisible by `Sx` (`x j % Sx = 0`). -/
def satIntegrality (Sx : Int) (x : Nat → Int) : List VarSpec → Prop
  | [] => True
  | v :: rest => (v.isInt = true → x v.idx % Sx = 0) ∧ satIntegrality Sx x rest

/-- Complete Mixed-Integer Feasibility in a node box `bs`. -/
def FeasibleInBox (m : MILPCertModel) (bs : List (Nat × VarBound)) (Sx : Int) (x : Nat → Int) : Prop :=
  Feasible (toDualModel m bs) x ∧ satIntegrality Sx x m.vars

/-- Complete Mixed-Integer Feasibility at the root model. -/
def FeasibleRoot (m : MILPCertModel) (Sx : Int) (x : Nat → Int) : Prop :=
  FeasibleInBox m (rootBounds m) Sx x

-- ============================================================================
-- 1. Executable Boolean Checkers (with Formal Soundness Proofs)
-- ============================================================================

def checkAllVarsIn (varIds : List Nat) (ts : List (Nat × Int)) : Bool :=
  ts.all fun p => varIds.contains p.1

theorem checkAllVarsIn_sound (varIds : List Nat) (ts : List (Nat × Int))
    (h : checkAllVarsIn varIds ts = true) : allVarsIn varIds ts := by
  intro p hp
  unfold checkAllVarsIn at h
  have h1 := List.all_eq_true.mp h p hp
  exact List.contains_iff_mem.mp h1

def checkNodup : List Nat → Bool
  | [] => true
  | a :: rest => !(rest.contains a) && checkNodup rest

theorem checkNodup_sound : ∀ (l : List Nat), checkNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    simp only [checkNodup, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hNotMem : a ∉ rest := by
      intro hMem
      have hc : rest.contains a = true := List.contains_iff_mem.mpr hMem
      rw [hc] at h
      cases h.1
    exact List.nodup_cons.mpr ⟨hNotMem, checkNodup_sound rest h.2⟩

def checkWellFormed (m : MILPCertModel) (bs : List (Nat × VarBound)) : Bool :=
  let ids := bs.map Prod.fst
  checkNodup ids &&
  checkAllVarsIn ids m.obj &&
  m.rows.all (fun r => checkAllVarsIn ids r.terms)

theorem checkWellFormed_sound (m : MILPCertModel) (bs : List (Nat × VarBound))
    (h : checkWellFormed m bs = true) : WellFormed (toDualModel m bs) := by
  unfold checkWellFormed at h
  simp only [Bool.and_eq_true] at h
  refine ⟨checkNodup_sound _ h.1.1, checkAllVarsIn_sound _ _ h.1.2, ?_⟩
  intro r hr
  exact checkAllVarsIn_sound _ _ (List.all_eq_true.mp h.2 r hr)

def checkSatRow (x : Nat → Int) (r : LinRow) : Bool :=
  let v := evalLin x r.terms
  match r.sense with
  | .le => decide (v ≤ r.rhs)
  | .ge => decide (v ≥ r.rhs)
  | .eq => decide (v = r.rhs)

theorem checkSatRow_sound (x : Nat → Int) (r : LinRow) (h : checkSatRow x r = true) : satRow x r := by
  unfold checkSatRow at h
  unfold satRow
  cases hs : r.sense <;> simp only [hs] at h ⊢ <;> exact of_decide_eq_true h

def checkSatRows (x : Nat → Int) : List LinRow → Bool
  | [] => true
  | r :: rest => checkSatRow x r && checkSatRows x rest

theorem checkSatRows_sound (x : Nat → Int) : ∀ (rs : List LinRow), checkSatRows x rs = true → satRows x rs
  | [], _ => trivial
  | r :: rest, h => by
    simp only [checkSatRows, Bool.and_eq_true] at h
    exact ⟨checkSatRow_sound x r h.1, checkSatRows_sound x rest h.2⟩

def checkSatBounds (x : Nat → Int) : List (Nat × VarBound) → Bool
  | [] => true
  | (j, b) :: rest => decide (b.lb ≤ x j) && decide (x j ≤ b.ub) && checkSatBounds x rest

theorem checkSatBounds_sound (x : Nat → Int) :
    ∀ (bs : List (Nat × VarBound)), checkSatBounds x bs = true → satBounds x bs
  | [], _ => trivial
  | (j, b) :: rest, h => by
    simp only [checkSatBounds, Bool.and_eq_true] at h
    exact ⟨⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2⟩, checkSatBounds_sound x rest h.2⟩

def checkSatIntegrality (Sx : Int) (x : Nat → Int) : List VarSpec → Bool
  | [] => true
  | v :: rest => (if v.isInt then decide (x v.idx % Sx = 0) else true) && checkSatIntegrality Sx x rest

theorem checkSatIntegrality_sound (Sx : Int) (x : Nat → Int) :
    ∀ (vs : List VarSpec), checkSatIntegrality Sx x vs = true → satIntegrality Sx x vs
  | [], _ => trivial
  | v :: rest, h => by
    simp only [checkSatIntegrality, Bool.and_eq_true] at h
    refine ⟨?_, checkSatIntegrality_sound Sx x rest h.2⟩
    intro hInt
    simp only [hInt, ↓reduceIte] at h
    exact of_decide_eq_true h.1

/-- Full executable Primal Feasibility + Bounds + Integrality checker. -/
def checkPrimalFeasible (m : MILPCertModel) (Sx : Int) (xVals : List Int) : Bool :=
  let x := lookupX xVals
  decide (Sx > 0) &&
  checkSatRows x m.rows &&
  checkSatBounds x (rootBounds m) &&
  checkSatIntegrality Sx x m.vars

theorem checkPrimalFeasible_sound (m : MILPCertModel) (Sx : Int) (xVals : List Int)
    (h : checkPrimalFeasible m Sx xVals = true) : FeasibleRoot m Sx (lookupX xVals) := by
  unfold checkPrimalFeasible at h
  simp only [Bool.and_eq_true] at h
  exact ⟨⟨checkSatRows_sound _ _ h.1.1.2, checkSatBounds_sound _ _ h.1.2⟩,
         checkSatIntegrality_sound _ _ _ h.2⟩

-- ============================================================================
-- 2. Scaled Dual Sign & Scaled Safe Lower Bound Soundness
-- ============================================================================

def checkDualSign (y : Int) (s : Sense) : Bool :=
  match s with
  | .le => decide (y ≤ 0)
  | .ge => decide (y ≥ 0)
  | .eq => true

def checkDualSigns : List Int → List LinRow → Bool
  | [], [] => true
  | y :: ys, r :: rs => checkDualSign y r.sense && checkDualSigns ys rs
  | _, _ => false

theorem checkDualSigns_sound :
    ∀ (ys : List Int) (rs : List LinRow),
      checkDualSigns ys rs = true → validDualSigns ys rs ∧ ys.length = rs.length
  | [], [], _ => ⟨trivial, rfl⟩
  | y :: ys, r :: rs, h => by
    simp only [checkDualSigns, Bool.and_eq_true] at h
    have ⟨hRestSign, hRestLen⟩ := checkDualSigns_sound ys rs h.2
    refine ⟨⟨?_, hRestSign⟩, by simp [hRestLen]⟩
    unfold checkDualSign at h
    unfold validDualSign
    cases hs : r.sense with
    | le => simp only [hs] at h ⊢; exact of_decide_eq_true h.1
    | ge => simp only [hs] at h ⊢; exact of_decide_eq_true h.1
    | eq => trivial
  | [], _ :: _, h => by simp [checkDualSigns] at h
  | _ :: _, [], h => by simp [checkDualSigns] at h

/-- Scale objective coefficients by `Sy > 0` so arbitrary rational dual multipliers `y / Sy`
    can be checked in 100% exact integer arithmetic without a single float! -/
def scaleTerms (Sy : Int) (ts : List (Nat × Int)) : List (Nat × Int) :=
  ts.map fun p => (p.1, Sy * p.2)

private theorem evalLin_scaleTerms (Sy : Int) (x : Nat → Int) :
    ∀ (ts : List (Nat × Int)), evalLin x (scaleTerms Sy ts) = Sy * evalLin x ts
  | [] => by simp [scaleTerms, evalLin]
  | (j, a) :: rest => by
    simp only [scaleTerms, List.map_cons, evalLin]
    have ih := evalLin_scaleTerms Sy x rest
    simp only [scaleTerms] at ih
    rw [ih, Int.mul_add, Int.mul_assoc]

private theorem allVarsIn_scaleTerms (Sy : Int) (ids : List Nat) (ts : List (Nat × Int))
    (h : allVarsIn ids ts) : allVarsIn ids (scaleTerms Sy ts) := by
  intro p hp
  unfold scaleTerms at hp
  rw [List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact h q hq

/-- Scaled Neumaier-Shcherbina Dual Bound check:
    Checks `Sy > 0`, `validDualSigns ys m.rows`, and `safeDualLB (scaled obj by Sy) ys >= Sy * target`. -/
def checkDualBoundLeaf (m : MILPCertModel) (bs : List (Nat × VarBound))
    (target : Int) (Sy : Int) (ys : List Int) : Bool :=
  let dmScaled : MILPModel := { obj := scaleTerms Sy m.obj, rows := m.rows, bounds := bs }
  decide (Sy > 0) &&
  checkDualSigns ys m.rows &&
  decide (Sy * target ≤ safeDualLB dmScaled ys)

theorem checkDualBoundLeaf_sound (m : MILPCertModel) (bs : List (Nat × VarBound))
    (target Sy : Int) (ys : List Int)
    (hWF : WellFormed (toDualModel m bs))
    (hCheck : checkDualBoundLeaf m bs target Sy ys = true) :
    ∀ x : Nat → Int, Feasible (toDualModel m bs) x → target ≤ evalLin x m.obj := by
  unfold checkDualBoundLeaf at hCheck
  simp only [Bool.and_eq_true] at hCheck
  have hSy : Sy > 0 := of_decide_eq_true hCheck.1.1
  have ⟨hSign, hLen⟩ := checkDualSigns_sound ys m.rows hCheck.1.2
  let dmScaled : MILPModel := { obj := scaleTerms Sy m.obj, rows := m.rows, bounds := bs }
  have hBound : Sy * target ≤ safeDualLB dmScaled ys := of_decide_eq_true hCheck.2
  intro x hFeas
  have hWFScaled : WellFormed dmScaled := ⟨hWF.1, allVarsIn_scaleTerms Sy _ m.obj hWF.2.1, hWF.2.2⟩
  have hWeak := weak_duality_lower_bound_sound dmScaled ys x hWFScaled hLen hSign hFeas
  have hScaleEq : evalLin x dmScaled.obj = Sy * evalLin x m.obj := evalLin_scaleTerms Sy x m.obj
  have hProd : Sy * target ≤ Sy * evalLin x m.obj := by omega
  by_cases hle : target ≤ evalLin x m.obj
  · exact hle
  · have hgt : evalLin x m.obj + 1 ≤ target := by omega
    have hmul : Sy * (evalLin x m.obj + 1) ≤ Sy * target := Int.mul_le_mul_of_nonneg_left hgt (by omega)
    have hdist : Sy * (evalLin x m.obj + 1) = Sy * evalLin x m.obj + Sy := by rw [Int.mul_add, Int.mul_one]
    omega

/-- Integer-Objective Scaled Dual Bound check (sound for ANY integer-valued `evalLin x m.obj`):
    Checks `Sy > 0`, `validDualSigns ys m.rows`, and `Sy * (target - 1) < safeDualLB (scaled obj by Sy) ys`,
    which strictly implies `target <= evalLin x m.obj` over all integer-valued objectives! -/
def checkDualBoundIntLeaf (m : MILPCertModel) (bs : List (Nat × VarBound))
    (target : Int) (Sy : Int) (ys : List Int) : Bool :=
  let dmScaled : MILPModel := { obj := scaleTerms Sy m.obj, rows := m.rows, bounds := bs }
  decide (Sy > 0) &&
  checkDualSigns ys m.rows &&
  decide (Sy * (target - 1) < safeDualLB dmScaled ys)

theorem checkDualBoundIntLeaf_sound (m : MILPCertModel) (bs : List (Nat × VarBound))
    (target Sy : Int) (ys : List Int)
    (hWF : WellFormed (toDualModel m bs))
    (hCheck : checkDualBoundIntLeaf m bs target Sy ys = true) :
    ∀ x : Nat → Int, Feasible (toDualModel m bs) x → target ≤ evalLin x m.obj := by
  unfold checkDualBoundIntLeaf at hCheck
  simp only [Bool.and_eq_true] at hCheck
  have hSy : Sy > 0 := of_decide_eq_true hCheck.1.1
  have ⟨hSign, hLen⟩ := checkDualSigns_sound ys m.rows hCheck.1.2
  let dmScaled : MILPModel := { obj := scaleTerms Sy m.obj, rows := m.rows, bounds := bs }
  have hStrict : Sy * (target - 1) < safeDualLB dmScaled ys := of_decide_eq_true hCheck.2
  intro x hFeas
  have hWFScaled : WellFormed dmScaled := ⟨hWF.1, allVarsIn_scaleTerms Sy _ m.obj hWF.2.1, hWF.2.2⟩
  have hWeak := weak_duality_lower_bound_sound dmScaled ys x hWFScaled hLen hSign hFeas
  have hScaleEq : evalLin x dmScaled.obj = Sy * evalLin x m.obj := evalLin_scaleTerms Sy x m.obj
  have hProd : Sy * (target - 1) < Sy * evalLin x m.obj := by omega
  by_cases hle : target ≤ evalLin x m.obj
  · exact hle
  · have hle2 : evalLin x m.obj ≤ target - 1 := by omega
    have hmul : Sy * evalLin x m.obj ≤ Sy * (target - 1) := Int.mul_le_mul_of_nonneg_left hle2 (by omega)
    omega

/-- Exact Farkas Infeasibility Leaf Check:
    Checks `validDualSigns ys m.rows` and `safeDualLB (obj := []) ys > 0`,
    proving NO feasible solution exists inside box `bs`! -/
def checkFarkasLeaf (m : MILPCertModel) (bs : List (Nat × VarBound)) (ys : List Int) : Bool :=
  let dmZero : MILPModel := { obj := [], rows := m.rows, bounds := bs }
  checkDualSigns ys m.rows && decide (safeDualLB dmZero ys > 0)

theorem checkFarkasLeaf_sound (m : MILPCertModel) (bs : List (Nat × VarBound)) (ys : List Int)
    (hWF : WellFormed (toDualModel m bs))
    (hCheck : checkFarkasLeaf m bs ys = true) :
    ¬ ∃ x : Nat → Int, Feasible (toDualModel m bs) x := by
  unfold checkFarkasLeaf at hCheck
  simp only [Bool.and_eq_true] at hCheck
  have ⟨hSign, hLen⟩ := checkDualSigns_sound ys m.rows hCheck.1
  have hPos : safeDualLB { obj := [], rows := m.rows, bounds := bs } ys > 0 := of_decide_eq_true hCheck.2
  let dmZero : MILPModel := { obj := [], rows := m.rows, bounds := bs }
  have hWFZero : WellFormed dmZero := ⟨hWF.1, (fun _ hp => nomatch hp), hWF.2.2⟩
  exact farkas_infeasibility_sound dmZero ys rfl hWFZero hLen hSign hPos

-- ============================================================================
-- 3. VIPR-Style Integer Branch-and-Bound Proof Tree & Soundness
-- ============================================================================

/-- Recursive Branch-and-Bound Proof Tree emitted by an UNTRUSTED solver and verified by Lean 4:
    - `dualBound Sy ys` : LP dual bound leaf proving `evalObj >= target`
    - `farkas ys`       : Farkas infeasibility ray proving the node box is empty
    - `emptyBox`        : Trivial empty box leaf (`∃ j, lb_j > ub_j`)
    - `branch k v l r`  : Integer split on integer variable `k`: `x_k <= v` (left) OR `x_k >= v + Sx` (right) -/
inductive ProofTree where
  | dualBound    (Sy : Int) (ys : List Int)
  | dualBoundInt (Sy : Int) (ys : List Int)
  | farkas       (ys : List Int)
  | emptyBox
  | branch       (varIdx : Nat) (splitVal : Int) (left : ProofTree) (right : ProofTree)
  deriving Repr

/-- Check if variable `k` is declared integer (`isInt = true`) in `m.vars`. -/
def isVarInt (vs : List VarSpec) (k : Nat) : Bool :=
  vs.any fun v => v.idx == k && v.isInt

theorem isVarInt_forces_div (Sx : Int) (x : Nat → Int) (k : Nat) :
    ∀ (vs : List VarSpec), isVarInt vs k = true → satIntegrality Sx x vs → x k % Sx = 0
  | [], h, _ => by simp [isVarInt] at h
  | v :: rest, h, ⟨hHead, hTail⟩ => by
    simp only [isVarInt, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hIdx, hInt⟩ | hRest
    · subst hIdx
      exact hHead hInt
    · exact isVarInt_forces_div Sx x k rest hRest hTail

/-- Tighten upper bound of variable `k` to `min(ub, v)`. -/
def tightenUB (k : Nat) (v : Int) (bs : List (Nat × VarBound)) : List (Nat × VarBound) :=
  bs.map fun (j, b) => if j == k then (j, { lb := b.lb, ub := min b.ub v }) else (j, b)

/-- Tighten lower bound of variable `k` to `max(lb, v)`. -/
def tightenLB (k : Nat) (v : Int) (bs : List (Nat × VarBound)) : List (Nat × VarBound) :=
  bs.map fun (j, b) => if j == k then (j, { lb := max b.lb v, ub := b.ub }) else (j, b)

private theorem tightenUB_map_fst (k : Nat) (v : Int) :
    ∀ (bs : List (Nat × VarBound)), (tightenUB k v bs).map Prod.fst = bs.map Prod.fst
  | [] => rfl
  | (j, b) :: rest => by
    simp only [tightenUB, List.map_cons]
    by_cases h : (j == k) = true
    · simp only [h, ↓reduceIte]; exact congrArg (j :: ·) (tightenUB_map_fst k v rest)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact congrArg (j :: ·) (tightenUB_map_fst k v rest)

private theorem tightenLB_map_fst (k : Nat) (v : Int) :
    ∀ (bs : List (Nat × VarBound)), (tightenLB k v bs).map Prod.fst = bs.map Prod.fst
  | [] => rfl
  | (j, b) :: rest => by
    simp only [tightenLB, List.map_cons]
    by_cases h : (j == k) = true
    · simp only [h, ↓reduceIte]; exact congrArg (j :: ·) (tightenLB_map_fst k v rest)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact congrArg (j :: ·) (tightenLB_map_fst k v rest)

private theorem satBounds_tightenUB (x : Nat → Int) (k : Nat) (v : Int) (hle : x k ≤ v) :
    ∀ (bs : List (Nat × VarBound)), satBounds x bs → satBounds x (tightenUB k v bs)
  | [], _ => trivial
  | (j, b) :: rest, ⟨⟨hl, hu⟩, hRest⟩ => by
    simp only [tightenUB, List.map_cons]
    by_cases heq : j = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, satBounds]
      exact ⟨⟨hl, Int.le_min.mpr ⟨hu, hle⟩⟩, satBounds_tightenUB x j v hle rest hRest⟩
    · have hbeq : (j == k) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, satBounds]
      exact ⟨⟨hl, hu⟩, satBounds_tightenUB x k v hle rest hRest⟩

private theorem satBounds_tightenLB (x : Nat → Int) (k : Nat) (v : Int) (hge : v ≤ x k) :
    ∀ (bs : List (Nat × VarBound)), satBounds x bs → satBounds x (tightenLB k v bs)
  | [], _ => trivial
  | (j, b) :: rest, ⟨⟨hl, hu⟩, hRest⟩ => by
    simp only [tightenLB, List.map_cons]
    by_cases heq : j = k
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, satBounds]
      exact ⟨⟨Int.max_le.mpr ⟨hl, hge⟩, hu⟩, satBounds_tightenLB x j v hge rest hRest⟩
    · have hbeq : (j == k) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, satBounds]
      exact ⟨⟨hl, hu⟩, satBounds_tightenLB x k v hge rest hRest⟩

/-- Check if any variable in the node box has `lb > ub` (empty box). -/
def checkEmptyBox (bs : List (Nat × VarBound)) : Bool :=
  bs.any fun (_, b) => decide (b.lb > b.ub)

theorem checkEmptyBox_sound (x : Nat → Int) :
    ∀ (bs : List (Nat × VarBound)), checkEmptyBox bs = true → ¬ satBounds x bs
  | [], h => by simp [checkEmptyBox] at h
  | (j, b) :: rest, h => by
    simp only [checkEmptyBox, List.any_cons, Bool.or_eq_true] at h
    rintro ⟨⟨hl, hu⟩, hRest⟩
    rcases h with hBad | hTail
    · have hgt : b.lb > b.ub := of_decide_eq_true hBad
      omega
    · exact checkEmptyBox_sound x rest hTail hRest

/-- Scaled Integer Dichotomy Lemma:
    If `Sx > 0`, `a % Sx = 0`, and `v % Sx = 0`, then `a <= v ∨ v + Sx <= a`! -/
theorem scaled_int_dichotomy (Sx a v : Int) (hSx : Sx > 0) (ha : a % Sx = 0) (hv : v % Sx = 0) :
    a ≤ v ∨ v + Sx ≤ a := by
  by_cases h : a ≤ v
  · exact Or.inl h
  · right
    rcases Int.dvd_of_emod_eq_zero ha with ⟨qa, rfl⟩
    rcases Int.dvd_of_emod_eq_zero hv with ⟨qv, rfl⟩
    have hq : qv + 1 ≤ qa := by
      by_cases hle : qa ≤ qv
      · have hm : Sx * qa ≤ Sx * qv := Int.mul_le_mul_of_nonneg_left hle (by omega)
        omega
      · omega
    have hm : Sx * (qv + 1) ≤ Sx * qa := Int.mul_le_mul_of_nonneg_left hq (by omega)
    have hd : Sx * (qv + 1) = Sx * qv + Sx := by rw [Int.mul_add, Int.mul_one]
    omega

/-- Helper: checks that every variable with a nonzero objective coefficient is integer-constrained.
    Required for soundness of `dualBoundInt` (rounding a dual bound up to the next integer)
    when the model contains continuous variables. -/
def objAllInt (m : MILPCertModel) : Bool :=
  m.obj.all fun (j, c) => decide (c = 0) || isVarInt m.vars j

/-- Recursive Executable Proof Tree Verifier (VIPR-style). -/
def checkProofTree (m : MILPCertModel) (Sx : Int) (bs : List (Nat × VarBound))
    (target : Int) : ProofTree → Bool
  | .dualBound Sy ys    => checkDualBoundLeaf m bs target Sy ys
  | .dualBoundInt Sy ys => decide (Sx = 1) && objAllInt m && checkDualBoundIntLeaf m bs target Sy ys
  | .farkas ys          => checkFarkasLeaf m bs ys
  | .emptyBox           => checkEmptyBox bs
  | .branch k v l r     =>
      isVarInt m.vars k &&
      decide (v % Sx = 0) &&
      checkProofTree m Sx (tightenUB k v bs) target l &&
      checkProofTree m Sx (tightenLB k (v + Sx) bs) target r

/-- THEOREM: Full Branch-and-Bound Proof Tree Soundness by Structural Induction! -/
theorem checkProofTree_sound (m : MILPCertModel) (Sx : Int) (hSx : Sx > 0) (target : Int) :
    ∀ (t : ProofTree) (bs : List (Nat × VarBound)),
      WellFormed (toDualModel m bs) →
      checkProofTree m Sx bs target t = true →
      ∀ x : Nat → Int, FeasibleInBox m bs Sx x → target ≤ evalLin x m.obj
  | .dualBound Sy ys, bs, hWF, hChk, x, hFeas =>
      checkDualBoundLeaf_sound m bs target Sy ys hWF hChk x hFeas.1
  | .dualBoundInt Sy ys, bs, hWF, hChk, x, hFeas => by
      simp only [checkProofTree, Bool.and_eq_true] at hChk
      exact checkDualBoundIntLeaf_sound m bs target Sy ys hWF hChk.2 x hFeas.1
  | .farkas ys, bs, hWF, hChk, x, hFeas =>
      False.elim (checkFarkasLeaf_sound m bs ys hWF hChk ⟨x, hFeas.1⟩)
  | .emptyBox, bs, _, hChk, x, hFeas =>
      False.elim (checkEmptyBox_sound x bs hChk hFeas.1.2)
  | .branch k v l r, bs, hWF, hChk, x, hFeas => by
      simp only [checkProofTree, Bool.and_eq_true] at hChk
      have hIsInt : isVarInt m.vars k = true := hChk.1.1.1
      have hvDiv  : v % Sx = 0 := of_decide_eq_true hChk.1.1.2
      have hxDiv  : x k % Sx = 0 := isVarInt_forces_div Sx x k m.vars hIsInt hFeas.2
      have hWFL : WellFormed (toDualModel m (tightenUB k v bs)) := by
        unfold WellFormed toDualModel at hWF ⊢
        rw [tightenUB_map_fst k v bs]
        exact hWF
      have hWFR : WellFormed (toDualModel m (tightenLB k (v + Sx) bs)) := by
        unfold WellFormed toDualModel at hWF ⊢
        rw [tightenLB_map_fst k (v + Sx) bs]
        exact hWF
      rcases scaled_int_dichotomy Sx (x k) v hSx hxDiv hvDiv with hLe | hGe
      · have hFeasL : FeasibleInBox m (tightenUB k v bs) Sx x :=
          ⟨⟨hFeas.1.1, satBounds_tightenUB x k v hLe bs hFeas.1.2⟩, hFeas.2⟩
        exact checkProofTree_sound m Sx hSx target l (tightenUB k v bs) hWFL hChk.1.2 x hFeasL
      · have hFeasR : FeasibleInBox m (tightenLB k (v + Sx) bs) Sx x :=
          ⟨⟨hFeas.1.1, satBounds_tightenLB x k (v + Sx) hGe bs hFeas.1.2⟩, hFeas.2⟩
        exact checkProofTree_sound m Sx hSx target r (tightenLB k (v + Sx) bs) hWFR hChk.2 x hFeasR

-- ============================================================================
-- 4. MASTER ZERO-TRUST CERTIFICATION FUNCTION & SOUNDNESS THEOREM
-- ============================================================================

/-- Complete Standalone Verifier Entrypoint:
    Independently verifies Well-Formedness, Primal Feasibility + Integrality, AND
    the Full Branch-and-Bound Proof Tree proving `forall x feasible, obj(x*) - eps <= obj(x)`. -/
def verifyOptimalCert (m : MILPCertModel) (Sx : Int) (xVals : List Int)
    (t : ProofTree) (eps : Int) : Bool :=
  let bs := rootBounds m
  let objStar := evalLin (lookupX xVals) m.obj
  decide (Sx > 0) &&
  decide (eps ≥ 0) &&
  checkWellFormed m bs &&
  checkPrimalFeasible m Sx xVals &&
  checkProofTree m Sx bs (objStar - eps) t

/-- MASTER THEOREM (ZERO-TRUST GLOBAL OPTIMALITY GUARANTEE):
    Whatever untrusted solver produced `(xVals, t)`, if `verifyOptimalCert` returns `true`,
    then `xVals` is 100% FEASIBLE AND PROVABLY `eps`-OPTIMAL (GLOBALLY OPTIMAL when `eps = 0`)
    over ALL possible mixed-integer assignments `x : Nat -> Int`! -/
theorem master_verifyOptimalCert_sound
    (m : MILPCertModel) (Sx : Int) (xVals : List Int) (t : ProofTree) (eps : Int)
    (h : verifyOptimalCert m Sx xVals t eps = true) :
    FeasibleRoot m Sx (lookupX xVals) ∧
    (∀ x : Nat → Int, FeasibleRoot m Sx x → evalLin (lookupX xVals) m.obj - eps ≤ evalLin x m.obj) := by
  unfold verifyOptimalCert at h
  simp only [Bool.and_eq_true] at h
  have hSx   : Sx > 0 := of_decide_eq_true h.1.1.1.1
  have hWF   : WellFormed (toDualModel m (rootBounds m)) := checkWellFormed_sound m (rootBounds m) h.1.1.2
  have hFeas : FeasibleRoot m Sx (lookupX xVals) := checkPrimalFeasible_sound m Sx xVals h.1.2
  have hTree := checkProofTree_sound m Sx hSx (evalLin (lookupX xVals) m.obj - eps) t (rootBounds m) hWF h.2
  exact ⟨hFeas, hTree⟩

/-- Corollary for Exact Global Optimality (`eps = 0`). -/
theorem master_exact_global_optimum
    (m : MILPCertModel) (Sx : Int) (xVals : List Int) (t : ProofTree)
    (h : verifyOptimalCert m Sx xVals t 0 = true) :
    FeasibleRoot m Sx (lookupX xVals) ∧
    (∀ x : Nat → Int, FeasibleRoot m Sx x → evalLin (lookupX xVals) m.obj ≤ evalLin x m.obj) := by
  have ⟨hF, hO⟩ := master_verifyOptimalCert_sound m Sx xVals t 0 h
  refine ⟨hF, fun x hx => ?_⟩
  have h1 := hO x hx
  omega

end ARBC.Kernel

#print axioms ARBC.Kernel.master_verifyOptimalCert_sound
#print axioms ARBC.Kernel.master_exact_global_optimum
