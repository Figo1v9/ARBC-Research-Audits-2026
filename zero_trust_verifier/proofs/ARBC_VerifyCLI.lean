import Std.Data.HashMap
import proofs.ARBC_Independent_Kernel

/-!
# ARBC Standalone Compiled Lean 4 Zero-Trust Proof Verifier (`arbc_verify`)
Mode 1: `arbc_verify <proof.arbcproof>`
Mode 2: `arbc_verify <original.mps> <proof.arbcproof>`  (FULL ZERO-TRUST MODE)

In Full Zero-Trust Mode, `arbc_verify` treats `engine/arbc.exe` as COMPLETELY UNTRUSTED:
  1. Independently parses `<original.mps>` in exact arbitrary-precision decimal-rational arithmetic (0 floats).
  2. Independently verifies that EVERY variable bound, EVERY integrality flag, EVERY objective coefficient,
     and EVERY constraint row `(A_i, sense, rhs)` in `<proof.arbcproof>` matches `<original.mps>` EXACTLY
     (up to exact positive integer scaling), and verifies that NO proof leaf relies on synthetic finite box
     bounds for any originally unbounded variable (`lb = -inf` or `ub = +inf`).
  3. Runs the formally proven `ARBC.Kernel.verifyOptimalCert` checker (`master_verifyOptimalCert_sound`).
-/

open ARBC.Dual
open ARBC.Kernel

deriving instance Inhabited for Sense
deriving instance Inhabited for LinRow
deriving instance Inhabited for VarSpec

namespace ARBC.CLI

-- Exact rational `(num, den)` with `den > 0`
structure ExactRat where
  num : Int
  den : Int
  deriving DecidableEq, Repr, Inhabited

private def ratZero : ExactRat := { num := 0, den := 1 }

private def ratAdd (a b : ExactRat) : ExactRat :=
  let n := a.num * b.den + b.num * a.den
  let d := a.den * b.den
  let g := Int.ofNat (Nat.gcd n.natAbs d.natAbs)
  if g == 0 then ratZero else { num := n / g, den := d / g }

private def ratSub (a b : ExactRat) : ExactRat :=
  ratAdd a { num := -b.num, den := b.den }

private def ratNeg (a : ExactRat) : ExactRat :=
  { num := -a.num, den := a.den }

private def pow10 (k : Nat) : Int :=
  match k with
  | 0 => 1
  | k' + 1 => 10 * pow10 k'

/-- Parse exact decimal or scientific notation string (e.g., `-12.345`, `1.5e-3`, `42`) into ExactRat. -/
private def parseExactRat? (raw : String) : Option ExactRat := do
  let s := raw.trimAscii.toString
  if s.isEmpty then none
  -- Split exponent part if 'e' or 'E'
  let parts := if s.contains 'e' then s.splitOn "e" else s.splitOn "E"
  if parts.length > 2 then none
  let mant := parts[0]!
  let expVal : Int ←
    if parts.length == 2 then
      let es := parts[1]!
      let esClean := if es.startsWith "+" then (es.drop 1).toString else es
      esClean.toInt?
    else some 0
  let neg := mant.startsWith "-"
  let body := if neg || mant.startsWith "+" then (mant.drop 1).toString else mant
  let dotParts := body.splitOn "."
  if dotParts.length > 2 then none
  let intStr := dotParts[0]!
  let fracStr := if dotParts.length == 2 then dotParts[1]! else ""
  let digitsStr := intStr ++ fracStr
  if digitsStr.isEmpty then none
  let digits ← digitsStr.toNat?
  let signedNum : Int := if neg then -(Int.ofNat digits) else Int.ofNat digits
  let totalExp : Int := expVal - Int.ofNat fracStr.length
  let (num, den) :=
    if totalExp ≥ 0 then (signedNum * pow10 totalExp.toNat, 1)
    else (signedNum, pow10 (-totalExp).toNat)
  let g := Int.ofNat (Nat.gcd num.natAbs den.natAbs)
  if g == 0 then some ratZero else some { num := num / g, den := den / g }

private def parseInt? (s : String) : Option Int := s.toInt?
private def parseNat? (s : String) : Option Nat := s.toNat?

private def parsePairs (toks : Array String) (pos : Nat) (count : Nat) : Option (List (Nat × Int) × Nat) :=
  let rec go (rem : Nat) (p : Nat) (acc : List (Nat × Int)) : Option (List (Nat × Int) × Nat) :=
    match rem with
    | 0 => some (acc.reverse, p)
    | r + 1 =>
      if p + 1 >= toks.size then none
      else do
        let j ← parseNat? toks[p]!
        let c ← parseInt? toks[p + 1]!
        go r (p + 2) ((j, c) :: acc)
  go count pos []

private def parseIntList (toks : Array String) (pos : Nat) (count : Nat) : Option (List Int × Nat) :=
  let rec go (rem : Nat) (p : Nat) (acc : List Int) : Option (List Int × Nat) :=
    match rem with
    | 0 => some (acc.reverse, p)
    | r + 1 =>
      if p >= toks.size then none
      else do
        let v ← parseInt? toks[p]!
        go r (p + 1) (v :: acc)
  go count pos []

private partial def parseTree (lines : Array (Array String)) (idx : Nat) : Option (ProofTree × Nat) := do
  if idx >= lines.size then none
  let toks := lines[idx]!
  if toks.isEmpty then parseTree lines (idx + 1)
  else
    match toks[0]! with
    | "D" =>
      if toks.size < 3 then none
      let sy ← parseInt? toks[1]!
      let nr ← parseNat? toks[2]!
      let (ys, _) ← parseIntList toks 3 nr
      some (.dualBound sy ys, idx + 1)
    | "DI" =>
      if toks.size < 3 then none
      let sy ← parseInt? toks[1]!
      let nr ← parseNat? toks[2]!
      let (ys, _) ← parseIntList toks 3 nr
      some (.dualBoundInt sy ys, idx + 1)
    | "F" =>
      if toks.size < 2 then none
      let nr ← parseNat? toks[1]!
      let (ys, _) ← parseIntList toks 2 nr
      some (.farkas ys, idx + 1)
    | "E" =>
      some (.emptyBox, idx + 1)
    | "B" =>
      if toks.size < 3 then none
      let k ← parseNat? toks[1]!
      let v ← parseInt? toks[2]!
      let (l, idx1) ← parseTree lines (idx + 1)
      let (r, idx2) ← parseTree lines idx1
      some (.branch k v l r, idx2)
    | _ => none

private def countTreeNodes : ProofTree → Nat
  | .dualBound _ _    => 1
  | .dualBoundInt _ _ => 1
  | .farkas _         => 1
  | .emptyBox         => 1
  | .branch _ _ l r   => 1 + countTreeNodes l + countTreeNodes r

private def parseProofFile (content : String) : Option (MILPCertModel × Int × Int × List Int × ProofTree) := do
  let rawLines := content.splitOn "\n"
  let lines : Array (Array String) :=
    rawLines.foldl (fun acc line =>
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty || trimmed.startsWith "#" then acc
      else
        let toks := (trimmed.splitOn " ").filter (fun s => !s.isEmpty)
        acc.push toks.toArray
    ) #[]
  if lines.size < 5 then none
  if lines[0]![0]! != "ARBC_PROOF_V1" then none
  let scLine := lines[1]!
  if scLine.size < 3 || scLine[0]! != "SCALE" then none
  let sx ← parseInt? scLine[1]!
  let eps ← parseInt? scLine[2]!
  let vHdr := lines[2]!
  if vHdr.size < 2 || vHdr[0]! != "VARS" then none
  let nVars ← parseNat? vHdr[1]!
  let mut idx := 3
  let mut vars : List VarSpec := []
  for _ in [0:nVars] do
    if idx >= lines.size then none
    let t := lines[idx]!
    if t.size < 5 || t[0]! != "V" then none
    let vi ← parseNat? t[1]!
    let lb ← parseInt? t[2]!
    let ub ← parseInt? t[3]!
    let isI := t[4]! == "1"
    vars := { idx := vi, lb := lb, ub := ub, isInt := isI } :: vars
    idx := idx + 1
  vars := vars.reverse
  if idx >= lines.size then none
  let oLine := lines[idx]!
  if oLine.size < 2 || oLine[0]! != "OBJ" then none
  let nObj ← parseNat? oLine[1]!
  let (objTerms, _) ← parsePairs oLine 2 nObj
  idx := idx + 1
  if idx >= lines.size then none
  let rHdr := lines[idx]!
  if rHdr.size < 2 || rHdr[0]! != "ROWS" then none
  let nRows ← parseNat? rHdr[1]!
  idx := idx + 1
  let mut rows : List LinRow := []
  for _ in [0:nRows] do
    if idx >= lines.size then none
    let t := lines[idx]!
    if t.size < 4 || t[0]! != "R" then none
    let sense ← match t[1]! with
      | "L" => some Sense.le
      | "G" => some Sense.ge
      | "E" => some Sense.eq
      | _   => none
    let rhs ← parseInt? t[2]!
    let k ← parseNat? t[3]!
    let (terms, _) ← parsePairs t 4 k
    rows := { terms := terms, sense := sense, rhs := rhs } :: rows
    idx := idx + 1
  rows := rows.reverse
  if idx >= lines.size then none
  let pLine := lines[idx]!
  if pLine.size < 2 || pLine[0]! != "PRIMAL" then none
  let nP ← parseNat? pLine[1]!
  let (xVals, _) ← parseIntList pLine 2 nP
  idx := idx + 1
  if idx >= lines.size || lines[idx]![0]! != "TREE" then none
  let (tree, _) ← parseTree lines (idx + 1)
  let model : MILPCertModel := { obj := objTerms, rows := rows, vars := vars }
  some (model, sx, eps, xVals, tree)

-- ============================================================================
-- Independent Pure-Lean Exact Rational MPS Parser & Model Cross-Checker
-- ============================================================================

structure MPSModel where
  maximize : Bool
  varNames : Array String
  obj      : Array ExactRat
  lb       : Array (Option ExactRat) -- none => -inf
  ub       : Array (Option ExactRat) -- none => +inf
  isInt    : Array Bool
  rowSense : Array Sense
  rowTerms : Array (List (Nat × ExactRat))
  rowRhs   : Array ExactRat

private def splitWS (s : String) : Array String :=
  ((s.replace "\t" " ").splitOn " ").filter (fun t => !t.isEmpty) |>.toArray

private def parseMPS (content : String) : Except String MPSModel := do
  let rawLines := content.splitOn "\n"
  let mut sec := ""
  let mut maximize := false
  let mut objRowName := ""
  let mut rowMap : Std.HashMap String Nat := {}
  let mut rowSense : Array Sense := #[]
  let mut rowEntries : Array (Std.HashMap Nat ExactRat) := #[]
  let mut rowRhs : Array ExactRat := #[]

  let mut varMap : Std.HashMap String Nat := {}
  let mut varNames : Array String := #[]
  let mut obj : Array ExactRat := #[]
  let mut lb : Array (Option ExactRat) := #[]
  let mut ub : Array (Option ExactRat) := #[]
  let mut isInt : Array Bool := #[]
  let mut inIntBlock := false
  let mut rhsName := ""
  let mut bndName := ""

  for raw in rawLines do
    let line := raw.replace "\r" ""
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty || trimmed.startsWith "*" then continue
    -- Section headers start at column 0 (not space/tab)
    if !line.startsWith " " && !line.startsWith "\t" then
      let toks := splitWS trimmed
      if toks.isEmpty then continue
      let hdr := toks[0]!
      if hdr == "NAME" || hdr == "OBJSENSE" || hdr == "ROWS" || hdr == "COLUMNS" ||
         hdr == "RHS" || hdr == "BOUNDS" || hdr == "ENDATA" then
        sec := hdr
        if hdr == "OBJSENSE" && toks.size >= 2 && toks[1]!.toUpper.startsWith "MAX" then
          maximize := true
        continue
      else
        throw s!"unsupported MPS section '{hdr}'"
    let toks := splitWS trimmed
    if toks.isEmpty then continue
    match sec with
    | "OBJSENSE" =>
      if toks[0]!.toUpper.startsWith "MAX" then maximize := true
    | "ROWS" =>
      if toks.size >= 2 then
        let st := toks[0]!
        let rn := toks[1]!
        if st == "N" then
          if objRowName.isEmpty then objRowName := rn
        else if st == "L" || st == "G" || st == "E" then
          let s := if st == "L" then Sense.le else if st == "G" then Sense.ge else Sense.eq
          let idx := rowSense.size
          rowMap := rowMap.insert rn idx
          rowSense := rowSense.push s
          rowEntries := rowEntries.push {}
          rowRhs := rowRhs.push ratZero
    | "COLUMNS" =>
      if toks.size >= 3 && toks[1]! == "'MARKER'" then
        if toks[2]! == "'INTORG'" then inIntBlock := true
        else if toks[2]! == "'INTEND'" then inIntBlock := false
      else if toks.size >= 3 then
        let vn := toks[0]!
        let vj ← match varMap.get? vn with
          | some j => pure j
          | none =>
            let j := varNames.size
            varMap := varMap.insert vn j
            varNames := varNames.push vn
            obj := obj.push ratZero
            lb := lb.push (some ratZero)
            ub := ub.push none
            isInt := isInt.push inIntBlock
            pure j
        if inIntBlock then
          isInt := isInt.set! vj true
        -- Parse (rowName, val) pairs
        let mut p := 1
        while p + 1 < toks.size do
          let rn := toks[p]!
          match parseExactRat? toks[p + 1]! with
          | some rv =>
            if rn == objRowName then
              obj := obj.set! vj (ratAdd obj[vj]! rv)
            else if let some ri := rowMap.get? rn then
              let mp := rowEntries[ri]!
              let prev := mp.getD vj ratZero
              rowEntries := rowEntries.set! ri (mp.insert vj (ratAdd prev rv))
          | none => pure ()
          p := p + 2
    | "RHS" =>
      if toks.size >= 3 then
        -- Handle optional omitted RHS vector name (when toks.size is even and toks[0] is a known row name)
        let (startP, rvec) :=
          if toks.size % 2 == 0 && (rowMap.contains toks[0]! || toks[0]! == objRowName) then
            (0, "")
          else
            (1, toks[0]!)
        if rhsName.isEmpty then rhsName := rvec
        if rvec == rhsName || rvec.isEmpty then
          let mut p := startP
          while p + 1 < toks.size do
            let rn := toks[p]!
            if let some ri := rowMap.get? rn then
              if let some rv := parseExactRat? toks[p + 1]! then
                rowRhs := rowRhs.set! ri rv
            p := p + 2
    | "BOUNDS" =>
      if toks.size >= 3 then
        let btype := toks[0]!
        -- Handle standard `BT BND1 VAR [VAL]` or omitted bound-set `BT VAR [VAL]`
        let (bn, vn, valOpt) :=
          if btype == "FR" || btype == "BV" || btype == "MI" || btype == "PL" then
            if toks.size == 2 then ("", toks[1]!, none)
            else if varMap.contains toks[1]! then ("", toks[1]!, none)
            else (toks[1]!, toks[2]!, none)
          else
            if toks.size == 3 then ("", toks[1]!, parseExactRat? toks[2]!)
            else (toks[1]!, toks[2]!, parseExactRat? toks[3]!)
        if bndName.isEmpty && !bn.isEmpty then bndName := bn
        if bn == bndName || bn.isEmpty then
          if let some vj := varMap.get? vn then
            match btype with
            | "LO" => lb := lb.set! vj valOpt
            | "UP" => ub := ub.set! vj valOpt
            | "FX" =>
              lb := lb.set! vj valOpt
              ub := ub.set! vj valOpt
            | "FR" =>
              lb := lb.set! vj none
              ub := ub.set! vj none
            | "MI" => lb := lb.set! vj none
            | "PL" => ub := ub.set! vj none
            | "BV" =>
              isInt := isInt.set! vj true
              lb := lb.set! vj (some ratZero)
              ub := ub.set! vj (some { num := 1, den := 1 })
            | "LI" =>
              isInt := isInt.set! vj true
              lb := lb.set! vj valOpt
            | "UI" =>
              isInt := isInt.set! vj true
              ub := ub.set! vj valOpt
            | _ => throw s!"unsupported MPS bound type '{btype}'"
    | _ => pure ()

  let mut rowTerms : Array (List (Nat × ExactRat)) := #[]
  for i in [0:rowEntries.size] do
    let mp := rowEntries[i]!
    let lst := mp.toList.filter (fun (_, r) => r.num != 0)
    rowTerms := rowTerms.push lst

  return {
    maximize := maximize,
    varNames := varNames,
    obj := obj,
    lb := lb,
    ub := ub,
    isInt := isInt,
    rowSense := rowSense,
    rowTerms := rowTerms,
    rowRhs := rowRhs
  }

/-- Verify exact positive integer scaling equivalence between an original MPS model
    and the integer-scaled `MILPCertModel` in `.arbcproof`, AND ensure no leaf ever
    relies on synthetic finite box bounds for originally unbounded variables! -/
private def checkTreeUnboundedSafe (m : MILPCertModel) (origLB origUB : Array (Option ExactRat)) : ProofTree → Bool
  | .dualBound sy ys =>
    (List.range origLB.size).all fun j =>
      let rj := sy * coeffOf j m.obj - dualColDot j ys m.rows
      let okL := match origLB[j]! with | none => decide (rj ≤ 0) | some _ => true
      let okU := match origUB[j]! with | none => decide (rj ≥ 0) | some _ => true
      okL && okU
  | .dualBoundInt sy ys =>
    (List.range origLB.size).all fun j =>
      let rj := sy * coeffOf j m.obj - dualColDot j ys m.rows
      let okL := match origLB[j]! with | none => decide (rj ≤ 0) | some _ => true
      let okU := match origUB[j]! with | none => decide (rj ≥ 0) | some _ => true
      okL && okU
  | .farkas ys =>
    (List.range origLB.size).all fun j =>
      let rj := -(dualColDot j ys m.rows)
      let okL := match origLB[j]! with | none => decide (rj ≤ 0) | some _ => true
      let okU := match origUB[j]! with | none => decide (rj ≥ 0) | some _ => true
      okL && okU
  | .emptyBox => true
  | .branch _ _ l r => checkTreeUnboundedSafe m origLB origUB l && checkTreeUnboundedSafe m origLB origUB r

private def verifyMatchesMPS (mps : MPSModel) (m : MILPCertModel) (sx : Int) (tree : ProofTree) : Except String Unit := do
  let nV := mps.varNames.size
  let nR := mps.rowSense.size
  if m.vars.length != nV then
    throw s!"var count mismatch (mps={nV}, proof={m.vars.length})"
  if m.rows.length != nR then
    throw s!"row count mismatch (mps={nR}, proof={m.rows.length})"
  -- 1. Check every variable index, integrality flag, and finite bounds exactly!
  let varsArr := m.vars.toArray
  for j in [0:nV] do
    let vs := varsArr[j]!
    if vs.idx != j then throw s!"var index mismatch at {j}"
    if vs.isInt != mps.isInt[j]! then throw s!"integrality mismatch on var {mps.varNames[j]!}"
    if let some lRat := mps.lb[j]! then
      if vs.lb * lRat.den != sx * lRat.num then
        throw s!"lower bound mismatch on var {mps.varNames[j]!}"
    if let some uRat := mps.ub[j]! then
      if vs.ub * uRat.den != sx * uRat.num then
        throw s!"upper bound mismatch on var {mps.varNames[j]!}"
  -- 2. Check objective exact positive scaling (accounting for MAX negation)
  let mut objK : Option (Int × Int) := none -- (numK, denK) with numK > 0
  for j in [0:nV] do
    let origC := if mps.maximize then ratNeg mps.obj[j]! else mps.obj[j]!
    let proofC := coeffOf j m.obj
    if origC.num == 0 then
      if proofC != 0 then throw s!"spurious objective coef on var {mps.varNames[j]!}"
    else
      if proofC == 0 then throw s!"missing objective coef on var {mps.varNames[j]!}"
      match objK with
      | none =>
        -- proofC = k * (origC.num / origC.den)  =>  k = (proofC * origC.den) / origC.num
        let kn := proofC * origC.den
        let kd := origC.num
        if (kn > 0 && kd < 0) || (kn < 0 && kd > 0) then
          throw s!"objective sign flipped on var {mps.varNames[j]!}"
        objK := some (kn.natAbs, kd.natAbs)
      | some (kn, kd) =>
        -- Check proofC * origC.den * kd == kn * origC.num (preserving sign!)
        if proofC * origC.den * kd != kn * origC.num then
          throw s!"objective scaling mismatch on var {mps.varNames[j]!}"
  -- 3. Check EVERY row sense, EVERY matrix coefficient A_{i,j}, and EVERY RHS b_i!
  let rowsArr := m.rows.toArray
  for i in [0:nR] do
    let pr := rowsArr[i]!
    if pr.sense != mps.rowSense[i]! then
      throw s!"row {i} sense mismatch"
    let origMap : Std.HashMap Nat ExactRat :=
      mps.rowTerms[i]!.foldl (fun mp (j, rv) => mp.insert j rv) {}
    let proofMap : Std.HashMap Nat Int :=
      pr.terms.foldl (fun mp (j, cv) => mp.insert j (mp.getD j 0 + cv)) {}
    let mut rowK : Option (Int × Int) := none
    -- Check all original nonzeros + rhs
    for (j, origA) in mps.rowTerms[i]! do
      let proofA := proofMap.getD j 0
      if origA.num != 0 then
        if proofA == 0 then throw s!"row {i} missing coef for var {j}"
        match rowK with
        | none =>
          let kn := proofA * origA.den
          let kd := origA.num
          if (kn > 0 && kd < 0) || (kn < 0 && kd > 0) then
            throw s!"row {i} sign mismatch on var {j}"
          rowK := some (kn.natAbs, kd.natAbs)
        | some (kn, kd) =>
          if proofA * origA.den * kd != kn * origA.num then
            throw s!"row {i} coef mismatch on var {j}"
    -- Ensure no spurious proof terms absent from MPS
    for (j, proofA) in proofMap.toList do
      if proofA != 0 && !origMap.contains j then
        throw s!"row {i} spurious proof term on var {j}"
    -- Check RHS b_i (remember proof rhs is scaled by rowK * sx!)
    let origB := mps.rowRhs[i]!
    match rowK with
    | none =>
      let origSign : Int := if origB.num > 0 then 1 else if origB.num < 0 then -1 else 0
      let proofSign : Int := if pr.rhs > 0 then 1 else if pr.rhs < 0 then -1 else 0
      if origSign != proofSign then
        throw s!"row {i} empty-row rhs sign mismatch (proof={pr.rhs}, orig={origB.num}/{origB.den})"
    | some (kn, kd) =>
      if pr.rhs * origB.den * kd != kn * sx * origB.num then
        throw s!"row {i} rhs mismatch (proof={pr.rhs}, orig={origB.num}/{origB.den})"
  -- 4. Ensure NO leaf uses synthetic finite box bounds for originally unbounded variables!
  if !checkTreeUnboundedSafe m mps.lb mps.ub tree then
    throw "proof leaf illegally relied on synthetic bound for an originally unbounded MPS variable"
  return ()

end ARBC.CLI

def main (args : List String) : IO UInt32 := do
  match args with
  | [proofPath] =>
    let content ← IO.FS.readFile proofPath
    match ARBC.CLI.parseProofFile content with
    | none =>
      IO.eprintln s!"[REJECTED] PARSE_ERROR: malformed .arbcproof file: {proofPath}"
      return 2
    | some (model, sx, eps, xVals, tree) =>
      let bs := rootBounds model
      let wfOk := checkWellFormed model bs
      let primOk := checkPrimalFeasible model sx xVals
      let objStar := evalLin (lookupX xVals) model.obj
      let treeOk := checkProofTree model sx bs (objStar - eps) tree
      let fullOk := verifyOptimalCert model sx xVals tree eps
      let nodes := ARBC.CLI.countTreeNodes tree
      if fullOk then
        let tag := if eps == 0 then "EXACT_GLOBAL_OPTIMUM" else s!"CERTIFIED_EPS_OPTIMAL(eps={eps})"
        IO.println s!"[LEAN4-KERNEL-VERIFIED] {tag} | vars={model.vars.length} rows={model.rows.length} treeNodes={nodes} scaledObj={objStar} Sx={sx} eps={eps}"
        return 0
      else
        IO.eprintln s!"[REJECTED] VERIFICATION_FAILED | wellFormed={wfOk} primalFeasible={primOk} proofTreeValid={treeOk} vars={model.vars.length} rows={model.rows.length} treeNodes={nodes}"
        return 1
  | [mpsPath, proofPath] =>
    let mpsContent ← IO.FS.readFile mpsPath
    let proofContent ← IO.FS.readFile proofPath
    match ARBC.CLI.parseMPS mpsContent, ARBC.CLI.parseProofFile proofContent with
    | .error errMsg, _ =>
      IO.eprintln s!"[REJECTED] MPS_PARSE_ERROR: {errMsg} ({mpsPath})"
      return 2
    | _, none =>
      IO.eprintln s!"[REJECTED] PROOF_PARSE_ERROR: {proofPath}"
      return 2
    | .ok mps, some (model, sx, eps, xVals, tree) =>
      match ARBC.CLI.verifyMatchesMPS mps model sx tree with
      | .error msg =>
        IO.eprintln s!"[REJECTED] MODEL_MISMATCH_WITH_MPS: {msg}"
        return 1
      | .ok () =>
        let bs := rootBounds model
        let wfOk := checkWellFormed model bs
        let primOk := checkPrimalFeasible model sx xVals
        let objStar := evalLin (lookupX xVals) model.obj
        let treeOk := checkProofTree model sx bs (objStar - eps) tree
        let fullOk := verifyOptimalCert model sx xVals tree eps
        let nodes := ARBC.CLI.countTreeNodes tree
        if fullOk then
          let tag := if eps == 0 then "EXACT_GLOBAL_OPTIMUM" else s!"CERTIFIED_EPS_OPTIMAL(eps={eps})"
          IO.println s!"[LEAN4-ZERO-TRUST-VERIFIED] {tag} | MPS_MATCH=EXACT | vars={model.vars.length} rows={model.rows.length} treeNodes={nodes} scaledObj={objStar} Sx={sx} eps={eps}"
          return 0
        else
          IO.eprintln s!"[REJECTED] VERIFICATION_FAILED | MPS_MATCH=EXACT | wellFormed={wfOk} primalFeasible={primOk} proofTreeValid={treeOk} vars={model.vars.length} rows={model.rows.length} treeNodes={nodes}"
          return 1
  | _ =>
    IO.eprintln "usage: arbc_verify [<original.mps>] <file.arbcproof>"
    return 2
