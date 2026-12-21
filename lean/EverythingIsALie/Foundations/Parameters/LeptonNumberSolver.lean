/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.IntegerRowDuality

/-!
# Certified Abelian (`U(1)` & `ℤ_d`) Lepton-Number Solver Over All Compiled Operators

Two-sided certified decision procedure determining whether a `LieModelSpec` forbids Majorana
neutrino mass via an exact conserved `U(1)` or discrete `ℤ_d` (`d ≥ 2`) symmetry, or whether
Majorana mass is **not forbidden by any `U(1)` or `ℤ_n` symmetry** (certified by an explicit
integer operator-row combination `yᵀ A = e_{l₁} + e_{l₂}`):
1. `RenormOpsPreserveU1L`, `checksRenormOpsPreserveU1L`, and `leptonNumberWitness_satisfies_renormOpsPreserveU1L`.
2. Electrically neutral component test `hasElectricallyNeutralComp` (`Q = T₃ + Y = 0`).
3. Pure-integer HNF nullspace (`nullspaceBasisFromHnf`) and two-sided certified solver
   `analyzeLeptonNumber` returning verified `U(1)` witnesses, discrete `ℤ_d` witnesses, or
   explicit integer row certificates `yᵀ A = e_{l₁} + e_{l₂}`, with master soundness theorem
   `analyzeLeptonNumber_sound`.
4. Kernel-verified physics sanity suite across 9 benchmark models plus direct stored-certificate
   checks (`benchmark_stored_certificates_verified`) that verify `checkIntRowComb` directly without
   invoking the solver.
-/

open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive

namespace EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Occam
/-! ## 1. Exact `RenormOpsPreserveU1L` Predicate and Sound Decidable Verifier -/

/-- Charge contributed by a `ScalarRef` under a scalar `U(1)_L` assignment `qS`. -/
def scalarRefCharge (qS : ℕ → ℤ) : ScalarRef → ℤ
  | .bare => 0 | .scalar i => qS i | .scalarConj i => -(qS i)
/-- Charge contributed by a `ScalarLeg` under a scalar `U(1)_L` assignment `qS`. -/
def scalarLegCharge (qS : ℕ → ℤ) (l : ScalarLeg) : ℤ := if l.isConj then -(qS l.idx) else qS l.idx
/-- Total `U(1)_L` charge of a compiled Yukawa or bare Majorana operator. -/
def yukawaTermCharge (qF qS : ℕ → ℤ) (t : YukawaTerm) : ℤ := qF t.leftIdx + qF t.rightIdx + scalarRefCharge qS t.scalarRef

/-- Exact preservation of a global `U(1)_L` charge assignment `(qF, qS)` by every compiled
renormalizable (`dim ≤ 4`) Yukawa, bare Majorana, and scalar-potential operator of `m`. -/
def RenormOpsPreserveU1L (m : LieModelSpec) (qF qS : ℕ → ℤ) : Prop :=
  (∀ t ∈ m.compiledYukawas, yukawaTermCharge qF qS t = 0) ∧
  (∀ q ∈ m.compiledScalarOps.quadratics, scalarLegCharge qS q.1 + scalarLegCharge qS q.2 = 0) ∧
  (∀ c ∈ m.compiledScalarOps.cubics, scalarLegCharge qS c.1 + scalarLegCharge qS c.2.1 + scalarLegCharge qS c.2.2.1 = 0) ∧
  (∀ q ∈ m.compiledScalarOps.quartics,
    scalarLegCharge qS q.1 + scalarLegCharge qS q.2.1 + scalarLegCharge qS q.2.2.1 + scalarLegCharge qS q.2.2.2.1 = 0)

/-- Executable `U(1)` verifier on precompiled `(yuks, scOps)`. -/
def checksOpsPreserveU1L (yuks : List YukawaTerm) (scOps : ScalarPotentialSummary) (qF qS : List ℤ) : Bool :=
  let fQ := fun i => qF.getD i 0; let sQ := fun j => qS.getD j 0
  yuks.all (fun t => yukawaTermCharge fQ sQ t == 0) &&
  scOps.quadratics.all (fun q => scalarLegCharge sQ q.1 + scalarLegCharge sQ q.2 == 0) &&
  scOps.cubics.all (fun c => scalarLegCharge sQ c.1 + scalarLegCharge sQ c.2.1 + scalarLegCharge sQ c.2.2.1 == 0) &&
  scOps.quartics.all (fun q => scalarLegCharge sQ q.1 + scalarLegCharge sQ q.2.1 + scalarLegCharge sQ q.2.2.1 + scalarLegCharge sQ q.2.2.2.1 == 0)

/-- Executable verifier checking that integer charge lists `(qF, qS)` satisfy `RenormOpsPreserveU1L`. -/
def checksRenormOpsPreserveU1L (m : LieModelSpec) (qF qS : List ℤ) : Bool :=
  checksOpsPreserveU1L m.compiledYukawas m.compiledScalarOps qF qS

/-- **Soundness of the Decidable Witness Verifier:** any `(qF, qS)` passing
`checksRenormOpsPreserveU1L` propositionally satisfies `RenormOpsPreserveU1L`. -/
theorem leptonNumberWitness_satisfies_renormOpsPreserveU1L (m : LieModelSpec) (qF qS : List ℤ)
    (h : checksRenormOpsPreserveU1L m qF qS = true) :
    RenormOpsPreserveU1L m (fun i => qF.getD i 0) (fun j => qS.getD j 0) := by
  simp only [checksRenormOpsPreserveU1L, checksOpsPreserveU1L, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## 2. Electrically Neutral Component Criterion (`Q = T₃ + Y = 0`) -/

/-- Given a nonzero lepton-doublet hypercharge `qL` (so `|qL|` corresponds to `1/2` unit of
hypercharge and `2 * |qL|` is `1` unit of `T₃`), a color-singlet `SU(2)_L` multiplet of isospin
`I = twoI / 2` and integer hypercharge `qY` contains an electrically neutral (`Q = T₃ + Y = 0`)
component iff `|qY| ≤ |qL| * twoI` and `(qY + |qL| * twoI) % (2 * |qL|) = 0`. -/
def hasElectricallyNeutralComp (qL : ℤ) (twoI : ℕ) (qY : ℤ) : Bool :=
  let aL : ℤ := Int.ofNat qL.natAbs
  decide (0 < aL) && decide (Int.ofNat qY.natAbs ≤ aL * (twoI : ℤ)) && decide ((qY + aL * (twoI : ℤ)) % (2 * aL) = 0)

theorem hasElectricallyNeutralComp_sanity :
    hasElectricallyNeutralComp (-3) 1 3 = true ∧ hasElectricallyNeutralComp (-3) 2 6 = true ∧
    hasElectricallyNeutralComp (-3) 0 6 = false ∧ hasElectricallyNeutralComp (-3) 0 0 = true ∧
    hasElectricallyNeutralComp (-3) 2 0 = true ∧ hasElectricallyNeutralComp (-3) 1 6 = false ∧
    hasElectricallyNeutralComp (-3) 2 3 = false ∧ hasElectricallyNeutralComp (-3) 1 0 = false := by decide

/-! ## 3. Pure-Integer HNF Nullspace & Two-Sided Certified Abelian Solver -/

/-- Exact primitive integer basis for `ker(H)` computed directly from `IntRowHnf` (pure `ℤ`, zero `ℚ`). -/
def nullspaceBasisFromHnf : IntRowHnf → ℕ → List (List ℤ)
  | ⟨H, _, pivs, _⟩, n =>
      let pivRowsRev := (pivs.zip H).reverse
      ((List.range n).filter fun c => !pivs.contains c).map fun fc =>
        let v0 : List ℤ := (List.range n).map fun col => if col == fc then 1 else 0
        let v := pivRowsRev.foldl (fun (cur : List ℤ) pr =>
          let cj := pr.1; let rowJ := pr.2
          if fc < cj then cur else
            let s := (List.zipWith (· * ·) rowJ cur).sum
            if s == 0 then cur else
              let gj := rowJ.getD cj 1
              if gj == 1 then cur.set cj (-s)
              else if Int.emod s gj == 0 then cur.set cj (-(Int.ediv s gj))
              else
                let g : ℤ := Int.ofNat (Nat.gcd gj.natAbs s.natAbs)
                let mult := Int.ediv gj g; let val := -(Int.ediv s g)
                (cur.map (mult * ·)).set cj val) v0
        let g := v.foldl (fun acc x => Nat.gcd acc x.natAbs) 0
        if g ≤ 1 then v else v.map (Int.ediv · (g : ℤ))

private def orientForLeptonsInt (lIdxs : List ℕ) (v : List ℤ) : List ℤ :=
  match lIdxs.find? fun l => v.getD l 0 != 0 with
  | some l => if v.getD l 0 < 0 then v.map (- ·) else v | none => v
private def positiveOnLeptonsInt (lIdxs : List ℕ) (v : List ℤ) : Bool :=
  !lIdxs.isEmpty && lIdxs.all fun l => decide (0 < v.getD l 0)
private def vecAddInt (u v : List ℤ) : List ℤ := List.zipWith (· + ·) u v
private def vecScaleInt (c : ℤ) (v : List ℤ) : List ℤ := v.map (c * ·)
private def normalizePrimInt (v : List ℤ) : List ℤ :=
  let g := v.foldl (fun acc x => Nat.gcd acc x.natAbs) 0
  if g ≤ 1 then v else v.map (Int.ediv · (g : ℤ))

private def findVerifiedLeptonWitnessFast (yuks : List YukawaTerm) (scOps : ScalarPotentialSummary)
    (nF n : ℕ) (lIdxs fixedScalars : List ℕ) (basis : List (List ℤ)) : Option (List ℤ × List ℤ) :=
  let oriented := basis.map (orientForLeptonsInt lIdxs)
  let cand? : Option (List ℤ) := match oriented.find? (positiveOnLeptonsInt lIdxs) with
    | some v => some v
    | none =>
        let rel := oriented.filter fun v => lIdxs.any fun l => v.getD l 0 != 0
        if rel.isEmpty then none
        else
          let sumV := rel.foldl vecAddInt (List.replicate n 0)
          if positiveOnLeptonsInt lIdxs sumV then some sumV
          else
            let wV := (List.range rel.length).foldl (fun acc k =>
              vecAddInt acc (vecScaleInt ((2 ^ k : ℕ) : ℤ) (rel.getD k []))) (List.replicate n 0)
            if positiveOnLeptonsInt lIdxs wV then some wV else none
  match cand? with
  | none => none
  | some v =>
      let iv := normalizePrimInt v; let qF := iv.take nF; let qS := iv.drop nF
      if checksOpsPreserveU1L yuks scOps qF qS && fixedScalars.all (fun j => qS.getD j 0 == 0) &&
         !lIdxs.isEmpty && lIdxs.all (fun l => decide (0 < qF.getD l 0)) then some (qF, qS) else none

/-- Candidate Majorana lepton pairs `(l₁, l₂)` (diagonal pairs first, then off-diagonal). -/
def candidateMajoranaPairs (nF : ℕ) (lIdxs : List ℕ) : List (ℕ × ℕ) :=
  let valid := lIdxs.filter (· < nF)
  (valid.map fun l => (l, l)) ++ (valid.flatMap fun l₁ => (valid.filter (l₁ < ·)).map fun l₂ => (l₁, l₂))

private def checkPairIntCert (nF n : ℕ) (lIdxs : List ℕ) (rows : List (List ℤ)) (hnf : IntRowHnf)
    (p : ℕ × ℕ) : Option (ℕ × ℕ × List ℤ) :=
  if decide (p.1 < nF) && decide (p.2 < nF) && lIdxs.contains p.1 && lIdxs.contains p.2 then
    match solveFromHnf rows hnf (majoranaTargetVec n p.1 p.2) with
    | .inIntSpan y => some (p.1, p.2, y)
    | _ => none
  else none

private def findIntMajoranaCert (nF n : ℕ) (lIdxs : List ℕ) (rows : List (List ℤ)) (hnf : IntRowHnf) :
    Option (ℕ × ℕ × List ℤ) :=
  (candidateMajoranaPairs nF lIdxs).findSome? (checkPairIntCert nF n lIdxs rows hnf)

private def checkPairZdWitness (nF n : ℕ) (yuks : List YukawaTerm) (scOps : ScalarPotentialSummary)
    (lIdxs fixedScalars : List ℕ) (rows : List (List ℤ)) (hnf : IntRowHnf) (p : ℕ × ℕ) :
    Option (ℕ × List ℤ × List ℤ) :=
  match solveFromHnf rows hnf (majoranaTargetVec n p.1 p.2) with
  | .inRatNotIntSpan d qVec =>
      let qF := qVec.take nF; let qS := qVec.drop nF; let dz : ℤ := (d : ℤ)
      if checksOpsPreserveZd yuks scOps d qF qS &&
         fixedScalars.all (fun j => Int.emod (qS.getD j 0) dz == 0) &&
         !lIdxs.isEmpty &&
         lIdxs.all (fun a => lIdxs.all fun b => Int.emod (qF.getD a 0 + qF.getD b 0) dz != 0) then
        some (d, qF, qS)
      else none
  | _ => none

private def findZdMajoranaWitness (nF n : ℕ) (yuks : List YukawaTerm) (scOps : ScalarPotentialSummary)
    (lIdxs fixedScalars : List ℕ) (rows : List (List ℤ)) (hnf : IntRowHnf) : Option (ℕ × List ℤ × List ℤ) :=
  (candidateMajoranaPairs nF lIdxs).findSome? (checkPairZdWitness nF n yuks scOps lIdxs fixedScalars rows hnf)

/-- Verified conserved Abelian symmetry witness (`U(1)` or discrete `ℤ_d`, `d ≥ 2`). -/
inductive ConservedSymmetryWitness where
  | u1 (qF qS : List ℤ)
  | zd (d : ℕ) (qF qS : List ℤ)
  deriving DecidableEq, Repr

/-- Certified two-sided classification of perturbative Abelian (`U(1)` and `ℤ_d`) protection of
Majorana neutrino masses:
- `majoranaForbiddenU1 qF qS`: verified `U(1)` symmetry with `qF(L) > 0` and `qS(allNeutral) = 0`;
- `majoranaForbiddenZd d qF qS`: verified discrete `ℤ_d` (`d ≥ 2`) with `qF(L₁) + qF(L₂) ≢ 0 (mod d)`
  and `qS(allNeutral) ≡ 0 (mod d)`;
- `majoranaExplicitCert l₁ l₂ y`: verified integer certificate `yᵀ A_higgs = e_{l₁} + e_{l₂}`,
  proving `L_{l₁} L_{l₂}` is **not forbidden by any `U(1)` or `ℤ_n` symmetry** under compiled
  operators + Higgs EWSB (accidental cancellations or vanishing couplings are not ruled out);
- `majoranaSpontaneousVevCert l₁ l₂ yAll higgsWitness`: verified integer certificate `yAllᵀ A_all = e_{l₁} + e_{l₂}`
  (not forbidden by any `U(1)` or `ℤ_n` once non-Higgs neutral VEVs turn on) paired with a verified
  `U(1)` or `ℤ_d` witness on `A_higgs` (forbidden by compiled interactions + Higgs EWSB alone);
- `undecided`: fail-safe fallback whenever no certified verdict was produced. -/
inductive LeptonNumberAnalysis where
  | majoranaForbiddenU1 (qF qS : List ℤ)
  | majoranaForbiddenZd (d : ℕ) (qF qS : List ℤ)
  | majoranaExplicitCert (l₁ l₂ : ℕ) (y : List ℤ)
  | majoranaSpontaneousVevCert (l₁ l₂ : ℕ) (yAll : List ℤ) (higgsWitness : ConservedSymmetryWitness)
  | undecided
  deriving DecidableEq, Repr

private def finishSpontOrZd (nF n : ℕ) (yuks : List YukawaTerm) (scOps : ScalarPotentialSummary)
    (lIdxs allNeutralIdxs : List ℕ) (rowsAll : List (List ℤ)) (hnfAll : IntRowHnf)
    (w : ConservedSymmetryWitness) : LeptonNumberAnalysis :=
  match findIntMajoranaCert nF n lIdxs rowsAll hnfAll with
  | some (l₁, l₂, yAll) => .majoranaSpontaneousVevCert l₁ l₂ yAll w
  | none => match findZdMajoranaWitness nF n yuks scOps lIdxs allNeutralIdxs rowsAll hnfAll with
    | some (d, qF, qS) => .majoranaForbiddenZd d qF qS
    | none => .undecided

/-- Core certified solver taking precompiled `(yuks, scOps)` so callers avoid redundant compilation. -/
def analyzeLeptonNumberWithOps (nF nS : ℕ) (yuks : List YukawaTerm) (scOps : ScalarPotentialSummary)
    (lIdxs higgsIdxs allNeutralIdxs : List ℕ) : LeptonNumberAnalysis :=
  let n := nF + nS; let rowsAll := opConstraintRowsOf nF nS yuks scOps allNeutralIdxs
  let hnfAll := hnfWithTransform (compressIntRows rowsAll) n
  match findVerifiedLeptonWitnessFast yuks scOps nF n lIdxs allNeutralIdxs (nullspaceBasisFromHnf hnfAll n) with
  | some (qF, qS) => .majoranaForbiddenU1 qF qS
  | none =>
      if allNeutralIdxs == higgsIdxs then
        match findIntMajoranaCert nF n lIdxs rowsAll hnfAll with
        | some (l₁, l₂, yAll) => .majoranaExplicitCert l₁ l₂ yAll
        | none => match findZdMajoranaWitness nF n yuks scOps lIdxs allNeutralIdxs rowsAll hnfAll with
          | some (d, qF, qS) => .majoranaForbiddenZd d qF qS
          | none => .undecided
      else
        let rowsHiggs := opConstraintRowsOf nF nS yuks scOps higgsIdxs
        let hnfHiggs := hnfWithTransform (compressIntRows rowsHiggs) n
        match findVerifiedLeptonWitnessFast yuks scOps nF n lIdxs higgsIdxs (nullspaceBasisFromHnf hnfHiggs n) with
        | some (qFH, qSH) => finishSpontOrZd nF n yuks scOps lIdxs allNeutralIdxs rowsAll hnfAll (.u1 qFH qSH)
        | none =>
            match findIntMajoranaCert nF n lIdxs rowsHiggs hnfHiggs with
            | some (l₁', l₂', yH) => .majoranaExplicitCert l₁' l₂' yH
            | none => match findZdMajoranaWitness nF n yuks scOps lIdxs higgsIdxs rowsHiggs hnfHiggs with
              | some (d, qFH, qSH) => finishSpontOrZd nF n yuks scOps lIdxs allNeutralIdxs rowsAll hnfAll (.zd d qFH qSH)
              | none => match findZdMajoranaWitness nF n yuks scOps lIdxs allNeutralIdxs rowsAll hnfAll with
                | some (d', qF, qS) => .majoranaForbiddenZd d' qF qS
                | none => .undecided

/-- Two-sided certified Abelian symmetry solver comparing `A_all` (all neutral-component scalars
fixed to zero) against `A_higgs` (EW Higgs doublets fixed to zero). -/
def analyzeLeptonNumber (m : LieModelSpec) (lIdxs higgsIdxs allNeutralIdxs : List ℕ) : LeptonNumberAnalysis :=
  analyzeLeptonNumberWithOps m.fermions.length m.scalars.length m.compiledYukawas m.compiledScalarOps
    lIdxs higgsIdxs allNeutralIdxs

/-- Propositional meaning of a verified `ConservedSymmetryWitness` (`U(1)` or `ℤ_d`). -/
def ConservedSymmetryWitness.Holds (m : LieModelSpec) (lIdxs fixedScalars : List ℕ) : ConservedSymmetryWitness → Prop
  | .u1 qF qS =>
      RenormOpsPreserveU1L m (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
      (∀ l ∈ lIdxs, 0 < qF.getD l 0) ∧ (∀ j ∈ fixedScalars, qS.getD j 0 = 0)
  | .zd d qF qS =>
      2 ≤ d ∧ RenormOpsPreserveZd m d (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
      (∀ l₁ ∈ lIdxs, ∀ l₂ ∈ lIdxs, ((qF.getD l₁ 0 + qF.getD l₂ 0 : ℤ) : ZMod d) ≠ 0) ∧
      (∀ j ∈ fixedScalars, (qS.getD j 0 : ZMod d) = 0)

private lemma findVerifiedLeptonWitnessFast_sound {m : LieModelSpec} {lIdxs fixedScalars : List ℕ}
    {basis : List (List ℤ)} {qF qS : List ℤ}
    (h : findVerifiedLeptonWitnessFast m.compiledYukawas m.compiledScalarOps m.fermions.length
      (m.fermions.length + m.scalars.length) lIdxs fixedScalars basis = some (qF, qS)) :
    RenormOpsPreserveU1L m (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
    (∀ l ∈ lIdxs, 0 < qF.getD l 0) ∧ (∀ j ∈ fixedScalars, qS.getD j 0 = 0) := by
  unfold findVerifiedLeptonWitnessFast at h; dsimp only at h
  split at h; · simp at h
  · split at h
    · rename_i hchk; cases h
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      exact ⟨leptonNumberWitness_satisfies_renormOpsPreserveU1L m _ _ hchk.1.1.1, hchk.2, hchk.1.1.2⟩
    · simp at h

private lemma findIntMajoranaCert_sound {nF n : ℕ} {lIdxs : List ℕ} {rows : List (List ℤ)} {hnf : IntRowHnf}
    {l₁ l₂ : ℕ} {y : List ℤ} (h : findIntMajoranaCert nF n lIdxs rows hnf = some (l₁, l₂, y)) :
    l₁ ∈ lIdxs ∧ l₂ ∈ lIdxs ∧ l₁ < nF ∧ l₂ < nF ∧ checkIntRowComb rows y (majoranaTargetVec n l₁ l₂) = true := by
  obtain ⟨_, p, _, _, hp, _⟩ := List.findSome?_eq_some_iff.mp h
  unfold checkPairIntCert at hp
  split at hp
  · rename_i hguard; simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at hguard
    cases hs : solveFromHnf rows hnf (majoranaTargetVec n p.1 p.2) with
    | inIntSpan y' =>
        rw [hs] at hp; simp only [Option.some.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl, rfl⟩
        exact ⟨hguard.1.2, hguard.2, hguard.1.1.1, hguard.1.1.2, solveFromHnf_inIntSpan_sound rows hnf _ _ hs⟩
    | inRatNotIntSpan _ _ => rw [hs] at hp; simp at hp
    | notInRatSpan => rw [hs] at hp; simp at hp
  · simp at hp

private lemma findZdMajoranaWitness_sound {m : LieModelSpec} {lIdxs fixedScalars : List ℕ}
    {rows : List (List ℤ)} {hnf : IntRowHnf} {d : ℕ} {qF qS : List ℤ}
    (h : findZdMajoranaWitness m.fermions.length (m.fermions.length + m.scalars.length)
      m.compiledYukawas m.compiledScalarOps lIdxs fixedScalars rows hnf = some (d, qF, qS)) :
    2 ≤ d ∧ RenormOpsPreserveZd m d (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
    (∀ l₁ ∈ lIdxs, ∀ l₂ ∈ lIdxs, ((qF.getD l₁ 0 + qF.getD l₂ 0 : ℤ) : ZMod d) ≠ 0) ∧
    (∀ j ∈ fixedScalars, (qS.getD j 0 : ZMod d) = 0) := by
  obtain ⟨_, p, _, _, hp, _⟩ := List.findSome?_eq_some_iff.mp h
  unfold checkPairZdWitness at hp
  split at hp
  · dsimp only at hp; split at hp
    · rename_i hchk; simp only [Option.some.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at hchk
      obtain ⟨hd, hzd⟩ := zdWitness_satisfies_renormOpsPreserveZd m _ _ _ hchk.1.1.1
      refine ⟨hd, hzd, fun a ha b hb h0 => ?_, fun j hj => ?_⟩
      · exact hchk.2 a ha b hb (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0))
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero (hchk.1.1.2 j hj))
    · simp at hp
  · simp at hp

/-- Propositional meaning of a certified `LeptonNumberAnalysis` verdict. -/
def LeptonNumberAnalysis.Sound.{u} (m : LieModelSpec) (lIdxs higgsIdxs allNeutralIdxs : List ℕ) :
    LeptonNumberAnalysis → Prop
  | .majoranaForbiddenU1 qF qS =>
      RenormOpsPreserveU1L m (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
      (∀ l ∈ lIdxs, 0 < qF.getD l 0) ∧ (∀ j ∈ allNeutralIdxs, qS.getD j 0 = 0)
  | .majoranaForbiddenZd d qF qS =>
      2 ≤ d ∧ RenormOpsPreserveZd m d (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
      (∀ l₁ ∈ lIdxs, ∀ l₂ ∈ lIdxs, ((qF.getD l₁ 0 + qF.getD l₂ 0 : ℤ) : ZMod d) ≠ 0) ∧
      (∀ j ∈ allNeutralIdxs, (qS.getD j 0 : ZMod d) = 0)
  | .majoranaExplicitCert l₁ l₂ y =>
      l₁ ∈ lIdxs ∧ l₂ ∈ lIdxs ∧ l₁ < m.fermions.length ∧ l₂ < m.fermions.length ∧
      checkIntRowComb (opConstraintRows m higgsIdxs) y (majoranaTargetVec (m.fermions.length + m.scalars.length) l₁ l₂) = true ∧
      ∀ (G : Type u) [AddCommGroup G] (qF qS : ℕ → G),
        RenormOpsPreserveAbelian m qF qS → (∀ j ∈ higgsIdxs, qS j = 0) → qF l₁ + qF l₂ = 0
  | .majoranaSpontaneousVevCert l₁ l₂ yAll w =>
      l₁ ∈ lIdxs ∧ l₂ ∈ lIdxs ∧ l₁ < m.fermions.length ∧ l₂ < m.fermions.length ∧
      checkIntRowComb (opConstraintRows m allNeutralIdxs) yAll (majoranaTargetVec (m.fermions.length + m.scalars.length) l₁ l₂) = true ∧
      (∀ (G : Type u) [AddCommGroup G] (qF qS : ℕ → G),
        RenormOpsPreserveAbelian m qF qS → (∀ j ∈ allNeutralIdxs, qS j = 0) → qF l₁ + qF l₂ = 0) ∧
      w.Holds m lIdxs higgsIdxs
  | .undecided => True

private lemma finishSpontOrZd_sound.{u} {m : LieModelSpec} {lIdxs higgsIdxs allNeutralIdxs : List ℕ}
    {hnfAll : IntRowHnf} {w : ConservedSymmetryWitness} (hw : w.Holds m lIdxs higgsIdxs) :
    (finishSpontOrZd m.fermions.length (m.fermions.length + m.scalars.length) m.compiledYukawas m.compiledScalarOps
      lIdxs allNeutralIdxs (opConstraintRows m allNeutralIdxs) hnfAll w).Sound.{u} m lIdxs higgsIdxs allNeutralIdxs := by
  unfold finishSpontOrZd
  cases hCertAll : findIntMajoranaCert m.fermions.length (m.fermions.length + m.scalars.length) lIdxs (opConstraintRows m allNeutralIdxs) hnfAll with
  | some t =>
      rcases t with ⟨l₁, l₂, yAll⟩; obtain ⟨hl₁, hl₂, hlt₁, hlt₂, hchkAll⟩ := findIntMajoranaCert_sound hCertAll
      exact ⟨hl₁, hl₂, hlt₁, hlt₂, hchkAll, fun G _ qF qS hP hF =>
        intRowComb_rules_out_all_abelian_symmetries m allNeutralIdxs l₁ l₂ yAll qF qS hP hF hlt₁ hlt₂ hchkAll, hw⟩
  | none =>
      cases hZdAll : findZdMajoranaWitness m.fermions.length (m.fermions.length + m.scalars.length) m.compiledYukawas m.compiledScalarOps lIdxs allNeutralIdxs (opConstraintRows m allNeutralIdxs) hnfAll with
      | some zA => exact findZdMajoranaWitness_sound hZdAll
      | none => trivial

/-- **Master Two-Sided Soundness Theorem for `analyzeLeptonNumber`:** certifies every non-`.undecided`
verdict with its full propositional `U(1)`, discrete `ℤ_d`, or universal Abelian row-duality guarantee. -/
theorem analyzeLeptonNumber_sound.{u} (m : LieModelSpec) (lIdxs higgsIdxs allNeutralIdxs : List ℕ) :
    (analyzeLeptonNumber m lIdxs higgsIdxs allNeutralIdxs).Sound.{u} m lIdxs higgsIdxs allNeutralIdxs := by
  unfold analyzeLeptonNumber analyzeLeptonNumberWithOps; dsimp only
  set rowsAll := opConstraintRowsOf m.fermions.length m.scalars.length m.compiledYukawas m.compiledScalarOps allNeutralIdxs
  generalize hnfWithTransform (compressIntRows rowsAll) (m.fermions.length + m.scalars.length) = hnfAll
  cases hU1 : findVerifiedLeptonWitnessFast m.compiledYukawas m.compiledScalarOps m.fermions.length (m.fermions.length + m.scalars.length) lIdxs allNeutralIdxs (nullspaceBasisFromHnf hnfAll (m.fermions.length + m.scalars.length)) with
  | some p => exact findVerifiedLeptonWitnessFast_sound hU1
  | none =>
      dsimp only; by_cases hEq : (allNeutralIdxs == higgsIdxs) = true
      · simp only [hEq, ↓reduceIte]; have hEq' : allNeutralIdxs = higgsIdxs := beq_iff_eq.mp hEq; subst hEq'
        cases hCertAll : findIntMajoranaCert m.fermions.length (m.fermions.length + m.scalars.length) lIdxs rowsAll hnfAll with
        | some t =>
            rcases t with ⟨l₁, l₂, yAll⟩; obtain ⟨hl₁, hl₂, hlt₁, hlt₂, hchkAll⟩ := findIntMajoranaCert_sound hCertAll
            exact ⟨hl₁, hl₂, hlt₁, hlt₂, hchkAll, fun G _ qF qS hP hF =>
              intRowComb_rules_out_all_abelian_symmetries m allNeutralIdxs l₁ l₂ yAll qF qS hP hF hlt₁ hlt₂ hchkAll⟩
        | none =>
            cases hZdAll : findZdMajoranaWitness m.fermions.length (m.fermions.length + m.scalars.length) m.compiledYukawas m.compiledScalarOps lIdxs allNeutralIdxs rowsAll hnfAll with
            | some zA => exact findZdMajoranaWitness_sound hZdAll | none => trivial
      · simp only [hEq]
        set rowsH := opConstraintRowsOf m.fermions.length m.scalars.length m.compiledYukawas m.compiledScalarOps higgsIdxs
        generalize hnfWithTransform (compressIntRows rowsH) (m.fermions.length + m.scalars.length) = hnfHiggs
        cases hU1H : findVerifiedLeptonWitnessFast m.compiledYukawas m.compiledScalarOps m.fermions.length (m.fermions.length + m.scalars.length) lIdxs higgsIdxs (nullspaceBasisFromHnf hnfHiggs (m.fermions.length + m.scalars.length)) with
        | some pH => exact finishSpontOrZd_sound (findVerifiedLeptonWitnessFast_sound hU1H)
        | none =>
            cases hCertH : findIntMajoranaCert m.fermions.length (m.fermions.length + m.scalars.length) lIdxs rowsH hnfHiggs with
            | some tH =>
                rcases tH with ⟨l₁', l₂', yH⟩; obtain ⟨hl₁', hl₂', hlt₁', hlt₂', hchkH⟩ := findIntMajoranaCert_sound hCertH
                exact ⟨hl₁', hl₂', hlt₁', hlt₂', hchkH, fun G _ qF qS hP hF =>
                  intRowComb_rules_out_all_abelian_symmetries m higgsIdxs l₁' l₂' yH qF qS hP hF hlt₁' hlt₂' hchkH⟩
            | none =>
                cases hZdH : findZdMajoranaWitness m.fermions.length (m.fermions.length + m.scalars.length) m.compiledYukawas m.compiledScalarOps lIdxs higgsIdxs rowsH hnfHiggs with
                | some zH => exact finishSpontOrZd_sound (findZdMajoranaWitness_sound hZdH)
                | none =>
                    cases hZdAll : findZdMajoranaWitness m.fermions.length (m.fermions.length + m.scalars.length) m.compiledYukawas m.compiledScalarOps lIdxs allNeutralIdxs rowsAll hnfAll with
                    | some zA => exact findZdMajoranaWitness_sound hZdAll | none => trivial

/-- Extract the lepton-doublet, Higgs-doublet, and all neutral-component scalar index lists for an
SM-like `SU(3) × SU(2) × U(1)^r` model. -/
def smLeptonSolverIndices (m : LieModelSpec)
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1) : List ℕ × List ℕ × List ℕ :=
  let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
  let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
  let u0 : Fin m.gauge.numU1 := ⟨0, hU⟩
  let lIdxs := (List.range m.fermions.length).filter fun i => match m.fermions[i]? with
    | some f => isTrivialRep (.su 3) (f.reps i3) && (suDynkinLabels 2 (f.reps i2)).getD 0 0 == 1 | none => false
  let qL : ℤ := match lIdxs.head? with
    | some i => (match m.fermions[i]? with | some f => f.u1Charges u0 | none => 0) | none => 0
  let allNeutralIdxs := (List.range m.scalars.length).filter fun j => match m.scalars[j]? with
    | some s => isTrivialRep (.su 3) (s.reps i3) && hasElectricallyNeutralComp qL ((suDynkinLabels 2 (s.reps i2)).getD 0 0) (s.u1Charges u0)
    | none => false
  let higgsIdxs := (List.range m.scalars.length).filter fun j => match m.scalars[j]? with
    | some s => !s.isReal && decide (qL ≠ 0) && isTrivialRep (.su 3) (s.reps i3) &&
        (suDynkinLabels 2 (s.reps i2)).getD 0 0 == 1 && (s.u1Charges u0).natAbs == qL.natAbs
    | none => false
  (lIdxs, higgsIdxs, allNeutralIdxs)

/-- SM-like specialization of `analyzeLeptonNumber`. -/
def analyzeSMLeptonNumber (m : LieModelSpec)
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1) : LeptonNumberAnalysis :=
  let (lIdxs, higgsIdxs, allNeutralIdxs) := smLeptonSolverIndices m hF hU
  analyzeLeptonNumber m lIdxs higgsIdxs allNeutralIdxs

def LeptonNumberAnalysis.isU1Conserved : LeptonNumberAnalysis → Bool | .majoranaForbiddenU1 _ _ => true | _ => false
def LeptonNumberAnalysis.isExplicitCert : LeptonNumberAnalysis → Bool | .majoranaExplicitCert _ _ _ => true | _ => false
def LeptonNumberAnalysis.isSpontaneousCert : LeptonNumberAnalysis → Bool | .majoranaSpontaneousVevCert _ _ _ _ => true | _ => false
def LeptonNumberAnalysis.isDecided : LeptonNumberAnalysis → Bool | .undecided => false | _ => true

theorem analyzeSMLeptonNumber_exists_u1_witness {m : LieModelSpec}
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1)
    (hc : (analyzeSMLeptonNumber m hF hU).isU1Conserved = true) :
    ∃ qF qS, analyzeSMLeptonNumber m hF hU = .majoranaForbiddenU1 qF qS ∧
      RenormOpsPreserveU1L m (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
      ∀ l ∈ (smLeptonSolverIndices m hF hU).1, 0 < qF.getD l 0 := by
  have hs := analyzeLeptonNumber_sound.{0} m (smLeptonSolverIndices m hF hU).1
    (smLeptonSolverIndices m hF hU).2.1 (smLeptonSolverIndices m hF hU).2.2
  have hdef : analyzeSMLeptonNumber m hF hU = analyzeLeptonNumber m (smLeptonSolverIndices m hF hU).1
      (smLeptonSolverIndices m hF hU).2.1 (smLeptonSolverIndices m hF hU).2.2 := rfl
  rw [← hdef] at hs; cases h : analyzeSMLeptonNumber m hF hU with
  | majoranaForbiddenU1 qF qS => rw [h] at hs; exact ⟨qF, qS, rfl, hs.1, hs.2.1⟩
  | _ => simp [h, LeptonNumberAnalysis.isU1Conserved] at hc

theorem analyzeSMLeptonNumber_exists_explicit_cert {m : LieModelSpec}
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1)
    (hc : (analyzeSMLeptonNumber m hF hU).isExplicitCert = true) :
    ∃ l₁ l₂ y, analyzeSMLeptonNumber m hF hU = .majoranaExplicitCert l₁ l₂ y ∧
      checkIntRowComb (opConstraintRows m (smLeptonSolverIndices m hF hU).2.1) y
        (majoranaTargetVec (m.fermions.length + m.scalars.length) l₁ l₂) = true ∧
      ∀ (G : Type) [AddCommGroup G] (qF qS : ℕ → G),
        RenormOpsPreserveAbelian m qF qS → (∀ j ∈ (smLeptonSolverIndices m hF hU).2.1, qS j = 0) → qF l₁ + qF l₂ = 0 := by
  have hs := analyzeLeptonNumber_sound.{0} m (smLeptonSolverIndices m hF hU).1
    (smLeptonSolverIndices m hF hU).2.1 (smLeptonSolverIndices m hF hU).2.2
  have hdef : analyzeSMLeptonNumber m hF hU = analyzeLeptonNumber m (smLeptonSolverIndices m hF hU).1
      (smLeptonSolverIndices m hF hU).2.1 (smLeptonSolverIndices m hF hU).2.2 := rfl
  rw [← hdef] at hs; cases h : analyzeSMLeptonNumber m hF hU with
  | majoranaExplicitCert l₁ l₂ y => rw [h] at hs; exact ⟨l₁, l₂, y, rfl, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  | _ => simp [h, LeptonNumberAnalysis.isExplicitCert] at hc

theorem analyzeSMLeptonNumber_exists_spontaneous_cert {m : LieModelSpec}
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1)
    (hc : (analyzeSMLeptonNumber m hF hU).isSpontaneousCert = true) :
    ∃ l₁ l₂ yAll w, analyzeSMLeptonNumber m hF hU = .majoranaSpontaneousVevCert l₁ l₂ yAll w ∧
      checkIntRowComb (opConstraintRows m (smLeptonSolverIndices m hF hU).2.2) yAll
        (majoranaTargetVec (m.fermions.length + m.scalars.length) l₁ l₂) = true ∧
      w.Holds m (smLeptonSolverIndices m hF hU).1 (smLeptonSolverIndices m hF hU).2.1 := by
  have hs := analyzeLeptonNumber_sound.{0} m (smLeptonSolverIndices m hF hU).1
    (smLeptonSolverIndices m hF hU).2.1 (smLeptonSolverIndices m hF hU).2.2
  have hdef : analyzeSMLeptonNumber m hF hU = analyzeLeptonNumber m (smLeptonSolverIndices m hF hU).1
      (smLeptonSolverIndices m hF hU).2.1 (smLeptonSolverIndices m hF hU).2.2 := rfl
  rw [← hdef] at hs; cases h : analyzeSMLeptonNumber m hF hU with
  | majoranaSpontaneousVevCert l₁ l₂ yAll w => rw [h] at hs; exact ⟨l₁, l₂, yAll, w, rfl, hs.2.2.2.2.1, hs.2.2.2.2.2.2⟩
  | _ => simp [h, LeptonNumberAnalysis.isSpontaneousCert] at hc

/-! ## 4. Physics Sanity-Check Suite (9 Benchmarks + Direct Stored-Certificate Checks) -/

/-- 1-gen `SM + H + h⁺`: both `L L h⁺` and `H H h⁻` vanish by symmetry, leaving exact `U(1)_L`. -/
def sm1GenChargedSingletTest : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge, [],
   [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩, ⟨false, ![hwTrivial, hwTrivial], ![6], Fin.elim0⟩]⟩
/-- 2-gen `SM + H + h⁺`: `L₁ L₂ h⁺` compiles, `H H h⁻` vanishes by Bose symmetry (`qS(h⁺) = -2 qF(L)`). -/
def sm2GenChargedSingletTest : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge ++ attachSM smHypercharge, [],
   [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩, ⟨false, ![hwTrivial, hwTrivial], ![6], Fin.elim0⟩]⟩
/-- Genuine 2-gen Zee model (`L₁, L₂` + `H₁, H₂, h⁺`): both `L₁ L₂ h⁺` and `H₁ H₂ h⁻` compile. -/
def sm2GenZeeTest : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge ++ attachSM smHypercharge, [],
   [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩, ⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩,
    ⟨false, ![hwTrivial, hwTrivial], ![6], Fin.elim0⟩]⟩
/-- Type-II seesaw test model (`SM + H + Δ` with `Δ ~ (1, 3, Y = 1)`). -/
def smTypeIITest : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge, [],
   [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩, ⟨false, ![hwTrivial, hwSUSym2], ![6], Fin.elim0⟩]⟩
/-- Type-III seesaw test model (`SM + Σ + H` with `Σ ~ (1, 3, Y = 0)`). -/
def smTypeIIITest : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge ++ [⟨![hwTrivial, hwSUSym2], ![0]⟩], [],
   [⟨false, ![hwTrivial, hwSUFund], ![3], Fin.elim0⟩]⟩
/-- Dirac `SM + ν_R` (`SU(3) × SU(2) × U(1)_Y × U(1)_{B-L}`) test model. -/
def smDiracBmLTest : LieModelSpec :=
  ⟨⟨[.su 3, .su 2], 2⟩, 0,
   [⟨![hwSUFund, hwSUFund], ![1, 1]⟩, ⟨![hwSUAntifund 3, hwTrivial], ![-4, -1]⟩,
    ⟨![hwSUAntifund 3, hwTrivial], ![2, -1]⟩, ⟨![hwTrivial, hwSUFund], ![-3, -3]⟩,
    ⟨![hwTrivial, hwTrivial], ![6, 3]⟩, ⟨![hwTrivial, hwTrivial], ![0, 3]⟩],
   [], [⟨false, ![hwTrivial, hwSUFund], ![3, 0], Fin.elim0⟩]⟩
/-- Singlet Majoron spontaneous-LNV test model (`SM + ν_R + H + φ` under `U(1)_Y × U(1)_{B-L}`). -/
def smMajoronTest : LieModelSpec :=
  ⟨⟨[.su 3, .su 2], 2⟩, 0, smDiracBmLTest.fermions, [],
   [⟨false, ![hwTrivial, hwSUFund], ![3, 0], Fin.elim0⟩, ⟨false, ![hwTrivial, hwTrivial], ![0, -6], Fin.elim0⟩]⟩

/-- Pre-verified integer row certificates for benchmark LNV models, checked directly by
`checkIntRowComb` without invoking the HNF solver. -/
theorem benchmark_stored_certificates_verified :
    checkIntRowComb (opConstraintRows sm1GenNuRModel [0]) [0, 0, 0, 2, -1, 0, 0, -2] (majoranaTargetVec 7 3 3) = true ∧
    checkIntRowComb (opConstraintRows smTypeIITest [0]) [0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, -2] (majoranaTargetVec 7 3 3) = true ∧
    checkIntRowComb (opConstraintRows smTypeIIITest [0]) [0, 0, 0, 2, -1, 0, 0, -2] (majoranaTargetVec 7 3 3) = true ∧
    checkIntRowComb (opConstraintRows sm2GenZeeTest [0, 1])
      [0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0] (majoranaTargetVec 13 3 3) = true ∧
    checkIntRowComb (opConstraintRows smMajoronTest [0, 1]) [0, 0, 0, 2, -1, 0, 0, 0, 0, 0, -2, 1] (majoranaTargetVec 8 3 3) = true ∧
    checksRenormOpsPreserveU1L smMajoronTest [0, 0, 0, 1, -1, -1] [0, 2] = true := by
  decide +kernel

/-- **Kernel-Verified Two-Sided Lepton-Number Solver Sanity Suite (9 Benchmark Models):**
certifies all 9 benchmark models via `analyzeSMLeptonNumber` and `analyzeLeptonNumber_sound`,
returning verified `U(1)` witnesses for `U(1)_L`-conserving models and verified integer row
certificates `yᵀ A = e_{l₁} + e_{l₂}` (Majorana mass not forbidden by any `U(1)` or `ℤ_n` symmetry)
for Type-I, Type-II, Type-III, 2-gen Zee, and Majoron. -/
theorem leptonNumberSolver_sanity_suite :
    (∃ qF qS, analyzeSMLeptonNumber sm1GenModel rfl (by decide) = .majoranaForbiddenU1 qF qS ∧
      RenormOpsPreserveU1L sm1GenModel (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧ 0 < qF.getD 3 0) ∧
    (∃ qF qS, analyzeSMLeptonNumber sm1GenChargedSingletTest rfl (by decide) = .majoranaForbiddenU1 qF qS ∧
      RenormOpsPreserveU1L sm1GenChargedSingletTest (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
      0 < qF.getD 3 0 ∧ sm1GenChargedSingletTest.compiledYukawas.length = 3 ∧ sm1GenChargedSingletTest.compiledScalarOps.cubics = []) ∧
    (∃ qF qS, analyzeSMLeptonNumber sm2GenChargedSingletTest rfl (by decide) = .majoranaForbiddenU1 qF qS ∧
      RenormOpsPreserveU1L sm2GenChargedSingletTest (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
      0 < qF.getD 3 0 ∧ qF.getD 8 0 = qF.getD 3 0 ∧ qS.getD 1 0 = -2 * qF.getD 3 0 ∧
      ⟨3, 8, .scalar 1⟩ ∈ sm2GenChargedSingletTest.compiledYukawas ∧ sm2GenChargedSingletTest.compiledScalarOps.cubics = []) ∧
    (⟨3, 8, .scalar 2⟩ ∈ sm2GenZeeTest.compiledYukawas ∧ sm2GenZeeTest.compiledScalarOps.cubics.length = 2 ∧
      ∃ l₁ l₂ y, analyzeSMLeptonNumber sm2GenZeeTest rfl (by decide) = .majoranaExplicitCert l₁ l₂ y ∧
        checkIntRowComb (opConstraintRows sm2GenZeeTest [0, 1]) y (majoranaTargetVec 13 l₁ l₂) = true) ∧
    (∃ l₁ l₂ y, analyzeSMLeptonNumber sm1GenNuRModel rfl (by decide) = .majoranaExplicitCert l₁ l₂ y ∧
      checkIntRowComb (opConstraintRows sm1GenNuRModel [0]) y (majoranaTargetVec 7 l₁ l₂) = true) ∧
    (∃ l₁ l₂ y, analyzeSMLeptonNumber smTypeIITest rfl (by decide) = .majoranaExplicitCert l₁ l₂ y ∧
      checkIntRowComb (opConstraintRows smTypeIITest [0]) y (majoranaTargetVec 7 l₁ l₂) = true) ∧
    (∃ l₁ l₂ y, analyzeSMLeptonNumber smTypeIIITest rfl (by decide) = .majoranaExplicitCert l₁ l₂ y ∧
      checkIntRowComb (opConstraintRows smTypeIIITest [0]) y (majoranaTargetVec 7 l₁ l₂) = true) ∧
    (∃ qF qS, analyzeSMLeptonNumber smDiracBmLTest rfl (by decide) = .majoranaForbiddenU1 qF qS ∧
      RenormOpsPreserveU1L smDiracBmLTest (fun i => qF.getD i 0) (fun j => qS.getD j 0) ∧
      0 < qF.getD 3 0 ∧ ⟨3, 5, .scalar 0⟩ ∈ smDiracBmLTest.compiledYukawas) ∧
    (⟨5, 5, .bare⟩ ∉ smMajoronTest.compiledYukawas ∧ ⟨5, 5, .scalar 1⟩ ∈ smMajoronTest.compiledYukawas ∧
      ∃ l₁ l₂ yAll w, analyzeSMLeptonNumber smMajoronTest rfl (by decide) = .majoranaSpontaneousVevCert l₁ l₂ yAll w ∧
        checkIntRowComb (opConstraintRows smMajoronTest [0, 1]) yAll (majoranaTargetVec 8 l₁ l₂) = true ∧
        w.Holds smMajoronTest [3] [0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨qF, qS, h, hP, hpos⟩ := analyzeSMLeptonNumber_exists_u1_witness (m := sm1GenModel) rfl (by decide) (by decide +kernel)
    exact ⟨qF, qS, h, hP, hpos 3 (by decide +kernel)⟩
  · obtain ⟨qF, qS, h, hP, hpos⟩ := analyzeSMLeptonNumber_exists_u1_witness (m := sm1GenChargedSingletTest) rfl (by decide) (by decide +kernel)
    exact ⟨qF, qS, h, hP, hpos 3 (by decide +kernel), by decide +kernel, by decide +kernel⟩
  · obtain ⟨qF, qS, h, hP, hpos⟩ := analyzeSMLeptonNumber_exists_u1_witness (m := sm2GenChargedSingletTest) rfl (by decide) (by decide +kernel)
    have h1 : yukawaTermCharge (fun i => qF.getD i 0) (fun j => qS.getD j 0) ⟨3, 4, .scalarConj 0⟩ = 0 := hP.1 _ (by decide +kernel)
    have h2 : yukawaTermCharge (fun i => qF.getD i 0) (fun j => qS.getD j 0) ⟨4, 8, .scalarConj 0⟩ = 0 := hP.1 _ (by decide +kernel)
    have h3 : yukawaTermCharge (fun i => qF.getD i 0) (fun j => qS.getD j 0) ⟨3, 8, .scalar 1⟩ = 0 := hP.1 _ (by decide +kernel)
    simp only [yukawaTermCharge, scalarRefCharge] at h1 h2 h3
    exact ⟨qF, qS, h, hP, hpos 3 (by decide +kernel), by omega, by omega, by decide +kernel, by decide +kernel⟩
  · obtain ⟨l₁, l₂, y, h, hchk, _⟩ := analyzeSMLeptonNumber_exists_explicit_cert (m := sm2GenZeeTest) rfl (by decide) (by decide +kernel)
    exact ⟨by decide +kernel, by decide +kernel, l₁, l₂, y, h, by simpa [show (smLeptonSolverIndices sm2GenZeeTest rfl (by decide)).2.1 = [0, 1] by decide +kernel, show sm2GenZeeTest.fermions.length + sm2GenZeeTest.scalars.length = 13 by decide] using hchk⟩
  · obtain ⟨l₁, l₂, y, h, hchk, _⟩ := analyzeSMLeptonNumber_exists_explicit_cert (m := sm1GenNuRModel) rfl (by decide) (by decide +kernel)
    exact ⟨l₁, l₂, y, h, by simpa [show (smLeptonSolverIndices sm1GenNuRModel rfl (by decide)).2.1 = [0] by decide +kernel, show sm1GenNuRModel.fermions.length + sm1GenNuRModel.scalars.length = 7 by decide] using hchk⟩
  · obtain ⟨l₁, l₂, y, h, hchk, _⟩ := analyzeSMLeptonNumber_exists_explicit_cert (m := smTypeIITest) rfl (by decide) (by decide +kernel)
    exact ⟨l₁, l₂, y, h, by simpa [show (smLeptonSolverIndices smTypeIITest rfl (by decide)).2.1 = [0] by decide +kernel, show smTypeIITest.fermions.length + smTypeIITest.scalars.length = 7 by decide] using hchk⟩
  · obtain ⟨l₁, l₂, y, h, hchk, _⟩ := analyzeSMLeptonNumber_exists_explicit_cert (m := smTypeIIITest) rfl (by decide) (by decide +kernel)
    exact ⟨l₁, l₂, y, h, by simpa [show (smLeptonSolverIndices smTypeIIITest rfl (by decide)).2.1 = [0] by decide +kernel, show smTypeIIITest.fermions.length + smTypeIIITest.scalars.length = 7 by decide] using hchk⟩
  · obtain ⟨qF, qS, h, hP, hpos⟩ := analyzeSMLeptonNumber_exists_u1_witness (m := smDiracBmLTest) rfl (by decide) (by decide +kernel)
    exact ⟨qF, qS, h, hP, hpos 3 (by decide +kernel), by decide +kernel⟩
  · obtain ⟨l₁, l₂, yAll, w, h, hchk, hW⟩ := analyzeSMLeptonNumber_exists_spontaneous_cert (m := smMajoronTest) rfl (by decide) (by decide +kernel)
    have hidx : smLeptonSolverIndices smMajoronTest rfl (by decide) = ([3], [0], [0, 1]) := by decide +kernel
    exact ⟨by decide +kernel, by decide +kernel, l₁, l₂, yAll, w, h, by simpa [hidx, show smMajoronTest.fermions.length + smMajoronTest.scalars.length = 8 by decide] using hchk, by simpa [hidx] using hW⟩

end EverythingIsALie.Foundations.Parameters