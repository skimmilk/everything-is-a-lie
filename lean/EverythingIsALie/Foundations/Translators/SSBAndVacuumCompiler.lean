/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.SSBAndVacuumBase
import EverythingIsALie.Foundations.Translators.GUTBreakingAndYukawa
import EverythingIsALie.Foundations.Translators.GroupTheoryTranslator

/-!
# Executable Vacuum & Spontaneous Symmetry Breaking Compiler

Builds on `SSBAndVacuumBase` (electroweak `M²_EW`, Goldstone rank/kernel, CCB obstructions,
SM/2HDM stability, and Li 1974 `SU(5)` `24_H` minimization) to provide:
1. **Lie-Algebra Dimension Drops & GUT/PS Goldstone Counts (`gut_breaking_goldstone_counts`)**:
   exact natural-number Lie-algebra dimensions `dimReductiveGroup` certified against `dimAlgOf`,
   yielding exact Goldstone counts for `SU(2)×U(1) → U(1)_em` (`3`), `SU(5) → G_SM` (`12`),
   `SO(10) → SU(5)×U(1)` (`20`), `SO(10) → PS` (`24`), `PS → G_SM` (`9`), and `SO(10) → G_SM` (`33`).
2. **Executable Pure-Data Vacuum & SSB Compiler (`compileVacuumSSB : LieModelSpec → VacuumSSBReport`)**:
   pure-data output (zero `Prop` fields) inspecting `m.gauge` and `m.scalars` algorithmically across
   `SU(3)×SU(2)×U(1)^r`, `SU(5)`, `SO(10)`, and Pati–Salam `SU(4)×SU(2)_L×SU(2)_R`.
3. **Universal Conservation & Benchmark Soundness Suite**:
   universal `goldstone_plus_unbroken_eq_dimGauge` for every `LieModelSpec`, plus exact kernel-checked
   soundness theorems on SM, minimal `SU(5)` (`24_H + 5_H` and `75_H + 5_H`), `SO(10)`, Pati–Salam,
   unbroken/no-EWSB `SU(5)`, and colored/charged-only CCB-rejected decoys.
-/

open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator
open EverythingIsALie.Gauge.CertifiedReductive

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.RGAndLikelihood
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Foundations.Occam
/-! ## 1. Lie-Algebra Dimensions and GUT / Pati–Salam Goldstone Counts -/

/-- Exact natural-number Lie-algebra dimension of a compact simple Lie factor. -/
def dimSimpleFactor : SimpleFactor → ℕ
  | .su n => n * n - 1
  | .so n => n * (n - 1) / 2
  | .sp k => k * (2 * k + 1)
  | .g2 => 14 | .f4 => 52 | .e6 => 78 | .e7 => 133 | .e8 => 248

/-- Exact natural-number Lie-algebra dimension `dim(𝔤)` of a compact reductive gauge group. -/
def dimReductiveGroup (G : ReductiveGroup) : ℕ :=
  (G.simpleFactors.map dimSimpleFactor).sum + G.numU1

/-- Canonical subgroup gauge groups for electroweak, `SU(5)`, Pati–Salam, and `SO(10)` breaking chains. -/
abbrev ewGroup : ReductiveGroup := ⟨[.su 2], 1⟩
abbrev u1emGroup : ReductiveGroup := ⟨[], 1⟩
abbrev su3xU1emGroup : ReductiveGroup := ⟨[.su 3], 1⟩
abbrev su4xU1Group : ReductiveGroup := ⟨[.su 4], 1⟩
abbrev su5xU1Group : ReductiveGroup := ⟨[.su 5], 1⟩

/-- **Exact Lie-Algebra Dimension Drops & Goldstone Counts** across EW, `SU(5)`, Pati–Salam, and
`SO(10)` symmetry-breaking chains, certified against `CertifiedReductive.dimAlgOf`. -/
theorem gut_breaking_goldstone_counts :
    dimReductiveGroup ewGroup - dimReductiveGroup u1emGroup = 3 ∧
    dimReductiveGroup smGroup - dimReductiveGroup su3xU1emGroup = 3 ∧
    dimReductiveGroup su5Group - dimReductiveGroup smGroup = 12 ∧
    dimReductiveGroup su5Group - dimReductiveGroup su4xU1Group = 8 ∧
    dimReductiveGroup su5Group - dimReductiveGroup su3xU1emGroup = 15 ∧
    dimReductiveGroup so10Group - dimReductiveGroup su5xU1Group = 20 ∧
    dimReductiveGroup so10Group - dimReductiveGroup patiSalamGroup = 24 ∧
    dimReductiveGroup patiSalamGroup - dimReductiveGroup smGroup = 9 ∧
    dimReductiveGroup so10Group - dimReductiveGroup smGroup = 33 ∧
    dimReductiveGroup so10Group - dimReductiveGroup su3xU1emGroup = 36 ∧
    (∀ F ∈ ([.su 2, .su 3, .su 4, .su 5, .so 10, .sp 2, .g2, .f4, .e6, .e7, .e8] : List SimpleFactor),
      (dimSimpleFactor F : ℚ) = dimAlgOf F) := by
  decide +kernel

/-! ## 2. Executable Pure-Data Vacuum & SSB Compiler (`compileVacuumSSB`) -/

/-- Classification of the tree-level vacuum / symmetry-breaking status of a `LieModelSpec`. -/
inductive VacuumStatus where
  | viableSMVacuum
  | noEWSBScalar
  | unbrokenGUT
  | nonCustodialTripletPresent
  | coloredOrChargedOnly
  | unsupportedGauge
  deriving DecidableEq, Repr

/-- Pure-data vacuum and SSB report compiled algorithmically from `LieModelSpec` (zero `Prop` fields). -/
structure VacuumSSBReport where
  status : VacuumStatus
  dimGauge : ℕ
  dimUnbroken : ℕ
  goldstoneCount : ℕ
  physicalScalarRealDofs : ℕ
  freeVevDials : ℕ
  custodialTreeExact : Bool
  deriving DecidableEq, Repr

/-- Real scalar degrees of freedom contributed by a single `ScalarMultipletSpec`. -/
def scalarRealDofs (G : ReductiveGroup) {numZ2 : ℕ} (s : ScalarMultipletSpec G numZ2) : ℕ :=
  let d := ratToNat (multipletDim G s.reps)
  if s.isReal then d else 2 * d

/-- Total real scalar degrees of freedom across all scalar multiplets of `m`. -/
def totalScalarRealDofs (m : LieModelSpec) : ℕ :=
  (m.scalars.map (scalarRealDofs m.gauge)).sum

private def smHyperchargeUnit (m : LieModelSpec)
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1) : ℤ :=
  let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
  let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
  let u0 : Fin m.gauge.numU1 := ⟨0, hU⟩
  let fUnit := m.fermions.findSome? fun f =>
    if isTrivialRep (.su 3) (f.reps i3) && (suDynkinLabels 2 (f.reps i2)).getD 0 0 == 1 && f.u1Charges u0 != 0
    then some (f.u1Charges u0) else none
  match fUnit with
  | some q => q
  | none =>
      let sUnit := m.scalars.findSome? fun s =>
        if isTrivialRep (.su 3) (s.reps i3) && (suDynkinLabels 2 (s.reps i2)).getD 0 0 == 1 && s.u1Charges u0 != 0
        then some (s.u1Charges u0) else none
      sUnit.getD 1

private def compileSMVacuumSSB (m : LieModelSpec)
    (hF : m.gauge.simpleFactors = [.su 3, .su 2]) (hU : 1 ≤ m.gauge.numU1) : VacuumSSBReport :=
  let i3 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hF]; decide⟩
  let i2 : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hF]; decide⟩
  let u0 : Fin m.gauge.numU1 := ⟨0, hU⟩
  let dG := dimReductiveGroup m.gauge
  let tot := totalScalarRealDofs m
  let qL := smHyperchargeUnit m hF hU
  let isColorSinglet (s : ScalarMultipletSpec m.gauge m.numZ2) : Bool := isTrivialRep (.su 3) (s.reps i3)
  let twoI (s : ScalarMultipletSpec m.gauge m.numZ2) : ℕ := (suDynkinLabels 2 (s.reps i2)).getD 0 0
  let hasNeutral (s : ScalarMultipletSpec m.gauge m.numZ2) : Bool :=
    isColorSinglet s && hasElectricallyNeutralComp qL (twoI s) (s.u1Charges u0)
  let isEWSB (s : ScalarMultipletSpec m.gauge m.numZ2) : Bool :=
    hasNeutral s && decide (0 < twoI s) && s.u1Charges u0 != 0
  let isNonCust (s : ScalarMultipletSpec m.gauge m.numZ2) : Bool :=
    hasNeutral s && decide (0 < twoI s) && !isCustodialEWScalar qL s.isReal (twoI s) (s.u1Charges u0)
  let brokenExtraU1 := ((List.finRange m.gauge.numU1).filter fun a =>
    decide (0 < a.1) && m.scalars.any fun s => hasNeutral s && s.u1Charges a != 0).length
  if m.scalars.isEmpty then
    ⟨.noEWSBScalar, dG, dG, 0, tot, 0, false⟩
  else if !(m.scalars.any hasNeutral) then
    ⟨.coloredOrChargedOnly, dG, dG, 0, tot, 0, false⟩
  else if !(m.scalars.any isEWSB) then
    let gCount := brokenExtraU1
    ⟨.noEWSBScalar, dG, dG - gCount, gCount, tot - gCount, gCount, false⟩
  else
    let gCount := 3 + brokenExtraU1
    let ewVevCount := (m.scalars.filter fun s => hasNeutral s && decide (0 < twoI s)).length
    let hasNC := m.scalars.any isNonCust
    let st := if hasNC then VacuumStatus.nonCustodialTripletPresent else VacuumStatus.viableSMVacuum
    ⟨st, dG, dG - gCount, gCount, tot - gCount, ewVevCount + brokenExtraU1, !hasNC⟩

private def compileSU5VacuumSSB (m : LieModelSpec) (hG : m.gauge = su5Group) : VacuumSSBReport :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  let tot := totalScalarRealDofs m
  let hasGUT := m.scalars.any fun s => su5ScalarHasSMSinglet (s.reps i0)
  let hasEW := m.scalars.any fun s => su5ScalarHasEWDoublet (s.reps i0)
  let hasNC := m.scalars.any fun s => su5ScalarHasNonCustodialTriplet (s.reps i0)
  if !hasGUT then ⟨.unbrokenGUT, 24, 24, 0, tot, 0, false⟩
  else if !hasEW then ⟨.noEWSBScalar, 24, 12, 12, tot - 12, 1, false⟩
  else ⟨.viableSMVacuum, 24, 9, 15, tot - 15, 2, !hasNC⟩

private def compileSO10VacuumSSB (m : LieModelSpec) (hG : m.gauge = so10Group) : VacuumSSBReport :=
  let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  let tot := totalScalarRealDofs m
  let hasGUT := m.scalars.any fun s => so10ScalarHasGUTSinglet (s.reps i0)
  let hasBmL := m.scalars.any fun s => so10ScalarHasBmLSinglet (s.reps i0)
  let hasEW := m.scalars.any fun s => so10ScalarHasEWDoublet (s.reps i0)
  let hasNC := m.scalars.any fun s => so10ScalarHasNonCustodialTriplet (s.reps i0)
  if !hasGUT || !hasBmL then ⟨.unbrokenGUT, 45, 45, 0, tot, 0, false⟩
  else if !hasEW then ⟨.noEWSBScalar, 45, 12, 33, tot - 33, 2, false⟩
  else ⟨.viableSMVacuum, 45, 9, 36, tot - 36, 3, !hasNC⟩

private def psBreaksToSM (r4 rL rR : HighestWeight) : Bool :=
  let p4 := suNormPart 4 r4
  let twoIL := (suDynkinLabels 2 rL).getD 0 0
  let twoIR := (suDynkinLabels 2 rR).getD 0 0
  let is4or4bar := p4 == suNormPart 4 hwSUFund || p4 == suNormPart 4 (hwSUAntifund 4)
  let is10or10bar := p4 == suNormPart 4 hwSUSym2 || p4 == [2, 2, 2, 0]
  twoIL == 0 && ((is4or4bar && twoIR == 1) || (is10or10bar && twoIR == 2))

private def psHasEWDoublet (r4 rL rR : HighestWeight) : Bool :=
  let p4 := suNormPart 4 r4
  let twoIL := (suDynkinLabels 2 rL).getD 0 0
  let twoIR := (suDynkinLabels 2 rR).getD 0 0
  (isTrivialRep (.su 4) r4 || p4 == suNormPart 4 (hwSUAdjoint 4)) && twoIL == 1 && twoIR == 1

private def compilePSVacuumSSB (m : LieModelSpec) (hG : m.gauge = patiSalamGroup) : VacuumSSBReport :=
  let i4 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hG]; decide⟩
  let iL : Fin m.gauge.simpleFactors.length := ⟨1, by rw [hG]; decide⟩
  let iR : Fin m.gauge.simpleFactors.length := ⟨2, by rw [hG]; decide⟩
  let tot := totalScalarRealDofs m
  let hasPS := m.scalars.any fun s => psBreaksToSM (s.reps i4) (s.reps iL) (s.reps iR)
  let hasEW := m.scalars.any fun s => psHasEWDoublet (s.reps i4) (s.reps iL) (s.reps iR)
  let hasNC := m.scalars.any fun s => decide (2 ≤ (suDynkinLabels 2 (s.reps iL)).getD 0 0)
  if !hasPS then ⟨.unbrokenGUT, 21, 21, 0, tot, 0, false⟩
  else if !hasEW then ⟨.noEWSBScalar, 21, 12, 9, tot - 9, 1, false⟩
  else ⟨.viableSMVacuum, 21, 9, 12, tot - 12, 2, !hasNC⟩

/-- **Executable Pure-Data Vacuum & SSB Compiler:** analyzes `m.gauge` and `m.scalars` across
`SU(3)×SU(2)×U(1)^r`, `SU(5)`, `SO(10)`, and Pati–Salam `SU(4)×SU(2)_L×SU(2)_R`. -/
def compileVacuumSSB (m : LieModelSpec) : VacuumSSBReport :=
  if hSM : m.gauge.simpleFactors = [.su 3, .su 2] ∧ 1 ≤ m.gauge.numU1 then
    compileSMVacuumSSB m hSM.1 hSM.2
  else if hSU5 : m.gauge = su5Group then
    compileSU5VacuumSSB m hSU5
  else if hSO10 : m.gauge = so10Group then
    compileSO10VacuumSSB m hSO10
  else if hPS : m.gauge = patiSalamGroup then
    compilePSVacuumSSB m hPS
  else
    let d := dimReductiveGroup m.gauge
    ⟨.unsupportedGauge, d, d, 0, totalScalarRealDofs m, 0, false⟩

private lemma filter_pos_finRange_le (n : ℕ) (p : Fin n → Bool) :
    ((List.finRange n).filter fun a => decide (0 < a.1) && p a).length ≤ n - 1 := by
  cases n with
  | zero => simp
  | succ k =>
    have hsub : ((List.finRange (k + 1)).filter fun a => decide (0 < a.1) && p a).length ≤
        ((List.finRange (k + 1)).filter fun a => decide (0 < a.1)).length := by
      have hle : ∀ l : List (Fin (k + 1)),
          (l.filter fun a => decide (0 < a.1) && p a).length ≤
          (l.filter fun a => decide (0 < a.1)).length := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases hx : 0 < x.1
          · cases hpx : p x
            · simp only [hx, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
            · simp only [hx, decide_true, Bool.true_and, ↓reduceIte, List.length_cons]
              omega
          · simp only [hx, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact ih
      exact hle _
    have hpos : ((List.finRange (k + 1)).filter fun a => decide (0 < a.1)).length = k := by
      rw [List.finRange_succ]; simp only [List.filter_cons, Fin.val_zero, lt_self_iff_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_map, List.length_map]
      have hall : (List.finRange k).filter ((fun a : Fin (k + 1) => decide (0 < a.1)) ∘ Fin.succ) =
          List.finRange k := List.filter_eq_self.mpr fun a _ => by simp
      rw [hall, List.length_finRange]
    omega

/-- **Universal Goldstone Conservation Theorem:** for EVERY `LieModelSpec`, the compiled
Goldstone count and unbroken gauge dimension sum exactly to the full gauge-algebra dimension
`dimGauge`. -/
theorem goldstone_plus_unbroken_eq_dimGauge (m : LieModelSpec) :
    let r := compileVacuumSSB m
    r.goldstoneCount + r.dimUnbroken = r.dimGauge ∧ r.dimGauge = dimReductiveGroup m.gauge := by
  dsimp only [compileVacuumSSB]
  split_ifs with hSM hSU5 hSO10 hPS
  · dsimp only [compileSMVacuumSSB]
    have hdG : dimReductiveGroup m.gauge = 11 + m.gauge.numU1 := by
      simp [dimReductiveGroup, hSM.1, dimSimpleFactor]
    have hU := hSM.2
    have hle := filter_pos_finRange_le m.gauge.numU1
      (fun a => m.scalars.any fun s =>
        isTrivialRep (.su 3) (s.reps ⟨0, by rw [hSM.1]; decide⟩) &&
        hasElectricallyNeutralComp (smHyperchargeUnit m hSM.1 hSM.2)
          ((suDynkinLabels 2 (s.reps ⟨1, by rw [hSM.1]; decide⟩)).getD 0 0)
          (s.u1Charges ⟨0, hSM.2⟩) &&
        s.u1Charges a != 0)
    split_ifs <;> (dsimp only; refine ⟨by omega, rfl⟩)
  · have hd : dimReductiveGroup m.gauge = 24 := by rw [hSU5]; decide
    dsimp only [compileSU5VacuumSSB]; split_ifs <;> (dsimp only; exact ⟨by omega, hd.symm⟩)
  · have hd : dimReductiveGroup m.gauge = 45 := by rw [hSO10]; decide
    dsimp only [compileSO10VacuumSSB]; split_ifs <;> (dsimp only; exact ⟨by omega, hd.symm⟩)
  · have hd : dimReductiveGroup m.gauge = 21 := by rw [hPS]; decide
    dsimp only [compilePSVacuumSSB]; split_ifs <;> (dsimp only; exact ⟨by omega, hd.symm⟩)
  · exact ⟨Nat.zero_add _, rfl⟩

/-! ## 3. Benchmark Models & Exact Compiler Soundness Suite -/

/-- Minimal Pati–Salam model `SU(4) × SU(2)_L × SU(2)_R` with bidoublet `Φ(1,2,2)` and `χ_R(4,1,2)`. -/
def patiSalamMinimalModel : LieModelSpec :=
  ⟨patiSalamGroup, 0, patiSalamSpec, [],
   [⟨false, ![hwTrivial, hwSUFund, hwSUFund], Fin.elim0, Fin.elim0⟩,
    ⟨false, ![hwSUFund, hwTrivial, hwSUFund], Fin.elim0, Fin.elim0⟩]⟩

/-- `SU(5)` with `24_H` only (breaks `SU(5) → G_SM` with 12 Goldstones, but no EW Higgs doublet). -/
def su5AdjointOnlyModel : LieModelSpec :=
  ⟨su5Group, 0, su5Spec, [], [⟨true, ![hwSUAdjoint 5], Fin.elim0, Fin.elim0⟩]⟩

/-- `SU(5)` with `75_H + 5_H` (GUT breaking with no `SU(2)_L` triplet in the scalar sector). -/
def su5Custodial75Model : LieModelSpec :=
  ⟨su5Group, 0, su5Spec, [],
   [⟨true, ![hwSU5_75], Fin.elim0, Fin.elim0⟩, ⟨false, ![hwSUFund], Fin.elim0, Fin.elim0⟩]⟩

/-- SM with a colored scalar `(3, 1, Y = 1/3)` only (CCB-rejected). -/
def smColoredOnlyModel : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge, [], [⟨false, ![hwSUFund, hwTrivial], ![2], Fin.elim0⟩]⟩

/-- SM with a doubly-charged singlet `(1, 1, Y = 2)` only (charge-breaking rejected). -/
def smChargedOnlyModel : LieModelSpec :=
  ⟨smGroup, 0, attachSM smHypercharge, [], [⟨false, ![hwTrivial, hwTrivial], ![12], Fin.elim0⟩]⟩

/-- Exact SM vacuum compilation (`12 → 9`, 3 Goldstones, 1 physical Higgs, `ρ_tree = 1`). -/
theorem compileVacuumSSB_sm_exact :
    compileVacuumSSB sm1GenModel = ⟨.viableSMVacuum, 12, 9, 3, 1, 1, true⟩ := by
  decide +kernel

/-- Exact minimal `SU(5)` (`24_H + 5_H`) compilation (`24 → 9`, 15 Goldstones, 19 physical scalar dofs),
plus custodial `75_H + 5_H` contrast (`custodialTreeExact = true`). -/
theorem compileVacuumSSB_su5_24_5_exact :
    compileVacuumSSB su5BrokenModel = ⟨.viableSMVacuum, 24, 9, 15, 19, 2, false⟩ ∧
    compileVacuumSSB su5Custodial75Model = ⟨.viableSMVacuum, 24, 9, 15, 70, 2, true⟩ := by
  decide +kernel

/-- Exact `SO(10)` compilation (`45 → 9`, 36 Goldstones) for both `10_H + 126̄_H + 45_H` and
Witten's `10_H + 16_H + 45_H`. -/
theorem compileVacuumSSB_so10_exact :
    compileVacuumSSB so10Realistic1Gen = ⟨.viableSMVacuum, 45, 9, 36, 271, 3, false⟩ ∧
    compileVacuumSSB so10Witten1Gen = ⟨.viableSMVacuum, 45, 9, 36, 51, 3, false⟩ := by
  decide +kernel

/-- Exact Pati–Salam (`Φ(1,2,2) + χ_R(4,1,2)`) compilation (`21 → 9`, 12 Goldstones, 12 physical
scalar dofs, exact tree-level custodial symmetry). -/
theorem compileVacuumSSB_ps_exact :
    compileVacuumSSB patiSalamMinimalModel = ⟨.viableSMVacuum, 21, 9, 12, 12, 2, true⟩ := by
  decide +kernel

/-- Unbroken `SU(5)` (`5_H` only, no GUT-breaking singlet) and `24_H`-only `SU(5)` (breaks to
`G_SM` with 12 Goldstones, no EWSB doublet). -/
theorem compileVacuumSSB_unbroken_su5_no_ewsb :
    compileVacuumSSB su5MinimalModel = ⟨.unbrokenGUT, 24, 24, 0, 10, 0, false⟩ ∧
    compileVacuumSSB su5AdjointOnlyModel = ⟨.noEWSBScalar, 24, 12, 12, 12, 1, false⟩ := by
  decide +kernel

/-- Colored-only, charged-only, non-custodial Type-II triplet, Majoron `U(1)_{B-L}`, and
unsupported-gauge sanity checks. -/
theorem compileVacuumSSB_colored_only_rejected :
    compileVacuumSSB smColoredOnlyModel = ⟨.coloredOrChargedOnly, 12, 12, 0, 6, 0, false⟩ ∧
    compileVacuumSSB smChargedOnlyModel = ⟨.coloredOrChargedOnly, 12, 12, 0, 2, 0, false⟩ ∧
    compileVacuumSSB smTypeIITest = ⟨.nonCustodialTripletPresent, 12, 9, 3, 7, 2, false⟩ ∧
    compileVacuumSSB smMajoronTest = ⟨.viableSMVacuum, 13, 9, 4, 2, 2, true⟩ ∧
    (compileVacuumSSB su3VectorlikeModel).status = .unsupportedGauge := by
  decide +kernel

end EverythingIsALie.Foundations.Translators