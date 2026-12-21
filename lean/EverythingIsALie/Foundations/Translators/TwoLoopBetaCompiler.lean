/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.AutomatedTheorySearchCompiler
import EverythingIsALie.Gauge.RG.MachacekVaughnRG
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Rational 2-Loop Machacek–Vaughn Compiler, Window Extractor & Padé Shift Bounds

Provides the computable rational 2-loop RG compilation layer, exact linear-system floating-threshold
window extractor, and certified Padé `[2/2]` rational bounds for analytic 2-loop RG shifts:

1. **Exact Pure-Gauge Machacek–Vaughn 2-Loop Compiler (`compileBeta2`):**
   Computes the exact rational `3 × 3` 2-loop gauge beta matrix `B_{ab}` in GUT factor order
   `(0 = U(1)_Y with k_Y = 3/5, 1 = SU(2)_L, 2 = SU(3)_c)` directly from `repDim`, `dimAlgOf`,
   and `repDynkinIndex` in `Gauge.CertifiedReductiveEnumerator`. Kernel-verified on SM (matching
   `MachacekVaughnRG.reductiveBeta2`) and Minimal Split-SUSY (Giudice–Romanino 2004, eq. 37).
2. **Exact `N = 1` Supersymmetric 2-Loop Compiler (`compileSusyBeta2`):**
   Accounts for the supersymmetric gaugino–fermion–sfermion Yukawa couplings (`y = √2 g_a` in
   `DR̄`), proves the exact identity `compileSusyBeta2 = compileBeta2 (mkSusyTheory …) -
   gauginoYukawaBeta2`, and kernel-verifies textbook MSSM `B_MSSM`.
3. **Floating-Threshold Linear-System Future-Window Extractor (`floating_threshold_future_window_sound`):**
   Computes exact closed rational prediction intervals `[tS_lo, tS_hi]` and `[tG_lo, tG_hi]`
   from any measurement box, 2-loop shift envelope, residual theory error `sigmaResidualTh`,
   direct-search floor `tFloor`, and dim-6 proton-decay floor `tP`, with a falsification corollary.
4. **Analytic 2-Loop Shift & Padé `[2/2]` Rational Enclosures (`segLogTerm`, `twoLoopShift`,
   `twoLoopShift_mem_ratBounds`):**
   Defines the analytic pure-gauge 2-loop shift (explicitly omitting 2-loop matter Yukawas such
   as `y_t` and 1-loop mass-splitting thresholds, which enter `sigmaResidualTh`) and proves
   sharp MVT Padé bounds on `Real.log` yielding tight computable rational intervals for `twoLoopShift`.
-/

open EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Gauge

namespace EverythingIsALie.Foundations.AutomatedTheorySearch
open EverythingIsALie.Gauge.RG

/-! ### 1. Exact Rational Casimir & 2-Loop Machacek–Vaughn Matrix Compiler -/

/-- Exact quadratic Casimir `C₂(R) = (dim 𝔤 / dim R) T(R)` for a simple factor `F` and highest
weight `r`. -/
def repCasimir (F : SimpleFactor) (r : HighestWeight) : ℚ :=
  (dimAlgOf F / repDim F r) * repDynkinIndex F r

/-- Kernel check of standard `SU(3)` and `SU(2)` quadratic Casimirs. -/
theorem repCasimir_standard_checks :
    repCasimir (.su 3) hwTrivial = 0 ∧ repCasimir (.su 3) hwSUFund = 4 / 3 ∧
      repCasimir (.su 3) (hwSUAntifund 3) = 4 / 3 ∧ repCasimir (.su 3) (hwSUAdjoint 3) = 3 ∧
      repCasimir (.su 2) hwTrivial = 0 ∧ repCasimir (.su 2) hwSUFund = 3 / 4 ∧
      repCasimir (.su 2) (hwSUAdjoint 2) = 2 := by
  decide +kernel

/-- Adjoint Casimirs `C₂(G_a)` in GUT order `(0 = U(1)_Y, 1 = SU(2)_L, 2 = SU(3)_c)`. -/
def smAdjointCasimir : Fin 3 → ℚ
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3

/-- Single-factor Dynkin index `T_a`, Casimir `C₂(R_a)`, and spectator dimension `∏_{b ≠ a} dim R_b`. -/
def smMultipletT (r3 r2 : HighestWeight) (q6Y : ℤ) : Fin 3 → ℚ
  | ⟨0, _⟩ => (3 / 5 : ℚ) * ((q6Y : ℚ) / 6) ^ 2 | ⟨1, _⟩ => repDynkinIndex (.su 2) r2 | ⟨2, _⟩ => repDynkinIndex (.su 3) r3

def smMultipletC2 (r3 r2 : HighestWeight) (q6Y : ℤ) : Fin 3 → ℚ
  | ⟨0, _⟩ => (3 / 5 : ℚ) * ((q6Y : ℚ) / 6) ^ 2 | ⟨1, _⟩ => repCasimir (.su 2) r2 | ⟨2, _⟩ => repCasimir (.su 3) r3

def smMultipletOtherDim (r3 r2 : HighestWeight) : Fin 3 → ℚ
  | ⟨0, _⟩ => repDim (.su 3) r3 * repDim (.su 2) r2 | ⟨1, _⟩ => repDim (.su 3) r3 | ⟨2, _⟩ => repDim (.su 2) r2

/-- 2-loop pure-gauge Machacek–Vaughn contribution `ΔB_{ab}` of one Weyl fermion or scalar. -/
def weylBeta2Entry (m : ChiralMultiplet smReductiveGroup) (a b : Fin 3) : ℚ :=
  let r3 := m.reps 0; let r2 := m.reps 1; let q := m.u1Charges 0
  let ta := smMultipletT r3 r2 q a * smMultipletOtherDim r3 r2 a
  if a = b then ta * ((10 / 3 : ℚ) * smAdjointCasimir a + 2 * smMultipletC2 r3 r2 q a)
  else 2 * ta * smMultipletC2 r3 r2 q b

def scalarBeta2Entry (s : ScalarMultiplet) (a b : Fin 3) : ℚ :=
  let rS : ℚ := if s.isReal then 1 / 2 else 1
  let ta := rS * smMultipletT s.rep3 s.rep2 s.q6Y a * smMultipletOtherDim s.rep3 s.rep2 a
  if a = b then ta * ((2 / 3 : ℚ) * smAdjointCasimir a + 4 * smMultipletC2 s.rep3 s.rep2 s.q6Y a)
  else 4 * ta * smMultipletC2 s.rep3 s.rep2 s.q6Y b

/-- Exact rational `3 × 3` pure-gauge 2-loop Machacek–Vaughn beta matrix `B_{ab}` (no Yukawa
couplings) compiled directly from `SMGaugeBSMTheory` in GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)`. -/
def compileBeta2 (T : SMGaugeBSMTheory) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun a b =>
    (if a = b then -(34 / 3 : ℚ) * (smAdjointCasimir a) ^ 2 else 0) +
      (T.weylFermions.map (fun m => weylBeta2Entry m a b)).sum +
      (T.scalars.map (fun s => scalarBeta2Entry s a b)).sum

/-! ### 2. Exact `N = 1` Supersymmetric 2-Loop Compiler & Benchmark Verifications -/

/-- Gaugino–fermion–sfermion Yukawa subtraction (`y = √2 g_a` in `DR̄`) and SUSY 2-loop entry. -/
def chiralGauginoYukawaEntry (m : ChiralMultiplet smReductiveGroup) (a b : Fin 3) : ℚ :=
  let r3 := m.reps 0; let r2 := m.reps 1; let q := m.u1Charges 0
  let ta := smMultipletT r3 r2 q a * smMultipletOtherDim r3 r2 a
  if a = b then 2 * ta * (smAdjointCasimir a + smMultipletC2 r3 r2 q a)
  else 2 * ta * smMultipletC2 r3 r2 q b

def chiralSusyBeta2Entry (m : ChiralMultiplet smReductiveGroup) (a b : Fin 3) : ℚ :=
  let r3 := m.reps 0; let r2 := m.reps 1; let q := m.u1Charges 0
  let ta := smMultipletT r3 r2 q a * smMultipletOtherDim r3 r2 a
  if a = b then 2 * ta * (smAdjointCasimir a + 2 * smMultipletC2 r3 r2 q a)
  else 4 * ta * smMultipletC2 r3 r2 q b

def gauginoYukawaBeta2 (chiral : List (ChiralMultiplet smReductiveGroup)) :
    Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun a b => (chiral.map (fun m => chiralGauginoYukawaEntry m a b)).sum

/-- Exact `N = 1` supersymmetric 2-loop gauge beta matrix (Jones 1975 / Machacek–Vaughn with
supersymmetric gaugino Yukawa `y = √2 g_a` in `DR̄`). -/
def compileSusyBeta2 (chiral : List (ChiralMultiplet smReductiveGroup)) :
    Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun a b =>
    (if a = b then -(6 : ℚ) * (smAdjointCasimir a) ^ 2 else 0) +
      (chiral.map (fun m => chiralSusyBeta2Entry m a b)).sum

/-- Assemble the `SMGaugeBSMTheory` of an `N = 1` SUSY SM-gauge theory from its chiral multiplets. -/
def mkSusyTheory (name : String) (chiral : List (ChiralMultiplet smReductiveGroup)) :
    SMGaugeBSMTheory where
  name := name
  weylFermions := chiral ++
    [mkWeyl (hwSUAdjoint 3) hwTrivial 0, mkWeyl hwTrivial (hwSUAdjoint 2) 0,
     mkWeyl hwTrivial hwTrivial 0]
  scalars := chiral.map fun m => mkComplexScalar (m.reps 0) (m.reps 1) (m.u1Charges 0)

private lemma gauginos_pureGauge_beta2 (a b : Fin 3) :
    (if a = b then -(34 / 3 : ℚ) * (smAdjointCasimir a) ^ 2 else 0) +
      (([mkWeyl (hwSUAdjoint 3) hwTrivial 0, mkWeyl hwTrivial (hwSUAdjoint 2) 0,
         mkWeyl hwTrivial hwTrivial 0]).map (fun m => weylBeta2Entry m a b)).sum =
      if a = b then -(6 : ℚ) * (smAdjointCasimir a) ^ 2 else 0 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private lemma chiral_pureGauge_sub_gaugino (m : ChiralMultiplet smReductiveGroup) (a b : Fin 3) :
    weylBeta2Entry m a b +
      scalarBeta2Entry (mkComplexScalar (m.reps 0) (m.reps 1) (m.u1Charges 0)) a b -
      chiralGauginoYukawaEntry m a b = chiralSusyBeta2Entry m a b := by
  unfold weylBeta2Entry scalarBeta2Entry mkComplexScalar chiralGauginoYukawaEntry
    chiralSusyBeta2Entry
  simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring

private lemma list_sum_add_sub {α : Type*} (l : List α) (f g h : α → ℚ) :
    (l.map f).sum + (l.map g).sum - (l.map h).sum = (l.map fun x => f x + g x - h x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; linarith

/-- **Exact SUSY ↔ Pure-Gauge Machacek–Vaughn Bridge:** for any chiral supermultiplet spectrum,
`compileSusyBeta2 = compileBeta2 (mkSusyTheory …) - gauginoYukawaBeta2`. -/
theorem compileSusyBeta2_eq_pureGauge_sub_gauginoYukawa
    (name : String) (chiral : List (ChiralMultiplet smReductiveGroup)) :
    compileSusyBeta2 chiral =
      compileBeta2 (mkSusyTheory name chiral) - gauginoYukawaBeta2 chiral := by
  ext a b
  simp only [compileSusyBeta2, compileBeta2, mkSusyTheory, gauginoYukawaBeta2,
    Matrix.sub_apply, Matrix.of_apply, List.map_append, List.sum_append, List.map_map]
  have hg := gauginos_pureGauge_beta2 a b
  have hsum :
      (chiral.map fun m => weylBeta2Entry m a b).sum +
        (chiral.map fun m =>
          scalarBeta2Entry (mkComplexScalar (m.reps 0) (m.reps 1) (m.u1Charges 0)) a b).sum -
        (chiral.map fun m => chiralGauginoYukawaEntry m a b).sum =
        (chiral.map fun m => chiralSusyBeta2Entry m a b).sum := by
    rw [list_sum_add_sub]; congr 1
    exact List.map_congr_left fun m _ => chiral_pureGauge_sub_gaugino m a b
  change (if a = b then -(6 : ℚ) * smAdjointCasimir a ^ 2 else 0) +
      (chiral.map fun m => chiralSusyBeta2Entry m a b).sum =
    ((if a = b then -(34 / 3 : ℚ) * smAdjointCasimir a ^ 2 else 0) +
      ((chiral.map fun m => weylBeta2Entry m a b).sum +
       ([mkWeyl (hwSUAdjoint 3) hwTrivial 0, mkWeyl hwTrivial (hwSUAdjoint 2) 0,
         mkWeyl hwTrivial hwTrivial 0].map fun m => weylBeta2Entry m a b).sum) +
      (chiral.map fun m =>
        scalarBeta2Entry (mkComplexScalar (m.reps 0) (m.reps 1) (m.u1Charges 0)) a b).sum) -
    (chiral.map fun m => chiralGauginoYukawaEntry m a b).sum
  linarith

/-- Textbook 2-loop gauge beta matrices in GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)`. -/
def smBeta2Matrix : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![199 / 50, 27 / 10, 44 / 5], ![9 / 10, 35 / 6, 12], ![11 / 10, 9 / 2, -26]]

def mssmSusyBeta2Matrix : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![199 / 25, 27 / 5, 88 / 5], ![9 / 5, 25, 24], ![11 / 5, 9, 14]]

def mssmPureGaugeBeta2Matrix : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![597 / 50, 81 / 10, 132 / 5], ![27 / 10, 127 / 2, 36], ![33 / 10, 27 / 2, 66]]

def splitSusyBeta2Matrix : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![104 / 25, 18 / 5, 44 / 5], ![6 / 5, 106 / 3, 12], ![11 / 10, 9 / 2, 22]]

/-- Complete MSSM chiral supermultiplets: 3 SM generations plus `H_u` and `H_d`. -/
def mssmChiralSupermultiplets : List (ChiralMultiplet smReductiveGroup) :=
  smBaseFermions ++ [mkWeyl hwTrivial hwSUFund 3, mkWeyl hwTrivial hwSUFund (-3)]

theorem compileBeta2_sm : compileBeta2 smTheory = smBeta2Matrix := by
  ext a b; fin_cases a <;> fin_cases b <;> decide +kernel

/-- Factor index map from GUT order `(U(1)_Y, SU(2)_L, SU(3)_c)` to `smAlgebra` order. -/
def revSMIdx (a : Fin 3) :
    Fin EverythingIsALie.Lie.Algebras.ReductiveGaugeAlgebra.smAlgebra.minGaugeCouplingCount :=
  ⟨2 - a.val, by change 2 - a.val < 3; omega⟩

/-- Exact agreement between `compileBeta2 smTheory` and `Gauge.RG.reductiveBeta2`. -/
theorem compileBeta2_sm_eq_machacekVaughn (a b : Fin 3) :
    compileBeta2 smTheory a b =
      reductiveBeta2 EverythingIsALie.Lie.Algebras.ReductiveGaugeAlgebra.smAlgebra smFields
        (revSMIdx a) (revSMIdx b) := by
  have hsm := sm_two_loop_beta_matrix_exact
  rw [compileBeta2_sm]; fin_cases a <;> fin_cases b
  exacts [hsm.2.2.2.2.symm, hsm.2.2.2.1.symm, hsm.2.2.1.symm,
    hsm.2.1.2.2.symm, hsm.2.1.2.1.symm, hsm.2.1.1.symm,
    hsm.1.2.2.symm, hsm.1.2.1.symm, hsm.1.1.symm]

theorem compileBeta2_mssm :
    compileSusyBeta2 mssmChiralSupermultiplets = mssmSusyBeta2Matrix ∧
      compileBeta2 mssmTheory = mssmPureGaugeBeta2Matrix ∧
      compileBeta1 (mkSusyTheory "MSSM-SUSY" mssmChiralSupermultiplets) = (33 / 5, 1, -3) := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · ext a b; fin_cases a <;> fin_cases b <;> decide +kernel
  · ext a b; fin_cases a <;> fin_cases b <;> decide +kernel

theorem compileBeta2_splitSusy : compileBeta2 splitSusyTheory = splitSusyBeta2Matrix := by
  ext a b; fin_cases a <;> fin_cases b <;> decide +kernel

/-! ### 3. Exact Floating-Threshold Linear-System Future-Window Extractor -/

def GaugeObsBox.shift (box : GaugeObsBox) (δ : ℚ × ℚ × ℚ) : GaugeObsBox :=
  ⟨box.lo1 - δ.1, box.hi1 - δ.1, box.lo2 - δ.2.1, box.hi2 - δ.2.1,
   box.lo3 - δ.2.2, box.hi3 - δ.2.2⟩

def shiftedEffBox (box : GaugeObsBox) (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) : GaugeObsBox :=
  (box.shift delta2).widen (addTriples err2 sigmaResidualTh)

def floatingTGCoeffs (bSM bUV : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let det := floatingThresholdDet bSM bUV
  let d1 := bSM.1 - bUV.1; let d2 := bSM.2.1 - bUV.2.1; let d3 := bSM.2.2 - bUV.2.2
  ((d2 - d3) / det, (d3 - d1) / det, (d1 - d2) / det)

def floatingTSCoeffs (bSM bUV : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let det := floatingThresholdDet bSM bUV
  ((bUV.2.2 - bUV.2.1) / det, (bUV.1 - bUV.2.2) / det, (bUV.2.1 - bUV.1) / det)

def linBoxMin (c : ℚ × ℚ × ℚ) (box : GaugeObsBox) : ℚ :=
  (if 0 ≤ c.1 then c.1 * box.lo1 else c.1 * box.hi1) +
  (if 0 ≤ c.2.1 then c.2.1 * box.lo2 else c.2.1 * box.hi2) +
  (if 0 ≤ c.2.2 then c.2.2 * box.lo3 else c.2.2 * box.hi3)

def linBoxMax (c : ℚ × ℚ × ℚ) (box : GaugeObsBox) : ℚ :=
  (if 0 ≤ c.1 then c.1 * box.hi1 else c.1 * box.lo1) +
  (if 0 ≤ c.2.1 then c.2.1 * box.hi2 else c.2.1 * box.lo2) +
  (if 0 ≤ c.2.2 then c.2.2 * box.hi3 else c.2.2 * box.lo3)

/-- Closed rational future scale windows `(tS_lo, tS_hi, tG_lo, tG_hi)` extracted from a
two-segment floating-threshold model, measurement box, 2-loop shift + uncertainty, residual
theory error, one-sided direct-search floor `tFloor`, and dim-6 proton-decay floor `tP`. -/
def floatingFutureWindow (bSM bUV : ℚ × ℚ × ℚ) (box : GaugeObsBox)
    (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (tFloor tP : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  let eff := shiftedEffBox box delta2 err2 sigmaResidualTh
  let tG_lo_raw := linBoxMin (floatingTGCoeffs bSM bUV) eff
  let tG_hi := linBoxMax (floatingTGCoeffs bSM bUV) eff
  let tS_lo := qMax tFloor (linBoxMin (floatingTSCoeffs bSM bUV) eff)
  let tS_hi := qMin tG_hi (linBoxMax (floatingTSCoeffs bSM bUV) eff)
  (tS_lo, tS_hi, qMax tP (qMax tS_lo tG_lo_raw), tG_hi)

private lemma rat_mul_interval_bounds (c lo hi : ℚ) {y : ℝ}
    (hlo : (lo : ℝ) ≤ y) (hhi : y ≤ (hi : ℝ)) :
    ((if 0 ≤ c then c * lo else c * hi : ℚ) : ℝ) ≤ (c : ℝ) * y ∧
      (c : ℝ) * y ≤ ((if 0 ≤ c then c * hi else c * lo : ℚ) : ℝ) := by
  by_cases hc : 0 ≤ c
  · have hcR : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    simp only [hc, ↓reduceIte, Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left hlo hcR, mul_le_mul_of_nonneg_left hhi hcR⟩
  · have hcR : (c : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
    simp only [hc, ↓reduceIte, Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left hhi hcR, mul_le_mul_of_nonpos_left hlo hcR⟩

private lemma linBox_bounds (c : ℚ × ℚ × ℚ) (box : GaugeObsBox) {y : Fin 3 → ℝ}
    (hy : box.MemReal y) :
    (linBoxMin c box : ℝ) ≤ (c.1 : ℝ) * y 0 + (c.2.1 : ℝ) * y 1 + (c.2.2 : ℝ) * y 2 ∧
      (c.1 : ℝ) * y 0 + (c.2.1 : ℝ) * y 1 + (c.2.2 : ℝ) * y 2 ≤ (linBoxMax c box : ℝ) := by
  have h0 := rat_mul_interval_bounds c.1 box.lo1 box.hi1 hy.1.1 hy.1.2
  have h1 := rat_mul_interval_bounds c.2.1 box.lo2 box.hi2 hy.2.1.1 hy.2.1.2
  have h2 := rat_mul_interval_bounds c.2.2 box.lo3 box.hi3 hy.2.2.1 hy.2.2.2
  unfold linBoxMin linBoxMax; rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_add]
  exact ⟨by linarith [h0.1, h1.1, h2.1], by linarith [h0.2, h1.2, h2.2]⟩

private lemma floating_cramer_identities {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0) (aG tG tS : ℝ) :
    let y : Fin 3 → ℝ :=
      ![aG + (bUV.1 : ℝ) * (tG - tS) + (bSM.1 : ℝ) * tS,
        aG + (bUV.2.1 : ℝ) * (tG - tS) + (bSM.2.1 : ℝ) * tS,
        aG + (bUV.2.2 : ℝ) * (tG - tS) + (bSM.2.2 : ℝ) * tS]
    let cG := floatingTGCoeffs bSM bUV; let cS := floatingTSCoeffs bSM bUV
    (cG.1 : ℝ) * y 0 + (cG.2.1 : ℝ) * y 1 + (cG.2.2 : ℝ) * y 2 = tG ∧
      (cS.1 : ℝ) * y 0 + (cS.2.1 : ℝ) * y 1 + (cS.2.2 : ℝ) * y 2 = tS := by
  have hdetR : (floatingThresholdDet bSM bUV : ℝ) ≠ 0 := by exact_mod_cast hdet
  dsimp only [floatingTGCoeffs, floatingTSCoeffs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  push_cast
  have hd : (floatingThresholdDet bSM bUV : ℝ) =
      ((bUV.2.1 : ℝ) - (bUV.1 : ℝ)) * (((bSM.2.2 : ℝ) - (bUV.2.2 : ℝ)) - ((bSM.1 : ℝ) - (bUV.1 : ℝ))) -
      ((bUV.2.2 : ℝ) - (bUV.1 : ℝ)) * (((bSM.2.1 : ℝ) - (bUV.2.1 : ℝ)) - ((bSM.1 : ℝ) - (bUV.1 : ℝ))) := by
    unfold floatingThresholdDet; push_cast; ring
  exact ⟨by field_simp [hdetR]; rw [hd]; ring, by field_simp [hdetR]; rw [hd]; ring⟩

/-- Real consistency predicate for a floating-threshold 2-loop parameter point `(aG, tG, tS)`
with actual 2-loop shift vector `δ : Fin 3 → ℝ`. -/
def FitsFloatingTwoLoopBox (bSM bUV : ℚ × ℚ × ℚ) (box : GaugeObsBox)
    (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (tFloor tP : ℚ)
    (aG tG tS : ℝ) (δ : Fin 3 → ℝ) : Prop :=
  (tFloor : ℝ) ≤ tS ∧ tS ≤ tG ∧ (tP : ℝ) ≤ tG ∧
  |δ 0 - (delta2.1 : ℝ)| ≤ (err2.1 : ℝ) ∧ |δ 1 - (delta2.2.1 : ℝ)| ≤ (err2.2.1 : ℝ) ∧
  |δ 2 - (delta2.2.2 : ℝ)| ≤ (err2.2.2 : ℝ) ∧
  (box.widen sigmaResidualTh).MemReal
    ![aG + (bUV.1 : ℝ) * (tG - tS) + (bSM.1 : ℝ) * tS + δ 0,
      aG + (bUV.2.1 : ℝ) * (tG - tS) + (bSM.2.1 : ℝ) * tS + δ 1,
      aG + (bUV.2.2 : ℝ) * (tG - tS) + (bSM.2.2 : ℝ) * tS + δ 2]

/-- **Soundness of Floating-Threshold Future Scale-Window Extraction:**
Whenever `floatingThresholdDet bSM bUV ≠ 0`, EVERY parameter triple `(aG, tG, tS)` fitting the
shifted box and physical floors MUST satisfy `tS_lo ≤ tS ≤ tS_hi` and `tG_lo ≤ tG ≤ tG_hi`. -/
theorem floating_threshold_future_window_sound {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0)
    (box : GaugeObsBox) (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (tFloor tP : ℚ)
    {aG tG tS : ℝ} {δ : Fin 3 → ℝ}
    (hfit : FitsFloatingTwoLoopBox bSM bUV box delta2 err2 sigmaResidualTh tFloor tP aG tG tS δ) :
    let w := floatingFutureWindow bSM bUV box delta2 err2 sigmaResidualTh tFloor tP
    (w.1 : ℝ) ≤ tS ∧ tS ≤ (w.2.1 : ℝ) ∧ (w.2.2.1 : ℝ) ≤ tG ∧ tG ≤ (w.2.2.2 : ℝ) := by
  rcases hfit with ⟨htF, htSG, htP, he0, he1, he2, hmem⟩
  let y : Fin 3 → ℝ :=
    ![aG + (bUV.1 : ℝ) * (tG - tS) + (bSM.1 : ℝ) * tS,
      aG + (bUV.2.1 : ℝ) * (tG - tS) + (bSM.2.1 : ℝ) * tS,
      aG + (bUV.2.2 : ℝ) * (tG - tS) + (bSM.2.2 : ℝ) * tS]
  have hy_mem : (shiftedEffBox box delta2 err2 sigmaResidualTh).MemReal y := by
    rcases hmem with ⟨⟨hl0, hh0⟩, ⟨hl1, hh1⟩, ⟨hl2, hh2⟩⟩
    have ha0 := abs_le.mp he0; have ha1 := abs_le.mp he1; have ha2 := abs_le.mp he2
    simp only [GaugeObsBox.widen, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Rat.cast_sub, Rat.cast_add] at hl0 hh0 hl1 hh1 hl2 hh2
    simp only [GaugeObsBox.MemReal, shiftedEffBox, GaugeObsBox.shift, GaugeObsBox.widen,
      addTriples, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have ⟨htG_eq, htS_eq⟩ := floating_cramer_identities hdet aG tG tS
  have hG_b := linBox_bounds (floatingTGCoeffs bSM bUV) _ hy_mem
  have hS_b := linBox_bounds (floatingTSCoeffs bSM bUV) _ hy_mem
  rw [htG_eq] at hG_b; rw [htS_eq] at hS_b
  dsimp only [floatingFutureWindow]
  simp only [qMax_eq_max, qMin_eq_min, Rat.cast_max, Rat.cast_min]
  have htS_lo : max (tFloor : ℝ) (linBoxMin (floatingTSCoeffs bSM bUV)
      (shiftedEffBox box delta2 err2 sigmaResidualTh) : ℝ) ≤ tS := max_le htF hS_b.1
  exact ⟨htS_lo, le_min (htSG.trans hG_b.2) hS_b.2,
    max_le htP (max_le (htS_lo.trans htSG) hG_b.1), hG_b.2⟩

/-- **Rigorous Falsification Corollary:** if `tS_hi < tS_lo ∨ tG_hi < tG_lo`, NO parameter triple
can satisfy `FitsFloatingTwoLoopBox`. -/
theorem floating_threshold_falsified_of_empty_window {bSM bUV : ℚ × ℚ × ℚ}
    (hdet : floatingThresholdDet bSM bUV ≠ 0)
    (box : GaugeObsBox) (delta2 err2 sigmaResidualTh : ℚ × ℚ × ℚ) (tFloor tP : ℚ)
    (hempty : let w := floatingFutureWindow bSM bUV box delta2 err2 sigmaResidualTh tFloor tP
      w.2.1 < w.1 ∨ w.2.2.2 < w.2.2.1) :
    ∀ aG tG tS : ℝ, ∀ δ : Fin 3 → ℝ,
      ¬ FitsFloatingTwoLoopBox bSM bUV box delta2 err2 sigmaResidualTh tFloor tP aG tG tS δ := by
  intro aG tG tS δ hfit
  have h := floating_threshold_future_window_sound hdet box delta2 err2 sigmaResidualTh tFloor tP hfit
  rcases hempty with hS | hG
  · have hSR : ((floatingFutureWindow bSM bUV box delta2 err2 sigmaResidualTh tFloor tP).2.1 : ℝ) <
        ((floatingFutureWindow bSM bUV box delta2 err2 sigmaResidualTh tFloor tP).1 : ℝ) := by
      exact_mod_cast hS
    linarith [h.1, h.2.1]
  · have hGR : ((floatingFutureWindow bSM bUV box delta2 err2 sigmaResidualTh tFloor tP).2.2.2 : ℝ) <
        ((floatingFutureWindow bSM bUV box delta2 err2 sigmaResidualTh tFloor tP).2.2.1 : ℝ) := by
      exact_mod_cast hG
    linarith [h.2.2.1, h.2.2.2]

/-! ### 4. Analytic 2-Loop Shift & Padé `[2/2]` Rational Enclosures -/

/-- Exact 1-loop-trajectory 2-loop logarithmic integral `∫_0^{dt} du / (aHi + bVal · u)`. -/
noncomputable def segLogTerm (aHi bVal dt : ℝ) : ℝ :=
  if bVal = 0 then dt / aHi else Real.log ((aHi + bVal * dt) / aHi) / bVal

/-- Analytic 2-loop pure-gauge RG shift over a segment of width `dt`.
*Explicit physics scope:* includes the full 2-loop pure-gauge Machacek–Vaughn contribution
`B_{ab}` (and gaugino Yukawa for `compileSusyBeta2`), while 2-loop matter Yukawa contributions
(dominated by `y_t`) and 1-loop mass-splitting threshold corrections are omitted from the
analytic pure-gauge map and folded explicitly into the stated residual error `sigmaResidualTh`. -/
noncomputable def twoLoopShift (b : Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (aHi : Fin 3 → ℝ) (dt : ℝ) (a : Fin 3) : ℝ :=
  ∑ j : Fin 3, (B a j / (4 * Real.pi)) * segLogTerm (aHi j) (b j) dt

/-- Real-valued `3 × 3` matrix cast from a rational `3 × 3` matrix. -/
def matToReal (B : Matrix (Fin 3) (Fin 3) ℚ) : Fin 3 → Fin 3 → ℝ := fun i j => (B i j : ℝ)

private lemma log_ratio_hasDerivAt {t : ℝ} (hp : 0 < 1 + t) (hm : 0 < 1 - t) :
    HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hq : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s))
      ((1 * (1 - t) - (1 + t) * (-1)) / (1 - t) ^ 2) t := h1.div h2 hm.ne'
  have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith
  exact (hq.log (div_pos hp hm).ne').congr_deriv (by field_simp [hp.ne', hm.ne', hsq]; ring)

private lemma log_pade_lower {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    2 * u + (2 / 3 : ℝ) * u ^ 3 ≤ Real.log ((1 + u) / (1 - u)) := by
  rcases h0.eq_or_lt with rfl | hu; · simp
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - (2 * t + (2 / 3 : ℝ) * t ^ 3)
  let f' : ℝ → ℝ := fun t => 2 * t ^ 4 / (1 - t ^ 2)
  have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (f' t) t := fun t ht => by
    have hp : 0 < 1 + t := by linarith [ht.1]
    have hm : 0 < 1 - t := by linarith [ht.2]
    have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hpoly : HasDerivAt (fun s : ℝ => 2 * s + (2 / 3 : ℝ) * s ^ 3) (2 + 2 * t ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
      have hb : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) ((2 / 3 : ℝ) * (3 * t ^ 2)) t :=
        (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
      exact (ha.add hb).congr_deriv (by ring)
    exact ((log_ratio_hasDerivAt hp hm).sub hpoly).congr_deriv (by
      dsimp only [f']; field_simp [hsq]; ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hu
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hfc : 0 ≤ f' c := by
    dsimp only [f']
    have : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    positivity
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, sub_zero, eq_div_iff hu.ne'] at hslope
  have hfu : 0 ≤ f u := by nlinarith
  dsimp only [f] at hfu; linarith

private lemma log_pade_upper {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + (2 / 3 : ℝ) * u ^ 3 / (1 - u ^ 2) := by
  rcases h0.eq_or_lt with rfl | hu; · simp
  let g : ℝ → ℝ := fun t => (2 * t + (2 / 3 : ℝ) * t ^ 3 / (1 - t ^ 2)) - Real.log ((1 + t) / (1 - t))
  let g' : ℝ → ℝ := fun t => (4 / 3 : ℝ) * t ^ 4 / (1 - t ^ 2) ^ 2
  have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt g (g' t) t := fun t ht => by
    have hp : 0 < 1 + t := by linarith [ht.1]
    have hm : 0 < 1 - t := by linarith [ht.2]
    have hsq : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hnum : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) ((2 / 3 : ℝ) * (3 * t ^ 2)) t :=
      (hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)
    have hden : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (0 - 2 * t) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (by simpa using hasDerivAt_pow 2 t)
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    exact ((hlin.add (hnum.div hden hsq.ne')).sub (log_ratio_hasDerivAt hp hm)).congr_deriv (by
      dsimp only [g']; field_simp [hsq.ne']; ring)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hu
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  have hgc : 0 ≤ g' c := by positivity
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff hu.ne'] at hslope
  have hgu : 0 ≤ g u := by nlinarith
  dsimp only [g] at hgu; linarith

/-- Computable rational Padé `[2/2]` lower and upper bounds on `Real.log r` (`r > 0`). -/
def ratLogLo (r : ℚ) : ℚ :=
  if 1 ≤ r then (let u := (r - 1) / (r + 1); 2 * u + (2 / 3 : ℚ) * u ^ 3)
  else (let u := (1 - r) / (1 + r); -(2 * u + (2 / 3 : ℚ) * u ^ 3 / (1 - u ^ 2)))

def ratLogHi (r : ℚ) : ℚ :=
  if 1 ≤ r then (let u := (r - 1) / (r + 1); 2 * u + (2 / 3 : ℚ) * u ^ 3 / (1 - u ^ 2))
  else (let u := (1 - r) / (1 + r); -(2 * u + (2 / 3 : ℚ) * u ^ 3))

theorem ratLog_bounds {r : ℚ} (hr : 0 < r) :
    (ratLogLo r : ℝ) ≤ Real.log (r : ℝ) ∧ Real.log (r : ℝ) ≤ (ratLogHi r : ℝ) := by
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  by_cases h1 : 1 ≤ r
  · have h1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    set u : ℝ := ((r : ℝ) - 1) / ((r : ℝ) + 1)
    have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
    have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hrat : (1 + u) / (1 - u) = (r : ℝ) := by
      dsimp only [u]; field_simp [show (r : ℝ) + 1 ≠ 0 by linarith]; ring
    have hlo := log_pade_lower hu0 hu1; have hhi := log_pade_upper hu0 hu1
    rw [hrat] at hlo hhi; simp only [ratLogLo, ratLogHi, h1, ↓reduceIte]; push_cast; exact ⟨hlo, hhi⟩
  · have h1R : (r : ℝ) < 1 := by exact_mod_cast (not_le.mp h1)
    set u : ℝ := (1 - (r : ℝ)) / (1 + (r : ℝ))
    have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
    have hu1 : u < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hrat : (1 + u) / (1 - u) = (r : ℝ)⁻¹ := by
      dsimp only [u]; field_simp [hrR.ne', show 1 + (r : ℝ) ≠ 0 by linarith]; ring
    have hlo := log_pade_lower hu0 hu1; have hhi := log_pade_upper hu0 hu1
    rw [hrat, Real.log_inv] at hlo hhi
    simp only [ratLogLo, ratLogHi, h1, ↓reduceIte]; push_cast; exact ⟨by linarith, by linarith⟩

/-- Computable rational lower/upper bounds on `segLogTerm` and `twoLoopShift`. -/
def segLogLoRat (aHi bVal dt : ℚ) : ℚ :=
  if bVal = 0 then dt / aHi
  else if 0 < bVal then ratLogLo ((aHi + bVal * dt) / aHi) / bVal
  else ratLogHi ((aHi + bVal * dt) / aHi) / bVal

def segLogHiRat (aHi bVal dt : ℚ) : ℚ :=
  if bVal = 0 then dt / aHi
  else if 0 < bVal then ratLogHi ((aHi + bVal * dt) / aHi) / bVal
  else ratLogLo ((aHi + bVal * dt) / aHi) / bVal

theorem segLog_rat_bounds {aHi bVal dt : ℚ} (ha : 0 < aHi) (hlo : 0 < aHi + bVal * dt) :
    (segLogLoRat aHi bVal dt : ℝ) ≤ segLogTerm (aHi : ℝ) (bVal : ℝ) (dt : ℝ) ∧
      segLogTerm (aHi : ℝ) (bVal : ℝ) (dt : ℝ) ≤ (segLogHiRat aHi bVal dt : ℝ) := by
  by_cases hb : bVal = 0
  · subst hb; simp [segLogLoRat, segLogHiRat, segLogTerm]
  · have hbR : (bVal : ℝ) ≠ 0 := by exact_mod_cast hb
    have ⟨hl, hh⟩ := ratLog_bounds (div_pos hlo ha)
    have hcast : (((aHi + bVal * dt) / aHi : ℚ) : ℝ) = ((aHi : ℝ) + (bVal : ℝ) * (dt : ℝ)) / (aHi : ℝ) := by
      push_cast; rfl
    rw [hcast] at hl hh
    by_cases hbp : 0 < bVal
    · have hbpR : (0 : ℝ) < (bVal : ℝ) := by exact_mod_cast hbp
      simp only [segLogLoRat, segLogHiRat, segLogTerm, hb, hbR, hbp, ↓reduceIte, Rat.cast_div]
      exact ⟨div_le_div_of_nonneg_right hl hbpR.le, div_le_div_of_nonneg_right hh hbpR.le⟩
    · have hbnR : (bVal : ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne (not_lt.mp hbp) hb)
      simp only [segLogLoRat, segLogHiRat, segLogTerm, hb, hbR, hbp, ↓reduceIte, Rat.cast_div]
      constructor
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right hh (inv_nonpos.mpr hbnR.le)
      · rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_right hl (inv_nonpos.mpr hbnR.le)

def twoLoopShiftLoRat (b : Fin 3 → ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ)
    (aHi : Fin 3 → ℚ) (dt : ℚ) (a : Fin 3) : ℚ :=
  ∑ j : Fin 3,
    if 0 ≤ B a j then (B a j / (4 * (31416 / 10000 : ℚ))) * segLogLoRat (aHi j) (b j) dt
    else (B a j / (4 * (31415 / 10000 : ℚ))) * segLogHiRat (aHi j) (b j) dt

def twoLoopShiftHiRat (b : Fin 3 → ℚ) (B : Matrix (Fin 3) (Fin 3) ℚ)
    (aHi : Fin 3 → ℚ) (dt : ℚ) (a : Fin 3) : ℚ :=
  ∑ j : Fin 3,
    if 0 ≤ B a j then (B a j / (4 * (31415 / 10000 : ℚ))) * segLogHiRat (aHi j) (b j) dt
    else (B a j / (4 * (31416 / 10000 : ℚ))) * segLogLoRat (aHi j) (b j) dt

/-- Certified rational interval enclosure for the analytic `twoLoopShift` using `3.1415 < π < 3.1416`. -/
theorem twoLoopShift_mem_ratBounds {b : Fin 3 → ℚ} {B : Matrix (Fin 3) (Fin 3) ℚ}
    {aHi : Fin 3 → ℚ} {dt : ℚ}
    (ha : ∀ j, 0 < aHi j) (hlo : ∀ j, 0 < aHi j + b j * dt)
    (hnn : ∀ j, 0 ≤ segLogLoRat (aHi j) (b j) dt) (a : Fin 3) :
    (twoLoopShiftLoRat b B aHi dt a : ℝ) ≤
        twoLoopShift (fun j => (b j : ℝ)) (matToReal B) (fun j => (aHi j : ℝ)) (dt : ℝ) a ∧
      twoLoopShift (fun j => (b j : ℝ)) (matToReal B) (fun j => (aHi j : ℝ)) (dt : ℝ) a ≤
        (twoLoopShiftHiRat b B aHi dt a : ℝ) := by
  have hpiLo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hpiHi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hinv_lo : 1 / (4 * (31416 / 10000 : ℝ)) ≤ 1 / (4 * Real.pi) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinv_hi : 1 / (4 * Real.pi) ≤ 1 / (4 * (31415 / 10000 : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  unfold twoLoopShiftLoRat twoLoopShiftHiRat twoLoopShift; push_cast
  have hterm : ∀ j : Fin 3,
      ((if 0 ≤ B a j then (B a j / (4 * (31416 / 10000 : ℚ))) * segLogLoRat (aHi j) (b j) dt
        else (B a j / (4 * (31415 / 10000 : ℚ))) * segLogHiRat (aHi j) (b j) dt : ℚ) : ℝ) ≤
        (matToReal B a j / (4 * Real.pi)) * segLogTerm (aHi j : ℝ) (b j : ℝ) (dt : ℝ) ∧
      (matToReal B a j / (4 * Real.pi)) * segLogTerm (aHi j : ℝ) (b j : ℝ) (dt : ℝ) ≤
      ((if 0 ≤ B a j then (B a j / (4 * (31415 / 10000 : ℚ))) * segLogHiRat (aHi j) (b j) dt
        else (B a j / (4 * (31416 / 10000 : ℚ))) * segLogLoRat (aHi j) (b j) dt : ℚ) : ℝ) := fun j => by
    have ⟨hsl, hsh⟩ := segLog_rat_bounds (ha j) (hlo j)
    have hnnR : (0 : ℝ) ≤ (segLogLoRat (aHi j) (b j) dt : ℝ) := by exact_mod_cast hnn j
    by_cases hc : 0 ≤ B a j
    · have hcR : (0 : ℝ) ≤ (B a j : ℝ) := by exact_mod_cast hc
      simp only [hc, ↓reduceIte, matToReal]; push_cast
      have h1 : (B a j : ℝ) / (4 * (31416 / 10000 : ℝ)) ≤ (B a j : ℝ) / (4 * Real.pi) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_lo hcR
      have h2 : (B a j : ℝ) / (4 * Real.pi) ≤ (B a j : ℝ) / (4 * (31415 / 10000 : ℝ)) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_hi hcR
      exact ⟨mul_le_mul h1 hsl hnnR (by positivity), mul_le_mul h2 hsh (hnnR.trans hsl) (by positivity)⟩
    · have hcR : (B a j : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hc)
      simp only [hc, ↓reduceIte, matToReal]; push_cast
      have h1 : (B a j : ℝ) / (4 * (31415 / 10000 : ℝ)) ≤ (B a j : ℝ) / (4 * Real.pi) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonpos_left hinv_hi hcR
      have h2 : (B a j : ℝ) / (4 * Real.pi) ≤ (B a j : ℝ) / (4 * (31416 / 10000 : ℝ)) := by
        simpa [div_eq_mul_inv] using mul_le_mul_of_nonpos_left hinv_lo hcR
      have hdnp : (B a j : ℝ) / (4 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcR (by positivity)
      exact ⟨(mul_le_mul_of_nonneg_right h1 ((hnnR.trans hsl).trans hsh)).trans (mul_le_mul_of_nonpos_left hsh hdnp),
        (mul_le_mul_of_nonpos_left hsl hdnp).trans (mul_le_mul_of_nonneg_right h2 hnnR)⟩
  exact ⟨Finset.sum_le_sum fun j _ => (hterm j).1, Finset.sum_le_sum fun j _ => (hterm j).2⟩

end EverythingIsALie.Foundations.AutomatedTheorySearch
