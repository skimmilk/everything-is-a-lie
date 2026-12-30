/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.U1LinkMidSplit
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1OSHilbert

/-!
# Finite-Box & Infinite-Volume Link-Midpoint OS Reflection Positivity for 4D `U(1)` Villain (`∀ β > 0`)

Proves for 4D compact `U(1)` Villain lattice gauge theory for **EVERY `β > 0`**:

1. **Exact Finite-Box Link-Midpoint Poisson/Fourier Expansion (`u1_box_linkMid_expansion`):**
   Expanding every crossing temporal plaquette via `villainWeightU1_poisson_expansion` and
   integrating out the cut temporal links `uCut` projects onto integer cut-closed flux
   configurations `isU1CutClosed n m`, yielding an absolutely convergent sum of nonnegative
   squares `u1CutWeight n β m * |u1CutAmp n β F m|²`.
2. **Finite-Box & Infinite-Volume Link-Midpoint OS Reflection Positivity
   (`u1_box_linkMid_reflection_positivity`, `u1BulkState_linkMid_reflection_positive`):**
   `0 ≤ (u1BulkState β (Θ_{1/2} F * F)).re` and `(u1BulkState β (Θ_{1/2} F * F)).im = 0` for every
   strictly positive-time (`t ≥ 1`) observable `F : U1StrictPosTimeObs`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Cut-Link Flux Divergence, Weights, and Positive-Half Amplitudes -/

section U1LinkMidRP

/-- Net integer flux entering a cut temporal link `e : CutLinkU1 n` from crossing plaquettes. -/
def u1CutDiv (n : ℕ) (m : CutPlaqU1 n → ℤ) (e : CutLinkU1 n) : ℤ :=
  ∑ p : CutPlaqU1 n,
    ((if rightCutEdgeU1 n p = e then m p else 0) - (if leftCutEdgeU1 n p = e then m p else 0))

/-- Cut-closedness predicate: zero net integer flux on every cut temporal link at `t = 0`. -/
def isU1CutClosed (n : ℕ) (m : CutPlaqU1 n → ℤ) : Prop :=
  ∀ e : CutLinkU1 n, u1CutDiv n m e = 0

instance instDecIsU1CutClosed (n : ℕ) : DecidablePred (isU1CutClosed n) :=
  Classical.decPred (isU1CutClosed n)

lemma u1CutDiv_zero (n : ℕ) (e : CutLinkU1 n) : u1CutDiv n 0 e = 0 := by
  unfold u1CutDiv; simp

lemma u1CutDiv_add (n : ℕ) (m₁ m₂ : CutPlaqU1 n → ℤ) (e : CutLinkU1 n) :
    u1CutDiv n (m₁ + m₂) e = u1CutDiv n m₁ e + u1CutDiv n m₂ e := by
  unfold u1CutDiv; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hR : rightCutEdgeU1 n p = e <;> by_cases hL : leftCutEdgeU1 n p = e
  · simp [hR, hL]
  · simp [hR, hL]
  · simp [hR, hL]; ring
  · simp [hR, hL]

lemma u1CutDiv_neg (n : ℕ) (m : CutPlaqU1 n → ℤ) (e : CutLinkU1 n) :
    u1CutDiv n (-m) e = -u1CutDiv n m e := by
  unfold u1CutDiv; rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hR : rightCutEdgeU1 n p = e <;> by_cases hL : leftCutEdgeU1 n p = e <;> simp [hR, hL]

lemma isU1CutClosed_zero (n : ℕ) : isU1CutClosed n 0 := fun e => u1CutDiv_zero n e

lemma isU1CutClosed_add {n : ℕ} {m₁ m₂ : CutPlaqU1 n → ℤ}
    (h₁ : isU1CutClosed n m₁) (h₂ : isU1CutClosed n m₂) : isU1CutClosed n (m₁ + m₂) := fun e => by
  rw [u1CutDiv_add, h₁ e, h₂ e, add_zero]

lemma isU1CutClosed_neg {n : ℕ} {m : CutPlaqU1 n → ℤ}
    (h : isU1CutClosed n m) : isU1CutClosed n (-m) := fun e => by
  rw [u1CutDiv_neg, h e, neg_zero]

lemma isU1CutClosed_sub {n : ℕ} {m₁ m₂ : CutPlaqU1 n → ℤ}
    (h₁ : isU1CutClosed n m₁) (h₂ : isU1CutClosed n m₂) : isU1CutClosed n (m₁ - m₂) := by
  rw [sub_eq_add_neg]; exact isU1CutClosed_add h₁ (isU1CutClosed_neg h₂)

/-- Positive Gaussian Fourier weight `exp(-(∑_p m_p²) / (2β))` on crossing plaquettes. -/
def u1CutWeight (n : ℕ) (β : ℝ) (m : CutPlaqU1 n → ℤ) : ℝ :=
  Real.exp (-((∑ p : CutPlaqU1 n, (m p : ℝ) ^ 2) / (2 * β)))

lemma u1CutWeight_pos (n : ℕ) (β : ℝ) (m : CutPlaqU1 n → ℤ) : 0 < u1CutWeight n β m :=
  Real.exp_pos _

lemma u1CutWeight_neg (n : ℕ) (β : ℝ) (m : CutPlaqU1 n → ℤ) :
    u1CutWeight n β (-m) = u1CutWeight n β m := by
  unfold u1CutWeight; congr 3
  refine Finset.sum_congr rfl fun p _ => by simp

lemma u1CutWeight_eq_prod (n : ℕ) (β : ℝ) (m : CutPlaqU1 n → ℤ) :
    (∏ p : CutPlaqU1 n, Real.exp (-((m p : ℝ) ^ 2 / (2 * β)))) = u1CutWeight n β m := by
  unfold u1CutWeight; rw [← Real.exp_sum]; congr 1
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]

lemma summable_u1CutWeight (n : ℕ) {β : ℝ} (hβ : 0 < β) : Summable (u1CutWeight n β) := by
  have hSum1 := summable_exp_neg_sq_div hβ
  have h := (prod_tsum_eq_tsum_pi_int
    (fun (_ : CutPlaqU1 n) (k : ℤ) => (Real.exp (-((k : ℝ) ^ 2 / (2 * β))) : ℂ))
    (fun _ => hSum1.congr fun k => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).1
  refine h.congr fun m => ?_
  rw [← u1CutWeight_eq_prod n β m]
  exact Finset.prod_congr rfl fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Positive-half Fourier amplitude `I_m(F)` indexed by crossing-plaquette integers `m`. -/
def u1CutAmp (n : ℕ) (β : ℝ) (F : BoxConfig4D (u1LinkMidL n) → ℂ) (m : CutPlaqU1 n → ℤ) : ℂ :=
  ∫ uPlus : PosLinkU1 n → U1,
    F (mergeU1LinkMidConfig n 0 uPlus 0) * (posVillainWtU1 n β uPlus : ℂ) *
      (∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p)))
    ∂(μU1Torus (PosLinkU1 n))

private lemma u1Char_split_three (k : ℤ) (a b c : U1) :
    u1Char k (a - b + c) = u1Char k a * u1Char (-k) b * starRingEnd ℂ (u1Char (-k) c) := by
  induction a using QuotientAddGroup.induction_on with | H x =>
  induction b using QuotientAddGroup.induction_on with | H y =>
  induction c using QuotientAddGroup.induction_on with | H z =>
  rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add, u1Char_coe, u1Char_coe, u1Char_coe,
    u1Char_coe, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, map_neg]
  have hInt : starRingEnd ℂ (k : ℂ) = (k : ℂ) := by simp
  rw [hInt]; push_cast; ring

private lemma prod_u1Char_cut_eq (n : ℕ) (m : CutPlaqU1 n → ℤ) (uCut : CutLinkU1 n → U1) :
    (∏ p : CutPlaqU1 n, u1Char (m p) (uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p))) =
      ∏ e : CutLinkU1 n, u1Char (u1CutDiv n m e) (uCut e) := by
  have hLift : ∀ e : CutLinkU1 n, ∃ a : ℝ, (a : U1) = uCut e := fun e => QuotientAddGroup.mk_surjective (uCut e)
  choose a ha using hLift
  have hL : (∏ p : CutPlaqU1 n, u1Char (m p) (uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p))) =
      Complex.exp (∑ p : CutPlaqU1 n, Complex.I * (m p : ℂ) * ((a (rightCutEdgeU1 n p) - a (leftCutEdgeU1 n p) : ℝ) : ℂ)) := by
    rw [Complex.exp_sum]; refine Finset.prod_congr rfl fun p _ => ?_
    rw [← ha (rightCutEdgeU1 n p), ← ha (leftCutEdgeU1 n p), ← QuotientAddGroup.mk_sub, u1Char_coe]
  have hR : (∏ e : CutLinkU1 n, u1Char (u1CutDiv n m e) (uCut e)) =
      Complex.exp (∑ e : CutLinkU1 n, Complex.I * (u1CutDiv n m e : ℂ) * (a e : ℂ)) := by
    rw [Complex.exp_sum]; refine Finset.prod_congr rfl fun e _ => ?_
    rw [← ha e, u1Char_coe]
  rw [hL, hR]; congr 1
  have hExp : (∑ e : CutLinkU1 n, Complex.I * (u1CutDiv n m e : ℂ) * (a e : ℂ)) =
      ∑ p : CutPlaqU1 n, ∑ e : CutLinkU1 n,
        Complex.I * (((if rightCutEdgeU1 n p = e then (m p : ℂ) else 0) -
          (if leftCutEdgeU1 n p = e then (m p : ℂ) else 0))) * (a e : ℂ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => ?_
    unfold u1CutDiv; simp only [Int.cast_sum, Int.cast_sub, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hR' : rightCutEdgeU1 n p = e <;> by_cases hL' : leftCutEdgeU1 n p = e <;> simp [hR', hL']
  rw [hExp]; refine Finset.sum_congr rfl fun p _ => ?_
  have hSplit : ∀ e : CutLinkU1 n,
      Complex.I * (((if rightCutEdgeU1 n p = e then (m p : ℂ) else 0) -
        (if leftCutEdgeU1 n p = e then (m p : ℂ) else 0))) * (a e : ℂ) =
      (if rightCutEdgeU1 n p = e then Complex.I * (m p : ℂ) * (a e : ℂ) else 0) -
      (if leftCutEdgeU1 n p = e then Complex.I * (m p : ℂ) * (a e : ℂ) else 0) := fun e => by
    by_cases hR' : rightCutEdgeU1 n p = e <;> by_cases hL' : leftCutEdgeU1 n p = e <;> simp [hR', hL']
  simp_rw [hSplit, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]; push_cast; ring

lemma integral_u1CutChar_eq (n : ℕ) (m : CutPlaqU1 n → ℤ) :
    (∫ uCut : CutLinkU1 n → U1,
      ∏ p : CutPlaqU1 n, u1Char (m p) (uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p))
      ∂(μU1Torus (CutLinkU1 n))) =
    if isU1CutClosed n m then (1 : ℂ) else 0 := by
  simp_rw [prod_u1Char_cut_eq]; unfold μU1Torus
  rw [integral_fintype_prod_eq_prod (f := fun (e : CutLinkU1 n) (u : U1) => u1Char (u1CutDiv n m e) u)]
  simp_rw [integral_u1Char]
  by_cases h : isU1CutClosed n m
  · rw [if_pos h]; exact Finset.prod_eq_one fun e _ => if_pos (h e)
  · rw [if_neg h]
    obtain ⟨e, he⟩ : ∃ e : CutLinkU1 n, u1CutDiv n m e ≠ 0 := by
      by_contra h0; push Not at h0; exact h h0
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

lemma u1CutAmp_norm_bound (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (F : BoxConfig4D (u1LinkMidL n) → ℂ) (hContF : Continuous F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : CutPlaqU1 n → ℤ, ‖u1CutAmp n β F m‖ ≤ M := by
  obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn hContF.continuousOn
  obtain ⟨CW, hCW⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_posVillainWtU1 n hβ).continuousOn
  refine ⟨max CF 0 * max CW 0, mul_nonneg (le_max_right _ _) (le_max_right _ _), fun m => ?_⟩
  unfold u1CutAmp
  calc ‖∫ uPlus : PosLinkU1 n → U1,
        F (mergeU1LinkMidConfig n 0 uPlus 0) * (posVillainWtU1 n β uPlus : ℂ) *
          (∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p)))
        ∂(μU1Torus (PosLinkU1 n))‖
      ≤ ∫ uPlus : PosLinkU1 n → U1,
        ‖F (mergeU1LinkMidConfig n 0 uPlus 0) * (posVillainWtU1 n β uPlus : ℂ) *
          (∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p)))‖
        ∂(μU1Torus (PosLinkU1 n)) := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : PosLinkU1 n → U1, max CF 0 * max CW 0 ∂(μU1Torus (PosLinkU1 n)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun uPlus => ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_prod, Finset.prod_eq_one (fun p _ => norm_u1Char _ _), mul_one,
          Complex.norm_real]
        exact mul_le_mul ((hCF _ (Set.mem_univ _)).trans (le_max_left _ _))
          ((hCW uPlus (Set.mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    _ = max CF 0 * max CW 0 := by rw [integral_const, probReal_univ, one_smul]

lemma summable_u1CutWeight_mul_amp_sq (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (F : BoxConfig4D (u1LinkMidL n) → ℂ) (hContF : Continuous F) :
    Summable (fun m : CutPlaqU1 n → ℤ =>
      if isU1CutClosed n m then
        (u1CutWeight n β m : ℂ) * (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m)
      else 0) := by
  obtain ⟨M, hM0, hM⟩ := u1CutAmp_norm_bound n hβ F hContF
  refine Summable.of_norm_bounded (g := fun m => u1CutWeight n β m * M ^ 2)
    ((summable_u1CutWeight n hβ).mul_right (M ^ 2)) fun m => ?_
  by_cases hC : isU1CutClosed n m
  · rw [if_pos hC, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (u1CutWeight_pos n β m).le, Complex.norm_conj, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM m) 2)
      (u1CutWeight_pos n β m).le
  · rw [if_neg hC, norm_zero]
    exact mul_nonneg (u1CutWeight_pos n β m).le (sq_nonneg M)

/-- **Exact Finite-Box Link-Midpoint Expansion for 4D Compact `U(1)` Villain (`∀ β > 0`):**
Integrating out the cut temporal links `uCut` yields an absolutely convergent sum of nonnegative
squares over integer cut-closed flux configurations `m`. -/
theorem u1_box_linkMid_expansion (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (F : BoxConfig4D (u1LinkMidL n) → ℂ) (hContF : Continuous F)
    (hPosF : ∀ uCut uPlus uMinus,
      F (mergeU1LinkMidConfig n uCut uPlus uMinus) = F (mergeU1LinkMidConfig n 0 uPlus 0)) :
    (∫ A : BoxConfig4D (u1LinkMidL n),
      starRingEnd ℂ (F (reflectU1LinkMidConfig n A)) * F A *
        (boxVillainWeight (u1LinkMidL n) β A : ℂ) ∂(μBox4D (u1LinkMidL n))) =
    (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (CutPlaqU1 n) : ℝ) : ℂ) *
      ∑' m : CutPlaqU1 n → ℤ,
        if isU1CutClosed n m then
          (u1CutWeight n β m : ℂ) * (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m)
        else 0 := by
  rw [integral_mergeU1LinkMidConfig n]
  let μProd := (μU1Torus (CutLinkU1 n)).prod ((μU1Torus (PosLinkU1 n)).prod (μU1Torus (PosLinkU1 n)))
  let fCut : (CutPlaqU1 n → ℤ) → (CutLinkU1 n → U1) → ℂ := fun m uCut =>
    (u1CutWeight n β m : ℂ) *
      ∏ p : CutPlaqU1 n, u1Char (m p) (uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p))
  let fPlus : (CutPlaqU1 n → ℤ) → (PosLinkU1 n → U1) → ℂ := fun m uPlus =>
    F (mergeU1LinkMidConfig n 0 uPlus 0) * (posVillainWtU1 n β uPlus : ℂ) *
      ∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p))
  let g : (CutPlaqU1 n → ℤ) → (CutLinkU1 n → U1) × (PosLinkU1 n → U1) × (PosLinkU1 n → U1) → ℂ :=
    fun m z => fCut m z.1 * (fPlus m z.2.1 * starRingEnd ℂ (fPlus m z.2.2))
  have hSum1 := summable_exp_neg_sq_div hβ
  have hPointwise : ∀ z : (CutLinkU1 n → U1) × (PosLinkU1 n → U1) × (PosLinkU1 n → U1),
      starRingEnd ℂ (F (reflectU1LinkMidConfig n (mergeU1LinkMidConfig n z.1 z.2.1 z.2.2))) *
        F (mergeU1LinkMidConfig n z.1 z.2.1 z.2.2) *
        (boxVillainWeight (u1LinkMidL n) β (mergeU1LinkMidConfig n z.1 z.2.1 z.2.2) : ℂ) =
      (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (CutPlaqU1 n) : ℝ) : ℂ) *
        ∑' m : CutPlaqU1 n → ℤ, g m z := fun ⟨uCut, uPlus, uMinus⟩ => by
    rw [reflectU1LinkMidConfig_merge, hPosF (-uCut) uMinus uPlus, hPosF uCut uPlus uMinus,
      boxVillainWeight_linkMid_split]
    simp only [Complex.ofReal_mul, Complex.ofReal_prod]
    simp_rw [villainWeightU1_poisson_expansion hβ, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
    have hSumN : ∀ p : CutPlaqU1 n, Summable (fun k : ℤ =>
        ‖(Real.exp (-((k : ℝ) ^ 2 / (2 * β))) : ℂ) *
          u1Char k ((uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p)) -
            uPlus (topCutEdgeU1 n p) + uMinus (topCutEdgeU1 n p))‖) := fun p =>
      hSum1.congr fun k => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
    rw [(prod_tsum_eq_tsum_pi_int _ hSumN).2]
    have hPre : ((Real.sqrt (1 / (2 * Real.pi * β)) : ℝ) : ℂ) ^ Fintype.card (CutPlaqU1 n) =
        (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (CutPlaqU1 n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hPre]
    calc starRingEnd ℂ (F (mergeU1LinkMidConfig n 0 uMinus 0)) * F (mergeU1LinkMidConfig n 0 uPlus 0) *
          ((((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (CutPlaqU1 n) : ℝ) : ℂ) *
            (∑' m : CutPlaqU1 n → ℤ, ∏ p : CutPlaqU1 n,
              (Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) : ℂ) *
              u1Char (m p) ((uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p)) -
                uPlus (topCutEdgeU1 n p) + uMinus (topCutEdgeU1 n p))) *
          (posVillainWtU1 n β uPlus : ℂ) * (posVillainWtU1 n β uMinus : ℂ))
        = (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (CutPlaqU1 n) : ℝ) : ℂ) *
          ((starRingEnd ℂ (F (mergeU1LinkMidConfig n 0 uMinus 0)) * F (mergeU1LinkMidConfig n 0 uPlus 0) *
            (posVillainWtU1 n β uPlus : ℂ) * (posVillainWtU1 n β uMinus : ℂ)) *
          ∑' m : CutPlaqU1 n → ℤ, ∏ p : CutPlaqU1 n,
            (Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) : ℂ) *
            u1Char (m p) ((uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p)) -
              uPlus (topCutEdgeU1 n p) + uMinus (topCutEdgeU1 n p))) := by ring
      _ = (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (CutPlaqU1 n) : ℝ) : ℂ) *
          ∑' m : CutPlaqU1 n → ℤ, g m (uCut, uPlus, uMinus) := by
          rw [← tsum_mul_left]; congr 1; refine tsum_congr fun m => ?_
          dsimp only [g, fCut, fPlus]
          simp_rw [u1Char_split_three, Finset.prod_mul_distrib, ← Complex.ofReal_prod,
            u1CutWeight_eq_prod, map_mul, Complex.conj_ofReal, ← map_prod]
          ring
  have hIntCut : ∀ m : CutPlaqU1 n → ℤ, Integrable (fCut m) (μU1Torus (CutLinkU1 n)) := fun m =>
    (continuous_const.mul (continuous_finsetProd _ fun p _ => (continuous_u1Char (m p)).comp
      ((continuous_apply (rightCutEdgeU1 n p)).sub (continuous_apply (leftCutEdgeU1 n p))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntPlus : ∀ m : CutPlaqU1 n → ℤ, Integrable (fPlus m) (μU1Torus (PosLinkU1 n)) := fun m =>
    (((hContF.comp ((continuous_mergeU1LinkMidConfig n).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).mul
      (Complex.continuous_ofReal.comp (continuous_posVillainWtU1 n hβ))).mul
      (continuous_finsetProd _ fun p _ => (continuous_u1Char (-m p)).comp
        (continuous_apply (topCutEdgeU1 n p)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntMinus : ∀ m : CutPlaqU1 n → ℤ,
      Integrable (fun uMinus => starRingEnd ℂ (fPlus m uMinus)) (μU1Torus (PosLinkU1 n)) := fun m =>
    (Complex.continuous_conj.comp
      (((hContF.comp ((continuous_mergeU1LinkMidConfig n).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).mul
        (Complex.continuous_ofReal.comp (continuous_posVillainWtU1 n hβ))).mul
        (continuous_finsetProd _ fun p _ => (continuous_u1Char (-m p)).comp
          (continuous_apply (topCutEdgeU1 n p))))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntG : ∀ m : CutPlaqU1 n → ℤ, Integrable (g m) μProd := fun m =>
    (hIntCut m).mul_prod ((hIntPlus m).mul_prod (hIntMinus m))
  obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn hContF.continuousOn
  obtain ⟨CW, hCW⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_posVillainWtU1 n hβ).continuousOn
  let B : ℝ := (max CF 0 * max CW 0) ^ 2
  have hB0 : 0 ≤ B := sq_nonneg _
  have hNormG : ∀ m z, ‖g m z‖ₑ ≤ ENNReal.ofReal (u1CutWeight n β m * B) := fun m ⟨uCut, uPlus, uMinus⟩ => by
    rw [← ofReal_norm]; apply ENNReal.ofReal_le_ofReal
    dsimp only [g, fCut, fPlus]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (u1CutWeight_pos n β m).le,
      norm_prod, Finset.prod_eq_one (fun p _ => norm_u1Char _ _), mul_one, Complex.norm_conj]
    have h1 : ‖F (mergeU1LinkMidConfig n 0 uPlus 0) * (posVillainWtU1 n β uPlus : ℂ) *
        ∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p))‖ ≤ max CF 0 * max CW 0 := by
      rw [norm_mul, norm_mul, norm_prod, Finset.prod_eq_one (fun p _ => norm_u1Char _ _), mul_one,
        Complex.norm_real]
      exact mul_le_mul ((hCF _ (Set.mem_univ _)).trans (le_max_left _ _))
        ((hCW _ (Set.mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    have h2 : ‖F (mergeU1LinkMidConfig n 0 uMinus 0) * (posVillainWtU1 n β uMinus : ℂ) *
        ∏ p : CutPlaqU1 n, u1Char (-m p) (uMinus (topCutEdgeU1 n p))‖ ≤ max CF 0 * max CW 0 := by
      rw [norm_mul, norm_mul, norm_prod, Finset.prod_eq_one (fun p _ => norm_u1Char _ _), mul_one,
        Complex.norm_real]
      exact mul_le_mul ((hCF _ (Set.mem_univ _)).trans (le_max_left _ _))
        ((hCW _ (Set.mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
    have hProd : ‖F (mergeU1LinkMidConfig n 0 uPlus 0) * (posVillainWtU1 n β uPlus : ℂ) *
          ∏ p : CutPlaqU1 n, u1Char (-m p) (uPlus (topCutEdgeU1 n p))‖ *
        ‖F (mergeU1LinkMidConfig n 0 uMinus 0) * (posVillainWtU1 n β uMinus : ℂ) *
          ∏ p : CutPlaqU1 n, u1Char (-m p) (uMinus (topCutEdgeU1 n p))‖ ≤ B := by
      dsimp only [B]; rw [sq]
      exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left hProd (u1CutWeight_pos n β m).le
  have hSumTop : (∑' m : CutPlaqU1 n → ℤ, ∫⁻ z, ‖g m z‖ₑ ∂μProd) ≠ ⊤ := by
    have hLe : (∑' m : CutPlaqU1 n → ℤ, ∫⁻ z, ‖g m z‖ₑ ∂μProd) ≤
        ∑' m : CutPlaqU1 n → ℤ, ENNReal.ofReal (u1CutWeight n β m * B) :=
      ENNReal.tsum_le_tsum fun m => by
        calc ∫⁻ z, ‖g m z‖ₑ ∂μProd
            ≤ ∫⁻ _z, ENNReal.ofReal (u1CutWeight n β m * B) ∂μProd := lintegral_mono (hNormG m)
          _ = ENNReal.ofReal (u1CutWeight n β m * B) := by rw [lintegral_const, measure_univ, mul_one]
    have hFin : (∑' m : CutPlaqU1 n → ℤ, ENNReal.ofReal (u1CutWeight n β m * B)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun m => mul_nonneg (u1CutWeight_pos n β m).le hB0)
        ((summable_u1CutWeight n hβ).mul_right B)]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hFin hLe
  simp_rw [hPointwise]
  change ∫ z, _ ∂μProd = _
  rw [integral_const_mul, integral_tsum (fun m => (hIntG m).aestronglyMeasurable) hSumTop]
  congr 1; refine tsum_congr fun m => ?_
  have hFact : ∫ z, g m z ∂μProd =
      (∫ uCut, fCut m uCut ∂(μU1Torus (CutLinkU1 n))) *
      ((∫ uPlus, fPlus m uPlus ∂(μU1Torus (PosLinkU1 n))) *
       (∫ uMinus, starRingEnd ℂ (fPlus m uMinus) ∂(μU1Torus (PosLinkU1 n)))) := by
    dsimp only [μProd, g]
    rw [MeasureTheory.integral_prod_mul (f := fCut m) (g := fun q : (PosLinkU1 n → U1) × (PosLinkU1 n → U1) =>
      fPlus m q.1 * starRingEnd ℂ (fPlus m q.2)),
      MeasureTheory.integral_prod_mul (f := fPlus m) (g := fun uMinus => starRingEnd ℂ (fPlus m uMinus))]
  rw [hFact, integral_conj]
  have hCutEq : ∫ uCut, fCut m uCut ∂(μU1Torus (CutLinkU1 n)) =
      (u1CutWeight n β m : ℂ) * (if isU1CutClosed n m then 1 else 0) := by
    dsimp only [fCut]; rw [integral_const_mul, integral_u1CutChar_eq n m]
  rw [hCutEq]
  change ((u1CutWeight n β m : ℂ) * (if isU1CutClosed n m then 1 else 0)) *
      (u1CutAmp n β F m * starRingEnd ℂ (u1CutAmp n β F m)) = _
  by_cases hC : isU1CutClosed n m
  · simp only [hC, ↓reduceIte, mul_one]; ring
  · simp [hC]

/-- **Finite-Box Link-Midpoint OS Reflection Positivity for 4D Compact `U(1)` Villain (`∀ β > 0`).** -/
theorem u1_box_linkMid_reflection_positivity (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (F : BoxConfig4D (u1LinkMidL n) → ℂ) (hContF : Continuous F)
    (hPosF : ∀ uCut uPlus uMinus,
      F (mergeU1LinkMidConfig n uCut uPlus uMinus) = F (mergeU1LinkMidConfig n 0 uPlus 0)) :
    0 ≤ (∫ A : BoxConfig4D (u1LinkMidL n),
      starRingEnd ℂ (F (reflectU1LinkMidConfig n A)) * F A *
        (boxVillainWeight (u1LinkMidL n) β A : ℂ) ∂(μBox4D (u1LinkMidL n))).re ∧
    (∫ A : BoxConfig4D (u1LinkMidL n),
      starRingEnd ℂ (F (reflectU1LinkMidConfig n A)) * F A *
        (boxVillainWeight (u1LinkMidL n) β A : ℂ) ∂(μBox4D (u1LinkMidL n))).im = 0 := by
  rw [u1_box_linkMid_expansion n hβ F hContF hPosF]
  have hSum := summable_u1CutWeight_mul_amp_sq n hβ F hContF
  have hPreNN : 0 ≤ (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (CutPlaqU1 n) :=
    pow_nonneg (Real.sqrt_nonneg _) _
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    show (∑' m : CutPlaqU1 n → ℤ, if isU1CutClosed n m then
      (u1CutWeight n β m : ℂ) * (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m) else 0).re =
      ∑' m : CutPlaqU1 n → ℤ, (if isU1CutClosed n m then
        (u1CutWeight n β m : ℂ) * (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m) else 0).re from
      Complex.reCLM.map_tsum hSum,
    show (∑' m : CutPlaqU1 n → ℤ, if isU1CutClosed n m then
      (u1CutWeight n β m : ℂ) * (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m) else 0).im =
      ∑' m : CutPlaqU1 n → ℤ, (if isU1CutClosed n m then
        (u1CutWeight n β m : ℂ) * (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m) else 0).im from
      Complex.imCLM.map_tsum hSum]
  refine ⟨mul_nonneg hPreNN (tsum_nonneg fun m => ?_), ?_⟩
  · by_cases hC : isU1CutClosed n m
    · rw [if_pos hC, Complex.re_ofReal_mul]
      have hSq : (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m).re =
          (u1CutAmp n β F m).re ^ 2 + (u1CutAmp n β F m).im ^ 2 := by
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hSq]
      exact mul_nonneg (u1CutWeight_pos n β m).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
    · rw [if_neg hC, Complex.zero_re]
  · have hIm0 : ∀ m : CutPlaqU1 n → ℤ, (if isU1CutClosed n m then
        (u1CutWeight n β m : ℂ) * (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m) else 0).im = 0 := fun m => by
      by_cases hC : isU1CutClosed n m
      · rw [if_pos hC, Complex.im_ofReal_mul]
        have h0 : (starRingEnd ℂ (u1CutAmp n β F m) * u1CutAmp n β F m).im = 0 := by
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        rw [h0, mul_zero]
      · rw [if_neg hC, Complex.zero_im]
    simp_rw [hIm0, tsum_zero, mul_zero]

lemma evalU1ObsBox_strictPos_indep (n : ℕ) (F : U1StrictPosTimeObs)
    (uCut : CutLinkU1 n → U1) (uPlus uMinus : PosLinkU1 n → U1) :
    evalU1ObsBox (u1LinkMidLo n) (u1LinkMidL n) (u1StrictPosToLocal F)
      (mergeU1LinkMidConfig n uCut uPlus uMinus) =
    evalU1ObsBox (u1LinkMidLo n) (u1LinkMidL n) (u1StrictPosToLocal F)
      (mergeU1LinkMidConfig n 0 uPlus 0) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalU1ObsBox_zero]
  | add a b iha ihb => rw [map_add, evalU1ObsBox_add, evalU1ObsBox_add, iha, ihb]
  | single J c =>
    have hMap : u1StrictPosToLocal (AddMonoidAlgebra.single J c) = AddMonoidAlgebra.single J.1 c := by
      simp [u1StrictPosToLocal]
    rw [hMap, evalU1ObsBox_single, evalU1ObsBox_single]; congr 1
    unfold boxWilsonLoop; refine Finset.prod_congr rfl fun e _ => ?_
    by_cases hJ0 : restrictCurrentToBox (u1LinkMidLo n) (u1LinkMidL n) J.1.1 e = 0
    · simp [hJ0]
    · have hGe1 : 1 ≤ (embedBoxCell1 (u1LinkMidLo n) e).2 3 :=
        J.2 _ (Finsupp.mem_support_iff.mpr hJ0)
      simp only [embedBoxCell1, u1LinkMidLo_three] at hGe1
      have hp : isPosU1MidCell n e := by unfold isPosU1MidCell; omega
      have hc : ¬ isCutU1MidCell n e := fun h => by unfold isPosU1MidCell at hp; rw [h.2] at hp; omega
      simp only [mergeU1LinkMidConfig, dif_neg hc, dif_pos hp]

/-- **Infinite-Volume Link-Midpoint OS Reflection Positivity for 4D Compact `U(1)` Villain (`∀ β > 0`):**
For EVERY strictly positive-time (`t ≥ 1`) local observable `F : U1StrictPosTimeObs` and EVERY
`β > 0`, `0 ≤ (u1BulkState β (Θ_{1/2} F * F)).re` and `(u1BulkState β (Θ_{1/2} F * F)).im = 0`. -/
theorem u1BulkState_linkMid_reflection_positive {β : ℝ} (hβ : 0 < β) (F : U1StrictPosTimeObs) :
    0 ≤ (u1BulkState β (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal F)).re ∧
    (u1BulkState β (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal F)).im = 0 := by
  have hLim := tendsto_u1BoxState_u1LinkMidBox hβ
    (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal F)
  have hBoxRP : ∀ n : ℕ,
      0 ≤ (u1BoxState (u1LinkMidLo n) (u1LinkMidL n) β
        (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal F)).re ∧
      (u1BoxState (u1LinkMidLo n) (u1LinkMidL n) β
        (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal F)).im = 0 := fun n => by
    have hRP := u1_box_linkMid_reflection_positivity n hβ
      (evalU1ObsBox (u1LinkMidLo n) (u1LinkMidL n) (u1StrictPosToLocal F))
      (continuous_evalU1ObsBox _ _ _) (evalU1ObsBox_strictPos_indep n F)
    have hEqInt : (∫ A : BoxConfig4D (u1LinkMidL n),
        evalU1ObsBox (u1LinkMidLo n) (u1LinkMidL n)
          (u1ObsLinkMidReflect (u1StrictPosToLocal F) * u1StrictPosToLocal F) A *
          (boxVillainWeight (u1LinkMidL n) β A : ℂ) ∂(μBox4D (u1LinkMidL n))) =
        ∫ A : BoxConfig4D (u1LinkMidL n),
          starRingEnd ℂ (evalU1ObsBox (u1LinkMidLo n) (u1LinkMidL n) (u1StrictPosToLocal F)
            (reflectU1LinkMidConfig n A)) *
          evalU1ObsBox (u1LinkMidLo n) (u1LinkMidL n) (u1StrictPosToLocal F) A *
          (boxVillainWeight (u1LinkMidL n) β A : ℂ) ∂(μBox4D (u1LinkMidL n)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun A => by
        dsimp only; rw [evalU1ObsBox_mul, evalU1ObsBox_linkMidReflect])
    unfold u1BoxState
    rw [hEqInt, Complex.div_ofReal_re, Complex.div_ofReal_im]
    exact ⟨div_nonneg hRP.1 (boxVillainZ_pos (u1LinkMidL n) hβ).le, by rw [hRP.2, zero_div]⟩
  exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hLim)
      (Eventually.of_forall fun n => (hBoxRP n).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hLim)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hBoxRP n).2.symm)⟩

end U1LinkMidRP

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
