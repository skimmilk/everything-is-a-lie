/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarBase

/-!
# 4D Free Massive Euclidean Scalar Wick Pairings and 2-Point Propagator

Defines fixed-point-free involution Wick pairings `Pairing n` and the 4D Euclidean massive
2-point propagator `euclidProp2 hm f g`, proving:
1. Pairing partition, cardinality (`≤ n!`), momentum conservation (`pairingMom_sum_zero`), and
   conjugation bijection `conjPairing σ`.
2. Propagator integrability, symmetry, single-fixed-order Schwartz seminorm bound
   (`euclidProp2_bound_seminorm`), and strict positivity witness (`euclidProp2_pos_witness`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Fixed-Point-Free Involution Pairings -/

/-- A Wick pairing of `Fin n`: a fixed-point-free involution `σ ∈ Equiv.Perm (Fin n)`. -/
abbrev Pairing (n : ℕ) := { σ : Equiv.Perm (Fin n) // (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) }

/-- Canonical set of lower-index pair representatives `{ i ∈ Fin n | i < P i }`. -/
def pairsOf {n : ℕ} (P : Pairing n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i < P.1 i

lemma pairing_either_lt {n : ℕ} (P : Pairing n) (i : Fin n) :
    i < P.1 i ∨ P.1 i < i := lt_or_gt_of_ne (P.2.2 i).symm

lemma pairsOf_partition {n : ℕ} (P : Pairing n) :
    (Finset.univ : Finset (Fin n)) = pairsOf P ∪ (pairsOf P).image P.1 := by
  ext r; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff]
  by_cases h : r ∈ pairsOf P
  · exact Or.inl h
  · refine Or.inr ⟨P.1 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, P.2.1 r⟩
    have hnot : ¬ r < P.1 r := fun hr => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    rw [P.2.1 r]; exact (pairing_either_lt P r).resolve_left hnot

lemma pairsOf_disjoint {n : ℕ} (P : Pairing n) :
    Disjoint (pairsOf P) ((pairsOf P).image P.1) := by
  rw [Finset.disjoint_left]; intro r hr1 hr2
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hr2
  have h1 := (Finset.mem_filter.mp hr1).2
  have h2 := (Finset.mem_filter.mp hj).2
  rw [P.2.1 j] at h1; exact lt_asymm h1 h2

lemma card_pairsOf_mul_two {n : ℕ} (P : Pairing n) : 2 * (pairsOf P).card = n := by
  have h1 : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [pairsOf_partition P, Finset.card_union_of_disjoint (pairsOf_disjoint P),
    Finset.card_image_of_injective _ P.1.injective] at h1
  omega

lemma card_pairing_le_factorial (n : ℕ) : Fintype.card (Pairing n) ≤ Nat.factorial n := by
  calc Fintype.card (Pairing n) ≤ Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_subtype_le _
    _ = Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Embed a tuple of pair momenta `q : pairsOf P → Momentum` into `Fin n → Momentum` with `+q e`
at `e` and `-q e` at `P e`. -/
def pairingMom {n : ℕ} (P : Pairing n) (q : pairsOf P → Momentum) (r : Fin n) : Momentum :=
  if h : r ∈ pairsOf P then q ⟨r, h⟩
  else -q ⟨P.1 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hnot : ¬ r < P.1 r := fun hr => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
    rw [P.2.1 r]; exact (pairing_either_lt P r).resolve_left hnot⟩⟩

lemma pairingMom_mem {n : ℕ} (P : Pairing n) (q : pairsOf P → Momentum) (e : pairsOf P) :
    pairingMom P q e.1 = q e := dif_pos e.2

lemma pairingMom_partner {n : ℕ} (P : Pairing n) (q : pairsOf P → Momentum) (e : pairsOf P) :
    pairingMom P q (P.1 e.1) = -q e := by
  have hnot : P.1 e.1 ∉ pairsOf P := fun h =>
    Finset.disjoint_left.mp (pairsOf_disjoint P) h (Finset.mem_image_of_mem P.1 e.2)
  unfold pairingMom; rw [dif_neg hnot]; congr 2; exact Subtype.ext (P.2.1 e.1)

lemma pairingMom_sum_zero {n : ℕ} (P : Pairing n) (q : pairsOf P → Momentum) (a : Momentum) :
    ∑ r : Fin n, euclidDot4D (pairingMom P q r) a = 0 := by
  rw [pairsOf_partition P, Finset.sum_union (pairsOf_disjoint P),
    Finset.sum_image (fun _ _ _ _ h => P.1.injective h), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [pairingMom_mem P q ⟨r, hr⟩, pairingMom_partner P q ⟨r, hr⟩]
  unfold euclidDot4D; simp; ring

lemma norm_le_norm_pairingMom {n : ℕ} (P : Pairing n) (q : pairsOf P → Momentum) (e : pairsOf P) :
    ‖q e‖ ≤ ‖pairingMom P q‖ := by
  rw [← pairingMom_mem P q e]; exact norm_le_pi_norm (pairingMom P q) e.1

lemma continuous_pairingMom {n : ℕ} (P : Pairing n) : Continuous (pairingMom P) := by
  refine continuous_pi fun r => ?_
  unfold pairingMom
  split_ifs with h
  · exact continuous_apply (⟨r, h⟩ : pairsOf P)
  · exact (continuous_apply _).neg

/-- Conjugation bijection on Wick pairings induced by `σ ∈ Equiv.Perm (Fin n)`:
`(conjPairing σ P) i = σ⁻¹ (P (σ i))`. -/
def conjPairing {n : ℕ} (σ : Equiv.Perm (Fin n)) : Pairing n ≃ Pairing n where
  toFun P := ⟨σ.symm * P.1 * σ,
    fun i => by simp [Equiv.Perm.mul_apply, P.2.1],
    fun i h => P.2.2 (σ i) (by
      have h' : σ.symm (P.1 (σ i)) = i := h
      simpa using congr_arg σ h')⟩
  invFun P := ⟨σ * P.1 * σ.symm,
    fun i => by simp [Equiv.Perm.mul_apply, P.2.1],
    fun i h => P.2.2 (σ.symm i) (by
      have h' : σ (P.1 (σ.symm i)) = i := h
      simpa using congr_arg σ.symm h')⟩
  left_inv P := Subtype.ext (Equiv.ext fun i => by simp [Equiv.Perm.mul_apply])
  right_inv P := Subtype.ext (Equiv.ext fun i => by simp [Equiv.Perm.mul_apply])

/-! ### Section 2: 4D Euclidean Massive 2-Point Propagator -/

/-- Euclidean massive propagator momentum-space weight `((2 π) (‖p‖² + m²))⁻¹`. -/
def euclidPropWeight (m : ℝ) (p : Momentum) : ℝ :=
  ((2 * Real.pi) * (euclidNormSq4D p + m ^ 2))⁻¹

lemma euclidPropWeight_pos {m : ℝ} (hm : 0 < m) (p : Momentum) : 0 < euclidPropWeight m p := by
  unfold euclidPropWeight; have := euclidNormSq4D_nonneg p; positivity

lemma euclidPropWeight_le {m : ℝ} (hm : 0 < m) (p : Momentum) :
    euclidPropWeight m p ≤ ((2 * Real.pi) * m ^ 2)⁻¹ := by
  unfold euclidPropWeight
  have h1 : 0 < 2 * Real.pi * m ^ 2 := by positivity
  have h2 : 2 * Real.pi * m ^ 2 ≤ 2 * Real.pi * (euclidNormSq4D p + m ^ 2) := by
    nlinarith [euclidNormSq4D_nonneg p, Real.pi_pos]
  exact inv_anti₀ h1 h2

lemma euclidPropWeight_neg (m : ℝ) (p : Momentum) : euclidPropWeight m (-p) = euclidPropWeight m p := by
  unfold euclidPropWeight euclidNormSq4D euclidDot4D; simp

lemma euclidPropWeight_so4 (m : ℝ) (R : SO4) (p : Momentum) :
    euclidPropWeight m (R.1 *ᵥ p) = euclidPropWeight m p := by
  unfold euclidPropWeight; rw [euclidNormSq4D_so4]

lemma continuous_euclidPropWeight {m : ℝ} (hm : 0 < m) : Continuous (euclidPropWeight m) := by
  unfold euclidPropWeight euclidNormSq4D euclidDot4D
  refine Continuous.inv₀ (by fun_prop) fun p => ?_
  have hnn : 0 ≤ p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + p 3 * p 3 := by
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  positivity

/-- 2-point 4D Euclidean massive propagator on Schwartz test functions:
`G_m(f, g) = (2 π)⁻¹ ∫_{ℝ⁴} f̂_E(p) ĝ_E(-p) / (‖p‖² + m²) d⁴p`. -/
def euclidProp2 {m : ℝ} (_hm : 0 < m) (f g : TestFn4D) : ℂ :=
  ∫ p : Momentum, euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)

lemma integrable_euclidProp2_integrand {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    Integrable (fun p : Momentum =>
      euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)) volume := by
  obtain ⟨C, s, hC, hbd⟩ := euclidFourier1_decay_seminorm
  let Sf : ℝ := ∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f
  let Sg : ℝ := ∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 g
  have hcont : Continuous (fun p : Momentum =>
      euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)) :=
    ((euclidFourier1_continuous f).mul ((euclidFourier1_continuous g).comp continuous_neg)).mul
      (Complex.continuous_ofReal.comp (continuous_euclidPropWeight hm))
  refine (integrable_one_div_one_add_norm_sq_four.const_mul
      ((C * Sf) * (C * Sg) * ((2 * Real.pi) * m ^ 2)⁻¹)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (euclidPropWeight_pos hm p).le]
  have hf := hbd f p
  have hg : ‖euclidFourier1 g (-p)‖ ≤ C * Sg := by
    have h := hbd g (-p)
    have hinv : ((1 + ‖-p‖ ^ 2) ^ 4 : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖-p‖]))
    have hnn : 0 ≤ C * Sg := mul_nonneg hC (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
    exact h.trans (mul_le_of_le_one_right hnn hinv)
  have hw := euclidPropWeight_le hm p
  have hw_nn := (euclidPropWeight_pos hm p).le
  calc ‖euclidFourier1 f p‖ * ‖euclidFourier1 g (-p)‖ * euclidPropWeight m p
      ≤ (C * Sf * ((1 + ‖p‖ ^ 2) ^ 4)⁻¹) * (C * Sg) * ((2 * Real.pi) * m ^ 2)⁻¹ := by gcongr
    _ = C * Sf * (C * Sg) * (2 * Real.pi * m ^ 2)⁻¹ * ((1 + ‖p‖ ^ 2) ^ 4)⁻¹ := by ring

lemma euclidProp2_bound_seminorm {m : ℝ} (hm : 0 < m) :
    ∃ (C : ℝ) (s : ℕ), 0 ≤ C ∧ ∀ (f g : TestFn4D),
      ‖euclidProp2 hm f g‖ ≤
        C * (∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f) *
            (∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 g) := by
  obtain ⟨CF, s, hCF, hbd⟩ := euclidFourier1_decay_seminorm
  let I4 : ℝ := ∫ p : Momentum, ((1 + ‖p‖ ^ 2) ^ 4 : ℝ)⁻¹
  have hI4_nn : 0 ≤ I4 := integral_nonneg fun p => by positivity
  refine ⟨CF ^ 2 * ((2 * Real.pi) * m ^ 2)⁻¹ * I4, s, by positivity, fun f g => ?_⟩
  let Sf : ℝ := ∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 f
  let Sg : ℝ := ∑ q ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ q.1 q.2 g
  have hSf : 0 ≤ Sf := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hSg : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  calc ‖euclidProp2 hm f g‖
      ≤ ∫ p : Momentum, ‖euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : Momentum, (CF * Sf * (CF * Sg) * ((2 * Real.pi) * m ^ 2)⁻¹) * ((1 + ‖p‖ ^ 2) ^ 4 : ℝ)⁻¹ := by
        refine integral_mono (integrable_euclidProp2_integrand hm f g).norm
          (integrable_one_div_one_add_norm_sq_four.const_mul _) fun p => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (euclidPropWeight_pos hm p).le]
        have hf := hbd f p
        have hg : ‖euclidFourier1 g (-p)‖ ≤ CF * Sg := by
          have h := hbd g (-p)
          have hinv : ((1 + ‖-p‖ ^ 2) ^ 4 : ℝ)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg ‖-p‖]))
          exact h.trans (mul_le_of_le_one_right (mul_nonneg hCF hSg) hinv)
        have hw := euclidPropWeight_le hm p
        have hw_nn := (euclidPropWeight_pos hm p).le
        calc ‖euclidFourier1 f p‖ * ‖euclidFourier1 g (-p)‖ * euclidPropWeight m p
            ≤ (CF * Sf * ((1 + ‖p‖ ^ 2) ^ 4)⁻¹) * (CF * Sg) * ((2 * Real.pi) * m ^ 2)⁻¹ := by gcongr
          _ = CF * Sf * (CF * Sg) * (2 * Real.pi * m ^ 2)⁻¹ * ((1 + ‖p‖ ^ 2) ^ 4)⁻¹ := by ring
    _ = CF ^ 2 * ((2 * Real.pi) * m ^ 2)⁻¹ * I4 * Sf * Sg := by
        rw [integral_const_mul]; ring

lemma euclidProp2_symm {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    euclidProp2 hm f g = euclidProp2 hm g f := by
  unfold euclidProp2
  let e : Momentum ≃ᵐ Momentum := MeasurableEquiv.neg Momentum
  have hmp : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  rw [← hmp.integral_comp'
    (g := fun p : Momentum => euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change euclidFourier1 f (-p) * euclidFourier1 g (-(-p)) * (euclidPropWeight m (-p) : ℂ) = _
  rw [neg_neg, euclidPropWeight_neg]; ring

lemma euclidProp2_conj_self_pos {m : ℝ} (hm : 0 < m) {f : TestFn4D} (hf : euclidFourier1 f 0 ≠ 0) :
    0 < (euclidProp2 hm (conjTestFn f) f).re := by
  unfold euclidProp2
  rw [← RCLike.re_eq_complex_re, ← integral_re (integrable_euclidProp2_integrand hm (conjTestFn f) f)]
  have hpt (p : Momentum) :
      RCLike.re (euclidFourier1 (conjTestFn f) p * euclidFourier1 f (-p) * (euclidPropWeight m p : ℂ)) =
        ‖euclidFourier1 f (-p)‖ ^ 2 * euclidPropWeight m p := by
    have hc : euclidFourier1 (conjTestFn f) p = star (euclidFourier1 f (-p)) := by
      simpa using euclidFourier1_conj f (-p)
    rw [hc]
    have hmul : star (euclidFourier1 f (-p)) * euclidFourier1 f (-p) = ((‖euclidFourier1 f (-p)‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]; exact_mod_cast (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] :
          euclidFourier1 f (-p) * (starRingEnd ℂ) (euclidFourier1 f (-p)) = ((‖euclidFourier1 f (-p)‖ ^ 2 : ℝ) : ℂ))
    rw [hmul, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
  simp_rw [hpt]
  let φ : Momentum → ℝ := fun p => ‖euclidFourier1 f (-p)‖ ^ 2 * euclidPropWeight m p
  have hφ_cont : Continuous φ :=
    (((euclidFourier1_continuous f).comp continuous_neg).norm.pow 2).mul (continuous_euclidPropWeight hm)
  have hφ_nn : ∀ p, 0 ≤ φ p := fun p => mul_nonneg (sq_nonneg _) (euclidPropWeight_pos hm p).le
  have hφ_0 : 0 < φ 0 := by
    dsimp only [φ]; rw [neg_zero]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hf)) (euclidPropWeight_pos hm 0)
  have hφ_int : Integrable φ volume := by
    have h := (integrable_euclidProp2_integrand hm (conjTestFn f) f).re
    simpa only [RCLike.re_eq_complex_re, hpt] using h
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (hφ_cont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hφ_0)))
  have hle : ∫ p in Metric.ball (0 : Momentum) r, φ p ≤ ∫ p : Momentum, φ p :=
    setIntegral_le_integral hφ_int (ae_of_all _ hφ_nn)
  have hlow : (φ 0 / 2) * (volume (Metric.ball (0 : Momentum) r)).toReal ≤
      ∫ p in Metric.ball (0 : Momentum) r, φ p := by
    have hconst : ∫ _ in Metric.ball (0 : Momentum) r, (φ 0 / 2 : ℝ) =
        (φ 0 / 2) * (volume (Metric.ball (0 : Momentum) r)).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by exact measure_ball_lt_top.ne)) hφ_int.integrableOn
      measurableSet_ball fun p hp => (hball hp).le
  have hvol : 0 < (volume (Metric.ball (0 : Momentum) r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  exact lt_of_lt_of_le (mul_pos (half_pos hφ_0) hvol) (hlow.trans hle)

/-- Strict positivity witness for the 4D free massive Euclidean 2-point propagator. -/
theorem euclidProp2_pos_witness {m : ℝ} (hm : 0 < m) :
    0 < (euclidProp2 hm (conjTestFn unitGauss4D) unitGauss4D).re := by
  refine euclidProp2_conj_self_pos hm ?_
  have h0 : euclidFourier1 unitGauss4D 0 = 1 := by
    unfold euclidFourier1; simp [euclidDot4D, integral_unitGauss4D]
  rw [h0]; exact one_ne_zero

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
