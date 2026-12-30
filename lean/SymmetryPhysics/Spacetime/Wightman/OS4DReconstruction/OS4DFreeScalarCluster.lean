/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarRP
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# 4D Free Massive Euclidean Scalar: Spatial Cluster Property `(E4)`

Proves the optional Osterwalder–Schrader Euclidean cluster property `(E4)`
(`SatisfiesEuclideanCluster (freeEuclidScalarSystem hm)`) for all `m > 0`, `n₁, n₂ : ℕ`,
test functions `f₁ : Fin n₁ → TestFn4D`, `f₂ : Fin n₂ → TestFn4D`, and unit spatial vectors
`v ∈ S²`:

1. **2-Point Propagator Spatial Decay (`tendsto_euclidProp2_spatialShift_zero`):**
   Uses a `|det| = 1` linear shear mapping `p⃗ · v` to `v i₀ · u` (`v i₀ ≠ 0`), Fubini via
   `split4DMeasEquiv`, and the 1D Riemann–Lebesgue lemma (`Real.tendsto_integral_exp_smul_cocompact`).
2. **All-`n` Wick Cluster Factorization (`freeEuclidScalarSystem_cluster`):**
   Splits `Pairing (n₁ + n₂)` into block-preserving pairings (which biject with
   `Pairing n₁ × Pairing n₂` and equal `S n₁ (prodSchwartz f₁) * S n₂ (prodSchwartz f₂)`
   identically in `r`) and cross-block pairings (each containing a cross-block edge tending to `0`
   multiplied by uniformly bounded factors).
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

/-! ### Section 1: 2-Point Spatial Translation Behavior and Riemann–Lebesgue Decay -/

lemma euclidFourier1_trans (a : Momentum) (f : TestFn4D) (p : Momentum) :
    euclidFourier1 (euclidTransTestFn a f) p =
      Complex.exp (I * (euclidDot4D p a : ℂ)) * euclidFourier1 f p := by
  rw [euclidFourier1_eq_cle, euclidFourier1_eq_cle]
  have htr : prodSchwartz ![euclidTransTestFn a f] = transConfigSchwartz 1 a (prodSchwartz ![f]) := by
    ext x
    change (∏ k : Fin 1, (![euclidTransTestFn a f] k) (x k)) =
      (∏ k : Fin 1, (![f] k) (x k - a))
    simp [euclidTransTestFn_apply]
  rw [htr, euclidFourierCLE_trans]
  simp

lemma euclidProp2_trans_both {m : ℝ} (hm : 0 < m) (a : Momentum) (f g : TestFn4D) :
    euclidProp2 hm (euclidTransTestFn a f) (euclidTransTestFn a g) = euclidProp2 hm f g := by
  unfold euclidProp2
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [euclidFourier1_trans, euclidFourier1_trans]
  have hdot : euclidDot4D (-p) a = -euclidDot4D p a := by unfold euclidDot4D; simp; ring
  rw [hdot]
  have hexp : Complex.exp (I * (euclidDot4D p a : ℂ)) * Complex.exp (I * ((-euclidDot4D p a : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg, mul_neg, add_neg_cancel, Complex.exp_zero]
  calc Complex.exp (I * (euclidDot4D p a : ℂ)) * euclidFourier1 f p *
        (Complex.exp (I * ((-euclidDot4D p a : ℝ) : ℂ)) * euclidFourier1 g (-p)) * (euclidPropWeight m p : ℂ)
      = (Complex.exp (I * (euclidDot4D p a : ℂ)) * Complex.exp (I * ((-euclidDot4D p a : ℝ) : ℂ))) *
        (euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)) := by ring
    _ = euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ) := by rw [hexp, one_mul]

lemma euclidProp2_trans_right_norm_le {m : ℝ} (hm : 0 < m) (a : Momentum) (f g : TestFn4D) :
    ‖euclidProp2 hm f (euclidTransTestFn a g)‖ ≤
      ∫ p : Momentum, ‖euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)‖ := by
  unfold euclidProp2
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [euclidFourier1_trans]
  have h1 : ‖euclidFourier1 f p * (Complex.exp (I * (euclidDot4D (-p) a : ℂ)) * euclidFourier1 g (-p)) *
      (euclidPropWeight m p : ℂ)‖ =
      ‖Complex.exp (I * (euclidDot4D (-p) a : ℂ))‖ *
        ‖euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)‖ := by
    rw [show euclidFourier1 f p * (Complex.exp (I * (euclidDot4D (-p) a : ℂ)) * euclidFourier1 g (-p)) *
        (euclidPropWeight m p : ℂ) =
      Complex.exp (I * (euclidDot4D (-p) a : ℂ)) *
        (euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)) by ring, norm_mul]
  rw [h1, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma tendsto_euclid_fourier_dir_zero {F : Momentum → ℂ} (hF : Integrable F volume)
    {v : Fin 3 → ℝ} (hv : IsUnitSpatialVec v) :
    Tendsto (fun r : ℝ =>
      ∫ p : Momentum,
        Complex.exp (-I * ((r * (p 1 * v 0 + p 2 * v 1 + p 3 * v 2) : ℝ) : ℂ)) * F p)
      atTop (𝓝 0) := by
  have hex : ∃ i₀ : Fin 3, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hhv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      simpa [IsUnitSpatialVec, Fin.sum_univ_three] using hv
    have h0 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by simp [hall 0, hall 1, hall 2]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    if i₀.1 = 0 then !![0, 1, v 1 / v 0, v 2 / v 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    else if i₀.1 = 1 then !![0, v 0 / v 1, 1, v 2 / v 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1]
    else !![0, v 0 / v 2, v 1 / v 2, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0]
  let Minv : Matrix (Fin 4) (Fin 4) ℝ :=
    if i₀.1 = 0 then !![0, 1, 0, 0; 1, 0, -(v 1 / v 0), -(v 2 / v 0); 0, 0, 1, 0; 0, 0, 0, 1]
    else if i₀.1 = 1 then !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, -(v 0 / v 1), -(v 2 / v 1); 0, 0, 0, 1]
    else !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, -(v 0 / v 2), -(v 1 / v 2)]
  have hM_mul : M * Minv = 1 := by
    fin_cases i₀ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_four]
  have hMinv_mul : Minv * M = 1 := by
    fin_cases i₀ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_four]
  have hdet_abs : |Minv.det| = 1 := by
    fin_cases i₀ <;>
      simp [Minv, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.succAbove]
  let eM : Momentum ≃L[ℝ] Momentum :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => M *ᵥ p
        invFun := fun p => Minv *ᵥ p
        map_add' := fun _ _ => Matrix.mulVec_add M _ _
        map_smul' := fun _ _ => Matrix.mulVec_smul M _ _
        left_inv := fun p => by dsimp only; rw [Matrix.mulVec_mulVec, hMinv_mul, Matrix.one_mulVec]
        right_inv := fun p => by dsimp only; rw [Matrix.mulVec_mulVec, hM_mul, Matrix.one_mulVec] }
  have hmpM : MeasurePreserving eM.symm.toHomeomorph.toMeasurableEquiv volume volume := by
    have hmeas : Measurable eM.symm := eM.symm.continuous.measurable
    refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
    change (Measure.map eM.symm volume) s = volume s
    rw [Measure.map_apply hmeas hs]
    change volume (eM.symm.toLinearEquiv ⁻¹' s) = volume s
    have hdetL : |LinearMap.det eM.symm.toLinearEquiv.symm.toLinearMap| = 1 := by
      have h1 : eM.symm.toLinearEquiv.symm.toLinearMap = Matrix.toLin' M := rfl
      have hMdet : |M.det| = 1 := by
        have hprod : M.det * Minv.det = 1 := by rw [← Matrix.det_mul, hM_mul, Matrix.det_one]
        have habs : |M.det| * |Minv.det| = 1 := by rw [← abs_mul, hprod, abs_one]
        rwa [hdet_abs, mul_one] at habs
      rw [h1, LinearMap.det_toLin', hMdet]
    rw [Measure.addHaar_preimage_linearEquiv, hdetL, ENNReal.ofReal_one, one_mul]
  have hdot_eq (q : Momentum) :
      (Minv *ᵥ q) 1 * v 0 + (Minv *ᵥ q) 2 * v 1 + (Minv *ᵥ q) 3 * v 2 = v i₀ * q 0 := by
    fin_cases i₀
    · have h0 : v 0 ≠ 0 := hi₀
      simp [Minv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      field_simp [h0]; ring
    · have h1 : v 1 ≠ 0 := hi₀
      simp [Minv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      field_simp [h1]; ring
    · have h2 : v 2 ≠ 0 := hi₀
      simp [Minv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      field_simp [h2]; ring
  let G : ℝ × (Fin 3 → ℝ) → ℂ := fun uq => F (Minv *ᵥ Fin.cons uq.1 uq.2)
  have hG_int : Integrable G (volume.prod volume) := by
    have h1 : Integrable (fun q : Momentum => F (Minv *ᵥ q)) volume :=
      (hmpM.integrable_comp_emb eM.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hF
    exact ((measurePreserving_split4D.symm split4DMeasEquiv).integrable_comp_emb
      split4DMeasEquiv.symm.measurableEmbedding).mpr h1
  let ψ : ℝ → ℂ := fun u => ∫ q : Fin 3 → ℝ, G (u, q)
  have hψ_int : Integrable ψ volume := hG_int.integral_prod_left
  have hrew (r : ℝ) :
      (∫ p : Momentum,
        Complex.exp (-I * ((r * (p 1 * v 0 + p 2 * v 1 + p 3 * v 2) : ℝ) : ℂ)) * F p) =
      ∫ u : ℝ, Complex.exp (I * (((-r * v i₀) * u : ℝ) : ℂ)) • ψ u := by
    rw [← hmpM.integral_comp' (g := fun p : Momentum =>
      Complex.exp (-I * ((r * (p 1 * v 0 + p 2 * v 1 + p 3 * v 2) : ℝ) : ℂ)) * F p)]
    have h1 : (∫ q : Momentum,
        Complex.exp (-I * ((r * ((Minv *ᵥ q) 1 * v 0 + (Minv *ᵥ q) 2 * v 1 + (Minv *ᵥ q) 3 * v 2) : ℝ) : ℂ)) *
          F (Minv *ᵥ q)) =
        ∫ q : Momentum, Complex.exp (I * (((-r * v i₀) * q 0 : ℝ) : ℂ)) * F (Minv *ᵥ q) :=
      integral_congr_ae (ae_of_all _ fun q => by
        dsimp only; rw [hdot_eq q]; congr 2; push_cast; ring)
    change (∫ q : Momentum,
      Complex.exp (-I * ((r * ((Minv *ᵥ q) 1 * v 0 + (Minv *ᵥ q) 2 * v 1 + (Minv *ᵥ q) 3 * v 2) : ℝ) : ℂ)) *
        F (Minv *ᵥ q)) = _
    rw [h1, ← (measurePreserving_split4D.symm split4DMeasEquiv).integral_comp'
      (g := fun q : Momentum => Complex.exp (I * (((-r * v i₀) * q 0 : ℝ) : ℂ)) * F (Minv *ᵥ q))]
    have hprod_int : Integrable (fun uq : ℝ × (Fin 3 → ℝ) =>
        Complex.exp (I * (((-r * v i₀) * uq.1 : ℝ) : ℂ)) * G uq) (volume.prod volume) :=
      hG_int.norm.mono'
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_fst)))).aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
        (ae_of_all _ fun uq => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    change (∫ uq : ℝ × (Fin 3 → ℝ),
      Complex.exp (I * (((-r * v i₀) * uq.1 : ℝ) : ℂ)) * G uq ∂(volume.prod volume)) = _
    rw [MeasureTheory.integral_prod _ hprod_int]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only; rw [integral_const_mul, smul_eq_mul]
  have hrew_fc (r : ℝ) :
      (∫ u : ℝ, Complex.exp (I * (((-r * v i₀) * u : ℝ) : ℂ)) • ψ u) =
      ∫ u : ℝ, Real.fourierChar (-(u * (r * v i₀ / (2 * Real.pi))) : ℝ) • ψ u := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, smul_eq_mul]
    congr 2; push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
    field_simp [hpi]
  simp_rw [hrew, hrew_fc]
  have hrl := Real.tendsto_integral_exp_smul_cocompact ψ
  have hmap : Tendsto (fun r : ℝ => r * v i₀ / (2 * Real.pi)) atTop (cocompact ℝ) := by
    rcases lt_or_gt_of_ne hi₀ with hneg | hpos
    · have ht : Tendsto (fun r : ℝ => (v i₀ / (2 * Real.pi)) * r) atTop atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos hneg (by positivity)) tendsto_id
      exact (ht.congr fun r => by ring).mono_right atBot_le_cocompact
    · have ht : Tendsto (fun r : ℝ => (v i₀ / (2 * Real.pi)) * r) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (div_pos hpos (by positivity)) tendsto_id
      exact (ht.congr fun r => by ring).mono_right atTop_le_cocompact
  exact hrl.comp hmap

/-- 2-point Euclidean spatial cluster decay: `G_m(f, T_{r v} g) → 0` as `r → ∞` for unit `v ∈ S²`. -/
theorem tendsto_euclidProp2_spatialShift_zero {m : ℝ} (hm : 0 < m) (f g : TestFn4D)
    {v : Fin 3 → ℝ} (hv : IsUnitSpatialVec v) :
    Tendsto (fun r : ℝ => euclidProp2 hm f (euclidTransTestFn (spatialShift r v) g))
      atTop (𝓝 0) := by
  have hrew (r : ℝ) :
      euclidProp2 hm f (euclidTransTestFn (spatialShift r v) g) =
      ∫ p : Momentum,
        Complex.exp (-I * ((r * (p 1 * v 0 + p 2 * v 1 + p 3 * v 2) : ℝ) : ℂ)) *
          (euclidFourier1 f p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ)) := by
    unfold euclidProp2
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [euclidFourier1_trans]
    have hdot : euclidDot4D (-p) (spatialShift r v) = -(r * (p 1 * v 0 + p 2 * v 1 + p 3 * v 2)) := by
      unfold euclidDot4D spatialShift; simp; ring
    rw [hdot, show I * ((-(r * (p 1 * v 0 + p 2 * v 1 + p 3 * v 2)) : ℝ) : ℂ) =
      -I * ((r * (p 1 * v 0 + p 2 * v 1 + p 3 * v 2) : ℝ) : ℂ) by push_cast; ring]
    ring
  simp_rw [hrew]
  exact tendsto_euclid_fourier_dir_zero (integrable_euclidProp2_integrand hm f g) hv

/-! ### Section 2: All-`n` Euclidean Cluster Property `(E4)` -/

private def joinPairing {n₁ n₂ : ℕ} (P₁ : Pairing n₁) (P₂ : Pairing n₂) : Pairing (n₁ + n₂) :=
  let σ : Equiv.Perm (Fin (n₁ + n₂)) :=
    { toFun := fun k =>
        if hk : k.1 < n₁ then Fin.castAdd n₂ (P₁.1 ⟨k.1, hk⟩)
        else Fin.natAdd n₁ (P₂.1 ⟨k.1 - n₁, by omega⟩)
      invFun := fun k =>
        if hk : k.1 < n₁ then Fin.castAdd n₂ (P₁.1 ⟨k.1, hk⟩)
        else Fin.natAdd n₁ (P₂.1 ⟨k.1 - n₁, by omega⟩)
      left_inv := fun k => by
        by_cases hk : k.1 < n₁
        · simp only [dif_pos hk, Fin.val_castAdd, Fin.is_lt, P₁.2.1]; rfl
        · simp only [dif_neg hk, Fin.val_natAdd, add_tsub_cancel_left, P₂.2.1]
          exact Fin.ext (by simp; omega)
      right_inv := fun k => by
        by_cases hk : k.1 < n₁
        · simp only [dif_pos hk, Fin.val_castAdd, Fin.is_lt, P₁.2.1]; rfl
        · simp only [dif_neg hk, Fin.val_natAdd, add_tsub_cancel_left, P₂.2.1]
          exact Fin.ext (by simp; omega) }
  ⟨σ,
    fun k => σ.left_inv k,
    fun k h => by
      by_cases hk : k.1 < n₁
      · have h1 : (P₁.1 ⟨k.1, hk⟩).1 = k.1 := by
          have := congr_arg Fin.val h; simpa [σ, dif_pos hk] using this
        exact P₁.2.2 ⟨k.1, hk⟩ (Fin.ext h1)
      · have h1 : n₁ + (P₂.1 ⟨k.1 - n₁, by omega⟩).1 = k.1 := by
          have := congr_arg Fin.val h; simpa [σ, dif_neg hk] using this
        exact P₂.2.2 ⟨k.1 - n₁, by omega⟩ (Fin.ext (by dsimp only; omega))⟩

private lemma prod_joinPairing {n₁ n₂ : ℕ} (P₁ : Pairing n₁) (P₂ : Pairing n₂)
    (K : Fin (n₁ + n₂) → Fin (n₁ + n₂) → ℂ) :
    (∏ e : pairsOf (joinPairing P₁ P₂), K e.1 ((joinPairing P₁ P₂).1 e.1)) =
      (∏ e₁ : pairsOf P₁, K (Fin.castAdd n₂ e₁.1) (Fin.castAdd n₂ (P₁.1 e₁.1))) *
      (∏ e₂ : pairsOf P₂, K (Fin.natAdd n₁ e₂.1) (Fin.natAdd n₁ (P₂.1 e₂.1))) := by
  let P := joinPairing P₁ P₂
  have hdisj : Disjoint ((pairsOf P₁).image (Fin.castAdd n₂)) ((pairsOf P₂).image (Fin.natAdd n₁)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk1
    obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hk2
    have := congr_arg Fin.val hEq; simp at this; omega
  have hpart : pairsOf P = (pairsOf P₁).image (Fin.castAdd n₂) ∪ (pairsOf P₂).image (Fin.natAdd n₁) := by
    ext k; simp only [pairsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hlt
      by_cases hk : k.1 < n₁
      · refine Or.inl ⟨⟨k.1, hk⟩, ?_, Fin.ext rfl⟩
        have hP : (P.1 k).1 = (P₁.1 ⟨k.1, hk⟩).1 := by simp [P, joinPairing, dif_pos hk]
        exact Fin.lt_def.mpr (by simpa [Fin.lt_def, hP] using hlt)
      · refine Or.inr ⟨⟨k.1 - n₁, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        have hP : (P.1 k).1 = n₁ + (P₂.1 ⟨k.1 - n₁, by omega⟩).1 := by simp [P, joinPairing, dif_neg hk]
        have hlt' : k.1 < n₁ + (P₂.1 ⟨k.1 - n₁, by omega⟩).1 := by simpa [Fin.lt_def, hP] using hlt
        exact Fin.lt_def.mpr (by dsimp only; omega)
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
      · have hP : (P.1 (Fin.castAdd n₂ a)).1 = (P₁.1 a).1 := by simp [P, joinPairing, a.isLt]
        exact Fin.lt_def.mpr (by simpa [hP] using Fin.lt_def.mp ha)
      · have hP : (P.1 (Fin.natAdd n₁ b)).1 = n₁ + (P₂.1 b).1 := by simp [P, joinPairing]
        have hb' : b.1 < (P₂.1 b).1 := Fin.lt_def.mp hb
        exact Fin.lt_def.mpr (by simp [hP]; omega)
  change (∏ e : pairsOf P, K e.1 (P.1 e.1)) = _
  rw [Finset.prod_coe_sort (pairsOf P) (fun a => K a (P.1 a)), hpart, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h => Fin.castAdd_injective n₁ n₂ h),
    Finset.prod_image (fun _ _ _ _ h => Fin.natAdd_injective n₂ n₁ h),
    Finset.prod_coe_sort (pairsOf P₁) (fun a => K (Fin.castAdd n₂ a) (Fin.castAdd n₂ (P₁.1 a))),
    Finset.prod_coe_sort (pairsOf P₂) (fun b => K (Fin.natAdd n₁ b) (Fin.natAdd n₁ (P₂.1 b)))]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    have h1 : P.1 (Fin.castAdd n₂ a) = Fin.castAdd n₂ (P₁.1 a) := by
      apply Fin.ext; simp [P, joinPairing, a.isLt]
    rw [h1]
  · refine Finset.prod_congr rfl fun b _ => ?_
    have h1 : P.1 (Fin.natAdd n₁ b) = Fin.natAdd n₁ (P₂.1 b) := by
      apply Fin.ext; simp [P, joinPairing]
    rw [h1]

/-- **(E4) 4D Euclidean Spatial Cluster Property for the 4D Free Massive Scalar:**
`freeEuclidScalarSystem hm` satisfies `SatisfiesEuclideanCluster`. -/
theorem freeEuclidScalarSystem_cluster {m : ℝ} (hm : 0 < m) :
    SatisfiesEuclideanCluster (freeEuclidScalarSystem hm) := by
  intro n₁ n₂ f₁ f₂ v hv
  let f_r (r : ℝ) : Fin (n₁ + n₂) → TestFn4D :=
    Fin.append f₁ (fun j => euclidTransTestFn (spatialShift r v) (f₂ j))
  let S_block : Finset (Pairing (n₁ + n₂)) :=
    Finset.univ.filter fun P : Pairing (n₁ + n₂) => ∀ i : Fin n₁, (P.1 (Fin.castAdd n₂ i)).1 < n₁
  have hblock_eq (r : ℝ) :
      (∑ P ∈ S_block, ∏ e : pairsOf P, euclidProp2 hm (f_r r e.1) (f_r r (P.1 e.1))) =
        (freeEuclidScalarSystem hm).S n₁ (prodSchwartz f₁) *
        (freeEuclidScalarSystem hm).S n₂ (prodSchwartz f₂) := by
    change _ = freeEuclidSchwingerDist hm n₁ (prodSchwartz f₁) *
        freeEuclidSchwingerDist hm n₂ (prodSchwartz f₂)
    rw [freeEuclidSchwingerDist_prodSchwartz, freeEuclidSchwingerDist_prodSchwartz,
      Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (p : Pairing n₁ × Pairing n₂) _ => joinPairing p.1 p.2) ?_ ?_ ?_ ?_
    · intro ⟨P₁, P₂⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      simp [joinPairing, i.isLt]
    · intro ⟨P₁, P₂⟩ _ ⟨Q₁, Q₂⟩ _ hEq
      change joinPairing P₁ P₂ = joinPairing Q₁ Q₂ at hEq
      refine Prod.ext (Subtype.ext (Equiv.ext fun i => ?_)) (Subtype.ext (Equiv.ext fun j => ?_))
      · have := congr_arg (fun P : Pairing (n₁ + n₂) => (P.1 (Fin.castAdd n₂ i)).1) hEq
        exact Fin.ext (by simpa [joinPairing, i.isLt] using this)
      · have hval : (joinPairing P₁ P₂).1 (Fin.natAdd n₁ j) = (joinPairing Q₁ Q₂).1 (Fin.natAdd n₁ j) :=
          congr_arg (fun P : Pairing (n₁ + n₂) => P.1 (Fin.natAdd n₁ j)) hEq
        have h1 : n₁ + (P₂.1 j).1 = n₁ + (Q₂.1 j).1 := by
          simpa [joinPairing] using congr_arg Fin.val hval
        exact Fin.ext (by dsimp only; omega)
    · intro P hP
      have hpres := (Finset.mem_filter.mp hP).2
      have hpres2 : ∀ j : Fin n₂, n₁ ≤ (P.1 (Fin.natAdd n₁ j)).1 := fun j => by
        by_contra hlt; push Not at hlt
        have h1 := hpres ⟨(P.1 (Fin.natAdd n₁ j)).1, hlt⟩
        have hcast : Fin.castAdd n₂ ⟨(P.1 (Fin.natAdd n₁ j)).1, hlt⟩ = P.1 (Fin.natAdd n₁ j) := Fin.ext rfl
        rw [hcast, P.2.1] at h1; simp at h1
      let P₁ : Pairing n₁ :=
        ⟨{ toFun := fun i => ⟨(P.1 (Fin.castAdd n₂ i)).1, hpres i⟩
           invFun := fun i => ⟨(P.1 (Fin.castAdd n₂ i)).1, hpres i⟩
           left_inv := fun i => Fin.ext (by
             have hcast : Fin.castAdd n₂ ⟨(P.1 (Fin.castAdd n₂ i)).1, hpres i⟩ = P.1 (Fin.castAdd n₂ i) := Fin.ext rfl
             dsimp only; rw [hcast, P.2.1]; rfl)
           right_inv := fun i => Fin.ext (by
             have hcast : Fin.castAdd n₂ ⟨(P.1 (Fin.castAdd n₂ i)).1, hpres i⟩ = P.1 (Fin.castAdd n₂ i) := Fin.ext rfl
             dsimp only; rw [hcast, P.2.1]; rfl) },
         fun i => Fin.ext (by
           have hcast : Fin.castAdd n₂ ⟨(P.1 (Fin.castAdd n₂ i)).1, hpres i⟩ = P.1 (Fin.castAdd n₂ i) := Fin.ext rfl
           change (P.1 (Fin.castAdd n₂ ⟨(P.1 (Fin.castAdd n₂ i)).1, hpres i⟩)).1 = i.1
           rw [hcast, P.2.1]; rfl),
         fun i h => P.2.2 (Fin.castAdd n₂ i) (Fin.ext (by
           have hv := congr_arg Fin.val h; exact hv))⟩
      let P₂ : Pairing n₂ :=
        ⟨{ toFun := fun j => ⟨(P.1 (Fin.natAdd n₁ j)).1 - n₁, by
             have := hpres2 j; have := (P.1 (Fin.natAdd n₁ j)).isLt; omega⟩
           invFun := fun j => ⟨(P.1 (Fin.natAdd n₁ j)).1 - n₁, by
             have := hpres2 j; have := (P.1 (Fin.natAdd n₁ j)).isLt; omega⟩
           left_inv := fun j => Fin.ext (by
             have hge := hpres2 j
             have hcast : Fin.natAdd n₁ ⟨(P.1 (Fin.natAdd n₁ j)).1 - n₁, by
               have := (P.1 (Fin.natAdd n₁ j)).isLt; omega⟩ = P.1 (Fin.natAdd n₁ j) :=
               Fin.ext (by simp; omega)
             dsimp only; rw [hcast, P.2.1]; simp)
           right_inv := fun j => Fin.ext (by
             have hge := hpres2 j
             have hcast : Fin.natAdd n₁ ⟨(P.1 (Fin.natAdd n₁ j)).1 - n₁, by
               have := (P.1 (Fin.natAdd n₁ j)).isLt; omega⟩ = P.1 (Fin.natAdd n₁ j) :=
               Fin.ext (by simp; omega)
             dsimp only; rw [hcast, P.2.1]; simp) },
         fun j => Fin.ext (by
           have hge := hpres2 j
           have hcast : Fin.natAdd n₁ ⟨(P.1 (Fin.natAdd n₁ j)).1 - n₁, by
             have := (P.1 (Fin.natAdd n₁ j)).isLt; omega⟩ = P.1 (Fin.natAdd n₁ j) :=
             Fin.ext (by simp; omega)
           change (P.1 (Fin.natAdd n₁ ⟨(P.1 (Fin.natAdd n₁ j)).1 - n₁, _⟩)).1 - n₁ = j.1
           rw [hcast, P.2.1]; simp),
         fun j h => P.2.2 (Fin.natAdd n₁ j) (Fin.ext (by
           have hge := hpres2 j
           have hval : (P.1 (Fin.natAdd n₁ j)).1 - n₁ = j.1 := congr_arg Fin.val h
           simp only [Fin.val_natAdd]; omega))⟩
      refine ⟨(P₁, P₂), Finset.mem_univ _, Subtype.ext (Equiv.ext fun k => ?_)⟩
      by_cases hk : k.1 < n₁
      · apply Fin.ext; simp [joinPairing, dif_pos hk, P₁]
      · apply Fin.ext; simp [joinPairing, dif_neg hk, P₂]
        have hk' : (⟨n₁ + (k.1 - n₁), by omega⟩ : Fin (n₁ + n₂)) = k := Fin.ext (by dsimp only; omega)
        rw [hk']
        have hge := hpres2 ⟨k.1 - n₁, by omega⟩
        rw [show Fin.natAdd n₁ ⟨k.1 - n₁, by omega⟩ = k from hk'] at hge
        omega
    · intro ⟨P₁, P₂⟩ _
      rw [prod_joinPairing P₁ P₂ (fun a b => euclidProp2 hm (f_r r a) (f_r r b))]
      congr 1
      · refine Finset.prod_congr rfl fun e₁ _ => ?_
        simp [f_r, Fin.append_left]
      · refine Finset.prod_congr rfl fun e₂ _ => ?_
        simp [f_r, Fin.append_right, euclidProp2_trans_both hm]
  have hcross_zero (P : Pairing (n₁ + n₂)) (hP : P ∉ S_block) :
      Tendsto (fun r : ℝ => ∏ e : pairsOf P, euclidProp2 hm (f_r r e.1) (f_r r (P.1 e.1)))
        atTop (𝓝 0) := by
    have hex : ∃ i : Fin n₁, n₁ ≤ (P.1 (Fin.castAdd n₂ i)).1 := by
      have hnot : ¬ ∀ i : Fin n₁, (P.1 (Fin.castAdd n₂ i)).1 < n₁ := fun h =>
        hP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hnot; exact hnot
    obtain ⟨i₀, hi₀⟩ := hex
    let e₀ : pairsOf P := ⟨Fin.castAdd n₂ i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.lt_def.mpr (by simp; omega)⟩⟩
    have hfactor (e : pairsOf P) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, ‖euclidProp2 hm (f_r r e.1) (f_r r (P.1 e.1))‖ ≤ C := by
      by_cases h1 : e.1.1 < n₁
      · by_cases h2 : (P.1 e.1).1 < n₁
        · have he1 : f_r = fun r k => Fin.append f₁ (fun j => euclidTransTestFn (spatialShift r v) (f₂ j)) k := rfl
          let a₁ : Fin n₁ := ⟨e.1.1, h1⟩
          let a₂ : Fin n₁ := ⟨(P.1 e.1).1, h2⟩
          refine ⟨‖euclidProp2 hm (f₁ a₁) (f₁ a₂)‖, norm_nonneg _, fun r => le_of_eq (by
            have hfa : f_r r e.1 = f₁ a₁ := by
              have : e.1 = Fin.castAdd n₂ a₁ := Fin.ext rfl; rw [this]; simp [f_r, Fin.append_left]
            have hfb : f_r r (P.1 e.1) = f₁ a₂ := by
              have : P.1 e.1 = Fin.castAdd n₂ a₂ := Fin.ext rfl; rw [this]; simp [f_r, Fin.append_left]
            rw [hfa, hfb])⟩
        · let a₁ : Fin n₁ := ⟨e.1.1, h1⟩
          let b₂ : Fin n₂ := ⟨(P.1 e.1).1 - n₁, by omega⟩
          refine ⟨∫ p : Momentum, ‖euclidFourier1 (f₁ a₁) p * euclidFourier1 (f₂ b₂) (-p) * (euclidPropWeight m p : ℂ)‖,
            integral_nonneg fun _ => norm_nonneg _, fun r => ?_⟩
          have hfa : f_r r e.1 = f₁ a₁ := by
            have : e.1 = Fin.castAdd n₂ a₁ := Fin.ext rfl; rw [this]; simp [f_r, Fin.append_left]
          have hfb : f_r r (P.1 e.1) = euclidTransTestFn (spatialShift r v) (f₂ b₂) := by
            have : P.1 e.1 = Fin.natAdd n₁ b₂ := Fin.ext (by simp [b₂]; omega)
            rw [this]; simp [f_r, Fin.append_right]
          rw [hfa, hfb]; exact euclidProp2_trans_right_norm_le hm _ _ _
      · have h2 : ¬ (P.1 e.1).1 < n₁ := by
          have hlt := Fin.lt_def.mp (Finset.mem_filter.mp e.2).2; omega
        let b₁ : Fin n₂ := ⟨e.1.1 - n₁, by omega⟩
        let b₂ : Fin n₂ := ⟨(P.1 e.1).1 - n₁, by omega⟩
        refine ⟨‖euclidProp2 hm (f₂ b₁) (f₂ b₂)‖, norm_nonneg _, fun r => le_of_eq (by
          have hfa : f_r r e.1 = euclidTransTestFn (spatialShift r v) (f₂ b₁) := by
            have : e.1 = Fin.natAdd n₁ b₁ := Fin.ext (by simp [b₁]; omega)
            rw [this]; simp [f_r, Fin.append_right]
          have hfb : f_r r (P.1 e.1) = euclidTransTestFn (spatialShift r v) (f₂ b₂) := by
            have : P.1 e.1 = Fin.natAdd n₁ b₂ := Fin.ext (by simp [b₂]; omega)
            rw [this]; simp [f_r, Fin.append_right]
          rw [hfa, hfb, euclidProp2_trans_both hm])⟩
    choose Ce hCe_nn hCe using hfactor
    let Cprod : ℝ := ∏ e ∈ Finset.univ.erase e₀, Ce e
    have hCprod_nn : 0 ≤ Cprod := Finset.prod_nonneg fun e _ => hCe_nn e
    have h0_tend : Tendsto (fun r : ℝ => ‖euclidProp2 hm (f_r r e₀.1) (f_r r (P.1 e₀.1))‖) atTop (𝓝 0) := by
      let b₀ : Fin n₂ := ⟨(P.1 e₀.1).1 - n₁, by omega⟩
      have hfa (r : ℝ) : f_r r e₀.1 = f₁ i₀ := by simp [e₀, f_r, Fin.append_left]
      have hfb (r : ℝ) : f_r r (P.1 e₀.1) = euclidTransTestFn (spatialShift r v) (f₂ b₀) := by
        have hEq : P.1 e₀.1 = Fin.natAdd n₁ b₀ := Fin.ext (by simp [b₀, e₀]; omega)
        rw [hEq]; simp [f_r, Fin.append_right]
      simp_rw [hfa, hfb]
      simpa using (tendsto_euclidProp2_spatialShift_zero hm (f₁ i₀) (f₂ b₀) hv).norm
    refine squeeze_zero_norm (fun r => ?_) (by simpa using h0_tend.mul_const Cprod)
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun e _ => hCe e r) (norm_nonneg _)
  have hsplit (r : ℝ) :
      (freeEuclidScalarSystem hm).S (n₁ + n₂) (prodSchwartz (f_r r)) =
        ((freeEuclidScalarSystem hm).S n₁ (prodSchwartz f₁) *
          (freeEuclidScalarSystem hm).S n₂ (prodSchwartz f₂)) +
        ∑ P ∈ Finset.univ \ S_block, ∏ e : pairsOf P, euclidProp2 hm (f_r r e.1) (f_r r (P.1 e.1)) := by
    change freeEuclidSchwingerDist hm (n₁ + n₂) (prodSchwartz (f_r r)) = _
    rw [freeEuclidSchwingerDist_prodSchwartz, ← Finset.sum_sdiff (Finset.subset_univ S_block),
      add_comm, hblock_eq r]
  have hsum_zero : Tendsto (fun r : ℝ =>
      ∑ P ∈ Finset.univ \ S_block, ∏ e : pairsOf P, euclidProp2 hm (f_r r e.1) (f_r r (P.1 e.1)))
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ \ S_block) fun P hP =>
      hcross_zero P (Finset.mem_sdiff.mp hP).2
    simpa using h
  change Tendsto (fun r : ℝ => (freeEuclidScalarSystem hm).S (n₁ + n₂) (prodSchwartz (f_r r)))
    atTop (𝓝 ((freeEuclidScalarSystem hm).S n₁ (prodSchwartz f₁) *
      (freeEuclidScalarSystem hm).S n₂ (prodSchwartz f₂)))
  simp_rw [hsplit]
  simpa using tendsto_const_nhds.add hsum_zero

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
