/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.WordState4D

/-!
# Wightman Positive Definiteness from Osterwalder–Schrader Reflection Positivity

Proves Wightman positive definiteness of `osWightmanDist E` directly from `(E2)` reflection
positivity and the global holomorphic inner-product identity `inner_regStateShift4D_eq_bumpConv`:

1. `tendsto_inner_osWordState4D`: for any two Borchers words `w₁, w₂` and fixed `δ₁, δ₂ > 0`,
   the OS inner product `⟪osWordState4D E w₁ ε₁ _ δ₁, osWordState4D E w₂ ε₂ _ δ₂⟫_ℂ` converges
   to `wordEtaPairing E w₁ w₂ δ₁ δ₂` along any countably generated filter with `(ε₁, ε₂) → (0, 0)`.
2. `osWightmanDist_positivity`: for every finite linear combination of scalar Borchers words,
   the Wightman Gram quadratic form is real and nonnegative.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical InnerProductSpace

noncomputable section

/-! ### Measure-Preserving Seam Splitting -/

private def seamLeftEquiv (d₁ d₂ : ℕ) :
    {k : Fin ((d₁ + d₂ + 1) + 1) // k.1 ≤ d₁} ≃ Fin (d₁ + 1) where
  toFun k := ⟨d₁ - k.1.1, by have := k.2; omega⟩
  invFun i := ⟨⟨d₁ - i.1, by omega⟩, by dsimp; omega⟩
  left_inv := fun ⟨⟨k, hk⟩, hp⟩ => Subtype.ext (Fin.ext (by dsimp at hp ⊢; omega))
  right_inv := fun ⟨i, hi⟩ => Fin.ext (by dsimp; omega)

private def seamRightEquiv (d₁ d₂ : ℕ) :
    {k : Fin ((d₁ + d₂ + 1) + 1) // ¬ k.1 ≤ d₁} ≃ Fin (d₂ + 1) where
  toFun k := ⟨k.1.1 - (d₁ + 1), by have := k.1.2; have := k.2; omega⟩
  invFun j := ⟨⟨j.1 + (d₁ + 1), by omega⟩, by dsimp; omega⟩
  left_inv := fun ⟨⟨k, hk⟩, hp⟩ => Subtype.ext (Fin.ext (by dsimp at hp ⊢; omega))
  right_inv := fun ⟨j, hj⟩ => Fin.ext (by dsimp; omega)

private def seamSplitEquiv (d₁ d₂ : ℕ) :
    (Fin ((d₁ + d₂ + 1) + 1) → Momentum) ≃ᵐ
      ((Fin (d₁ + 1) → Momentum) × (Fin (d₂ + 1) → Momentum)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => Momentum) (fun k => k.1 ≤ d₁)).trans
    (MeasurableEquiv.prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => Momentum) (seamLeftEquiv d₁ d₂))
      (MeasurableEquiv.piCongrLeft (fun _ => Momentum) (seamRightEquiv d₁ d₂)))

private lemma measurePreserving_seamSplitEquiv (d₁ d₂ : ℕ) :
    MeasurePreserving (seamSplitEquiv d₁ d₂) volume (volume.prod volume) := by
  unfold seamSplitEquiv
  have h1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd
    (fun _ : Fin ((d₁ + d₂ + 1) + 1) => Momentum) (fun k => k.1 ≤ d₁)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => Momentum) (seamLeftEquiv d₁ d₂)) volume volume := by
    rw [volume_pi, volume_pi]; exact MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) _
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => Momentum) (seamRightEquiv d₁ d₂)) volume volume := by
    rw [volume_pi, volume_pi]; exact MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) _
  exact (h2.prod h3).comp h1

private lemma seamSplitEquiv_symm_apply (d₁ d₂ : ℕ)
    (x₁ : Fin (d₁ + 1) → Momentum) (x₂ : Fin (d₂ + 1) → Momentum) (k : Fin ((d₁ + d₂ + 1) + 1)) :
    (seamSplitEquiv d₁ d₂).symm (x₁, x₂) k =
      if h : k.1 ≤ d₁ then x₁ ⟨d₁ - k.1, by omega⟩ else x₂ ⟨k.1 - (d₁ + 1), by omega⟩ := by
  unfold seamSplitEquiv
  change (Equiv.piEquivPiSubtypeProd (fun k : Fin ((d₁ + d₂ + 1) + 1) => k.1 ≤ d₁)
      (fun _ => Momentum)).symm _ k = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with h
  · change (Equiv.piCongrLeft (fun _ => Momentum) (seamLeftEquiv d₁ d₂)).symm x₁ ⟨k, h⟩ = _
    rw [Equiv.piCongrLeft_symm_apply]; rfl
  · change (Equiv.piCongrLeft (fun _ => Momentum) (seamRightEquiv d₁ d₂)).symm x₂ ⟨k, h⟩ = _
    rw [Equiv.piCongrLeft_symm_apply]; rfl

/-! ### Small-Width Inner-Product Limits -/

private lemma wickOfRightPolytube_tuple (d : ℕ) (δ : ℝ) (x : Fin (d + 1) → Momentum) :
    wickOfRightPolytube d (tupleTimeCoord δ x) (tupleSpaceCoord x) =
      ofRealConfig (fun j => x j.succ - x j.castSucc) + I • ofRealConfig (fun _ => ![δ, 0, 0, 0]) := by
  ext j μ; refine Fin.cases ?_ (fun b => ?_) μ
  · simp only [wickOfRightPolytube, tupleTimeCoord, ofRealConfig, ofRealVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.cons_val_zero]
    ring_nf; rw [Complex.I_sq]; ring
  · fin_cases b <;> simp [wickOfRightPolytube, tupleSpaceCoord, ofRealConfig, ofRealVec]

private lemma tendsto_inner_osVac_osTupleState4D (E : OS1975SchwingerSystem4D) (d : ℕ)
    (f : Fin (d + 1) → TestFn4D) {δ : ℝ} (hδ : 0 < δ)
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {ε : α → ℝ}
    (hε : ∀ a, 0 < ε a) (hε1 : ∀ a, ε a ≤ 1) (hlim : Tendsto ε l (𝓝 0)) :
    Tendsto (fun a => ⟪osVac1975 E, osTupleState4D E d f (ε a) (hε a) δ⟫_ℂ) l
      (𝓝 (tubeLaplaceEtaVal (osWightmanDiff4D E d) (fun _ => ![δ, 0, 0, 0])
        (fun _ => timeVec_mem_closedForwardCone hδ.le) (diffMarginal d (prodSchwartz f)))) := by
  have heq_a (a : α) : ⟪osVac1975 E, osTupleState4D E d f (ε a) (hε a) δ⟫_ℂ =
      ∫ x : Fin (d + 1) → Momentum, (∏ k : Fin (d + 1), f k (x k)) *
        bumpConvTube4D E d (fun _ => ε a) (fun _ => hε a) (tupleTimeCoord δ x) (tupleSpaceCoord x) := by
    change (innerSL ℂ (osVac1975 E)) (osTupleState4D E d f (ε a) (hε a) δ) = _
    unfold osTupleState4D
    rw [← (innerSL ℂ (osVac1975 E)).integral_comp_comm (integrable_osTupleState4D_integrand E d f (hε a) (hε1 a) hδ)]
    exact integral_congr_ae (ae_of_all _ fun x => by
      change ⟪osVac1975 E, (∏ k : Fin (d + 1), f k (x k)) • _⟫_ℂ = _
      rw [inner_smul_right, inner_osVac_regStateShift4D_eq_bumpConv E d (hε a) (hε1 a)
        (by simp; linarith) _ (tupleTimeCoord_mem_rightPolytube hδ x)])
  simp_rw [heq_a]
  rw [← integral_prod_tubeLaplace_eq_etaVal E f (fun _ => timeVec_mem_forwardCone hδ)]
  simp_rw [← wickOfRightPolytube_tuple d δ]
  obtain ⟨C₀, P₀, Q₀, hC₀_nn, hbd⟩ := norm_bumpConvTube4D_le E d
  let M : ℝ := C₀ * (3 + δ + 4) ^ P₀ * (1 + (min δ 1)⁻¹) ^ Q₀
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun x : Fin (d + 1) → Momentum => M * ((1 + ‖x‖) ^ P₀ * ‖prodSchwartz f x‖))
    ?_ ?_ ((integrable_pow_one_add_mul_prodSchwartz f P₀).const_mul M) ?_
  · refine Filter.Eventually.of_forall fun a => ?_
    have heq_f : (fun x : Fin (d + 1) → Momentum => (∏ k : Fin (d + 1), f k (x k)) *
        bumpConvTube4D E d (fun _ => ε a) (fun _ => hε a) (tupleTimeCoord δ x) (tupleSpaceCoord x)) =
        fun x => ⟪osVac1975 E, (∏ k : Fin (d + 1), f k (x k)) •
          regStateShift4D E d (ε a) (hε a) ((δ / 2 : ℂ) - I * (x 0 0 : ℂ))
            (fun b => x 0 b.succ) (tupleTimeCoord δ x) (tupleSpaceCoord x)⟫_ℂ := funext fun x => by
      rw [inner_smul_right, inner_osVac_regStateShift4D_eq_bumpConv E d (hε a) (hε1 a)
        (by simp; linarith) _ (tupleTimeCoord_mem_rightPolytube hδ x)]
    rw [heq_f]
    exact ((innerSL ℂ (osVac1975 E)).continuous.comp
      ((continuous_finsetProd _ fun k _ => (f k).continuous.comp (continuous_apply k)).smul
        (continuous_regStateShift4D_tuple E d (hε a) (hε1 a) hδ))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun a => ae_of_all _ fun x => ?_
    rw [norm_mul]
    have h3 : 3 + ‖tupleTimeCoord δ x‖ + ‖tupleSpaceCoord x‖ ≤ (3 + δ + 4) * (1 + ‖x‖) := by
      have := norm_tupleTimeCoord_le hδ x; have := norm_tupleSpaceCoord_le x; nlinarith [norm_nonneg x, hδ]
    have hb := hbd (fun _ => hε a) (fun _ => hε1 a) (tupleTimeCoord_mem_rightPolytube hδ x)
      (tupleSpaceCoord x) hδ (fun j => (tupleTimeCoord_re δ x j).ge)
    calc ‖∏ k : Fin (d + 1), f k (x k)‖ * _
        ≤ ‖prodSchwartz f x‖ * (C₀ * ((3 + δ + 4) * (1 + ‖x‖)) ^ P₀ * (1 + (min δ 1)⁻¹) ^ Q₀) :=
          mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 P₀) hC₀_nn) (by positivity)))
            (norm_nonneg _)
      _ = M * ((1 + ‖x‖) ^ P₀ * ‖prodSchwartz f x‖) := by dsimp only [M]; rw [mul_pow]; ring
  · exact ae_of_all _ fun x => Tendsto.const_mul _
      (tendsto_bumpConvTube4D E d (tupleTimeCoord_mem_rightPolytube hδ x) (tupleSpaceCoord x)
        (fun a _ => hε a) (tendsto_pi_nhds.mpr fun _ => hlim))

private lemma tendsto_inner_osTupleState4D_osTupleState4D (E : OS1975SchwingerSystem4D)
    {d₁ d₂ : ℕ} (f₁ : Fin (d₁ + 1) → TestFn4D) (f₂ : Fin (d₂ + 1) → TestFn4D)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {ε₁ ε₂ : α → ℝ}
    (hε₁ : ∀ a, 0 < ε₁ a) (hε₁1 : ∀ a, ε₁ a ≤ 1)
    (hε₂ : ∀ a, 0 < ε₂ a) (hε₂1 : ∀ a, ε₂ a ≤ 1)
    (hlim₁ : Tendsto ε₁ l (𝓝 0)) (hlim₂ : Tendsto ε₂ l (𝓝 0)) :
    Tendsto (fun a => ⟪osTupleState4D E d₁ f₁ (ε₁ a) (hε₁ a) δ₁,
        osTupleState4D E d₂ f₂ (ε₂ a) (hε₂ a) δ₂⟫_ℂ) l
      (𝓝 (tubeLaplaceEtaVal (osWightmanDiff4D E (d₁ + d₂ + 1)) (seamShiftEta d₁ d₂ δ₁ δ₂)
        (seamShiftEta_mem_closedForwardCone d₁ d₂ hδ₁.le hδ₂.le)
        (diffMarginal (d₁ + d₂ + 1) (prodSchwartz (seamTuple f₁ f₂))))) := by
  let m := d₁ + d₂ + 1
  let δm : ℝ := min δ₁ δ₂
  have hδm : 0 < δm := lt_min hδ₁ hδ₂
  let wJoin (x₁ : Fin (d₁ + 1) → Momentum) (x₂ : Fin (d₂ + 1) → Momentum) : Fin m → ℂ :=
    seamJoinTime d₁ d₂
      (star ((δ₁ / 2 : ℂ) - I * (x₁ 0 0 : ℂ)) + ((δ₂ / 2 : ℂ) - I * (x₂ 0 0 : ℂ)))
      (fun j => star (tupleTimeCoord δ₁ x₁ j)) (tupleTimeCoord δ₂ x₂)
  let yJoin (x₁ : Fin (d₁ + 1) → Momentum) (x₂ : Fin (d₂ + 1) → Momentum) : Fin m → Fin 3 → ℝ :=
    seamJoinSpace d₁ d₂ ((fun b => x₂ 0 b.succ) - (fun b => x₁ 0 b.succ))
      (tupleSpaceCoord x₁) (tupleSpaceCoord x₂)
  have hwJoin_re (x₁ : Fin (d₁ + 1) → Momentum) (x₂ : Fin (d₂ + 1) → Momentum) (j : Fin m) :
      δm ≤ (wJoin x₁ x₂ j).re := by
    dsimp only [wJoin]; unfold seamJoinTime; split_ifs
    · simp [tupleTimeCoord, δm]
    · have hre : (star ((δ₁ / 2 : ℂ) - I * (x₁ 0 0 : ℂ)) + ((δ₂ / 2 : ℂ) - I * (x₂ 0 0 : ℂ))).re = (δ₁ + δ₂) / 2 := by
        simp; ring
      rw [hre]; dsimp only [δm]; linarith [min_le_left δ₁ δ₂, min_le_right δ₁ δ₂]
    · simp [tupleTimeCoord, δm]
  obtain ⟨C₀, P₀, Q₀, hC₀_nn, hbd⟩ := norm_bumpConvTube4D_le E m
  let M : ℝ := C₀ * (3 + (δ₁ + δ₂) + 4) ^ P₀ * (1 + (min δm 1)⁻¹) ^ Q₀
  have hnorm_bump (a : α) (x₁ : Fin (d₁ + 1) → Momentum) (x₂ : Fin (d₂ + 1) → Momentum) :
      ‖bumpConvTube4D E m (seamEps d₁ d₂ (ε₁ a) (ε₂ a)) (seamEps_pos (hε₁ a) (hε₂ a))
        (wJoin x₁ x₂) (yJoin x₁ x₂)‖ ≤ M * (1 + ‖x₁‖) ^ P₀ * (1 + ‖x₂‖) ^ P₀ := by
    have hε_le1 : ∀ k, seamEps d₁ d₂ (ε₁ a) (ε₂ a) k ≤ 1 := fun k => by
      unfold seamEps; split_ifs; exact hε₁1 a; exact hε₂1 a
    have hnw : ‖wJoin x₁ x₂‖ ≤ (δ₁ + δ₂) + 2 * (‖x₁‖ + ‖x₂‖) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
        dsimp only [wJoin]; unfold seamJoinTime; split_ifs
        · rw [norm_star]; linarith [(norm_le_pi_norm (tupleTimeCoord δ₁ x₁) ⟨d₁ - 1 - j.1, by omega⟩).trans (norm_tupleTimeCoord_le hδ₁ x₁), norm_nonneg x₂, hδ₂]
        · have h1 : star ((δ₁ / 2 : ℂ) - I * (x₁ 0 0 : ℂ)) + ((δ₂ / 2 : ℂ) - I * (x₂ 0 0 : ℂ)) =
              (((δ₁ + δ₂) / 2 : ℝ) : ℂ) - I * ((x₂ 0 0 - x₁ 0 0 : ℝ) : ℂ) := by
            simp only [map_sub, map_div₀, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
              map_ofNat]; push_cast; ring
          rw [h1]
          have ha1 : |x₁ 0 0| ≤ ‖x₁‖ := (show |x₁ 0 0| ≤ ‖x₁ 0‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ 0) 0).trans (norm_le_pi_norm x₁ 0)
          have ha2 : |x₂ 0 0| ≤ ‖x₂‖ := (show |x₂ 0 0| ≤ ‖x₂ 0‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₂ 0) 0).trans (norm_le_pi_norm x₂ 0)
          calc ‖(((δ₁ + δ₂) / 2 : ℝ) : ℂ) - I * ((x₂ 0 0 - x₁ 0 0 : ℝ) : ℂ)‖
              ≤ ‖(((δ₁ + δ₂) / 2 : ℝ) : ℂ)‖ + ‖I * ((x₂ 0 0 - x₁ 0 0 : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ = (δ₁ + δ₂) / 2 + |x₂ 0 0 - x₁ 0 0| := by
                rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ (δ₁ + δ₂) + 2 * (‖x₁‖ + ‖x₂‖) := by linarith [abs_sub (x₂ 0 0) (x₁ 0 0), norm_nonneg x₁, norm_nonneg x₂, hδ₁, hδ₂]
        · linarith [(norm_le_pi_norm (tupleTimeCoord δ₂ x₂) ⟨j.1 - d₁ - 1, by omega⟩).trans (norm_tupleTimeCoord_le hδ₂ x₂), norm_nonneg x₁, hδ₁]
    have hny : ‖yJoin x₁ x₂‖ ≤ 2 * (‖x₁‖ + ‖x₂‖) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b => by
          dsimp only [yJoin]; unfold seamJoinSpace; split_ifs
          · rw [Pi.neg_apply, norm_neg]
            linarith [((norm_le_pi_norm (tupleSpaceCoord x₁ ⟨d₁ - 1 - j.1, by omega⟩) b).trans
              (norm_le_pi_norm (tupleSpaceCoord x₁) _)).trans (norm_tupleSpaceCoord_le x₁), norm_nonneg x₂]
          · change |x₂ 0 b.succ - x₁ 0 b.succ| ≤ _
            have ha1 : |x₁ 0 b.succ| ≤ ‖x₁‖ := (show |x₁ 0 b.succ| ≤ ‖x₁ 0‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ 0) b.succ).trans (norm_le_pi_norm x₁ 0)
            have ha2 : |x₂ 0 b.succ| ≤ ‖x₂‖ := (show |x₂ 0 b.succ| ≤ ‖x₂ 0‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₂ 0) b.succ).trans (norm_le_pi_norm x₂ 0)
            linarith [abs_sub (x₂ 0 b.succ) (x₁ 0 b.succ), norm_nonneg x₁, norm_nonneg x₂]
          · linarith [((norm_le_pi_norm (tupleSpaceCoord x₂ ⟨j.1 - d₁ - 1, by omega⟩) b).trans
              (norm_le_pi_norm (tupleSpaceCoord x₂) _)).trans (norm_tupleSpaceCoord_le x₂), norm_nonneg x₁]
    have h3 : 3 + ‖wJoin x₁ x₂‖ + ‖yJoin x₁ x₂‖ ≤ (3 + (δ₁ + δ₂) + 4) * ((1 + ‖x₁‖) * (1 + ‖x₂‖)) := by
      have hprod : 1 + ‖x₁‖ + ‖x₂‖ ≤ (1 + ‖x₁‖) * (1 + ‖x₂‖) := by nlinarith [norm_nonneg x₁, norm_nonneg x₂]
      nlinarith [norm_nonneg x₁, norm_nonneg x₂, hδ₁, hδ₂]
    have hb := hbd (seamEps_pos (hε₁ a) (hε₂ a)) hε_le1 (fun j => lt_of_lt_of_le hδm (hwJoin_re x₁ x₂ j))
      (yJoin x₁ x₂) hδm (hwJoin_re x₁ x₂)
    calc _ ≤ C₀ * ((3 + (δ₁ + δ₂) + 4) * ((1 + ‖x₁‖) * (1 + ‖x₂‖))) ^ P₀ * (1 + (min δm 1)⁻¹) ^ Q₀ :=
          hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h3 P₀) hC₀_nn) (by positivity))
      _ = M * (1 + ‖x₁‖) ^ P₀ * (1 + ‖x₂‖) ^ P₀ := by dsimp only [M]; rw [mul_pow, mul_pow]; ring
  have hdom_prod : Integrable (fun p : (Fin (d₁ + 1) → Momentum) × (Fin (d₂ + 1) → Momentum) =>
      M * ((1 + ‖p.1‖) ^ P₀ * ‖prodSchwartz f₁ p.1‖) * ((1 + ‖p.2‖) ^ P₀ * ‖prodSchwartz f₂ p.2‖))
      (volume.prod volume) := by
    have h1 := ((integrable_pow_one_add_mul_prodSchwartz f₁ P₀).const_mul M).mul_prod
      (integrable_pow_one_add_mul_prodSchwartz f₂ P₀)
    simpa [mul_assoc] using h1
  have hcont_a (a : α) : Continuous (fun p : (Fin (d₁ + 1) → Momentum) × (Fin (d₂ + 1) → Momentum) =>
      star (∏ k : Fin (d₁ + 1), f₁ k (p.1 k)) * (∏ k : Fin (d₂ + 1), f₂ k (p.2 k)) *
        bumpConvTube4D E m (seamEps d₁ d₂ (ε₁ a) (ε₂ a)) (seamEps_pos (hε₁ a) (hε₂ a))
          (wJoin p.1 p.2) (yJoin p.1 p.2)) := by
    have heq : (fun p : (Fin (d₁ + 1) → Momentum) × (Fin (d₂ + 1) → Momentum) =>
        star (∏ k : Fin (d₁ + 1), f₁ k (p.1 k)) * (∏ k : Fin (d₂ + 1), f₂ k (p.2 k)) *
          bumpConvTube4D E m (seamEps d₁ d₂ (ε₁ a) (ε₂ a)) (seamEps_pos (hε₁ a) (hε₂ a))
            (wJoin p.1 p.2) (yJoin p.1 p.2)) =
        fun p => ⟪(∏ k : Fin (d₁ + 1), f₁ k (p.1 k)) •
            regStateShift4D E d₁ (ε₁ a) (hε₁ a) ((δ₁ / 2 : ℂ) - I * (p.1 0 0 : ℂ))
              (fun b => p.1 0 b.succ) (tupleTimeCoord δ₁ p.1) (tupleSpaceCoord p.1),
          (∏ k : Fin (d₂ + 1), f₂ k (p.2 k)) •
            regStateShift4D E d₂ (ε₂ a) (hε₂ a) ((δ₂ / 2 : ℂ) - I * (p.2 0 0 : ℂ))
              (fun b => p.2 0 b.succ) (tupleTimeCoord δ₂ p.2) (tupleSpaceCoord p.2)⟫_ℂ := funext fun ⟨x₁, x₂⟩ => by
      rw [inner_smul_left, inner_smul_right, ← mul_assoc,
        inner_regStateShift4D_eq_bumpConv E (hε₁ a) (hε₁1 a) (hε₂ a) (hε₂1 a)
          (by simp; linarith) (by simp; linarith) _ _
          (tupleTimeCoord_mem_rightPolytube hδ₁ x₁) (tupleTimeCoord_mem_rightPolytube hδ₂ x₂)]
      rfl
    rw [heq]
    exact continuous_inner.comp
      (((continuous_finsetProd _ fun k _ => (f₁ k).continuous.comp ((continuous_apply k).comp continuous_fst)).smul
        ((continuous_regStateShift4D_tuple E d₁ (hε₁ a) (hε₁1 a) hδ₁).comp continuous_fst)).prodMk
       ((continuous_finsetProd _ fun k _ => (f₂ k).continuous.comp ((continuous_apply k).comp continuous_snd)).smul
        ((continuous_regStateShift4D_tuple E d₂ (hε₂ a) (hε₂1 a) hδ₂).comp continuous_snd)))
  have heq_a (a : α) : ⟪osTupleState4D E d₁ f₁ (ε₁ a) (hε₁ a) δ₁,
      osTupleState4D E d₂ f₂ (ε₂ a) (hε₂ a) δ₂⟫_ℂ =
      ∫ p : (Fin (d₁ + 1) → Momentum) × (Fin (d₂ + 1) → Momentum),
        star (∏ k : Fin (d₁ + 1), f₁ k (p.1 k)) * (∏ k : Fin (d₂ + 1), f₂ k (p.2 k)) *
          bumpConvTube4D E m (seamEps d₁ d₂ (ε₁ a) (ε₂ a)) (seamEps_pos (hε₁ a) (hε₂ a))
            (wJoin p.1 p.2) (yJoin p.1 p.2) ∂(volume.prod volume) := by
    have hint_p : Integrable (fun p : (Fin (d₁ + 1) → Momentum) × (Fin (d₂ + 1) → Momentum) =>
        star (∏ k : Fin (d₁ + 1), f₁ k (p.1 k)) * (∏ k : Fin (d₂ + 1), f₂ k (p.2 k)) *
          bumpConvTube4D E m (seamEps d₁ d₂ (ε₁ a) (ε₂ a)) (seamEps_pos (hε₁ a) (hε₂ a))
            (wJoin p.1 p.2) (yJoin p.1 p.2)) (volume.prod volume) := by
      refine hdom_prod.mono' (hcont_a a).aestronglyMeasurable (ae_of_all _ fun ⟨x₁, x₂⟩ => ?_)
      rw [norm_mul, norm_mul, norm_star]
      calc ‖∏ k : Fin (d₁ + 1), f₁ k (x₁ k)‖ * ‖∏ k : Fin (d₂ + 1), f₂ k (x₂ k)‖ * _
          ≤ ‖prodSchwartz f₁ x₁‖ * ‖prodSchwartz f₂ x₂‖ * (M * (1 + ‖x₁‖) ^ P₀ * (1 + ‖x₂‖) ^ P₀) :=
            mul_le_mul_of_nonneg_left (hnorm_bump a x₁ x₂) (by positivity)
        _ = M * ((1 + ‖x₁‖) ^ P₀ * ‖prodSchwartz f₁ x₁‖) * ((1 + ‖x₂‖) ^ P₀ * ‖prodSchwartz f₂ x₂‖) := by ring
    rw [MeasureTheory.integral_prod_symm _ hint_p]
    set v₁ := osTupleState4D E d₁ f₁ (ε₁ a) (hε₁ a) δ₁
    change (innerSL ℂ v₁) (osTupleState4D E d₂ f₂ (ε₂ a) (hε₂ a) δ₂) = _
    rw [show osTupleState4D E d₂ f₂ (ε₂ a) (hε₂ a) δ₂ = ∫ x : Fin (d₂ + 1) → Momentum,
        (∏ k : Fin (d₂ + 1), f₂ k (x k)) •
          regStateShift4D E d₂ (ε₂ a) (hε₂ a) ((δ₂ / 2 : ℂ) - I * (x 0 0 : ℂ))
            (fun b => x 0 b.succ) (tupleTimeCoord δ₂ x) (tupleSpaceCoord x) from rfl]
    rw [← (innerSL ℂ v₁).integral_comp_comm (integrable_osTupleState4D_integrand E d₂ f₂ (hε₂ a) (hε₂1 a) hδ₂)]
    refine integral_congr_ae (ae_of_all _ fun x₂ => ?_)
    change ⟪v₁, (∏ k : Fin (d₂ + 1), f₂ k (x₂ k)) • _⟫_ℂ = _
    rw [inner_smul_right, ← inner_conj_symm]
    set v₂ := regStateShift4D E d₂ (ε₂ a) (hε₂ a) ((δ₂ / 2 : ℂ) - I * (x₂ 0 0 : ℂ))
      (fun b => x₂ 0 b.succ) (tupleTimeCoord δ₂ x₂) (tupleSpaceCoord x₂)
    have hv1 : ⟪v₂, v₁⟫_ℂ =
        ∫ x₁ : Fin (d₁ + 1) → Momentum, (∏ k : Fin (d₁ + 1), f₁ k (x₁ k)) *
          ⟪v₂, regStateShift4D E d₁ (ε₁ a) (hε₁ a) ((δ₁ / 2 : ℂ) - I * (x₁ 0 0 : ℂ))
            (fun b => x₁ 0 b.succ) (tupleTimeCoord δ₁ x₁) (tupleSpaceCoord x₁)⟫_ℂ := by
      change (innerSL ℂ v₂) (osTupleState4D E d₁ f₁ (ε₁ a) (hε₁ a) δ₁) = _
      unfold osTupleState4D
      rw [← (innerSL ℂ v₂).integral_comp_comm (integrable_osTupleState4D_integrand E d₁ f₁ (hε₁ a) (hε₁1 a) hδ₁)]
      exact integral_congr_ae (ae_of_all _ fun x₁ => by
        change ⟪v₂, (∏ k : Fin (d₁ + 1), f₁ k (x₁ k)) • _⟫_ℂ = _; rw [inner_smul_right])
    rw [hv1, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
    dsimp only
    rw [map_mul, inner_conj_symm, ← Complex.star_def,
      inner_regStateShift4D_eq_bumpConv E (hε₁ a) (hε₁1 a) (hε₂ a) (hε₂1 a)
        (by simp; linarith) (by simp; linarith) _ _
        (tupleTimeCoord_mem_rightPolytube hδ₁ x₁) (tupleTimeCoord_mem_rightPolytube hδ₂ x₂)]
    dsimp only [wJoin, yJoin]; ring
  simp_rw [heq_a]
  have htarget : tubeLaplaceEtaVal (osWightmanDiff4D E m) (seamShiftEta d₁ d₂ δ₁ δ₂)
        (seamShiftEta_mem_closedForwardCone d₁ d₂ hδ₁.le hδ₂.le)
        (diffMarginal m (prodSchwartz (seamTuple f₁ f₂))) =
      ∫ p : (Fin (d₁ + 1) → Momentum) × (Fin (d₂ + 1) → Momentum),
        star (∏ k : Fin (d₁ + 1), f₁ k (p.1 k)) * (∏ k : Fin (d₂ + 1), f₂ k (p.2 k)) *
          tubeLaplace m (osWightmanDiff4D E m) (wickOfRightPolytube m (wJoin p.1 p.2) (yJoin p.1 p.2))
        ∂(volume.prod volume) := by
    rw [← integral_prod_tubeLaplace_eq_etaVal E (seamTuple f₁ f₂) (seamShiftEta_mem_forwardCone d₁ d₂ hδ₁ hδ₂)]
    have hmp := (measurePreserving_seamSplitEquiv d₁ d₂).symm (seamSplitEquiv d₁ d₂)
    rw [← hmp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun ⟨x₁, x₂⟩ => ?_)
    dsimp only
    set z := (seamSplitEquiv d₁ d₂).symm (x₁, x₂)
    have hprod_eq : (∏ k : Fin ((d₁ + d₂ + 1) + 1), seamTuple f₁ f₂ k (z k)) =
        star (∏ k : Fin (d₁ + 1), f₁ k (x₁ k)) * (∏ k : Fin (d₂ + 1), f₂ k (x₂ k)) := by
      have hsplit : (Finset.univ : Finset (Fin ((d₁ + d₂ + 1) + 1))) =
          Finset.univ.filter (fun k : Fin ((d₁ + d₂ + 1) + 1) => k.1 ≤ d₁) ∪
          Finset.univ.filter (fun k : Fin ((d₁ + d₂ + 1) + 1) => ¬ k.1 ≤ d₁) := by
        ext k; simp; omega
      rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      · rw [Complex.star_def, map_prod]
        refine Finset.prod_bij (fun k hk => (⟨d₁ - k.1, by simp at hk; omega⟩ : Fin (d₁ + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ heq => by
            simp at hk₁ hk₂; have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
          (fun i _ => ⟨⟨d₁ - i.1, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)
          (fun k hk => by
            simp at hk; dsimp only [z]; rw [seamSplitEquiv_symm_apply, dif_pos hk]
            unfold seamTuple; rw [dif_pos hk]; rfl)
      · refine Finset.prod_bij (fun k hk => (⟨k.1 - (d₁ + 1), by simp at hk; omega⟩ : Fin (d₂ + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun k₁ hk₁ k₂ hk₂ heq => by
            simp at hk₁ hk₂; have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
          (fun i _ => ⟨⟨i.1 + (d₁ + 1), by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
          (fun k hk => by
            simp at hk; dsimp only [z]; rw [seamSplitEquiv_symm_apply, dif_neg (by omega)]
            unfold seamTuple; rw [dif_neg (by omega)])
    rw [hprod_eq]
    refine congrArg (_ * tubeLaplace m (osWightmanDiff4D E m) ·) ?_
    ext j μ
    have hz_diff (j : Fin m) : z j.succ - z j.castSucc =
        if h1 : j.1 < d₁ then
          x₁ (⟨d₁ - 1 - j.1, by omega⟩ : Fin d₁).castSucc - x₁ (⟨d₁ - 1 - j.1, by omega⟩ : Fin d₁).succ
        else if h2 : j.1 = d₁ then x₂ 0 - x₁ 0
        else x₂ (⟨j.1 - d₁ - 1, by omega⟩ : Fin d₂).succ - x₂ (⟨j.1 - d₁ - 1, by omega⟩ : Fin d₂).castSucc := by
      dsimp only [z]; rw [seamSplitEquiv_symm_apply, seamSplitEquiv_symm_apply]
      by_cases h1 : j.1 < d₁
      · rw [dif_pos (show j.succ.1 ≤ d₁ by simp; omega), dif_pos (show j.castSucc.1 ≤ d₁ by simp; omega), dif_pos h1]
        congr 2 <;> exact Fin.ext (by simp; omega)
      · by_cases h2 : j.1 = d₁
        · rw [dif_neg (show ¬ j.succ.1 ≤ d₁ by simp; omega), dif_pos (show j.castSucc.1 ≤ d₁ by simp; omega),
            dif_neg h1, dif_pos h2]
          congr 2 <;> exact Fin.ext (by simp; omega)
        · rw [dif_neg (show ¬ j.succ.1 ≤ d₁ by simp; omega), dif_neg (show ¬ j.castSucc.1 ≤ d₁ by simp; omega),
            dif_neg h1, dif_neg h2]
          congr 2; exact Fin.ext (by simp; omega)
    refine Fin.cases ?_ (fun b => ?_) μ
    · change (((z j.succ - z j.castSucc) 0 : ℝ) : ℂ) + I * ((seamShiftEta d₁ d₂ δ₁ δ₂ j 0 : ℝ) : ℂ) =
        I * wJoin x₁ x₂ j
      rw [hz_diff j]; dsimp only [wJoin]; unfold seamShiftEta seamJoinTime
      split_ifs <;> (simp only [tupleTimeCoord, map_sub, map_div₀, map_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.conj_I, map_ofNat, Matrix.cons_val_zero, Pi.sub_apply]; push_cast; ring_nf; rw [Complex.I_sq]; ring)
    · have hlhs : (ofRealConfig (fun j => z j.succ - z j.castSucc) +
          I • ofRealConfig (seamShiftEta d₁ d₂ δ₁ δ₂)) j b.succ = (((z j.succ - z j.castSucc) b.succ : ℝ) : ℂ) := by
        unfold seamShiftEta; fin_cases b <;> simp [ofRealConfig, ofRealVec]
      have hrhs : wickOfRightPolytube m (wJoin x₁ x₂) (yJoin x₁ x₂) j b.succ = ((yJoin x₁ x₂ j b : ℝ) : ℂ) := by
        fin_cases b <;> rfl
      rw [hlhs, hrhs]; congr 1; rw [hz_diff j]; dsimp only [yJoin]; unfold seamJoinSpace
      split_ifs <;> (simp only [tupleSpaceCoord, Pi.neg_apply, Pi.sub_apply]; try ring)
  rw [htarget]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence _
    (Filter.Eventually.of_forall fun a => (hcont_a a).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun a => ae_of_all _ fun ⟨x₁, x₂⟩ => by
      rw [norm_mul, norm_mul, norm_star]
      calc ‖∏ k : Fin (d₁ + 1), f₁ k (x₁ k)‖ * ‖∏ k : Fin (d₂ + 1), f₂ k (x₂ k)‖ * _
          ≤ ‖prodSchwartz f₁ x₁‖ * ‖prodSchwartz f₂ x₂‖ * (M * (1 + ‖x₁‖) ^ P₀ * (1 + ‖x₂‖) ^ P₀) :=
            mul_le_mul_of_nonneg_left (hnorm_bump a x₁ x₂) (by positivity)
        _ = _ := by ring)
    hdom_prod (ae_of_all _ fun ⟨x₁, x₂⟩ => Tendsto.const_mul _ ?_)
  exact tendsto_bumpConvTube4D E m (fun j => lt_of_lt_of_le hδm (hwJoin_re x₁ x₂ j)) (yJoin x₁ x₂)
    (fun a => seamEps_pos (hε₁ a) (hε₂ a))
    (tendsto_pi_nhds.mpr fun k => by unfold seamEps; split_ifs; exact hlim₁; exact hlim₂)

/-- For any two Borchers words `w₁, w₂` and fixed `δ₁, δ₂ > 0`, the OS inner product of their
regularized smeared states converges to `wordEtaPairing E w₁ w₂` as `(ε₁, ε₂) → (0⁺, 0⁺)`. -/
theorem tendsto_inner_osWordState4D (E : OS1975SchwingerSystem4D) (w₁ w₂ : ScalarWord)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {ε₁ ε₂ : α → ℝ}
    (hε₁ : ∀ a, 0 < ε₁ a) (hε₁1 : ∀ a, ε₁ a ≤ 1)
    (hε₂ : ∀ a, 0 < ε₂ a) (hε₂1 : ∀ a, ε₂ a ≤ 1)
    (hlim₁ : Tendsto ε₁ l (𝓝 0)) (hlim₂ : Tendsto ε₂ l (𝓝 0)) :
    Tendsto (fun a => ⟪osWordState4D E w₁ (ε₁ a) (hε₁ a) δ₁,
        osWordState4D E w₂ (ε₂ a) (hε₂ a) δ₂⟫_ℂ) l
      (𝓝 (wordEtaPairing E w₁ w₂ hδ₁.le hδ₂.le)) := by
  cases w₁ with
  | nil =>
    cases w₂ with
    | nil =>
      simp only [osWordState4D, osVac1975, osWordSingle1975, osEmbed1975_inner, osInner1975_single_single,
        star_one, one_mul, wordEtaPairing, E.evalOrderedPair_nil]
      exact tendsto_const_nhds
    | cons g₀ rest₂ =>
      exact tendsto_inner_osVac_osTupleState4D E rest₂.length _ hδ₂ hε₂ hε₂1 hlim₂
  | cons f₀ rest₁ =>
    cases w₂ with
    | nil =>
      let f₁ : Fin (rest₁.length + 1) → TestFn4D := fun k => (f₀ :: rest₁)[k.1]'k.2
      have hconj (a : α) : ⟪osWordState4D E (f₀ :: rest₁) (ε₁ a) (hε₁ a) δ₁,
          osWordState4D E [] (ε₂ a) (hε₂ a) δ₂⟫_ℂ =
          star ⟪osVac1975 E, osTupleState4D E rest₁.length f₁ (ε₁ a) (hε₁ a) δ₁⟫_ℂ :=
        (inner_conj_symm _ _).symm
      simp_rw [hconj]
      have hstar := (continuous_star.tendsto _).comp
        (tendsto_inner_osVac_osTupleState4D E rest₁.length f₁ hδ₁ hε₁ hε₁1 hlim₁)
      suffices heq : star (tubeLaplaceEtaVal (osWightmanDiff4D E rest₁.length) (fun _ => ![δ₁, 0, 0, 0])
          (fun _ => timeVec_mem_closedForwardCone hδ₁.le) (diffMarginal rest₁.length (prodSchwartz f₁))) =
          wordEtaPairing E (f₀ :: rest₁) [] hδ₁.le hδ₂.le by rwa [heq] at hstar
      rw [← integral_prod_tubeLaplace_eq_etaVal E f₁ (fun _ => timeVec_mem_forwardCone hδ₁)]
      simp only [wordEtaPairing]
      rw [← integral_prod_tubeLaplace_eq_etaVal E (fun k => conjTestFn (f₁ (Fin.rev k)))
        (fun _ => timeVec_mem_forwardCone hδ₁)]
      simp_rw [← wickOfRightPolytube_tuple rest₁.length δ₁]
      rw [Complex.star_def, ← integral_conj]
      have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (rest₁.length + 1) => Momentum)
          (Fin.revPerm (n := rest₁.length + 1))) volume volume := by
        rw [volume_pi]
        exact MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) _
      rw [← hmp.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hpi (k : Fin (rest₁.length + 1)) :
          MeasurableEquiv.piCongrLeft (fun _ : Fin (rest₁.length + 1) => Momentum)
            (Fin.revPerm (n := rest₁.length + 1)) x k = x (Fin.rev k) := by
        change Equiv.piCongrLeft (fun _ : Fin (rest₁.length + 1) => Momentum)
          (Fin.revPerm (n := rest₁.length + 1)) x k = _
        rw [Equiv.piCongrLeft_apply_eq_cast]; rfl
      simp only [map_mul, ← Complex.star_def]
      congr 1
      · rw [Complex.star_def, map_prod]
        refine Fintype.prod_equiv (Fin.revPerm (n := rest₁.length + 1)) _ _ fun k => ?_
        simp only [Fin.revPerm_apply, hpi, Fin.rev_rev, conjTestFn_apply, Complex.star_def]
      · rw [star_tubeLaplace_wickOfRightPolytube E rest₁.length (tupleTimeCoord_mem_rightPolytube hδ₁ _)]
        refine congrArg (tubeLaplace rest₁.length (osWightmanDiff4D E rest₁.length)) ?_
        ext j μ
        have hr1 : Fin.rev (Fin.rev j).succ = j.castSucc := Fin.ext (by simp; omega)
        have hr2 : Fin.rev (Fin.rev j).castSucc = j.succ := Fin.ext (by simp; omega)
        refine Fin.cases ?_ (fun b => ?_) μ
        · simp only [wickOfRightPolytube, tupleTimeCoord, hpi, hr1, hr2, map_sub, map_mul,
            Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring
        · fin_cases b <;> simp [wickOfRightPolytube, tupleSpaceCoord, hpi, hr1, hr2]
    | cons g₀ rest₂ =>
      exact tendsto_inner_osTupleState4D_osTupleState4D E _ _ hδ₁ hδ₂ hε₁ hε₁1 hε₂ hε₂1 hlim₁ hlim₂

/-- **Wightman Positive Definiteness of `osWightmanDist E`:**
For every finite linear combination of scalar Borchers words, the Wightman Gram quadratic form
is real and nonnegative. -/
theorem osWightmanDist_positivity (E : OS1975SchwingerSystem4D)
    (N : ℕ) (w : Fin N → ScalarWord) (c : Fin N → ℂ) :
    let Q : ℂ := ∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j * evalSchwingerList (osWightmanDist E) (scalarWordAdj (w i) ++ w j)
    Q.im = 0 ∧ 0 ≤ Q.re := by
  intro Q
  let Q_δ (δ : ℝ) (hδ : 0 ≤ δ) : ℂ :=
    ∑ i : Fin N, ∑ j : Fin N, star (c i) * c j * wordEtaPairing E (w i) (w j) hδ hδ
  have hQ_δ (δ : ℝ) (hδ : 0 < δ) : (Q_δ δ hδ.le).im = 0 ∧ 0 ≤ (Q_δ δ hδ.le).re := by
    let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
    have hε_le1 (n : ℕ) : ε n ≤ 1 := by
      dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hε_lim : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let Q_n (n : ℕ) : ℂ :=
      ⟪∑ i : Fin N, c i • osWordState4D E (w i) (ε n) (hε_pos n) δ,
       ∑ j : Fin N, c j • osWordState4D E (w j) (ε n) (hε_pos n) δ⟫_ℂ
    have hQn_eq (n : ℕ) : Q_n n = ∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * ⟪osWordState4D E (w i) (ε n) (hε_pos n) δ,
          osWordState4D E (w j) (ε n) (hε_pos n) δ⟫_ℂ := by
      dsimp only [Q_n]; rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, mul_assoc]; rfl
    have hQn_lim : Tendsto Q_n atTop (𝓝 (Q_δ δ hδ.le)) := by
      change Tendsto (fun n => Q_n n) atTop _
      simp_rw [hQn_eq]
      exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        Tendsto.const_mul _ (tendsto_inner_osWordState4D E (w i) (w j) hδ hδ
          hε_pos hε_le1 hε_pos hε_le1 hε_lim hε_lim)
    have hQn_im (n : ℕ) : (Q_n n).im = 0 := by
      dsimp only [Q_n]; rw [← RCLike.im_eq_complex_im, inner_self_im]
    have hQn_re (n : ℕ) : 0 ≤ (Q_n n).re := by
      dsimp only [Q_n]; rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]; exact sq_nonneg _
    exact ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hQn_lim)
        (tendsto_const_nhds.congr fun n => (hQn_im n).symm),
      ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hQn_lim) (Filter.Eventually.of_forall hQn_re)⟩
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ_pos (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hQ_lim : Tendsto (fun k => Q_δ (δ k) (hδ_pos k).le) atTop (𝓝 Q) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      Tendsto.const_mul _ (tendsto_wordEtaPairing_zero E (w i) (w j)
        (fun k => (hδ_pos k).le) (fun k => (hδ_pos k).le) hδ_lim hδ_lim)
  exact ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hQ_lim)
      (tendsto_const_nhds.congr fun k => (hQ_δ (δ k) (hδ_pos k)).1.symm),
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hQ_lim)
      (Filter.Eventually.of_forall fun k => (hQ_δ (δ k) (hδ_pos k)).2)⟩

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
