/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanNPointDistributionalCPT

/-!
# Scalar Distributional Spectral CPT and Constructive Antiunitary CPT Operator `Θ`

Establishes the scalar specialization of the general-`n` distributional spectral dynamical CPT
theorem and connects it directly to the constructive antiunitary CPT operator `cptAntiunitaryOp`
on Hilbert space:

1. **Scalar Distributional Spectral Dynamical CPT (`unconditional_spectral_dynamical_cpt_scalar`):**
   For Wightman functions whose Fourier transform is given by a polynomially-bounded real-`SL(2, ℂ)`-
   invariant density `f` against a polynomially-tempered positive spectral measure `μ` on `(V̄₊)^m`
   (automatic for 2-point Källén–Lehmann, and an explicit spectral-density hypothesis for `n ≥ 3`),
   proves the three-way equivalence between scalar WLC at real Jost points for `W_ext`, global
   extended-tube CPT symmetry on `ExtendedTube m`, and global Schwartz distributional CPT symmetry.
2. **Dual Difference-Momentum Pairing (`diffMom`, `distributional_cpt_pairing_of_extendedTube`):**
   Transfers extended-tube CPT symmetry to the smeared momentum-space vacuum pairing
   `∫ (∏ k, minkFourierPos (f k) (diffMom m p k)) * g p ∂μ` for polynomially-tempered singular QFTs.
3. **Constructive Antiunitary CPT Operator `Θ` (`unconditional_cpt_operator_from_spectral_wlc`):**
   Builds the antiunitary CPT involution `Θ : H ≃ₗᵢ⋆[ℂ] H` (`Θ Ω = Ω`,
   `Θ (U(a, A) ψ) = U(-a, A) (Θ ψ)`, field CPT transformation) directly from the polynomially-
   tempered distributional spectral CPT theorem + WLC at real Jost points.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Scalar Distributional Spectral Dynamical CPT -/

/-- **Unconditional General-`n` Distributional Spectral Dynamical CPT (Scalar):**
For any Wightman function represented by a polynomially-bounded real-`SL(2, ℂ)`-invariant density
`f` against a polynomially-tempered positive spectral measure `μ` supported on `(V̄₊)^m` (including
light-cone-singular theories), establishes the three-way equivalence between scalar WLC at real
Jost points for `W_ext`, global extended-tube CPT symmetry on `ExtendedTube m`, and global Schwartz
distributional CPT symmetry. -/
theorem unconditional_spectral_dynamical_cpt_scalar {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} {η : ℂ} (hμ : IsPolyTemperedSpectral m μ)
    (hf : IsPolyBoundedDensity μ f) (hμ_inv : ∀ A : SL2C, Measure.map (sl2ActConfig A) μ = μ)
    (hf_inv : ∀ A : SL2C, ∀ᵐ p ∂μ, f (sl2ActConfig A p) = f p) :
    let W_ext := bhwExtendScalar (nPointLaplaceWightman m μ f)
    (SatisfiesWLC m W_ext η ↔
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W_ext z = η * W_ext (revConfig z)) ∧
    ((∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W_ext z = η * W_ext (revConfig z)) ↔
      ∀ φ : SchwartzMap (Fin m → Momentum) ℂ,
        nPointDistWightman m μ f φ = η * nPointDistWightman m μ f (revSchwartz m φ)) := by
  let fs : (Fin (m + 1) → Fin 1) → (Fin m → Momentum) → ℂ := fun _ => f
  have hcov : ∀ (A : SL2C) (α : Fin (m + 1) → Fin 1), ∀ᵐ p ∂μ, fs α (sl2ActConfig A p) =
      ∑ β : Fin (m + 1) → Fin 1, (∏ k : Fin (m + 1), scalarSpinorRep.holoRep (realSL2CEmbed A) (α k) (β k)) * fs β p :=
    fun A α => by
      have hα : α = fun _ => 0 := Subsingleton.elim α _; subst hα
      filter_upwards [hf_inv A] with p hp; simpa [fs, scalarSpinorRep] using hp
  obtain ⟨h1, h2⟩ := unconditional_spectral_dynamical_cpt_spinor (η := η) isHolomorphicSpinorRep_scalar hμ (fun _ => hf) hμ_inv hcov
  obtain ⟨_, _, _, _, huniq_sc, _, _⟩ := unconditional_spectral_bhw_scalar hμ hf hμ_inv hf_inv
  obtain ⟨_, hdh_sp, hft_sp, _, _, _, _, _⟩ := unconditional_spectral_bhw_spinor isHolomorphicSpinorRep_scalar hμ (fun _ => hf) hμ_inv hcov
  have heq_ext (α : Fin (m + 1) → Fin 1) (z : Fin m → (Fin 4 → ℂ)) (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
      bhwExtendSpinor scalarSpinorRep (fun _ => nPointLaplaceWightman m μ f) α z =
        bhwExtendScalar (nPointLaplaceWightman m μ f) z :=
    huniq_sc (bhwExtendSpinor scalarSpinorRep (fun _ => nPointLaplaceWightman m μ f) α) (hdh_sp α) (hft_sp α) z hz
  have hsp_eq (α : Fin (m + 1) → Fin 1) (z : Fin m → (Fin 4 → ℂ)) (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
      spinorProdAction scalarSpinorRep (-1, 1) (bhwExtendSpinor scalarSpinorRep fun _ => nPointLaplaceWightman m μ f)
        α (revConfig z) = bhwExtendScalar (nPointLaplaceWightman m μ f) (revConfig z) := by
    rw [spinorProdAction_scalar, heq_ext _ _ (revConfig_mem_extendedTube hz)]
  have hwlc_iff : SatisfiesWLC m (bhwExtendScalar (nPointLaplaceWightman m μ f)) η ↔
      SatisfiesSpinorWLC (bhwExtendSpinor scalarSpinorRep fun _ => nPointLaplaceWightman m μ f) η :=
    ⟨fun h α ξ hξ => by
      have hm1 := (mem_extendedTube_iff_isJostPoint ξ).mpr hξ
      have hm2 : ofRealConfig (-revRealConfig ξ) ∈ Spacetime.WightmanTube.ExtendedTube m := by
        rw [ofRealConfig_neg]; exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube hξ)
      rw [heq_ext α _ hm1, heq_ext _ _ hm2]; exact h ξ hξ,
     fun h ξ hξ => by
      have hm1 := (mem_extendedTube_iff_isJostPoint ξ).mpr hξ
      have hm2 : ofRealConfig (-revRealConfig ξ) ∈ Spacetime.WightmanTube.ExtendedTube m := by
        rw [ofRealConfig_neg]; exact extendedTube_neg_invariant (revRealConfig_mem_extendedTube hξ)
      have := h (fun _ => 0) ξ hξ; rwa [heq_ext _ _ hm1, heq_ext _ _ hm2] at this⟩
  have hext_iff : (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        bhwExtendScalar (nPointLaplaceWightman m μ f) z = η * bhwExtendScalar (nPointLaplaceWightman m μ f) (revConfig z)) ↔
      (∀ (α : Fin (m + 1) → Fin 1), ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
        bhwExtendSpinor scalarSpinorRep (fun _ => nPointLaplaceWightman m μ f) α z =
          η * spinorProdAction scalarSpinorRep (-1, 1)
            (bhwExtendSpinor scalarSpinorRep fun _ => nPointLaplaceWightman m μ f) (fun k => α (Fin.rev k)) (revConfig z)) :=
    ⟨fun h α z hz => by rw [heq_ext α z hz, hsp_eq _ z hz]; exact h z hz,
     fun h z hz => by have := h (fun _ => 0) z hz; rwa [heq_ext _ z hz, hsp_eq _ z hz] at this⟩
  have hdist_iff : (∀ (α : Fin (m + 1) → Fin 1) (φ : SchwartzMap (Fin m → Momentum) ℂ),
        nPointDistWightman m μ (fs α) φ =
          η * ∑ β : Fin (m + 1) → Fin 1, (∏ k : Fin (m + 1), scalarSpinorRep.holoRep (-1, 1) (α (Fin.rev k)) (β k)) *
            nPointDistWightman m μ (fs β) (revSchwartz m φ)) ↔
      (∀ φ : SchwartzMap (Fin m → Momentum) ℂ,
        nPointDistWightman m μ f φ = η * nPointDistWightman m μ f (revSchwartz m φ)) :=
    ⟨fun h φ => by simpa [fs, scalarSpinorRep] using h (fun _ => 0) φ,
     fun h α φ => by have hα : α = fun _ => 0 := Subsingleton.elim α _; subst hα; simpa [fs, scalarSpinorRep] using h φ⟩
  exact ⟨hwlc_iff.trans (h1.trans hext_iff.symm), hext_iff.trans (h2.trans hdist_iff)⟩

/-! ### Section 2: Dual Difference-Momentum Pairing for Distributional Wightman Functions -/

/-- Dual momentum projection `diffMom m p : Fin (m + 1) → Momentum` matching the physical
positive-energy convention `U(a) = e^{+i P · a}`:
`∑ k, diffMom m p k · x k = ∑ j, p j · (x (j + 1) - x j)`. -/
def diffMom (m : ℕ) (p : Fin m → Momentum) (k : Fin (m + 1)) : Momentum :=
  (if h : 0 < k.1 then p ⟨k.1 - 1, by omega⟩ else 0) - (if h : k.1 < m then p ⟨k.1, h⟩ else 0)

private lemma minkowskiBilin_sub_left (a b c : Momentum) :
    minkowskiBilin (a - b) c = minkowskiBilin a c - minkowskiBilin b c := by simp [minkowskiBilin, minkDot]; ring
private lemma minkowskiBilin_sub_right (a b c : Momentum) :
    minkowskiBilin a (b - c) = minkowskiBilin a b - minkowskiBilin a c := by simp [minkowskiBilin, minkDot]; ring

lemma sum_minkowskiBilin_diffMom {m : ℕ} (p : Fin m → Momentum) (x : Fin (m + 1) → Momentum) :
    ∑ k : Fin (m + 1), minkowskiBilin (diffMom m p k) (x k) =
      ∑ j : Fin m, minkowskiBilin (p j) (x j.succ - x j.castSucc) := by
  simp only [diffMom, minkowskiBilin_sub_left, Finset.sum_sub_distrib, minkowskiBilin_sub_right]
  congr 1
  · rw [Fin.sum_univ_succ]; simp [minkowskiBilin, minkDot]
  · rw [Fin.sum_univ_castSucc]; simp [minkowskiBilin, minkDot]

lemma neg_diffMom_rev {m : ℕ} (p : Fin m → Momentum) (k : Fin (m + 1)) :
    -diffMom m p (Fin.rev k) = diffMom m (revRealConfig p) k := by
  have hklt : k.1 < m + 1 := k.isLt
  unfold diffMom revRealConfig; rw [neg_sub]
  have h1 : (if h : 0 < (Fin.rev k).1 then p ⟨(Fin.rev k).1 - 1, by omega⟩ else 0) =
      if h : k.1 < m then p (Fin.rev ⟨k.1, h⟩) else 0 := by
    by_cases hk : k.1 < m
    · rw [dif_pos (by rw [Fin.val_rev]; omega), dif_pos hk]; congr 1; ext; simp [Fin.val_rev]; omega
    · rw [dif_neg (by rw [Fin.val_rev]; omega), dif_neg hk]
  have h2 : (if h : (Fin.rev k).1 < m then p ⟨(Fin.rev k).1, h⟩ else 0) =
      if h : 0 < k.1 then p (Fin.rev ⟨k.1 - 1, by omega⟩) else 0 := by
    by_cases hk : 0 < k.1
    · rw [dif_pos (by rw [Fin.val_rev]; omega), dif_pos hk]; congr 1; ext; simp [Fin.val_rev]; omega
    · rw [dif_neg (by rw [Fin.val_rev]; omega), dif_neg hk]
  rw [h1, h2]

private lemma diffMom_telescope {m : ℕ} (p : Fin m → Momentum) :
    ∀ r (hr : r < m), ∑ k : Fin (m + 1), (if k.1 ≤ r then diffMom m p k else 0) = -p ⟨r, hr⟩
  | 0, hr => by
    have h0 (k : Fin (m + 1)) : (if k.1 ≤ 0 then diffMom m p k else 0) = if k = 0 then diffMom m p 0 else 0 := by
      by_cases hk : k = 0
      · subst hk; simp
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hk (Fin.ext (by simpa using h)))
        rw [if_neg (by omega), if_neg hk]
    simp_rw [h0]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, diffMom, Fin.val_zero, hr, ↓reduceDIte, lt_self_iff_false, zero_sub]
  | r + 1, hr => by
    have hsplit (k : Fin (m + 1)) : (if k.1 ≤ r + 1 then diffMom m p k else 0) =
        (if k.1 ≤ r then diffMom m p k else 0) +
          if k = ⟨r + 1, by omega⟩ then diffMom m p ⟨r + 1, by omega⟩ else 0 := by
      by_cases hk : k = ⟨r + 1, by omega⟩
      · subst hk; simp
      · have hne : k.1 ≠ r + 1 := fun h => hk (Fin.ext h)
        by_cases hle : k.1 ≤ r
        · rw [if_pos (by omega), if_pos hle, if_neg hk, add_zero]
        · rw [if_neg (by omega), if_neg hle, if_neg hk, add_zero]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, diffMom_telescope p r (by omega)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, diffMom, hr, ↓reduceDIte, Nat.succ_pos, Nat.add_sub_cancel]
    abel

private lemma integrable_prod_minkFourierPos_diffMom {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {g : (Fin m → Momentum) → ℂ} (hμ : IsPolyTemperedSpectral m μ)
    (hg : IsPolyBoundedDensity μ g) (f : Fin (m + 1) → TestFn4D) :
    Integrable (fun p : Fin m → Momentum =>
      (∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m p k)) * g p) μ := by
  rcases hμ with ⟨_, M, hM⟩; rcases hg with ⟨hmeas, C, hC, N, hbd⟩
  obtain ⟨D, hD, hdecay⟩ := nPointMinkFourierPos_rapid_decay (prodSchwartz f) (M + N)
  have hcont_hat : Continuous fun p : Fin m → Momentum => ∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m p k) := by
    have hcont_single (h : TestFn4D) : Continuous (minkFourierPos h) :=
      MeasureTheory.continuous_of_dominated (bound := fun x : Momentum => ‖h x‖)
        (fun q => (h.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
        (fun q => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
        h.integrable.norm (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))
    refine continuous_finsetProd _ fun k _ => (hcont_single (f k)).comp ?_
    unfold diffMom; split_ifs <;> fun_prop
  let K : ℝ := D * ((m + 1 : ℝ) ^ (M + N)) * C
  refine (hM.const_mul K).mono' (hcont_hat.aestronglyMeasurable.mul hmeas) ?_
  filter_upwards [hbd] with p hgp
  have hS : 0 ≤ ∑ j : Fin m, ‖p j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hS' : 0 ≤ ∑ k : Fin (m + 1), ‖diffMom m p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle_sum : 1 + ∑ j : Fin m, ‖p j‖ ≤ (m + 1 : ℝ) * (1 + ∑ k : Fin (m + 1), ‖diffMom m p k‖) := by
    have hpj (j : Fin m) : ‖p j‖ ≤ ∑ k : Fin (m + 1), ‖diffMom m p k‖ := by
      rw [← norm_neg, ← diffMom_telescope p j.1 j.2]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by split_ifs <;> simp [norm_nonneg])
    have hsum : ∑ j : Fin m, ‖p j‖ ≤ (m : ℝ) * ∑ k : Fin (m + 1), ‖diffMom m p k‖ :=
      (Finset.sum_le_sum fun j _ => hpj j).trans_eq (by simp)
    nlinarith
  have hinv_le : ((1 + ∑ k : Fin (m + 1), ‖diffMom m p k‖) ^ (M + N))⁻¹ ≤
      (m + 1 : ℝ) ^ (M + N) * ((1 + ∑ j : Fin m, ‖p j‖) ^ (M + N))⁻¹ := by
    have hpos1 : 0 < (1 + ∑ j : Fin m, ‖p j‖) ^ (M + N) := pow_pos (by linarith) _
    have hpos2 : 0 < (1 + ∑ k : Fin (m + 1), ‖diffMom m p k‖) ^ (M + N) := pow_pos (by linarith) _
    have hpow : (1 + ∑ j : Fin m, ‖p j‖) ^ (M + N) ≤ (m + 1 : ℝ) ^ (M + N) * (1 + ∑ k : Fin (m + 1), ‖diffMom m p k‖) ^ (M + N) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hle_sum (M + N)
    rw [inv_le_iff_one_le_mul₀ hpos2, mul_comm ((m + 1 : ℝ) ^ (M + N)), mul_assoc]
    have h1 : 1 ≤ ((1 + ∑ j : Fin m, ‖p j‖) ^ (M + N))⁻¹ * ((1 + ∑ j : Fin m, ‖p j‖) ^ (M + N)) :=
      (inv_mul_cancel₀ hpos1.ne').ge
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hpos1.le))
  rw [norm_mul, ← nPointMinkFourierPos_prodSchwartz f (diffMom m p)]
  calc _ ≤ (D * ((1 + ∑ k : Fin (m + 1), ‖diffMom m p k‖) ^ (M + N))⁻¹) * (C * (1 + ∑ j : Fin m, ‖p j‖) ^ N) :=
        mul_le_mul (hdecay (diffMom m p)) hgp (norm_nonneg _) (by positivity)
    _ ≤ (D * ((m + 1 : ℝ) ^ (M + N) * ((1 + ∑ j : Fin m, ‖p j‖) ^ (M + N))⁻¹)) * (C * (1 + ∑ j : Fin m, ‖p j‖) ^ N) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hD) (by positivity)
    _ = K * ((1 + ∑ j : Fin m, ‖p j‖) ^ M)⁻¹ := by
        have hposN : ((1 + ∑ j : Fin m, ‖p j‖) ^ N) ≠ 0 := (pow_pos (by linarith) N).ne'
        rw [show ((1 + ∑ j : Fin m, ‖p j‖) ^ (M + N))⁻¹ =
          ((1 + ∑ j : Fin m, ‖p j‖) ^ M)⁻¹ * ((1 + ∑ j : Fin m, ‖p j‖) ^ N)⁻¹ by
            rw [pow_add, _root_.mul_inv_rev, mul_comm]]
        field_simp [hposN]; rfl

private def revNegMomEquiv (m : ℕ) : (Fin (m + 1) → Momentum) ≃ᵐ (Fin (m + 1) → Momentum) where
  toFun := fun y k => -y (Fin.rev k)
  invFun := fun y k => -y (Fin.rev k)
  left_inv := fun y => by funext k; simp [Fin.rev_rev]
  right_inv := fun y => by funext k; simp [Fin.rev_rev]
  measurable_toFun := measurable_pi_lambda _ fun k => measurable_neg.comp (measurable_pi_apply (Fin.rev k))
  measurable_invFun := measurable_pi_lambda _ fun k => measurable_neg.comp (measurable_pi_apply (Fin.rev k))

private lemma measurePreserving_revNegMom (m : ℕ) :
    MeasurePreserving (revNegMomEquiv m) (volume : Measure (Fin (m + 1) → Momentum)) volume := by
  refine ⟨(revNegMomEquiv m).measurable, ?_⟩
  rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (revNegMomEquiv m).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (revNegMomEquiv m) ⁻¹' Set.univ.pi s = Set.univ.pi (fun k => Neg.neg ⁻¹' s (Fin.rev k)) := by
    ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, revNegMomEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    exact ⟨fun h k => by simpa [Fin.rev_rev] using h (Fin.rev k),
      fun h k => by simpa [Fin.rev_rev] using h (Fin.rev k)⟩
  rw [hpre, Measure.pi_pi]
  calc _ = ∏ k : Fin (m + 1), volume (s (Fin.rev k)) := Finset.prod_congr rfl fun k _ => by
          rw [← Measure.map_apply measurable_neg (hs _), Measure.map_neg_eq_self]
    _ = _ := Equiv.prod_comp Fin.revPerm (fun k => volume (s k))

private lemma distributional_cpt_pairing_of_extendedTube {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {g : (Fin m → Momentum) → ℂ} {η : ℂ} (hμ : IsPolyTemperedSpectral m μ)
    (hg : IsPolyBoundedDensity μ g)
    (hext : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
      bhwExtendScalar (nPointLaplaceWightman m μ g) z = η * bhwExtendScalar (nPointLaplaceWightman m μ g) (revConfig z))
    (hft : ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
      bhwExtendScalar (nPointLaplaceWightman m μ g) z = nPointLaplaceWightman m μ g z)
    (f : Fin (m + 1) → TestFn4D) :
    (∫ p : Fin m → Momentum, (∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m p k)) * g p ∂μ) =
      η * ∫ p : Fin m → Momentum, (∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m (revRealConfig p) k)) * g p ∂μ := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hae_supp : ∀ᵐ p ∂μ, p ∈ ClosedForwardConeConfig m := by have := hμ.1; rwa [ae_iff]
  let e₀ : Fin m → Momentum := fun _ => ![1, 0, 0, 0]
  have he₀ : ∀ k, e₀ k ∈ Spacetime.WightmanTube.ForwardCone := fun _ => ⟨by simp [e₀], by simp [e₀, minkowskiQuad]⟩
  have hFubini (h : Fin (m + 1) → TestFn4D) (ε : ℝ) (hε : 0 < ε) :
      (∫ x : Fin (m + 1) → Momentum, (∏ k : Fin (m + 1), h k (x k)) *
        nPointLaplaceWightman m μ g (ofRealConfig (fun j : Fin m => x j.succ - x j.castSucc) + ((ε : ℂ) * I) • ofRealConfig e₀)) =
      ∫ p : Fin m → Momentum, (∏ k : Fin (m + 1), minkFourierPos (h k) (diffMom m p k)) * g p *
        ((Real.exp (-ε * ∑ j : Fin m, p j 0) : ℝ) : ℂ) ∂μ := by
    let zε : Fin m → (Fin 4 → ℂ) := ((ε : ℂ) * I) • ofRealConfig e₀
    have hzε : zε ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
      rw [show imVec (zε k) = ε • e₀ k by ext μ'; simp [zε, imVec, ofRealConfig, ofRealVec]]; exact forwardCone_smul hε (he₀ k)
    have hint_p : Integrable (fun p : Fin m → Momentum => ‖g p‖ * Real.exp (-ε * ∑ j : Fin m, p j 0)) μ :=
      (integrable_nPointLaplaceWightman_integrand hμ.toLaplaceTempered hg hzε).norm.congr (ae_of_all _ fun p => by
        dsimp only; rw [norm_mul, norm_exp_I_sum_minkowskiBilinC_eq]; congr 2; rw [neg_mul, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show imVec (zε j) = ε • e₀ j by ext μ'; simp [zε, imVec, ofRealConfig, ofRealVec]]
        simp [e₀, minkowskiBilin, minkDot]; ring)
    have hint_x : Integrable (fun x : Fin (m + 1) → Momentum => ‖∏ k : Fin (m + 1), h k (x k)‖) volume :=
      (schwartz_config_integrable (prodSchwartz h)).norm
    let G : (Fin (m + 1) → Momentum) → (Fin m → Momentum) → ℂ := fun x p =>
      (∏ k, h k (x k)) * (g p * Complex.exp (I * ∑ j : Fin m, minkowskiBilinC (ofRealVec (p j))
        ((ofRealConfig (fun j : Fin m => x j.succ - x j.castSucc) + ((ε : ℂ) * I) • ofRealConfig e₀) j)))
    have hG_exp (x : Fin (m + 1) → Momentum) (p : Fin m → Momentum) :
        Complex.exp (I * ∑ j : Fin m, minkowskiBilinC (ofRealVec (p j))
          ((ofRealConfig (fun j : Fin m => x j.succ - x j.castSucc) + ((ε : ℂ) * I) • ofRealConfig e₀) j)) =
        Complex.exp (I * ∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) (x k) : ℂ)) *
          ((Real.exp (-ε * ∑ j : Fin m, p j 0) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
      have hsum_real := congr_arg Complex.ofReal (sum_minkowskiBilin_diffMom p x)
      simp only [Complex.ofReal_sum] at hsum_real
      rw [hsum_real, neg_mul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sum,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealConfig, ofRealVec, e₀]
      linear_combination (ε : ℂ) * (p j 0 : ℂ) * Complex.I_sq
    have hG_meas : AEStronglyMeasurable (Function.uncurry G) ((volume : Measure (Fin (m + 1) → Momentum)).prod μ) := by
      have hce : Continuous fun q : (Fin (m + 1) → Momentum) × (Fin m → Momentum) =>
          Complex.exp (I * ∑ j : Fin m, minkowskiBilinC (ofRealVec (q.2 j))
            ((ofRealConfig (fun j : Fin m => q.1 j.succ - q.1 j.castSucc) + ((ε : ℂ) * I) • ofRealConfig e₀) j)) :=
        Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun j _ => by
          unfold minkowskiBilinC ofRealConfig ofRealVec e₀; fun_prop))
      exact ((prodSchwartz h).continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((hg.1.comp_snd (μ := (volume : Measure (Fin (m + 1) → Momentum)))).mul hce.aestronglyMeasurable)
    have hG_int : Integrable (Function.uncurry G) ((volume : Measure (Fin (m + 1) → Momentum)).prod μ) :=
      (hint_x.mul_prod hint_p).mono' hG_meas (ae_of_all _ fun q => by
        dsimp only [Function.uncurry, G]; rw [hG_exp, norm_mul, norm_mul, norm_mul,
          ← Complex.ofReal_sum, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
    calc _ = ∫ x, ∫ p, G x p ∂μ := integral_congr_ae (ae_of_all _ fun x => by
            dsimp only; unfold nPointLaplaceWightman; rw [← integral_const_mul])
      _ = ∫ p, (∫ x, G x p) ∂μ := MeasureTheory.integral_integral_swap hG_int
      _ = _ := integral_congr_ae (ae_of_all _ fun p => by
            have hfac (x : Fin (m + 1) → Momentum) : G x p =
                ((∏ k, h k (x k)) * Complex.exp (I * ∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) (x k) : ℂ))) *
                  (g p * ((Real.exp (-ε * ∑ j : Fin m, p j 0) : ℝ) : ℂ)) := by simp only [G, hG_exp]; ring
            dsimp only; simp_rw [hfac, integral_mul_const]
            have hft_prod : (∫ x : Fin (m + 1) → Momentum,
                (∏ k, h k (x k)) * Complex.exp (I * ∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) (x k) : ℂ))) =
                ∏ k : Fin (m + 1), minkFourierPos (h k) (diffMom m p k) :=
              nPointMinkFourierPos_prodSchwartz h (diffMom m p)
            rw [hft_prod]; ring)
  have hlim (h : Fin (m + 1) → TestFn4D) :
      Tendsto (fun ε : ℝ => ∫ x : Fin (m + 1) → Momentum, (∏ k : Fin (m + 1), h k (x k)) *
        nPointLaplaceWightman m μ g (ofRealConfig (fun j : Fin m => x j.succ - x j.castSucc) + ((ε : ℂ) * I) • ofRealConfig e₀))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : Fin m → Momentum, (∏ k : Fin (m + 1), minkFourierPos (h k) (diffMom m p k)) * g p ∂μ)) := by
    have hint := integrable_prod_minkFourierPos_diffMom hμ hg h
    refine (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ))
      (F := fun (ε : ℝ) (p : Fin m → Momentum) =>
        (∏ k : Fin (m + 1), minkFourierPos (h k) (diffMom m p k)) * g p *
          ((Real.exp (-ε * ∑ j : Fin m, p j 0) : ℝ) : ℂ))
      (bound := fun p => ‖(∏ k : Fin (m + 1), minkFourierPos (h k) (diffMom m p k)) * g p‖)
      (Filter.Eventually.of_forall fun ε => hint.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
          (continuous_finsetSum _ fun j _ => (continuous_apply (0 : Fin 4)).comp (continuous_apply j))))).aestronglyMeasurable)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by
        filter_upwards [hae_supp] with p hp
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hp j).1])))
      hint.norm (ae_of_all _ fun p => by
        have hcont : Continuous fun ε : ℝ => (∏ k : Fin (m + 1), minkFourierPos (h k) (diffMom m p k)) * g p *
            ((Real.exp (-ε * ∑ j : Fin m, p j 0) : ℝ) : ℂ) := by fun_prop
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => (hFubini h ε hε).symm)
  let fneg : Fin (m + 1) → TestFn4D := fun k =>
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) (f (Fin.rev k))
  have hneg_fourier (p : Fin m → Momentum) :
      (∏ k : Fin (m + 1), minkFourierPos (fneg k) (diffMom m p k)) =
        ∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m (revRealConfig p) k) := by
    have h1 (k : Fin (m + 1)) : minkFourierPos (fneg k) (diffMom m p k) =
        minkFourierPos (f (Fin.rev k)) (-diffMom m p k) := by
      unfold minkFourierPos; rw [← MeasureTheory.integral_neg_eq_self]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change f (Fin.rev k) (-(-x)) * _ = f (Fin.rev k) x * _
      rw [neg_neg]; congr 3; simp [minkDot]
    simp_rw [h1]
    refine (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) => minkFourierPos (f (Fin.rev k)) (-diffMom m p k)).symm.trans
      (Finset.prod_congr rfl fun k _ => by simp only [Fin.revPerm_apply, Fin.rev_rev, neg_diffMom_rev])
  have heq_lim := tendsto_nhds_unique (hlim f) (((hlim fneg).const_mul η).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => by
      rw [← integral_const_mul, ← (measurePreserving_revNegMom m).integral_comp (revNegMomEquiv m).measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun y => ?_); dsimp only [revNegMomEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      have hprod : (∏ k : Fin (m + 1), fneg k (-y (Fin.rev k))) = ∏ k : Fin (m + 1), f k (y k) := by
        have hpt (k : Fin (m + 1)) : fneg k (-y (Fin.rev k)) = f (Fin.rev k) (y (Fin.rev k)) := by
          change f (Fin.rev k) (-(-y (Fin.rev k))) = _; rw [neg_neg]
        simp_rw [hpt]; exact Equiv.prod_comp Fin.revPerm (fun k => f k (y k))
      have hdiff_rev : (fun j : Fin m => -y (Fin.rev j.succ) - -y (Fin.rev j.castSucc)) =
          revRealConfig (fun j : Fin m => y j.succ - y j.castSucc) := by
        have h := diffConfig_neg_rev (fun k => -y k)
        funext j; have hj := congr_fun h j
        simpa only [diffConfig, revRealConfig, neg_neg, Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub] using hj
      have hz1 := ofReal_add_imag_mem_forwardTube (fun j : Fin m => y j.succ - y j.castSucc) he₀ hε
      have hz2 := ofReal_add_imag_mem_forwardTube (fun j : Fin m => -y (Fin.rev j.succ) - -y (Fin.rev j.castSucc)) he₀ hε
      have hrev_z : revConfig (ofRealConfig (fun j : Fin m => y j.succ - y j.castSucc) + ((ε : ℂ) * I) • ofRealConfig e₀) =
          ofRealConfig (fun j : Fin m => -y (Fin.rev j.succ) - -y (Fin.rev j.castSucc)) + ((ε : ℂ) * I) • ofRealConfig e₀ := by
        rw [hdiff_rev]; funext k; simp [revConfig, ofRealConfig, revRealConfig, e₀]
      have hW_eq := hext _ (Spacetime.WightmanTube.forwardTube_subset_extendedTube m hz1)
      rw [hft _ hz1, hrev_z, hft _ hz2] at hW_eq
      rw [hprod, hW_eq]; ring))
  simpa only [hneg_fourier] using heq_lim

/-! ### Section 3: Constructive Antiunitary CPT Operator `Θ` from Distributional Spectral CPT -/

private def negTestFn (f : TestFn4D) : TestFn4D :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
private lemma conjTestFn_involutive (f : TestFn4D) : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
private lemma conjTestFn_cptTestFn (f : TestFn4D) : conjTestFn (cptTestFn f) = negTestFn f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFn]
private lemma negTestFn_conjTestFn (f : TestFn4D) : negTestFn (conjTestFn f) = cptTestFn f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFn]
private def adjWord {d : ℕ} (w : BorchersWord d) : BorchersWord d := w.reverse.map fun p => (!p.1, p.2.1, conjTestFn p.2.2)
private def cptWord (w : BorchersWord 1) : BorchersWord 1 := w.map fun p => (!p.1, 0, cptTestFn p.2.2)

private lemma inner_evalWord_eq_vac {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) (w₂ w₁ : BorchersWord d) :
    ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ = ⟪F.Ω, (evalWord F (adjWord w₂ ++ w₁) : H)⟫_ℂ := by
  induction w₂ generalizing w₁ with
  | nil => simp [adjWord, evalWord]
  | cons p w₂' ih =>
    rcases p with ⟨b, α, f⟩
    simp only [evalWord, adjWord, List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
    have hadj (ψ χ : F.domain) : ⟪(fieldOrAdj F b α f ψ : H), (χ : H)⟫_ℂ = ⟪(ψ : H), (fieldOrAdj F (!b) α (conjTestFn f) χ : H)⟫_ℂ := by
      cases b; · exact F.field_adj_inner α f ψ χ
      · rw [← inner_conj_symm, ← inner_conj_symm (x := (ψ : H))]; congr 1
        have h := F.field_adj_inner α (conjTestFn f) χ ψ; rw [conjTestFn_involutive] at h; exact h.symm
    rw [hadj]; exact ih ((!b, α, conjTestFn f) :: w₁)

private lemma cptWordEval_scalar_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D scalarSpinorRep H) {η : ℂ} (hη : η ^ 2 = 1) (w : BorchersWord 1) :
    (cptWordEval F η 1 w : H) = (η ^ w.length) • (evalWord F (cptWord w) : H) := by
  have hη_star : star η = η := by rcases sq_eq_one_iff.mp hη with rfl | rfl <;> simp
  induction w with
  | nil => simp [cptWordEval, cptWord, evalWord]
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩; have hα : α = 0 := Subsingleton.elim α 0; subst hα
    have hdom : cptWordEval F η 1 w' = (η ^ w'.length) • evalWord F (cptWord w') := Subtype.ext ih
    simp only [cptWordEval, cptWord, evalWord, List.map_cons, List.length_cons, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, hdom, map_smul, Submodule.coe_smul_of_tower, smul_smul]
    congr 1; cases b
    · change η * (1 * η ^ w'.length) = η ^ (w'.length + 1); rw [one_mul, pow_succ']
    · change star η * (1 * η ^ w'.length) = η ^ (w'.length + 1); rw [hη_star, one_mul, pow_succ']

private lemma evalWord_neutral_eq_ofFn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D scalarSpinorRep H) (hself : ∀ f, F.fieldAdj 0 f = F.field 0 f) (v : BorchersWord 1) :
    evalWord F v = evalWord F (List.ofFn fun k : Fin v.length => (false, (0 : Fin 1), v[k].2.2)) := by
  induction v with
  | nil => rfl
  | cons p v' ih =>
    rcases p with ⟨b, α, f⟩; have hα : α = 0 := Subsingleton.elim α 0; subst hα
    have htail : (fun i : Fin v'.length => (false, (0 : Fin 1), ((b, (0 : Fin 1), f) :: v')[i.succ].2.2)) =
        fun i : Fin v'.length => (false, (0 : Fin 1), v'[i].2.2) := rfl
    simp only [List.length_cons, List.ofFn_succ, htail, evalWord]
    change fieldOrAdj F b 0 f (evalWord F v') = F.field 0 f (evalWord F (List.ofFn fun i : Fin v'.length => (false, 0, v'[i].2.2)))
    rw [ih]; cases b
    · rfl
    · change F.fieldAdj 0 f _ = F.field 0 f _; rw [hself f]

/-- **Constructive Antiunitary CPT Operator `Θ` from Distributional Spectral Wightman Functions + WLC:**
On any cyclic neutral scalar Wightman representation whose `(m + 1)`-point vacuum expectations arise
from polynomially-bounded real-`SL(2, ℂ)`-invariant densities `g m` against polynomially-tempered
positive spectral measures `μ m` on `(V̄₊)^m` obeying WLC at real Jost points with phase `η^(m + 1)`
(`η^2 = 1`), the antiunitary CPT involution `Θ : H ≃ₗᵢ⋆[ℂ] H` exists unconditionally with `Θ Ω = Ω`,
`Θ (U(a, A) ψ) = U(-a, A) (Θ ψ)`, and the field CPT transformation. -/
theorem unconditional_cpt_operator_from_spectral_wlc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D scalarSpinorRep H) {η : ℂ} (hη : η ^ 2 = 1)
    (hcyc : Dense (borchersSubmodule F : Set H))
    (hself : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (μ : (m : ℕ) → Measure (Fin m → Momentum)) (g : (m : ℕ) → (Fin m → Momentum) → ℂ)
    (hμ : ∀ m, IsPolyTemperedSpectral m (μ m)) (hg : ∀ m, IsPolyBoundedDensity (μ m) (g m))
    (hμ_inv : ∀ m (A : SL2C), Measure.map (sl2ActConfig A) (μ m) = μ m)
    (hg_inv : ∀ m (A : SL2C), ∀ᵐ p ∂(μ m), g m (sl2ActConfig A p) = g m p)
    (hrep : ∀ (m : ℕ) (f : Fin (m + 1) → TestFn4D),
      ⟪F.Ω, (evalWord F (List.ofFn fun k => (false, (0 : Fin 1), f k)) : H)⟫_ℂ =
        ∫ p : Fin m → Momentum, (∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m p k)) * g m p ∂(μ m))
    (hwlc : ∀ m : ℕ, SatisfiesWLC m (bhwExtendScalar (nPointLaplaceWightman m (μ m) (g m))) (η ^ (m + 1))) :
    ∃ Θ : H ≃ₗᵢ⋆[ℂ] H,
      (∀ ψ, Θ (Θ ψ) = ψ) ∧ (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧ Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : H), Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ (f : TestFn4D) (w : BorchersWord 1),
        ∃ hmem : Θ (evalWord F w : H) ∈ F.domain,
          Θ (F.field 0 f (evalWord F w) : H) =
            η • (F.fieldAdj 0 (cptTestFn f) ⟨Θ (evalWord F w : H), hmem⟩ : H)) := by
  have hη_star : star η = η := by rcases sq_eq_one_iff.mp hη with rfl | rfl <;> simp
  have hinner : ∀ w₁ w₂ : BorchersWord 1,
      ⟪(cptWordEval F η 1 w₁ : H), (cptWordEval F η 1 w₂ : H)⟫_ℂ =
        ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ := by
    intro w₁ w₂
    let u : BorchersWord 1 := adjWord w₂ ++ w₁
    have hulen : u.length = w₂.length + w₁.length := by simp [u, adjWord]
    cases hu : u.length with
    | zero =>
      have hw1 : w₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hw2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw1; subst hw2; rfl
    | succ m =>
      let f : Fin (m + 1) → TestFn4D := fun k => (u[k.1]'(by omega)).2.2
      have hu_eq : evalWord F u = evalWord F (List.ofFn fun k : Fin (m + 1) => (false, (0 : Fin 1), f k)) := by
        rw [evalWord_neutral_eq_ofFn F hself u]; congr 1
        refine List.ext_getElem (by simp [hu]) fun i h1 h2 => ?_
        rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
      let v : BorchersWord 1 := adjWord (cptWord w₁) ++ cptWord w₂
      have hv_eq_map : v = u.reverse.map fun p => (p.1, (0 : Fin 1), negTestFn p.2.2) := by
        simp only [v, u, adjWord, cptWord, List.reverse_append, List.map_reverse, List.reverse_reverse, List.map_append, List.map_map]
        exact congr_arg₂ (· ++ ·)
          (congr_arg List.reverse (List.map_congr_left fun p _ => by simp [conjTestFn_cptTestFn]))
          (List.map_congr_left fun p _ => by simp [negTestFn_conjTestFn])
      have hv_eval : evalWord F v =
          evalWord F (List.ofFn fun k : Fin (m + 1) => (false, (0 : Fin 1), negTestFn (f (Fin.rev k)))) := by
        rw [evalWord_neutral_eq_ofFn F hself v]; congr 1
        refine List.ext_getElem (by simp [hv_eq_map, hu]) fun i h1 h2 => ?_
        rw [List.getElem_ofFn, List.getElem_ofFn]
        simp [hv_eq_map, f, List.getElem_reverse, Fin.rev, hu]
      have hphase_mul : (starRingEnd ℂ) (η ^ w₁.length) * η ^ w₂.length = η ^ (m + 1) := by
        rw [map_pow, show (starRingEnd ℂ) η = η from hη_star, ← pow_add]; congr 1; omega
      have hneg_fourier (p : Fin m → Momentum) :
          (∏ k : Fin (m + 1), minkFourierPos (negTestFn (f (Fin.rev k))) (diffMom m p k)) =
            ∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m (revRealConfig p) k) := by
        have h1 (k : Fin (m + 1)) : minkFourierPos (negTestFn (f (Fin.rev k))) (diffMom m p k) =
            minkFourierPos (f (Fin.rev k)) (-diffMom m p k) := by
          unfold minkFourierPos; rw [← MeasureTheory.integral_neg_eq_self]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          change f (Fin.rev k) (-(-x)) * _ = f (Fin.rev k) x * _
          rw [neg_neg]; congr 3; simp [minkDot]
        simp_rw [h1]
        refine (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) => minkFourierPos (f (Fin.rev k)) (-diffMom m p k)).symm.trans
          (Finset.prod_congr rfl fun k _ => by simp only [Fin.revPerm_apply, Fin.rev_rev, neg_diffMom_rev])
      have hbhw := unconditional_spectral_bhw_scalar (hμ m) (hg m) (hμ_inv m) (hg_inv m)
      have hext := (unconditional_spectral_dynamical_cpt_scalar (hμ m) (hg m) (hμ_inv m) (hg_inv m)).1.mp (hwlc m)
      have hpair := distributional_cpt_pairing_of_extendedTube (hμ m) (hg m) hext hbhw.2.1 f
      calc ⟪(cptWordEval F η 1 w₁ : H), (cptWordEval F η 1 w₂ : H)⟫_ℂ
          = (starRingEnd ℂ) (η ^ w₁.length) * (η ^ w₂.length *
              ⟪(evalWord F (cptWord w₁) : H), (evalWord F (cptWord w₂) : H)⟫_ℂ) := by
              rw [cptWordEval_scalar_eq F hη w₁, cptWordEval_scalar_eq F hη w₂, inner_smul_left, inner_smul_right]
        _ = η ^ (m + 1) * ⟪F.Ω, (evalWord F v : H)⟫_ℂ := by rw [← mul_assoc, hphase_mul, inner_evalWord_eq_vac]
        _ = η ^ (m + 1) * ∫ p : Fin m → Momentum,
              (∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m (revRealConfig p) k)) * g m p ∂(μ m) := by
              rw [hv_eval, hrep m]; simp_rw [hneg_fourier]
        _ = ∫ p : Fin m → Momentum, (∏ k : Fin (m + 1), minkFourierPos (f k) (diffMom m p k)) * g m p ∂(μ m) := hpair.symm
        _ = ⟪F.Ω, (evalWord F u : H)⟫_ℂ := by rw [hu_eq, hrep m]
        _ = ⟪(evalWord F w₂ : H), (evalWord F w₁ : H)⟫_ℂ := (inner_evalWord_eq_vac F w₂ w₁).symm
  have hM_sq : (1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 = 1 := by simp
  have hM_real : (1 : Matrix (Fin 1) (Fin 1) ℂ).map star = 1 := by ext i j; fin_cases i; fin_cases j; simp
  have hM_comm : ∀ A : SL2C, (1 : Matrix (Fin 1) (Fin 1) ℂ) * scalarSpinorRep.toRealRep A =
      scalarSpinorRep.toRealRep A * 1 := fun _ => by simp
  let Θ := cptAntiunitaryOp F η 1 hη hM_sq hM_real hcyc hinner
  have hprops := cptAntiunitaryOp_properties F η 1 hη hM_sq hM_real hM_comm hcyc hinner
  refine ⟨Θ, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, fun f w => ?_⟩
  have hfld := hprops.2.2.2.2 0 f w
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, one_smul] at hfld
  exact ⟨_, hfld⟩

end
end SymmetryPhysics.Spacetime.Wightman
