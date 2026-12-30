/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracOneParticleWedgeReflect4D
import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracOneParticlePolar4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.OneParticleBW4D

/-!
# 1-Particle 4D Massive Dirac Bisognano–Wichmann Theorem & Twisted Wedge Duality

Proves the complete one-particle (self-dual CAR standard-subspace) 4D Bisognano–Wichmann theorem
and twisted wedge duality for the free massive Dirac field (`m > 0`) on `Lp ℂ 2 (diracModeMeasure m)`:

1. **Exact Modular Identification (`diracWedgeRealSubspace_eq_bwFixedSubspace`):**
   Proves `K(W_R) = { h ∈ dom(δ₁^{1/2}) | J₁ (δ₁^{1/2} h) = h }` via Gaussian boost mollification.
2. **Genuine 1-Particle Tomita Operator & Bisognano–Wichmann (`diracOneParticle_bisognano_wichmann`):**
   Constructs `s₁(h₁ + i h₂) := h₁ - i h₂` on `K(W_R) + i K(W_R)` (NOT defined by boosts) and
   proves `closure(graph(s₁₀)) = graph(s₁) = graph(J₁ · δ₁^{1/2})`, with unique polar decomposition.
3. **1-Particle Twisted Wedge Duality & Failure of Untwisted `Θ₁ piRotX1₁`:**
   Proves `K(W_R)' = J₁ K(W_R) = Z₁ K(W_L)` and `K(W_R)^⊥_ℝ = K(W_L)`, while for every nonzero
   `h ∈ K(W_R)`, `(⟪h, Θ₁ (piRotX1₁ h)⟫_ℂ).im > 0`, so `Θ₁ (piRotX1₁ h) ∉ K(W_R)'`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Exact Maximality `K(W_R) = H_BW` via Gaussian Boost Mollification -/

private lemma exists_real_orth_decomp_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (S : Set E) (hclosed : IsClosed S)
    (h0 : (0 : E) ∈ S) (hadd : ∀ {x y : E}, x ∈ S → y ∈ S → x + y ∈ S)
    (hsmul : ∀ (r : ℝ) {x : E}, x ∈ S → (r : ℂ) • x ∈ S) (w : E) :
    ∃ k ∈ S, ∀ h ∈ S, (⟪h, w - k⟫_ℂ).re = 0 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hconv : Convex ℝ S := fun x hx y hy a b _ _ _ => hadd (hsmul a hx) (hsmul b hy)
  obtain ⟨k, hk, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0, h0⟩ hclosed.isComplete hconv w
  refine ⟨k, hk, fun h hh => ?_⟩
  have hle (t : ℝ) : 0 ≤ t ^ 2 * ‖h‖ ^ 2 - 2 * t * (⟪h, w - k⟫_ℂ).re := by
    have hkth : k + (t : ℂ) • h ∈ S := hadd hk (hsmul t hh)
    have hbd : BddBelow (Set.range fun y : S => ‖w - y.1‖) :=
      ⟨(0 : ℝ), by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩
    have hnorm : ‖w - k‖ ≤ ‖w - (k + (t : ℂ) • h)‖ := by
      rw [hmin]; exact ciInf_le hbd ⟨k + (t : ℂ) • h, hkth⟩
    have hsq : ‖w - k‖ ^ 2 ≤ ‖(w - k) - (t : ℂ) • h‖ ^ 2 := by
      rw [← sub_sub] at hnorm; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hexp : ‖(w - k) - (t : ℂ) • h‖ ^ 2 = ‖w - k‖ ^ 2 - 2 * (⟪w - k, (t : ℂ) • h⟫_ℂ).re + ‖(t : ℂ) • h‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) (w - k) ((t : ℂ) • h)
    have hre : (⟪w - k, (t : ℂ) • h⟫_ℂ).re = t * (⟪h, w - k⟫_ℂ).re := by
      rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← inner_conj_symm, Complex.conj_re]
    have hns : ‖(t : ℂ) • h‖ ^ 2 = t ^ 2 * ‖h‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith
  set r := (⟪h, w - k⟫_ℂ).re
  have h1 := hle (r / (‖h‖ ^ 2 + 1))
  have hne : ‖h‖ ^ 2 + 1 ≠ 0 := by positivity
  have h2 : 0 ≤ r ^ 2 * ‖h‖ ^ 2 - 2 * r ^ 2 * (‖h‖ ^ 2 + 1) := by
    have hmul := mul_nonneg h1 (sq_nonneg (‖h‖ ^ 2 + 1))
    have hsimp : ((r / (‖h‖ ^ 2 + 1)) ^ 2 * ‖h‖ ^ 2 - 2 * (r / (‖h‖ ^ 2 + 1)) * r) * (‖h‖ ^ 2 + 1) ^ 2 =
        r ^ 2 * ‖h‖ ^ 2 - 2 * r ^ 2 * (‖h‖ ^ 2 + 1) := by field_simp [hne]
    linarith
  nlinarith [sq_nonneg r, sq_nonneg ‖h‖]

private lemma exists_real_orth_decomp_dirac {m : ℝ} (K : Submodule ℝ (Lp ℂ 2 (diracModeMeasure m)))
    (hK : IsClosed (K : Set (Lp ℂ 2 (diracModeMeasure m)))) (w : Lp ℂ 2 (diracModeMeasure m)) :
    ∃ k ∈ K, ∀ h ∈ K, (⟪h, w - k⟫_ℂ).re = 0 :=
  exists_real_orth_decomp_hilbert (K : Set _) hK K.zero_mem (fun hx hy => K.add_mem hx hy)
    (fun r x hx => by
      have heq : (r : ℂ) • x = r • x := Lp.ext (by
        filter_upwards [Lp.coeFn_smul (r : ℂ) x, Lp.coeFn_smul r x] with p h1 h2
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul])
      rw [heq]; exact K.smul_mem r hx) w

private lemma diracOneParticle_bwFixed_ae {m : ℝ} (hm : 0 < m)
    {u : Lp ℂ 2 (diracModeMeasure m)} (hud : u ∈ diracDeltaOneHalfDomain hm)
    (hueq : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨u, hud⟩) = u) (b : Bool) (s : Fin 2) :
    (fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm u (b, s) ξ) =ᵐ[volume]
      fun ξ => (-I) * star (diracRapidityFourier1 hm u (!b, s + 1) (flipCoord0 ξ)) := by
  have hδu : diracDeltaOneHalf hm ⟨u, hud⟩ = diracWedgeConjOneParticle hm u := by
    simpa [diracWedgeConjOneParticle_involutive] using congr_arg (diracWedgeConjOneParticle hm) hueq
  filter_upwards [diracRapidityFourier1_deltaOneHalf hm ⟨u, hud⟩ (b, s),
    diracRapidityFourier1_wedgeConj hm u b s] with ξ h1 h2; rw [← h1, hδu, h2]

private lemma diracOneParticle_bwFixed_pair_ae {m : ℝ} (hm : 0 < m)
    {h v : Lp ℂ 2 (diracModeMeasure m)}
    (hhd : h ∈ diracDeltaOneHalfDomain hm) (hheq : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨h, hhd⟩) = h)
    (hvd : v ∈ diracDeltaOneHalfDomain hm) (hveq : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨v, hvd⟩) = v) :
    (fun ξ : EuclideanSpace ℝ (Fin 3) =>
        ∑ bs : Bool × Fin 2, star (diracRapidityFourier1 hm h bs (flipCoord0 ξ)) * diracRapidityFourier1 hm v bs (flipCoord0 ξ)) =ᵐ[volume]
      fun ξ => ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) *
        ∑ bs : Bool × Fin 2, diracRapidityFourier1 hm h bs ξ * star (diracRapidityFourier1 hm v bs ξ) := by
  filter_upwards [ae_all_iff.mpr fun bs : Bool × Fin 2 => diracOneParticle_bwFixed_ae hm hhd hheq bs.1 bs.2,
    ae_all_iff.mpr fun bs : Bool × Fin 2 => diracOneParticle_bwFixed_ae hm hvd hveq bs.1 bs.2] with ξ hh1 hv1
  let e : Bool × Fin 2 ≃ Bool × Fin 2 := ⟨fun p => (!p.1, p.2 + 1), fun p => (!p.1, p.2 + 1),
    fun ⟨b, s⟩ => by cases b <;> fin_cases s <;> decide, fun ⟨b, s⟩ => by cases b <;> fin_cases s <;> decide⟩
  rw [← Equiv.sum_comp e, Finset.mul_sum]; refine Finset.sum_congr rfl fun bs _ => ?_
  have h1 : star (diracRapidityFourier1 hm h (!bs.1, bs.2 + 1) (flipCoord0 ξ)) =
      I * ((deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm h bs ξ) := by
    have h0 : (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm h bs ξ =
        (-I) * star (diracRapidityFourier1 hm h (!bs.1, bs.2 + 1) (flipCoord0 ξ)) := hh1 bs
    rw [h0, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have h2 : diracRapidityFourier1 hm v (!bs.1, bs.2 + 1) (flipCoord0 ξ) =
      (-I) * ((deltaOneHalfWeight ξ : ℂ) * star (diracRapidityFourier1 hm v bs ξ)) := by
    have h0 := congr_arg star (hv1 bs)
    rw [star_mul', star_mul', star_neg, star_star, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.star_def, neg_neg] at h0
    have h3 := congr_arg ((-I) * ·) h0.symm
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h3
    exact h3
  change star (diracRapidityFourier1 hm h (!bs.1, bs.2 + 1) (flipCoord0 ξ)) *
      diracRapidityFourier1 hm v (!bs.1, bs.2 + 1) (flipCoord0 ξ) = _
  rw [h1, h2]
  have hsq : ((deltaOneHalfWeight ξ : ℝ) : ℂ) * ((deltaOneHalfWeight ξ : ℝ) : ℂ) =
      ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1
    unfold deltaOneHalfWeight; rw [← Real.exp_add]; congr 1; ring
  have hI : (I : ℂ) * (-I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  calc I * ((deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm h bs ξ) *
        ((-I) * ((deltaOneHalfWeight ξ : ℂ) * star (diracRapidityFourier1 hm v bs ξ)))
      = (I * (-I)) * (((deltaOneHalfWeight ξ : ℂ) * (deltaOneHalfWeight ξ : ℂ)) *
          (diracRapidityFourier1 hm h bs ξ * star (diracRapidityFourier1 hm v bs ξ))) := by ring
    _ = ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) *
          (diracRapidityFourier1 hm h bs ξ * star (diracRapidityFourier1 hm v bs ξ)) := by rw [hI, one_mul, hsq]

private lemma diracOneParticle_pair_boost_eq {m : ℝ} (hm : 0 < m)
    {h v : Lp ℂ 2 (diracModeMeasure m)}
    (hhd : h ∈ diracDeltaOneHalfDomain hm) (hheq : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨h, hhd⟩) = h)
    (hvd : v ∈ diracDeltaOneHalfDomain hm) (hveq : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨v, hvd⟩) = v)
    (t : ℝ) :
    ⟪h, diracDeltaOneIt hm t v⟫_ℂ + star ⟪h, diracDeltaOneIt hm t v⟫_ℂ =
      ∫ ξ : EuclideanSpace ℝ (Fin 3), Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
        ((1 + Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) *
        ∑ bs : Bool × Fin 2, star (diracRapidityFourier1 hm h bs ξ) * diracRapidityFourier1 hm v bs ξ := by
  let φh := diracRapidityFourier1 hm h
  let φv := diracRapidityFourier1 hm v
  have hint_bs (bs : Bool × Fin 2) : Integrable (fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
      (star (φh bs ξ) * φv bs ξ)) volume :=
    ((L2.integrable_inner (𝕜 := ℂ) (φh bs) (φv bs)).norm).mono'
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul
        (EuclideanSpace.proj 0).continuous)).mul continuous_const)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (φh bs)).star.mul (Lp.aestronglyMeasurable (φv bs))))
      (ae_of_all _ fun ξ => by
        dsimp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.inner_apply, ← Complex.star_def, mul_comm])
  have hI1 : ⟪h, diracDeltaOneIt hm t v⟫_ℂ = ∫ ξ, Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
      ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ := by
    rw [← (diracRapidityFourier1 hm).inner_map_map, PiLp.inner_apply]
    have hterm (bs : Bool × Fin 2) : ⟪φh bs, diracRapidityFourier1 hm (diracDeltaOneIt hm t v) bs⟫_ℂ =
        ∫ ξ, Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) * (star (φh bs ξ) * φv bs ξ) := by
      rw [L2.inner_def]; refine integral_congr_ae ((diracRapidityFourier1_deltaOneIt hm t v bs).mono fun ξ hξ => ?_)
      dsimp only; rw [hξ]; dsimp only; rw [RCLike.inner_apply, ← Complex.star_def]; ring
    rw [Finset.sum_congr rfl fun bs _ => hterm bs, ← integral_finsetSum Finset.univ fun bs _ => hint_bs bs]
    exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [Finset.mul_sum])
  have hI2 : star ⟪h, diracDeltaOneIt hm t v⟫_ℂ = ∫ ξ, Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
      (((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ) := by
    rw [hI1, Complex.star_def, ← integral_conj,
      ← flipCoord0.measurePreserving.integral_comp flipCoord0.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    refine integral_congr_ae ((diracOneParticle_bwFixed_pair_ae hm hhd hheq hvd hveq).mono fun ξ hξ => ?_)
    have h0 : (flipCoord0 ξ) 0 = -(ξ 0) := by simp [flipCoord0, flipTransverse3]
    dsimp only at hξ ⊢; rw [h0, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hsum_eq : (starRingEnd ℂ) (∑ bs : Bool × Fin 2, star (φh bs (flipCoord0 ξ)) * φv bs (flipCoord0 ξ)) =
        ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ := by
      rw [hξ, map_mul, Complex.conj_ofReal, map_sum]; congr 1
      exact Finset.sum_congr rfl fun bs _ => by rw [map_mul, ← Complex.star_def, star_star, mul_comm]
    simp_rw [Complex.star_def] at hsum_eq ⊢
    rw [hsum_eq,
      show ((4 * Real.pi ^ 2 * t * -(ξ 0) : ℝ) : ℂ) * -I = ((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I by push_cast; ring]
  have hint1 : Integrable (fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
      ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ) volume :=
    (integrable_finsetSum Finset.univ fun bs _ => hint_bs bs).congr (ae_of_all _ fun ξ => by dsimp only; rw [Finset.mul_sum])
  have hδint : Integrable (fun ξ => ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ) volume := by
    refine (integrable_finsetSum Finset.univ fun bs _ => L2.integrable_inner (𝕜 := ℂ)
      (diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨h, hhd⟩) bs)
      (diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨v, hvd⟩) bs)).congr ?_
    filter_upwards [ae_all_iff.mpr fun bs => diracRapidityFourier1_deltaOneHalf hm ⟨h, hhd⟩ bs,
      ae_all_iff.mpr fun bs => diracRapidityFourier1_deltaOneHalf hm ⟨v, hvd⟩ bs] with ξ h1 h2
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs _ => ?_
    rw [h1 bs, h2 bs, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]
    have hsq : ((deltaOneHalfWeight ξ : ℝ) : ℂ) * ((deltaOneHalfWeight ξ : ℝ) : ℂ) =
        ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1; unfold deltaOneHalfWeight; rw [← Real.exp_add]; congr 1; ring
    calc ((deltaOneHalfWeight ξ : ℝ) : ℂ) * φv bs ξ * (((deltaOneHalfWeight ξ : ℝ) : ℂ) * star (φh bs ξ))
        = (((deltaOneHalfWeight ξ : ℝ) : ℂ) * ((deltaOneHalfWeight ξ : ℝ) : ℂ)) * (star (φh bs ξ) * φv bs ξ) := by ring
      _ = ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh bs ξ) * φv bs ξ) := by rw [hsq]
  have hint2 : Integrable (fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
      (((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ)) volume :=
    hδint.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (EuclideanSpace.proj 0).continuous)).mul continuous_const)).aestronglyMeasurable.mul
      hδint.aestronglyMeasurable) (ae_of_all _ fun ξ => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [hI2, hI1, ← integral_add hint1 hint2]
  exact integral_congr_ae (ae_of_all _ fun ξ => by dsimp only; rw [Complex.ofReal_add, Complex.ofReal_one]; ring)

private lemma diracOneParticle_gaussian_mollify_eq {m : ℝ} (hm : 0 < m)
    {h v : Lp ℂ 2 (diracModeMeasure m)}
    (hhd : h ∈ diracDeltaOneHalfDomain hm) (hheq : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨h, hhd⟩) = h)
    (hvd : v ∈ diracDeltaOneHalfDomain hm) (hveq : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨v, hvd⟩) = v)
    (hre_t : ∀ t : ℝ, ⟪h, diracDeltaOneIt hm t v⟫_ℂ + star ⟪h, diracDeltaOneIt hm t v⟫_ℂ = 0) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), (gaussModWeight (ξ 0) : ℂ) *
      ∑ bs : Bool × Fin 2, star (diracRapidityFourier1 hm h bs ξ) * diracRapidityFourier1 hm v bs ξ = 0 := by
  let φh := diracRapidityFourier1 hm h
  let φv := diracRapidityFourier1 hm v
  have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      (Real.exp (-p.1 ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * p.1 * p.2 0 : ℝ) : ℂ) * I) *
        ((1 + Real.exp (4 * Real.pi ^ 2 * p.2 0) : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, star (φh bs p.2) * φv bs p.2)
      ((volume : Measure ℝ).prod volume) := by
    have hg1 : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by simpa using integrable_exp_neg_mul_sq one_pos
    have ha : Integrable (fun ξ => ∑ bs : Bool × Fin 2, ‖star (φh bs ξ) * φv bs ξ‖) volume :=
      integrable_finsetSum Finset.univ fun bs _ => (L2.integrable_inner (𝕜 := ℂ) (φh bs) (φv bs)).norm.congr
        (ae_of_all _ fun ξ => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm])
    have hb : Integrable (fun ξ => Real.exp (4 * Real.pi ^ 2 * ξ 0) * ∑ bs : Bool × Fin 2, ‖star (φh bs ξ) * φv bs ξ‖) volume := by
      refine (integrable_finsetSum Finset.univ fun bs _ => (L2.integrable_inner (𝕜 := ℂ)
        (diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨h, hhd⟩) bs)
        (diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨v, hvd⟩) bs)).norm).congr ?_
      filter_upwards [ae_all_iff.mpr fun bs => diracRapidityFourier1_deltaOneHalf hm ⟨h, hhd⟩ bs,
        ae_all_iff.mpr fun bs => diracRapidityFourier1_deltaOneHalf hm ⟨v, hvd⟩ bs] with ξ h1 h2
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun bs _ => ?_
      rw [h1 bs, h2 bs, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]
      have hsq : ((deltaOneHalfWeight ξ : ℝ) : ℂ) * ((deltaOneHalfWeight ξ : ℝ) : ℂ) =
          ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; unfold deltaOneHalfWeight; rw [← Real.exp_add]; congr 1; ring
      rw [show ((deltaOneHalfWeight ξ : ℝ) : ℂ) * φv bs ξ * (((deltaOneHalfWeight ξ : ℝ) : ℂ) * star (φh bs ξ)) =
          ((Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * (star (φh bs ξ) * φv bs ξ) by rw [← hsq]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hg2 : Integrable (fun ξ => (1 + Real.exp (4 * Real.pi ^ 2 * ξ 0)) * ∑ bs : Bool × Fin 2, ‖star (φh bs ξ) * φv bs ξ‖) volume :=
      (ha.add hb).congr (ae_of_all _ fun ξ => by dsimp only [Pi.add_apply]; ring)
    refine (hg1.mul_prod hg2).mono' ?_ (ae_of_all _ fun p => ?_)
    · have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (Real.exp (-p.1 ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * p.1 * p.2 0 : ℝ) : ℂ) * I) *
            ((1 + Real.exp (4 * Real.pi ^ 2 * p.2 0) : ℝ) : ℂ) := by fun_prop
      exact hc.aestronglyMeasurable.mul ((Finset.aestronglyMeasurable_sum Finset.univ fun bs _ =>
        (Lp.aestronglyMeasurable (φh bs)).star.mul (Lp.aestronglyMeasurable (φv bs))).comp_snd)
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 + Real.exp (4 * Real.pi ^ 2 * p.2 0)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) (Real.exp_pos _).le
  have h0 : (0 : ℂ) = ∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * (⟪h, diracDeltaOneIt hm t v⟫_ℂ + star ⟪h, diracDeltaOneIt hm t v⟫_ℂ) := by
    simp only [hre_t, mul_zero, integral_zero]
  have hstep1 : (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * (⟪h, diracDeltaOneIt hm t v⟫_ℂ + star ⟪h, diracDeltaOneIt hm t v⟫_ℂ)) =
      ∫ t : ℝ, ∫ ξ : EuclideanSpace ℝ (Fin 3), (Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
        ((1 + Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ :=
    integral_congr_ae (ae_of_all _ fun t => by
      dsimp only; rw [diracOneParticle_pair_boost_eq hm hhd hheq hvd hveq t, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ξ => by ring))
  rw [← h0] at hstep1; rw [integral_integral_swap hprod_int] at hstep1
  refine (integral_congr_ae (ae_of_all _ fun ξ => ?_)).symm.trans hstep1.symm
  have hf1 : (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) *
        ((1 + Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ) =
      (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I)) *
        (((1 + Real.exp (4 * Real.pi ^ 2 * ξ 0) : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, star (φh bs ξ) * φv bs ξ) := by
    rw [← integral_mul_const]; exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [hf1, gaussian_boost_fourier (ξ 0)]; unfold gaussModWeight
  simp only [Complex.ofReal_mul]; dsimp only [φh, φv]; ring

/-- **Exact 1-Particle Dirac Modular Identification (`K(W_R) = H_BW`):**
Every vector `w ∈ dom(δ₁^{1/2})` fixed by `J₁ · δ₁^{1/2}` lies in `K(W_R)`. -/
theorem diracWedgeRealSubspace_eq_bwFixedSubspace {m : ℝ} (hm : 0 < m) :
    diracWedgeRealSubspace hm = diracBWFixedSubspace hm := by
  refine le_antisymm (diracWedgeRealSubspace_le_bwFixedSubspace hm) fun w hw => ?_
  obtain ⟨k, hk, horth⟩ := exists_real_orth_decomp_dirac (diracWedgeRealSubspace hm)
    (diracWedgeRealSubspace0 hm).isClosed_topologicalClosure w
  set v := w - k
  have hv_bw : v ∈ diracBWFixedSubspace hm :=
    (diracBWFixedSubspace hm).sub_mem hw (diracWedgeRealSubspace_le_bwFixedSubspace hm hk)
  obtain ⟨hvd, hveq⟩ := hv_bw
  have hv_zero : v = 0 := by
    let φv := diracRapidityFourier1 hm v
    have hM_mem (bs : Bool × Fin 2) : MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) => (gaussModWeight (ξ 0) : ℂ) * φv bs ξ) 2 volume :=
      ((Lp.memLp (φv bs)).norm.const_mul (Real.sqrt Real.pi * (1 + Real.exp 1))).mono'
        ((Complex.continuous_ofReal.comp (by unfold gaussModWeight; fun_prop)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (φv bs)))
        (ae_of_all _ fun ξ => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussModWeight_pos _).le]
          exact mul_le_mul_of_nonneg_right (gaussModWeight_le _) (norm_nonneg _))
    let Tv : Lp ℂ 2 (diracModeMeasure m) := (diracRapidityFourier1 hm).symm (WithLp.toLp 2 fun bs => (hM_mem bs).toLp _)
    have hTv_zero : Tv = 0 := by
      refine eq_zero_of_orth_dense_span (diracOneParticle_reeh_schlieder_cyclicity hm) fun h hh0 => ?_
      have hh : h ∈ diracWedgeRealSubspace hm := Submodule.le_topologicalClosure _ hh0
      obtain ⟨hhd, hheq⟩ := diracWedgeRealSubspace_le_bwFixedSubspace hm hh
      have hre_t (t : ℝ) : ⟪h, diracDeltaOneIt hm t v⟫_ℂ + star ⟪h, diracDeltaOneIt hm t v⟫_ℂ = 0 := by
        have h0 := horth (diracDeltaOneIt hm (-t) h) (diracDeltaOneIt_preserves_wedgeRealSubspace hm (-t) hh)
        have hshift : ⟪diracDeltaOneIt hm (-t) h, v⟫_ℂ = ⟪h, diracDeltaOneIt hm t v⟫_ℂ := by
          change ⟪diracBoostOneParticle hm (-2 * Real.pi * (-t)) h, v⟫_ℂ = ⟪h, diracBoostOneParticle hm (-2 * Real.pi * t) v⟫_ℂ
          rw [← (diracBoostOneParticle hm (-2 * Real.pi * t)).inner_map_map, ← diracBoostOneParticle_add]
          have : -2 * Real.pi * t + -2 * Real.pi * -t = 0 := by ring
          rw [this, diracBoostOneParticle_zero]
        rw [hshift] at h0; apply Complex.ext
        · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re]; linarith
        · simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.zero_im]; ring
      have hmoll := diracOneParticle_gaussian_mollify_eq hm hhd hheq hvd hveq hre_t
      have hhTv : ⟪h, Tv⟫_ℂ = 0 := by
        rw [← (diracRapidityFourier1 hm).inner_map_map, PiLp.inner_apply]
        have hTv_ae (bs : Bool × Fin 2) : (diracRapidityFourier1 hm Tv bs : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
            fun ξ => (gaussModWeight (ξ 0) : ℂ) * φv bs ξ := by
          dsimp only [Tv]; rw [(diracRapidityFourier1 hm).apply_symm_apply]; exact (hM_mem bs).coeFn_toLp
        have hterm (bs : Bool × Fin 2) : ⟪diracRapidityFourier1 hm h bs, diracRapidityFourier1 hm Tv bs⟫_ℂ =
            ∫ ξ, (gaussModWeight (ξ 0) : ℂ) * (star (diracRapidityFourier1 hm h bs ξ) * φv bs ξ) := by
          rw [L2.inner_def]; refine integral_congr_ae ((hTv_ae bs).mono fun ξ hξ => ?_)
          dsimp only; rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring
        have hint_g (bs : Bool × Fin 2) : Integrable (fun ξ => (gaussModWeight (ξ 0) : ℂ) *
            (star (diracRapidityFourier1 hm h bs ξ) * φv bs ξ)) volume :=
          (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourier1 hm h bs) (diracRapidityFourier1 hm Tv bs)).congr
            ((hTv_ae bs).mono fun ξ hξ => by dsimp only; rw [hξ, RCLike.inner_apply, ← Complex.star_def]; ring)
        simp_rw [hterm]; rw [← integral_finsetSum Finset.univ fun bs _ => hint_g bs,
          integral_congr_ae (ae_of_all _ fun ξ => (Finset.mul_sum _ _ _).symm), hmoll]
      rw [(inner_conj_symm Tv h).symm, hhTv, map_zero]
    apply (diracRapidityFourier1 hm).injective; rw [map_zero]; ext bs : 1; apply Lp.ext
    have hT0 : (hM_mem bs).toLp _ = 0 := by
      have h := congr_arg (fun z => diracRapidityFourier1 hm z bs) hTv_zero
      dsimp only [Tv] at h; rwa [map_zero, (diracRapidityFourier1 hm).apply_symm_apply] at h
    filter_upwards [(hM_mem bs).coeFn_toLp, Lp.ext_iff.mp hT0,
      Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ h1 h2 h3
    have hmul : (gaussModWeight (ξ 0) : ℂ) * φv bs ξ = 0 := by rw [← h1, h2, h3]; rfl
    exact ((mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (gaussModWeight_pos _).ne')).trans h3.symm
  have hwk : w = k := sub_eq_zero.mp hv_zero
  exact hwk ▸ hk

/-! ### Section 2: Genuine 1-Particle Tomita Operator & Bisognano–Wichmann Theorem -/

lemma diracWedgeRealSubspace_inter_I_eq_bot {m : ℝ} (hm : 0 < m)
    {h : Lp ℂ 2 (diracModeMeasure m)} (h1 : h ∈ diracWedgeRealSubspace hm)
    (h2 : I • h ∈ diracWedgeRealSubspace hm) : h = 0 := by
  obtain ⟨hd, heq⟩ := diracWedgeRealSubspace_le_bwFixedSubspace hm h1
  obtain ⟨hdI, heqI⟩ := diracWedgeRealSubspace_le_bwFixedSubspace hm h2
  have hsub : (⟨I • h, hdI⟩ : diracDeltaOneHalfDomain hm) = I • ⟨h, hd⟩ := rfl
  rw [hsub, map_smul, map_smulₛₗ, Complex.conj_I, heq] at heqI
  have h2I : (2 : ℂ) • (I • h) = 0 := by
    have : I • h - (-I) • h = 0 := sub_eq_zero.mpr heqI.symm
    calc (2 : ℂ) • (I • h) = I • h - (-I) • h := by module
      _ = 0 := this
  have hIh : I • h = 0 := (smul_eq_zero.mp h2I).resolve_left (by norm_num)
  exact (smul_eq_zero.mp hIh).resolve_left Complex.I_ne_zero

/-- Genuine 1-particle Dirac Tomita graphs `s₁₀` (on `K₀ + i K₀`) and `s₁` (on `K + i K`):
`h₁ + i h₂ ↦ h₁ - i h₂` (NOT defined by boosts!). -/
def diracOneParticleTomitaGraph0 {m : ℝ} (hm : 0 < m) :
    Set (Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m)) :=
  { p | ∃ h₁ ∈ diracWedgeRealSubspace0 hm, ∃ h₂ ∈ diracWedgeRealSubspace0 hm,
    p.1 = h₁ + I • h₂ ∧ p.2 = h₁ - I • h₂ }

def diracOneParticleTomitaGraph {m : ℝ} (hm : 0 < m) :
    Set (Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m)) :=
  { p | ∃ h₁ ∈ diracWedgeRealSubspace hm, ∃ h₂ ∈ diracWedgeRealSubspace hm,
    p.1 = h₁ + I • h₂ ∧ p.2 = h₁ - I • h₂ }

private lemma hilbert_tomitaGraph_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (A : D →ₗ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H) (hJ_inv : ∀ x : H, J (J x) = x)
    (hJA_mem : ∀ u : D, ∃ hv : J (A u) ∈ D, A ⟨J (A u), hv⟩ = J u.1)
    (K : Set H) (hK_eq : ∀ u : H, u ∈ K ↔ ∃ hd : u ∈ D, J (A ⟨u, hd⟩) = u) :
    { p : H × H | ∃ h₁ ∈ K, ∃ h₂ ∈ K, p.1 = h₁ + I • h₂ ∧ p.2 = h₁ - I • h₂ } =
      { p : H × H | ∃ hd : p.1 ∈ D, J (A ⟨p.1, hd⟩) = p.2 } := by
  ext ⟨u, v⟩; constructor
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl, rfl⟩
    obtain ⟨hd₁, heq₁⟩ := (hK_eq h₁).mp hh₁
    obtain ⟨hd₂, heq₂⟩ := (hK_eq h₂).mp hh₂
    have hdu : h₁ + I • h₂ ∈ D := D.add_mem hd₁ (D.smul_mem I hd₂)
    refine ⟨hdu, ?_⟩
    have hsub : (⟨h₁ + I • h₂, hdu⟩ : D) = ⟨h₁, hd₁⟩ + I • ⟨h₂, hd₂⟩ := Subtype.ext rfl
    rw [hsub, map_add, map_smul, map_add, map_smulₛₗ, Complex.conj_I, heq₁, heq₂, neg_smul, sub_eq_add_neg]
  · rintro ⟨hdu, heq⟩
    dsimp only at hdu heq
    obtain ⟨hdv, hveq⟩ := hJA_mem ⟨u, hdu⟩
    have hdv' : v ∈ D := heq ▸ hdv
    have hveq' : J (A ⟨v, hdv'⟩) = u := by
      have h1 : A ⟨v, hdv'⟩ = J u := by cases heq; exact hveq
      rw [h1, hJ_inv]
    let h₁ := ((1 / 2 : ℝ) : ℂ) • (u + v)
    let h₂ := ((-1 / 2 : ℝ) : ℂ) • (I • (u - v))
    have hh₁ : h₁ ∈ K := (hK_eq h₁).mpr ⟨D.smul_mem _ (D.add_mem hdu hdv'), by
      have hsub : (⟨h₁, D.smul_mem _ (D.add_mem hdu hdv')⟩ : D) = ((1 / 2 : ℝ) : ℂ) • (⟨u, hdu⟩ + ⟨v, hdv'⟩) := Subtype.ext rfl
      rw [hsub, map_smul, map_add, map_smulₛₗ, Complex.conj_ofReal, map_add, heq, hveq', add_comm]⟩
    have hh₂ : h₂ ∈ K := (hK_eq h₂).mpr ⟨D.smul_mem _ (D.smul_mem I (D.sub_mem hdu hdv')), by
      have hsub : (⟨h₂, D.smul_mem _ (D.smul_mem I (D.sub_mem hdu hdv'))⟩ : D) =
          ((-1 / 2 : ℝ) : ℂ) • (I • (⟨u, hdu⟩ - ⟨v, hdv'⟩)) := Subtype.ext rfl
      rw [hsub, map_smul A, map_smul A, map_sub A, map_smulₛₗ J, Complex.conj_ofReal,
        map_smulₛₗ J, Complex.conj_I, map_sub J, heq, hveq']
      change ((-1 / 2 : ℝ) : ℂ) • ((-I) • (v - u)) = ((-1 / 2 : ℝ) : ℂ) • (I • (u - v))
      congr 1; rw [neg_smul, ← smul_neg, neg_sub]⟩
    have hcoeff : I * ((-1 / 2 : ℝ) : ℂ) * I = ((1 / 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (-1 / 2 : ℂ) * Complex.I_sq
    refine ⟨h₁, hh₁, h₂, hh₂, ?_, ?_⟩
    · change u = ((1 / 2 : ℝ) : ℂ) • (u + v) + I • (((-1 / 2 : ℝ) : ℂ) • (I • (u - v)))
      rw [smul_smul, smul_smul, hcoeff]; push_cast; module
    · change v = ((1 / 2 : ℝ) : ℂ) • (u + v) - I • (((-1 / 2 : ℝ) : ℂ) • (I • (u - v)))
      rw [smul_smul, smul_smul, hcoeff]; push_cast; module

private lemma diracOneParticle_tomitaGraph_eq {m : ℝ} (hm : 0 < m) :
    diracOneParticleTomitaGraph hm =
      { p : Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m) |
        ∃ hd : p.1 ∈ diracDeltaOneHalfDomain hm,
          diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨p.1, hd⟩) = p.2 } := by
  unfold diracOneParticleTomitaGraph
  exact hilbert_tomitaGraph_eq (diracDeltaOneHalf hm) (diracWedgeConjOneParticle hm)
    (diracWedgeConjOneParticle_involutive hm) (diracWedgeConj_deltaOneHalf_mem hm)
    (diracWedgeRealSubspace hm : Set _) fun u => by
      change u ∈ diracWedgeRealSubspace hm ↔ u ∈ diracBWFixedSubspace hm
      rw [diracWedgeRealSubspace_eq_bwFixedSubspace hm]

/-- **1-Particle 4D Massive Dirac Bisognano–Wichmann Theorem:**
The genuine Tomita involution `s₁(h₁ + i h₂) = h₁ - i h₂` on `K(W_R) + i K(W_R)` is closed,
equals the closure of `s₁₀` on `K₀(W_R) + i K₀(W_R)`, and has exact polar decomposition
`graph(s₁) = graph(J₁ · δ₁^{1/2})` with `J₁ = Z₁ Θ₁ piRotX1₁` and `δ₁^{it} = U₁(Λ₁(-2π t))`. -/
theorem diracOneParticle_bisognano_wichmann {m : ℝ} (hm : 0 < m) :
    diracOneParticleTomitaGraph hm =
      { p : Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m) |
        ∃ hd : p.1 ∈ diracDeltaOneHalfDomain hm,
          diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨p.1, hd⟩) = p.2 } ∧
    closure (diracOneParticleTomitaGraph0 hm) = diracOneParticleTomitaGraph hm := by
  have hgraph := diracOneParticle_tomitaGraph_eq hm
  refine ⟨hgraph, le_antisymm (closure_minimal (fun p ⟨h₁, hh₁, h₂, hh₂, hp1, hp2⟩ =>
      ⟨h₁, Submodule.le_topologicalClosure _ hh₁, h₂, Submodule.le_topologicalClosure _ hh₂, hp1, hp2⟩)
      (hgraph ▸ diracWedgeConj_deltaOneHalf_closed hm)) ?_⟩
  rintro ⟨u, v⟩ ⟨h₁, hh₁, h₂, hh₂, rfl, rfl⟩
  change h₁ ∈ closure (diracWedgeRealSubspace0 hm : Set _) at hh₁
  change h₂ ∈ closure (diracWedgeRealSubspace0 hm : Set _) at hh₂
  rw [Metric.mem_closure_iff] at hh₁ hh₂ ⊢; intro ε hε
  obtain ⟨x₁, hx₁, hd₁⟩ := hh₁ (ε / 2) (half_pos hε)
  obtain ⟨x₂, hx₂, hd₂⟩ := hh₂ (ε / 2) (half_pos hε)
  refine ⟨(x₁ + I • x₂, x₁ - I • x₂), ⟨x₁, hx₁, x₂, hx₂, rfl, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]; constructor
  · calc dist (h₁ + I • h₂) (x₁ + I • x₂) = ‖(h₁ - x₁) + I • (h₂ - x₂)‖ := by rw [dist_eq_norm]; congr 1; module
      _ ≤ ‖h₁ - x₁‖ + ‖I • (h₂ - x₂)‖ := norm_add_le _ _
      _ = dist h₁ x₁ + dist h₂ x₂ := by rw [norm_smul, Complex.norm_I, one_mul, dist_eq_norm, dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add hd₁ hd₂
      _ = ε := add_halves ε
  · calc dist (h₁ - I • h₂) (x₁ - I • x₂) = ‖(h₁ - x₁) - I • (h₂ - x₂)‖ := by rw [dist_eq_norm]; congr 1; module
      _ ≤ ‖h₁ - x₁‖ + ‖I • (h₂ - x₂)‖ := norm_sub_le _ _
      _ = dist h₁ x₁ + dist h₂ x₂ := by rw [norm_smul, Complex.norm_I, one_mul, dist_eq_norm, dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add hd₁ hd₂
      _ = ε := add_halves ε

/-! ### Section 3: 1-Particle Twisted Wedge Duality & Failure of Untwisted `Θ₁ piRotX1₁` -/

private lemma diracOneParticle_sympCompl_eq_J {m : ℝ} (hm : 0 < m) :
    (diracSympCompl (diracWedgeRealSubspace hm) : Set (Lp ℂ 2 (diracModeMeasure m))) =
      diracWedgeConjOneParticle hm '' (diracWedgeRealSubspace hm : Set _) := by
  ext ψ; constructor
  · intro hψ
    have hJψ_mem : diracWedgeConjOneParticle hm ψ ∈ diracBWFixedSubspace hm := by
      have hadj : ∀ u : diracDeltaOneHalfDomain hm, ⟪diracDeltaOneHalf hm u, diracWedgeConjOneParticle hm ψ⟫_ℂ = ⟪u.1, ψ⟫_ℂ := fun u => by
        have hmem : (u.1, diracWedgeConjOneParticle hm (diracDeltaOneHalf hm u)) ∈ diracOneParticleTomitaGraph hm := by
          rw [(diracOneParticle_bisognano_wichmann hm).1]; exact ⟨u.2, rfl⟩
        rcases hmem with ⟨h₁, hh₁, h₂, hh₂, hu, hv⟩
        have h1 : (⟪h₁, ψ⟫_ℂ).im = 0 := hψ h₁ hh₁
        have h2 : (⟪h₂, ψ⟫_ℂ).im = 0 := hψ h₂ hh₂
        have hreal (x : Lp ℂ 2 (diracModeMeasure m)) (hx : (⟪x, ψ⟫_ℂ).im = 0) : ⟪ψ, x⟫_ℂ = ⟪x, ψ⟫_ℂ := by
          rw [← inner_conj_symm]; exact Complex.conj_eq_iff_im.mpr hx
        have hJ_in : ⟪diracDeltaOneHalf hm u, diracWedgeConjOneParticle hm ψ⟫_ℂ =
            ⟪ψ, diracWedgeConjOneParticle hm (diracDeltaOneHalf hm u)⟫_ℂ := by
          have h1' := diracWedgeConjOneParticle_inner hm (diracWedgeConjOneParticle hm ψ) (diracDeltaOneHalf hm u)
          simpa [diracWedgeConjOneParticle_involutive] using h1'.symm
        dsimp only at hu hv
        rw [hJ_in, hv, hu, inner_sub_right, inner_add_left, inner_smul_right, inner_smul_left,
          Complex.conj_I, hreal h₁ h1, hreal h₂ h2]; ring
      obtain ⟨hdom, heq⟩ := diracDeltaOneHalf_selfAdjoint hm hadj
      exact ⟨hdom, by rw [heq]⟩
    rw [← diracWedgeRealSubspace_eq_bwFixedSubspace hm] at hJψ_mem
    exact ⟨diracWedgeConjOneParticle hm ψ, hJψ_mem, diracWedgeConjOneParticle_involutive hm ψ⟩
  · rintro ⟨w, hw, rfl⟩ h hh
    obtain ⟨hdh, heqh⟩ := diracWedgeRealSubspace_le_bwFixedSubspace hm hh
    obtain ⟨hdw, heqw⟩ := diracWedgeRealSubspace_le_bwFixedSubspace hm hw
    have hδw : diracDeltaOneHalf hm ⟨w, hdw⟩ = diracWedgeConjOneParticle hm w := by
      simpa [diracWedgeConjOneParticle_involutive] using congr_arg (diracWedgeConjOneParticle hm) heqw
    have hδh : diracDeltaOneHalf hm ⟨h, hdh⟩ = diracWedgeConjOneParticle hm h := by
      simpa [diracWedgeConjOneParticle_involutive] using congr_arg (diracWedgeConjOneParticle hm) heqh
    have hself : ⟪h, diracWedgeConjOneParticle hm w⟫_ℂ = star ⟪h, diracWedgeConjOneParticle hm w⟫_ℂ := by
      calc ⟪h, diracWedgeConjOneParticle hm w⟫_ℂ = ⟪h, diracDeltaOneHalf hm ⟨w, hdw⟩⟫_ℂ := by rw [hδw]
        _ = ⟪diracDeltaOneHalf hm ⟨h, hdh⟩, w⟫_ℂ := (diracDeltaOneHalf_symm hm ⟨h, hdh⟩ ⟨w, hdw⟩).symm
        _ = ⟪diracWedgeConjOneParticle hm h, w⟫_ℂ := by rw [hδh]
        _ = ⟪diracWedgeConjOneParticle hm w, h⟫_ℂ := by
            have := diracWedgeConjOneParticle_inner hm w (diracWedgeConjOneParticle hm h)
            simpa [diracWedgeConjOneParticle_involutive] using this.symm
        _ = star ⟪h, diracWedgeConjOneParticle hm w⟫_ℂ := (inner_conj_symm _ _).symm
    have him := congr_arg Complex.im hself; simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-- **1-Particle Dirac Modular & Twisted Wedge Duality (`K(W_R)' = J₁ K(W_R) = Z₁ K(W_L)`, `K(W_R)^⊥_ℝ = K(W_L)`):**
Proves exact 1-particle twisted wedge duality AND explicit failure of untwisted `Θ₁ piRotX1₁`. -/
theorem diracOneParticle_twisted_wedge_duality {m : ℝ} (hm : 0 < m) :
    (diracSympCompl (diracWedgeRealSubspace hm) : Set (Lp ℂ 2 (diracModeMeasure m))) =
      diracWedgeConjOneParticle hm '' (diracWedgeRealSubspace hm : Set _) ∧
    (diracSympCompl (diracWedgeRealSubspace hm) : Set (Lp ℂ 2 (diracModeMeasure m))) =
      diracKleinTwistOneParticle m '' (diracLeftWedgeRealSubspace hm : Set _) ∧
    diracRealOrthCompl (diracWedgeRealSubspace hm) = diracLeftWedgeRealSubspace hm ∧
    (∀ h ∈ diracWedgeRealSubspace hm, h ≠ 0 →
      0 < (⟪h, diracOneParticleCPT m (diracPiRotX1OneParticle hm h)⟫_ℂ).im ∧
      diracOneParticleCPT m (diracPiRotX1OneParticle hm h) ∉ diracSympCompl (diracWedgeRealSubspace hm)) := by
  have hsymp_J := diracOneParticle_sympCompl_eq_J hm
  have hJZ : diracWedgeConjOneParticle hm '' (diracWedgeRealSubspace hm : Set _) =
      diracKleinTwistOneParticle m '' (diracLeftWedgeRealSubspace hm : Set _) := by
    rw [← diracOneParticle_untwisted_maps_right_to_left hm, ← Set.image_comp]; rfl
  have horth : diracRealOrthCompl (diracWedgeRealSubspace hm) = diracLeftWedgeRealSubspace hm := by
    ext ψ; constructor
    · intro hψ
      have hZψ : diracKleinTwistOneParticle m ψ ∈ diracSympCompl (diracWedgeRealSubspace hm) := fun h hh => by
        change (⟪h, (-I) • ψ⟫_ℂ).im = 0
        rw [inner_smul_right, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, hψ h hh]; ring
      rw [← SetLike.mem_coe, hsymp_J, hJZ] at hZψ
      rcases hZψ with ⟨u, hu, huψ⟩
      have heq : u = ψ := (diracKleinTwistOneParticle m).injective huψ
      exact heq ▸ hu
    · intro hψ h hh
      have hZψ : diracKleinTwistOneParticle m ψ ∈ diracSympCompl (diracWedgeRealSubspace hm) := by
        rw [← SetLike.mem_coe, hsymp_J, hJZ]; exact ⟨ψ, hψ, rfl⟩
      have him := hZψ h hh
      change (⟪h, (-I) • ψ⟫_ℂ).im = 0 at him
      rw [inner_smul_right, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at him; linarith
  refine ⟨hsymp_J, hsymp_J.trans hJZ, horth, fun h hh hne => ?_⟩
  obtain ⟨hd, heq⟩ := diracWedgeRealSubspace_le_bwFixedSubspace hm hh
  have hδh : diracDeltaOneHalf hm ⟨h, hd⟩ = diracWedgeConjOneParticle hm h := by
    simpa [diracWedgeConjOneParticle_involutive] using congr_arg (diracWedgeConjOneParticle hm) heq
  have hΘ_eq : diracOneParticleCPT m (diracPiRotX1OneParticle hm h) = I • diracWedgeConjOneParticle hm h := by
    change _ = I • ((-I) • diracOneParticleCPT m (diracPiRotX1OneParticle hm h))
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have him : (⟪h, diracOneParticleCPT m (diracPiRotX1OneParticle hm h)⟫_ℂ).im = (⟪h, diracDeltaOneHalf hm ⟨h, hd⟩⟫_ℂ).re := by
    rw [hΘ_eq, ← hδh, inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hpos : 0 < (⟪h, diracDeltaOneHalf hm ⟨h, hd⟩⟫_ℂ).re :=
    lt_of_le_of_ne (diracDeltaOneHalf_nonneg hm ⟨h, hd⟩).1 fun h0 => hne (diracDeltaOneHalf_strict hm ⟨h, hd⟩ h0.symm)
  exact ⟨him ▸ hpos, fun hmem => by linarith [hmem h hh, him]⟩

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
