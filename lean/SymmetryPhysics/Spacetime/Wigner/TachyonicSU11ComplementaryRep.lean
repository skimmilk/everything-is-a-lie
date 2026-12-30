/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Complementary

/-!
# Analytic Complementary Series Representation `C_σ` (`0 < σ < 1/2`) of `SU(1, 1)`

Constructs the genuine complementary-series unitary representations
`su11ComplementaryRep σ hσ0 hσ1 : SU11 →* (SU11ComplementaryHilb →ₗᵢ[ℂ] SU11ComplementaryHilb)`
for `0 < σ < 1/2` and proves full strong continuity on `SU(1, 1)`:
1. Density of the continuous-function image `su11CompEmbed_cont_dense` in `SU11ComplementaryHilb`.
2. Möbius chord identity `su11Act_sub` and exact preservation of the complementary-series kernel
   inner product under the `SU(1, 1)` action `su11CompActC σ A` on `C(S¹)`.
3. Unique dense isometric extension `su11ComplementaryRep σ hσ0 hσ1` and strong continuity
   `su11ComplementaryRep_strongly_continuous`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real Classical
noncomputable section

/-- The `ℂ`-linear map `C(S¹) →ₗ[ℂ] ℓ²(ℤ)` embedding continuous functions into `SU11ComplementaryHilb`. -/
def su11CompContEmb (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    C(SU11Circle, ℂ) →ₗ[ℂ] SU11ComplementaryHilb where
  toFun f := su11CompEmbed σ hσ0 hσ1 (su11ContToL2 f)
  map_add' f₁ f₂ := by rw [su11ContToL2_add, map_add]
  map_smul' c f := by simp only [RingHom.id_apply, su11ContToL2_smul, map_smul]

lemma su11CompContEmb_norm_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (f : C(SU11Circle, ℂ)) :
    ‖su11CompContEmb σ hσ0 hσ1 f‖ ≤ Real.sqrt (su11CompWeight σ 0) * ‖f‖ :=
  (su11CompEmbed_norm_le hσ0 hσ1 _).trans
    (mul_le_mul_of_nonneg_left (su11ContToL2_norm_le f) (Real.sqrt_nonneg _))

/-- The range of `C(S¹)` in `SU11ComplementaryHilb` is dense. -/
lemma su11CompContEmb_denseRange {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    DenseRange (su11CompContEmb σ hσ0 hσ1) := by
  let S : Submodule ℂ SU11ComplementaryHilb := LinearMap.range (su11CompContEmb σ hσ0 hσ1)
  have hS_top : S.topologicalClosure = ⊤ := by
    rw [eq_top_iff]; intro v _
    rw [← S.topologicalClosure.orthogonal_orthogonal]
    intro w hw
    have hw0 : ∀ n : ℤ, (w : ℤ → ℂ) n = 0 := fun n => by
      have hmem : su11CompBasis n ∈ S.topologicalClosure := by
        apply S.le_topologicalClosure
        have hto : su11ContToL2 (fourier (T := 2 * Real.pi) n) = su11FourierVec n := Lp.ext <| by
          filter_upwards [su11ContToL2_coeFn (fourier (T := 2 * Real.pi) n),
            coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := n)] with x h1 h2; rw [h1, h2]
        have hpos : (0 : ℝ) < Real.sqrt (su11CompWeight σ n) :=
          Real.sqrt_pos.mpr (su11CompWeight_pos_and_le hσ0 hσ1 n).1
        have hne : ((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        refine ⟨(((Real.sqrt (su11CompWeight σ n) : ℝ) : ℂ)⁻¹) • fourier (T := 2 * Real.pi) n, ?_⟩
        change su11CompEmbed σ hσ0 hσ1 (su11ContToL2 _) = _
        rw [su11ContToL2_smul, map_smul, hto, su11CompEmbed_fourier, smul_smul, inv_mul_cancel₀ hne, one_smul]
      have h0 : ⟪su11CompBasis n, w⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hw _ hmem
      simpa [su11CompBasis, lp.inner_single_left] using h0
    have hw_zero : w = 0 := by ext n; exact hw0 n
    rw [hw_zero, inner_zero_left]
  intro v
  have hv : v ∈ closure (S : Set SU11ComplementaryHilb) := by
    rw [← Submodule.topologicalClosure_coe, hS_top]; trivial
  exact hv

/-- Exact Möbius chord identity for `B ∈ SU(1, 1)`:
`su11Act B z - su11Act B w = (z - w) / (su11Denom B z * su11Denom B w)`. -/
lemma su11Act_sub (B : SU11) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    su11Act B z - su11Act B w = (z - w) / (su11Denom B z * su11Denom B w) := by
  have hdz : su11Denom B z ≠ 0 := su11Denom_ne_zero B hz
  have hdw : su11Denom B w ≠ 0 := su11Denom_ne_zero B hw
  have hdet : B.1.1 0 0 * B.1.1 1 1 - B.1.1 0 1 * B.1.1 1 0 = 1 := by
    have h := B.1.2; rwa [Matrix.det_fin_two] at h
  change (B.1.1 0 0 * z + B.1.1 0 1) / (B.1.1 1 0 * z + B.1.1 1 1) -
      (B.1.1 0 0 * w + B.1.1 0 1) / (B.1.1 1 0 * w + B.1.1 1 1) =
    (z - w) / ((B.1.1 1 0 * z + B.1.1 1 1) * (B.1.1 1 0 * w + B.1.1 1 1))
  have hdz' : B.1.1 1 0 * z + B.1.1 1 1 ≠ 0 := hdz
  have hdw' : B.1.1 1 0 * w + B.1.1 1 1 ≠ 0 := hdw
  rw [div_sub_div _ _ hdz' hdw']
  congr 1
  linear_combination (z - w) * hdet

/-- Complementary-series `SU(1, 1)` action on continuous functions `C(S¹, ℂ)`:
`(π_σ(A) f)(x) = ‖su11Denom A⁻¹ (circleToℂ x)‖^{-(1 + 2σ)} · f(su11CircleMap A⁻¹ x)`. -/
def su11CompActC (σ : ℝ) (A : SU11) (f : C(SU11Circle, ℂ)) : C(SU11Circle, ℂ) where
  toFun x := ((‖su11Denom A⁻¹ (circleToℂ x)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ) * f (su11CircleMap A⁻¹ x)
  continuous_toFun := by
    have hden : Continuous (fun x : SU11Circle => ‖su11Denom A⁻¹ (circleToℂ x)‖) :=
      continuous_norm.comp ((continuous_const.mul continuous_circleToℂ).add continuous_const)
    have hpow : Continuous (fun x : SU11Circle => ‖su11Denom A⁻¹ (circleToℂ x)‖ ^ (-(1 + 2 * σ))) :=
      hden.rpow_const fun x => Or.inl (norm_ne_zero_iff.mpr (su11Denom_ne_zero A⁻¹ (circleToℂ_norm x).le))
    exact (Complex.continuous_ofReal.comp hpow).mul (f.continuous.comp (continuous_su11CircleMap A⁻¹))

lemma su11CompActC_apply (σ : ℝ) (A : SU11) (f : C(SU11Circle, ℂ)) (x : SU11Circle) :
    su11CompActC σ A f x =
      ((‖su11Denom A⁻¹ (circleToℂ x)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ) * f (su11CircleMap A⁻¹ x) := rfl

lemma su11CompActC_add (σ : ℝ) (A : SU11) (f₁ f₂ : C(SU11Circle, ℂ)) :
    su11CompActC σ A (f₁ + f₂) = su11CompActC σ A f₁ + su11CompActC σ A f₂ := by
  ext x; simp [su11CompActC_apply, mul_add]

lemma su11CompActC_smul (σ : ℝ) (A : SU11) (c : ℂ) (f : C(SU11Circle, ℂ)) :
    su11CompActC σ A (c • f) = c • su11CompActC σ A f := by
  ext x; simp [su11CompActC_apply]; ring

lemma su11CompActC_one (σ : ℝ) (f : C(SU11Circle, ℂ)) :
    su11CompActC σ 1 f = f := by
  ext x; simp [su11CompActC_apply, inv_one, su11Denom_one, su11CircleMap_one]

lemma su11CompActC_mul (σ : ℝ) (A B : SU11) (f : C(SU11Circle, ℂ)) :
    su11CompActC σ (A * B) f = su11CompActC σ A (su11CompActC σ B f) := by
  ext x
  simp only [su11CompActC_apply, _root_.mul_inv_rev]
  rw [su11Denom_mul B⁻¹ A⁻¹ (circleToℂ_norm x).le, norm_mul,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.ofReal_mul,
    su11CircleMap_mul B⁻¹ A⁻¹ x, circleToℂ_su11CircleMap]
  ring

/-- **Exact Kernel Inner-Product Invariance on `C(S¹)`:**
`su11CompActC σ A` preserves the `SU11ComplementaryHilb` inner product identically. -/
theorem su11CompActC_inner {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (A : SU11) (f g : C(SU11Circle, ℂ)) :
    ⟪su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A f),
      su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A g)⟫_ℂ =
    ⟪su11CompContEmb σ hσ0 hσ1 f, su11CompContEmb σ hσ0 hσ1 g⟫_ℂ := by
  dsimp only [su11CompContEmb, LinearMap.coe_mk, AddHom.coe_mk]
  rw [su11CompEmbed_inner_continuous hσ0 hσ1, su11CompEmbed_inner_continuous hσ0 hσ1]
  set B : SU11 := A⁻¹
  -- Pointwise identity transforming the integrand into the `su11CircleMap B` pullback
  have hpt (x y : SU11Circle) :
      ((‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
          star (su11CompActC σ A f x) * su11CompActC σ A g y =
      (((‖su11Denom B (circleToℂ x)‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        ((((‖su11Denom B (circleToℂ y)‖ ^ 2)⁻¹ : ℝ) : ℂ) *
          (((‖circleToℂ (su11CircleMap B x) - circleToℂ (su11CircleMap B y)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
            star (f (su11CircleMap B x)) * g (su11CircleMap B y))) := by
    have hdx_pos : 0 < ‖su11Denom B (circleToℂ x)‖ :=
      norm_pos_iff.mpr (su11Denom_ne_zero B (circleToℂ_norm x).le)
    have hdy_pos : 0 < ‖su11Denom B (circleToℂ y)‖ :=
      norm_pos_iff.mpr (su11Denom_ne_zero B (circleToℂ_norm y).le)
    have hsub : ‖circleToℂ (su11CircleMap B x) - circleToℂ (su11CircleMap B y)‖ =
        ‖circleToℂ x - circleToℂ y‖ / (‖su11Denom B (circleToℂ x)‖ * ‖su11Denom B (circleToℂ y)‖) := by
      rw [circleToℂ_su11CircleMap, circleToℂ_su11CircleMap,
        su11Act_sub B (circleToℂ_norm x).le (circleToℂ_norm y).le, norm_div, norm_mul]
    have hpow_sub : ‖circleToℂ x - circleToℂ y‖ ^ (-1 + 2 * σ) =
        ‖circleToℂ (su11CircleMap B x) - circleToℂ (su11CircleMap B y)‖ ^ (-1 + 2 * σ) *
          ‖su11Denom B (circleToℂ x)‖ ^ (-1 + 2 * σ) * ‖su11Denom B (circleToℂ y)‖ ^ (-1 + 2 * σ) := by
      have hmul : ‖circleToℂ x - circleToℂ y‖ =
          ‖circleToℂ (su11CircleMap B x) - circleToℂ (su11CircleMap B y)‖ *
            (‖su11Denom B (circleToℂ x)‖ * ‖su11Denom B (circleToℂ y)‖) := by
        rw [hsub]; field_simp [hdx_pos.ne', hdy_pos.ne']
      rw [hmul, Real.mul_rpow (norm_nonneg _) (mul_nonneg hdx_pos.le hdy_pos.le),
        Real.mul_rpow hdx_pos.le hdy_pos.le, mul_assoc]
    have hcomb (d : ℝ) (hd : 0 < d) :
        d ^ (-1 + 2 * σ) * d ^ (-(1 + 2 * σ)) = (d ^ 2)⁻¹ := by
      rw [← Real.rpow_add hd, show (-1 + 2 * σ) + -(1 + 2 * σ) = (-2 : ℝ) by ring,
        Real.rpow_neg hd.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [su11CompActC_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hpow_sub]
    have hx := hcomb ‖su11Denom B (circleToℂ x)‖ hdx_pos
    have hy := hcomb ‖su11Denom B (circleToℂ y)‖ hdy_pos
    change _ = _
    have hcx : ((‖su11Denom B (circleToℂ x)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
        ((‖su11Denom B (circleToℂ x)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ) =
        (((‖su11Denom B (circleToℂ x)‖ ^ 2)⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hx]
    have hcy : ((‖su11Denom B (circleToℂ y)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
        ((‖su11Denom B (circleToℂ y)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ) =
        (((‖su11Denom B (circleToℂ y)‖ ^ 2)⁻¹ : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, hy]
    rw [Complex.ofReal_mul, Complex.ofReal_mul]
    calc ((‖circleToℂ (su11CircleMap B x) - circleToℂ (su11CircleMap B y)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
          ((‖su11Denom B (circleToℂ x)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
          ((‖su11Denom B (circleToℂ y)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
          (((‖su11Denom B (circleToℂ x)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ) * (starRingEnd ℂ) (f (su11CircleMap B x))) *
          (((‖su11Denom B (circleToℂ y)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ) * g (su11CircleMap B y))
        = (((‖su11Denom B (circleToℂ x)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
            ((‖su11Denom B (circleToℂ x)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ)) *
          ((((‖su11Denom B (circleToℂ y)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
            ((‖su11Denom B (circleToℂ y)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ)) *
            (((‖circleToℂ (su11CircleMap B x) - circleToℂ (su11CircleMap B y)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
              (starRingEnd ℂ) (f (su11CircleMap B x)) * g (su11CircleMap B y))) := by ring
      _ = _ := by rw [hcx, hcy]
  simp_rw [hpt, integral_const_mul]
  have hinner (x : SU11Circle) :
      ∫ y : SU11Circle, (((‖su11Denom B (circleToℂ y)‖ ^ 2)⁻¹ : ℝ) : ℂ) *
        (((‖circleToℂ (su11CircleMap B x) - circleToℂ (su11CircleMap B y)‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
          star (f (su11CircleMap B x)) * g (su11CircleMap B y)) ∂AddCircle.haarAddCircle =
      ∫ w : SU11Circle, ((‖circleToℂ (su11CircleMap B x) - circleToℂ w‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
        star (f (su11CircleMap B x)) * g w ∂AddCircle.haarAddCircle :=
    integral_su11CircleMap B (fun w =>
      ((‖circleToℂ (su11CircleMap B x) - circleToℂ w‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
        star (f (su11CircleMap B x)) * g w)
  simp_rw [hinner]
  exact integral_su11CircleMap B (fun z =>
    ∫ w : SU11Circle, ((‖circleToℂ z - circleToℂ w‖ ^ (-1 + 2 * σ) : ℝ) : ℂ) *
      star (f z) * g w ∂AddCircle.haarAddCircle)

lemma su11CompActC_norm {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (A : SU11) (f : C(SU11Circle, ℂ)) :
    ‖su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A f)‖ = ‖su11CompContEmb σ hσ0 hσ1 f‖ := by
  have hsq : ‖su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A f)‖ ^ 2 =
      ‖su11CompContEmb σ hσ0 hσ1 f‖ ^ 2 := by
    have h := congr_arg (RCLike.re (K := ℂ)) (su11CompActC_inner hσ0 hσ1 A f f)
    simpa only [inner_self_eq_norm_sq] using h
  nlinarith [norm_nonneg (su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A f)),
    norm_nonneg (su11CompContEmb σ hσ0 hσ1 f)]

private lemma su11CompSubDense {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    DenseRange ((LinearMap.range (su11CompContEmb σ hσ0 hσ1)).subtypeL :
      LinearMap.range (su11CompContEmb σ hσ0 hσ1) → SU11ComplementaryHilb) := by
  intro v
  have hv : v ∈ closure (Set.range (su11CompContEmb σ hσ0 hσ1)) := su11CompContEmb_denseRange hσ0 hσ1 v
  refine closure_mono (fun x hx => ?_) hv
  exact ⟨⟨x, hx⟩, rfl⟩

private lemma su11CompSubInd {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    IsUniformInducing ((LinearMap.range (su11CompContEmb σ hσ0 hσ1)).subtypeL :
      LinearMap.range (su11CompContEmb σ hσ0 hσ1) → SU11ComplementaryHilb) :=
  (isometry_subtype_coe : Isometry (Subtype.val : LinearMap.range (su11CompContEmb σ hσ0 hσ1) → SU11ComplementaryHilb)).isUniformInducing

private def su11CompOpSub (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (A : SU11) :
    LinearMap.range (su11CompContEmb σ hσ0 hσ1) →L[ℂ] SU11ComplementaryHilb :=
  let emb := su11CompContEmb σ hσ0 hσ1
  have hwd (f₁ f₂ : C(SU11Circle, ℂ)) (heq : emb f₁ = emb f₂) :
      emb (su11CompActC σ A f₁) = emb (su11CompActC σ A f₂) := by
    apply sub_eq_zero.mp; rw [← norm_eq_zero, ← map_sub]
    have hsub : su11CompActC σ A f₁ - su11CompActC σ A f₂ = su11CompActC σ A (f₁ - f₂) := by
      ext x; simp [su11CompActC_apply, mul_sub]
    rw [hsub, su11CompActC_norm hσ0 hσ1 A (f₁ - f₂), map_sub, heq, sub_self, norm_zero]
  let T₀ : LinearMap.range emb →ₗ[ℂ] SU11ComplementaryHilb :=
    { toFun := fun v => emb (su11CompActC σ A (Classical.choose v.2))
      map_add' := fun v₁ v₂ => by
        have heq : emb (Classical.choose (v₁ + v₂).2) = emb (Classical.choose v₁.2 + Classical.choose v₂.2) := by
          rw [map_add, Classical.choose_spec v₁.2, Classical.choose_spec v₂.2]; exact Classical.choose_spec (v₁ + v₂).2
        rw [hwd _ _ heq, su11CompActC_add, map_add]
      map_smul' := fun c v => by
        have heq : emb (Classical.choose (c • v).2) = emb (c • Classical.choose v.2) := by
          rw [map_smul, Classical.choose_spec v.2]; exact Classical.choose_spec (c • v).2
        rw [hwd _ _ heq, su11CompActC_smul, map_smul]; rfl }
  T₀.mkContinuous 1 fun v => by
    rw [one_mul]
    change ‖emb (su11CompActC σ A (Classical.choose v.2))‖ ≤ ‖(v : SU11ComplementaryHilb)‖
    rw [su11CompActC_norm hσ0 hσ1 A, Classical.choose_spec v.2]

/-- Dense isometric extension of `su11CompActC σ A` to `SU11ComplementaryHilb →ₗᵢ[ℂ] SU11ComplementaryHilb`. -/
def su11CompOp (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (A : SU11) :
    SU11ComplementaryHilb →ₗᵢ[ℂ] SU11ComplementaryHilb :=
  let S := LinearMap.range (su11CompContEmb σ hσ0 hσ1)
  let T := (su11CompOpSub σ hσ0 hσ1 A).extend S.subtypeL
  have hT_norm (v : SU11ComplementaryHilb) : ‖T v‖ = ‖v‖ := by
    have heq_on : ((fun a => ‖a‖) ∘ ⇑T) ∘ ⇑S.subtypeL = (fun a => ‖a‖) ∘ ⇑S.subtypeL := funext fun u => by
      simp only [Function.comp_apply, T]
      rw [ContinuousLinearMap.extend_eq _ (su11CompSubDense hσ0 hσ1) (su11CompSubInd hσ0 hσ1) u]
      change ‖su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A (Classical.choose u.2))‖ = _
      rw [su11CompActC_norm hσ0 hσ1 A, Classical.choose_spec u.2]; rfl
    exact congr_fun (DenseRange.equalizer (su11CompSubDense hσ0 hσ1)
      (continuous_norm.comp T.continuous) continuous_norm heq_on) v
  { toLinearMap := T.toLinearMap
    norm_map' := hT_norm }

lemma su11CompOp_apply_cont {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (A : SU11) (f : C(SU11Circle, ℂ)) :
    su11CompOp σ hσ0 hσ1 A (su11CompContEmb σ hσ0 hσ1 f) =
      su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A f) := by
  let S := LinearMap.range (su11CompContEmb σ hσ0 hσ1)
  let u : S := ⟨su11CompContEmb σ hσ0 hσ1 f, ⟨f, rfl⟩⟩
  have hext : su11CompOp σ hσ0 hσ1 A (S.subtypeL u) = su11CompOpSub σ hσ0 hσ1 A u :=
    ContinuousLinearMap.extend_eq (su11CompOpSub σ hσ0 hσ1 A)
      (su11CompSubDense hσ0 hσ1) (su11CompSubInd hσ0 hσ1) u
  change su11CompOp σ hσ0 hσ1 A (S.subtypeL u) = su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A f)
  rw [hext]
  change su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A (Classical.choose u.2)) = _
  apply sub_eq_zero.mp; rw [← norm_eq_zero, ← map_sub]
  have hsub : su11CompActC σ A (Classical.choose u.2) - su11CompActC σ A f =
      su11CompActC σ A (Classical.choose u.2 - f) := by ext x; simp [su11CompActC_apply, mul_sub]
  rw [hsub, su11CompActC_norm hσ0 hσ1 A, map_sub, Classical.choose_spec u.2, sub_self, norm_zero]

/-- **Genuine Unitary Complementary Series `C_σ` (`0 < σ < 1/2`) of `SU(1, 1)`** on `ℓ²(ℤ)`. -/
def su11ComplementaryRep (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    SU11 →* (SU11ComplementaryHilb →ₗᵢ[ℂ] SU11ComplementaryHilb) where
  toFun A := su11CompOp σ hσ0 hσ1 A
  map_one' := by
    apply LinearIsometry.ext; intro v
    exact congr_fun (DenseRange.equalizer (su11CompContEmb_denseRange hσ0 hσ1)
      (su11CompOp σ hσ0 hσ1 1).continuous continuous_id
      (funext fun f => by simp only [Function.comp_apply, id_eq, su11CompOp_apply_cont, su11CompActC_one])) v
  map_mul' A B := by
    apply LinearIsometry.ext; intro v
    exact congr_fun (DenseRange.equalizer (su11CompContEmb_denseRange hσ0 hσ1)
      (su11CompOp σ hσ0 hσ1 (A * B)).continuous
      ((su11CompOp σ hσ0 hσ1 A).continuous.comp (su11CompOp σ hσ0 hσ1 B).continuous)
      (funext fun f => by
        simp only [Function.comp_apply, su11CompOp_apply_cont, su11CompActC_mul])) v

lemma su11ComplementaryRep_apply_cont {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (A : SU11) (f : C(SU11Circle, ℂ)) :
    su11ComplementaryRep σ hσ0 hσ1 A (su11CompContEmb σ hσ0 hσ1 f) =
      su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A f) :=
  su11CompOp_apply_cont hσ0 hσ1 A f

private lemma su11ContToL2_norm_le_of_forall (g : C(SU11Circle, ℂ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ x : SU11Circle, ‖g x‖ ≤ δ) : ‖su11ContToL2 g‖ ≤ δ := by
  have hsq : ‖su11ContToL2 g‖ ^ 2 ≤ δ ^ 2 := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (su11ContToL2 g) (su11ContToL2 g))
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (su11ContToL2 g) (su11ContToL2 g))] at hi
    simp only [inner_self_eq_norm_sq] at hi; rw [hi]
    have hint : Integrable (fun x => ‖(su11ContToL2 g : SU11Circle → ℂ) x‖ ^ 2) AddCircle.haarAddCircle := by
      simpa only [inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) (su11ContToL2 g) (su11ContToL2 g)).re
    have hle := integral_mono_ae hint (integrable_const (δ ^ 2))
      ((su11ContToL2_coeFn g).mono fun x hx => by
        dsimp only; rw [hx]; exact pow_le_pow_left₀ (norm_nonneg _) (hg x) 2)
    simpa [integral_const] using hle
  exact le_of_pow_le_pow_left₀ two_ne_zero hδ hsq

private def su11CompDiff (σ : ℝ) (f : C(SU11Circle, ℂ)) (p : SU11 × SU11Circle) : ℂ :=
  ((‖su11Denom p.1⁻¹ (circleToℂ p.2)‖ ^ (-(1 + 2 * σ)) : ℝ) : ℂ) * f (su11CircleMap p.1⁻¹ p.2) - f p.2

private lemma su11CompAct_joint_continuous (σ : ℝ) (f : C(SU11Circle, ℂ)) :
    Continuous (su11CompDiff σ f) := by
  have hentry (i j : Fin 2) : Continuous fun A : SU11 => A⁻¹.1.1 i j := by
    have hsl : Continuous fun A : SU11 => (A⁻¹.1 : SL2C) := continuous_subtype_val.comp continuous_inv
    have hmat : Continuous fun A : SU11 => (A⁻¹.1.1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      continuous_pi fun r => Matrix.SpecialLinearGroup.continuous_apply (fun A : SU11 => (A⁻¹.1 : SL2C)) hsl r
    exact (continuous_apply j).comp ((continuous_apply i).comp hmat)
  have hdenC : Continuous fun p : SU11 × SU11Circle => su11Denom p.1⁻¹ (circleToℂ p.2) :=
    (((hentry 1 0).comp continuous_fst).mul (continuous_circleToℂ.comp continuous_snd)).add
      ((hentry 1 1).comp continuous_fst)
  have hnumC : Continuous fun p : SU11 × SU11Circle => p.1⁻¹.1.1 0 0 * circleToℂ p.2 + p.1⁻¹.1.1 0 1 :=
    (((hentry 0 0).comp continuous_fst).mul (continuous_circleToℂ.comp continuous_snd)).add
      ((hentry 0 1).comp continuous_fst)
  have hpow : Continuous fun p : SU11 × SU11Circle =>
      ‖su11Denom p.1⁻¹ (circleToℂ p.2)‖ ^ (-(1 + 2 * σ)) :=
    (continuous_norm.comp hdenC).rpow_const fun p =>
      Or.inl (norm_ne_zero_iff.mpr (su11Denom_ne_zero p.1⁻¹ (circleToℂ_norm p.2).le))
  have hcmap : Continuous fun p : SU11 × SU11Circle => su11CircleMap p.1⁻¹ p.2 := by
    have hcomp : Continuous fun p : SU11 × SU11Circle => circleToℂ (su11CircleMap p.1⁻¹ p.2) := by
      simp_rw [circleToℂ_su11CircleMap]
      exact hnumC.div hdenC fun p => su11Denom_ne_zero p.1⁻¹ (circleToℂ_norm p.2).le
    exact (continuous_circleToℂ.isClosedEmbedding circleToℂ_injective).continuous_iff.mpr hcomp
  exact ((Complex.continuous_ofReal.comp hpow).mul (f.continuous.comp hcmap)).sub (f.continuous.comp continuous_snd)

private lemma su11ComplementaryRep_contAt_one_cont (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (f : C(SU11Circle, ℂ)) :
    ContinuousAt (fun A : SU11 => su11ComplementaryRep σ hσ0 hσ1 A (su11CompContEmb σ hσ0 hσ1 f)) 1 := by
  have h1_apply : su11ComplementaryRep σ hσ0 hσ1 1 (su11CompContEmb σ hσ0 hσ1 f) = su11CompContEmb σ hσ0 hσ1 f := by
    rw [map_one]; rfl
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := Real.sqrt (su11CompWeight σ 0) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := ε / K
  have hδ_pos : 0 < δ := div_pos hε hK_pos
  have hopen : IsOpen {p : SU11 × SU11Circle | ‖su11CompDiff σ f p‖ < δ} :=
    isOpen_lt (continuous_norm.comp (su11CompAct_joint_continuous σ f)) continuous_const
  have h1_mem : ({1} : Set SU11) ×ˢ (Set.univ : Set SU11Circle) ⊆
      {p : SU11 × SU11Circle | ‖su11CompDiff σ f p‖ < δ} := by
    rintro ⟨A, x⟩ ⟨hA, _⟩
    rw [Set.mem_singleton_iff] at hA; subst hA
    simp only [Set.mem_ofPred_eq, su11CompDiff, inv_one, su11Denom_one, norm_one, Real.one_rpow,
      Complex.ofReal_one, one_mul, su11CircleMap_one, sub_self, norm_zero, hδ_pos]
  obtain ⟨U, V, hU_open, _, h1U, hV_univ, hUV_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen h1_mem
  filter_upwards [hU_open.mem_nhds (h1U (Set.mem_singleton 1))] with A hA
  have hdiff : su11CompContEmb σ hσ0 hσ1 (su11CompActC σ A f) - su11CompContEmb σ hσ0 hσ1 f =
      su11CompEmbed σ hσ0 hσ1 (su11ContToL2 (su11CompActC σ A f - f)) :=
    ((su11CompContEmb σ hσ0 hσ1).map_sub (su11CompActC σ A f) f).symm
  rw [dist_eq_norm, h1_apply, su11ComplementaryRep_apply_cont, hdiff]
  have hL2 : ‖su11ContToL2 (su11CompActC σ A f - f)‖ ≤ δ :=
    su11ContToL2_norm_le_of_forall _ hδ_pos.le fun x => by
      have hlt : ‖su11CompDiff σ f (A, x)‖ < δ :=
        hUV_sub (Set.mk_mem_prod hA (hV_univ (Set.mem_univ x)))
      have heq : (su11CompActC σ A f - f) x = su11CompDiff σ f (A, x) := rfl
      rw [heq]; exact hlt.le
  calc ‖su11CompEmbed σ hσ0 hσ1 (su11ContToL2 (su11CompActC σ A f - f))‖
      ≤ Real.sqrt (su11CompWeight σ 0) * ‖su11ContToL2 (su11CompActC σ A f - f)‖ := su11CompEmbed_norm_le hσ0 hσ1 _
    _ ≤ Real.sqrt (su11CompWeight σ 0) * δ := mul_le_mul_of_nonneg_left hL2 (Real.sqrt_nonneg _)
    _ < K * δ := mul_lt_mul_of_pos_right (by dsimp only [K]; linarith) hδ_pos
    _ = ε := by dsimp only [δ]; field_simp [hK_pos.ne']

/-- **Full Strong Continuity of `SU(1, 1)` Complementary Series `C_σ` (`0 < σ < 1/2`).** -/
theorem su11ComplementaryRep_strongly_continuous (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)
    (v : SU11ComplementaryHilb) :
    Continuous (fun A : SU11 => su11ComplementaryRep σ hσ0 hσ1 A v) := by
  have h1_apply (u : SU11ComplementaryHilb) : su11ComplementaryRep σ hσ0 hσ1 1 u = u := by
    rw [map_one]; rfl
  have h_at_one : ∀ u : SU11ComplementaryHilb,
      ContinuousAt (fun A : SU11 => su11ComplementaryRep σ hσ0 hσ1 A u) 1 := by
    intro u
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp (su11CompContEmb_denseRange hσ0 hσ1 u) (ε / 3) (by linarith)
    rw [dist_eq_norm] at hf
    have hf_ev := (Metric.tendsto_nhds.mp (su11ComplementaryRep_contAt_one_cont σ hσ0 hσ1 f)) (ε / 3) (by linarith)
    filter_upwards [hf_ev] with A hstep
    rw [dist_eq_norm, h1_apply] at hstep ⊢
    let g := su11CompContEmb σ hσ0 hσ1 f
    have htri : su11ComplementaryRep σ hσ0 hσ1 A u - u =
        su11ComplementaryRep σ hσ0 hσ1 A (u - g) + (su11ComplementaryRep σ hσ0 hσ1 A g - g) + (g - u) := by
      rw [map_sub]; abel
    calc ‖su11ComplementaryRep σ hσ0 hσ1 A u - u‖
        ≤ ‖su11ComplementaryRep σ hσ0 hσ1 A (u - g) + (su11ComplementaryRep σ hσ0 hσ1 A g - g)‖ + ‖g - u‖ := by
          rw [htri]; exact norm_add_le _ _
      _ ≤ ‖su11ComplementaryRep σ hσ0 hσ1 A (u - g)‖ + ‖su11ComplementaryRep σ hσ0 hσ1 A g - g‖ + ‖g - u‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖u - g‖ + ‖su11ComplementaryRep σ hσ0 hσ1 A g - g‖ + ‖u - g‖ := by
          rw [(su11ComplementaryRep σ hσ0 hσ1 A).norm_map, norm_sub_rev g u]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  rw [continuous_iff_continuousAt]
  intro A₀
  have hcomp : (fun A : SU11 => su11ComplementaryRep σ hσ0 hσ1 A v) =
      fun A : SU11 => su11ComplementaryRep σ hσ0 hσ1 A₀ (su11ComplementaryRep σ hσ0 hσ1 (A₀⁻¹ * A) v) := by
    funext A
    change su11ComplementaryRep σ hσ0 hσ1 A v =
      (su11ComplementaryRep σ hσ0 hσ1 A₀ * su11ComplementaryRep σ hσ0 hσ1 (A₀⁻¹ * A)) v
    rw [← map_mul, mul_inv_cancel_left]
  rw [hcomp]
  have h1 : ContinuousAt (fun A : SU11 => A₀⁻¹ * A) A₀ := (continuous_const.mul continuous_id).continuousAt
  have h2 : ContinuousAt (fun B : SU11 => su11ComplementaryRep σ hσ0 hσ1 B v) (A₀⁻¹ * A₀) := by
    rw [inv_mul_cancel]; exact h_at_one v
  exact (su11ComplementaryRep σ hσ0 hσ1 A₀).continuous.continuousAt.comp (h2.comp h1)

end
end SymmetryPhysics.Spacetime.Wigner
