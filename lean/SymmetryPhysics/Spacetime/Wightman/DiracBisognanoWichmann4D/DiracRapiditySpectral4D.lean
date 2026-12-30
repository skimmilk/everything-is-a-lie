/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracRapidityGauge4D

/-!
# 1-Particle Dirac Rapidity Spectral Calculus

Uses the rapidity-adapted spinor gauge `diracRapidityGauge hm` to diagonalize the 1-particle
Dirac `(0, 1)`-boost group `diracBoostOneParticle hm t` and construct the 1-particle Dirac
modular operator `δ₁^{1/2}` (`diracDeltaOneHalf hm`) together with its Fourier–rapidity spectral
representation:

1. **Exact Boost & Wedge-Conjugation Intertwining (`diracSlice_gauge_boost`, `diracSlice_gauge_wedgeConj`):**
   Every `(b, s)` slice evolves by the scalar boost `boostOneParticle hm t`, and `J₁` acts as
   `(-I) • wedgeConjOneParticle hm` composed with `(b, s) ↦ (!b, s + 1)`.
2. **Spectral Operator `δ₁^{1/2}` (`diracDeltaOneHalf`, `diracDeltaOneIt`):**
   Constructs `δ₁^{1/2}` on `diracDeltaOneHalfDomain hm` and proves symmetry, positivity,
   strict positivity, self-adjointness, closedness, and `δ₁^{1/2} (J₁ (δ₁^{1/2} ψ)) = J₁ ψ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Matrix
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Matrix

noncomputable section

/-! ### Section 1: Boost Diagonalization & Wedge Conjugation in Rapidity-Adapted Gauge -/

/-- **Exact Boost Diagonalization in Rapidity-Adapted Gauge:**
Every `(b, s)` slice of `U_gauge (U₁(Λ₁(t)) ψ)` evolves by the scalar boost `boostOneParticle hm t`. -/
theorem diracSlice_gauge_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) (b : Bool) (s : Fin 2) :
    diracSliceEquiv m (diracRapidityGauge hm (diracBoostOneParticle hm t ψ)) (b, s) =
      boostOneParticle hm t (diracSliceEquiv m (diracRapidityGauge hm ψ) (b, s)) := by
  apply Lp.ext
  have h1 := ae_diracMode_slice (diracRapidityGauge_coeFn hm (diracBoostOneParticle hm t ψ)) b s
  have h2 (s' : Fin 2) : ∀ᵐ q ∂(onShellMeasure m), (diracBoostOneParticle hm t ψ) (b, s', q) =
      ∑ s'' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm (boost01SL2C t) q) s' s'' *
        ψ (b, s'', boostSpatial hm (boost01SL2C t)⁻¹ q) :=
    (ae_diracMode_slice (diracOneParticleUnitary_coeFn hm ⟨boost01SL2C t, 0⟩ ψ) b s').mono fun q hq => by
      change (diracOneParticleUnitary hm ⟨boost01SL2C t, 0⟩ ψ) (b, s', q) = _
      simpa only [minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using hq
  have h3 := (measurePreserving_boostSpatial hm (boost01SL2C t)⁻¹).quasiMeasurePreserving.ae
    (ae_diracMode_slice (diracRapidityGauge_coeFn hm ψ) b s)
  filter_upwards [diracSliceEquiv_coeFn m (diracRapidityGauge hm (diracBoostOneParticle hm t ψ)) b s,
    scalarOneParticleUnitary_coeFn hm ⟨boost01SL2C t, 0⟩ (diracSliceEquiv m (diracRapidityGauge hm ψ) (b, s)),
    (measurePreserving_boostSpatial hm (boost01SL2C t)⁻¹).quasiMeasurePreserving.ae
      (diracSliceEquiv_coeFn m (diracRapidityGauge hm ψ) b s), h1, ae_all_iff.mpr h2, h3] with q hL hR1 hR2 hg1 hg2 hg3
  change (diracSliceEquiv m (diracRapidityGauge hm (diracBoostOneParticle hm t ψ)) (b, s)) q =
    (scalarOneParticleUnitary hm ⟨boost01SL2C t, 0⟩ (diracSliceEquiv m (diracRapidityGauge hm ψ) (b, s))) q
  rw [hL, hR1, hR2, hg1, hg3]; simp only [minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  simp_rw [hg2, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s'' _ => ?_; rw [← Finset.sum_mul]; congr 1
  have hw : (rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm (boost01SL2C t) q =
      (rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ q))⁻¹ := by
    have h := rapidityGaugeRot_boost hm t q
    calc (rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm (boost01SL2C t) q
        = ((rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm (boost01SL2C t) q *
            rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ q)) *
            (rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ q))⁻¹ := by group
      _ = (rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ q))⁻¹ := by rw [h, one_mul]
  simpa [Matrix.mul_apply] using congr_fun (congr_fun ((wignerSpinHalfMat_mul b _ _).symm.trans (congr_arg (wignerSpinHalfMat b) hw)) s) s''

/-- **Exact 1-Particle Wedge Conjugation Formula in Rapidity-Adapted Gauge:**
`(diracSlice (U_gauge (J₁ ψ)))(b, s) = (-I) • wedgeConjOneParticle hm ((diracSlice (U_gauge ψ))(!b, s + 1))`. -/
theorem diracSlice_gauge_wedgeConj {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) (b : Bool) (s : Fin 2) :
    diracSliceEquiv m (diracRapidityGauge hm (diracWedgeConjOneParticle hm ψ)) (b, s) =
      (-I) • wedgeConjOneParticle hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (!b, s + 1)) := by
  apply Lp.ext
  have hJ_ae : ∀ᵐ x ∂(diracModeMeasure m), (diracWedgeConjOneParticle hm ψ) x =
      (-I) * (diracModeCPTPhase I x.1 * star ((diracPiRotX1OneParticle hm ψ) (diracModeFlip x))) := by
    filter_upwards [Lp.coeFn_smul (-I) (diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ)),
      diracOneParticleCPTFamily_coeFn m I Complex.norm_I (diracPiRotX1OneParticle hm ψ)] with x h1 h2
    change ((-I) • diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ)) x = _
    rw [h1, Pi.smul_apply, smul_eq_mul]; exact congr_arg ((-I) * ·) h2
  have h1 := ae_diracMode_slice (diracRapidityGauge_coeFn hm (diracWedgeConjOneParticle hm ψ)) b s
  have h2 (s' : Fin 2) := ae_diracMode_slice hJ_ae b s'
  have h3 (s' : Fin 2) : ∀ᵐ q ∂(onShellMeasure m), (diracPiRotX1OneParticle hm ψ) (!b, s', q) =
      ∑ s'' : Fin 2, wignerSpinHalfMat (!b) (diracWignerRot hm rotX1PiSL2C q) s' s'' *
        ψ (!b, s'', boostSpatial hm rotX1PiSL2C⁻¹ q) :=
    (ae_diracMode_slice (diracOneParticleUnitary_coeFn hm ⟨rotX1PiSL2C, 0⟩ ψ) (!b) s').mono fun q hq => by
      change (diracOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ) (!b, s', q) = _
      simpa only [minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using hq
  have h4 := (measurePreserving_boostSpatial hm rotX1PiSL2C⁻¹).quasiMeasurePreserving.ae
    (ae_diracMode_slice (diracRapidityGauge_coeFn hm ψ) (!b) (s + 1))
  filter_upwards [diracSliceEquiv_coeFn m (diracRapidityGauge hm (diracWedgeConjOneParticle hm ψ)) b s,
    Lp.coeFn_smul (-I) (wedgeConjOneParticle hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (!b, s + 1))),
    wedgeConjOneParticle_coeFn hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (!b, s + 1)),
    (measurePreserving_boostSpatial hm rotX1PiSL2C⁻¹).quasiMeasurePreserving.ae
      (diracSliceEquiv_coeFn m (diracRapidityGauge hm ψ) (!b) (s + 1)),
    h1, ae_all_iff.mpr h2, ae_all_iff.mpr h3, h4] with q hL hRs hRw hRd hg1 hg2 hg3 hg4
  rw [hL, hRs, Pi.smul_apply, smul_eq_mul, hRw, ← boostSpatial_rotX1PiSL2C_inv hm q, hRd, hg1, hg4]
  simp_rw [hg2, diracModeFlip, hg3, star_sum, star_mul', star_wignerSpinHalfMat_not]
  have hsumL : (∑ s' : Fin 2, wignerSpinHalfMat b (rapidityGaugeRot hm q)⁻¹ s s' *
        ((-I) * (diracModeCPTPhase I b * ∑ s'' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm rotX1PiSL2C q) s' s'' *
          star (ψ (!b, s'', boostSpatial hm rotX1PiSL2C⁻¹ q))))) =
      ∑ s'' : Fin 2, ((-I) * diracModeCPTPhase I b *
        wignerSpinHalfMat b ((rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm rotX1PiSL2C q) s s'') *
        star (ψ (!b, s'', boostSpatial hm rotX1PiSL2C⁻¹ q)) := by
    have hstep (s' : Fin 2) : wignerSpinHalfMat b (rapidityGaugeRot hm q)⁻¹ s s' *
          ((-I) * (diracModeCPTPhase I b * ∑ s'' : Fin 2, wignerSpinHalfMat b (diracWignerRot hm rotX1PiSL2C q) s' s'' *
            star (ψ (!b, s'', boostSpatial hm rotX1PiSL2C⁻¹ q)))) =
        ∑ s'' : Fin 2, wignerSpinHalfMat b (rapidityGaugeRot hm q)⁻¹ s s' *
          ((-I) * (diracModeCPTPhase I b * (wignerSpinHalfMat b (diracWignerRot hm rotX1PiSL2C q) s' s'' *
            star (ψ (!b, s'', boostSpatial hm rotX1PiSL2C⁻¹ q))))) := by simp_rw [Finset.mul_sum]
    simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s'' _ => ?_
    have hmul : ∑ s' : Fin 2, wignerSpinHalfMat b (rapidityGaugeRot hm q)⁻¹ s s' *
          wignerSpinHalfMat b (diracWignerRot hm rotX1PiSL2C q) s' s'' =
        wignerSpinHalfMat b ((rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm rotX1PiSL2C q) s s'' := by
      simpa [Matrix.mul_apply] using (congr_fun (congr_fun (wignerSpinHalfMat_mul b _ _) s) s'').symm
    rw [← hmul, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s' _ => by ring
  rw [hsumL, Finset.mul_sum]; refine Finset.sum_congr rfl fun s'' _ => ?_
  have hrot_eq : (rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm rotX1PiSL2C q =
      rotX1PiSU2 * (rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ q))⁻¹ := by
    have h := rapidityGaugeRot_rotX1Pi hm q
    calc (rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm rotX1PiSL2C q
        = ((rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm rotX1PiSL2C q *
            rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ q)) *
            (rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ q))⁻¹ := by group
      _ = rotX1PiSU2 * (rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ q))⁻¹ := by rw [h]
  rw [hrot_eq, wignerSpinHalfMat_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hrot_ent (t : Fin 2) : (-I) * diracModeCPTPhase I b * wignerSpinHalfMat b rotX1PiSU2 s t =
      if t = s + 1 then -I else 0 := by
    cases b <;> fin_cases s <;> fin_cases t <;> simp [diracModeCPTPhase, wignerSpinHalfMat, rotX1PiSU2, rotX1PiSL2C]
  have hlin (a₀ a₁ x₀ x₁ c : ℂ) : (c * (a₀ * x₀ + a₁ * x₁)) * star (ψ (!b, s'', boostSpatial hm rotX1PiSL2C⁻¹ q)) =
      ((c * a₀) * x₀ + (c * a₁) * x₁) * star (ψ (!b, s'', boostSpatial hm rotX1PiSL2C⁻¹ q)) := by ring
  rw [hlin, hrot_ent 0, hrot_ent 1]
  fin_cases s <;> simp [mul_assoc]

/-! ### Section 2: 1-Particle Dirac Fourier–Rapidity Equivalence & Modular Operator `δ₁^{1/2}` -/

/-- 1-particle Dirac Fourier–rapidity unitary equivalence into `4` copies of `L²(ℝ³, volume)`. -/
def diracRapidityFourier1 {m : ℝ} (hm : 0 < m) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Bool × Fin 2 => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :=
  (diracRapidityGauge hm).trans ((diracSliceEquiv m).trans
    { toFun := fun g => WithLp.toLp 2 fun bs => rapidityFourier1 hm (g bs)
      invFun := fun g => WithLp.toLp 2 fun bs => (rapidityFourier1 hm).symm (g bs)
      map_add' := fun g₁ g₂ => by ext bs : 1; exact map_add (rapidityFourier1 hm) (g₁ bs) (g₂ bs)
      map_smul' := fun c g => by ext bs : 1; exact map_smul (rapidityFourier1 hm) c (g bs)
      left_inv := fun g => by ext bs : 1; exact (rapidityFourier1 hm).symm_apply_apply (g bs)
      right_inv := fun g => by ext bs : 1; exact (rapidityFourier1 hm).apply_symm_apply (g bs)
      norm_map' := fun g => by
        change ‖(WithLp.toLp 2 fun bs => rapidityFourier1 hm (g bs) :
          PiLp 2 (fun _ : Bool × Fin 2 => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))))‖ = ‖g‖
        have hsq : ‖(WithLp.toLp 2 fun bs => rapidityFourier1 hm (g bs) :
            PiLp 2 (fun _ : Bool × Fin 2 => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))))‖ ^ 2 = ‖g‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun bs _ => by change ‖rapidityFourier1 hm (g bs)‖ ^ 2 = ‖g bs‖ ^ 2; rw [(rapidityFourier1 hm).norm_map]
        nlinarith [norm_nonneg (WithLp.toLp 2 fun bs => rapidityFourier1 hm (g bs) :
          PiLp 2 (fun _ : Bool × Fin 2 => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))), norm_nonneg g] })

lemma diracRapidityFourier1_apply {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) (bs : Bool × Fin 2) :
    diracRapidityFourier1 hm ψ bs = rapidityFourier1 hm (diracSliceEquiv m (diracRapidityGauge hm ψ) bs) := rfl

theorem diracRapidityFourier1_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) (bs : Bool × Fin 2) :
    (diracRapidityFourier1 hm (diracBoostOneParticle hm t ψ) bs : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (↑(-2 * Real.pi * t * ξ 0) * I) * diracRapidityFourier1 hm ψ bs ξ := by
  rw [diracRapidityFourier1_apply, diracSlice_gauge_boost hm t ψ bs.1 bs.2]
  exact rapidityFourier1_boost hm t _

theorem diracRapidityFourier1_wedgeConj {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) (b : Bool) (s : Fin 2) :
    (diracRapidityFourier1 hm (diracWedgeConjOneParticle hm ψ) (b, s) : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => (-I) * star (diracRapidityFourier1 hm ψ (!b, s + 1) (flipCoord0 ξ)) := by
  rw [diracRapidityFourier1_apply, diracSlice_gauge_wedgeConj hm ψ b s, map_smul]
  filter_upwards [Lp.coeFn_smul (-I) (rapidityFourier1 hm (wedgeConjOneParticle hm _)),
    rapidityFourier1_wedgeConj hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (!b, s + 1))] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]; rfl

/-- Domain `dom(δ₁^{1/2}) ⊆ L²(diracModeMeasure m)` of the 1-particle Dirac modular operator. -/
def diracDeltaOneHalfDomain {m : ℝ} (hm : 0 < m) : Submodule ℂ (Lp ℂ 2 (diracModeMeasure m)) where
  carrier := { ψ | ∀ bs : Bool × Fin 2, diracSliceEquiv m (diracRapidityGauge hm ψ) bs ∈ deltaOneHalfDomain hm }
  zero_mem' bs := by simp [(deltaOneHalfDomain hm).zero_mem]
  add_mem' hψ hχ bs := by simp [(deltaOneHalfDomain hm).add_mem (hψ bs) (hχ bs)]
  smul_mem' c _ hψ bs := by simp [(deltaOneHalfDomain hm).smul_mem c (hψ bs)]

/-- 1-particle positive self-adjoint Dirac modular operator `δ₁^{1/2}` on `diracDeltaOneHalfDomain hm`. -/
def diracDeltaOneHalf {m : ℝ} (hm : 0 < m) :
    diracDeltaOneHalfDomain hm →ₗ[ℂ] Lp ℂ 2 (diracModeMeasure m) where
  toFun ψ := (diracRapidityGauge hm).symm ((diracSliceEquiv m).symm
    (WithLp.toLp 2 fun bs => deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩))
  map_add' ψ χ := by
    rw [← map_add, ← map_add]
    refine congr_arg (diracRapidityGauge hm).symm (congr_arg (diracSliceEquiv m).symm ?_)
    ext bs : 1
    change deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm (ψ.1 + χ.1)) bs, _⟩ =
      deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩ +
      deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm χ.1) bs, χ.2 bs⟩
    rw [← map_add (deltaOneHalf hm)]
    exact congr_arg (deltaOneHalf hm) (Subtype.ext (by simp only [Submodule.coe_add, map_add, PiLp.add_apply]))
  map_smul' c ψ := by
    simp only [RingHom.id_apply]; rw [← map_smul, ← map_smul]
    refine congr_arg (diracRapidityGauge hm).symm (congr_arg (diracSliceEquiv m).symm ?_)
    ext bs : 1
    change deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm (c • ψ.1)) bs, _⟩ =
      c • deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩
    rw [← map_smul (deltaOneHalf hm)]
    exact congr_arg (deltaOneHalf hm) (Subtype.ext (by simp only [SetLike.val_smul, map_smul, PiLp.smul_apply]))

/-- 1-particle Dirac modular unitary group `δ₁^{it} = U₁(Λ₁(-2π t))`. -/
def diracDeltaOneIt {m : ℝ} (hm : 0 < m) (t : ℝ) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (diracModeMeasure m) :=
  diracBoostOneParticle hm (-2 * Real.pi * t)

lemma diracSlice_gauge_deltaOneHalf {m : ℝ} (hm : 0 < m) (ψ : diracDeltaOneHalfDomain hm) (bs : Bool × Fin 2) :
    diracSliceEquiv m (diracRapidityGauge hm (diracDeltaOneHalf hm ψ)) bs =
      deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩ := by
  change diracSliceEquiv m (diracRapidityGauge hm ((diracRapidityGauge hm).symm ((diracSliceEquiv m).symm _))) bs = _
  rw [(diracRapidityGauge hm).apply_symm_apply, (diracSliceEquiv m).apply_symm_apply]

lemma diracRapidityFourier1_deltaOneHalf {m : ℝ} (hm : 0 < m) (ψ : diracDeltaOneHalfDomain hm) (bs : Bool × Fin 2) :
    (diracRapidityFourier1 hm (diracDeltaOneHalf hm ψ) bs : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm ψ.1 bs ξ := by
  rw [diracRapidityFourier1_apply, diracSlice_gauge_deltaOneHalf hm ψ bs]
  exact rapidityFourier1_deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩

lemma diracRapidityFourier1_deltaOneIt {m : ℝ} (hm : 0 < m) (t : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) (bs : Bool × Fin 2) :
    (diracRapidityFourier1 hm (diracDeltaOneIt hm t ψ) bs : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * ξ 0 : ℝ) : ℂ) * I) * diracRapidityFourier1 hm ψ bs ξ := by
  unfold diracDeltaOneIt
  filter_upwards [diracRapidityFourier1_boost hm (-2 * Real.pi * t) ψ bs] with ξ hξ
  rw [hξ]; congr 3; push_cast; ring

theorem diracDeltaOneHalf_symm {m : ℝ} (hm : 0 < m) (ψ χ : diracDeltaOneHalfDomain hm) :
    ⟪diracDeltaOneHalf hm ψ, χ.1⟫_ℂ = ⟪ψ.1, diracDeltaOneHalf hm χ⟫_ℂ := by
  rw [← (diracRapidityGauge hm).inner_map_map, ← (diracSliceEquiv m).inner_map_map,
    ← (diracRapidityGauge hm).inner_map_map ψ.1, ← (diracSliceEquiv m).inner_map_map,
    PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun bs _ => ?_
  rw [diracSlice_gauge_deltaOneHalf hm ψ bs, diracSlice_gauge_deltaOneHalf hm χ bs]
  exact deltaOneHalf_symm hm ⟨_, ψ.2 bs⟩ ⟨_, χ.2 bs⟩

theorem diracDeltaOneHalf_nonneg {m : ℝ} (hm : 0 < m) (ψ : diracDeltaOneHalfDomain hm) :
    0 ≤ (⟪ψ.1, diracDeltaOneHalf hm ψ⟫_ℂ).re ∧ (⟪ψ.1, diracDeltaOneHalf hm ψ⟫_ℂ).im = 0 := by
  have hre_im (bs : Bool × Fin 2) : 0 ≤ (⟪diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs,
      deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩⟫_ℂ).re ∧
      (⟪diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs,
      deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩⟫_ℂ).im = 0 := by
    refine ⟨deltaOneHalf_nonneg hm _, ?_⟩
    have hsym := deltaOneHalf_symm hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩
      ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩
    rw [← inner_conj_symm] at hsym
    have him := congr_arg Complex.im hsym; simp only [Complex.conj_im] at him; linarith
  rw [← (diracRapidityGauge hm).inner_map_map, ← (diracSliceEquiv m).inner_map_map, PiLp.inner_apply]
  simp_rw [diracSlice_gauge_deltaOneHalf hm ψ]
  exact ⟨by rw [Complex.re_sum]; exact Finset.sum_nonneg fun bs _ => (hre_im bs).1,
         by rw [Complex.im_sum]; exact Finset.sum_eq_zero fun bs _ => (hre_im bs).2⟩

theorem diracDeltaOneHalf_strict {m : ℝ} (hm : 0 < m) (ψ : diracDeltaOneHalfDomain hm)
    (h0 : (⟪ψ.1, diracDeltaOneHalf hm ψ⟫_ℂ).re = 0) : ψ.1 = 0 := by
  have hpos_sum : ∑ bs : Bool × Fin 2, (⟪diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs,
      deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩⟫_ℂ).re = 0 := by
    rw [← (diracRapidityGauge hm).inner_map_map, ← (diracSliceEquiv m).inner_map_map,
      PiLp.inner_apply, Complex.re_sum] at h0
    simpa only [diracSlice_gauge_deltaOneHalf] using h0
  have hterm (bs : Bool × Fin 2) : (⟪diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs,
      deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩⟫_ℂ).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => deltaOneHalf_nonneg hm _).mp hpos_sum bs (Finset.mem_univ bs)
  apply (diracRapidityGauge hm).injective; apply (diracSliceEquiv m).injective
  rw [map_zero, map_zero]; ext bs : 1
  have hsq : ∫ ξ : EuclideanSpace ℝ (Fin 3), deltaOneHalfWeight ξ * ‖diracRapidityFourier1 hm ψ.1 bs ξ‖ ^ 2 = 0 := by
    have h1 := hterm bs
    rw [← (rapidityFourier1 hm).inner_map_map, L2.inner_def, ← RCLike.re_eq_complex_re,
      ← integral_re (L2.integrable_inner _ _)] at h1
    refine (integral_congr_ae ?_).symm.trans h1
    filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩] with ξ hξ
    change (⟪diracRapidityFourier1 hm ψ.1 bs ξ, _⟫_ℂ).re = _
    rw [hξ, ← diracRapidityFourier1_apply hm ψ.1 bs, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) => deltaOneHalfWeight ξ * ‖diracRapidityFourier1 hm ψ.1 bs ξ‖ ^ 2) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourier1 hm ψ.1 bs)
      (rapidityFourier1 hm (deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩))).re.congr ?_
    filter_upwards [rapidityFourier1_deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs, ψ.2 bs⟩] with ξ hξ
    change (⟪diracRapidityFourier1 hm ψ.1 bs ξ, _⟫_ℂ).re = _
    rw [hξ, ← diracRapidityFourier1_apply hm ψ.1 bs, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun ξ => mul_nonneg (deltaOneHalfWeight_pos ξ).le (sq_nonneg _)) hint).mp hsq
  change diracSliceEquiv m (diracRapidityGauge hm ψ.1) bs = 0
  apply (rapidityFourier1 hm).injective; rw [map_zero]; apply Lp.ext
  filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ hξ hz
  have hn0 : ‖diracRapidityFourier1 hm ψ.1 bs ξ‖ ^ 2 = 0 := (mul_eq_zero.mp hξ).resolve_left (deltaOneHalfWeight_pos ξ).ne'
  exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hn0)).trans hz.symm

theorem diracDeltaOneHalf_selfAdjoint {m : ℝ} (hm : 0 < m) {χ η : Lp ℂ 2 (diracModeMeasure m)}
    (hadj : ∀ ψ : diracDeltaOneHalfDomain hm, ⟪diracDeltaOneHalf hm ψ, χ⟫_ℂ = ⟪ψ.1, η⟫_ℂ) :
    ∃ hχ : χ ∈ diracDeltaOneHalfDomain hm, diracDeltaOneHalf hm ⟨χ, hχ⟩ = η := by
  have hcomp (bs : Bool × Fin 2) : ∃ h : diracSliceEquiv m (diracRapidityGauge hm χ) bs ∈ deltaOneHalfDomain hm,
      deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm χ) bs, h⟩ = diracSliceEquiv m (diracRapidityGauge hm η) bs := by
    refine deltaOneHalf_selfAdjoint hm fun φ => ?_
    let g : PiLp 2 (fun _ : Bool × Fin 2 => Lp ℂ 2 (onShellMeasure m)) :=
      WithLp.toLp 2 fun bs' => if bs' = bs then φ.1 else 0
    have hmem : (diracRapidityGauge hm).symm ((diracSliceEquiv m).symm g) ∈ diracDeltaOneHalfDomain hm := fun bs' => by
      rw [(diracRapidityGauge hm).apply_symm_apply, (diracSliceEquiv m).apply_symm_apply]
      dsimp only [g]; split_ifs; exact φ.2; exact (deltaOneHalfDomain hm).zero_mem
    have h0 := hadj ⟨(diracRapidityGauge hm).symm ((diracSliceEquiv m).symm g), hmem⟩
    rw [← (diracRapidityGauge hm).inner_map_map, ← (diracSliceEquiv m).inner_map_map,
      ← (diracRapidityGauge hm).inner_map_map _ η, ← (diracSliceEquiv m).inner_map_map,
      PiLp.inner_apply, PiLp.inner_apply] at h0
    simp_rw [diracSlice_gauge_deltaOneHalf hm, (diracRapidityGauge hm).apply_symm_apply, (diracSliceEquiv m).apply_symm_apply] at h0
    have hL : ∑ bs' : Bool × Fin 2, ⟪deltaOneHalf hm ⟨g bs', by
          have := hmem bs'; rwa [(diracRapidityGauge hm).apply_symm_apply, (diracSliceEquiv m).apply_symm_apply] at this⟩,
          diracSliceEquiv m (diracRapidityGauge hm χ) bs'⟫_ℂ =
        ⟪deltaOneHalf hm φ, diracSliceEquiv m (diracRapidityGauge hm χ) bs⟫_ℂ := by
      rw [Finset.sum_eq_single bs]
      · congr 1; congr 1; exact Subtype.ext (by simp [g])
      · intro bs' _ hne
        have hz : (⟨g bs', by
            have := hmem bs'; rwa [(diracRapidityGauge hm).apply_symm_apply, (diracSliceEquiv m).apply_symm_apply] at this⟩ : deltaOneHalfDomain hm) = 0 :=
          Subtype.ext (by simp [g, hne])
        rw [hz, map_zero, inner_zero_left]
      · simp
    have hR : ∑ bs' : Bool × Fin 2, ⟪g bs', diracSliceEquiv m (diracRapidityGauge hm η) bs'⟫_ℂ =
        ⟪φ.1, diracSliceEquiv m (diracRapidityGauge hm η) bs⟫_ℂ := by
      rw [Finset.sum_eq_single bs (fun bs' _ hne => by simp [g, hne]) (by simp)]; simp [g]
    exact hL.symm.trans (h0.trans hR)
  refine ⟨fun bs => (hcomp bs).1, (diracRapidityGauge hm).injective ((diracSliceEquiv m).injective ?_)⟩
  ext bs : 1; rw [diracSlice_gauge_deltaOneHalf hm]; exact (hcomp bs).2

theorem diracDeltaOneHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m) |
      ∃ h : p.1 ∈ diracDeltaOneHalfDomain hm, diracDeltaOneHalf hm ⟨p.1, h⟩ = p.2 } := by
  refine isClosed_iff_forall_filter.mpr fun p l hl hle hlim => diracDeltaOneHalf_selfAdjoint hm fun ψ => ?_
  have h1 := ((continuous_const (y := diracDeltaOneHalf hm ψ)).inner (𝕜 := ℂ) continuous_id).continuousAt.tendsto.comp
    (continuous_fst.continuousAt.tendsto.comp hlim)
  have h2 := ((continuous_const (y := ψ.1)).inner (𝕜 := ℂ) continuous_id).continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp hlim)
  have hev : (fun q : Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m) => ⟪diracDeltaOneHalf hm ψ, q.1⟫_ℂ) =ᶠ[l]
      (fun q => ⟪ψ.1, q.2⟫_ℂ) :=
    Filter.mem_of_superset (Filter.le_principal_iff.mp hle) fun q ⟨hq, hq2⟩ => by
      change ⟪diracDeltaOneHalf hm ψ, q.1⟫_ℂ = ⟪ψ.1, q.2⟫_ℂ; rw [← hq2]; exact diracDeltaOneHalf_symm hm ψ ⟨q.1, hq⟩
  exact tendsto_nhds_unique h1 (h2.congr' hev.symm)

theorem diracWedgeConj_deltaOneHalf_mem {m : ℝ} (hm : 0 < m) (ψ : diracDeltaOneHalfDomain hm) :
    ∃ hmem : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ψ) ∈ diracDeltaOneHalfDomain hm,
      diracDeltaOneHalf hm ⟨diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ψ), hmem⟩ =
        diracWedgeConjOneParticle hm ψ.1 := by
  have hcomp (b : Bool) (s : Fin 2) :
      ∃ hmem : diracSliceEquiv m (diracRapidityGauge hm (diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ψ))) (b, s) ∈ deltaOneHalfDomain hm,
        deltaOneHalf hm ⟨_, hmem⟩ = diracSliceEquiv m (diracRapidityGauge hm (diracWedgeConjOneParticle hm ψ.1)) (b, s) := by
    rw [diracSlice_gauge_wedgeConj hm _ b s, diracSlice_gauge_deltaOneHalf hm ψ (!b, s + 1),
      diracSlice_gauge_wedgeConj hm ψ.1 b s]
    obtain ⟨hd, heq⟩ := wedgeConj_deltaOneHalf_mem hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) (!b, s + 1), ψ.2 (!b, s + 1)⟩
    refine ⟨(deltaOneHalfDomain hm).smul_mem (-I) hd, ?_⟩
    have hsub : (⟨(-I) • wedgeConjOneParticle hm (deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) (!b, s + 1), ψ.2 (!b, s + 1)⟩),
        (deltaOneHalfDomain hm).smul_mem (-I) hd⟩ : deltaOneHalfDomain hm) =
        (-I) • ⟨wedgeConjOneParticle hm (deltaOneHalf hm ⟨diracSliceEquiv m (diracRapidityGauge hm ψ.1) (!b, s + 1), ψ.2 (!b, s + 1)⟩), hd⟩ := rfl
    rw [hsub, map_smul, heq]
  have hmem : diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ψ) ∈ diracDeltaOneHalfDomain hm := fun bs => (hcomp bs.1 bs.2).1
  refine ⟨hmem, (diracRapidityGauge hm).injective ((diracSliceEquiv m).injective ?_)⟩
  ext bs : 1; rw [diracSlice_gauge_deltaOneHalf hm]; exact (hcomp bs.1 bs.2).2

theorem diracWedgeConj_deltaOneHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m) |
      ∃ h : p.1 ∈ diracDeltaOneHalfDomain hm, diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨p.1, h⟩) = p.2 } := by
  have heq : { p : Lp ℂ 2 (diracModeMeasure m) × Lp ℂ 2 (diracModeMeasure m) |
      ∃ h : p.1 ∈ diracDeltaOneHalfDomain hm, diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨p.1, h⟩) = p.2 } =
      (fun p => (p.1, diracWedgeConjOneParticle hm p.2)) ⁻¹'
        { p | ∃ h : p.1 ∈ diracDeltaOneHalfDomain hm, diracDeltaOneHalf hm ⟨p.1, h⟩ = p.2 } := by
    ext ⟨u, v⟩; constructor
    · rintro ⟨h, hq⟩; exact ⟨h, by dsimp only at hq ⊢; rw [← hq, diracWedgeConjOneParticle_involutive]⟩
    · rintro ⟨h, he⟩; exact ⟨h, by dsimp only at he ⊢; rw [he, diracWedgeConjOneParticle_involutive]⟩
  rw [heq]; exact (diracDeltaOneHalf_closed hm).preimage (continuous_fst.prodMk ((diracWedgeConjOneParticle hm).continuous.comp continuous_snd))

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
