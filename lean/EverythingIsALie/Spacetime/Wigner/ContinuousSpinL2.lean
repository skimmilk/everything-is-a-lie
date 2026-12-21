/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MasslessL2Representations
import EverythingIsALie.Spacetime.Wigner.L2StrongContinuity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Wigner's Massless Continuous-Spin `L²` Unitary Representations

1. **Continuous-Spin `ISO(2)` Representation on `L²(S¹)`:** Normalized Haar measure `CircleHaar` on `AddCircle (2π)`,
   separable Hilbert space `ContinuousSpinFiber`, unitary representation `iso2ContinuousSpinRep ρ ε` (`ρ > 0`, parity
   `ε : Fin 2`), strong and joint continuity, infinite Fourier spin ladder `e_n` with weights `u^(ε - 2n)` mixed
   nontrivially by null translations, and nonexistence of any nonzero finite-dimensional invariant subspace.
2. **Induced `PoincareCover` Continuous-Spin `L²` Representation:** Separable Hilbert space
   `WignerContinuousSpinL2 := L²(ℝ³, d³p / 2‖p⃗‖; ContinuousSpinFiber)`, `ISO(2)` Wigner cocycle, unitary homomorphism
   `wignerContinuousSpinL2Rep ρ ε`, global `(-1)^ε` parity, translation strong continuity, and `continuousSpinWavepacket`.
3. **Unitary Inequivalence:** No continuous-spin representation (`ρ > 0`) is unitarily equivalent to any finite-helicity
   massless representation `wignerMasslessL2Rep k`, and bosonic (`ε = 0`) vs. fermionic (`ε = 1`) reps are inequivalent.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Topology FourierTransform
noncomputable section

private local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
private local instance fact_two_ne_top : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩

/-! ### Section 1: Continuous-Spin `ISO(2)` Unitary Representation on `L²(S¹)` -/

/-- Normalized Haar probability measure on `AddCircle (2π) ≃ S¹` and fiber Hilbert space `L²(S¹)`. -/
abbrev CircleHaar : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
abbrev ContinuousSpinFiber := MeasureTheory.Lp ℂ 2 CircleHaar
theorem continuousSpinFiber_complete : CompleteSpace ContinuousSpinFiber := inferInstance
@[instance_reducible] def continuousSpinFiber_innerProductSpace : InnerProductSpace ℂ ContinuousSpinFiber := inferInstance
theorem continuousSpinFiber_separable : TopologicalSpace.SeparableSpace ContinuousSpinFiber := inferInstance
private lemma circleHaar_singleton (θ : AddCircle (2 * Real.pi)) : CircleHaar {θ} = 0 := by
  have hv : (volume : Measure (AddCircle (2 * Real.pi))) {θ} = 0 := by simpa [Metric.closedBall_zero] using AddCircle.volume_closedBall (T := 2 * Real.pi) (x := θ) 0
  rw [AddCircle.volume_eq_smul_haarAddCircle, Measure.smul_apply, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

/-- Product metric/topology on `ISO2 ≃ Circle × ℂ` induced by `ISO2 ↪ ℂ × ℂ`. -/
private def iso2Embed (g : ISO2) : ℂ × ℂ := ((g.angle : ℂ), g.trans)
instance instPseudoMetricSpaceISO2 : PseudoMetricSpace ISO2 := PseudoMetricSpace.induced iso2Embed inferInstance
private lemma isInducing_iso2Embed : Topology.IsInducing iso2Embed := ⟨rfl⟩
instance instSecondCountableISO2 : SecondCountableTopology ISO2 := isInducing_iso2Embed.secondCountableTopology
private lemma continuous_iso2_angle : Continuous ISO2.angle := Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_fst.comp isInducing_iso2Embed.continuous)
private lemma continuous_iso2_trans : Continuous ISO2.trans := continuous_snd.comp isInducing_iso2Embed.continuous
private lemma continuous_iso2Trans : Continuous iso2Trans := isInducing_iso2Embed.continuous_iff.mpr (continuous_const.prodMk continuous_id)
private lemma toCircle_eq_homeomorphCircle' (θ : AddCircle (2 * Real.pi)) : AddCircle.toCircle θ = AddCircle.homeomorphCircle' θ := by
  induction θ using QuotientAddGroup.induction_on with | H x => rw [AddCircle.toCircle_apply_mk, AddCircle.homeomorphCircle'_apply_mk, div_self Real.two_pi_pos.ne', one_mul]

/-- Circle angle shift corresponding to `u ↦ u⁻²` on `SO(2) ≃ AddCircle (2π)`. -/
def iso2AngleShift (u : Circle) : AddCircle (2 * Real.pi) := AddCircle.homeomorphCircle'.symm (u⁻¹ ^ 2)
private lemma toCircle_iso2AngleShift (u : Circle) : AddCircle.toCircle (iso2AngleShift u) = u⁻¹ ^ 2 := by rw [toCircle_eq_homeomorphCircle']; exact AddCircle.homeomorphCircle'.apply_symm_apply _
private lemma iso2AngleShift_one : iso2AngleShift 1 = 0 := AddCircle.injective_toCircle Real.two_pi_pos.ne' (by simp [toCircle_iso2AngleShift])
private lemma iso2AngleShift_neg_one : iso2AngleShift (-1) = 0 := AddCircle.injective_toCircle Real.two_pi_pos.ne' (by simp [toCircle_iso2AngleShift])
private lemma iso2AngleShift_mul (u₁ u₂ : Circle) : iso2AngleShift (u₁ * u₂) = iso2AngleShift u₁ + iso2AngleShift u₂ :=
  AddCircle.injective_toCircle Real.two_pi_pos.ne' (by rw [AddCircle.toCircle_add, toCircle_iso2AngleShift, toCircle_iso2AngleShift, toCircle_iso2AngleShift, mul_inv, mul_pow, mul_comm])

private lemma lpFiber_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : α → E →ₗᵢ[ℂ] E) (hmeas : ∀ φ : Lp E 2 μ, AEStronglyMeasurable (fun x => T x (φ x)) μ) (φ : Lp E 2 μ) : MemLp (fun x => T x (φ x)) 2 μ := by
  refine ⟨hmeas φ, ?_⟩
  have heq : eLpNorm (fun x => T x (φ x)) 2 μ = eLpNorm φ 2 μ := eLpNorm_congr_norm_ae (ae_of_all _ fun x => (T x).norm_map (φ x))
  rw [heq]; exact Lp.eLpNorm_lt_top φ
private def lpFiberIsometry {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : α → E →ₗᵢ[ℂ] E) (hmeas : ∀ φ : Lp E 2 μ, AEStronglyMeasurable (fun x => T x (φ x)) μ) : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ where
  toLinearMap :=
    { toFun := fun φ => (lpFiber_memLp T hmeas φ).toLp _
      map_add' := fun φ₁ φ₂ => by
        let f₁ := (lpFiber_memLp T hmeas φ₁).toLp _; let f₂ := (lpFiber_memLp T hmeas φ₂).toLp _; apply Lp.ext
        filter_upwards [(lpFiber_memLp T hmeas (φ₁ + φ₂)).coeFn_toLp, (lpFiber_memLp T hmeas φ₁).coeFn_toLp, (lpFiber_memLp T hmeas φ₂).coeFn_toLp,
          Lp.coeFn_add φ₁ φ₂, Lp.coeFn_add f₁ f₂] with x h12 h1 h2 ha1 ha2
        change ((lpFiber_memLp T hmeas (φ₁ + φ₂)).toLp _) x = (f₁ + f₂) x; rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2]
      map_smul' := fun c φ => by
        let f := (lpFiber_memLp T hmeas φ).toLp _; apply Lp.ext
        filter_upwards [(lpFiber_memLp T hmeas (c • φ)).coeFn_toLp, (lpFiber_memLp T hmeas φ).coeFn_toLp, Lp.coeFn_smul c φ, Lp.coeFn_smul c f] with x h1 h2 hs1 hs2
        change ((lpFiber_memLp T hmeas (c • φ)).toLp _) x = (c • f) x; rw [h1, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2] }
  norm_map' φ := by
    change ‖(lpFiber_memLp T hmeas φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun x => (T x).norm_map (φ x)))
private def unitSmulIsometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (z : ℂ) (hz : ‖z‖ = 1) : E →ₗᵢ[ℂ] E := ⟨z • LinearMap.id, fun v => by simp [norm_smul, hz]⟩

/-- Pointwise unit-modulus `ISO(2)` character `exp(i ρ Re(conj w · ζ(θ))) · u^ε`. -/
def iso2Char (ρ : ℝ) (ε : Fin 2) (g : ISO2) (θ : AddCircle (2 * Real.pi)) : ℂ :=
  Complex.exp (I * ((ρ * ((starRingEnd ℂ g.trans) * (AddCircle.toCircle θ : ℂ)).re : ℝ) : ℂ)) * (g.angle : ℂ) ^ ε.1
lemma iso2Char_norm (ρ : ℝ) (ε : Fin 2) (g : ISO2) (θ : AddCircle (2 * Real.pi)) : ‖iso2Char ρ ε g θ‖ = 1 := by
  unfold iso2Char; rw [norm_mul, show ‖Complex.exp (I * ((ρ * ((starRingEnd ℂ g.trans) * (AddCircle.toCircle θ : ℂ)).re : ℝ) : ℂ))‖ = 1 by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I], norm_pow, Circle.norm_coe, one_pow, one_mul]
private lemma continuous_iso2Char (ρ : ℝ) (ε : Fin 2) (g : ISO2) : Continuous (iso2Char ρ ε g) :=
  (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul (continuous_subtype_val.comp AddCircle.continuous_toCircle))))))).mul continuous_const
private lemma iso2Char_mul (ρ : ℝ) (ε : Fin 2) (g₁ g₂ : ISO2) (θ : AddCircle (2 * Real.pi)) :
    iso2Char ρ ε (g₁ * g₂) θ = iso2Char ρ ε g₁ θ * iso2Char ρ ε g₂ (θ + iso2AngleShift g₁.angle) := by
  unfold iso2Char
  have hζ : (AddCircle.toCircle (θ + iso2AngleShift g₁.angle) : ℂ) = (AddCircle.toCircle θ : ℂ) * starRingEnd ℂ ((g₁.angle : ℂ) ^ 2) := by
    rw [AddCircle.toCircle_add, Circle.coe_mul, toCircle_iso2AngleShift, Circle.coe_pow, Circle.coe_inv_eq_conj, map_pow]
  have hre : ρ * (starRingEnd ℂ (g₁ * g₂).trans * (AddCircle.toCircle θ : ℂ)).re =
      ρ * (starRingEnd ℂ g₁.trans * (AddCircle.toCircle θ : ℂ)).re + ρ * (starRingEnd ℂ g₂.trans * (AddCircle.toCircle (θ + iso2AngleShift g₁.angle) : ℂ)).re := by
    change ρ * (starRingEnd ℂ (g₁.trans + (g₁.angle : ℂ) ^ 2 * g₂.trans) * (AddCircle.toCircle θ : ℂ)).re = _
    rw [hζ, map_add, map_mul, add_mul, Complex.add_re, mul_add]; congr 1; congr 2; ring
  have hpow : (((g₁ * g₂).angle : Circle) : ℂ) ^ ε.1 = (g₁.angle : ℂ) ^ ε.1 * (g₂.angle : ℂ) ^ ε.1 := by
    change ((g₁.angle * g₂.angle : Circle) : ℂ) ^ ε.1 = _; rw [Circle.coe_mul, mul_pow]
  rw [hre, hpow, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

private def iso2ContinuousSpinOp (ρ : ℝ) (ε : Fin 2) (g : ISO2) : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber :=
  (lpFiberIsometry (fun θ => unitSmulIsometry (iso2Char ρ ε g θ) (iso2Char_norm ρ ε g θ))
    fun f => (continuous_iso2Char ρ ε g).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (· + iso2AngleShift g.angle) (measurePreserving_add_right CircleHaar _))
theorem iso2ContinuousSpinOp_coeFn (ρ : ℝ) (ε : Fin 2) (g : ISO2) (f : ContinuousSpinFiber) :
    iso2ContinuousSpinOp ρ ε g f =ᵐ[CircleHaar] fun θ => iso2Char ρ ε g θ * f (θ + iso2AngleShift g.angle) := by
  let h := Lp.compMeasurePreservingₗᵢ ℂ (· + iso2AngleShift g.angle) (measurePreserving_add_right CircleHaar _) f
  filter_upwards [(lpFiber_memLp (fun θ => unitSmulIsometry (iso2Char ρ ε g θ) (iso2Char_norm ρ ε g θ))
      (fun φ => (continuous_iso2Char ρ ε g).aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)) h).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right CircleHaar (iso2AngleShift g.angle))] with θ h1 h2; exact h1.trans (congr_arg (iso2Char ρ ε g θ * ·) h2)

/-- **Unitary Continuous-Spin Representation of `ISO(2)` on `L²(S¹)`.** -/
def iso2ContinuousSpinRep (ρ : ℝ) (ε : Fin 2) : ISO2 →* (ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber) where
  toFun := iso2ContinuousSpinOp ρ ε
  map_one' := LinearIsometry.ext fun f => Lp.ext <| by
    filter_upwards [iso2ContinuousSpinOp_coeFn ρ ε 1 f] with θ hθ
    change (iso2ContinuousSpinOp ρ ε 1 f) θ = f θ; rw [hθ]; simp [iso2Char, show (1 : ISO2).angle = 1 from rfl, show (1 : ISO2).trans = 0 from rfl, iso2AngleShift_one]
  map_mul' g₁ g₂ := LinearIsometry.ext fun f => Lp.ext <| by
    filter_upwards [iso2ContinuousSpinOp_coeFn ρ ε (g₁ * g₂) f, iso2ContinuousSpinOp_coeFn ρ ε g₁ (iso2ContinuousSpinOp ρ ε g₂ f),
      (measurePreserving_add_right CircleHaar (iso2AngleShift g₁.angle)).quasiMeasurePreserving.ae_eq_comp (iso2ContinuousSpinOp_coeFn ρ ε g₂ f)] with θ h12 h1 h2
    simp only [Function.comp_apply] at h2; change (iso2ContinuousSpinOp ρ ε (g₁ * g₂) f) θ = (iso2ContinuousSpinOp ρ ε g₁ (iso2ContinuousSpinOp ρ ε g₂ f)) θ
    rw [h12, h1, h2, iso2Char_mul, show (g₁ * g₂).angle = g₁.angle * g₂.angle from rfl, iso2AngleShift_mul, add_assoc]; ring
theorem iso2ContinuousSpinRep_inner (ρ : ℝ) (ε : Fin 2) (g : ISO2) (f₁ f₂ : ContinuousSpinFiber) :
    ⟪iso2ContinuousSpinRep ρ ε g f₁, iso2ContinuousSpinRep ρ ε g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ := (iso2ContinuousSpinRep ρ ε g).inner_map_map f₁ f₂
theorem iso2ContinuousSpinRep_norm (ρ : ℝ) (ε : Fin 2) (g : ISO2) (f : ContinuousSpinFiber) : ‖iso2ContinuousSpinRep ρ ε g f‖ = ‖f‖ := (iso2ContinuousSpinRep ρ ε g).norm_map f
theorem iso2ContinuousSpinRep_neg_one (ρ : ℝ) (ε : Fin 2) (f : ContinuousSpinFiber) :
    iso2ContinuousSpinRep ρ ε (iso2Rot (-1)) f = ((-1 : ℂ) ^ ε.1) • f := by
  apply Lp.ext; filter_upwards [iso2ContinuousSpinOp_coeFn ρ ε (iso2Rot (-1)) f, Lp.coeFn_smul ((-1 : ℂ) ^ ε.1) f] with θ hθ hs
  change (iso2ContinuousSpinOp ρ ε (iso2Rot (-1)) f) θ = _; rw [hθ, hs, Pi.smul_apply, smul_eq_mul]; simp [iso2Char, iso2Rot, iso2AngleShift_neg_one]

/-- Fourier mode `e_n(θ) = e^{i n θ}` in `ContinuousSpinFiber` and its `U(1)` rotation eigenvalue `u^(ε - 2n)`. -/
abbrev continuousSpinMode (n : ℤ) : ContinuousSpinFiber := fourierLp (T := 2 * Real.pi) 2 n
theorem continuousSpinMode_orthonormal : Orthonormal ℂ continuousSpinMode := orthonormal_fourier
private lemma iso2ContinuousSpinRep_mode_coeFn (ρ : ℝ) (ε : Fin 2) (g : ISO2) (n : ℤ) :
    iso2ContinuousSpinRep ρ ε g (continuousSpinMode n) =ᵐ[CircleHaar] fun θ =>
      Complex.exp (I * ((ρ * ((starRingEnd ℂ g.trans) * (AddCircle.toCircle θ : ℂ)).re : ℝ) : ℂ)) * ((g.angle : ℂ) ^ ((ε.1 : ℤ) - 2 * n)) * fourier (T := 2 * Real.pi) n θ := by
  filter_upwards [iso2ContinuousSpinOp_coeFn ρ ε g (continuousSpinMode n),
    (measurePreserving_add_right CircleHaar (iso2AngleShift g.angle)).quasiMeasurePreserving.ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) 2 n)] with θ hθ hfs
  simp only [Function.comp_apply] at hfs; change (iso2ContinuousSpinOp ρ ε g (continuousSpinMode n)) θ = _; rw [hθ, hfs]
  simp only [iso2Char, fourier_apply, AddCircle.toCircle_zsmul]
  rw [AddCircle.toCircle_add, toCircle_iso2AngleShift, mul_zpow, Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow, Circle.coe_pow, Circle.coe_inv,
    zpow_sub₀ (Circle.coe_ne_zero g.angle), zpow_natCast, inv_pow, _root_.inv_zpow, ← zpow_natCast (g.angle : ℂ) 2, ← _root_.zpow_mul]; simp only [Nat.cast_ofNat]; ring
theorem iso2ContinuousSpinRep_rot_mode (ρ : ℝ) (ε : Fin 2) (u : Circle) (n : ℤ) :
    iso2ContinuousSpinRep ρ ε (iso2Rot u) (continuousSpinMode n) = ((u : ℂ) ^ ((ε.1 : ℤ) - 2 * n)) • continuousSpinMode n := by
  apply Lp.ext; filter_upwards [iso2ContinuousSpinRep_mode_coeFn ρ ε (iso2Rot u) n, Lp.coeFn_smul ((u : ℂ) ^ ((ε.1 : ℤ) - 2 * n)) (continuousSpinMode n),
    coeFn_fourierLp (T := 2 * Real.pi) 2 n] with θ hθ hs hf; rw [hθ, hs, Pi.smul_apply, smul_eq_mul, hf]; simp [iso2Rot]

private lemma norm_exp_I_sub_le (a b : ℝ) : ‖Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ)) = Complex.exp (I * (((a + b) / 2 : ℝ) : ℂ)) * (2 * I * (Real.sin ((a - b) / 2) : ℂ)) := by
    have hs : Complex.exp (I * (((a - b) / 2 : ℝ) : ℂ)) - Complex.exp (-(I * (((a - b) / 2 : ℝ) : ℂ))) = 2 * I * (Real.sin ((a - b) / 2) : ℂ) := by
      rw [mul_comm I, show -(↑((a - b) / 2) * I) = (((-((a - b) / 2) : ℝ) : ℂ)) * I by push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [← hs, mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 2 <;> push_cast <;> ring
  rw [h1, norm_mul, show ‖Complex.exp (I * (((a + b) / 2 : ℝ) : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I],
    one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hsin; linarith

/-- Strong continuity of `iso2ContinuousSpinRep ρ ε` on `ISO(2)` and joint continuity on `ISO(2) × L²(S¹)`. -/
theorem iso2ContinuousSpinRep_continuous (ρ : ℝ) (ε : Fin 2) (f : ContinuousSpinFiber) :
    Continuous fun g : ISO2 => iso2ContinuousSpinRep ρ ε g f := by
  have hmode (n : ℤ) : Continuous fun g : ISO2 => iso2ContinuousSpinRep ρ ε g (continuousSpinMode n) := by
    rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro δ hδ
    have hpow : Continuous fun g : ISO2 => (g.angle : ℂ) ^ ((ε.1 : ℤ) - 2 * n) := (continuous_subtype_val.comp continuous_iso2_angle).zpow₀ _ fun g => Or.inl (Circle.coe_ne_zero g.angle)
    filter_upwards [Metric.tendsto_nhds.mp (continuous_iso2_trans.continuousAt (x := g₀)).tendsto (δ / (2 * (|ρ| + 1))) (by positivity),
      Metric.tendsto_nhds.mp (hpow.continuousAt (x := g₀)).tendsto (δ / 2) (by positivity)] with g hg1 hg2; rw [dist_eq_norm] at hg1 hg2 ⊢
    set C : ℝ := |ρ| * ‖g.trans - g₀.trans‖ + ‖(g.angle : ℂ) ^ ((ε.1 : ℤ) - 2 * n) - (g₀.angle : ℂ) ^ ((ε.1 : ℤ) - 2 * n)‖
    have hae : ∀ᵐ θ ∂CircleHaar, ‖(iso2ContinuousSpinRep ρ ε g (continuousSpinMode n) - iso2ContinuousSpinRep ρ ε g₀ (continuousSpinMode n)) θ‖ ≤ C := by
      filter_upwards [Lp.coeFn_sub (iso2ContinuousSpinRep ρ ε g (continuousSpinMode n)) (iso2ContinuousSpinRep ρ ε g₀ (continuousSpinMode n)),
        iso2ContinuousSpinRep_mode_coeFn ρ ε g n, iso2ContinuousSpinRep_mode_coeFn ρ ε g₀ n] with θ hsub hg_eq hg0_eq
      rw [hsub, Pi.sub_apply, hg_eq, hg0_eq, ← sub_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      set a := ρ * ((starRingEnd ℂ g.trans) * (AddCircle.toCircle θ : ℂ)).re; set b := ρ * ((starRingEnd ℂ g₀.trans) * (AddCircle.toCircle θ : ℂ)).re
      set u := (g.angle : ℂ) ^ ((ε.1 : ℤ) - 2 * n); set u₀ := (g₀.angle : ℂ) ^ ((ε.1 : ℤ) - 2 * n)
      have hab : |a - b| ≤ |ρ| * ‖g.trans - g₀.trans‖ := by
        rw [show a - b = ρ * (starRingEnd ℂ (g.trans - g₀.trans) * (AddCircle.toCircle θ : ℂ)).re by simp only [a, b, map_sub, sub_mul, Complex.sub_re]; ring, abs_mul]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one])) (abs_nonneg _)
      calc ‖Complex.exp (I * (a : ℂ)) * u - Complex.exp (I * (b : ℂ)) * u₀‖
          = ‖(Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ))) * u + Complex.exp (I * (b : ℂ)) * (u - u₀)‖ := by congr 1; ring
        _ ≤ ‖Complex.exp (I * (a : ℂ)) - Complex.exp (I * (b : ℂ))‖ + ‖u - u₀‖ := by
            refine (norm_add_le _ _).trans_eq ?_; rw [norm_mul, norm_mul, show ‖u‖ = 1 by simp [u, Circle.norm_coe],
              show ‖Complex.exp (I * (b : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I], mul_one, one_mul]
        _ ≤ C := add_le_add ((norm_exp_I_sub_le a b).trans hab) le_rfl
    have hle : ‖iso2ContinuousSpinRep ρ ε g (continuousSpinMode n) - iso2ContinuousSpinRep ρ ε g₀ (continuousSpinMode n)‖ ≤ C := by
      have h1' := MeasureTheory.eLpNorm_le_of_ae_bound (p := 2) hae; rw [measure_univ, ENNReal.one_rpow, one_mul] at h1'
      rw [Lp.norm_def]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1').trans (by simp [show 0 ≤ C by positivity])
    have h2' := mul_lt_mul_of_pos_left hg1 (by positivity : (0 : ℝ) < |ρ| + 1)
    rw [show (|ρ| + 1) * (δ / (2 * (|ρ| + 1))) = δ / 2 by field_simp [show |ρ| + 1 ≠ 0 by positivity]] at h2'; nlinarith [norm_nonneg (g.trans - g₀.trans)]
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range continuousSpinMode), Continuous fun g : ISO2 => iso2ContinuousSpinRep ρ ε g φ := fun φ hφ =>
    Submodule.span_induction (by rintro _ ⟨n, rfl⟩; exact hmode n) (by simpa using continuous_const)
      (fun _ _ _ _ hx hy => by simp_rw [map_add]; exact hx.add hy) (fun c _ _ hx => by simp_rw [map_smul]; exact (continuous_const (y := c)).smul hx) hφ
  rw [continuous_iff_continuousAt]; intro g₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro δ hδ
  have hmem : f ∈ (Submodule.span ℂ (Set.range continuousSpinMode)).topologicalClosure := by rw [span_fourierLp_closure_eq_top (T := 2 * Real.pi) (p := 2) (by simp)]; trivial
  obtain ⟨φ, hφ_span, hφ_dist⟩ := Metric.mem_closure_iff.mp hmem (δ / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp ((hspan φ hφ_span).continuousAt (x := g₀)).tendsto (δ / 3) (by positivity)] with g hg; rw [dist_eq_norm] at hφ_dist hg ⊢
  calc ‖iso2ContinuousSpinRep ρ ε g f - iso2ContinuousSpinRep ρ ε g₀ f‖
      = ‖(iso2ContinuousSpinRep ρ ε g (f - φ) + (iso2ContinuousSpinRep ρ ε g φ - iso2ContinuousSpinRep ρ ε g₀ φ)) + iso2ContinuousSpinRep ρ ε g₀ (φ - f)‖ := by simp only [map_sub]; congr 1; abel
    _ ≤ ‖iso2ContinuousSpinRep ρ ε g (f - φ)‖ + ‖iso2ContinuousSpinRep ρ ε g φ - iso2ContinuousSpinRep ρ ε g₀ φ‖ + ‖iso2ContinuousSpinRep ρ ε g₀ (φ - f)‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖f - φ‖ + ‖iso2ContinuousSpinRep ρ ε g φ - iso2ContinuousSpinRep ρ ε g₀ φ‖ + ‖f - φ‖ := by rw [iso2ContinuousSpinRep_norm, iso2ContinuousSpinRep_norm, norm_sub_rev φ f]
    _ < δ := by linarith
theorem iso2ContinuousSpinRep_continuous_joint (ρ : ℝ) (ε : Fin 2) : Continuous fun p : ISO2 × ContinuousSpinFiber => iso2ContinuousSpinRep ρ ε p.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨g₀, f₀⟩; rw [ContinuousAt, Metric.tendsto_nhds, nhds_prod_eq]; intro δ hδ
  have hg := Metric.tendsto_nhds.mp ((iso2ContinuousSpinRep_continuous ρ ε f₀).continuousAt (x := g₀)).tendsto (δ / 2) (by positivity)
  filter_upwards [hg.prod_mk (Metric.ball_mem_nhds f₀ (by positivity : 0 < δ / 2))] with ⟨g, f⟩ ⟨h1, h2⟩; rw [dist_eq_norm] at h1 h2 ⊢
  calc ‖iso2ContinuousSpinRep ρ ε g f - iso2ContinuousSpinRep ρ ε g₀ f₀‖
      = ‖iso2ContinuousSpinRep ρ ε g (f - f₀) + (iso2ContinuousSpinRep ρ ε g f₀ - iso2ContinuousSpinRep ρ ε g₀ f₀)‖ := by rw [map_sub]; congr 1; abel
    _ ≤ ‖f - f₀‖ + ‖iso2ContinuousSpinRep ρ ε g f₀ - iso2ContinuousSpinRep ρ ε g₀ f₀‖ := by rw [← iso2ContinuousSpinRep_norm ρ ε g (f - f₀)]; exact norm_add_le _ _
    _ < δ := by linarith

private lemma not_const_iso2Char_trans {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : w ≠ 0) (c : ℂ) (hconst : iso2Char ρ 0 (iso2Trans w) = fun _ => c) : False := by
  let φ : ℝ → ℝ := fun t => ρ * (w.re * Real.cos t + w.im * Real.sin t); let F : ℝ → ℂ := fun t => Complex.exp (I * (φ t : ℂ))
  have hF_const : F = fun _ => c := funext fun t => by
    have hre : (starRingEnd ℂ w * (AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ)).re = w.re * Real.cos t + w.im * Real.sin t := by
      rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    simpa [F, φ, iso2Char, iso2Trans, hre] using congr_fun hconst (t : AddCircle (2 * Real.pi))
  have hderiv (t : ℝ) : -w.re * Real.sin t + w.im * Real.cos t = 0 := by
    have hφ : HasDerivAt φ (ρ * (-w.re * Real.sin t + w.im * Real.cos t)) t := by simpa [φ, mul_neg] using (((Real.hasDerivAt_cos t).const_mul w.re).add ((Real.hasDerivAt_sin t).const_mul w.im)).const_mul ρ
    have hF : HasDerivAt F (F t * (I * ((ρ * (-w.re * Real.sin t + w.im * Real.cos t) : ℝ) : ℂ))) t := (Complex.hasDerivAt_exp _).comp t (hφ.ofReal_comp.const_mul I)
    have h0 : F t * (I * ((ρ * (-w.re * Real.sin t + w.im * Real.cos t) : ℝ) : ℂ)) = 0 := by rw [← hF.deriv, hF_const]; exact deriv_const t c
    exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _))).resolve_left Complex.I_ne_zero))).resolve_left hρ.ne'
  exact hw (Complex.ext (by simpa using hderiv (Real.pi / 2)) (by simpa using hderiv 0))

/-- For `ρ > 0` and `w ≠ 0`, `iso2Trans w` nontrivially mixes every Fourier mode `e_n` into modes `m ≠ n`. -/
theorem iso2ContinuousSpinRep_trans_mixes_modes {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) {w : ℂ} (hw : w ≠ 0) (n : ℤ) :
    ∃ m : ℤ, m ≠ n ∧ ⟪continuousSpinMode m, iso2ContinuousSpinRep ρ ε (iso2Trans w) (continuousSpinMode n)⟫_ℂ ≠ 0 := by
  by_contra hnone; push Not at hnone; let B := @fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩
  let v := iso2ContinuousSpinRep ρ ε (iso2Trans w) (continuousSpinMode n); let c : ℂ := B.repr v n
  have hv_eq : v = c • continuousSpinMode n := by
    have hsingle : HasSum (fun m : ℤ => B.repr v m • B m) (B.repr v n • B n) :=
      hasSum_single n fun m hm => by rw [HilbertBasis.repr_apply_apply, show B m = continuousSpinMode m from by simp [B], hnone m hm, zero_smul]
    simpa [c, B] using (HilbertBasis.hasSum_repr B v).unique hsingle
  have hchar_ae : iso2Char ρ 0 (iso2Trans w) =ᵐ[CircleHaar] fun _ => c := by
    filter_upwards [iso2ContinuousSpinOp_coeFn ρ ε (iso2Trans w) (continuousSpinMode n), Lp.coeFn_smul c (continuousSpinMode n), coeFn_fourierLp (T := 2 * Real.pi) 2 n] with θ hθ hs hf
    have hvθ : (iso2ContinuousSpinOp ρ ε (iso2Trans w) (continuousSpinMode n)) θ = (c • continuousSpinMode n) θ :=
      congr_fun (congr_arg (fun x : ContinuousSpinFiber => (x : AddCircle (2 * Real.pi) → ℂ)) hv_eq) θ
    rw [hθ, hs, Pi.smul_apply, smul_eq_mul, show (iso2Trans w).angle = 1 from rfl, iso2AngleShift_one, add_zero, hf,
      show iso2Char ρ ε (iso2Trans w) θ = iso2Char ρ 0 (iso2Trans w) θ by simp [iso2Char, iso2Trans]] at hvθ
    exact mul_right_cancel₀ (by rw [fourier_apply]; exact Circle.coe_ne_zero _) hvθ
  exact not_const_iso2Char_trans hρ hw c (((continuous_iso2Char ρ 0 (iso2Trans w)).ae_eq_iff_eq CircleHaar continuous_const).mp hchar_ae)
theorem iso2ContinuousSpinRep_trans_ne_one {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) {w : ℂ} (hw : w ≠ 0) : iso2ContinuousSpinRep ρ ε (iso2Trans w) ≠ 1 := fun h1 => by
  obtain ⟨m, hmn, hne⟩ := iso2ContinuousSpinRep_trans_mixes_modes hρ ε hw 0; rw [h1] at hne; exact hne (continuousSpinMode_orthonormal.2 hmn)

/-- **No Finite-Dimensional Invariant Subspace:** For `ρ > 0`, `iso2ContinuousSpinRep ρ ε` admits no nonzero finite-dimensional invariant subspace. -/
theorem iso2ContinuousSpinRep_no_finite_dim_invariant {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2)
    (V : Submodule ℂ ContinuousSpinFiber) [FiniteDimensional ℂ V] (hinv : ∀ g : ISO2, ∀ v ∈ V, iso2ContinuousSpinRep ρ ε g v ∈ V) : V = ⊥ := by
  let R : ISO2 →* (V ≃ₗᵢ[ℂ] V) :=
    { toFun := fun g =>
        ⟨{ toFun := fun v => ⟨iso2ContinuousSpinRep ρ ε g v.1, hinv g v.1 v.2⟩, invFun := fun v => ⟨iso2ContinuousSpinRep ρ ε g⁻¹ v.1, hinv g⁻¹ v.1 v.2⟩
           map_add' := fun _ _ => Subtype.ext (map_add _ _ _), map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
           left_inv := fun v => Subtype.ext (by change (iso2ContinuousSpinRep ρ ε g⁻¹ * iso2ContinuousSpinRep ρ ε g) v.1 = v.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
           right_inv := fun v => Subtype.ext (by change (iso2ContinuousSpinRep ρ ε g * iso2ContinuousSpinRep ρ ε g⁻¹) v.1 = v.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl) },
         fun v => iso2ContinuousSpinRep_norm ρ ε g v.1⟩
      map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ => LinearIsometryEquiv.ext fun v => Subtype.ext (by change iso2ContinuousSpinRep ρ ε (g₁ * g₂) v.1 = _; rw [map_mul]; rfl) }
  have htriv := iso2_finite_dim_unitary_trivial_translations R fun v => continuous_induced_rng.mpr ((iso2ContinuousSpinRep_continuous ρ ε v.1).comp continuous_iso2Trans)
  rw [Submodule.eq_bot_iff]; intro f hf; set w₀ : ℂ := ((1 / ρ : ℝ) : ℂ)
  have hfix : iso2ContinuousSpinRep ρ ε (iso2Trans w₀) f = f := congr_arg Subtype.val (congr_arg (fun T => T ⟨f, hf⟩) (htriv w₀))
  have hzero_set : CircleHaar {θ : AddCircle (2 * Real.pi) | (AddCircle.toCircle θ : ℂ).re = 0} = 0 := by
    let θp : AddCircle (2 * Real.pi) := ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)); let θm : AddCircle (2 * Real.pi) := ((-(Real.pi / 2) : ℝ) : AddCircle (2 * Real.pi))
    have hp : (AddCircle.toCircle θp : ℂ) = I := by rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, Complex.exp_mul_I]; simp
    have hm : (AddCircle.toCircle θm : ℂ) = -I := by rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp, Complex.exp_mul_I]; simp
    have hsub : {θ : AddCircle (2 * Real.pi) | (AddCircle.toCircle θ : ℂ).re = 0} ⊆ {θp, θm} := fun θ hθ => by
      have hsq : (AddCircle.toCircle θ : ℂ).im ^ 2 = 1 := by
        have hn := Circle.norm_coe (AddCircle.toCircle θ); rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) zero_le_one, Complex.normSq_apply, hθ] at hn; nlinarith
      rcases sq_eq_one_iff.mp hsq with him | him
      · left; exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext (Complex.ext (by rw [hp]; simpa using hθ) (by rw [hp]; simpa using him)))
      · right; exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Subtype.ext (Complex.ext (by rw [hm]; simpa using hθ) (by rw [hm]; simpa using him)))
    exact measure_mono_null hsub (by rw [Set.insert_eq]; exact measure_union_null (circleHaar_singleton θp) (circleHaar_singleton θm))
  apply Lp.ext; filter_upwards [iso2ContinuousSpinOp_coeFn ρ ε (iso2Trans w₀) f, Lp.coeFn_zero ℂ 2 CircleHaar, compl_mem_ae_iff.mpr hzero_set] with θ hθ hz hre_ne
  have hfixθ : (iso2ContinuousSpinOp ρ ε (iso2Trans w₀) f) θ = f θ := congr_fun (congr_arg (fun x : ContinuousSpinFiber => (x : AddCircle (2 * Real.pi) → ℂ)) hfix) θ
  rw [hθ, show (iso2Trans w₀).angle = 1 from rfl, iso2AngleShift_one, add_zero] at hfixθ
  have hchar_ne1 : iso2Char ρ ε (iso2Trans w₀) θ ≠ 1 := by
    rw [show iso2Char ρ ε (iso2Trans w₀) θ = Complex.exp (I * ((AddCircle.toCircle θ : ℂ).re : ℂ)) by
      simp only [iso2Char, iso2Trans, Circle.coe_one, one_pow, mul_one, w₀, Complex.conj_ofReal, Complex.re_ofReal_mul, ← mul_assoc, mul_one_div_cancel hρ.ne', one_mul]]
    intro heq; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (by rwa [mul_comm I] at heq)
    have him : (AddCircle.toCircle θ : ℂ).re = (m : ℝ) * (2 * Real.pi) := by simpa [mul_assoc] using congr_arg Complex.im hm
    have habs : |(AddCircle.toCircle θ : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
    have hm0 : m = 0 := by
      by_contra hne; have hge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have hge : 2 * Real.pi ≤ |(AddCircle.toCircle θ : ℂ).re| := by rw [him, abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.two_le_pi]
      linarith [Real.two_le_pi]
    rw [hm0, Int.cast_zero, zero_mul] at him; exact hre_ne him
  rw [hz]; exact (mul_eq_zero.mp (show (iso2Char ρ ε (iso2Trans w₀) θ - 1) * f θ = 0 by linear_combination hfixθ)).resolve_left (sub_ne_zero.mpr hchar_ne1)

/-! ### Section 2: Induced `PoincareCover` Continuous-Spin `L²` Representation -/

/-- Separable Hilbert space `L²(ℝ³, d³p / 2‖p⃗‖; L²(S¹))` for continuous-spin massless particles. -/
abbrev WignerContinuousSpinL2 := MeasureTheory.Lp ContinuousSpinFiber 2 lorentzNullMeasure
theorem wignerContinuousSpinL2_complete : CompleteSpace WignerContinuousSpinL2 := inferInstance
@[instance_reducible] def wignerContinuousSpinL2_innerProductSpace : InnerProductSpace ℂ WignerContinuousSpinL2 := inferInstance
theorem wignerContinuousSpinL2_separable : TopologicalSpace.SeparableSpace WignerContinuousSpinL2 := inferInstance

lemma masslessWignerISO2_one (p : LightConePos) : masslessWignerISO2 1 p = 1 := iso2ToSL2C_injective (by rw [iso2ToSL2C_masslessWignerISO2, masslessWigner_one, map_one])
lemma masslessWignerISO2_mul (A B : SL2C) (p : LightConePos) : masslessWignerISO2 (A * B) p = masslessWignerISO2 A (sl2ActLightCone B p) * masslessWignerISO2 B p :=
  iso2ToSL2C_injective (by rw [iso2ToSL2C_masslessWignerISO2, map_mul, iso2ToSL2C_masslessWignerISO2, iso2ToSL2C_masslessWignerISO2, masslessWigner_mul])
lemma masslessWignerISO2_neg_one (p : LightConePos) : masslessWignerISO2 (-1) p = iso2Rot (-1) := iso2ToSL2C_injective (by rw [iso2ToSL2C_masslessWignerISO2, masslessWigner_neg_one, iso2Rot, iso2ToSL2C_neg_one])

/-- Spatial `ISO(2)` Wigner cocycle `q ↦ masslessWignerISO2 A (lightConeChart q)` (set to `1` at `0`). -/
def wignerISO2Spatial (A : SL2C) (q : Fin 3 → ℝ) : ISO2 := if hq : q = 0 then 1 else masslessWignerISO2 A (lightConeChart q hq)
private local instance instMeasurableSpaceISO2 : MeasurableSpace ISO2 := borel ISO2
private local instance instBorelSpaceISO2 : BorelSpace ISO2 := ⟨rfl⟩
private local instance instMeasurableSpaceCSFiber : MeasurableSpace ContinuousSpinFiber := borel ContinuousSpinFiber
private local instance instBorelSpaceCSFiber : BorelSpace ContinuousSpinFiber := ⟨rfl⟩

private lemma aemeasurable_wignerISO2Spatial (A : SL2C) : AEMeasurable (wignerISO2Spatial A) lorentzNullMeasure := by
  classical
  let α : (Fin 3 → ℝ) → ℂ := fun q => (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ)
  let z : (Fin 3 → ℝ) → ℂ := fun q => ((q 0 : ℂ) + (q 1 : ℂ) * I) / (2 * α q)
  have hα : Measurable α := Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ((continuous_lightConeEnergy.measurable.add (continuous_apply 2).measurable).div_const 2))
  have hz : Measurable z := ((Complex.continuous_ofReal.measurable.comp (continuous_apply 0).measurable).add ((Complex.continuous_ofReal.measurable.comp (continuous_apply 1).measurable).mul measurable_const)).div (measurable_const.mul hα)
  have hα' : Measurable fun q => (α (boostSpatialNull A q))⁻¹ := (hα.comp (continuous_boostSpatialNull A).measurable).inv
  let w00 : (Fin 3 → ℝ) → ℂ := fun q => (α (boostSpatialNull A q))⁻¹ * (A.1 0 0 * α q + A.1 0 1 * z q)
  let w01 : (Fin 3 → ℝ) → ℂ := fun q => (α (boostSpatialNull A q))⁻¹ * A.1 0 1 * (α q)⁻¹
  have hWpair : Measurable fun q => (w00 q, w01 q * w00 q) :=
    (hα'.mul ((measurable_const.mul hα).add (measurable_const.mul hz))).prodMk (((hα'.mul measurable_const).mul hα.inv).mul (hα'.mul ((measurable_const.mul hα).add (measurable_const.mul hz))))
  let S : Set (Fin 3 → ℝ) := {q | q ∈ nullRegOpen ∧ boostSpatialNull A q ∈ nullRegOpen}
  have hS_meas : MeasurableSet S := isOpen_nullRegOpen.measurableSet.inter (isOpen_nullRegOpen.measurableSet.preimage (continuous_boostSpatialNull A).measurable)
  have hS_ae : ∀ᵐ q ∂lorentzNullMeasure, q ∈ S := by
    have hr : ∀ᵐ q ∂lorentzNullMeasure, q ∈ nullRegOpen := by rw [ae_iff]; exact lorentzNullMeasure_compl_nullRegOpen
    exact hr.and ((measurePreserving_boostSpatialNull A).quasiMeasurePreserving.ae hr)
  have hW_on : ∀ q ∈ S, iso2Embed (wignerISO2Spatial A q) = (w00 q, w01 q * w00 q) := fun q ⟨hq, hAq⟩ => by
    have hq0 := ne_zero_of_mem_nullRegOpen hq
    have hinv (B : SL2C) : (B⁻¹).1 = Matrix.adjugate B.1 := by
      have h1 : B.1 * Matrix.adjugate B.1 = 1 := by rw [Matrix.mul_adjugate, B.2, one_smul]
      calc (B⁻¹).1 = ((B⁻¹).1 * B.1) * Matrix.adjugate B.1 := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
        _ = Matrix.adjugate B.1 := by rw [show (B⁻¹).1 * B.1 = 1 from congr_arg Subtype.val (inv_mul_cancel B), Matrix.one_mul]
    have hM : (masslessWigner A (lightConeChart q hq0)).1 = Matrix.adjugate !![α (boostSpatialNull A q), 0; z (boostSpatialNull A q), (α (boostSpatialNull A q))⁻¹] * A.1 * !![α q, 0; z q, (α q)⁻¹] := by
      change ((masslessBoost (sl2ActLightCone A (lightConeChart q hq0)))⁻¹.1 * A.1 * (masslessBoost (lightConeChart q hq0)).1) = _
      rw [hinv, ← lightConeChart_boostSpatialNull A hq0]; simp [masslessBoost, (nullRegOpen_iff q).mp hq, (nullRegOpen_iff _).mp hAq, lightConeChart, lightConeVec, α, z]
    have h00 : (masslessWigner A (lightConeChart q hq0)).1 0 0 = w00 q := by rw [hM]; simp [w00, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    have h01 : (masslessWigner A (lightConeChart q hq0)).1 0 1 = w01 q := by rw [hM]; simp [w01, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    simp [iso2Embed, wignerISO2Spatial, hq0, masslessWignerISO2, wignerPhaseCircle, wignerPhase, h00, h01]
  let f : (Fin 3 → ℝ) → ISO2 := fun q => if q ∈ S then wignerISO2Spatial A q else 1
  refine ⟨f, measurable_generateFrom fun s hs => ?_, by filter_upwards [hS_ae] with q hq; simp [f, hq]⟩
  change IsOpen s at hs; rw [isInducing_iso2Embed.isOpen_iff] at hs; obtain ⟨u, hu, rfl⟩ := hs
  rw [show f ⁻¹' (iso2Embed ⁻¹' u) = (S ∩ (fun q => (w00 q, w01 q * w00 q)) ⁻¹' u) ∪ (if iso2Embed 1 ∈ u then Sᶜ else ∅) by
    ext q; by_cases hq : q ∈ S <;> by_cases h1 : iso2Embed 1 ∈ u <;> simp [f, hq, h1, hW_on]]
  exact (hS_meas.inter (hWpair hu.measurableSet)).union (by split_ifs <;> [exact hS_meas.compl; exact MeasurableSet.empty])

/-- Pointwise unitary fiber operator `e^{i a·p(q)} • D_{ρ,ε}(W(A, A⁻¹ p(q)))` on `ContinuousSpinFiber`. -/
def wignerCSFiberOp (ρ : ℝ) (ε : Fin 2) (g : PoincareCover) (q : Fin 3 → ℝ) : ContinuousSpinFiber →ₗᵢ[ℂ] ContinuousSpinFiber :=
  if hq : q = 0 then LinearIsometry.id
  else (unitSmulIsometry (Complex.exp (I * (minkDot g.trans (lightConeChart q hq).1 : ℂ))) (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])).comp
    (iso2ContinuousSpinRep ρ ε (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)))
private lemma wignerCSFiberOp_apply (ρ : ℝ) (ε : Fin 2) (g : PoincareCover) {q : Fin 3 → ℝ} (hq : q ≠ 0) (v : ContinuousSpinFiber) :
    wignerCSFiberOp ρ ε g q v = Complex.exp (I * (minkDot g.trans (lightConeChart q hq).1 : ℂ)) • iso2ContinuousSpinRep ρ ε (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) v := by
  simp [wignerCSFiberOp, hq, unitSmulIsometry]
private lemma continuous_minkDot_lightConeVec_cs (b : Momentum) : Continuous fun q : Fin 3 → ℝ => minkDot b (lightConeVec q) := by
  have hc (μ : Fin 4) := (continuous_apply μ).comp continuous_lightConeVec; unfold minkDot
  exact (((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3))
private lemma aestronglyMeasurable_cs_fiber (ρ : ℝ) (ε : Fin 2) (g : PoincareCover) (φ : WignerContinuousSpinL2) :
    AEStronglyMeasurable (fun q => wignerCSFiberOp ρ ε g q (φ q)) lorentzNullMeasure := by
  have hmeas_w := (aemeasurable_wignerISO2Spatial g.rot).comp_quasiMeasurePreserving (measurePreserving_boostSpatialNull g.rot⁻¹).quasiMeasurePreserving
  have hact_meas : AEStronglyMeasurable (fun q => iso2ContinuousSpinRep ρ ε (wignerISO2Spatial g.rot (boostSpatialNull g.rot⁻¹ q)) (φ q)) lorentzNullMeasure :=
    ((iso2ContinuousSpinRep_continuous_joint ρ ε).measurable.comp_aemeasurable (hmeas_w.prodMk (Lp.aestronglyMeasurable φ).aemeasurable)).aestronglyMeasurable
  have hexp_meas : AEStronglyMeasurable (fun q => Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ))) lorentzNullMeasure :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_lightConeVec_cs g.trans)))).aestronglyMeasurable
  refine (hexp_meas.smul hact_meas).congr ?_; filter_upwards [show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq; rw [wignerCSFiberOp_apply ρ ε g hq]; rfl

def wignerContinuousSpinL2Op (ρ : ℝ) (ε : Fin 2) (g : PoincareCover) : WignerContinuousSpinL2 →ₗᵢ[ℂ] WignerContinuousSpinL2 :=
  (lpFiberIsometry (wignerCSFiberOp ρ ε g) (aestronglyMeasurable_cs_fiber ρ ε g)).comp (Lp.compMeasurePreservingₗᵢ ℂ (boostSpatialNull g.rot⁻¹) (measurePreserving_boostSpatialNull g.rot⁻¹))
theorem wignerContinuousSpinL2Op_coeFn (ρ : ℝ) (ε : Fin 2) (g : PoincareCover) (ψ : WignerContinuousSpinL2) :
    wignerContinuousSpinL2Op ρ ε g ψ =ᵐ[lorentzNullMeasure] fun q => wignerCSFiberOp ρ ε g q (ψ (boostSpatialNull g.rot⁻¹ q)) := by
  let φ := Lp.compMeasurePreservingₗᵢ ℂ (boostSpatialNull g.rot⁻¹) (measurePreserving_boostSpatialNull g.rot⁻¹) ψ
  filter_upwards [(lpFiber_memLp (wignerCSFiberOp ρ ε g) (aestronglyMeasurable_cs_fiber ρ ε g) φ).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving ψ (measurePreserving_boostSpatialNull g.rot⁻¹)] with q h1 h2; exact h1.trans (congr_arg (wignerCSFiberOp ρ ε g q) h2)

/-- **Wigner's Genuine Unitary Massless Continuous-Spin `L²` Representation of `PoincareCover`.** -/
def wignerContinuousSpinL2Rep (ρ : ℝ) (ε : Fin 2) : PoincareCover →* (WignerContinuousSpinL2 →ₗᵢ[ℂ] WignerContinuousSpinL2) where
  toFun := wignerContinuousSpinL2Op ρ ε
  map_one' := LinearIsometry.ext fun ψ => Lp.ext <| by
    filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε 1 ψ, show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq hq0
    change (wignerContinuousSpinL2Op ρ ε 1 ψ) q = ψ q; rw [hq, wignerCSFiberOp_apply ρ ε 1 hq0]
    simp only [show (1 : PoincareCover).rot = 1 from rfl, show (1 : PoincareCover).trans = 0 from rfl, wignerISO2Spatial, hq0, ↓reduceDIte,
      minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, inv_one, boostSpatialNull_one, id_eq, masslessWignerISO2_one, map_one]; rfl
  map_mul' g₁ g₂ := LinearIsometry.ext fun ψ => Lp.ext <| by
    filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (g₁ * g₂) ψ, wignerContinuousSpinL2Op_coeFn ρ ε g₁ (wignerContinuousSpinL2Op ρ ε g₂ ψ),
      (measurePreserving_boostSpatialNull g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (wignerContinuousSpinL2Op_coeFn ρ ε g₂ ψ),
      show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq12 hq1 hq2 hq0
    simp only [Function.comp_apply] at hq2; change (wignerContinuousSpinL2Op ρ ε (g₁ * g₂) ψ) q = (wignerContinuousSpinL2Op ρ ε g₁ (wignerContinuousSpinL2Op ρ ε g₂ ψ)) q
    have hq1_ne := boostSpatialNull_ne_zero g₁.rot⁻¹ hq0; have hq2_ne := boostSpatialNull_ne_zero g₂.rot⁻¹ hq1_ne
    rw [hq12, hq1, hq2, wignerCSFiberOp_apply ρ ε (g₁ * g₂) hq0, wignerCSFiberOp_apply ρ ε g₁ hq0, wignerCSFiberOp_apply ρ ε g₂ hq1_ne]
    set p := lightConeChart q hq0; set p₁ := sl2ActLightCone g₁.rot⁻¹ p; set p₂ := sl2ActLightCone g₂.rot⁻¹ p₁
    have hq1_chart : lightConeChart (boostSpatialNull g₁.rot⁻¹ q) hq1_ne = p₁ := lightConeChart_boostSpatialNull g₁.rot⁻¹ hq0
    have hq12_pt : boostSpatialNull (g₁ * g₂).rot⁻¹ q = boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q) := by
      change boostSpatialNull (g₁.rot * g₂.rot)⁻¹ q = _; rw [_root_.mul_inv_rev, boostSpatialNull_mul]; rfl
    have hq2_chart : lightConeChart (boostSpatialNull g₂.rot⁻¹ (boostSpatialNull g₁.rot⁻¹ q)) hq2_ne = p₂ := by rw [lightConeChart_boostSpatialNull g₂.rot⁻¹ hq1_ne, hq1_chart]
    have hwig : masslessWignerISO2 (g₁ * g₂).rot p₂ = masslessWignerISO2 g₁.rot p₁ * masslessWignerISO2 g₂.rot p₂ := by
      change masslessWignerISO2 (g₁.rot * g₂.rot) p₂ = _; rw [masslessWignerISO2_mul, show sl2ActLightCone g₂.rot p₂ = p₁ by simp only [p₂, ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]]
    have hexp : Complex.exp (I * (minkDot (g₁ * g₂).trans p.1 : ℂ)) = Complex.exp (I * (minkDot g₁.trans p.1 : ℂ)) * Complex.exp (I * (minkDot g₂.trans p₁.1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) p.1 : ℂ) = _
      rw [minkDot_add_left, minkDot_sl2Act_left]; push_cast; change I * ((minkDot g₁.trans p.1 : ℂ) + (minkDot g₂.trans p₁.1 : ℂ)) = _; ring
    have hq12_ne : boostSpatialNull (g₁ * g₂).rot⁻¹ q ≠ 0 := hq12_pt ▸ hq2_ne
    have hq12_chart : lightConeChart (boostSpatialNull (g₁ * g₂).rot⁻¹ q) hq12_ne = p₂ := by simp_rw [hq12_pt]; exact hq2_chart
    simp only [wignerISO2Spatial, hq1_ne, hq2_ne, hq12_ne, ↓reduceDIte]; rw [hq12_chart, hq1_chart, hq2_chart, hq12_pt, hexp, hwig, map_mul, map_smul, smul_smul]; rfl
theorem wignerContinuousSpinL2Rep_inner (ρ : ℝ) (ε : Fin 2) (g : PoincareCover) (ψ φ : WignerContinuousSpinL2) :
    ⟪wignerContinuousSpinL2Rep ρ ε g ψ, wignerContinuousSpinL2Rep ρ ε g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := (wignerContinuousSpinL2Rep ρ ε g).inner_map_map ψ φ
theorem wignerContinuousSpinL2Rep_norm (ρ : ℝ) (ε : Fin 2) (g : PoincareCover) (ψ : WignerContinuousSpinL2) : ‖wignerContinuousSpinL2Rep ρ ε g ψ‖ = ‖ψ‖ := (wignerContinuousSpinL2Rep ρ ε g).norm_map ψ
theorem wignerContinuousSpinL2Rep_neg_one (ρ : ℝ) (ε : Fin 2) (ψ : WignerContinuousSpinL2) :
    wignerContinuousSpinL2Rep ρ ε (poincareRot (-1)) ψ = ((-1 : ℂ) ^ ε.1) • ψ := by
  apply Lp.ext
  have hneg_inv : (-1 : SL2C)⁻¹ = -1 := inv_eq_of_mul_eq_one_left (Subtype.ext (by change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1; simp))
  have hboost : boostSpatialNull (-1 : SL2C) = id := funext fun q => if hq : q = 0 then by subst hq; simp else by simp [boostSpatialNull, hq, sl2ActLightCone_neg_one, spatialOfLightCone_lightConeChart]
  filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (poincareRot (-1)) ψ, Lp.coeFn_smul ((-1 : ℂ) ^ ε.1) ψ, show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq hs hq0
  rw [hs, Pi.smul_apply]; change (wignerContinuousSpinL2Op ρ ε (poincareRot (-1)) ψ) q = _; rw [hq, wignerCSFiberOp_apply ρ ε (poincareRot (-1)) hq0]
  simp only [wignerISO2Spatial, poincareRot, hneg_inv, hboost, id_eq, hq0, ↓reduceDIte, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, masslessWignerISO2_neg_one, iso2ContinuousSpinRep_neg_one]
private lemma wignerContinuousSpinL2Rep_trans_coeFn (ρ : ℝ) (ε : Fin 2) (a : Momentum) (ψ : WignerContinuousSpinL2) :
    wignerContinuousSpinL2Rep ρ ε (poincareTrans a) ψ =ᵐ[lorentzNullMeasure] fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) • ψ q := by
  filter_upwards [wignerContinuousSpinL2Op_coeFn ρ ε (poincareTrans a) ψ, show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq hq0
  change (wignerContinuousSpinL2Op ρ ε (poincareTrans a) ψ) q = _; rw [hq, wignerCSFiberOp_apply ρ ε (poincareTrans a) hq0]
  simp only [wignerISO2Spatial, poincareTrans, inv_one, boostSpatialNull_one, id_eq, hq0, ↓reduceDIte, masslessWignerISO2_one, map_one, lightConeChart]; rfl

/-- **Strong Continuity of Spacetime Translations:** `a ↦ U_{ρ,ε}(poincareTrans a) ψ` is continuous in `L²`. -/
theorem wignerContinuousSpinL2Rep_trans_continuous (ρ : ℝ) (ε : Fin 2) (ψ : WignerContinuousSpinL2) :
    Continuous fun a : Momentum => wignerContinuousSpinL2Rep ρ ε (poincareTrans a) ψ := by
  refine continuous_iff_seqContinuous.mpr fun a a₀ ha => ?_; rw [tendsto_iff_norm_sub_tendsto_zero]; set μ := lorentzNullMeasure
  let F : ℕ → (Fin 3 → ℝ) → ℝ := fun n q => ‖(Complex.exp (I * (minkDot (a n) (lightConeVec q) : ℂ)) - Complex.exp (I * (minkDot a₀ (lightConeVec q) : ℂ))) • ψ q‖ ^ 2
  have hnorm_sq (n : ℕ) : ‖wignerContinuousSpinL2Rep ρ ε (poincareTrans (a n)) ψ - wignerContinuousSpinL2Rep ρ ε (poincareTrans a₀) ψ‖ ^ 2 = ∫ q, F n q ∂μ := by
    let δ := wignerContinuousSpinL2Rep ρ ε (poincareTrans (a n)) ψ - wignerContinuousSpinL2Rep ρ ε (poincareTrans a₀) ψ
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi; simp only [inner_self_eq_norm_sq] at hi; rw [hi]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wignerContinuousSpinL2Rep ρ ε (poincareTrans (a n)) ψ) (wignerContinuousSpinL2Rep ρ ε (poincareTrans a₀) ψ),
      wignerContinuousSpinL2Rep_trans_coeFn ρ ε (a n) ψ, wignerContinuousSpinL2Rep_trans_coeFn ρ ε a₀ ψ] with q hsub han ha0; simp only [δ, F, hsub, Pi.sub_apply, han, ha0, sub_smul]
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_lightConeVec_cs (a n))))).sub
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_lightConeVec_cs a₀))))).aestronglyMeasurable.smul (Lp.aestronglyMeasurable ψ)).norm).pow 2
  have hbound_int : Integrable (fun q => 4 * ‖ψ q‖ ^ 2) μ := ((by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re : Integrable (fun q => ‖ψ q‖ ^ 2) μ)).const_mul 4
  have hbound (n : ℕ) : ∀ᵐ q ∂μ, ‖F n q‖ ≤ 4 * ‖ψ q‖ ^ 2 := ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [norm_smul, mul_pow]
    set z₁ := Complex.exp (I * (minkDot (a n) (lightConeVec q) : ℂ)); set z₂ := Complex.exp (I * (minkDot a₀ (lightConeVec q) : ℂ))
    have h1 : ‖z₁‖ = 1 := by simp [z₁]
    have h2 : ‖z₂‖ = 1 := by simp [z₂]
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_sub_le z₁ z₂, norm_nonneg (z₁ - z₂)]) (sq_nonneg _)
  have hlim : ∀ᵐ q ∂μ, Filter.Tendsto (fun n => F n q) Filter.atTop (nhds 0) := ae_of_all _ fun q => by
    have hdot : Continuous fun b : Momentum => minkDot b (lightConeVec q) := by
      unfold minkDot; exact ((((continuous_apply (0 : Fin 4)).mul continuous_const).sub ((continuous_apply (1 : Fin 4)).mul continuous_const)).sub ((continuous_apply (2 : Fin 4)).mul continuous_const)).sub ((continuous_apply (3 : Fin 4)).mul continuous_const)
    have hcont_b : Continuous fun b : Momentum => ‖(Complex.exp (I * (minkDot b (lightConeVec q) : ℂ)) - Complex.exp (I * (minkDot a₀ (lightConeVec q) : ℂ))) • ψ q‖ ^ 2 :=
      ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).sub continuous_const).smul continuous_const).norm).pow 2
    simpa [F, Function.comp_def] using hcont_b.continuousAt.tendsto.comp ha
  have htend_sq := tendsto_integral_of_dominated_convergence (fun q => 4 * ‖ψ q‖ ^ 2) hmeas hbound_int hbound hlim
  simp_rw [← hnorm_sq, integral_zero] at htend_sq; simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

/-- Explicit nonzero continuous-spin wavepacket `q ↦ nullWaveFn q • e_0` in `WignerContinuousSpinL2`. -/
def continuousSpinWaveFn (q : Fin 3 → ℝ) : ContinuousSpinFiber := nullWaveFn q • continuousSpinMode 0
lemma continuousSpinWaveFn_memLp : MemLp continuousSpinWaveFn 2 lorentzNullMeasure := by
  refine ⟨continuous_nullWaveFn.aestronglyMeasurable.smul aestronglyMeasurable_const, ?_⟩
  have heq : eLpNorm continuousSpinWaveFn 2 lorentzNullMeasure = eLpNorm nullWaveFn 2 lorentzNullMeasure := eLpNorm_congr_norm_ae (ae_of_all _ fun q => by rw [continuousSpinWaveFn, norm_smul, continuousSpinMode_orthonormal.1 0, mul_one])
  rw [heq]; exact nullWaveFn_memLp.2
def continuousSpinWavepacket : WignerContinuousSpinL2 := continuousSpinWaveFn_memLp.toLp continuousSpinWaveFn
theorem continuousSpinWavepacket_norm : ‖continuousSpinWavepacket‖ = ‖nullWavepacket‖ := by
  rw [continuousSpinWavepacket, nullWavepacket, Lp.norm_toLp, Lp.norm_toLp]
  exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun q => by rw [continuousSpinWaveFn, norm_smul, continuousSpinMode_orthonormal.1 0, mul_one]))
theorem continuousSpinWavepacket_norm_pos : 0 < ‖continuousSpinWavepacket‖ := by rw [continuousSpinWavepacket_norm]; exact nullWavepacket_norm_pos
theorem continuousSpinWavepacket_ne_zero : continuousSpinWavepacket ≠ 0 := norm_pos_iff.mp continuousSpinWavepacket_norm_pos

/-! ### Section 3: Unitary Inequivalence to Finite-Helicity Massless Representations -/

/-- Unitary equivalence between continuous-spin reps and between continuous-spin and finite-helicity reps. -/
structure ContinuousSpinEquiv (ρ₁ : ℝ) (hρ₁ : 0 < ρ₁) (ε₁ : Fin 2) (ρ₂ : ℝ) (hρ₂ : 0 < ρ₂) (ε₂ : Fin 2) where
  toEquiv : WignerContinuousSpinL2 ≃ₗᵢ[ℂ] WignerContinuousSpinL2
  intertwine : ∀ g ψ, toEquiv (wignerContinuousSpinL2Rep ρ₁ ε₁ g ψ) = wignerContinuousSpinL2Rep ρ₂ ε₂ g (toEquiv ψ)
structure ContinuousSpinMasslessEquiv (ρ : ℝ) (hρ : 0 < ρ) (ε : Fin 2) (k : ℤ) where
  toEquiv : WignerContinuousSpinL2 ≃ₗᵢ[ℂ] WignerMasslessL2
  intertwine : ∀ g ψ, toEquiv (wignerContinuousSpinL2Rep ρ ε g ψ) = wignerMasslessL2Rep k g (toEquiv ψ)
def ContinuousSpinEquiv.refl {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) : ContinuousSpinEquiv ρ hρ ε ρ hρ ε := ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl⟩
theorem continuousSpinEquiv_nonempty {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) : Nonempty (ContinuousSpinEquiv ρ hρ ε ρ hρ ε) := ⟨ContinuousSpinEquiv.refl hρ ε⟩
/-- Bosonic (`ε = 0`) and fermionic (`ε = 1`) continuous-spin representations are unitarily inequivalent. -/
theorem continuousSpin_equiv_imp_parity_eq {ρ₁ ρ₂ : ℝ} {hρ₁ : 0 < ρ₁} {hρ₂ : 0 < ρ₂} {ε₁ ε₂ : Fin 2} (e : ContinuousSpinEquiv ρ₁ hρ₁ ε₁ ρ₂ hρ₂ ε₂) : ε₁ = ε₂ := by
  have h := e.intertwine (poincareRot (-1)) continuousSpinWavepacket; rw [wignerContinuousSpinL2Rep_neg_one, wignerContinuousSpinL2Rep_neg_one, map_smul] at h
  have hne : e.toEquiv continuousSpinWavepacket ≠ 0 := fun h0 => continuousSpinWavepacket_ne_zero (e.toEquiv.injective (by simpa using h0))
  have hsc : ((-1 : ℂ) ^ ε₁.1) = ((-1 : ℂ) ^ ε₂.1) := smul_left_injective ℂ hne h; fin_cases ε₁ <;> fin_cases ε₂ <;> first | rfl | (simp at hsc; norm_num at hsc)

private abbrev CSVec3 := EuclideanSpace ℝ (Fin 3)
private def csSpatialTrans (x : CSVec3) : Momentum := ![0, -(2 * Real.pi * x.ofLp 0), -(2 * Real.pi * x.ofLp 1), -(2 * Real.pi * x.ofLp 2)]
private lemma continuous_csSpatialTrans : Continuous csSpatialTrans := by
  have hc (i : Fin 3) : Continuous fun x : CSVec3 => x.ofLp i := (continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℝ)
  exact continuous_pi fun μ => by fin_cases μ <;> [exact continuous_const; exact (continuous_const.mul (hc 0)).neg; exact (continuous_const.mul (hc 1)).neg; exact (continuous_const.mul (hc 2)).neg]
private lemma minkDot_csSpatialTrans (x : CSVec3) (p : Momentum) : minkDot (csSpatialTrans x) p = 2 * Real.pi * ⟪x, WithLp.toLp 2 (fun i : Fin 3 => p i.succ)⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [minkDot, csSpatialTrans, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl]; ring
private def csContDiffToSchwartz {g : (Fin 3 → ℝ) → ℝ} (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) : SchwartzMap CSVec3 ℂ :=
  let eL : CSVec3 ≃L[ℝ] (Fin 3 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv
  ((hg_supp.comp_homeomorph eL.toHomeomorph).comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hg_diff.comp eL.contDiff))
private lemma csContDiffToSchwartz_apply {g : (Fin 3 → ℝ) → ℝ} (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) (q : Fin 3 → ℝ) : csContDiffToSchwartz hg_diff hg_supp (WithLp.toLp 2 q) = (g q : ℂ) := rfl
private lemma cs_contDiff_mul_eq_bochner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : CSVec3 → (Lp E 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp E 2 lorentzNullMeasure)) (hT_cont : ∀ ψ, Continuous fun x => T x ψ)
    (hT_ae : ∀ x ψ, T x ψ =ᵐ[lorentzNullMeasure] fun q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) • ψ q)
    {g : (Fin 3 → ℝ) → ℝ} (hg_diff : ContDiff ℝ (⊤ : ℕ∞) g) (hg_supp : HasCompactSupport g) (ψ : Lp E 2 lorentzNullMeasure) :
    let F : SchwartzMap CSVec3 ℂ := 𝓕 (csContDiffToSchwartz hg_diff hg_supp)
    ∃ (hmem : MemLp (fun q => (g q : ℂ) • ψ q) 2 lorentzNullMeasure), Integrable (fun x : CSVec3 => F x • T x ψ) volume ∧ (∫ x : CSVec3, F x • T x ψ ∂volume) = hmem.toLp _ := by
  intro F; obtain ⟨M, hM⟩ := hg_supp.exists_bound_of_continuous hg_diff.continuous
  have hmem : MemLp (fun q => (g q : ℂ) • ψ q) 2 lorentzNullMeasure :=
    ((Lp.memLp ψ).norm.const_mul M).mono' ((Complex.continuous_ofReal.comp hg_diff.continuous).aestronglyMeasurable.smul (Lp.aestronglyMeasurable ψ))
      (ae_of_all _ fun q => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (by simpa [Complex.norm_real] using hM q) (norm_nonneg _))
  have hint : Integrable (fun x : CSVec3 => F x • T x ψ) volume := (F.integrable.norm.mul_const ‖ψ‖).mono' (F.continuous.aestronglyMeasurable.smul (hT_cont ψ).aestronglyMeasurable) (ae_of_all _ fun x => by rw [norm_smul, (T x).norm_map])
  refine ⟨hmem, hint, ext_inner_left ℂ fun φ => ?_⟩
  rw [← innerSL_apply_apply (𝕜 := ℂ) φ, ← (innerSL ℂ φ).integral_comp_comm hint]; simp only [innerSL_apply_apply, inner_smul_right]
  have hinner_x (x : CSVec3) : ⟪φ, T x ψ⟫_ℂ = ∫ q, Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) * ⟪φ q, ψ q⟫_ℂ ∂lorentzNullMeasure := by
    rw [L2.inner_def]; refine integral_congr_ae ?_; filter_upwards [hT_ae x ψ] with q hq; rw [hq, inner_smul_right]
  simp_rw [hinner_x, ← integral_const_mul]
  let G : CSVec3 → (Fin 3 → ℝ) → ℂ := fun x q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) * F x * ⟪φ q, ψ q⟫_ℂ
  simp_rw [show ∀ x q, F x * (Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) * ⟪φ q, ψ q⟫_ℂ) = G x q from fun _ _ => by dsimp [G]; ring]
  have hG_int : Integrable (Function.uncurry G) (volume.prod lorentzNullMeasure) := by
    have h1 : Continuous fun p : CSVec3 × (Fin 3 → ℝ) => Complex.exp (((2 * Real.pi * ⟪p.1, WithLp.toLp 2 p.2⟫_ℝ : ℝ) : ℂ) * I) * F p.1 :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_fst.inner ((PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp continuous_snd)))).mul continuous_const)).mul (F.continuous.comp continuous_fst)
    refine (F.integrable.norm.mul_prod (L2.integrable_inner (𝕜 := ℂ) φ ψ).norm).mono' (h1.aestronglyMeasurable.mul (L2.integrable_inner (𝕜 := ℂ) φ ψ).aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun ⟨x, q⟩ => by dsimp [Function.uncurry, G]; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [integral_integral_swap hG_int]; dsimp only [G]; simp_rw [integral_mul_const]; rw [L2.inner_def]
  refine integral_congr_ae ?_; filter_upwards [hmem.coeFn_toLp] with q hq; rw [hq, inner_smul_right]; congr 1
  have hinv := congr_fun (congr_arg DFunLike.coe (FourierTransform.fourierInv_fourier_eq (F := SchwartzMap CSVec3 ℂ) (csContDiffToSchwartz hg_diff hg_supp))) (WithLp.toLp 2 q)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', csContDiffToSchwartz_apply] at hinv; simpa only [F, smul_eq_mul] using hinv

/-- **Continuous-Spin vs. Finite-Helicity Inequivalence:** For every `ρ > 0`, `ε : Fin 2`, and `k : ℤ`,
no unitary equivalence exists between `wignerContinuousSpinL2Rep ρ ε` and `wignerMasslessL2Rep k`. -/
theorem not_continuousSpin_massless_l2_equiv {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) (k : ℤ) : IsEmpty (ContinuousSpinMasslessEquiv ρ hρ ε k) := ⟨fun e => by
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  let B : Set (Fin 3 → ℝ) := Metric.ball 0 1; let eb : Fin 2 → ContinuousSpinFiber := fun i => continuousSpinMode (i.1 : ℤ)
  have hmem (i : Fin 2) : MemLp (B.indicator fun _ => eb i) 2 lorentzNullMeasure :=
    memLp_indicator_const 2 measurableSet_ball (eb i) (Or.inr ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : Fin 3 → ℝ) 1).measure_lt_top).ne)
  let ψ : Fin 2 → WignerContinuousSpinL2 := fun i => (hmem i).toLp _
  have hT1_ae (x : CSVec3) (φ : WignerContinuousSpinL2) : wignerContinuousSpinL2Rep ρ ε (poincareTrans (csSpatialTrans x)) φ =ᵐ[lorentzNullMeasure] fun q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) • φ q := by
    filter_upwards [wignerContinuousSpinL2Rep_trans_coeFn ρ ε (csSpatialTrans x) φ] with q hq; rw [hq, minkDot_csSpatialTrans, mul_comm I, show (fun i : Fin 3 => lightConeVec q i.succ) = q from funext (lightConeVec_succ_coord q)]
  have hT2_ae (x : CSVec3) (φ : WignerMasslessL2) : wignerMasslessL2Rep k (poincareTrans (csSpatialTrans x)) φ =ᵐ[lorentzNullMeasure] fun q => Complex.exp (((2 * Real.pi * ⟪x, WithLp.toLp 2 q⟫_ℝ : ℝ) : ℂ) * I) • φ q := by
    filter_upwards [wignerMasslessL2Op_coeFn k (poincareTrans (csSpatialTrans x)) φ, show ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 from by rw [ae_iff]; simp] with q hq hq0
    change (wignerMasslessL2Op k (poincareTrans (csSpatialTrans x)) φ) q = _; rw [hq]
    simp only [wignerMasslessMultiplier, poincareTrans, hq0, ↓reduceDIte, inv_one, boostSpatialNull_one, id_eq, wignerPhaseCircle_one, _root_.one_zpow, Circle.coe_one, mul_one, smul_eq_mul, minkDot_csSpatialTrans]
    rw [show (fun i : Fin 3 => (lightConeChart q hq0).1 i.succ) = q from funext (lightConeChart_succ hq0), mul_comm I]
  have hae_pair (i j : Fin 2) : ∀ᵐ q ∂lorentzNullMeasure, ⟪(e.toEquiv (ψ i)) q, (e.toEquiv (ψ j)) q⟫_ℂ = ⟪(ψ i) q, (ψ j) q⟫_ℂ := by
    refine ae_eq_of_integral_contDiff_smul_eq (L2.integrable_inner (𝕜 := ℂ) (e.toEquiv (ψ i)) (e.toEquiv (ψ j))).locallyIntegrable (L2.integrable_inner (𝕜 := ℂ) (ψ i) (ψ j)).locallyIntegrable fun g hg_diff hg_supp => ?_
    obtain ⟨hmem₁, hint₁, heq₁⟩ := cs_contDiff_mul_eq_bochner (fun x => wignerContinuousSpinL2Rep ρ ε (poincareTrans (csSpatialTrans x))) (fun φ => (wignerContinuousSpinL2Rep_trans_continuous ρ ε φ).comp continuous_csSpatialTrans) hT1_ae hg_diff hg_supp (ψ i)
    obtain ⟨hmem₂, _, heq₂⟩ := cs_contDiff_mul_eq_bochner (fun x => wignerMasslessL2Rep k (poincareTrans (csSpatialTrans x))) (fun φ => (wignerMasslessL2Rep_trans_continuous k φ).comp continuous_csSpatialTrans) hT2_ae hg_diff hg_supp (e.toEquiv (ψ i))
    have hU_mul : e.toEquiv (hmem₁.toLp _) = hmem₂.toLp _ := by
      rw [← heq₁, ← heq₂]
      have hcomm : (∫ x : CSVec3, e.toEquiv (𝓕 (csContDiffToSchwartz hg_diff hg_supp) x • wignerContinuousSpinL2Rep ρ ε (poincareTrans (csSpatialTrans x)) (ψ i)) ∂volume) =
          e.toEquiv (∫ x : CSVec3, 𝓕 (csContDiffToSchwartz hg_diff hg_supp) x • wignerContinuousSpinL2Rep ρ ε (poincareTrans (csSpatialTrans x)) (ψ i) ∂volume) := e.toEquiv.toLinearIsometry.toContinuousLinearMap.integral_comp_comm hint₁
      exact hcomm.symm.trans (integral_congr_ae (ae_of_all _ fun x => by simp [map_smul, e.intertwine (poincareTrans (csSpatialTrans x))]))
    have hinner : ⟪hmem₂.toLp _, e.toEquiv (ψ j)⟫_ℂ = ⟪hmem₁.toLp _, ψ j⟫_ℂ := by rw [← hU_mul, e.toEquiv.inner_map_map]
    rw [L2.inner_def, L2.inner_def] at hinner
    rw [show ∫ q, g q • ⟪(e.toEquiv (ψ i)) q, (e.toEquiv (ψ j)) q⟫_ℂ ∂lorentzNullMeasure = ∫ q, ⟪(hmem₂.toLp _) q, (e.toEquiv (ψ j)) q⟫_ℂ ∂lorentzNullMeasure from integral_congr_ae (by filter_upwards [hmem₂.coeFn_toLp] with q hq; rw [hq, inner_smul_left]; simp [Complex.real_smul]),
      show ∫ q, g q • ⟪(ψ i) q, (ψ j) q⟫_ℂ ∂lorentzNullMeasure = ∫ q, ⟪(hmem₁.toLp _) q, (ψ j) q⟫_ℂ ∂lorentzNullMeasure from integral_congr_ae (by filter_upwards [hmem₁.coeFn_toLp] with q hq; rw [hq, inner_smul_left]; simp [Complex.real_smul]), hinner]
  have hB_pos : 0 < lorentzNullMeasure B := by
    rw [lorentzNullMeasure, withDensity_apply _ measurableSet_ball]; refine (setLIntegral_pos_iff measurable_invNullEnergyDensity.ennreal_ofReal).mpr ?_
    have hpos : (0 : ℝ≥0∞) < volume (B \ {0}) := by rw [measure_sdiff_null volume_singleton_zero]; exact Metric.measure_ball_pos volume 0 zero_lt_one
    exact hpos.trans_le (measure_mono fun q hq => ⟨(ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos hq.2)).ne', hq.1⟩)
  have hae_all := (ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hae_pair i j).and (ae_all_iff.mpr fun i => (hmem i).coeFn_toLp)
  obtain ⟨q, hqB, hinner_q, hψ_q⟩ : ∃ q ∈ B, (∀ i j : Fin 2, ⟪(e.toEquiv (ψ i)) q, (e.toEquiv (ψ j)) q⟫_ℂ = ⟪(ψ i) q, (ψ j) q⟫_ℂ) ∧ (∀ i : Fin 2, (ψ i) q = B.indicator (fun _ => eb i) q) := by
    by_contra hnone; exact hB_pos.ne' (measure_mono_null (fun q hq h => hnone ⟨q, hq, h⟩) hae_all)
  have horth : Orthonormal ℂ (fun i : Fin 2 => (e.toEquiv (ψ i)) q) := by
    rw [orthonormal_iff_ite]; intro i j; rw [hinner_q i j, hψ_q i, hψ_q j, Set.indicator_of_mem hqB, Set.indicator_of_mem hqB]
    by_cases hij : i = j
    · subst hij; simp [eb, inner_self_eq_norm_sq_to_K, continuousSpinMode_orthonormal.1]
    · simp only [hij, ↓reduceIte, eb]; exact continuousSpinMode_orthonormal.2 (fun h => hij (Fin.ext (Int.ofNat.inj h)))
  have hcard := horth.linearIndependent.fintype_card_le_finrank; simp only [Fintype.card_fin, Module.finrank_self] at hcard; omega⟩

/-! ### Section 4: Master Theorem & Non-Vacuity / Sharpness Sanity Checks -/

/-- **Master Theorem for Wigner's Massless Continuous-Spin `L²` Unitary Representations.** -/
theorem wigner_continuous_spin_l2_master {ρ : ℝ} (hρ : 0 < ρ) (ε : Fin 2) :
    CompleteSpace ContinuousSpinFiber ∧ TopologicalSpace.SeparableSpace ContinuousSpinFiber ∧
    CompleteSpace WignerContinuousSpinL2 ∧ TopologicalSpace.SeparableSpace WignerContinuousSpinL2 ∧
    (∀ g (f₁ f₂ : ContinuousSpinFiber), ⟪iso2ContinuousSpinRep ρ ε g f₁, iso2ContinuousSpinRep ρ ε g f₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ) ∧
    (∀ (w : ℂ), w ≠ 0 → iso2ContinuousSpinRep ρ ε (iso2Trans w) ≠ 1) ∧
    (∀ (w : ℂ), w ≠ 0 → ∀ n : ℤ, ∃ m : ℤ, m ≠ n ∧ ⟪continuousSpinMode m, iso2ContinuousSpinRep ρ ε (iso2Trans w) (continuousSpinMode n)⟫_ℂ ≠ 0) ∧
    (∀ (V : Submodule ℂ ContinuousSpinFiber) [FiniteDimensional ℂ V], (∀ g : ISO2, ∀ v ∈ V, iso2ContinuousSpinRep ρ ε g v ∈ V) → V = ⊥) ∧
    (∀ g (ψ φ : WignerContinuousSpinL2), ⟪wignerContinuousSpinL2Rep ρ ε g ψ, wignerContinuousSpinL2Rep ρ ε g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ) ∧
    (∀ ψ : WignerContinuousSpinL2, wignerContinuousSpinL2Rep ρ ε (poincareRot (-1)) ψ = ((-1 : ℂ) ^ ε.1) • ψ) ∧
    (∀ ψ : WignerContinuousSpinL2, Continuous fun a : Momentum => wignerContinuousSpinL2Rep ρ ε (poincareTrans a) ψ) ∧
    (0 < ‖continuousSpinWavepacket‖) ∧ (∀ k : ℤ, IsEmpty (ContinuousSpinMasslessEquiv ρ hρ ε k)) :=
  ⟨continuousSpinFiber_complete, continuousSpinFiber_separable, wignerContinuousSpinL2_complete, wignerContinuousSpinL2_separable,
   iso2ContinuousSpinRep_inner ρ ε, fun _ hw => iso2ContinuousSpinRep_trans_ne_one hρ ε hw, fun _ hw => iso2ContinuousSpinRep_trans_mixes_modes hρ ε hw,
   fun V _ hinv => iso2ContinuousSpinRep_no_finite_dim_invariant hρ ε V hinv, wignerContinuousSpinL2Rep_inner ρ ε,
   wignerContinuousSpinL2Rep_neg_one ρ ε, wignerContinuousSpinL2Rep_trans_continuous ρ ε, continuousSpinWavepacket_norm_pos,
   fun k => not_continuousSpin_massless_l2_equiv hρ ε k⟩

/-- Non-vacuity and sharpness checks: bosonic (`ε = 0`) vs fermionic (`ε = 1`) parity,
inequivalence at `ρ = 1` against photon (`k = 2`), and triviality of null translations at `ρ = 0`. -/
example (ψ : WignerContinuousSpinL2) :
    wignerContinuousSpinL2Rep 1 0 (poincareRot (-1)) ψ = ψ ∧ wignerContinuousSpinL2Rep 1 1 (poincareRot (-1)) ψ = -ψ ∧
    Nonempty (ContinuousSpinEquiv 1 zero_lt_one 0 1 zero_lt_one 0) ∧ IsEmpty (ContinuousSpinEquiv 1 zero_lt_one 0 1 zero_lt_one 1) ∧
    IsEmpty (ContinuousSpinMasslessEquiv 1 zero_lt_one 0 2) ∧ (∀ w : ℂ, iso2ContinuousSpinRep 0 0 (iso2Trans w) = 1) :=
  ⟨by simpa using wignerContinuousSpinL2Rep_neg_one 1 0 ψ, by simpa using wignerContinuousSpinL2Rep_neg_one 1 1 ψ,
   continuousSpinEquiv_nonempty zero_lt_one 0, ⟨fun e => by have := continuousSpin_equiv_imp_parity_eq e; simp at this⟩,
   not_continuousSpin_massless_l2_equiv zero_lt_one 0 2,
   fun w => LinearIsometry.ext fun f => Lp.ext <| by
     filter_upwards [iso2ContinuousSpinOp_coeFn 0 0 (iso2Trans w) f] with θ hθ
     change (iso2ContinuousSpinOp 0 0 (iso2Trans w) f) θ = f θ; rw [hθ]; simp [iso2Char, iso2Trans, iso2AngleShift_one]⟩

end
end EverythingIsALie.Spacetime.Wigner