/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DCosineExpansion
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Hermite Martingales, Gaussian Conditioning, and Measurable Cell Partitions

Provides the probabilistic conditioning and measure-theoretic helpers for Guerra–Rosen–Simon
Neumann conditioning on `T²_L`:

1. **Hermite martingale identities (`wickPoly_three_martingale`, `wickPoly_four_martingale`):**
   integrating `wickPoly d (v₁ + v₂) (x + y)` against `y ~ N(0, v₂)` recovers `wickPoly d v₁ x`.
2. **Multivariate Gaussian conditioning (`psd_exists_sqrt`, `stdGaussianPi_linear_map_eq`,
   `gaussian_periodic_add_law_eq`):** adds `S *ᵥ z` (`S * Sᵀ = neuCovMat - perCovMat`) to the
   projected periodic field to reproduce `L²` independent unit-square Neumann GFFs.
3. **Measurable cell partition and Jensen inequality (`cellPt_mem_unitSquare`,
   `integral_unitSquare_eq_sum_cells_meas`, `lintegral_exp_neg_ge_of_integrable`).**
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Hermite Martingale Identities -/

theorem integral_pow_gaussianReal_low (v : ℝ≥0) :
    (∫ y, y ∂gaussianReal 0 v = 0) ∧
    (∫ y, y ^ 2 ∂gaussianReal 0 v = (v : ℝ)) ∧
    (∫ y, y ^ 3 ∂gaussianReal 0 v = 0) ∧
    (∫ y, y ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2) := by
  by_cases hv : v = 0
  · subst hv; simp [gaussianReal_zero_var]
  · have h0 : ∫ _y, (1 : ℝ) ∂gaussianReal 0 v = 1 := by simp
    have h1 : ∫ y, y ∂gaussianReal 0 v = 0 := by simp [integral_id_gaussianReal]
    have h2 : ∫ y, y ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
      simpa [pow_one, pow_zero, h0] using integral_gaussianReal_pow_succ hv 1
    have h3 : ∫ y, y ^ 3 ∂gaussianReal 0 v = 0 := by
      simpa [pow_one, h1] using integral_gaussianReal_pow_succ hv 2
    have h4 : ∫ y, y ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
      have h := integral_gaussianReal_pow_succ hv 3
      rw [h2] at h; norm_num at h; nlinarith [sq (v : ℝ)]
    exact ⟨h1, h2, h3, h4⟩

theorem integrable_pow_gaussianReal_all (v : ℝ≥0) (k : ℕ) :
    Integrable (fun y : ℝ => y ^ k) (gaussianReal 0 v) := by
  have hmem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (id : ℝ → ℝ) q (gaussianReal 0 v) := fun q hq => by
    have h1 := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := v) (p := q.toNNReal)
    rwa [ENNReal.coe_toNNReal hq] at h1
  have hsub : ∀ n : ℕ, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun y : ℝ => y ^ n) q (gaussianReal 0 v) := fun n => by
    induction n with
    | zero => intro q _; simpa using memLp_const (1 : ℝ)
    | succ r ih =>
      intro q hq
      have h2q : 2 * q ≠ ∞ := ENNReal.mul_ne_top (by simp) hq
      have hht : ENNReal.HolderTriple (2 * q) (2 * q) q := by
        constructor
        by_cases hq0 : q = 0
        · subst hq0; simp
        · rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← two_mul, ← mul_assoc]
          rw [ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
      have hmul := (ih (2 * q) h2q).mul' (hmem (2 * q) h2q) (r := q)
      exact hmul.ae_eq (Eventually.of_forall fun y => by simp [pow_succ'])
  exact memLp_one_iff_integrable.mp (hsub k 1 (by simp))

theorem wickPoly_three_martingale (v₁ : ℝ) (v₂ : ℝ≥0) (x : ℝ) :
    ∫ y, wickPoly 3 (v₁ + (v₂ : ℝ)) (x + y) ∂gaussianReal 0 v₂ = wickPoly 3 v₁ x := by
  obtain ⟨h1, h2, h3, _⟩ := integral_pow_gaussianReal_low v₂
  have hi := integrable_pow_gaussianReal_all v₂
  have hexp : (fun y : ℝ => wickPoly 3 (v₁ + (v₂ : ℝ)) (x + y)) =
      fun y => (x ^ 3 - 3 * (v₁ + (v₂ : ℝ)) * x) + (3 * x ^ 2 - 3 * (v₁ + (v₂ : ℝ))) * y +
        (3 * x) * y ^ 2 + y ^ 3 := funext fun y => by rw [wickPoly_three]; ring
  rw [hexp]
  have i0 : Integrable (fun _ : ℝ => x ^ 3 - 3 * (v₁ + (v₂ : ℝ)) * x) (gaussianReal 0 v₂) := integrable_const _
  have i1 : Integrable (fun y : ℝ => (3 * x ^ 2 - 3 * (v₁ + (v₂ : ℝ))) * y) (gaussianReal 0 v₂) :=
    ((hi 1).const_mul (3 * x ^ 2 - 3 * (v₁ + (v₂ : ℝ)))).congr (Eventually.of_forall fun _ => by simp)
  have i2 : Integrable (fun y : ℝ => (3 * x) * y ^ 2) (gaussianReal 0 v₂) := (hi 2).const_mul _
  have i3 : Integrable (fun y : ℝ => y ^ 3) (gaussianReal 0 v₂) := hi 3
  have i01 : Integrable (fun y : ℝ => (x ^ 3 - 3 * (v₁ + (v₂ : ℝ)) * x) + (3 * x ^ 2 - 3 * (v₁ + (v₂ : ℝ))) * y) (gaussianReal 0 v₂) := i0.add i1
  have i012 : Integrable (fun y : ℝ => (x ^ 3 - 3 * (v₁ + (v₂ : ℝ)) * x) + (3 * x ^ 2 - 3 * (v₁ + (v₂ : ℝ))) * y + (3 * x) * y ^ 2) (gaussianReal 0 v₂) := i01.add i2
  rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1, integral_const, integral_const_mul, integral_const_mul,
    h1, h2, h3, wickPoly_three]; simp; ring

theorem wickPoly_four_martingale (v₁ : ℝ) (v₂ : ℝ≥0) (x : ℝ) :
    ∫ y, wickPoly 4 (v₁ + (v₂ : ℝ)) (x + y) ∂gaussianReal 0 v₂ = wickPoly 4 v₁ x := by
  obtain ⟨h1, h2, h3, h4⟩ := integral_pow_gaussianReal_low v₂
  have hi := integrable_pow_gaussianReal_all v₂
  have hexp : (fun y : ℝ => wickPoly 4 (v₁ + (v₂ : ℝ)) (x + y)) =
      fun y => (x ^ 4 - 6 * (v₁ + (v₂ : ℝ)) * x ^ 2 + 3 * (v₁ + (v₂ : ℝ)) ^ 2) +
        (4 * x ^ 3 - 12 * (v₁ + (v₂ : ℝ)) * x) * y + (6 * x ^ 2 - 6 * (v₁ + (v₂ : ℝ))) * y ^ 2 +
        (4 * x) * y ^ 3 + y ^ 4 := funext fun y => by rw [wickPoly_four]; ring
  rw [hexp]
  have i0 : Integrable (fun _ : ℝ => x ^ 4 - 6 * (v₁ + (v₂ : ℝ)) * x ^ 2 + 3 * (v₁ + (v₂ : ℝ)) ^ 2) (gaussianReal 0 v₂) := integrable_const _
  have i1 : Integrable (fun y : ℝ => (4 * x ^ 3 - 12 * (v₁ + (v₂ : ℝ)) * x) * y) (gaussianReal 0 v₂) :=
    ((hi 1).const_mul (4 * x ^ 3 - 12 * (v₁ + (v₂ : ℝ)) * x)).congr (Eventually.of_forall fun _ => by simp)
  have i2 : Integrable (fun y : ℝ => (6 * x ^ 2 - 6 * (v₁ + (v₂ : ℝ))) * y ^ 2) (gaussianReal 0 v₂) := (hi 2).const_mul _
  have i3 : Integrable (fun y : ℝ => (4 * x) * y ^ 3) (gaussianReal 0 v₂) := (hi 3).const_mul _
  have i4 : Integrable (fun y : ℝ => y ^ 4) (gaussianReal 0 v₂) := hi 4
  have i01 : Integrable (fun y : ℝ => (x ^ 4 - 6 * (v₁ + (v₂ : ℝ)) * x ^ 2 + 3 * (v₁ + (v₂ : ℝ)) ^ 2) + (4 * x ^ 3 - 12 * (v₁ + (v₂ : ℝ)) * x) * y) (gaussianReal 0 v₂) := i0.add i1
  have i012 : Integrable (fun y : ℝ => (x ^ 4 - 6 * (v₁ + (v₂ : ℝ)) * x ^ 2 + 3 * (v₁ + (v₂ : ℝ)) ^ 2) + (4 * x ^ 3 - 12 * (v₁ + (v₂ : ℝ)) * x) * y + (6 * x ^ 2 - 6 * (v₁ + (v₂ : ℝ))) * y ^ 2) (gaussianReal 0 v₂) := i01.add i2
  have i0123 : Integrable (fun y : ℝ => (x ^ 4 - 6 * (v₁ + (v₂ : ℝ)) * x ^ 2 + 3 * (v₁ + (v₂ : ℝ)) ^ 2) + (4 * x ^ 3 - 12 * (v₁ + (v₂ : ℝ)) * x) * y + (6 * x ^ 2 - 6 * (v₁ + (v₂ : ℝ))) * y ^ 2 + (4 * x) * y ^ 3) (gaussianReal 0 v₂) := i012.add i3
  rw [integral_add i0123 i4, integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    h1, h2, h3, h4, wickPoly_four]; simp; ring

/-! ### 2. Multivariate Gaussian Conditioning and PSD Square Root -/

/-- Standard i.i.d. `N(0, 1)` product measure on `ι → ℝ`. -/
def stdGaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ : ι => gaussianReal 0 1

instance instIsProbabilityMeasure_stdGaussianPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussianPi ι) := by
  unfold stdGaussianPi; infer_instance

/-- Every real positive semidefinite matrix `D` admits a real square-root factor `S * Sᵀ = D`. -/
theorem psd_exists_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℝ}
    (hD : D.PosSemidef) : ∃ S : Matrix ι ι ℝ, S * Sᵀ = D := by
  let U : Matrix ι ι ℝ := (hD.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)
  let d : ι → ℝ := fun i => Real.sqrt (hD.isHermitian.eigenvalues i)
  refine ⟨U * Matrix.diagonal d, ?_⟩
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal d),
    Matrix.diagonal_mul_diagonal]
  have hd2 : (fun i => d i * d i) = hD.isHermitian.eigenvalues := funext fun i =>
    Real.mul_self_sqrt (hD.eigenvalues_nonneg i)
  rw [hd2, ← Matrix.mul_assoc]
  have hspec := hD.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id] using hspec.symm

/-- A linear combination of i.i.d. standard Gaussians has exact law `gaussianReal 0 (∑ a_i²)`. -/
theorem stdGaussianPi_linear_map_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (stdGaussianPi ι).map (fun z : ι → ℝ => ∑ i : ι, a i * z i) =
      gaussianReal 0 (∑ i : ι, (a i) ^ 2).toNNReal := by
  have hmeas : Measurable (fun z : ι → ℝ => ∑ i : ι, a i * z i) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have : IsProbabilityMeasure ((stdGaussianPi ι).map (fun z : ι → ℝ => ∑ i : ι, a i * z i)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map hmeas.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable,
    charFun_gaussianReal]
  have hprod : (fun z : ι → ℝ => Complex.exp ((t : ℂ) * ((∑ i : ι, a i * z i : ℝ) : ℂ) * Complex.I)) =
      fun z => ∏ i : ι, Complex.exp (((t * a i * z i : ℝ) : ℂ) * Complex.I) := funext fun z => by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hprod, stdGaussianPi, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (f := fun i x => Complex.exp (((t * a i * x : ℝ) : ℂ) * Complex.I))]
  have h1d : ∀ i : ι, ∫ x : ℝ, Complex.exp (((t * a i * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(t ^ 2 * (a i) ^ 2 : ℂ) / 2) := fun i => by
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (t * a i)
    rw [charFun_apply_real] at hcf
    simpa [mul_assoc, mul_pow, NNReal.coe_one, mul_one, neg_div] using hcf
  simp_rw [h1d, ← Complex.exp_sum]
  congr 1; simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), Complex.ofReal_sum, ← Finset.sum_div,
    Finset.sum_neg_distrib, neg_div, ← Finset.mul_sum]
  congr 1; rw [mul_comm]; congr 1; congr 1
  exact Finset.sum_congr rfl fun i _ => by push_cast; rfl

/-- Multivariate Gaussian law identity: adding `S *ᵥ z` (`S * Sᵀ = neuCovMat - perCovMat`) to the
projected periodic modes reproduces `L²` independent unit-square Neumann GFFs. -/
theorem gaussian_periodic_add_law_eq {m : ℝ} (hm : 0 < m) {L : ℕ} (hL : 0 < L) (N K : ℕ)
    {S : Matrix (NeuIdx L K) (NeuIdx L K) ℝ}
    (hS : S * Sᵀ = neuCovMat m L K - perCovMat m L N K) :
    let μ₁ := torusGFFMeasure L hL m hm
    let μ₂ : Measure ((Fin L × Fin L) → GFFSample) := Measure.pi fun _ => gffMeasure (2 * m) (by positivity)
    let X : GFFSample → NeuIdx L K → ℝ := fun ω α => ∑ k ∈ box2D N, projCoeff L α k * ω k
    let W : ((Fin L × Fin L) → GFFSample) → NeuIdx L K → ℝ := fun η α => 2 * η α.1 ((α.2.1.1 : ℤ), (α.2.2.1 : ℤ))
    (μ₁.prod (stdGaussianPi (NeuIdx L K))).map (fun p => X p.1 + S *ᵥ p.2) = μ₂.map W := by
  intro μ₁ μ₂ X W
  have hLm : 0 < torusMass L m := by unfold torusMass; positivity
  have h2m : 0 < 2 * m := by positivity
  have hX_meas : Measurable X := measurable_pi_lambda _ fun α =>
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  have hY_meas : Measurable (fun z : NeuIdx L K → ℝ => S *ᵥ z) := measurable_pi_lambda _ fun α =>
    Finset.measurable_sum Finset.univ fun β _ => measurable_const.mul (measurable_pi_apply β)
  have hW_meas : Measurable W := measurable_pi_lambda _ fun α =>
    measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply α.1))
  let e : (NeuIdx L K → ℝ) ≃ₜ EuclideanSpace ℝ (NeuIdx L K) :=
    { toEquiv := (WithLp.equiv 2 (NeuIdx L K → ℝ)).symm
      continuous_toFun := PiLp.continuous_toLp 2 _
      continuous_invFun := PiLp.continuous_ofLp 2 _ }
  let fXY : GFFSample × (NeuIdx L K → ℝ) → NeuIdx L K → ℝ := fun p => X p.1 + S *ᵥ p.2
  have hfXY_meas : Measurable fXY := (hX_meas.comp measurable_fst).add (hY_meas.comp measurable_snd)
  have he_meas : Measurable e := e.continuous.measurable
  have : IsProbabilityMeasure ((μ₁.prod (stdGaussianPi (NeuIdx L K))).map (e ∘ fXY)) :=
    Measure.isProbabilityMeasure_map (he_meas.comp hfXY_meas).aemeasurable
  have : IsProbabilityMeasure (μ₂.map (e ∘ W)) := Measure.isProbabilityMeasure_map (he_meas.comp hW_meas).aemeasurable
  suffices hE : (μ₁.prod (stdGaussianPi (NeuIdx L K))).map (e ∘ fXY) = μ₂.map (e ∘ W) by
    have h1 := congrArg (Measure.map e.symm) hE
    rw [Measure.map_map e.symm.continuous.measurable (he_meas.comp hfXY_meas),
      Measure.map_map e.symm.continuous.measurable (he_meas.comp hW_meas)] at h1
    simpa [Function.comp_def, fXY] using h1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, charFun_apply,
    integral_map (he_meas.comp hfXY_meas).aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (NeuIdx L K) => Complex.exp ((@inner ℝ _ _ x t : ℝ) * Complex.I)).aestronglyMeasurable,
    integral_map (he_meas.comp hW_meas).aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (NeuIdx L K) => Complex.exp ((@inner ℝ _ _ x t : ℝ) * Complex.I)).aestronglyMeasurable]
  let tv : NeuIdx L K → ℝ := fun α => t.ofLp α
  have hinner_eq : ∀ v : NeuIdx L K → ℝ, @inner ℝ _ _ (e v) t = ∑ α : NeuIdx L K, tv α * v α := fun v => by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun α _ => by simp only [RCLike.inner_apply, conj_trivial]; rfl
  have hcf_box : ∀ (m' : ℝ) (hm' : 0 < m') (B : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℝ),
      ∫ ω, Complex.exp (((∑ k ∈ B, a k * ω k : ℝ) : ℂ) * Complex.I) ∂gffMeasure m' hm' =
        Complex.exp (-((∑ k ∈ B, (a k) ^ 2 * (gffEig m' k)⁻¹ : ℝ) : ℂ) / 2) := fun m' hm' B a => by
    let F : (B → ℝ) → ℂ := fun z => ∏ k : B, Complex.exp (((a k.1 * z k : ℝ) : ℂ) * Complex.I)
    have hrew : (fun ω : GFFSample => Complex.exp (((∑ k ∈ B, a k * ω k : ℝ) : ℂ) * Complex.I)) =
        fun ω => F (Finset.restrict B ω) := funext fun ω => by
      dsimp only [F]; rw [← Complex.exp_sum]; congr 1
      rw [← Finset.sum_attach B, ← Finset.univ_eq_attach]; push_cast; rw [Finset.sum_mul]; rfl
    rw [hrew, ← integral_map (Finset.measurable_restrict B).aemeasurable (by fun_prop : Continuous F).aestronglyMeasurable]
    have hmap : (gffMeasure m' hm').map (Finset.restrict B) = Measure.pi fun k : B => gaussianReal 0 (gffModeVar m' hm' k.1) := by
      simpa [gffMeasure] using Measure.infinitePi_map_restrict (I := B) (μ := fun k => gaussianReal 0 (gffModeVar m' hm' k))
    rw [hmap, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
      (f := fun (k : B) (x : ℝ) => Complex.exp (((a k.1 * x : ℝ) : ℂ) * Complex.I)),
      Finset.univ_eq_attach, Finset.prod_attach B (fun k => ∫ x : ℝ, Complex.exp (((a k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (gffModeVar m' hm' k))]
    have h1k : ∀ k ∈ B, ∫ x : ℝ, Complex.exp (((a k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (gffModeVar m' hm' k) =
        Complex.exp (-((a k) ^ 2 * (gffEig m' k)⁻¹ : ℂ) / 2) := fun k _ => by
      have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := gffModeVar m' hm' k) (a k)
      rw [charFun_apply_real] at hcf
      have hv : ((gffModeVar m' hm' k : ℝ) : ℂ) = (((gffEig m' k)⁻¹ : ℝ) : ℂ) := rfl
      rw [hv] at hcf; simpa [mul_comm, neg_div] using hcf
    rw [Finset.prod_congr rfl h1k, ← Complex.exp_sum]; congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, Complex.ofReal_sum]
    congr 1; congr 1; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have hLHS : ∫ p, Complex.exp ((@inner ℝ _ _ (e (X p.1 + S *ᵥ p.2)) t : ℝ) * Complex.I) ∂(μ₁.prod (stdGaussianPi (NeuIdx L K))) =
      Complex.exp (-((tv ⬝ᵥ (neuCovMat m L K *ᵥ tv) : ℝ) : ℂ) / 2) := by
    have hsplit : (fun p : GFFSample × (NeuIdx L K → ℝ) => Complex.exp ((@inner ℝ _ _ (e (X p.1 + S *ᵥ p.2)) t : ℝ) * Complex.I)) =
        fun p => Complex.exp (((∑ α, tv α * X p.1 α : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((∑ α, tv α * (S *ᵥ p.2) α : ℝ) : ℂ) * Complex.I) := funext fun p => by
      rw [hinner_eq, ← Complex.exp_add]; congr 1
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; push_cast; ring
    rw [hsplit, integral_prod_mul (f := fun ω => Complex.exp (((∑ α, tv α * X ω α : ℝ) : ℂ) * Complex.I))
      (g := fun z => Complex.exp (((∑ α, tv α * (S *ᵥ z) α : ℝ) : ℂ) * Complex.I))]
    have h1 : ∫ ω, Complex.exp (((∑ α, tv α * X ω α : ℝ) : ℂ) * Complex.I) ∂μ₁ =
        Complex.exp (-((tv ⬝ᵥ (perCovMat m L N K *ᵥ tv) : ℝ) : ℂ) / 2) := by
      let a : ℤ × ℤ → ℝ := fun k => ∑ α : NeuIdx L K, tv α * projCoeff L α k
      have hlin : ∀ ω, ∑ α : NeuIdx L K, tv α * X ω α = ∑ k ∈ box2D N, a k * ω k := fun ω => by
        dsimp only [X, a]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by ring
      simp_rw [hlin]; change ∫ ω, _ ∂gffMeasure (torusMass L m) hLm = _; rw [hcf_box]
      congr 1; congr 1; congr 1; congr 1
      simp only [dotProduct, Matrix.mulVec, perCovMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      calc ∑ k ∈ box2D N, (a k) ^ 2 * (gffEig (torusMass L m) k)⁻¹
          = ∑ k ∈ box2D N, ∑ α : NeuIdx L K, ∑ β : NeuIdx L K, tv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β k * tv β) :=
            Finset.sum_congr rfl fun k _ => by
              dsimp only [a]; rw [sq, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun α _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun β _ => by ring
        _ = ∑ α : NeuIdx L K, ∑ k ∈ box2D N, ∑ β : NeuIdx L K, tv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β k * tv β) := Finset.sum_comm
        _ = ∑ α : NeuIdx L K, ∑ β : NeuIdx L K, ∑ k ∈ box2D N, tv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β k * tv β) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have h2 : ∫ z, Complex.exp (((∑ α, tv α * (S *ᵥ z) α : ℝ) : ℂ) * Complex.I) ∂stdGaussianPi (NeuIdx L K) =
        Complex.exp (-((tv ⬝ᵥ ((neuCovMat m L K - perCovMat m L N K) *ᵥ tv) : ℝ) : ℂ) / 2) := by
      let b : NeuIdx L K → ℝ := Sᵀ *ᵥ tv
      have hlin : ∀ z : NeuIdx L K → ℝ, ∑ α : NeuIdx L K, tv α * (S *ᵥ z) α = ∑ β : NeuIdx L K, b β * z β := fun z => by
        simpa [dotProduct, Matrix.mulVec_transpose, b, mul_comm] using Matrix.dotProduct_mulVec tv S z
      simp_rw [hlin]
      have hb_meas : Measurable (fun z : NeuIdx L K → ℝ => ∑ β : NeuIdx L K, b β * z β) :=
        Finset.measurable_sum Finset.univ fun β _ => measurable_const.mul (measurable_pi_apply β)
      have hcf := congrArg (fun ν => charFun ν (1 : ℝ)) (stdGaussianPi_linear_map_eq b)
      rw [charFun_apply_real, charFun_gaussianReal, integral_map hb_meas.aemeasurable
        (by fun_prop : Continuous fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable] at hcf
      simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, mul_zero] at hcf
      have hnorm : ∑ β : NeuIdx L K, (b β) ^ 2 = tv ⬝ᵥ ((neuCovMat m L K - perCovMat m L N K) *ᵥ tv) := by
        rw [← hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [dotProduct, b, sq]
      rw [hcf, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), hnorm]
      congr 1; ring
    rw [h1, h2, ← Complex.exp_add]; congr 1
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.ofReal_sub]; ring
  have hRHS : ∫ η, Complex.exp ((@inner ℝ _ _ (e (W η)) t : ℝ) * Complex.I) ∂μ₂ =
      Complex.exp (-((tv ⬝ᵥ (neuCovMat m L K *ᵥ tv) : ℝ) : ℂ) / 2) := by
    have hsplit : (fun η : (Fin L × Fin L) → GFFSample => Complex.exp ((@inner ℝ _ _ (e (W η)) t : ℝ) * Complex.I)) =
        fun η => ∏ j : Fin L × Fin L, Complex.exp (((∑ n : Fin (K + 1) × Fin (K + 1),
          (2 * tv (j, n)) * η j ((n.1.1 : ℤ), (n.2.1 : ℤ)) : ℝ) : ℂ) * Complex.I) := funext fun η => by
      rw [hinner_eq, ← Complex.exp_sum, Fintype.sum_prod_type]; congr 1
      rw [Complex.ofReal_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; congr 1; exact Finset.sum_congr rfl fun n _ => by dsimp only [W]; ring
    rw [hsplit]; dsimp only [μ₂]
    rw [integral_fintype_prod_eq_prod (E := fun _ => GFFSample)
      (f := fun j ω => Complex.exp (((∑ n : Fin (K + 1) × Fin (K + 1),
        (2 * tv (j, n)) * ω ((n.1.1 : ℤ), (n.2.1 : ℤ)) : ℝ) : ℂ) * Complex.I))]
    have hj : ∀ j : Fin L × Fin L,
        ∫ ω, Complex.exp (((∑ n : Fin (K + 1) × Fin (K + 1), (2 * tv (j, n)) * ω ((n.1.1 : ℤ), (n.2.1 : ℤ)) : ℝ) : ℂ) * Complex.I)
          ∂gffMeasure (2 * m) h2m =
        Complex.exp (-((∑ n : Fin (K + 1) × Fin (K + 1), (neuEig m (n.1.1, n.2.1))⁻¹ * (tv (j, n)) ^ 2 : ℝ) : ℂ) / 2) := fun j => by
      let c : ℤ × ℤ → ℝ := fun k => if h : k ∈ natBox2D K then 2 * tv (j, (⟨k.1.toNat, by simp [natBox2D] at h; omega⟩, ⟨k.2.toNat, by simp [natBox2D] at h; omega⟩)) else 0
      have hc_eq : ∀ n : Fin (K + 1) × Fin (K + 1), c ((n.1.1 : ℤ), (n.2.1 : ℤ)) = 2 * tv (j, n) := fun n => by
        have hm_in : ((n.1.1 : ℤ), (n.2.1 : ℤ)) ∈ natBox2D K := by simp [natBox2D]; exact ⟨Nat.le_of_lt_succ n.1.isLt, Nat.le_of_lt_succ n.2.isLt⟩
        dsimp only [c]; rw [dif_pos hm_in]; congr 2
      have hsum_eq : ∀ ω : GFFSample, ∑ n : Fin (K + 1) × Fin (K + 1), (2 * tv (j, n)) * ω ((n.1.1 : ℤ), (n.2.1 : ℤ)) =
          ∑ k ∈ natBox2D K, c k * ω k := fun ω =>
        Finset.sum_nbij (fun n : Fin (K + 1) × Fin (K + 1) => ((n.1.1 : ℤ), (n.2.1 : ℤ)))
          (fun n _ => by simp [natBox2D]; exact ⟨Nat.le_of_lt_succ n.1.isLt, Nat.le_of_lt_succ n.2.isLt⟩)
          (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2)))
          (fun k hk => by
            simp only [Finset.mem_coe, natBox2D, Finset.mem_product, Finset.mem_Icc] at hk
            exact ⟨(⟨k.1.toNat, by omega⟩, ⟨k.2.toNat, by omega⟩), Finset.mem_coe.mpr (Finset.mem_univ _),
              Prod.ext (Int.toNat_of_nonneg hk.1.1) (Int.toNat_of_nonneg hk.2.1)⟩)
          fun n _ => by rw [hc_eq n]
      simp_rw [hsum_eq]; rw [hcf_box]
      congr 1; congr 1; congr 1; congr 1
      exact (Finset.sum_nbij (fun n : Fin (K + 1) × Fin (K + 1) => ((n.1.1 : ℤ), (n.2.1 : ℤ)))
        (fun n _ => by simp [natBox2D]; exact ⟨Nat.le_of_lt_succ n.1.isLt, Nat.le_of_lt_succ n.2.isLt⟩)
        (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2)))
        (fun k hk => by
          simp only [Finset.mem_coe, natBox2D, Finset.mem_product, Finset.mem_Icc] at hk
          exact ⟨(⟨k.1.toNat, by omega⟩, ⟨k.2.toNat, by omega⟩), Finset.mem_coe.mpr (Finset.mem_univ _),
            Prod.ext (Int.toNat_of_nonneg hk.1.1) (Int.toNat_of_nonneg hk.2.1)⟩)
        fun n _ => by
          have heig : gffEig (2 * m) ((n.1.1 : ℤ), (n.2.1 : ℤ)) = 4 * neuEig m (n.1.1, n.2.1) := by unfold gffEig neuEig; push_cast; ring
          rw [hc_eq n, heig, mul_inv]; ring).symm
    simp_rw [hj, ← Complex.exp_sum]; congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    congr 1; congr 1; congr 1
    rw [← Fintype.sum_prod_type (f := fun p : NeuIdx L K => (neuEig m (p.2.1.1, p.2.2.1))⁻¹ * (tv p) ^ 2)]
    simp only [dotProduct, neuCovMat, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  dsimp only [Function.comp_apply, fXY]
  rw [hLHS, hRHS]

/-! ### 3. Reusable Cell-Partition, Jensen, and Wick-Continuity Helpers -/

theorem cellPt_mem_unitSquare {L : ℕ} (hL : 0 < L) (j : Fin L × Fin L) {x : ℝ × ℝ} (hx : x ∈ unitSquare) :
    cellPt L j x ∈ unitSquare := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1 : (j.1.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j.1.isLt
  have h2 : (j.2.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j.2.isLt
  exact ⟨⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j.1.1, hx.1.1]) hLpos.le,
      (div_le_one hLpos).mpr (by linarith [hx.1.2])⟩,
    ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j.2.1, hx.2.1]) hLpos.le,
      (div_le_one hLpos).mpr (by linarith [hx.2.2])⟩⟩

theorem lintegral_exp_neg_ge_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Integrable X μ) :
    ENNReal.ofReal (Real.exp (-∫ ω, X ω ∂μ)) ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-X ω)) ∂μ := by
  by_cases htop : ∫⁻ ω, ENNReal.ofReal (Real.exp (-X ω)) ∂μ = ∞
  · rw [htop]; exact le_top
  · have hmeas : AEStronglyMeasurable (fun ω => Real.exp (-X ω)) μ :=
      (Real.continuous_exp.comp continuous_neg).comp_aestronglyMeasurable hX.aestronglyMeasurable
    have hint : Integrable (fun ω => Real.exp (-X ω)) μ := by
      refine ⟨hmeas, ?_⟩
      have heq : (∫⁻ ω, ‖Real.exp (-X ω)‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (Real.exp (-X ω)) ∂μ :=
        lintegral_congr fun ω => by rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      unfold HasFiniteIntegral; rw [heq]; exact lt_top_iff_ne_top.mpr htop
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    let c := ∫ ω, X ω ∂μ
    have htan : ∀ ω, Real.exp (-c) * (1 - (X ω - c)) ≤ Real.exp (-X ω) := fun ω => by
      have h1 := Real.add_one_le_exp (c - X ω)
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c)).le
      rw [← Real.exp_add] at h2
      rw [show -c + (c - X ω) = -X ω by ring] at h2; linarith
    have hXc : Integrable (fun ω => X ω - c) μ := hX.sub (integrable_const c)
    have hint_l : Integrable (fun ω => Real.exp (-c) * (1 - (X ω - c))) μ :=
      ((integrable_const (1 : ℝ)).sub hXc).const_mul (Real.exp (-c))
    have hmono := integral_mono hint_l hint htan
    rw [integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hXc, integral_sub hX (integrable_const c)] at hmono
    simpa [c] using hmono

theorem continuous_wickPoly_twoArg (d : ℕ) : Continuous (fun q : ℝ × ℝ => wickPoly d q.1 q.2) := by
  induction d using Nat.strong_induction_on with
  | h r ih => match r with
    | 0 => exact continuous_const
    | 1 => exact continuous_snd
    | s + 2 => exact (continuous_snd.mul (ih (s + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih s (by omega)))

theorem abs_wickPoly_four_le {v t Mv Mt : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ Mv) (ht : |t| ≤ Mt) :
    |wickPoly 4 v t| ≤ Mt ^ 4 + 6 * Mv * Mt ^ 2 + 3 * Mv ^ 2 := by
  rw [wickPoly_four]
  have h1 := abs_add_le (t ^ 4 - 6 * v * t ^ 2) (3 * v ^ 2)
  have h2 := abs_sub (t ^ 4) (6 * v * t ^ 2)
  have h6 : |6 * v * t ^ 2| = 6 * v * |t| ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num), abs_of_nonneg hv0]
  have h3 : |3 * v ^ 2| = 3 * v ^ 2 := by
    rw [abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num), abs_of_nonneg hv0]
  rw [abs_pow, h6] at h2; rw [h3] at h1
  nlinarith [pow_le_pow_left₀ (abs_nonneg t) ht 4, pow_le_pow_left₀ (abs_nonneg t) ht 2, pow_le_pow_left₀ hv0 hv 2]

theorem abs_wickPoly_three_le {v t Mv Mt : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ Mv) (ht : |t| ≤ Mt) :
    |wickPoly 3 v t| ≤ Mt ^ 3 + 3 * Mv * Mt := by
  rw [wickPoly_three]
  have h1 := abs_sub (t ^ 3) (3 * v * t)
  have h3 : |3 * v * t| = 3 * v * |t| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 3 by norm_num), abs_of_nonneg hv0]
  rw [abs_pow, h3] at h1
  nlinarith [pow_le_pow_left₀ (abs_nonneg t) ht 3, abs_nonneg t]

/-- Exact partition of `[0, 1]²` into `L²` scaled unit cells for bounded measurable functions. -/
theorem integral_unitSquare_eq_sum_cells_meas {L : ℕ} (hL : 0 < L) {h : ℝ × ℝ → ℝ}
    (hh_meas : Measurable h) {C : ℝ} (_hC : 0 ≤ C) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ C) :
    ∫ y in unitSquare, h y = ((L : ℝ) ^ 2)⁻¹ * ∑ j : Fin L × Fin L, ∫ x in unitSquare, h (cellPt L j x) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1d : ∀ (u : ℝ → ℝ), Measurable u → (∀ t ∈ Set.Icc (0 : ℝ) 1, |u t| ≤ C) →
      ∫ t in (0 : ℝ)..1, u t = (L : ℝ)⁻¹ * ∑ j : Fin L, ∫ s in (0 : ℝ)..1, u (((j.1 : ℝ) + s) / (L : ℝ)) := fun u hu hub => by
    have hint_ab : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable u volume a b := fun a b ha hab hb => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (integrableOn_const (C := C) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' hu.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by simpa [Real.norm_eq_abs] using hub t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hcell : ∀ j : Fin L, (L : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1, u (((j.1 : ℝ) + s) / (L : ℝ)) =
        ∫ t in ((j.1 : ℝ) / (L : ℝ))..(((j.1 : ℝ) + 1) / (L : ℝ)), u t := fun j => by
      have hsub : ∀ s : ℝ, ((j.1 : ℝ) + s) / (L : ℝ) = (L : ℝ)⁻¹ * s + (j.1 : ℝ) / (L : ℝ) := fun s => by ring
      simp_rw [hsub]; rw [intervalIntegral.integral_comp_mul_add u (inv_ne_zero hLpos.ne') ((j.1 : ℝ) / (L : ℝ))]
      simp only [smul_eq_mul, inv_inv, mul_zero, zero_add, mul_one]
      rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul, show (L : ℝ)⁻¹ + (j.1 : ℝ) / (L : ℝ) = ((j.1 : ℝ) + 1) / (L : ℝ) by ring]
    rw [Finset.mul_sum]; simp_rw [hcell]
    have htele : ∀ r : ℕ, r ≤ L → ∑ i ∈ Finset.range r, ∫ t in ((i : ℝ) / (L : ℝ))..(((i : ℝ) + 1) / (L : ℝ)), u t =
        ∫ t in (0 : ℝ)..((r : ℝ) / (L : ℝ)), u t := fun r => by
      induction r with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega), intervalIntegral.integral_add_adjacent_intervals
          (hint_ab 0 ((k : ℝ) / (L : ℝ)) le_rfl (by positivity) ((div_le_one hLpos).mpr (by exact_mod_cast (by omega : k ≤ L))))
          (hint_ab ((k : ℝ) / (L : ℝ)) (((k : ℝ) + 1) / (L : ℝ)) (by positivity) (by gcongr; linarith)
            ((div_le_one hLpos).mpr (by exact_mod_cast hk)))]
        push_cast; rfl
    rw [Fin.sum_univ_eq_sum_range (fun i => ∫ t in ((i : ℝ) / (L : ℝ))..(((i : ℝ) + 1) / (L : ℝ)), u t) L,
      htele L le_rfl, div_self hLpos.ne']
  have hint_h : IntegrableOn h unitSquare volume :=
    (integrableOn_const (C := C) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono' hh_meas.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by simpa [Real.norm_eq_abs] using hh_bd y hy)
  rw [integral_unitSquare_eq hint_h]
  have hm1 : Measurable (fun y₁ : ℝ => ∫ y₂ in (0 : ℝ)..1, h (y₁, y₂)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]; exact (hh_meas.stronglyMeasurable.integral_prod_right').measurable
  rw [h1d (fun y₁ => ∫ y₂ in (0 : ℝ)..1, h (y₁, y₂)) hm1 fun t ht => by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
      (f := fun y₂ => h (t, y₂)) fun y₂ hy₂ => by
        rw [Set.uIoc_of_le zero_le_one] at hy₂; simpa [Real.norm_eq_abs] using hh_bd (t, y₂) ⟨ht, ⟨hy₂.1.le, hy₂.2⟩⟩
    simpa [Real.norm_eq_abs] using hle]
  have hin : ∀ j₁ : Fin L, ∀ s₁ ∈ Set.Icc (0 : ℝ) 1,
      ∫ y₂ in (0 : ℝ)..1, h (((j₁.1 : ℝ) + s₁) / (L : ℝ), y₂) =
        (L : ℝ)⁻¹ * ∑ j₂ : Fin L, ∫ s₂ in (0 : ℝ)..1, h (cellPt L (j₁, j₂) (s₁, s₂)) := fun j₁ s₁ hs₁ =>
    h1d (fun y₂ => h (((j₁.1 : ℝ) + s₁) / (L : ℝ), y₂)) (hh_meas.comp (measurable_const.prodMk measurable_id)) fun y₂ hy₂ => by
      have hj1 : (j₁.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast j₁.isLt
      exact hh_bd _ ⟨⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j₁.1, hs₁.1]) hLpos.le,
        (div_le_one hLpos).mpr (by linarith [hs₁.2])⟩, hy₂⟩
  have hstep : ∀ j₁ : Fin L, ∫ s₁ in (0 : ℝ)..1, ∫ y₂ in (0 : ℝ)..1, h (((j₁.1 : ℝ) + s₁) / (L : ℝ), y₂) =
      (L : ℝ)⁻¹ * ∑ j₂ : Fin L, ∫ x in unitSquare, h (cellPt L (j₁, j₂) x) := fun j₁ => by
    trans (∫ s₁ in (0 : ℝ)..1, (L : ℝ)⁻¹ * ∑ j₂ : Fin L, ∫ s₂ in (0 : ℝ)..1, h (cellPt L (j₁, j₂) (s₁, s₂)))
    · exact intervalIntegral.integral_congr fun s₁ hs₁ => by rw [Set.uIcc_of_le zero_le_one] at hs₁; exact hin j₁ s₁ hs₁
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hint_j2 : ∀ j₂ : Fin L, IntervalIntegrable (fun s₁ => ∫ s₂ in (0 : ℝ)..1, h (cellPt L (j₁, j₂) (s₁, s₂))) volume 0 1 := fun j₂ => by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hm2 : Measurable (fun s₁ => ∫ s₂ in (0 : ℝ)..1, h (cellPt L (j₁, j₂) (s₁, s₂))) := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        exact ((hh_meas.comp (continuous_cellPt L (j₁, j₂)).measurable).stronglyMeasurable.integral_prod_right').measurable
      refine (integrableOn_const (C := C) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono' hm2.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun s₁ hs₁ => ?_)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
        (f := fun s₂ => h (cellPt L (j₁, j₂) (s₁, s₂))) fun s₂ hs₂ => by
          rw [Set.uIoc_of_le zero_le_one] at hs₂
          simpa [Real.norm_eq_abs] using hh_bd _ (cellPt_mem_unitSquare hL (j₁, j₂) ⟨⟨hs₁.1.le, hs₁.2⟩, ⟨hs₂.1.le, hs₂.2⟩⟩)
      simpa [Real.norm_eq_abs] using hle
    rw [intervalIntegral.integral_finsetSum fun j₂ _ => hint_j2 j₂]
    refine Finset.sum_congr rfl fun j₂ _ => (integral_unitSquare_eq (E := ℝ)
      (f := fun x => h (cellPt L (j₁, j₂) x)) ?_).symm
    exact (integrableOn_const (C := C) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hh_meas.comp (continuous_cellPt L (j₁, j₂)).measurable).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
        simpa [Real.norm_eq_abs] using hh_bd _ (cellPt_mem_unitSquare hL (j₁, j₂) hx))
  simp_rw [hstep, ← Finset.mul_sum, ← mul_assoc, Fintype.sum_prod_type]
  rw [show (L : ℝ)⁻¹ * (L : ℝ)⁻¹ = ((L : ℝ) ^ 2)⁻¹ by ring]

/-- Continuity of a cell Wick functional in the finite vector of cosine coefficients `v : NeuIdx L K → ℝ`. -/
theorem continuous_cell_wick_functional {L : ℕ} (hL : 0 < L) (K : ℕ) (j : Fin L × Fin L) (lam β : ℝ)
    {varF : ℝ × ℝ → ℝ} (hvar_c : Continuous varF) (hvar_nn : ∀ x ∈ unitSquare, 0 ≤ varF x)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ 1) :
    Continuous fun v : NeuIdx L K → ℝ =>
      ∫ x in unitSquare, (lam * wickPoly 4 (varF x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x) -
        β * g (cellPt L j x) * wickPoly 3 (varF x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x)) := by
  refine continuous_iff_continuousAt.mpr fun v₀ => ?_
  let R := 1 + ∑ α : NeuIdx L K, |v₀ α|
  have hR : 0 ≤ R := by linarith [Finset.sum_nonneg (s := Finset.univ) fun α _ => abs_nonneg (v₀ α)]
  obtain ⟨Mv, hMv⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hvar_c.continuousOn
  let Mv' := max Mv 0
  let MY := ((K + 1) * (K + 1) : ℝ) * (R * 2)
  let C := |lam| * (MY ^ 4 + 6 * Mv' * MY ^ 2 + 3 * Mv' ^ 2) + |β| * (MY ^ 3 + 3 * Mv' * MY)
  refine continuousAt_of_dominated (bound := fun _ => C) (Eventually.of_forall fun v => ?_) ?_
    (integrableOn_const (C := C) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) (Eventually.of_forall fun x => ?_)
  · have hphi_c : Continuous fun x => ∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x :=
      continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)
    exact ((continuous_const.mul ((continuous_wickPoly_twoArg 4).comp (hvar_c.prodMk hphi_c))).measurable.sub
      ((measurable_const.mul (hg_meas.comp (continuous_cellPt L j).measurable)).mul
        ((continuous_wickPoly_twoArg 3).comp (hvar_c.prodMk hphi_c)).measurable)).aestronglyMeasurable
  · have hnhd : ∀ᶠ v in 𝓝 v₀, ∀ α : NeuIdx L K, |v α| ≤ R :=
      Filter.Eventually.mono (Metric.ball_mem_nhds v₀ zero_lt_one) fun v hv α => by
        have h1 : |v α - v₀ α| < 1 := by simpa [Real.dist_eq] using (dist_le_pi_dist v v₀ α).trans_lt (Metric.mem_ball.mp hv)
        have h2 : |v₀ α| ≤ ∑ β' : NeuIdx L K, |v₀ β'| :=
          Finset.single_le_sum (f := fun β' : NeuIdx L K => |v₀ β'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α)
        linarith [abs_sub_abs_le_abs_sub (v α) (v₀ α)]
    filter_upwards [hnhd] with v hv
    filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
    have hY : |∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x| ≤ MY := by
      calc _ ≤ ∑ n : Fin (K + 1) × Fin (K + 1), |v (j, n) * cos2D (n.1.1, n.2.1) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n : Fin (K + 1) × Fin (K + 1), R * 2 := Finset.sum_le_sum fun n _ => by
            rw [abs_mul]; exact mul_le_mul (hv _) (abs_cos2D_le _ x) (abs_nonneg _) hR
        _ = MY := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, MY]; push_cast; ring
    have hv_bd : varF x ≤ Mv' := by
      have h1 : |varF x| ≤ Mv := by simpa [Real.norm_eq_abs] using hMv x hx
      rw [abs_of_nonneg (hvar_nn x hx)] at h1; exact h1.trans (le_max_left _ _)
    have h4 := abs_wickPoly_four_le (hvar_nn x hx) hv_bd hY
    have h3 := abs_wickPoly_three_le (hvar_nn x hx) hv_bd hY
    have hg_c := hg_bd _ (cellPt_mem_unitSquare hL j hx)
    rw [Real.norm_eq_abs]
    let y := ∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x
    have hsub := abs_sub (lam * wickPoly 4 (varF x) y) (β * g (cellPt L j x) * wickPoly 3 (varF x) y)
    rw [abs_mul, abs_mul, abs_mul] at hsub
    have hbg : |β| * |g (cellPt L j x)| * |wickPoly 3 (varF x) y| ≤ |β| * (MY ^ 3 + 3 * Mv' * MY) :=
      mul_le_mul (mul_le_of_le_one_right (abs_nonneg β) hg_c) h3 (abs_nonneg _) (abs_nonneg β)
    nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg lam)]
  · refine Continuous.continuousAt ?_
    have hlin_c : Continuous fun v : NeuIdx L K → ℝ => ∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x :=
      continuous_finsetSum _ fun n _ => (continuous_apply (j, n)).mul continuous_const
    exact (continuous_const.mul ((continuous_wickPoly 4 _).comp hlin_c)).sub
      (continuous_const.mul ((continuous_wickPoly 3 _).comp hlin_c))

end

end EverythingIsALie.Bridge.Phi42D
