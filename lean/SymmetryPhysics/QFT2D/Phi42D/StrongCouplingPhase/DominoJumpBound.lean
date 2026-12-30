/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DominoParseval
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.GaussianConditioning

/-!
# Continuum Gaussian Exponential Bound for Domino Gradient Jumps

Proves `torus_domino_jump_gff_le`: for every `h ≥ 1` and `m₀ > 0`,
`∫⁻ exp ((3/8) * ∑_{d : Fin h × Fin (2h)} ξ_d²) ∂torusGFFMeasure (2h) m₀ ≤ 2^(h * 2h)`
using the deterministic FTC + Parseval operator bound `sum_dominoJumpCutoff_sq_le`, the PSD
square root `R * Rᵀ = 1 - M`, Jensen conditioning, and Fatou's lemma.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma integral_exp_three_eighths_sq_gaussianReal :
    Integrable (fun x : ℝ => Real.exp ((3 / 8 : ℝ) * x ^ 2)) (gaussianReal 0 1) ∧
      ∫ x : ℝ, Real.exp ((3 / 8 : ℝ) * x ^ 2) ∂gaussianReal 0 1 = 2 := by
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp ((3 / 8 : ℝ) * x ^ 2) =
      2 * gaussianPDFReal 0 (4 : ℝ≥0) x := fun x => by
    simp only [gaussianPDFReal_def, NNReal.coe_one, NNReal.coe_ofNat, sub_zero, mul_one]
    have hsq : Real.sqrt (2 * Real.pi * 4) = 2 * Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_mul (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    rw [hsq, mul_inv, mul_assoc (Real.sqrt _)⁻¹, ← Real.exp_add]
    have hexp : -x ^ 2 / 2 + 3 / 8 * x ^ 2 = -x ^ 2 / (2 * 4) := by ring
    rw [hexp]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']
  have hint : Integrable (fun x : ℝ => Real.exp ((3 / 8 : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine ((integrable_gaussianPDFReal 0 (4 : ℝ≥0)).const_mul 2).congr (Eventually.of_forall fun x => ?_)
    dsimp only; unfold gaussianPDF; rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), mul_comm (Real.exp _), hpdf x]
  refine ⟨hint, ?_⟩
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr : ∀ x : ℝ, (gaussianPDF 0 1 x).toReal • Real.exp ((3 / 8 : ℝ) * x ^ 2) =
      2 * gaussianPDFReal 0 (4 : ℝ≥0) x := fun x => by
    unfold gaussianPDF; rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, hpdf x]
  simp_rw [hcongr]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one (μ := 0) (by norm_num : (4 : ℝ≥0) ≠ 0), mul_one]

/-- **Continuum Gaussian Exponential Bound for All Domino Gradient Jumps:**
for every `h ≥ 1` and `m₀ > 0`,
`∫⁻ exp ((3/8) * ∑_{d : Fin h × Fin (2h)} ξ_d²) ∂torusGFFMeasure (2h) m₀ ≤ 2^(h * 2h)`. -/
theorem torus_domino_jump_gff_le {h : ℕ} (hh : 1 ≤ h) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    let N := 2 * h
    have hN : 1 ≤ N := by omega
    ∫⁻ ω, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : Fin h × Fin N,
      (dominoJumpRep h hh m₀ hm₀ d.1.1 d.2.1 ω) ^ 2)) ∂torusGFFMeasure N hN m₀ hm₀ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (h * N)) := by
  intro N hN
  let m := torusMass N m₀
  have hm : 0 < m := torusMass_pos hN hm₀
  let μ := torusGFFMeasure N hN m₀ hm₀
  let D := Fin h × Fin N
  have hK_bd : ∀ K : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D,
        (wickSmeared m K 1 (dominoDiffInd h d.1.1 d.2.1) ω) ^ 2)) ∂μ ≤
        ENNReal.ofReal ((2 : ℝ) ^ (h * N)) := fun K => by
    let B := box2D K
    let A : Matrix D B ℝ := Matrix.of fun d k =>
      (Real.sqrt (gffEig m k.1))⁻¹ * ∫ x in unitSquare, fourierBasis2D k.1 x * dominoDiffInd h d.1.1 d.2.1 x
    have hxi_lin : ∀ (d : D) (ω : GFFSample),
        wickSmeared m K 1 (dominoDiffInd h d.1.1 d.2.1) ω =
          ∑ k : B, A d k * (Real.sqrt (gffEig m k.1) * ω k.1) := fun d ω => by
      unfold wickSmeared; simp_rw [wickPoly_one, gffCutoff, Finset.sum_mul]
      have hint_k : ∀ k ∈ B, IntegrableOn (fun x => ω k * fourierBasis2D k x * dominoDiffInd h d.1.1 d.2.1 x) unitSquare volume := fun k _ => by
        obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn
          (continuous_const.mul (continuous_fourierBasis2D k) : Continuous fun x => ω k * fourierBasis2D k x).continuousOn
        exact (integrableOn_const (C := max C 0 * (2 * (N : ℝ) ^ 2)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (((continuous_const.mul (continuous_fourierBasis2D k)).measurable).mul (measurable_dominoDiffInd _ _ _)).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))
              (abs_dominoDiffInd_le _ _ _ x) (abs_nonneg _) (le_max_right _ _))
      rw [integral_finsetSum _ hint_k, ← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (fun x => ω k.1 * fourierBasis2D k.1 x * dominoDiffInd h d.1.1 d.2.1 x) =
          fun x => ω k.1 * (fourierBasis2D k.1 x * dominoDiffInd h d.1.1 d.2.1 x) from funext fun _ => by ring,
        integral_const_mul]
      dsimp only [A, Matrix.of_apply]
      have hs : Real.sqrt (gffEig m k.1) ≠ 0 := (Real.sqrt_pos.mpr (gffEig_pos hm k.1)).ne'
      field_simp [hs]
    have hA_op : ∀ z : B → ℝ, ∑ d : D, (A *ᵥ z) d ^ 2 ≤ ∑ k : B, (z k) ^ 2 := fun z => by
      let ω : GFFSample := fun k => if hk : k ∈ B then (Real.sqrt (gffEig m k))⁻¹ * z ⟨k, hk⟩ else 0
      have hsub := sum_dominoJumpCutoff_sq_le hh m K ω
      have hLHS : ∑ d : D, (wickSmeared m K 1 (dominoDiffInd h d.1.1 d.2.1) ω) ^ 2 = ∑ d : D, (A *ᵥ z) d ^ 2 := by
        refine Finset.sum_congr rfl fun d _ => ?_; rw [hxi_lin d ω]; congr 1
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => by
          dsimp only [ω]; rw [dif_pos k.2, ← mul_assoc (Real.sqrt _),
            mul_inv_cancel₀ (Real.sqrt_pos.mpr (gffEig_pos hm k.1)).ne', one_mul]
      have hRHS : ∑ k ∈ B, gffEig m k * (ω k) ^ 2 = ∑ k : B, (z k) ^ 2 := by
        rw [← Finset.sum_attach B]; refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [ω]; rw [dif_pos k.2, mul_pow, inv_pow, Real.sq_sqrt (gffEig_pos hm k.1).le,
          ← mul_assoc, mul_inv_cancel₀ (gffEig_pos hm k.1).ne', one_mul]
      rwa [hLHS, hRHS] at hsub
    let M : Matrix D D ℝ := A * Aᵀ
    have hIM_psd : (1 - M).PosSemidef := by
      have hsymm : (1 - M).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v => ?_
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg, star_trivial]
      have hMv : v ⬝ᵥ (M *ᵥ v) = ∑ k : B, (Aᵀ *ᵥ v) k ^ 2 := by
        dsimp only [M]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [dotProduct, sq]
      rw [hMv]
      have hcs : (∑ k : B, (Aᵀ *ᵥ v) k ^ 2) ^ 2 ≤ (v ⬝ᵥ v) * (∑ d : D, (A *ᵥ (Aᵀ *ᵥ v)) d ^ 2) := by
        have h1 : ∑ k : B, (Aᵀ *ᵥ v) k ^ 2 = ∑ d : D, v d * (A *ᵥ (Aᵀ *ᵥ v)) d := by
          have := hMv; simp only [dotProduct] at this; rw [← this, ← Matrix.mulVec_mulVec]
        have hvv : v ⬝ᵥ v = ∑ d : D, v d ^ 2 := by simp only [dotProduct, sq]
        rw [h1, hvv]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (A *ᵥ (Aᵀ *ᵥ v))
      have h2 : (∑ k : B, (Aᵀ *ᵥ v) k ^ 2) ^ 2 ≤ (v ⬝ᵥ v) * (∑ k : B, (Aᵀ *ᵥ v) k ^ 2) :=
        hcs.trans (mul_le_mul_of_nonneg_left (hA_op (Aᵀ *ᵥ v)) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
      have hnn : 0 ≤ ∑ k : B, (Aᵀ *ᵥ v) k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      by_cases hx : ∑ k : B, (Aᵀ *ᵥ v) k ^ 2 = 0
      · rw [hx]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      · have hpos : 0 < ∑ k : B, (Aᵀ *ᵥ v) k ^ 2 := lt_of_le_of_ne hnn (Ne.symm hx)
        nlinarith
    obtain ⟨R, hR⟩ := psd_exists_sqrt hIM_psd
    let X : GFFSample → D → ℝ := fun ω d => wickSmeared m K 1 (dominoDiffInd h d.1.1 d.2.1) ω
    have hX_meas : Measurable X := measurable_pi_lambda _ fun d => by
      have : (fun ω => X ω d) = fun ω => ∑ k : B, A d k * (Real.sqrt (gffEig m k.1) * ω k.1) :=
        funext fun ω => hxi_lin d ω
      rw [this]; exact Finset.measurable_sum Finset.univ fun k _ =>
        measurable_const.mul (measurable_const.mul (measurable_pi_apply k.1))
    have hlaw : (μ.prod (stdGaussianPi D)).map (fun p : GFFSample × (D → ℝ) => X p.1 + R *ᵥ p.2) =
        stdGaussianPi D := by
      let e : (D → ℝ) ≃ₜ EuclideanSpace ℝ D :=
        { toEquiv := (WithLp.equiv 2 (D → ℝ)).symm
          continuous_toFun := PiLp.continuous_toLp 2 _
          continuous_invFun := PiLp.continuous_ofLp 2 _ }
      let fXR : GFFSample × (D → ℝ) → D → ℝ := fun p => X p.1 + R *ᵥ p.2
      have hfXR_m : Measurable fXR := (hX_meas.comp measurable_fst).add
        (measurable_pi_lambda _ fun d => Finset.measurable_sum Finset.univ fun d' _ =>
          measurable_const.mul ((measurable_pi_apply d').comp measurable_snd))
      have : IsProbabilityMeasure ((μ.prod (stdGaussianPi D)).map (e ∘ fXR)) :=
        Measure.isProbabilityMeasure_map (e.continuous.measurable.comp hfXR_m).aemeasurable
      have : IsProbabilityMeasure ((stdGaussianPi D).map e) :=
        Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
      suffices hE : (μ.prod (stdGaussianPi D)).map (e ∘ fXR) = (stdGaussianPi D).map e by
        have h1 := congrArg (Measure.map e.symm) hE
        rw [Measure.map_map e.symm.continuous.measurable (e.continuous.measurable.comp hfXR_m),
          Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at h1
        simpa [Function.comp_def, fXR] using h1
      refine Measure.ext_of_charFun (funext fun t => ?_)
      rw [charFun_apply, charFun_apply,
        integral_map (e.continuous.measurable.comp hfXR_m).aemeasurable
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ D => Complex.exp ((@inner ℝ _ _ x t : ℝ) * Complex.I)).aestronglyMeasurable,
        integral_map e.continuous.measurable.aemeasurable
          (by fun_prop : Continuous fun x : EuclideanSpace ℝ D => Complex.exp ((@inner ℝ _ _ x t : ℝ) * Complex.I)).aestronglyMeasurable]
      let tv : D → ℝ := fun d => t.ofLp d
      have hinner : ∀ v : D → ℝ, @inner ℝ _ _ (e v) t = ∑ d : D, tv d * v d := fun v => by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ => by simp only [RCLike.inner_apply, conj_trivial]; rfl
      have hsplit : (fun p : GFFSample × (D → ℝ) => Complex.exp ((@inner ℝ _ _ (e (fXR p)) t : ℝ) * Complex.I)) =
          fun p => Complex.exp (((∑ d : D, tv d * X p.1 d : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((∑ d : D, tv d * (R *ᵥ p.2) d : ℝ) : ℂ) * Complex.I) := funext fun p => by
        rw [hinner, ← Complex.exp_add]; congr 1; simp only [fXR, Pi.add_apply, mul_add, Finset.sum_add_distrib]; push_cast; ring
      change ∫ p, Complex.exp ((@inner ℝ _ _ (e (fXR p)) t : ℝ) * Complex.I) ∂(μ.prod (stdGaussianPi D)) = _
      rw [hsplit]
      have hmul_int : ∫ p : GFFSample × (D → ℝ),
          Complex.exp (((∑ d : D, tv d * X p.1 d : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((∑ d : D, tv d * (R *ᵥ p.2) d : ℝ) : ℂ) * Complex.I) ∂(μ.prod (stdGaussianPi D)) =
          (∫ ω, Complex.exp (((∑ d : D, tv d * X ω d : ℝ) : ℂ) * Complex.I) ∂μ) *
          (∫ z, Complex.exp (((∑ d : D, tv d * (R *ᵥ z) d : ℝ) : ℂ) * Complex.I) ∂stdGaussianPi D) :=
        integral_prod_mul (f := fun ω => Complex.exp (((∑ d : D, tv d * X ω d : ℝ) : ℂ) * Complex.I))
          (g := fun z => Complex.exp (((∑ d : D, tv d * (R *ᵥ z) d : ℝ) : ℂ) * Complex.I))
      rw [hmul_int]
      have h1 : ∫ ω, Complex.exp (((∑ d : D, tv d * X ω d : ℝ) : ℂ) * Complex.I) ∂μ =
          Complex.exp (-((tv ⬝ᵥ (M *ᵥ tv) : ℝ) : ℂ) / 2) := by
        let coeff : B → ℝ := fun k => (Aᵀ *ᵥ tv) k * Real.sqrt (gffEig m k.1)
        have hlin : ∀ ω, ∑ d : D, tv d * X ω d = ∑ k : B, coeff k * ω k.1 := fun ω => by
          simp_rw [X, hxi_lin, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [coeff, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by ring
        simp_rw [hlin]
        let F : (B → ℝ) → ℂ := fun z => ∏ k : B, Complex.exp (((coeff k * z k : ℝ) : ℂ) * Complex.I)
        have hrew : (fun ω : GFFSample => Complex.exp (((∑ k : B, coeff k * ω k.1 : ℝ) : ℂ) * Complex.I)) =
            fun ω => F (Finset.restrict B ω) := funext fun ω => by
          dsimp only [F]; rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]; rfl
        rw [hrew, ← integral_map (Finset.measurable_restrict B).aemeasurable (by fun_prop : Continuous F).aestronglyMeasurable]
        have hmap : μ.map (Finset.restrict B) = Measure.pi fun k : B => gaussianReal 0 (gffModeVar m hm k.1) := by
          simpa [μ, torusGFFMeasure, gffMeasure, m] using
            Measure.infinitePi_map_restrict (I := B) (μ := fun k => gaussianReal 0 (gffModeVar m hm k))
        rw [hmap, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
          (f := fun (k : B) (x : ℝ) => Complex.exp (((coeff k * x : ℝ) : ℂ) * Complex.I))]
        have h1k : ∀ k : B, ∫ x : ℝ, Complex.exp (((coeff k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (gffModeVar m hm k.1) =
            Complex.exp (-(((Aᵀ *ᵥ tv) k) ^ 2 : ℝ) / 2) := fun k => by
          have hv : (gffModeVar m hm k.1 : ℝ) = (gffEig m k.1)⁻¹ := rfl
          have hc2 : (coeff k) ^ 2 * (gffEig m k.1)⁻¹ = ((Aᵀ *ᵥ tv) k) ^ 2 := by
            dsimp only [coeff]; rw [mul_pow, Real.sq_sqrt (gffEig_pos hm k.1).le, mul_assoc,
              mul_inv_cancel₀ (gffEig_pos hm k.1).ne', mul_one]
          rw [show (∫ x : ℝ, Complex.exp (((coeff k * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 (gffModeVar m hm k.1)) =
              charFun (gaussianReal 0 (gffModeVar m hm k.1)) (coeff k) from by rw [charFun_apply_real]; congr 1; ext x; congr 1; push_cast; ring,
            charFun_gaussianReal, hv]
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
          rw [show -(((gffEig m k.1)⁻¹ : ℝ) * (coeff k : ℂ) ^ 2 / 2) = -(((coeff k) ^ 2 * (gffEig m k.1)⁻¹ : ℝ) : ℂ) / 2 by push_cast; ring, hc2]
        simp_rw [h1k, ← Complex.exp_sum]; congr 1
        rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
        congr 2; dsimp only [M]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp only [dotProduct, sq]
      have h2 : ∫ z, Complex.exp (((∑ d : D, tv d * (R *ᵥ z) d : ℝ) : ℂ) * Complex.I) ∂stdGaussianPi D =
          Complex.exp (-((tv ⬝ᵥ ((1 - M) *ᵥ tv) : ℝ) : ℂ) / 2) := by
        let b' : D → ℝ := Rᵀ *ᵥ tv
        have hlin : ∀ z : D → ℝ, ∑ d : D, tv d * (R *ᵥ z) d = ∑ d' : D, b' d' * z d' := fun z => by
          simpa [dotProduct, Matrix.mulVec_transpose, b', mul_comm] using Matrix.dotProduct_mulVec tv R z
        simp_rw [hlin]
        have hcf := congrArg (fun ν => charFun ν (1 : ℝ)) (stdGaussianPi_linear_map_eq b')
        have hmb : Measurable (fun z : D → ℝ => ∑ d' : D, b' d' * z d') :=
          Finset.measurable_sum Finset.univ fun d' _ => measurable_const.mul (measurable_pi_apply d')
        rw [charFun_apply_real, charFun_gaussianReal, integral_map hmb.aemeasurable
          (by fun_prop : Continuous fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable] at hcf
        simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, mul_zero] at hcf
        have hnorm : ∑ d' : D, (b' d') ^ 2 = tv ⬝ᵥ ((1 - M) *ᵥ tv) := by
          rw [← hR, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          simp only [dotProduct, b', sq]
        rw [hcf, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), hnorm]
        simp only [zero_mul, zero_sub, mul_one]; congr 1; ring
      have h3 : ∫ z, Complex.exp ((@inner ℝ _ _ (e z) t : ℝ) * Complex.I) ∂stdGaussianPi D =
          Complex.exp (-((tv ⬝ᵥ tv : ℝ) : ℂ) / 2) := by
        simp_rw [hinner]
        have hcf := congrArg (fun ν => charFun ν (1 : ℝ)) (stdGaussianPi_linear_map_eq tv)
        have hmtv : Measurable (fun z : D → ℝ => ∑ d' : D, tv d' * z d') :=
          Finset.measurable_sum Finset.univ fun d' _ => measurable_const.mul (measurable_pi_apply d')
        rw [charFun_apply_real, charFun_gaussianReal, integral_map hmtv.aemeasurable
          (by fun_prop : Continuous fun x : ℝ => Complex.exp (((1 : ℝ) : ℂ) * (x : ℂ) * Complex.I)).aestronglyMeasurable] at hcf
        simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, mul_zero] at hcf
        rw [hcf, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [zero_mul, zero_sub, mul_one]; congr 1; simp only [dotProduct, sq]; ring
      rw [h1, h2, h3, ← Complex.exp_add]; congr 1
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.ofReal_sub]; ring
    have hjensen : ∀ ω : GFFSample,
        ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, (X ω d) ^ 2)) ≤
          ∫⁻ z : D → ℝ, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, (X ω d + (R *ᵥ z) d) ^ 2)) ∂stdGaussianPi D := fun ω => by
      let Y : (D → ℝ) → ℝ := fun z => -((3 / 8 : ℝ) * ∑ d : D, (X ω d + (R *ᵥ z) d) ^ 2)
      have hlin_int : ∀ d : D, Integrable (fun z : D → ℝ => (R *ᵥ z) d) (stdGaussianPi D) ∧
          ∫ z : D → ℝ, (R *ᵥ z) d ∂stdGaussianPi D = 0 ∧
          Integrable (fun z : D → ℝ => ((R *ᵥ z) d) ^ 2) (stdGaussianPi D) := fun d => by
        let a : D → ℝ := fun d' => R d d'
        let L : (D → ℝ) → ℝ := fun z => ∑ d' : D, a d' * z d'
        have heq : (fun z : D → ℝ => (R *ᵥ z) d) = L := funext fun _ => rfl
        have hm' : Measurable L := Finset.measurable_sum Finset.univ fun d' _ => measurable_const.mul (measurable_pi_apply d')
        have hmap : (stdGaussianPi D).map L = gaussianReal 0 (∑ d' : D, (a d') ^ 2).toNNReal := stdGaussianPi_linear_map_eq a
        rw [heq]
        have hi1 : Integrable (id ∘ L) (stdGaussianPi D) :=
          (integrable_map_measure (measurable_id.aestronglyMeasurable) hm'.aemeasurable).mp
            (hmap.symm ▸ (integrable_pow_gaussianReal_all _ 1).congr (Eventually.of_forall fun _ => by simp))
        have hi2 : Integrable ((fun y : ℝ => y ^ 2) ∘ L) (stdGaussianPi D) :=
          (integrable_map_measure ((measurable_id.pow_const 2).aestronglyMeasurable) hm'.aemeasurable).mp
            (hmap.symm ▸ integrable_pow_gaussianReal_all _ 2)
        refine ⟨hi1, ?_, hi2⟩
        have h1 := integral_map (μ := stdGaussianPi D) hm'.aemeasurable measurable_id.aestronglyMeasurable
        rw [hmap] at h1; simpa [integral_id_gaussianReal] using h1.symm
      have hterm_int : ∀ d : D, Integrable (fun z : D → ℝ => (X ω d + (R *ᵥ z) d) ^ 2) (stdGaussianPi D) := fun d => by
        have hrew : (fun z : D → ℝ => (X ω d + (R *ᵥ z) d) ^ 2) =
            fun z => (X ω d) ^ 2 + (2 * X ω d) * (R *ᵥ z) d + ((R *ᵥ z) d) ^ 2 := funext fun _ => by ring
        rw [hrew]; exact ((integrable_const _).add ((hlin_int d).1.const_mul _)).add (hlin_int d).2.2
      have hY_int : Integrable Y (stdGaussianPi D) := ((integrable_finsetSum Finset.univ fun d _ => hterm_int d).const_mul _).neg
      have hY_mean : (3 / 8 : ℝ) * ∑ d : D, (X ω d) ^ 2 ≤ -∫ z, Y z ∂stdGaussianPi D := by
        dsimp only [Y]; rw [integral_neg, neg_neg, integral_const_mul, integral_finsetSum Finset.univ fun d _ => hterm_int d]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by norm_num)
        have hrew : (fun z : D → ℝ => (X ω d + (R *ᵥ z) d) ^ 2) =
            fun z => (X ω d) ^ 2 + (2 * X ω d) * (R *ᵥ z) d + ((R *ᵥ z) d) ^ 2 := funext fun _ => by ring
        rw [hrew]
        have ha1 : Integrable (fun z : D → ℝ => (X ω d) ^ 2 + (2 * X ω d) * (R *ᵥ z) d) (stdGaussianPi D) :=
          (integrable_const _).add ((hlin_int d).1.const_mul _)
        rw [integral_add ha1 (hlin_int d).2.2, integral_add (integrable_const _) ((hlin_int d).1.const_mul _),
          integral_const, integral_const_mul, (hlin_int d).2.1, mul_zero, add_zero, probReal_univ, one_smul]
        have hnn2 : 0 ≤ ∫ z : D → ℝ, ((R *ᵥ z) d) ^ 2 ∂stdGaussianPi D := integral_nonneg fun z => sq_nonneg ((R *ᵥ z) d)
        linarith
      exact (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hY_mean)).trans
        (by simpa only [Y, neg_neg] using lintegral_exp_neg_ge_of_integrable hY_int)
    have hf_m : Measurable (fun v : D → ℝ => ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, (v d) ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun d _ => (measurable_pi_apply d).pow_const 2)))
    have hfXR_m : Measurable (fun p : GFFSample × (D → ℝ) => X p.1 + R *ᵥ p.2) :=
      (hX_meas.comp measurable_fst).add (measurable_pi_lambda _ fun d =>
        Finset.measurable_sum Finset.univ fun d' _ => measurable_const.mul ((measurable_pi_apply d').comp measurable_snd))
    have hprod_eval : ∫⁻ v : D → ℝ, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, (v d) ^ 2)) ∂stdGaussianPi D =
        ENNReal.ofReal ((2 : ℝ) ^ (h * N)) := by
      have hfac : ∀ v : D → ℝ, Real.exp ((3 / 8 : ℝ) * ∑ d : D, (v d) ^ 2) =
          ∏ d : D, Real.exp ((3 / 8 : ℝ) * (v d) ^ 2) := fun v => by rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hfac]
      have hint_pi : Integrable (fun v : D → ℝ => ∏ d : D, Real.exp ((3 / 8 : ℝ) * (v d) ^ 2)) (stdGaussianPi D) := by
        unfold stdGaussianPi; exact Integrable.fintype_prod fun _ => integral_exp_three_eighths_sq_gaussianReal.1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_pi (Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
      congr 1; unfold stdGaussianPi
      rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) (f := fun _ x => Real.exp ((3 / 8 : ℝ) * x ^ 2))]
      simp only [D, integral_exp_three_eighths_sq_gaussianReal.2, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, (X ω d) ^ 2)) ∂μ
        ≤ ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, (X ω d + (R *ᵥ z) d) ^ 2)) ∂stdGaussianPi D ∂μ :=
          lintegral_mono hjensen
      _ = ∫⁻ p, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, ((X p.1 + R *ᵥ p.2) d) ^ 2)) ∂(μ.prod (stdGaussianPi D)) :=
          (lintegral_prod _ (hf_m.comp hfXR_m).aemeasurable).symm
      _ = ∫⁻ v : D → ℝ, ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, (v d) ^ 2)) ∂stdGaussianPi D := by
          conv_rhs => rw [← hlaw]
          exact (lintegral_map hf_m hfXR_m).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ (h * N)) := hprod_eval
  have hsubseq : ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ d : D, ∀ᵐ ω ∂μ,
      Tendsto (fun r => wickSmeared m (ns r) 1 (dominoDiffInd h d.1.1 d.2.1) ω) atTop
        (nhds (dominoJumpRep h hh m₀ hm₀ d.1.1 d.2.1 ω)) := by
    have hex : ∀ S : Finset D, ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ d ∈ S, ∀ᵐ ω ∂μ,
        Tendsto (fun r => wickSmeared m (ns r) 1 (dominoDiffInd h d.1.1 d.2.1) ω) atTop
          (nhds (dominoJumpRep h hh m₀ hm₀ d.1.1 d.2.1 ω)) := fun S => by
      induction S using Finset.induction_on with
      | empty => exact ⟨id, strictMono_id, fun _ h => absurd h (Finset.notMem_empty _)⟩
      | insert a s ha ih =>
        obtain ⟨ns₁, hns₁_m, hns₁_ae⟩ := ih
        have ht := (tendsto_wickSmearedLp m hm le_rfl (measurable_dominoDiffInd h a.1.1 a.2.1)
          (by positivity) (fun y _ => abs_dominoDiffInd_le h a.1.1 a.2.1 y)).comp hns₁_m.tendsto_atTop
        obtain ⟨ns₂, hns₂_m, hns₂_ae⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) ht).exists_seq_tendsto_ae
        refine ⟨ns₁ ∘ ns₂, hns₁_m.comp hns₂_m, fun d hd => ?_⟩
        rcases Finset.mem_insert.mp hd with rfl | hds
        · have hcoe : ∀ r, (wickSmearedLp m hm (ns₁ (ns₂ r)) 1 (measurable_dominoDiffInd h d.1.1 d.2.1)
              (by positivity) (fun y _ => abs_dominoDiffInd_le h d.1.1 d.2.1 y) : GFFSample → ℝ) =ᵐ[μ]
              wickSmeared m (ns₁ (ns₂ r)) 1 (dominoDiffInd h d.1.1 d.2.1) := fun r =>
            (memLp_wickSmeared m hm (ns₁ (ns₂ r)) 1 (measurable_dominoDiffInd h d.1.1 d.2.1)
              (by positivity) (fun y _ => abs_dominoDiffInd_le h d.1.1 d.2.1 y) 2 (by simp)).coeFn_toLp
          filter_upwards [hns₂_ae, wickLimitRep_ae_eq m hm le_rfl (measurable_dominoDiffInd h d.1.1 d.2.1)
            (by positivity) (fun y _ => abs_dominoDiffInd_le h d.1.1 d.2.1 y), ae_all_iff.mpr hcoe] with ω h1 h2 hc
          dsimp only [dominoJumpRep]; rw [h2]; exact h1.congr fun r => hc r
        · exact (hns₁_ae d hds).mono fun ω hω => hω.comp hns₂_m.tendsto_atTop
    obtain ⟨ns, hns_m, hns_ae⟩ := hex Finset.univ
    exact ⟨ns, hns_m, fun d => hns_ae d (Finset.mem_univ d)⟩
  obtain ⟨ns, _, hns_ae⟩ := hsubseq
  have hae_lim : (fun ω => ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D, (dominoJumpRep h hh m₀ hm₀ d.1.1 d.2.1 ω) ^ 2))) =ᵐ[μ]
      fun ω => liminf (fun r => ENNReal.ofReal (Real.exp ((3 / 8 : ℝ) * ∑ d : D,
        (wickSmeared m (ns r) 1 (dominoDiffInd h d.1.1 d.2.1) ω) ^ 2))) atTop := by
    filter_upwards [ae_all_iff.mpr hns_ae] with ω hω
    have hsum : Tendsto (fun r => (3 / 8 : ℝ) * ∑ d : D, (wickSmeared m (ns r) 1 (dominoDiffInd h d.1.1 d.2.1) ω) ^ 2)
        atTop (nhds ((3 / 8 : ℝ) * ∑ d : D, (dominoJumpRep h hh m₀ hm₀ d.1.1 d.2.1 ω) ^ 2)) :=
      (tendsto_finsetSum Finset.univ fun d _ => (hω d).pow 2).const_mul (3 / 8 : ℝ)
    exact (((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp hsum).liminf_eq).symm
  rw [lintegral_congr_ae hae_lim]
  refine (lintegral_liminf_le' fun r => (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun d _ => ?_)))).aemeasurable).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall fun r => hK_bd (ns r)))
  obtain ⟨I, coeffs, _, he⟩ := isModePoly_wickSmeared m (ns r) 1 (measurable_dominoDiffInd h d.1.1 d.2.1)
    (by positivity) (fun y _ => abs_dominoDiffInd_le h d.1.1 d.2.1 y)
  rw [show (fun ω => (wickSmeared m (ns r) 1 (dominoDiffInd h d.1.1 d.2.1) ω) ^ 2) =
      fun ω => (∑ α ∈ I, coeffs α * ∏ k : box2D (ns r), (ω k.1) ^ (α k)) ^ 2 from funext fun ω => by rw [he ω]]
  exact (Finset.measurable_sum I fun β _ =>
    measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))).pow_const 2

end

end SymmetryPhysics.QFT2D.Phi42D
