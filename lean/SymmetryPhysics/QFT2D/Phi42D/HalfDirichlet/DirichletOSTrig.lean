/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletOSBase

/-!
# Continuum Dirichlet GFF Characteristic Functional and Trigonometric OS Positivity

Proves the exact characteristic functional of the continuum 2D massive Dirichlet GFF and
Osterwalder–Schrader reflection positivity on the positive-time trigonometric polynomial algebra:

1. **Characteristic Functional (`integral_cexp_phiDirUnit`):**
   `E[exp (i φ_D(g))] = exp (-E[φ_D(g)²] / 2)` for every `g ∈ L²([0, 1]²)`.
2. **Trigonometric OS Reflection Positivity (`free_dir_gff_os_reflection_positivity_trig`):**
   proves `0 ≤ E[H(dirTimeReflect ω) * H(ω)]` for every `H ∈ IsDirPosTimeTrig m hm` via
   `hasSum_integral_phiDirPos_timeReflect_mul` and `schur_exp_psd`.
3. **Real-Algebra Closure (`isDirPosTimeTrig_const`, `_add`, `_smul`, `_mul`, `_pow`,
   `_eval_poly`, `_sin_smul`).**
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Exact Characteristic Functional of `phiDirUnit` -/

private lemma cexp_mul_I_lipschitz (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnsq : ‖(Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1‖ ^ 2 ≤ |a - b| ^ 2 := by
    rw [show (Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1 =
      ((Real.cos (a - b) - 1 : ℝ) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I by push_cast; ring, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
      mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    have htr : (Real.cos (a - b) - 1) * (Real.cos (a - b) - 1) + Real.sin (a - b) * Real.sin (a - b) = 4 * Real.sin ((a - b) / 2) ^ 2 := by
      have hc := Real.cos_two_mul' ((a - b) / 2); have hs := Real.sin_two_mul ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring] at hc hs; rw [hc, hs]; nlinarith [Real.sin_sq_add_cos_sq ((a - b) / 2)]
    rw [htr]; have hsq := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := (a - b) / 2)) 2
    rw [sq_abs, sq_abs, div_pow] at hsq; rw [sq_abs]; linarith
  nlinarith [norm_nonneg ((Real.cos (a - b) : ℂ) + (Real.sin (a - b) : ℂ) * Complex.I - 1), abs_nonneg (a - b)]

/-- Exact characteristic functional of the continuum Dirichlet GFF:
`E[exp (i φ_D(g))] = exp (-E[φ_D(g)²] / 2)`. -/
theorem integral_cexp_phiDirUnit (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ}
    (hg_m : Measurable g) (hg_i : IntegrableOn g unitSquare volume)
    (hg_s : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    ∫ ω, Complex.exp (Complex.I * (phiDirUnit m hm hg_m hg_i hg_s ω : ℂ)) ∂gffMeasure (2 * m) (by positivity) =
      Complex.exp (-((∫ ω, (phiDirUnit m hm hg_m hg_i hg_s ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) : ℝ) : ℂ) / 2) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  have hcf_K : ∀ K : ℕ, ∫ ω, Complex.exp (Complex.I * (dirWick m K 1 g ω : ℂ)) ∂μ =
      Complex.exp (-((∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ : ℝ) : ℂ) / 2) := fun K => by
    let a : ℤ × ℤ → ℝ := fun k => 2 * ∫ x in unitSquare, sin2D (k.1.toNat, k.2.toNat) x * g x
    have hlin : ∀ ω, dirWick m K 1 g ω = ∑ k ∈ posBox2D K, a k * ω k := fun ω => by
      unfold dirWick phiDir linMode; simp_rw [wickPoly_one, Finset.sum_mul]
      rw [integral_finsetSum (posBox2D K) fun k _ => integrableOn_sin2D_mul hg_m hg_i (k.1.toNat, k.2.toNat) (ω k)]
      exact Finset.sum_congr rfl fun k _ => by
        rw [show (fun x => 2 * sin2D (k.1.toNat, k.2.toNat) x * ω k * g x) =
          fun x => (2 * ω k) * (sin2D (k.1.toNat, k.2.toNat) x * g x) from funext fun _ => by ring,
          integral_const_mul]; dsimp only [a]; ring
    have hvar : ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ = ∑ k ∈ posBox2D K, (a k) ^ 2 * (gffEig (2 * m) k)⁻¹ := by
      simp_rw [hlin, sq, Finset.sum_mul_sum]
      have hint_kl : ∀ k l : ℤ × ℤ, Integrable (fun ω : GFFSample => (a k * ω k) * (a l * ω l)) μ := fun k l =>
        (((memLp_gff_eval (2 * m) h2m k 2 (by simp)).const_mul (a k)).integrable_mul
          ((memLp_gff_eval (2 * m) h2m l 2 (by simp)).const_mul (a l))).congr (Eventually.of_forall fun _ => rfl)
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_kl k l]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_finsetSum _ fun l _ => hint_kl k l]
      have hterm : ∀ l ∈ posBox2D K, ∫ ω, (a k * ω k) * (a l * ω l) ∂μ = if l = k then (a k) ^ 2 * (gffEig (2 * m) k)⁻¹ else 0 := fun l _ => by
        rw [show (fun ω : GFFSample => (a k * ω k) * (a l * ω l)) = fun ω => (a k * a l) * (ω k * ω l) from funext fun _ => by ring, integral_const_mul]
        by_cases hlk : l = k
        · subst hlk; rw [if_pos rfl, show (fun ω : GFFSample => ω l * ω l) = fun ω => (ω l) ^ 2 from funext fun _ => (sq _).symm, integral_gff_eval_sq]; ring
        · rw [if_neg hlk, integral_gff_eval_mul (2 * m) h2m (Ne.symm hlk), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hk, sq]
    have hprod_eq : (fun ω => Complex.exp (Complex.I * (dirWick m K 1 g ω : ℂ))) =
        fun ω => ∏ k : posBox2D K, Complex.exp (Complex.I * ((a k.1 : ℂ) * (ω k.1 : ℂ))) := funext fun ω => by
      rw [hlin, ← Complex.exp_sum, Finset.univ_eq_attach, Finset.sum_attach (posBox2D K) (fun k => Complex.I * ((a k : ℂ) * (ω k : ℂ)))]
      congr 1; push_cast; rw [Finset.mul_sum]
    rw [hprod_eq, ((gff_iIndepFun (2 * m) h2m).precomp Subtype.val_injective).integral_fun_prod_comp
      (f := fun (k : posBox2D K) (x : ℝ) => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ))))
      (fun k => (measurable_pi_apply k.1).aemeasurable) (fun _ => (by fun_prop : Continuous _).aestronglyMeasurable)]
    have h1d : ∀ k : posBox2D K, ∫ ω, Complex.exp (Complex.I * ((a k.1 : ℂ) * (ω k.1 : ℂ))) ∂μ =
        Complex.exp (-(((a k.1) ^ 2 * (gffEig (2 * m) k.1)⁻¹ : ℝ) : ℂ) / 2) := fun k => by
      have hmap := integral_map (μ := μ) (φ := fun ω : GFFSample => ω k.1)
        (measurable_pi_apply k.1).aemeasurable (by fun_prop : Continuous fun x : ℝ => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ)))).aestronglyMeasurable
      rw [gffMeasure_map_eval] at hmap; rw [← hmap]
      have hcf := charFun_gaussianReal (μ := 0) (v := gffModeVar (2 * m) h2m k.1) (a k.1)
      rw [charFun_apply_real] at hcf
      rw [show (fun x : ℝ => Complex.exp (Complex.I * ((a k.1 : ℂ) * (x : ℂ)))) =
        fun x : ℝ => Complex.exp ((a k.1 : ℂ) * (x : ℂ) * Complex.I) from funext fun _ => by congr 1; ring, hcf]
      congr 1; have hv : ((gffModeVar (2 * m) h2m k.1 : ℝ) : ℂ) = (((gffEig (2 * m) k.1)⁻¹ : ℝ) : ℂ) := rfl
      rw [hv]; push_cast; ring
    rw [Finset.prod_congr rfl fun k _ => h1d k, ← Complex.exp_sum, Finset.univ_eq_attach, Finset.sum_attach (posBox2D K)
      (fun k => -(((a k) ^ 2 * (gffEig (2 * m) k)⁻¹ : ℝ) : ℂ) / 2), hvar]
    congr 1; push_cast; rw [← Finset.sum_neg_distrib, ← Finset.sum_div]
  have hlim_rhs : Tendsto (fun K => Complex.exp (-((∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ : ℝ) : ℂ) / 2)) atTop
      (𝓝 (Complex.exp (-((∫ ω, (phiDirUnit m hm hg_m hg_i hg_s ω) ^ 2 ∂μ : ℝ) : ℂ) / 2))) := by
    have hL2 : Tendsto (fun K => ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ) atTop (𝓝 (∫ ω, (phiDirUnit m hm hg_m hg_i hg_s ω) ^ 2 ∂μ)) := by
      have h1 : ∀ K, ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ = ‖dirWickLp m hm K 1 hg_i‖ ^ 2 := fun K => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hg_i 2 (by simp))] with ω hω
        dsimp only [dirWickLp]; rw [hω, RCLike.inner_apply, conj_trivial, sq]
      have h2 : ∫ ω, (phiDirUnit m hm hg_m hg_i hg_s ω) ^ 2 ∂μ = ‖dirWickLimit m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s] with ω hω
        unfold phiDirUnit; rw [hω, RCLike.inner_apply, conj_trivial, sq]
      simp_rw [h1, h2]; exact ((tendsto_dirWickLp m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s).norm).pow 2
    exact Complex.continuous_exp.continuousAt.tendsto.comp ((((Complex.continuous_ofReal.tendsto _).comp hL2).neg).div_const 2)
  have hlim_lhs : Tendsto (fun K => ∫ ω, Complex.exp (Complex.I * (dirWick m K 1 g ω : ℂ)) ∂μ) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * (phiDirUnit m hm hg_m hg_i hg_s ω : ℂ)) ∂μ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp (tendsto_dirWickLp m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s) ε hε
    refine ⟨K₀, fun K hK => ?_⟩; rw [dist_eq_norm]
    have hiK : Integrable (fun ω => Complex.exp (Complex.I * (dirWick m K 1 g ω : ℂ))) μ :=
      (integrable_const (1 : ℝ)).mono' (Complex.continuous_exp.comp_aestronglyMeasurable
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable (memLp_dirWick m hm K 1 hg_i 2 (by simp)).aestronglyMeasurable).const_mul Complex.I))
        (Eventually.of_forall fun ω => by rw [show Complex.I * (dirWick m K 1 g ω : ℂ) = (dirWick m K 1 g ω : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I])
    have hiL : Integrable (fun ω => Complex.exp (Complex.I * (phiDirUnit m hm hg_m hg_i hg_s ω : ℂ))) μ :=
      (integrable_const (1 : ℝ)).mono' (Complex.continuous_exp.comp_aestronglyMeasurable
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable (measurable_dirWickLimitRep _ _ _ _ _ _).aestronglyMeasurable).const_mul Complex.I))
        (Eventually.of_forall fun ω => by rw [show Complex.I * (phiDirUnit m hm hg_m hg_i hg_s ω : ℂ) = (phiDirUnit m hm hg_m hg_i hg_s ω : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I])
    rw [← integral_sub hiK hiL]
    have hL2sub : MemLp (fun ω => |dirWick m K 1 g ω - phiDirUnit m hm hg_m hg_i hg_s ω|) 2 μ :=
      ((memLp_dirWick m hm K 1 hg_i 2 (by simp)).sub ((Lp.memLp _).ae_eq (dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s).symm)).norm
    have hdist_L1 : ∫ ω, |dirWick m K 1 g ω - phiDirUnit m hm hg_m hg_i hg_s ω| ∂μ ≤
        ‖dirWickLp m hm K 1 hg_i - dirWickLimit m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ := by
      let h1L2 : MemLp (fun _ : GFFSample => (1 : ℝ)) 2 μ := memLp_const 1
      have hcs := abs_real_inner_le_norm (hL2sub.toLp _) (h1L2.toLp _)
      have hl : inner ℝ (hL2sub.toLp _) (h1L2.toLp _) = ∫ ω, |dirWick m K 1 g ω - phiDirUnit m hm hg_m hg_i hg_s ω| ∂μ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hL2sub.coeFn_toLp, h1L2.coeFn_toLp] with ω h1 h2; rw [h1, h2, RCLike.inner_apply, conj_trivial, one_mul]
      have hn1 : ‖h1L2.toLp _‖ = 1 := by
        have hsq : ‖h1L2.toLp _‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_congr_ae (h1L2.coeFn_toLp.mono fun ω hω => by rw [hω, RCLike.inner_apply, conj_trivial, mul_one])]; simp
        nlinarith [norm_nonneg (h1L2.toLp _)]
      have hn2 : ‖hL2sub.toLp _‖ = ‖dirWickLp m hm K 1 hg_i - dirWickLimit m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ := by
        have hsq : ‖hL2sub.toLp _‖ ^ 2 = ‖dirWickLp m hm K 1 hg_i - dirWickLimit m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [hL2sub.coeFn_toLp, Lp.coeFn_sub (dirWickLp m hm K 1 hg_i) (dirWickLimit m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s),
            MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hg_i 2 (by simp)), dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s] with ω ha hsub h1 h2
          rw [ha, hsub, Pi.sub_apply]; dsimp only [dirWickLp]; unfold phiDirUnit
          rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← sq, ← sq, sq_abs]
        nlinarith [norm_nonneg (hL2sub.toLp _), norm_nonneg (dirWickLp m hm K 1 hg_i - dirWickLimit m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s)]
      rw [hl, hn1, hn2, mul_one] at hcs; exact (le_abs_self _).trans hcs
    calc ‖∫ ω, (Complex.exp (Complex.I * (dirWick m K 1 g ω : ℂ)) - Complex.exp (Complex.I * (phiDirUnit m hm hg_m hg_i hg_s ω : ℂ))) ∂μ‖
        ≤ ∫ ω, ‖Complex.exp (Complex.I * (dirWick m K 1 g ω : ℂ)) - Complex.exp (Complex.I * (phiDirUnit m hm hg_m hg_i hg_s ω : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |dirWick m K 1 g ω - phiDirUnit m hm hg_m hg_i hg_s ω| ∂μ :=
          integral_mono (hiK.sub hiL).norm (memLp_one_iff_integrable.mp (hL2sub.mono_exponent one_le_two)) fun _ => cexp_mul_I_lipschitz _ _
      _ ≤ ‖dirWickLp m hm K 1 hg_i - dirWickLimit m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ := hdist_L1
      _ < ε := by simpa [dist_eq_norm] using hK₀ K hK
  exact tendsto_nhds_unique (hlim_lhs.congr hcf_K) hlim_rhs

/-! ### 2. Positive-Time Trigonometric Algebra & Free Dirichlet GFF OS Reflection Positivity -/

/-- Positive-time trigonometric polynomials in the continuum Dirichlet GFF `φ_D(f)`. -/
def IsDirPosTimeTrig (m : ℝ) (hm : 0 < m) (H : GFFSample → ℝ) : Prop :=
  Measurable H ∧ (∃ B : ℝ, ∀ ω, |H ω| ≤ B) ∧
  ∃ (r : ℕ) (f : Fin r → DirPosTimeTest) (c : Fin r → ℂ),
    ∀ᵐ ω ∂gffMeasure (2 * m) (by positivity),
      (H ω : ℂ) = ∑ j : Fin r, c j * Complex.exp (Complex.I * (phiDirPos m hm (f j) ω : ℂ))

theorem phiDirUnit_linear_comb_ae (m : ℝ) (hm : 0 < m)
    {g₁ g₂ g : ℝ × ℝ → ℝ} (hm1 : Measurable g₁) (hm2 : Measurable g₂) (hgm : Measurable g)
    (hi1 : IntegrableOn g₁ unitSquare volume) (hi2 : IntegrableOn g₂ unitSquare volume) (hgi : IntegrableOn g unitSquare volume)
    (hs1 : IntegrableOn (fun x => (g₁ x) ^ 2) unitSquare volume) (hs2 : IntegrableOn (fun x => (g₂ x) ^ 2) unitSquare volume)
    (hgs : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume)
    (a b : ℝ) (hg_eq : ∀ x, g x = a * g₁ x + b * g₂ x) :
    (fun ω => a * phiDirUnit m hm hm1 hi1 hs1 ω + b * phiDirUnit m hm hm2 hi2 hs2 ω) =ᵐ[gffMeasure (2 * m) (by positivity)]
      phiDirUnit m hm hgm hgi hgs := by
  have hLp : a • dirWickLimit m hm (by omega : 1 ≤ 1) hm1 hi1 hs1 +
      b • dirWickLimit m hm (by omega : 1 ≤ 1) hm2 hi2 hs2 =
      dirWickLimit m hm (by omega : 1 ≤ 1) hgm hgi hgs := by
    refine tendsto_nhds_unique
      ((((tendsto_dirWickLp m hm (by omega : 1 ≤ 1) hm1 hi1 hs1).const_smul a).add
        ((tendsto_dirWickLp m hm (by omega : 1 ≤ 1) hm2 hi2 hs2).const_smul b)).congr fun K => ?_)
      (tendsto_dirWickLp m hm (by omega : 1 ≤ 1) hgm hgi hgs)
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (a • dirWickLp m hm K 1 hi1) (b • dirWickLp m hm K 1 hi2),
      Lp.coeFn_smul a (dirWickLp m hm K 1 hi1), Lp.coeFn_smul b (dirWickLp m hm K 1 hi2),
      MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hi1 2 (by simp)),
      MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hi2 2 (by simp)),
      MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hgi 2 (by simp))] with ω hadd ha hb h1 h2 hg
    dsimp only [dirWickLp] at hadd ha hb h1 h2 hg ⊢
    rw [hadd, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, hg]
    rw [dirWick_one_eq_sum_nat m K hm1 hi1, dirWick_one_eq_sum_nat m K hm2 hi2, dirWick_one_eq_sum_nat m K hgm hgi,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi_s1 : IntegrableOn (fun x => sin2D k x * g₁ x) unitSquare volume :=
      (hi1.norm.const_mul 2).mono' ((continuous_sin2D k).measurable.mul hm1).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_sin2D_le k x) (abs_nonneg _))
    have hi_s2 : IntegrableOn (fun x => sin2D k x * g₂ x) unitSquare volume :=
      (hi2.norm.const_mul 2).mono' ((continuous_sin2D k).measurable.mul hm2).aestronglyMeasurable
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_sin2D_le k x) (abs_nonneg _))
    have heq : ∫ x in unitSquare, sin2D k x * g x =
        a * (∫ x in unitSquare, sin2D k x * g₁ x) + b * (∫ x in unitSquare, sin2D k x * g₂ x) := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi_s1.const_mul a) (hi_s2.const_mul b)]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; rw [hg_eq x]; ring)
    rw [heq]; ring
  filter_upwards [dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hm1 hi1 hs1,
    dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hm2 hi2 hs2,
    dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hgm hgi hgs,
    Lp.coeFn_add (a • dirWickLimit m hm (by omega : 1 ≤ 1) hm1 hi1 hs1) (b • dirWickLimit m hm (by omega : 1 ≤ 1) hm2 hi2 hs2),
    Lp.coeFn_smul a (dirWickLimit m hm (by omega : 1 ≤ 1) hm1 hi1 hs1),
    Lp.coeFn_smul b (dirWickLimit m hm (by omega : 1 ≤ 1) hm2 hi2 hs2)] with ω h1 h2 hg hadd ha hb
  unfold phiDirUnit; rw [h1, h2, hg, ← hLp, hadd, Pi.add_apply, ha, hb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- **Free Continuum Dirichlet GFF OS Reflection Positivity on Positive-Time Trigonometric Polynomials.** -/
theorem free_dir_gff_os_reflection_positivity_trig (m : ℝ) (hm : 0 < m) {H : GFFSample → ℝ}
    (hH : IsDirPosTimeTrig m hm H) :
    0 ≤ ∫ ω, H (dirTimeReflect ω) * H ω ∂gffMeasure (2 * m) (by positivity) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  obtain ⟨hmH, ⟨B, hB⟩, r, f, c, hrepr⟩ := hH
  have hrepr_tr : ∀ᵐ ω ∂μ, (H (dirTimeReflect ω) : ℂ) =
      ∑ i : Fin r, conj (c i) * Complex.exp (-(Complex.I * (phiDirPos m hm (f i) (dirTimeReflect ω) : ℂ))) := by
    filter_upwards [(measurePreserving_dirTimeReflect m hm).quasiMeasurePreserving.ae hrepr] with ω hω
    have hconj := congrArg conj hω
    simp only [Complex.conj_ofReal, map_sum, map_mul, ← Complex.exp_conj, Complex.conj_I] at hconj
    exact hconj.trans (Finset.sum_congr rfl fun i _ => by congr 2; ring)
  have hprod_ae : ∀ᵐ ω ∂μ, ((H (dirTimeReflect ω) * H ω : ℝ) : ℂ) =
      ∑ i : Fin r, ∑ j : Fin r, conj (c i) * c j *
        Complex.exp (Complex.I * ((phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω) : ℝ) : ℂ)) := by
    filter_upwards [hrepr_tr, hrepr] with ω h1 h2
    rw [Complex.ofReal_mul, h1, h2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hexp : Complex.exp (-(Complex.I * (phiDirPos m hm (f i) (dirTimeReflect ω) : ℂ))) *
        Complex.exp (Complex.I * (phiDirPos m hm (f j) ω : ℂ)) =
        Complex.exp (Complex.I * ((phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc conj (c i) * Complex.exp (-(Complex.I * (phiDirPos m hm (f i) (dirTimeReflect ω) : ℂ))) *
          (c j * Complex.exp (Complex.I * (phiDirPos m hm (f j) ω : ℂ)))
        = conj (c i) * c j * (Complex.exp (-(Complex.I * (phiDirPos m hm (f i) (dirTimeReflect ω) : ℂ))) *
          Complex.exp (Complex.I * (phiDirPos m hm (f j) ω : ℂ))) := by ring
      _ = _ := by rw [hexp]
  have hmp_tr : MeasurePreserving timeReflect (volume.restrict unitSquare) (volume.restrict unitSquare) := by
    have h1 := (Measure.measurePreserving_sub_left volume (1 : ℝ)).restrict_preimage (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    rw [show (fun s : ℝ => 1 - s) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith] at h1
    rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact h1.prod (MeasurePreserving.id _)
  have hcross : ∀ i j : Fin r,
      ∫ ω, Complex.exp (Complex.I * ((phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω) : ℝ) : ℂ)) ∂μ =
      ((Real.exp (-(∫ ω, (phiDirPos m hm (f i) ω) ^ 2 ∂μ) / 2) *
        Real.exp (-(∫ ω, (phiDirPos m hm (f j) ω) ^ 2 ∂μ) / 2) *
        Real.exp (∫ ω, phiDirPos m hm (f i) (dirTimeReflect ω) * phiDirPos m hm (f j) ω ∂μ) : ℝ) : ℂ) := fun i j => by
    let gtr : ℝ × ℝ → ℝ := fun x => (f i).toFun (timeReflect x)
    have hgtr_m : Measurable gtr := (f i).measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
    have hgtr_i : IntegrableOn gtr unitSquare volume :=
      (integrable_map_measure (by rw [hmp_tr.map_eq]; exact (f i).integrable.1) hmp_tr.measurable.aemeasurable).mp
        (by rw [hmp_tr.map_eq]; exact (f i).integrable)
    have hgtr_s : IntegrableOn (fun x => (gtr x) ^ 2) unitSquare volume :=
      (integrable_map_measure (g := fun x => ((f i).toFun x) ^ 2)
        (by rw [hmp_tr.map_eq]; exact (f i).integrable_sq.1) hmp_tr.measurable.aemeasurable).mp
        (by rw [hmp_tr.map_eq]; exact (f i).integrable_sq)
    let hdiff : ℝ × ℝ → ℝ := fun x => (f j).toFun x - gtr x
    have hh_m : Measurable hdiff := (f j).measurable.sub hgtr_m
    have hh_i : IntegrableOn hdiff unitSquare volume := (f j).integrable.sub hgtr_i
    have hh_s : IntegrableOn (fun x => (hdiff x) ^ 2) unitSquare volume :=
      (((f j).integrable_sq.const_mul 2).add (hgtr_s.const_mul 2)).mono' (hh_m.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply, hdiff]
          nlinarith [sq_nonneg ((f j).toFun x + gtr x)])
    have htr_ae : (fun ω => phiDirPos m hm (f i) (dirTimeReflect ω)) =ᵐ[μ] phiDirUnit m hm hgtr_m hgtr_i hgtr_s :=
      dirWickLimitRep_comp_mp m hm (by omega : 1 ≤ 1) dirTimeReflect (measurePreserving_dirTimeReflect m hm)
        (f i).measurable hgtr_m (f i).integrable hgtr_i (f i).integrable_sq hgtr_s
        (fun K ω => dirWick_comp_timeReflect m K 1 (f i).integrable ω)
    have hcomb := phiDirUnit_linear_comb_ae m hm (f j).measurable hgtr_m hh_m (f j).integrable hgtr_i hh_i
      (f j).integrable_sq hgtr_s hh_s 1 (-1) (fun x => by dsimp only [hdiff]; ring)
    have hlin_ae : (fun ω => phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω)) =ᵐ[μ]
        phiDirUnit m hm hh_m hh_i hh_s := by
      filter_upwards [htr_ae, hcomb] with ω h1 h2
      rw [← h2, h1]; unfold phiDirPos; ring
    have hcongr : ∫ ω, Complex.exp (Complex.I * ((phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω) : ℝ) : ℂ)) ∂μ =
        ∫ ω, Complex.exp (Complex.I * (phiDirUnit m hm hh_m hh_i hh_s ω : ℂ)) ∂μ :=
      integral_congr_ae (hlin_ae.mono fun ω hω => by dsimp only at hω ⊢; rw [hω])
    rw [hcongr, integral_cexp_phiDirUnit m hm hh_m hh_i hh_s]
    have hmem_j : MemLp (phiDirPos m hm (f j)) 2 μ := memLp_phiDirUnit_all m hm _ _ _ 2 (by simp)
    have hmem_i : MemLp (fun ω => phiDirPos m hm (f i) (dirTimeReflect ω)) 2 μ :=
      (memLp_phiDirUnit_all m hm _ _ _ 2 (by simp)).comp_measurePreserving (measurePreserving_dirTimeReflect m hm)
    have htr_sq : ∫ ω, (phiDirPos m hm (f i) (dirTimeReflect ω)) ^ 2 ∂μ = ∫ ω, (phiDirPos m hm (f i) ω) ^ 2 ∂μ := by
      have h := integral_map (f := fun ω => (phiDirPos m hm (f i) ω) ^ 2)
        (measurePreserving_dirTimeReflect m hm).measurable.aemeasurable
        (by rw [(measurePreserving_dirTimeReflect m hm).map_eq]
            exact ((memLp_phiDirUnit_all m hm (f i).measurable (f i).integrable (f i).integrable_sq 2 (by simp)).1.pow 2))
      rw [(measurePreserving_dirTimeReflect m hm).map_eq] at h; exact h.symm
    have hsq_eq : ∫ ω, (phiDirUnit m hm hh_m hh_i hh_s ω) ^ 2 ∂μ =
        (∫ ω, (phiDirPos m hm (f j) ω) ^ 2 ∂μ) + (∫ ω, (phiDirPos m hm (f i) ω) ^ 2 ∂μ) -
        2 * ∫ ω, phiDirPos m hm (f i) (dirTimeReflect ω) * phiDirPos m hm (f j) ω ∂μ := by
      have h_i_sq : Integrable (fun ω => (phiDirPos m hm (f i) (dirTimeReflect ω)) ^ 2) μ := hmem_i.integrable_sq
      have h_j_sq : Integrable (fun ω => (phiDirPos m hm (f j) ω) ^ 2) μ := hmem_j.integrable_sq
      have h_ij : Integrable (fun ω => 2 * (phiDirPos m hm (f i) (dirTimeReflect ω) * phiDirPos m hm (f j) ω)) μ :=
        (hmem_i.integrable_mul hmem_j).const_mul 2
      have h_ji : Integrable (fun ω => (phiDirPos m hm (f j) ω) ^ 2 + (phiDirPos m hm (f i) (dirTimeReflect ω)) ^ 2) μ := h_j_sq.add h_i_sq
      rw [integral_congr_ae (hlin_ae.symm.mono fun ω hω => congrArg (· ^ 2) hω),
        show (fun ω => (phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω)) ^ 2) =
          fun ω => ((phiDirPos m hm (f j) ω) ^ 2 + (phiDirPos m hm (f i) (dirTimeReflect ω)) ^ 2) -
            2 * (phiDirPos m hm (f i) (dirTimeReflect ω) * phiDirPos m hm (f j) ω) from funext fun _ => by ring,
        integral_sub h_ji h_ij, integral_add h_j_sq h_i_sq, integral_const_mul, htr_sq]
    rw [hsq_eq, ← Real.exp_add, ← Real.exp_add, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hC : ((∫ ω, H (dirTimeReflect ω) * H ω ∂μ : ℝ) : ℂ) =
      ∑ i : Fin r, ∑ j : Fin r,
        conj (c i * (Real.exp (-(∫ ω, (phiDirPos m hm (f i) ω) ^ 2 ∂μ) / 2) : ℂ)) *
        (c j * (Real.exp (-(∫ ω, (phiDirPos m hm (f j) ω) ^ 2 ∂μ) / 2) : ℂ)) *
        (Real.exp (∑' k₂ : ℕ, (if k₂ = 0 then 0 else dirReflectedFeat m k₂ (f i)) * (if k₂ = 0 then 0 else dirReflectedFeat m k₂ (f j))) : ℂ) := by
    have hH_int : Integrable (fun ω => H (dirTimeReflect ω) * H ω) μ :=
      (integrable_const (max B 0 ^ 2)).mono' ((hmH.comp measurable_dirTimeReflect).mul hmH).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, sq]
          exact mul_le_mul ((hB _).trans (le_max_left _ _)) ((hB _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
    rw [show ((∫ ω, H (dirTimeReflect ω) * H ω ∂μ : ℝ) : ℂ) = ∫ ω, ((H (dirTimeReflect ω) * H ω : ℝ) : ℂ) ∂μ from
      (Complex.ofRealCLM.integral_comp_comm hH_int).symm, integral_congr_ae hprod_ae]
    have hint_ij : ∀ i j : Fin r, Integrable (fun ω => conj (c i) * c j *
        Complex.exp (Complex.I * ((phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω) : ℝ) : ℂ))) μ := fun i j =>
      (integrable_const ‖conj (c i) * c j‖).mono'
        (measurable_const.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          ((measurable_dirWickLimitRep _ _ _ _ _ _).sub ((measurable_dirWickLimitRep _ _ _ _ _ _).comp measurable_dirTimeReflect)))))).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [norm_mul, show Complex.I * ((phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω) : ℝ) : ℂ) =
            ((phiDirPos m hm (f j) ω - phiDirPos m hm (f i) (dirTimeReflect ω) : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfeat_eq : (∑' k₂ : ℕ, (if k₂ = 0 then (0 : ℝ) else dirReflectedFeat m k₂ (f i)) * (if k₂ = 0 then 0 else dirReflectedFeat m k₂ (f j))) =
        ∫ ω, phiDirPos m hm (f i) (dirTimeReflect ω) * phiDirPos m hm (f j) ω ∂μ := by
      rw [← (hasSum_integral_phiDirPos_timeReflect_mul m hm (f i) (f j)).tsum_eq]
      exact tsum_congr fun k₂ => by split_ifs <;> simp
    rw [integral_const_mul, hcross i j, ← hfeat_eq, map_mul, Complex.conj_ofReal]; push_cast; ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre; rw [hre]
  exact schur_exp_psd (u := fun (k₂ : ℕ) (i : Fin r) => if k₂ = 0 then 0 else dirReflectedFeat m k₂ (f i))
    (fun i => summable_dirReflectedFeat_sq m hm (f i))
    (fun i => c i * (Real.exp (-(∫ ω, (phiDirPos m hm (f i) ω) ^ 2 ∂μ) / 2) : ℂ))

/-! ### 3. Real-Algebra Closure of `IsDirPosTimeTrig` -/

private def zeroDirPosTimeTest : DirPosTimeTest :=
  ⟨fun _ => 0, measurable_const, integrableOn_zero, by simp, fun _ _ _ => rfl⟩

private def addDirPosTimeTest (f g : DirPosTimeTest) : DirPosTimeTest where
  toFun := fun x => f.toFun x + g.toFun x
  measurable := f.measurable.add g.measurable
  integrable := f.integrable.add g.integrable
  integrable_sq := ((f.integrable_sq.const_mul 2).add (g.integrable_sq.const_mul 2)).mono'
    ((f.measurable.add g.measurable).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f.toFun x - g.toFun x)])
  support_pos := fun x hx hlt => by simp [f.support_pos x hx hlt, g.support_pos x hx hlt]

private def smulDirPosTimeTest (a : ℝ) (f : DirPosTimeTest) : DirPosTimeTest where
  toFun := fun x => a * f.toFun x
  measurable := measurable_const.mul f.measurable
  integrable := f.integrable.const_mul a
  integrable_sq := (f.integrable_sq.const_mul (a ^ 2)).congr (Eventually.of_forall fun _ => by ring)
  support_pos := fun x hx hlt => by simp [f.support_pos x hx hlt]

private lemma phiDirPos_zero_ae (m : ℝ) (hm : 0 < m) :
    phiDirPos m hm zeroDirPosTimeTest =ᵐ[gffMeasure (2 * m) (by positivity)] fun _ => 0 := by
  have hLp : dirWickLimit m hm (by omega : 1 ≤ 1) zeroDirPosTimeTest.measurable zeroDirPosTimeTest.integrable zeroDirPosTimeTest.integrable_sq = 0 :=
    tendsto_nhds_unique (tendsto_dirWickLp m hm (by omega : 1 ≤ 1) _ _ _) (by
      refine tendsto_const_nhds.congr fun K => (Lp.ext ?_).symm
      filter_upwards [MemLp.coeFn_toLp (memLp_dirWick m hm K 1 zeroDirPosTimeTest.integrable 2 (by simp)),
        Lp.coeFn_zero ℝ 2 (gffMeasure (2 * m) (by positivity))] with ω h1 h2
      dsimp only [dirWickLp] at h1 ⊢; rw [h1, h2]; simp [dirWick, zeroDirPosTimeTest])
  filter_upwards [dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) zeroDirPosTimeTest.measurable zeroDirPosTimeTest.integrable zeroDirPosTimeTest.integrable_sq,
    Lp.coeFn_zero ℝ 2 (gffMeasure (2 * m) (by positivity))] with ω h1 h2
  unfold phiDirPos phiDirUnit; rw [h1, hLp, h2, Pi.zero_apply]

private lemma phiDirPos_add_ae (m : ℝ) (hm : 0 < m) (f g : DirPosTimeTest) :
    (fun ω => phiDirPos m hm f ω + phiDirPos m hm g ω) =ᵐ[gffMeasure (2 * m) (by positivity)]
      phiDirPos m hm (addDirPosTimeTest f g) := by
  have h := phiDirUnit_linear_comb_ae m hm f.measurable g.measurable (addDirPosTimeTest f g).measurable
    f.integrable g.integrable (addDirPosTimeTest f g).integrable
    f.integrable_sq g.integrable_sq (addDirPosTimeTest f g).integrable_sq 1 1 (fun _ => by simp [addDirPosTimeTest])
  exact h.mono fun ω hω => by dsimp only at hω ⊢; rw [one_mul, one_mul] at hω; exact hω

private lemma phiDirPos_smul_ae (m : ℝ) (hm : 0 < m) (a : ℝ) (f : DirPosTimeTest) :
    (fun ω => a * phiDirPos m hm f ω) =ᵐ[gffMeasure (2 * m) (by positivity)]
      phiDirPos m hm (smulDirPosTimeTest a f) := by
  have h := phiDirUnit_linear_comb_ae m hm f.measurable f.measurable (smulDirPosTimeTest a f).measurable
    f.integrable f.integrable (smulDirPosTimeTest a f).integrable
    f.integrable_sq f.integrable_sq (smulDirPosTimeTest a f).integrable_sq a 0 (fun _ => by simp [smulDirPosTimeTest])
  exact h.mono fun ω hω => by dsimp only at hω ⊢; rw [zero_mul, add_zero] at hω; exact hω

theorem isDirPosTimeTrig_const (m : ℝ) (hm : 0 < m) (a : ℝ) : IsDirPosTimeTrig m hm (fun _ => a) :=
  ⟨measurable_const, ⟨|a|, fun _ => le_rfl⟩, 1, fun _ => zeroDirPosTimeTest, fun _ => (a : ℂ),
    (phiDirPos_zero_ae m hm).mono fun _ hω => by simp [hω]⟩

theorem isDirPosTimeTrig_add (m : ℝ) (hm : 0 < m) {H₁ H₂ : GFFSample → ℝ}
    (h₁ : IsDirPosTimeTrig m hm H₁) (h₂ : IsDirPosTimeTrig m hm H₂) :
    IsDirPosTimeTrig m hm (fun ω => H₁ ω + H₂ ω) := by
  obtain ⟨hm1, ⟨B₁, hB1⟩, r₁, f₁, c₁, hr1⟩ := h₁; obtain ⟨hm2, ⟨B₂, hB2⟩, r₂, f₂, c₂, hr2⟩ := h₂
  refine ⟨hm1.add hm2, ⟨B₁ + B₂, fun ω => (abs_add_le _ _).trans (add_le_add (hB1 ω) (hB2 ω))⟩, r₁ + r₂, Fin.addCases f₁ f₂, Fin.addCases c₁ c₂, ?_⟩
  filter_upwards [hr1, hr2] with ω h1 h2; rw [Complex.ofReal_add, h1, h2, Fin.sum_univ_add]; simp [Fin.addCases]

theorem isDirPosTimeTrig_smul (m : ℝ) (hm : 0 < m) (a : ℝ) {H : GFFSample → ℝ} (h : IsDirPosTimeTrig m hm H) :
    IsDirPosTimeTrig m hm (fun ω => a * H ω) := by
  obtain ⟨hm1, ⟨B, hB⟩, r, f, c, hr⟩ := h
  refine ⟨measurable_const.mul hm1, ⟨|a| * B, fun ω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg a)⟩, r, f, fun j => (a : ℂ) * c j, ?_⟩
  filter_upwards [hr] with ω hω; rw [Complex.ofReal_mul, hω, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem isDirPosTimeTrig_mul (m : ℝ) (hm : 0 < m) {H₁ H₂ : GFFSample → ℝ}
    (h₁ : IsDirPosTimeTrig m hm H₁) (h₂ : IsDirPosTimeTrig m hm H₂) :
    IsDirPosTimeTrig m hm (fun ω => H₁ ω * H₂ ω) := by
  obtain ⟨hm1, ⟨B₁, hB1⟩, r₁, f₁, c₁, hr1⟩ := h₁; obtain ⟨hm2, ⟨B₂, hB2⟩, r₂, f₂, c₂, hr2⟩ := h₂
  let e : Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂ := finProdFinEquiv.symm
  have hadd_all : ∀ᵐ ω ∂gffMeasure (2 * m) (by positivity), ∀ p : Fin r₁ × Fin r₂,
      phiDirPos m hm (f₁ p.1) ω + phiDirPos m hm (f₂ p.2) ω = phiDirPos m hm (addDirPosTimeTest (f₁ p.1) (f₂ p.2)) ω :=
    ae_all_iff.mpr fun p => phiDirPos_add_ae m hm (f₁ p.1) (f₂ p.2)
  refine ⟨hm1.mul hm2, ⟨max B₁ 0 * max B₂ 0, fun ω => by rw [abs_mul]; exact mul_le_mul ((hB1 ω).trans (le_max_left _ _)) ((hB2 ω).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩,
    r₁ * r₂, fun k => addDirPosTimeTest (f₁ (e k).1) (f₂ (e k).2), fun k => c₁ (e k).1 * c₂ (e k).2, ?_⟩
  filter_upwards [hr1, hr2, hadd_all] with ω h1 h2 hadd
  rw [Complex.ofReal_mul, h1, h2, Finset.sum_mul_sum, ← Fintype.sum_prod_type', e.sum_comp (fun p : Fin r₁ × Fin r₂ =>
    c₁ p.1 * c₂ p.2 * Complex.exp (Complex.I * (phiDirPos m hm (addDirPosTimeTest (f₁ p.1) (f₂ p.2)) ω : ℂ)))]
  exact Finset.sum_congr rfl fun p _ => by rw [← hadd p, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

theorem isDirPosTimeTrig_pow (m : ℝ) (hm : 0 < m) {H : GFFSample → ℝ} (h : IsDirPosTimeTrig m hm H) (k : ℕ) :
    IsDirPosTimeTrig m hm (fun ω => (H ω) ^ k) := by
  induction k with
  | zero => simpa using isDirPosTimeTrig_const m hm 1
  | succ k ih => simpa [pow_succ] using isDirPosTimeTrig_mul m hm ih h

theorem isDirPosTimeTrig_eval_poly (m : ℝ) (hm : 0 < m) {H : GFFSample → ℝ} (h : IsDirPosTimeTrig m hm H) (P : Polynomial ℝ) :
    IsDirPosTimeTrig m hm (fun ω => P.eval (H ω)) :=
  Polynomial.induction_on' P (fun _ _ hp hq => by simpa [Polynomial.eval_add] using isDirPosTimeTrig_add m hm hp hq)
    (fun n a => by simpa [Polynomial.eval_monomial] using isDirPosTimeTrig_smul m hm a (isDirPosTimeTrig_pow m hm h n))

theorem isDirPosTimeTrig_sin_smul (m : ℝ) (hm : 0 < m) (a : ℝ) (f : DirPosTimeTest) :
    IsDirPosTimeTrig m hm (fun ω => Real.sin (a * phiDirPos m hm f ω)) := by
  refine ⟨Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_dirWickLimitRep _ _ _ _ _ _)),
    ⟨1, fun _ => Real.abs_sin_le_one _⟩, 2, ![smulDirPosTimeTest a f, smulDirPosTimeTest (-a) f], ![(2 * Complex.I)⁻¹, -(2 * Complex.I)⁻¹], ?_⟩
  filter_upwards [phiDirPos_smul_ae m hm a f, phiDirPos_smul_ae m hm (-a) f] with ω h1 h2
  rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [← h1, ← h2, Complex.ofReal_sin, Complex.sin]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [show Complex.I * ((a * phiDirPos m hm f ω : ℝ) : ℂ) = ((a * phiDirPos m hm f ω : ℝ) : ℂ) * Complex.I by ring,
    show Complex.I * ((-a * phiDirPos m hm f ω : ℝ) : ℂ) = -(((a * phiDirPos m hm f ω : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  field_simp [hI]; rw [Complex.I_sq]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
