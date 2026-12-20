/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DOSCovariance

/-!
# Free GFF Osterwalder–Schrader Reflection Positivity & Positive-Time `L²` Closure

Establishes Osterwalder–Schrader reflection positivity for the continuum 2D massive GFF on
`T² = [0, 1]²` and constructs the `L²`-closed positive-time observable algebra `InPosTimeL2Closure`:

1. **Trigonometric OS reflection positivity (`free_gff_os_reflection_positivity_trig`):** proves
   `0 ≤ E[H(Θ ω) * H(ω)]` for every `H` in the positive-time trigonometric algebra `IsPosTimeTrig`,
   together with its real-algebra closure (`const`, `add`, `smul`, `mul`, `pow`, `eval_poly`, `sin`).
2. **Full `L²`-closure OS reflection positivity (`free_gff_os_reflection_positivity`):** extends
   OS reflection positivity to `InPosTimeL2Closure`, proving closure under `L²` approximation,
   linear combinations, bounded products, bounded Lipschitz maps (via Weierstrass approximation),
   and monomials `(phiSmearedPos m hm f)^k` (via hypercontractivity and Dominated Convergence).
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Positive-Time Trigonometric Algebra & Free GFF OS Reflection Positivity -/

/-- Positive-time trigonometric polynomials in the continuum smeared GFF `φ(f)` (`f : PosTimeTest`). -/
def IsPosTimeTrig (m : ℝ) (hm : 0 < m) (H : GFFSample → ℝ) : Prop :=
  Measurable H ∧ (∃ B : ℝ, ∀ ω, |H ω| ≤ B) ∧
  ∃ (r : ℕ) (f : Fin r → PosTimeTest) (c : Fin r → ℂ),
    ∀ᵐ ω ∂gffMeasure m hm,
      (H ω : ℂ) = ∑ j : Fin r, c j * Complex.exp (Complex.I * (phiSmearedPos m hm (f j) ω : ℂ))

private lemma integrableOn_wickPoly1_mul (m : ℝ) (N : ℕ) (ω : GFFSample) {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) {M : ℝ} (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ M) :
    IntegrableOn (fun x => wickPoly 1 (gffVar m N) (gffCutoff N ω x) * g x) unitSquare volume := by
  have hcont : Continuous (fun x => wickPoly 1 (gffVar m N) (gffCutoff N ω x)) :=
    (continuous_wickPoly 1 _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
  refine (integrableOn_const (C := max C 0 * M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
    (hcont.measurable.mul hg_meas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC x hx : |wickPoly 1 _ _| ≤ C).trans (le_max_left _ _))
    (hg_bd x hx) (abs_nonneg _) (le_max_right _ _)

/-- **Free 2D massive GFF OS reflection positivity on positive-time trigonometric polynomials.** -/
theorem free_gff_os_reflection_positivity_trig (m : ℝ) (hm : 0 < m) {H : GFFSample → ℝ}
    (hH : IsPosTimeTrig m hm H) :
    0 ≤ ∫ ω, H (gffTimeReflect ω) * H ω ∂gffMeasure m hm := by
  obtain ⟨_, _, r, f, c, hrepr⟩ := hH
  have hrepr_tr : ∀ᵐ ω ∂gffMeasure m hm,
      (H (gffTimeReflect ω) : ℂ) =
        ∑ i : Fin r, conj (c i) * Complex.exp (-(Complex.I * (phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℂ))) := by
    filter_upwards [(measurePreserving_gffTimeReflect m hm).quasiMeasurePreserving.ae hrepr] with ω hω
    have hconj := congrArg conj hω
    simp only [Complex.conj_ofReal, map_sum, map_mul, ← Complex.exp_conj, Complex.conj_I] at hconj
    exact hconj.trans (Finset.sum_congr rfl fun i _ => by congr 2; ring)
  have hprod_ae : ∀ᵐ ω ∂gffMeasure m hm,
      ((H (gffTimeReflect ω) * H ω : ℝ) : ℂ) =
        ∑ i : Fin r, ∑ j : Fin r, conj (c i) * c j *
          Complex.exp (Complex.I * ((phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℝ) : ℂ)) := by
    filter_upwards [hrepr_tr, hrepr] with ω h1 h2
    rw [Complex.ofReal_mul, h1, h2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hexp : Complex.exp (-(Complex.I * (phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℂ))) *
        Complex.exp (Complex.I * (phiSmearedPos m hm (f j) ω : ℂ)) =
        Complex.exp (Complex.I * ((phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc conj (c i) * Complex.exp (-(Complex.I * (phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℂ))) *
          (c j * Complex.exp (Complex.I * (phiSmearedPos m hm (f j) ω : ℂ)))
        = conj (c i) * c j * (Complex.exp (-(Complex.I * (phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℂ))) *
          Complex.exp (Complex.I * (phiSmearedPos m hm (f j) ω : ℂ))) := by ring
      _ = _ := by rw [hexp]
  have htr_meas : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hcross : ∀ i j : Fin r,
      ∫ ω, Complex.exp (Complex.I * ((phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℝ) : ℂ))
        ∂gffMeasure m hm =
      ((Real.exp (-(∫ ω, (phiSmearedPos m hm (f i) ω) ^ 2 ∂gffMeasure m hm) / 2) *
        Real.exp (-(∫ ω, (phiSmearedPos m hm (f j) ω) ^ 2 ∂gffMeasure m hm) / 2) *
        Real.exp (∫ ω, phiSmearedPos m hm (f i) (gffTimeReflect ω) * phiSmearedPos m hm (f j) ω ∂gffMeasure m hm) : ℝ) : ℂ) := by
    intro i j
    let hfun : ℝ × ℝ → ℝ := fun x => (f j).toFun x - (f i).toFun (timeReflect x)
    have hh_meas : Measurable hfun := (f j).measurable.sub ((f i).measurable.comp htr_meas)
    have hh_bd : ∀ x ∈ unitSquare, |hfun x| ≤ (f j).bound + (f i).bound := fun x hx =>
      (abs_sub _ _).trans (add_le_add ((f j).abs_le x hx) ((f i).abs_le _ (timeReflect_mem_unitSquare.mpr hx)))
    have hM_nn : 0 ≤ (f j).bound + (f i).bound := add_nonneg (f j).bound_nonneg (f i).bound_nonneg
    have hmem_j : MemLp (phiSmearedPos m hm (f j)) 2 (gffMeasure m hm) :=
      (Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm (f j).measurable (f j).bound_nonneg (f j).abs_le).symm
    have hmem_i : MemLp (fun ω => phiSmearedPos m hm (f i) (gffTimeReflect ω)) 2 (gffMeasure m hm) :=
      ((Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm (f i).measurable (f i).bound_nonneg (f i).abs_le).symm).comp_measurePreserving
        (measurePreserving_gffTimeReflect m hm)
    have hlin_ae : (fun ω => phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω)) =ᵐ[gffMeasure m hm]
        phiSmeared m hm hh_meas hM_nn hh_bd := by
      refine phiSmeared_ae_eq_of_L2_limit m hm hh_meas hM_nn hh_bd (hmem_j.sub hmem_i) ?_
      have hws_sub : ∀ N ω, wickSmeared m N 1 hfun ω =
          wickSmeared m N 1 (f j).toFun ω - wickSmeared m N 1 (fun x => (f i).toFun (timeReflect x)) ω := fun N ω => by
        unfold wickSmeared; simp_rw [hfun, mul_sub]
        exact integral_sub (integrableOn_wickPoly1_mul m N ω (f j).measurable (f j).abs_le)
          (integrableOn_wickPoly1_mul m N ω ((f i).measurable.comp htr_meas)
            (fun x hx => (f i).abs_le _ (timeReflect_mem_unitSquare.mpr hx)))
      have ht1 : Tendsto (fun N => ∫ ω, (wickSmeared m N 1 (f j).toFun ω - phiSmearedPos m hm (f j) ω) ^ 2 ∂gffMeasure m hm)
          atTop (nhds 0) := tendsto_wickSmeared_one_L2 m hm (f j).measurable (f j).bound_nonneg (f j).abs_le
      have ht2 : Tendsto (fun N => ∫ ω, (wickSmeared m N 1 (fun x => (f i).toFun (timeReflect x)) ω -
          phiSmearedPos m hm (f i) (gffTimeReflect ω)) ^ 2 ∂gffMeasure m hm) atTop (nhds 0) :=
        (tendsto_wickSmeared_one_L2 m hm (f i).measurable (f i).bound_nonneg (f i).abs_le).congr fun N => by
          change ∫ ω, (wickSmeared m N 1 (f i).toFun ω - phiSmearedPos m hm (f i) ω) ^ 2 ∂gffMeasure m hm = _
          rw [← integral_gffTimeReflect m hm (fun ω => (wickSmeared m N 1 (f i).toFun ω - phiSmearedPos m hm (f i) ω) ^ 2)]
          exact integral_congr_ae (Eventually.of_forall fun ω => by
            dsimp only; rw [wickSmeared_timeReflect m N 1 (f i).measurable (f i).bound_nonneg (f i).abs_le])
      refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun N => ?_) (by simpa using (ht1.add ht2).const_mul 2)
      have hi1 : Integrable (fun ω => (wickSmeared m N 1 (f j).toFun ω - phiSmearedPos m hm (f j) ω) ^ 2) (gffMeasure m hm) :=
        ((memLp_wickSmeared m hm N 1 (f j).measurable (f j).bound_nonneg (f j).abs_le 2 (by simp)).sub hmem_j).integrable_sq
      have hi2 : Integrable (fun ω => (wickSmeared m N 1 (fun x => (f i).toFun (timeReflect x)) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω)) ^ 2) (gffMeasure m hm) :=
        ((memLp_wickSmeared m hm N 1 ((f i).measurable.comp htr_meas) (f i).bound_nonneg
          (fun x hx => (f i).abs_le _ (timeReflect_mem_unitSquare.mpr hx)) 2 (by simp)).sub hmem_i).integrable_sq
      have hi0 : Integrable (fun ω => (wickSmeared m N 1 hfun ω - (phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω))) ^ 2) (gffMeasure m hm) :=
        ((memLp_wickSmeared m hm N 1 hh_meas hM_nn hh_bd 2 (by simp)).sub (hmem_j.sub hmem_i)).integrable_sq
      rw [← integral_add hi1 hi2, ← integral_const_mul]
      refine integral_mono hi0 ((hi1.add hi2).const_mul 2) fun ω => by
        rw [hws_sub N ω]
        nlinarith [sq_nonneg ((wickSmeared m N 1 (f j).toFun ω - phiSmearedPos m hm (f j) ω) +
          (wickSmeared m N 1 (fun x => (f i).toFun (timeReflect x)) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω)))]
    have hcongr : ∫ ω, Complex.exp (Complex.I * ((phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℝ) : ℂ)) ∂gffMeasure m hm =
        ∫ ω, Complex.exp (Complex.I * (phiSmeared m hm hh_meas hM_nn hh_bd ω : ℂ)) ∂gffMeasure m hm :=
      integral_congr_ae (hlin_ae.mono fun ω hω => by dsimp only at hω ⊢; rw [hω])
    rw [hcongr, integral_cexp_phiSmeared m hm hh_meas hM_nn hh_bd]
    have hsq_eq : ∫ ω, (phiSmeared m hm hh_meas hM_nn hh_bd ω) ^ 2 ∂gffMeasure m hm =
        (∫ ω, (phiSmearedPos m hm (f j) ω) ^ 2 ∂gffMeasure m hm) +
        (∫ ω, (phiSmearedPos m hm (f i) ω) ^ 2 ∂gffMeasure m hm) -
        2 * ∫ ω, phiSmearedPos m hm (f i) (gffTimeReflect ω) * phiSmearedPos m hm (f j) ω ∂gffMeasure m hm := by
      have hi_j : Integrable (fun ω => (phiSmearedPos m hm (f j) ω) ^ 2) (gffMeasure m hm) := hmem_j.integrable_sq
      have hi_i : Integrable (fun ω => (phiSmearedPos m hm (f i) (gffTimeReflect ω)) ^ 2) (gffMeasure m hm) := hmem_i.integrable_sq
      have hi_ji : Integrable (fun ω => (phiSmearedPos m hm (f j) ω) ^ 2 + (phiSmearedPos m hm (f i) (gffTimeReflect ω)) ^ 2) (gffMeasure m hm) :=
        hi_j.add hi_i
      have hi_ij : Integrable (fun ω => 2 * (phiSmearedPos m hm (f i) (gffTimeReflect ω) * phiSmearedPos m hm (f j) ω)) (gffMeasure m hm) :=
        (hmem_i.integrable_mul hmem_j).const_mul 2
      have hsq_congr : ∫ ω, (phiSmeared m hm hh_meas hM_nn hh_bd ω) ^ 2 ∂gffMeasure m hm =
          ∫ ω, (phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω)) ^ 2 ∂gffMeasure m hm :=
        integral_congr_ae (hlin_ae.symm.mono fun ω hω => by dsimp only at hω ⊢; rw [hω])
      rw [hsq_congr,
        show (fun ω => (phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω)) ^ 2) =
          fun ω => ((phiSmearedPos m hm (f j) ω) ^ 2 + (phiSmearedPos m hm (f i) (gffTimeReflect ω)) ^ 2) -
            2 * (phiSmearedPos m hm (f i) (gffTimeReflect ω) * phiSmearedPos m hm (f j) ω) from funext fun _ => by ring,
        integral_sub hi_ji hi_ij, integral_add hi_j hi_i, integral_const_mul,
        integral_gffTimeReflect m hm (fun ω => (phiSmearedPos m hm (f i) ω) ^ 2)]
    rw [hsq_eq, ← Real.exp_add, ← Real.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hC : ((∫ ω, H (gffTimeReflect ω) * H ω ∂gffMeasure m hm : ℝ) : ℂ) =
      ∑ i : Fin r, ∑ j : Fin r,
        conj (c i * (Real.exp (-(∫ ω, (phiSmearedPos m hm (f i) ω) ^ 2 ∂gffMeasure m hm) / 2) : ℂ)) *
        (c j * (Real.exp (-(∫ ω, (phiSmearedPos m hm (f j) ω) ^ 2 ∂gffMeasure m hm) / 2) : ℂ)) *
        (Real.exp (∑' p : ℤ × Fin 4, reflectedFeat m p.1 p.2 (f i) * reflectedFeat m p.1 p.2 (f j)) : ℂ) := by
    rw [show ((∫ ω, H (gffTimeReflect ω) * H ω ∂gffMeasure m hm : ℝ) : ℂ) =
        ∫ ω, ((H (gffTimeReflect ω) * H ω : ℝ) : ℂ) ∂gffMeasure m hm from (integral_ofReal (𝕜 := ℂ)).symm,
      integral_congr_ae hprod_ae]
    have hint_ij : ∀ i j : Fin r, Integrable (fun ω => conj (c i) * c j *
        Complex.exp (Complex.I * ((phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℝ) : ℂ)))
        (gffMeasure m hm) := fun i j => by
      refine (integrable_const ‖conj (c i) * c j‖).mono' ?_ (Eventually.of_forall fun ω => by
        rw [norm_mul, show Complex.I * ((phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℝ) : ℂ) =
            ((phiSmearedPos m hm (f j) ω - phiSmearedPos m hm (f i) (gffTimeReflect ω) : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
      exact (measurable_const.mul (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((measurable_phiSmeared m hm (f j).measurable (f j).bound_nonneg (f j).abs_le).sub
           ((measurable_phiSmeared m hm (f i).measurable (f i).bound_nonneg (f i).abs_le).comp measurable_gffTimeReflect)))))).aestronglyMeasurable
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_ij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hcross i j, (hasSum_integral_phiSmearedPos_timeReflect_mul m hm (f i) (f j)).tsum_eq,
      map_mul, Complex.conj_ofReal]; push_cast; ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re] at hre; rw [hre]
  exact schur_exp_psd (u := fun (p : ℤ × Fin 4) (i : Fin r) => reflectedFeat m p.1 p.2 (f i))
    (fun i => summable_reflectedFeat_sq m hm (f i))
    (fun i => c i * (Real.exp (-(∫ ω, (phiSmearedPos m hm (f i) ω) ^ 2 ∂gffMeasure m hm) / 2) : ℂ))

private def zeroPosTimeTest : PosTimeTest := ⟨fun _ => 0, measurable_const, 0, le_rfl, fun _ _ => by simp, fun _ _ _ => rfl⟩
private def addPosTimeTest (f g : PosTimeTest) : PosTimeTest :=
  ⟨fun x => f.toFun x + g.toFun x, f.measurable.add g.measurable, f.bound + g.bound, add_nonneg f.bound_nonneg g.bound_nonneg,
    fun x hx => (abs_add_le _ _).trans (add_le_add (f.abs_le x hx) (g.abs_le x hx)), fun x hx hp => by simp [f.support_pos x hx hp, g.support_pos x hx hp]⟩
private def smulPosTimeTest (a : ℝ) (f : PosTimeTest) : PosTimeTest :=
  ⟨fun x => a * f.toFun x, measurable_const.mul f.measurable, |a| * f.bound, mul_nonneg (abs_nonneg a) f.bound_nonneg,
    fun x hx => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (f.abs_le x hx) (abs_nonneg a), fun x hx hp => by simp [f.support_pos x hx hp]⟩
private lemma phiSmearedPos_zero_ae (m : ℝ) (hm : 0 < m) : phiSmearedPos m hm zeroPosTimeTest =ᵐ[gffMeasure m hm] fun _ => 0 :=
  (phiSmeared_ae_eq_of_L2_limit m hm zeroPosTimeTest.measurable zeroPosTimeTest.bound_nonneg zeroPosTimeTest.abs_le (memLp_const 0)
    (by simp [wickSmeared, zeroPosTimeTest])).symm

private lemma phiSmearedPos_add_ae (m : ℝ) (hm : 0 < m) (f g : PosTimeTest) :
    (fun ω => phiSmearedPos m hm f ω + phiSmearedPos m hm g ω) =ᵐ[gffMeasure m hm]
      phiSmearedPos m hm (addPosTimeTest f g) := by
  have hmf : MemLp (phiSmearedPos m hm f) 2 (gffMeasure m hm) :=
    (Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm f.measurable f.bound_nonneg f.abs_le).symm
  have hmg : MemLp (phiSmearedPos m hm g) 2 (gffMeasure m hm) :=
    (Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm g.measurable g.bound_nonneg g.abs_le).symm
  refine phiSmeared_ae_eq_of_L2_limit m hm (addPosTimeTest f g).measurable (addPosTimeTest f g).bound_nonneg
    (addPosTimeTest f g).abs_le (hmf.add hmg) ?_
  have hws : ∀ N ω, wickSmeared m N 1 (addPosTimeTest f g).toFun ω =
      wickSmeared m N 1 f.toFun ω + wickSmeared m N 1 g.toFun ω := fun N ω => by
    unfold wickSmeared; simp_rw [addPosTimeTest, mul_add]
    exact integral_add (integrableOn_wickPoly1_mul m N ω f.measurable f.abs_le)
      (integrableOn_wickPoly1_mul m N ω g.measurable g.abs_le)
  have htf : Tendsto (fun N => ∫ ω, (wickSmeared m N 1 f.toFun ω - phiSmearedPos m hm f ω) ^ 2 ∂gffMeasure m hm)
      atTop (nhds 0) := tendsto_wickSmeared_one_L2 m hm f.measurable f.bound_nonneg f.abs_le
  have htg : Tendsto (fun N => ∫ ω, (wickSmeared m N 1 g.toFun ω - phiSmearedPos m hm g ω) ^ 2 ∂gffMeasure m hm)
      atTop (nhds 0) := tendsto_wickSmeared_one_L2 m hm g.measurable g.bound_nonneg g.abs_le
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun N => ?_) (by simpa using (htf.add htg).const_mul 2)
  have hi1 : Integrable (fun ω => (wickSmeared m N 1 f.toFun ω - phiSmearedPos m hm f ω) ^ 2) (gffMeasure m hm) :=
    ((memLp_wickSmeared m hm N 1 f.measurable f.bound_nonneg f.abs_le 2 (by simp)).sub hmf).integrable_sq
  have hi2 : Integrable (fun ω => (wickSmeared m N 1 g.toFun ω - phiSmearedPos m hm g ω) ^ 2) (gffMeasure m hm) :=
    ((memLp_wickSmeared m hm N 1 g.measurable g.bound_nonneg g.abs_le 2 (by simp)).sub hmg).integrable_sq
  have hi0 : Integrable (fun ω => (wickSmeared m N 1 (addPosTimeTest f g).toFun ω - (phiSmearedPos m hm f ω + phiSmearedPos m hm g ω)) ^ 2) (gffMeasure m hm) :=
    ((memLp_wickSmeared m hm N 1 (addPosTimeTest f g).measurable (addPosTimeTest f g).bound_nonneg
      (addPosTimeTest f g).abs_le 2 (by simp)).sub (hmf.add hmg)).integrable_sq
  rw [← integral_add hi1 hi2, ← integral_const_mul]
  refine integral_mono hi0 ((hi1.add hi2).const_mul 2) fun ω => by
    rw [hws N ω]
    nlinarith [sq_nonneg ((wickSmeared m N 1 f.toFun ω - phiSmearedPos m hm f ω) -
      (wickSmeared m N 1 g.toFun ω - phiSmearedPos m hm g ω))]

private lemma phiSmearedPos_smul_ae (m : ℝ) (hm : 0 < m) (a : ℝ) (f : PosTimeTest) :
    (fun ω => a * phiSmearedPos m hm f ω) =ᵐ[gffMeasure m hm] phiSmearedPos m hm (smulPosTimeTest a f) := by
  have hmf : MemLp (phiSmearedPos m hm f) 2 (gffMeasure m hm) :=
    (Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm f.measurable f.bound_nonneg f.abs_le).symm
  refine phiSmeared_ae_eq_of_L2_limit m hm (smulPosTimeTest a f).measurable (smulPosTimeTest a f).bound_nonneg
    (smulPosTimeTest a f).abs_le (hmf.const_mul a) ?_
  refine ((tendsto_wickSmeared_one_L2 m hm f.measurable f.bound_nonneg f.abs_le).const_mul (a ^ 2)).congr (fun N => ?_) |>.trans (by simp)
  have hws : ∀ ω, wickSmeared m N 1 (smulPosTimeTest a f).toFun ω = a * wickSmeared m N 1 f.toFun ω := fun ω => by
    unfold wickSmeared smulPosTimeTest; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  simp_rw [hws, show ∀ ω, (a * wickSmeared m N 1 f.toFun ω - a * phiSmearedPos m hm f ω) ^ 2 =
    a ^ 2 * (wickSmeared m N 1 f.toFun ω - phiSmearedPos m hm f ω) ^ 2 from fun _ => by ring, integral_const_mul]; rfl

theorem isPosTimeTrig_const (m : ℝ) (hm : 0 < m) (a : ℝ) : IsPosTimeTrig m hm (fun _ => a) :=
  ⟨measurable_const, ⟨|a|, fun _ => le_rfl⟩, 1, fun _ => zeroPosTimeTest, fun _ => (a : ℂ),
    (phiSmearedPos_zero_ae m hm).mono fun _ hω => by simp [hω]⟩

theorem isPosTimeTrig_add (m : ℝ) (hm : 0 < m) {H₁ H₂ : GFFSample → ℝ} (h₁ : IsPosTimeTrig m hm H₁) (h₂ : IsPosTimeTrig m hm H₂) :
    IsPosTimeTrig m hm (fun ω => H₁ ω + H₂ ω) := by
  obtain ⟨hm1, ⟨B₁, hB1⟩, r₁, f₁, c₁, hr1⟩ := h₁; obtain ⟨hm2, ⟨B₂, hB2⟩, r₂, f₂, c₂, hr2⟩ := h₂
  refine ⟨hm1.add hm2, ⟨B₁ + B₂, fun ω => (abs_add_le _ _).trans (add_le_add (hB1 ω) (hB2 ω))⟩, r₁ + r₂, Fin.addCases f₁ f₂, Fin.addCases c₁ c₂, ?_⟩
  filter_upwards [hr1, hr2] with ω h1 h2; rw [Complex.ofReal_add, h1, h2, Fin.sum_univ_add]; simp [Fin.addCases]

theorem isPosTimeTrig_smul (m : ℝ) (hm : 0 < m) (a : ℝ) {H : GFFSample → ℝ} (h : IsPosTimeTrig m hm H) :
    IsPosTimeTrig m hm (fun ω => a * H ω) := by
  obtain ⟨hm1, ⟨B, hB⟩, r, f, c, hr⟩ := h
  refine ⟨measurable_const.mul hm1, ⟨|a| * B, fun ω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg a)⟩, r, f, fun j => (a : ℂ) * c j, ?_⟩
  filter_upwards [hr] with ω hω; rw [Complex.ofReal_mul, hω, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem isPosTimeTrig_mul (m : ℝ) (hm : 0 < m) {H₁ H₂ : GFFSample → ℝ} (h₁ : IsPosTimeTrig m hm H₁) (h₂ : IsPosTimeTrig m hm H₂) :
    IsPosTimeTrig m hm (fun ω => H₁ ω * H₂ ω) := by
  obtain ⟨hm1, ⟨B₁, hB1⟩, r₁, f₁, c₁, hr1⟩ := h₁; obtain ⟨hm2, ⟨B₂, hB2⟩, r₂, f₂, c₂, hr2⟩ := h₂
  let e : Fin (r₁ * r₂) ≃ Fin r₁ × Fin r₂ := finProdFinEquiv.symm
  have hadd_all : ∀ᵐ ω ∂gffMeasure m hm, ∀ p : Fin r₁ × Fin r₂, phiSmearedPos m hm (f₁ p.1) ω + phiSmearedPos m hm (f₂ p.2) ω =
      phiSmearedPos m hm (addPosTimeTest (f₁ p.1) (f₂ p.2)) ω := ae_all_iff.mpr fun p => phiSmearedPos_add_ae m hm (f₁ p.1) (f₂ p.2)
  refine ⟨hm1.mul hm2, ⟨max B₁ 0 * max B₂ 0, fun ω => by rw [abs_mul]; exact mul_le_mul ((hB1 ω).trans (le_max_left _ _)) ((hB2 ω).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)⟩,
    r₁ * r₂, fun k => addPosTimeTest (f₁ (e k).1) (f₂ (e k).2), fun k => c₁ (e k).1 * c₂ (e k).2, ?_⟩
  filter_upwards [hr1, hr2, hadd_all] with ω h1 h2 hadd
  rw [Complex.ofReal_mul, h1, h2, Finset.sum_mul_sum, ← Fintype.sum_prod_type', e.sum_comp (fun p : Fin r₁ × Fin r₂ =>
    c₁ p.1 * c₂ p.2 * Complex.exp (Complex.I * (phiSmearedPos m hm (addPosTimeTest (f₁ p.1) (f₂ p.2)) ω : ℂ)))]
  exact Finset.sum_congr rfl fun p _ => by rw [← hadd p, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

theorem isPosTimeTrig_pow (m : ℝ) (hm : 0 < m) {H : GFFSample → ℝ} (h : IsPosTimeTrig m hm H) (k : ℕ) :
    IsPosTimeTrig m hm (fun ω => (H ω) ^ k) := by
  induction k with
  | zero => simpa using isPosTimeTrig_const m hm 1
  | succ k ih => simpa [pow_succ] using isPosTimeTrig_mul m hm ih h

theorem isPosTimeTrig_eval_poly (m : ℝ) (hm : 0 < m) {H : GFFSample → ℝ} (h : IsPosTimeTrig m hm H) (P : Polynomial ℝ) :
    IsPosTimeTrig m hm (fun ω => P.eval (H ω)) :=
  Polynomial.induction_on' P (fun _ _ hp hq => by simpa [Polynomial.eval_add] using isPosTimeTrig_add m hm hp hq)
    (fun n a => by simpa [Polynomial.eval_monomial] using isPosTimeTrig_smul m hm a (isPosTimeTrig_pow m hm h n))

theorem isPosTimeTrig_sin_smul (m : ℝ) (hm : 0 < m) (a : ℝ) (f : PosTimeTest) :
    IsPosTimeTrig m hm (fun ω => Real.sin (a * phiSmearedPos m hm f ω)) := by
  refine ⟨Real.continuous_sin.measurable.comp (measurable_const.mul (measurable_phiSmeared m hm f.measurable f.bound_nonneg f.abs_le)),
    ⟨1, fun _ => Real.abs_sin_le_one _⟩, 2, ![smulPosTimeTest a f, smulPosTimeTest (-a) f], ![(2 * Complex.I)⁻¹, -(2 * Complex.I)⁻¹], ?_⟩
  filter_upwards [phiSmearedPos_smul_ae m hm a f, phiSmearedPos_smul_ae m hm (-a) f] with ω h1 h2
  rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [← h1, ← h2, Complex.ofReal_sin, Complex.sin]
  have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [show Complex.I * ((a * phiSmearedPos m hm f ω : ℝ) : ℂ) = ((a * phiSmearedPos m hm f ω : ℝ) : ℂ) * Complex.I by ring,
    show Complex.I * ((-a * phiSmearedPos m hm f ω : ℝ) : ℂ) = -(((a * phiSmearedPos m hm f ω : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  field_simp [hI]; rw [Complex.I_sq]; ring

/-! ### 2. `L²`-Closure `InPosTimeL2Closure` and Free GFF OS Reflection Positivity -/

/-- The `L²(gffMeasure m hm)` closure of positive-time trigonometric polynomials. -/
def InPosTimeL2Closure (m : ℝ) (hm : 0 < m) (G : GFFSample → ℝ) : Prop :=
  MemLp G 2 (gffMeasure m hm) ∧
  ∀ ε : ℝ, 0 < ε → ∃ H : GFFSample → ℝ, IsPosTimeTrig m hm H ∧
    ∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure m hm < ε ^ 2

theorem inPosTimeL2Closure_of_trig (m : ℝ) (hm : 0 < m) {H : GFFSample → ℝ} (hH : IsPosTimeTrig m hm H) :
    InPosTimeL2Closure m hm H := by
  have ⟨hmH, ⟨B, hB⟩, _⟩ := hH
  refine ⟨MemLp.of_bound hmH.aestronglyMeasurable B (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hB ω),
    fun ε hε => ⟨H, hH, by simpa using sq_pos_of_pos hε⟩⟩

theorem inPosTimeL2Closure_of_approx (m : ℝ) (hm : 0 < m) {G : GFFSample → ℝ}
    (hG : MemLp G 2 (gffMeasure m hm))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ F : GFFSample → ℝ, InPosTimeL2Closure m hm F ∧
      ∫ ω, (G ω - F ω) ^ 2 ∂gffMeasure m hm < ε ^ 2) :
    InPosTimeL2Closure m hm G := by
  refine ⟨hG, fun ε hε => ?_⟩
  obtain ⟨F, ⟨hF_mem, hF_ap⟩, hGF⟩ := happrox (ε / 2) (half_pos hε)
  obtain ⟨H, hH_trig, hFH⟩ := hF_ap (ε / 2) (half_pos hε)
  refine ⟨H, hH_trig, ?_⟩
  have hH_mem : MemLp H 2 (gffMeasure m hm) := (inPosTimeL2Closure_of_trig m hm hH_trig).1
  have hi1 : Integrable (fun ω => (G ω - F ω) ^ 2) (gffMeasure m hm) := (hG.sub hF_mem).integrable_sq
  have hi2 : Integrable (fun ω => (F ω - H ω) ^ 2) (gffMeasure m hm) := (hF_mem.sub hH_mem).integrable_sq
  have hi0 : Integrable (fun ω => (G ω - H ω) ^ 2) (gffMeasure m hm) := (hG.sub hH_mem).integrable_sq
  have hle : ∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure m hm ≤
      2 * (∫ ω, (G ω - F ω) ^ 2 ∂gffMeasure m hm + ∫ ω, (F ω - H ω) ^ 2 ∂gffMeasure m hm) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    exact integral_mono hi0 ((hi1.add hi2).const_mul 2) fun ω => by
      nlinarith [sq_nonneg ((G ω - F ω) - (F ω - H ω))]
  nlinarith

/-- **Free 2D massive GFF Osterwalder–Schrader reflection positivity on `InPosTimeL2Closure`:**
`0 ≤ E[G(Θ ω) * G(ω)]`. -/
theorem free_gff_os_reflection_positivity (m : ℝ) (hm : 0 < m) {G : GFFSample → ℝ}
    (hG : InPosTimeL2Closure m hm G) :
    0 ≤ ∫ ω, G (gffTimeReflect ω) * G ω ∂gffMeasure m hm := by
  obtain ⟨hG_mem, hG_ap⟩ := hG
  have hG_tr : MemLp (fun ω => G (gffTimeReflect ω)) 2 (gffMeasure m hm) :=
    hG_mem.comp_measurePreserving (measurePreserving_gffTimeReflect m hm)
  by_contra hneg; push Not at hneg
  set I := ∫ ω, G (gffTimeReflect ω) * G ω ∂gffMeasure m hm
  set N := Real.sqrt (∫ ω, (G ω) ^ 2 ∂gffMeasure m hm)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  set δ := min 1 ((-I) / (4 * (N + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  obtain ⟨H, hH_trig, hGH⟩ := hG_ap δ hδ
  have hH_mem : MemLp H 2 (gffMeasure m hm) := (inPosTimeL2Closure_of_trig m hm hH_trig).1
  have hH_tr : MemLp (fun ω => H (gffTimeReflect ω)) 2 (gffMeasure m hm) := hH_mem.comp_measurePreserving (measurePreserving_gffTimeReflect m hm)
  have hnorm : ∀ {X : GFFSample → ℝ} (hX : MemLp X 2 (gffMeasure m hm)), ‖hX.toLp X‖ = Real.sqrt (∫ ω, (X ω) ^ 2 ∂gffMeasure m hm) := fun hX => by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1; exact integral_congr_ae (hX.coeFn_toLp.mono fun ω hx => by dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])
  have hcs : ∀ {A B : GFFSample → ℝ}, MemLp A 2 (gffMeasure m hm) → MemLp B 2 (gffMeasure m hm) →
      |∫ ω, A ω * B ω ∂gffMeasure m hm| ≤ Real.sqrt (∫ ω, (A ω) ^ 2 ∂gffMeasure m hm) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂gffMeasure m hm) := fun {A B} hA hB => by
    have h := abs_real_inner_le_norm (hA.toLp A) (hB.toLp B)
    have hAB : inner ℝ (hA.toLp A) (hB.toLp B) = ∫ ω, A ω * B ω ∂gffMeasure m hm := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with ω ha hb; rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
    rwa [hAB, hnorm hA, hnorm hB] at h
  have hdiff : ∫ ω, H (gffTimeReflect ω) * H ω ∂gffMeasure m hm - I =
      ∫ ω, (H (gffTimeReflect ω) - G (gffTimeReflect ω)) * H ω ∂gffMeasure m hm + ∫ ω, G (gffTimeReflect ω) * (H ω - G ω) ∂gffMeasure m hm := by
    have h1 : Integrable (fun ω => H (gffTimeReflect ω) * H ω) (gffMeasure m hm) := hH_tr.integrable_mul hH_mem
    have h2 : Integrable (fun ω => G (gffTimeReflect ω) * G ω) (gffMeasure m hm) := hG_tr.integrable_mul hG_mem
    have h3 : Integrable (fun ω => (H (gffTimeReflect ω) - G (gffTimeReflect ω)) * H ω) (gffMeasure m hm) := (hH_tr.sub hG_tr).integrable_mul hH_mem
    have h4 : Integrable (fun ω => G (gffTimeReflect ω) * (H ω - G ω)) (gffMeasure m hm) := hG_tr.integrable_mul (hH_mem.sub hG_mem)
    rw [show I = ∫ ω, G (gffTimeReflect ω) * G ω ∂gffMeasure m hm from rfl, ← integral_sub h1 h2, ← integral_add h3 h4]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have htr_sq : ∫ ω, (H (gffTimeReflect ω) - G (gffTimeReflect ω)) ^ 2 ∂gffMeasure m hm = ∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure m hm := by
    rw [integral_gffTimeReflect m hm (fun ω => (H ω - G ω) ^ 2)]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have htr_G : ∫ ω, (G (gffTimeReflect ω)) ^ 2 ∂gffMeasure m hm = ∫ ω, (G ω) ^ 2 ∂gffMeasure m hm := integral_gffTimeReflect m hm (fun ω => (G ω) ^ 2)
  have hHG_mem : MemLp (fun ω => H ω - G ω) 2 (gffMeasure m hm) := hH_mem.sub hG_mem
  have hd_lt : Real.sqrt (∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure m hm) ≤ δ := (Real.sqrt_le_sqrt hGH.le).trans_eq (Real.sqrt_sq hδ.le)
  have hH_bd : Real.sqrt (∫ ω, (H ω) ^ 2 ∂gffMeasure m hm) ≤ N + δ := by
    have htri := norm_add_le (hG_mem.toLp G) (hHG_mem.toLp (fun ω => H ω - G ω))
    have hsum : hG_mem.toLp G + hHG_mem.toLp (fun ω => H ω - G ω) = hH_mem.toLp H := by
      ext1; filter_upwards [Lp.coeFn_add (hG_mem.toLp G) (hHG_mem.toLp _), hG_mem.coeFn_toLp, hHG_mem.coeFn_toLp, hH_mem.coeFn_toLp] with ω ha h1 h2 h3
      rw [ha, Pi.add_apply, h1, h2, h3]; ring
    rw [hsum, hnorm hH_mem, hnorm hG_mem, hnorm hHG_mem, show (fun ω => (H ω - G ω) ^ 2) = fun ω => (G ω - H ω) ^ 2 from funext fun _ => by ring] at htri
    linarith
  have hb1 : |∫ ω, (H (gffTimeReflect ω) - G (gffTimeReflect ω)) * H ω ∂gffMeasure m hm| ≤ δ * (N + δ) := by
    have h1 := hcs (hH_tr.sub hG_tr) hH_mem; dsimp only [Pi.sub_apply] at h1; rw [htr_sq] at h1
    exact h1.trans (mul_le_mul hd_lt hH_bd (Real.sqrt_nonneg _) hδ.le)
  have hb2 : |∫ ω, G (gffTimeReflect ω) * (H ω - G ω) ∂gffMeasure m hm| ≤ N * δ := by
    have h1 := hcs hG_tr hHG_mem; rw [htr_G, show (fun ω => (H ω - G ω) ^ 2) = fun ω => (G ω - H ω) ^ 2 from funext fun _ => by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hd_lt hN)
  have hpos_H := free_gff_os_reflection_positivity_trig m hm hH_trig
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (4 * (N + 1)) ≤ -I := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hbound : ∫ ω, H (gffTimeReflect ω) * H ω ∂gffMeasure m hm - I ≤ δ * (2 * N + δ) := by
    rw [hdiff]; linarith [le_abs_self (∫ ω, (H (gffTimeReflect ω) - G (gffTimeReflect ω)) * H ω ∂gffMeasure m hm),
      le_abs_self (∫ ω, G (gffTimeReflect ω) * (H ω - G ω) ∂gffMeasure m hm)]
  nlinarith

theorem inPosTimeL2Closure_add (m : ℝ) (hm : 0 < m) {G₁ G₂ : GFFSample → ℝ}
    (h₁ : InPosTimeL2Closure m hm G₁) (h₂ : InPosTimeL2Closure m hm G₂) :
    InPosTimeL2Closure m hm (fun ω => G₁ ω + G₂ ω) := by
  refine ⟨h₁.1.add h₂.1, fun ε hε => ?_⟩
  obtain ⟨H₁, hT1, hE1⟩ := h₁.2 (ε / 2) (half_pos hε)
  obtain ⟨H₂, hT2, hE2⟩ := h₂.2 (ε / 2) (half_pos hε)
  refine ⟨fun ω => H₁ ω + H₂ ω, isPosTimeTrig_add m hm hT1 hT2, ?_⟩
  have hi1 : Integrable (fun ω => (G₁ ω - H₁ ω) ^ 2) (gffMeasure m hm) := (h₁.1.sub (inPosTimeL2Closure_of_trig m hm hT1).1).integrable_sq
  have hi2 : Integrable (fun ω => (G₂ ω - H₂ ω) ^ 2) (gffMeasure m hm) := (h₂.1.sub (inPosTimeL2Closure_of_trig m hm hT2).1).integrable_sq
  have hi0 : Integrable (fun ω => (G₁ ω + G₂ ω - (H₁ ω + H₂ ω)) ^ 2) (gffMeasure m hm) :=
    ((h₁.1.add h₂.1).sub ((inPosTimeL2Closure_of_trig m hm hT1).1.add (inPosTimeL2Closure_of_trig m hm hT2).1)).integrable_sq
  have hle : ∫ ω, (G₁ ω + G₂ ω - (H₁ ω + H₂ ω)) ^ 2 ∂gffMeasure m hm ≤
      2 * (∫ ω, (G₁ ω - H₁ ω) ^ 2 ∂gffMeasure m hm + ∫ ω, (G₂ ω - H₂ ω) ^ 2 ∂gffMeasure m hm) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    exact integral_mono hi0 ((hi1.add hi2).const_mul 2) fun ω => by
      nlinarith [sq_nonneg ((G₁ ω - H₁ ω) - (G₂ ω - H₂ ω))]
  nlinarith

theorem inPosTimeL2Closure_smul (m : ℝ) (hm : 0 < m) (a : ℝ) {G : GFFSample → ℝ}
    (h : InPosTimeL2Closure m hm G) : InPosTimeL2Closure m hm (fun ω => a * G ω) := by
  refine ⟨h.1.const_mul a, fun ε hε => ?_⟩
  obtain ⟨H, hT, hE⟩ := h.2 (ε / (|a| + 1)) (div_pos hε (by positivity))
  refine ⟨fun ω => a * H ω, isPosTimeTrig_smul m hm a hT, ?_⟩
  rw [show (fun ω => (a * G ω - a * H ω) ^ 2) = fun ω => a ^ 2 * (G ω - H ω) ^ 2 from funext fun _ => by ring,
    integral_const_mul]
  have h1 : a ^ 2 ≤ (|a| + 1) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  calc a ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure m hm
      ≤ (|a| + 1) ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure m hm :=
        mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ => sq_nonneg _)
    _ < (|a| + 1) ^ 2 * (ε / (|a| + 1)) ^ 2 := mul_lt_mul_of_pos_left hE (by positivity)
    _ = ε ^ 2 := by rw [div_pow]; field_simp [(by positivity : |a| + 1 ≠ 0)]

theorem inPosTimeL2Closure_mul_bdd (m : ℝ) (hm : 0 < m) {G₁ G₂ : GFFSample → ℝ}
    (h₁ : InPosTimeL2Closure m hm G₁) (h₂ : InPosTimeL2Closure m hm G₂)
    {B₂ : ℝ} (hB2 : ∀ ω, |G₂ ω| ≤ B₂) :
    InPosTimeL2Closure m hm (fun ω => G₁ ω * G₂ ω) := by
  have hB2_nn : 0 ≤ B₂ := (abs_nonneg (G₂ (fun _ => 0))).trans (hB2 _)
  have hmem_prod : MemLp (fun ω => G₁ ω * G₂ ω) 2 (gffMeasure m hm) :=
    (h₁.1.norm.const_mul B₂).mono' (h₁.1.aestronglyMeasurable.mul h₂.1.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, abs_mul]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB2 ω) (abs_nonneg _))
  refine inPosTimeL2Closure_of_approx m hm hmem_prod fun ε hε => ?_
  obtain ⟨H₁, hT1, hE1⟩ := h₁.2 (ε / (B₂ + 1)) (div_pos hε (by linarith))
  have ⟨_, ⟨B₁, hB1⟩, _⟩ := hT1
  have hB1_nn : 0 ≤ B₁ := (abs_nonneg (H₁ (fun _ => 0))).trans (hB1 _)
  have hH1_mem := (inPosTimeL2Closure_of_trig m hm hT1).1
  have hH1G2_mem : MemLp (fun ω => H₁ ω * G₂ ω) 2 (gffMeasure m hm) :=
    (h₂.1.norm.const_mul B₁).mono' (hH1_mem.aestronglyMeasurable.mul h₂.1.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by
        simp only [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hB1 ω) (abs_nonneg _))
  have hH1G2 : InPosTimeL2Closure m hm (fun ω => H₁ ω * G₂ ω) := by
    refine ⟨hH1G2_mem, fun δ hδ => ?_⟩
    obtain ⟨H₂, hT2, hE2⟩ := h₂.2 (δ / (B₁ + 1)) (div_pos hδ (by linarith))
    refine ⟨fun ω => H₁ ω * H₂ ω, isPosTimeTrig_mul m hm hT1 hT2, ?_⟩
    have hH2_mem := (inPosTimeL2Closure_of_trig m hm hT2).1
    have hprod2 := (inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_mul m hm hT1 hT2)).1
    have hi_sub : Integrable (fun ω => (H₁ ω * G₂ ω - H₁ ω * H₂ ω) ^ 2) (gffMeasure m hm) := (hH1G2_mem.sub hprod2).integrable_sq
    have hi_g : Integrable (fun ω => (G₂ ω - H₂ ω) ^ 2) (gffMeasure m hm) := (h₂.1.sub hH2_mem).integrable_sq
    have hle : ∫ ω, (H₁ ω * G₂ ω - H₁ ω * H₂ ω) ^ 2 ∂gffMeasure m hm ≤
        (B₁ + 1) ^ 2 * ∫ ω, (G₂ ω - H₂ ω) ^ 2 ∂gffMeasure m hm := by
      rw [← integral_const_mul]
      refine integral_mono hi_sub (hi_g.const_mul _) fun ω => by
        rw [show (H₁ ω * G₂ ω - H₁ ω * H₂ ω) ^ 2 = (H₁ ω) ^ 2 * (G₂ ω - H₂ ω) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hB1 ω).trans (by linarith)) 2) (sq_nonneg _)
    calc _ ≤ (B₁ + 1) ^ 2 * ∫ ω, (G₂ ω - H₂ ω) ^ 2 ∂gffMeasure m hm := hle
      _ < (B₁ + 1) ^ 2 * (δ / (B₁ + 1)) ^ 2 := mul_lt_mul_of_pos_left hE2 (by positivity)
      _ = δ ^ 2 := by rw [div_pow]; field_simp [(by positivity : B₁ + 1 ≠ 0)]
  refine ⟨fun ω => H₁ ω * G₂ ω, hH1G2, ?_⟩
  have hi_sub : Integrable (fun ω => (G₁ ω * G₂ ω - H₁ ω * G₂ ω) ^ 2) (gffMeasure m hm) := (hmem_prod.sub hH1G2_mem).integrable_sq
  have hi_g : Integrable (fun ω => (G₁ ω - H₁ ω) ^ 2) (gffMeasure m hm) := (h₁.1.sub hH1_mem).integrable_sq
  have hle : ∫ ω, (G₁ ω * G₂ ω - H₁ ω * G₂ ω) ^ 2 ∂gffMeasure m hm ≤
      (B₂ + 1) ^ 2 * ∫ ω, (G₁ ω - H₁ ω) ^ 2 ∂gffMeasure m hm := by
    rw [← integral_const_mul]
    refine integral_mono hi_sub (hi_g.const_mul _) fun ω => by
      rw [show (G₁ ω * G₂ ω - H₁ ω * G₂ ω) ^ 2 = (G₂ ω) ^ 2 * (G₁ ω - H₁ ω) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hB2 ω).trans (by linarith)) 2) (sq_nonneg _)
  calc _ ≤ (B₂ + 1) ^ 2 * ∫ ω, (G₁ ω - H₁ ω) ^ 2 ∂gffMeasure m hm := hle
    _ < (B₂ + 1) ^ 2 * (ε / (B₂ + 1)) ^ 2 := mul_lt_mul_of_pos_left hE1 (by positivity)
    _ = ε ^ 2 := by rw [div_pow]; field_simp [(by positivity : B₂ + 1 ≠ 0)]

/-- Composition with any bounded globally Lipschitz function preserves `InPosTimeL2Closure`
(via Weierstrass polynomial approximation on `[-B, B]`). -/
theorem inPosTimeL2Closure_comp_lipschitz_bdd (m : ℝ) (hm : 0 < m) {G : GFFSample → ℝ}
    (hG : InPosTimeL2Closure m hm G) {ψ : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ L * |x - y|) (hbdd : ∀ x, |ψ x| ≤ M) :
    InPosTimeL2Closure m hm (fun ω => ψ (G ω)) := by
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x =>
    Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => by
      rw [Real.dist_eq] at hy ⊢
      exact (hlip y x).trans_lt (by
        calc L * |y - x| ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
          _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)])⟩
  have hmem : MemLp (fun ω => ψ (G ω)) 2 (gffMeasure m hm) :=
    MemLp.of_bound (hψ_cont.comp_aestronglyMeasurable hG.1.aestronglyMeasurable) M
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hbdd (G ω))
  refine ⟨hmem, fun ε hε => ?_⟩
  obtain ⟨H, hT, hGH⟩ := hG.2 (ε / (2 * (L + 1))) (div_pos hε (by linarith))
  have ⟨_, ⟨B, hB⟩, _⟩ := hT
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-B) B ψ hψ_cont.continuousOn (ε / 4) (by linarith)
  refine ⟨fun ω => P.eval (H ω), isPosTimeTrig_eval_poly m hm hT P, ?_⟩
  have hH_mem := (inPosTimeL2Closure_of_trig m hm hT).1
  have hψH_mem : MemLp (fun ω => ψ (H ω)) 2 (gffMeasure m hm) :=
    MemLp.of_bound (hψ_cont.comp_aestronglyMeasurable hH_mem.aestronglyMeasurable) M
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hbdd (H ω))
  have hPH_mem := (inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_eval_poly m hm hT P)).1
  have hi1 : Integrable (fun ω => (ψ (G ω) - ψ (H ω)) ^ 2) (gffMeasure m hm) := (hmem.sub hψH_mem).integrable_sq
  have hi2 : Integrable (fun ω => (ψ (H ω) - P.eval (H ω)) ^ 2) (gffMeasure m hm) := (hψH_mem.sub hPH_mem).integrable_sq
  have hi0 : Integrable (fun ω => (ψ (G ω) - P.eval (H ω)) ^ 2) (gffMeasure m hm) := (hmem.sub hPH_mem).integrable_sq
  have h1 : ∫ ω, (ψ (G ω) - ψ (H ω)) ^ 2 ∂gffMeasure m hm ≤
      (L + 1) ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure m hm := by
    rw [← integral_const_mul]
    exact integral_mono hi1 ((hG.1.sub hH_mem).integrable_sq.const_mul _) fun ω => by
      have hab := (hlip (G ω) (H ω)).trans (mul_le_mul_of_nonneg_right (by linarith : L ≤ L + 1) (abs_nonneg _))
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have h2 : ∫ ω, (ψ (H ω) - P.eval (H ω)) ^ 2 ∂gffMeasure m hm ≤ (ε / 4) ^ 2 := by
    calc ∫ ω, (ψ (H ω) - P.eval (H ω)) ^ 2 ∂gffMeasure m hm
        ≤ ∫ _ω, (ε / 4) ^ 2 ∂gffMeasure m hm := integral_mono hi2 (integrable_const _) fun ω => by
            have hp := hP (H ω) (abs_le.mp (hB ω))
            rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hp.le 2
      _ = (ε / 4) ^ 2 := by simp
  have htot : ∫ ω, (ψ (G ω) - P.eval (H ω)) ^ 2 ∂gffMeasure m hm ≤
      2 * (∫ ω, (ψ (G ω) - ψ (H ω)) ^ 2 ∂gffMeasure m hm + ∫ ω, (ψ (H ω) - P.eval (H ω)) ^ 2 ∂gffMeasure m hm) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    exact integral_mono hi0 ((hi1.add hi2).const_mul 2) fun ω => by
      nlinarith [sq_nonneg ((ψ (G ω) - ψ (H ω)) - (ψ (H ω) - P.eval (H ω)))]
  have h1_lt : (L + 1) ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure m hm < (ε / 2) ^ 2 := by
    calc _ < (L + 1) ^ 2 * (ε / (2 * (L + 1))) ^ 2 := mul_lt_mul_of_pos_left hGH (by positivity)
      _ = (ε / 2) ^ 2 := by rw [div_pow, div_pow, mul_pow]; field_simp [(by positivity : L + 1 ≠ 0)]
  nlinarith [sq_pos_of_pos hε]

/-- Every monomial power `(phiSmearedPos m hm f ω)^k` lies in `InPosTimeL2Closure` (approximated by
`((n + 1) * sin (φ(f) / (n + 1)))^k` via hypercontractivity + Dominated Convergence). -/
theorem inPosTimeL2Closure_phiSmearedPos_pow (m : ℝ) (hm : 0 < m) (f : PosTimeTest) (k : ℕ) :
    InPosTimeL2Closure m hm (fun ω => (phiSmearedPos m hm f ω) ^ k) := by
  have hL2 : Tendsto (fun N : ℕ => ∫ ω, (wickSmeared m N 1 f.toFun ω - phiSmearedPos m hm f ω) ^ 2 ∂gffMeasure m hm)
      atTop (nhds 0) := tendsto_wickSmeared_one_L2 m hm f.measurable f.bound_nonneg f.abs_le
  have hφ_mem : MemLp (phiSmearedPos m hm f) 2 (gffMeasure m hm) :=
    (Lp.memLp _).ae_eq (phiSmeared_ae_eq m hm f.measurable f.bound_nonneg f.abs_le).symm
  have hφ_int_2k : Integrable (fun ω => (phiSmearedPos m hm f ω) ^ (2 * k)) (gffMeasure m hm) := by
    cases k with
    | zero => simp
    | succ r =>
      exact (gff_hypercontractivity_of_tendsto_L2 m hm 1 (r + 1) (by omega)
        (F_seq := fun N => wickSmeared m N 1 f.toFun) (F := phiSmearedPos m hm f)
        (fun N => ⟨box2D N, isModePoly_wickSmeared m N 1 f.measurable f.bound_nonneg f.abs_le⟩)
        hφ_mem.aestronglyMeasurable hφ_mem
        (fun N => memLp_wickSmeared m hm N 1 f.measurable f.bound_nonneg f.abs_le 2 (by simp)) hL2).1
  have hpow_mem : MemLp (fun ω => (phiSmearedPos m hm f ω) ^ k) 2 (gffMeasure m hm) := by
    have hm_pow : AEStronglyMeasurable (fun ω => (phiSmearedPos m hm f ω) ^ k) (gffMeasure m hm) :=
      ((measurable_phiSmeared m hm f.measurable f.bound_nonneg f.abs_le).pow_const k).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm_pow]
    exact hφ_int_2k.congr (Eventually.of_forall fun ω => by dsimp only; rw [← pow_mul, mul_comm])
  refine ⟨hpow_mem, fun ε hε => ?_⟩
  let hseq : ℕ → GFFSample → ℝ := fun n ω =>
    (((n : ℝ) + 1) * Real.sin ((((n : ℝ) + 1)⁻¹) * phiSmearedPos m hm f ω)) ^ k
  have htrig : ∀ n : ℕ, IsPosTimeTrig m hm (hseq n) := fun n =>
    isPosTimeTrig_pow m hm (isPosTimeTrig_smul m hm ((n : ℝ) + 1) (isPosTimeTrig_sin_smul m hm (((n : ℝ) + 1)⁻¹) f)) k
  have hpt : ∀ ω, Tendsto (fun n : ℕ => ((phiSmearedPos m hm f ω) ^ k - hseq n ω) ^ 2) atTop (nhds 0) := fun ω => by
    have hsin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.sin ((((n : ℝ) + 1)⁻¹) * phiSmearedPos m hm f ω))
        atTop (nhds (phiSmearedPos m hm f ω)) := by
      set x := phiSmearedPos m hm f ω
      by_cases hx : x = 0
      · simp [hx]
      · have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
        have harg : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * x) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const x,
            Eventually.of_forall fun n => mul_ne_zero (inv_ne_zero (by positivity)) hx⟩
        have hcomp := (hd.comp harg).mul_const x
        simp only [Real.cos_zero, one_mul] at hcomp
        refine hcomp.congr fun n => ?_
        simp only [Function.comp_apply, zero_add, Real.sin_zero, sub_zero, smul_eq_mul]
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hn, hx]
    have hsub := (tendsto_const_nhds (x := (phiSmearedPos m hm f ω) ^ k)).sub (hsin.pow k)
    simpa [sub_self, hseq] using hsub.pow 2
  have hdom : Tendsto (fun n : ℕ => ∫ ω, ((phiSmearedPos m hm f ω) ^ k - hseq n ω) ^ 2 ∂gffMeasure m hm) atTop (nhds 0) := by
    have hlim := tendsto_integral_of_dominated_convergence (fun ω => 4 * (phiSmearedPos m hm f ω) ^ (2 * k))
      (fun n => ((hpow_mem.aestronglyMeasurable.sub (inPosTimeL2Closure_of_trig m hm (htrig n)).1.aestronglyMeasurable).pow 2))
      (hφ_int_2k.const_mul 4) (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsin_le : |((n : ℝ) + 1) * Real.sin ((((n : ℝ) + 1)⁻¹) * phiSmearedPos m hm f ω)| ≤ |phiSmearedPos m hm f ω| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          calc ((n : ℝ) + 1) * |Real.sin ((((n : ℝ) + 1)⁻¹) * phiSmearedPos m hm f ω)|
              ≤ ((n : ℝ) + 1) * |(((n : ℝ) + 1)⁻¹) * phiSmearedPos m hm f ω| :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := _)) (by positivity)
            _ = |phiSmearedPos m hm f ω| := by
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹), ← mul_assoc,
                  mul_inv_cancel₀ (by positivity), one_mul]
        have hh_le : |hseq n ω| ≤ |phiSmearedPos m hm f ω| ^ k := by
          dsimp only [hseq]; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le k
        have hdiff : |(phiSmearedPos m hm f ω) ^ k - hseq n ω| ≤ 2 * |phiSmearedPos m hm f ω| ^ k := by
          calc _ ≤ |(phiSmearedPos m hm f ω) ^ k| + |hseq n ω| := abs_sub _ _
            _ ≤ |phiSmearedPos m hm f ω| ^ k + |phiSmearedPos m hm f ω| ^ k := by rw [abs_pow]; linarith
            _ = 2 * |phiSmearedPos m hm f ω| ^ k := by ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rw [sq_abs, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul] at hsq
        norm_num at hsq; exact hsq) (Eventually.of_forall hpt)
    simpa using hlim
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hdom (ε ^ 2) (sq_pos_of_pos hε)
  have hlt := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
  exact ⟨hseq n, htrig n, hlt⟩

end

end EverythingIsALie.Bridge.Phi42D
