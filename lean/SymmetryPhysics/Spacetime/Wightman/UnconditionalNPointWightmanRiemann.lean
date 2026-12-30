/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanModulate

/-!
# Tempered Schwartz–Fourier Pairing via Uniform Riemann Sums

Proves `integral_schwartz_mul_apply_modulateSchwartz`: for any continuous linear functional
`T_hat : SchwartzConfig m →L[ℂ] ℂ` and any fixed `A, φ : SchwartzConfig m`,
`∫ x, φ x * T_hat (modulateSchwartz A x) = T_hat (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal Classical

noncomputable section

/-- Derivative estimate for the uniform Riemann-sum remainder of `nPointMinkFourierPos m φ`
on `gridBox m M` with mesh `1 / N`. -/
private lemma riemann_remainder_deriv_bound {m M N Nmax : ℕ} (hN : 1 ≤ N)
    (φ : SchwartzConfig m) {Kφ' δ_φ : ℝ} (hKφ'_nn : 0 ≤ Kφ') (hδ_φ_nn : 0 ≤ δ_φ)
    (hKφ' : ∀ x ∈ gridCBox m M, ‖φ x‖ ≤ Kφ')
    (hφ_uc : ∀ α : Fin (m * 4) → Fin (2 * M * N), ∀ x ∈ gridCell m M N α,
      ‖φ x - φ (gridCorner m M N α)‖ ≤ δ_φ) :
    let w : ℝ := (1 / (N : ℝ)) ^ (m * 4)
    let volM : ℝ := (2 * (M : ℝ)) ^ (m * 4)
    let R_M : ℝ := 4 * (m : ℝ) * (M : ℝ) + 1
    let R_fun : (Fin m → Momentum) → ℂ := fun p =>
      nPointMinkFourierPos m φ p -
        ∑ α : Fin (m * 4) → Fin (2 * M * N),
          (w : ℂ) * φ (gridCorner m M N α) * Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p)
    ∀ (r : ℕ), r ≤ Nmax → ∀ (p : Fin m → Momentum),
      ‖iteratedFDeriv ℝ r R_fun p‖ ≤
        ((∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) + volM * δ_φ * R_M ^ r +
          volM * Kφ' * ((R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (4 * (m : ℝ) + 1)) * (1 / (N : ℝ))) *
        (1 + ‖p‖) := by
  intro w volM R_M R_fun
  have hφ_pow_int (r : ℕ) : Integrable (fun x : Fin m → Momentum => ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) volume :=
    ((schwartz_config_integrable_pow_mul φ r).const_mul ((4 * (m : ℝ)) ^ r)).congr (ae_of_all _ fun x => by rw [mul_pow]; ring)
  have hcard_vol : ((Finset.univ : Finset (Fin (m * 4) → Fin (2 * M * N))).card : ℝ) * w = volM :=
    card_grid_mul_cellVol m M N hN
  let tail_fun : (Fin m → Momentum) → ℂ := fun p => ∫ x in (gridBox m M)ᶜ, φ x * Complex.exp (phaseCLM (ofRealConfig x) p)
  let err1 (α : Fin (m * 4) → Fin (2 * M * N)) : (Fin m → Momentum) → ℂ :=
    fun p => ∫ x in gridCell m M N α, (φ x - φ (gridCorner m M N α)) * Complex.exp (phaseCLM (ofRealConfig x) p)
  let err2 (α : Fin (m * 4) → Fin (2 * M * N)) : (Fin m → Momentum) → ℂ := fun p =>
    φ (gridCorner m M N α) * ((∫ x in gridCell m M N α, (1 : ℂ) * Complex.exp (phaseCLM (ofRealConfig x) p)) -
      (w : ℂ) * Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p))
  have hR_split : R_fun = fun p => (tail_fun p + ∑ α, err1 α p) + ∑ α, err2 α p := by
    funext p; dsimp only [R_fun, tail_fun, err1, err2, nPointMinkFourierPos]
    have hphase (x : Fin m → Momentum) :
        Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ)) = Complex.exp (phaseCLM (ofRealConfig x) p) := by
      rw [phaseCLM_apply]; congr 2; refine Finset.sum_congr rfl fun k _ => ?_
      simp [minkowskiBilinC, minkowskiBilin, minkDot, ofRealConfig, ofRealVec]
    simp_rw [hphase]
    have hce : Continuous fun x : Fin m → Momentum => Complex.exp (phaseCLM (ofRealConfig x) p) :=
      Complex.continuous_exp.comp ((ContinuousLinearMap.apply ℝ ℂ p).continuous.comp (continuous_phaseCLM_ofRealConfig m))
    have hInt_all : Integrable (fun x => φ x * Complex.exp (phaseCLM (ofRealConfig x) p)) volume :=
      (schwartz_config_integrable φ).norm.mono' (φ.continuous.mul hce).aestronglyMeasurable
        (ae_of_all _ fun x => by rw [norm_mul, norm_cexp_realPhase, mul_one])
    have hbox_sum : (∫ x in gridBox m M, φ x * Complex.exp (phaseCLM (ofRealConfig x) p)) =
        ∑ α, ∫ x in gridCell m M N α, φ x * Complex.exp (phaseCLM (ofRealConfig x) p) := by
      rw [← iUnion_gridCell m M N hN]
      exact MeasureTheory.integral_biUnion_finset _ (fun α _ => measurableSet_gridCell m M N α)
        (pairwiseDisjoint_gridCell m M N hN) (fun _ _ => hInt_all.integrableOn)
    rw [← MeasureTheory.integral_add_compl (measurableSet_gridBox m M) hInt_all, hbox_sum,
      add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm, add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ => ?_
    have hfin_vol : volume (gridCell m M N α) ≠ ⊤ := by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne
    have hInt1 : IntegrableOn (fun x => Complex.exp (phaseCLM (ofRealConfig x) p)) (gridCell m M N α) volume :=
      (integrableOn_const (C := (1 : ℝ)) hfin_vol).mono' hce.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [norm_cexp_realPhase])
    rw [mul_sub, ← MeasureTheory.integral_const_mul]; simp only [one_mul]
    have hadd_int : (∫ x in gridCell m M N α, (φ x - φ (gridCorner m M N α)) * Complex.exp (phaseCLM (ofRealConfig x) p)) +
        (∫ x in gridCell m M N α, φ (gridCorner m M N α) * Complex.exp (phaseCLM (ofRealConfig x) p)) =
        ∫ x in gridCell m M N α, φ x * Complex.exp (phaseCLM (ofRealConfig x) p) := by
      rw [← MeasureTheory.integral_add
        ((hInt_all.integrableOn.sub (hInt1.const_mul _)).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; ring))
        (hInt1.const_mul _)]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [← hadd_int]; ring
  have hnx_M (α) {x : Fin m → Momentum} (hx : x ∈ gridCell m M N α) : ‖x‖ ≤ (M : ℝ) := by
    rw [← (flatRealLIE m).norm_map]; refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_le]; exact gridCell_subset_gridCBox hN α hx i trivial
  have htail_d (r : ℕ) := iteratedFDeriv_integral_cexp_phase (S := (gridBox m M)ᶜ) φ.continuous.aestronglyMeasurable r
    (fun k _ => (hφ_pow_int k).integrableOn)
  have herr1_d (α) (r : ℕ) := iteratedFDeriv_integral_cexp_phase (S := gridCell m M N α)
    (g := fun x => φ x - φ (gridCorner m M N α))
    (φ.continuous.sub continuous_const).aestronglyMeasurable r fun k _ =>
      (integrableOn_const (C := δ_φ * R_M ^ k) (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne)).mono'
        ((φ.continuous.sub continuous_const).norm.mul ((continuous_const.mul continuous_norm).pow k)).aestronglyMeasurable
        (ae_restrict_of_forall_mem (measurableSet_gridCell m M N α) fun x hx => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (hφ_uc α x hx)
            (pow_le_pow_left₀ (by positivity) (by dsimp only [R_M]; nlinarith [hnx_M α hx]) k) (by positivity) hδ_φ_nn)
  have herr2_d (α) (r : ℕ) := iteratedFDeriv_integral_cexp_phase (S := gridCell m M N α)
    continuous_const.aestronglyMeasurable r fun k _ =>
      (integrableOn_const (C := R_M ^ k) (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne)).mono'
        (continuous_const.norm.mul ((continuous_const.mul continuous_norm).pow k)).aestronglyMeasurable
        (ae_restrict_of_forall_mem (measurableSet_gridCell m M N α) fun x hx => by
          rw [Real.norm_of_nonneg (by positivity), norm_one, one_mul]
          exact pow_le_pow_left₀ (by positivity) (by dsimp only [R_M]; nlinarith [hnx_M α hx]) k)
  intro r _ p
  have hcd_e2_all (α) : ContDiff ℝ (r : ℕ∞) (err2 α) := contDiff_const.mul
    ((herr2_d α r).1.sub (contDiff_const.mul
      ((contDiff_cexp_real.comp (phaseCLM (ofRealConfig (gridCorner m M N α))).contDiff).of_le (WithTop.coe_le_coe.mpr le_top))))
  have hcd_s1 : ContDiffAt ℝ r (fun q => ∑ α, err1 α q) p := ContDiffAt.sum fun α _ => (herr1_d α r).1.contDiffAt
  have hcd_s2 : ContDiffAt ℝ r (fun q => ∑ α, err2 α q) p := ContDiffAt.sum fun α _ => (hcd_e2_all α).contDiffAt
  have hsum_e1 : iteratedFDeriv ℝ r (fun q => ∑ α, err1 α q) p = ∑ α, iteratedFDeriv ℝ r (err1 α) p := by
    simpa [err1, Finset.sum_apply] using congr_fun (iteratedFDeriv_sum (u := Finset.univ) (fun α _ => (herr1_d α r).1)) p
  have hsum_e2 : iteratedFDeriv ℝ r (fun q => ∑ α, err2 α q) p = ∑ α, iteratedFDeriv ℝ r (err2 α) p := by
    simpa [Finset.sum_apply] using congr_fun (iteratedFDeriv_sum (u := Finset.univ) (fun α _ => hcd_e2_all α)) p
  rw [hR_split,
    show (fun q => (tail_fun q + ∑ α, err1 α q) + ∑ α, err2 α q) =
      (fun q => tail_fun q + ∑ α, err1 α q) + (fun q => ∑ α, err2 α q) from rfl,
    iteratedFDeriv_add_apply ((htail_d r).1.contDiffAt.add hcd_s1) hcd_s2,
    show (fun q => tail_fun q + ∑ α, err1 α q) = tail_fun + (fun q => ∑ α, err1 α q) from rfl,
    iteratedFDeriv_add_apply (htail_d r).1.contDiffAt hcd_s1, hsum_e1, hsum_e2]
  have hbt : ‖iteratedFDeriv ℝ r tail_fun p‖ ≤ ∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r := by
    rw [((htail_d r).2 p).2]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on ((htail_d r).2 p).1.norm (hφ_pow_int r).integrableOn
        (measurableSet_gridBox m M).compl fun x _ => ?_)
    rw [norm_smul, norm_mul, norm_cexp_realPhase, mul_one]
    exact mul_le_mul_of_nonneg_left ((norm_prodCLM_le r _).trans
      (pow_le_pow_left₀ (norm_nonneg _) (norm_phaseCLM_ofRealConfig_le x) r)) (norm_nonneg _)
  have hb1 : ‖∑ α, iteratedFDeriv ℝ r (err1 α) p‖ ≤ volM * δ_φ * R_M ^ r := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun α _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, hcard_vol]))
    rw [((herr1_d α r).2 p).2]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.setIntegral_mono_on ((herr1_d α r).2 p).1.norm
        (integrableOn_const (C := δ_φ * R_M ^ r) (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne))
        (measurableSet_gridCell m M N α) fun x hx => ?_).trans_eq
        (by rw [MeasureTheory.setIntegral_const, volume_real_gridCell, smul_eq_mul]))
    rw [norm_smul, norm_mul, norm_cexp_realPhase, mul_one]
    exact mul_le_mul (hφ_uc α x hx) ((norm_prodCLM_le r _).trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_phaseCLM_ofRealConfig_le x).trans (by dsimp only [R_M]; nlinarith [hnx_M α hx])) r))
      (norm_nonneg _) hδ_φ_nn
  have hb2 : ‖∑ α, iteratedFDeriv ℝ r (err2 α) p‖ ≤
      volM * Kφ' * ((R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (4 * (m : ℝ) + 1)) * (1 / (N : ℝ)) * (1 + ‖p‖) := by
    have hterm_e2 (α : Fin (m * 4) → Fin (2 * M * N)) :
        ‖iteratedFDeriv ℝ r (err2 α) p‖ ≤
          w * Kφ' * ((R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (4 * (m : ℝ) + 1)) * (1 / (N : ℝ)) * (1 + ‖p‖) := by
      have hfd_e2 : iteratedFDeriv ℝ r (err2 α) p = φ (gridCorner m M N α) • ∫ x in gridCell m M N α,
          (Complex.exp (phaseCLM (ofRealConfig x) p) • prodCLM r (phaseCLM (ofRealConfig x)) -
            Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p) • prodCLM r (phaseCLM (ofRealConfig (gridCorner m M N α)))) := by
        have hconst : (w : ℂ) • (Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p) •
            prodCLM r (phaseCLM (ofRealConfig (gridCorner m M N α)))) =
            ∫ _x in gridCell m M N α, Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p) •
              prodCLM r (phaseCLM (ofRealConfig (gridCorner m M N α))) := by
          rw [MeasureTheory.setIntegral_const, volume_real_gridCell]; ext v; simp [w, Complex.real_smul]
        have hsub : iteratedFDeriv ℝ r (fun q => (∫ x in gridCell m M N α, (1 : ℂ) * Complex.exp (phaseCLM (ofRealConfig x) q)) -
              (w : ℂ) * Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) q)) p =
            (∫ x in gridCell m M N α, (1 * Complex.exp (phaseCLM (ofRealConfig x) p)) • prodCLM r (phaseCLM (ofRealConfig x))) -
              (w : ℂ) • (Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p) •
                prodCLM r (phaseCLM (ofRealConfig (gridCorner m M N α)))) := by
          have hsub_fn : (fun q => (∫ x in gridCell m M N α, (1 : ℂ) * Complex.exp (phaseCLM (ofRealConfig x) q)) -
              (w : ℂ) * Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) q)) =
              (fun q => ∫ x in gridCell m M N α, (1 : ℂ) * Complex.exp (phaseCLM (ofRealConfig x) q)) -
              (fun q => (w : ℂ) * (Complex.exp ∘ ⇑(phaseCLM (ofRealConfig (gridCorner m M N α)))) q) := rfl
          rw [hsub_fn, iteratedFDeriv_sub_apply ((herr2_d α r).1.contDiffAt.of_le le_rfl)
            (contDiffAt_const.mul ((contDiff_cexp_real.comp (phaseCLM (ofRealConfig (gridCorner m M N α))).contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))),
            ((herr2_d α r).2 p).2,
            show (fun q => (w : ℂ) * (Complex.exp ∘ ⇑(phaseCLM (ofRealConfig (gridCorner m M N α)))) q) =
              ((w : ℂ) • (Complex.exp ∘ ⇑(phaseCLM (ofRealConfig (gridCorner m M N α))))) from rfl,
            iteratedFDeriv_const_smul_apply
              ((contDiff_cexp_real.comp (phaseCLM (ofRealConfig (gridCorner m M N α))).contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
            show (Complex.exp ∘ ⇑(phaseCLM (ofRealConfig (gridCorner m M N α)))) =
              fun q => Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) q) from rfl,
            iteratedFDeriv_cexp_comp_CLM_eq]
        have hcd_inner : ContDiffAt ℝ r (fun q =>
            (∫ x in gridCell m M N α, (1 : ℂ) * Complex.exp (phaseCLM (ofRealConfig x) q)) -
              (w : ℂ) * Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) q)) p :=
          ((herr2_d α r).1.contDiffAt.of_le le_rfl).sub
            (contDiffAt_const.mul ((contDiff_cexp_real.comp (phaseCLM (ofRealConfig (gridCorner m M N α))).contDiff).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
        have herr2_smul : err2 α = φ (gridCorner m M N α) •
            fun q => (∫ x in gridCell m M N α, (1 : ℂ) * Complex.exp (phaseCLM (ofRealConfig x) q)) -
              (w : ℂ) * Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) q) := rfl
        rw [herr2_smul, iteratedFDeriv_const_smul_apply hcd_inner,
          hsub, hconst, ← MeasureTheory.integral_sub ((herr2_d α r).2 p).1
            (integrableOn_const (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne))]
        congr 1; exact integral_congr_ae (ae_of_all _ fun x => by simp)
      rw [hfd_e2, norm_smul]
      have hint_bd : ‖∫ x in gridCell m M N α,
          (Complex.exp (phaseCLM (ofRealConfig x) p) • prodCLM r (phaseCLM (ofRealConfig x)) -
            Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p) • prodCLM r (phaseCLM (ofRealConfig (gridCorner m M N α))))‖ ≤
          w * (((R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (4 * (m : ℝ) + 1)) * (1 / (N : ℝ)) * (1 + ‖p‖)) := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans
          ((MeasureTheory.setIntegral_mono_on (((herr2_d α r).2 p).1.congr (ae_of_all _ fun x => by simp) |>.sub
              (integrableOn_const (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne))).norm
            (integrableOn_const (C := ((R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (4 * (m : ℝ) + 1)) * (1 / (N : ℝ)) * (1 + ‖p‖))
              (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne)) (measurableSet_gridCell m M N α) fun x hx => ?_).trans_eq
            (by rw [MeasureTheory.setIntegral_const, volume_real_gridCell, smul_eq_mul]))
        have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            (((1 - t : ℝ) : ℂ) * phaseCLM (ofRealConfig (gridCorner m M N α)) p +
              (t : ℂ) * phaseCLM (ofRealConfig x) p).re ≤ 0 := fun t _ => by
          have hre (y : Fin m → Momentum) : (phaseCLM (ofRealConfig y) p).re = 0 := by
            rw [phaseCLM_apply]; simp [minkowskiBilinC, ofRealConfig, ofRealVec]
          simp [Complex.add_re, Complex.mul_re, hre]
        have hdiff := norm_cexp_smul_prodCLM_sub_le r (p := p) (R := 0) hseg
        rw [Real.exp_zero, mul_one] at hdiff
        have hnc : ‖gridCorner m M N α‖ ≤ (M : ℝ) := by
          rw [← (flatRealLIE m).norm_map]; refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg M)).mpr fun i => ?_
          rw [Real.norm_eq_abs, abs_le]; exact gridCorner_mem_gridCBox hN α i trivial
        have hLmax : max ‖phaseCLM (ofRealConfig x)‖ ‖phaseCLM (ofRealConfig (gridCorner m M N α))‖ ≤ R_M := max_le
          ((norm_phaseCLM_ofRealConfig_le x).trans (by dsimp only [R_M]; nlinarith [hnx_M α hx]))
          ((norm_phaseCLM_ofRealConfig_le (gridCorner m M N α)).trans (by dsimp only [R_M]; nlinarith [hnc]))
        have hLdiff : ‖phaseCLM (ofRealConfig x) - phaseCLM (ofRealConfig (gridCorner m M N α))‖ ≤
            (4 * (m : ℝ) + 1) * (1 / (N : ℝ)) := by
          rw [phaseCLM_ofRealConfig_sub]
          exact (norm_phaseCLM_ofRealConfig_le _).trans
            (by have := norm_sub_gridCorner_le α hx; nlinarith [norm_nonneg (x - gridCorner m M N α)])
        refine hdiff.trans ?_
        have hRM_nn : 0 ≤ R_M := by dsimp only [R_M]; positivity
        have h1 : (max ‖phaseCLM (ofRealConfig x)‖ ‖phaseCLM (ofRealConfig (gridCorner m M N α))‖) ^ r * ‖p‖ +
            (r : ℝ) * (max ‖phaseCLM (ofRealConfig x)‖ ‖phaseCLM (ofRealConfig (gridCorner m M N α))‖) ^ (r - 1) ≤
            (R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (1 + ‖p‖) := by
          have ha := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hLmax r) (norm_nonneg p)
          have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLmax (r - 1)) (Nat.cast_nonneg r)
          have hnn_r : 0 ≤ (r : ℝ) * R_M ^ (r - 1) * ‖p‖ := mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hRM_nn (r - 1))) (norm_nonneg p)
          linarith [pow_nonneg hRM_nn r]
        exact (mul_le_mul h1 hLdiff (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (mul_le_mul (hKφ' (gridCorner m M N α) (gridCorner_mem_gridCBox hN α)) hint_bd (norm_nonneg _) hKφ'_nn).trans_eq (by ring)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun α _ => hterm_e2 α).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    calc _ = (((Finset.univ : Finset (Fin (m * 4) → Fin (2 * M * N))).card : ℝ) * w) *
        Kφ' * ((R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (4 * (m : ℝ) + 1)) * (1 / (N : ℝ)) * (1 + ‖p‖) := by ring
      _ = _ := by rw [hcard_vol]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hbt hb1)) hb2).trans ?_)
  have hnn1 : 0 ≤ (∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) + volM * δ_φ * R_M ^ r :=
    add_nonneg (setIntegral_nonneg (measurableSet_gridBox m M).compl fun _ _ => by positivity) (by positivity)
  nlinarith [norm_nonneg p]

/-- **Tempered Schwartz–Fourier Pairing (Fubini for Modulated Schwartz Functions):**
For any continuous linear functional `T_hat : SchwartzConfig m →L[ℂ] ℂ` and any fixed
`A, φ : SchwartzConfig m`,
`∫ x, φ x * T_hat (modulateSchwartz A x) = T_hat (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A)`. -/
theorem integral_schwartz_mul_apply_modulateSchwartz {m : ℕ}
    (T_hat : SchwartzConfig m →L[ℂ] ℂ) (A φ : SchwartzConfig m) :
    (∫ x : Fin m → Momentum, φ x * T_hat (modulateSchwartz A x)) =
      T_hat (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A) := by
  let D : ℕ := m * 4
  obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
    ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
  have hT_sum (ψ : SchwartzConfig m) : ‖T_hat ψ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 ψ := by
    refine (hT_bd ψ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
    clear hT_bd; induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
        (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  let Nmax : ℕ := s.sup Prod.snd
  have hG_int : Integrable (fun x : Fin m → Momentum => φ x * T_hat (modulateSchwartz A x)) volume := by
    choose Ckn hCkn_nn hCkn using fun kn : ℕ × ℕ => seminorm_modulateSchwartz_le A kn.1 kn.2
    let B : ℝ := (C_T : ℝ) * ∑ kn ∈ s, Ckn kn
    have hpoly (x : Fin m → Momentum) : ‖T_hat (modulateSchwartz A x)‖ ≤ B * (1 + ‖x‖) ^ Nmax := by
      refine (hT_sum _).trans ?_; dsimp only [B]; rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun kn hkn => (hCkn kn x).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg x]) (Finset.le_sup (f := Prod.snd) hkn)) (hCkn_nn kn))
    have hint_poly : Integrable (fun x : Fin m → Momentum => (1 + ‖x‖) ^ Nmax * ‖φ x‖) volume :=
      (((schwartz_config_integrable φ).norm.add (schwartz_config_integrable_pow_mul φ Nmax)).const_mul ((2 : ℝ) ^ Nmax)).mono'
        (((continuous_const.add continuous_norm).pow Nmax).mul φ.continuous.norm).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          have h1 : (1 + ‖x‖) ^ Nmax ≤ (2 : ℝ) ^ Nmax * (1 + ‖x‖ ^ Nmax) := by
            rcases le_total 1 ‖x‖ with h | h
            · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2 * ‖x‖) Nmax
              rw [mul_pow] at this; nlinarith [pow_nonneg (norm_nonneg x) Nmax, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) Nmax]
            · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) Nmax
              nlinarith [pow_nonneg (norm_nonneg x) Nmax, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) Nmax]
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by simp only [Pi.add_apply]; ring))
    exact (hint_poly.const_mul B).mono'
      (φ.continuous.mul (continuous_apply_modulateSchwartz T_hat A)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (hpoly x) (norm_nonneg _)).trans_eq (by ring))
  refine eq_of_forall_dist_le fun ε hε => ?_
  rw [dist_eq_norm]
  let Ψ : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A
  have hφ_pow_int (r : ℕ) : Integrable (fun x : Fin m → Momentum => ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) volume :=
    ((schwartz_config_integrable_pow_mul φ r).const_mul ((4 * (m : ℝ)) ^ r)).congr (ae_of_all _ fun x => by rw [mul_pow]; ring)
  let CA : ℝ := (C_T : ℝ) * ∑ kn ∈ s, ∑ i ∈ Finset.range (kn.2 + 1), (kn.2.choose i : ℝ) *
    (SchwartzMap.seminorm ℂ kn.1 i A + SchwartzMap.seminorm ℂ (kn.1 + 1) i A)
  have hCA_nn : 0 ≤ CA := mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have htail_tendsto : Tendsto (fun M : ℕ =>
      (∫ x in (gridBox m M)ᶜ, ‖φ x * T_hat (modulateSchwartz A x)‖) +
      CA * ∑ r ∈ Finset.range (Nmax + 1), ∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) atTop (𝓝 0) := by
    have h_ind (f : (Fin m → Momentum) → ℝ) (hf : Integrable f volume) (hf_nn : ∀ x, 0 ≤ f x) :
        Tendsto (fun M : ℕ => ∫ x in (gridBox m M)ᶜ, f x) atTop (𝓝 0) := by
      have hconv : Tendsto (fun M : ℕ => ∫ x, ((gridBox m M)ᶜ.indicator f) x) atTop (𝓝 (∫ _ : Fin m → Momentum, (0 : ℝ))) :=
        MeasureTheory.tendsto_integral_of_dominated_convergence f
          (fun M => hf.aestronglyMeasurable.indicator (measurableSet_gridBox m M).compl) hf
          (fun M => ae_of_all _ fun x => by by_cases hx : x ∈ (gridBox m M)ᶜ <;> simp [hx, Real.norm_of_nonneg (hf_nn x), hf_nn x])
          (ae_of_all _ fun x => by
            obtain ⟨M₀, hM₀⟩ := exists_nat_gt ‖x‖
            refine tendsto_atTop_of_eventually_const (i₀ := M₀) fun M hM => ?_
            have hmem : x ∈ gridBox m M := fun i _ => by
              have hi : |flatRealLIE m x i| ≤ ‖x‖ := by
                rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (flatRealLIE m x) i).trans_eq ((flatRealLIE m).norm_map x)
              have hlt : ‖x‖ < (M : ℝ) := hM₀.trans_le (Nat.cast_le.mpr hM)
              exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩
            simp [hmem])
      simpa [MeasureTheory.integral_indicator (measurableSet_gridBox m _).compl] using hconv
    have hsum_t : Tendsto (fun M : ℕ => ∑ r ∈ Finset.range (Nmax + 1),
        ∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (Nmax + 1)) fun r _ =>
        h_ind _ (hφ_pow_int r) fun _ => by positivity
    simpa using (h_ind _ hG_int.norm fun _ => norm_nonneg _).add (hsum_t.const_mul CA)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htail_tendsto (ε / 2) (half_pos hε)
  let M : ℕ := max M₀ 1
  have hM_pos : 1 ≤ M := le_max_right _ _
  have hM_small := hM₀ M (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (setIntegral_nonneg (measurableSet_gridBox m M).compl fun _ _ => norm_nonneg _)
    (mul_nonneg hCA_nn (Finset.sum_nonneg fun _ _ => setIntegral_nonneg (measurableSet_gridBox m M).compl fun _ _ => by positivity)))] at hM_small
  obtain ⟨Kφ, hKφ⟩ := (isCompact_gridCBox m M).exists_bound_of_continuousOn φ.continuous.continuousOn
  set Kφ' : ℝ := max Kφ 0
  have hKφ'_nn : 0 ≤ Kφ' := le_max_right _ _
  have hKφ' : ∀ x ∈ gridCBox m M, ‖φ x‖ ≤ Kφ' := fun x hx => (hKφ x hx).trans (le_max_left _ _)
  let volM : ℝ := (2 * (M : ℝ)) ^ D
  have hvolM_pos : 0 < volM := by positivity
  let R_M : ℝ := 4 * (m : ℝ) * (M : ℝ) + 1
  have hRM_nn : 0 ≤ R_M := by dsimp only [R_M]; positivity
  let Ksum : ℝ := ∑ r ∈ Finset.range (Nmax + 1), (R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (4 * (m : ℝ) + 1)
  have hKsum_nn : 0 ≤ Ksum := Finset.sum_nonneg fun r _ =>
    mul_nonneg (add_nonneg (pow_nonneg hRM_nn r) (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg hRM_nn _))) (by positivity)
  let δ_G : ℝ := ε / (6 * volM)
  let δ_φ : ℝ := ε / (6 * (CA + 1) * volM * (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r + 1))
  have hS_nn : 0 ≤ ∑ r ∈ Finset.range (Nmax + 1), R_M ^ r := Finset.sum_nonneg fun r _ => pow_nonneg hRM_nn r
  have hδ_φ_nn : 0 ≤ δ_φ := div_nonneg hε.le (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hCA_nn])) hvolM_pos.le) (by linarith))
  obtain ⟨rG, hrG_pos, hrG⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_gridCBox m M).uniformContinuousOn_of_continuous (φ.continuous.mul (continuous_apply_modulateSchwartz T_hat A)).continuousOn)
    δ_G (by positivity)
  obtain ⟨rφ, hrφ_pos, hrφ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_gridCBox m M).uniformContinuousOn_of_continuous φ.continuous.continuousOn) δ_φ (by
      exact div_pos hε (mul_pos (mul_pos (mul_pos (by norm_num) (by linarith [hCA_nn])) hvolM_pos) (by linarith)))
  obtain ⟨N, hN_pos, hN_rG, hN_rφ, hN_Lip⟩ :
      ∃ N : ℕ, 1 ≤ N ∧ (1 / (N : ℝ) < rG) ∧ (1 / (N : ℝ) < rφ) ∧
        CA * volM * Kφ' * Ksum * (1 / (N : ℝ)) < ε / 6 := by
    let B : ℝ := max (max rG⁻¹ rφ⁻¹) ((6 * (CA * volM * Kφ' * Ksum + 1)) / ε)
    obtain ⟨N, hN⟩ := exists_nat_gt (max B 1)
    have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    refine ⟨N, by exact_mod_cast hN1.le, ?_, ?_, ?_⟩
    · have : rG⁻¹ < (N : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hN
      rw [one_div, inv_lt_iff_one_lt_mul₀ hNpos]; linarith [(inv_lt_iff_one_lt_mul₀ hrG_pos).mp this]
    · have : rφ⁻¹ < (N : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) hN
      rw [one_div, inv_lt_iff_one_lt_mul₀ hNpos]; linarith [(inv_lt_iff_one_lt_mul₀ hrφ_pos).mp this]
    · have hmul := (div_lt_iff₀ hε).mp (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hN)
      rw [one_div, mul_inv_lt_iff₀ hNpos]; nlinarith
  let w : ℝ := (1 / (N : ℝ)) ^ D
  let S_MN : SchwartzConfig m :=
    ∑ α : Fin D → Fin (2 * M * N), ((w : ℂ) * φ (gridCorner m M N α)) • modulateSchwartz A (gridCorner m M N α)
  have hT_SMN : T_hat S_MN = ∑ α : Fin D → Fin (2 * M * N),
      (w : ℂ) * (φ (gridCorner m M N α) * T_hat (modulateSchwartz A (gridCorner m M N α))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun α _ => ?_; rw [map_smul, smul_eq_mul]; ring
  have hG_err : ‖(∫ x, φ x * T_hat (modulateSchwartz A x)) - T_hat S_MN‖ ≤
      (∫ x in (gridBox m M)ᶜ, ‖φ x * T_hat (modulateSchwartz A x)‖) + volM * δ_G := by
    have hbox_sum : (∫ x in gridBox m M, φ x * T_hat (modulateSchwartz A x)) =
        ∑ α : Fin D → Fin (2 * M * N), ∫ x in gridCell m M N α, φ x * T_hat (modulateSchwartz A x) := by
      rw [← iUnion_gridCell m M N hN_pos]
      exact MeasureTheory.integral_biUnion_finset _ (fun α _ => measurableSet_gridCell m M N α)
        (pairwiseDisjoint_gridCell m M N hN_pos) (fun _ _ => hG_int.integrableOn)
    rw [← MeasureTheory.integral_add_compl (measurableSet_gridBox m M) hG_int, hbox_sum,
      show T_hat S_MN = ∑ α : Fin D → Fin (2 * M * N),
          ∫ _x in gridCell m M N α, φ (gridCorner m M N α) * T_hat (modulateSchwartz A (gridCorner m M N α)) by
        rw [hT_SMN]; refine Finset.sum_congr rfl fun α _ => ?_
        rw [MeasureTheory.setIntegral_const, volume_real_gridCell, Complex.real_smul]]
    have hrearr : (∑ α, ∫ x in gridCell m M N α, φ x * T_hat (modulateSchwartz A x)) +
        (∫ x in (gridBox m M)ᶜ, φ x * T_hat (modulateSchwartz A x)) -
        (∑ α, ∫ _x in gridCell m M N α, φ (gridCorner m M N α) * T_hat (modulateSchwartz A (gridCorner m M N α))) =
        (∫ x in (gridBox m M)ᶜ, φ x * T_hat (modulateSchwartz A x)) +
        ∑ α, ∫ x in gridCell m M N α, (φ x * T_hat (modulateSchwartz A x) -
          φ (gridCorner m M N α) * T_hat (modulateSchwartz A (gridCorner m M N α))) := by
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]; congr 1
      refine Finset.sum_congr rfl fun α _ => (MeasureTheory.integral_sub hG_int.integrableOn
        (integrableOn_const (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne))).symm
    rw [hrearr]
    refine (norm_add_le _ _).trans (add_le_add (MeasureTheory.norm_integral_le_integral_norm _)
      ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum fun α _ => (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.setIntegral_mono_on (hG_int.integrableOn.sub
          (integrableOn_const (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne))).norm
        (integrableOn_const (C := δ_G) (by rw [volume_gridCell]; exact ENNReal.ofReal_lt_top.ne))
        (measurableSet_gridCell m M N α) (fun x hx => by
          change ‖φ x * T_hat (modulateSchwartz A x) -
            φ (gridCorner m M N α) * T_hat (modulateSchwartz A (gridCorner m M N α))‖ ≤ δ_G
          rw [← dist_eq_norm]
          exact (hrG x (gridCell_subset_gridCBox hN_pos α hx) (gridCorner m M N α) (gridCorner_mem_gridCBox hN_pos α)
            (by rw [dist_eq_norm]; exact (norm_sub_gridCorner_le α hx).trans_lt hN_rG)).le)).trans_eq
        (by rw [MeasureTheory.setIntegral_const, volume_real_gridCell, smul_eq_mul]))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, card_grid_mul_cellVol m M N hN_pos]
  let R_fun : (Fin m → Momentum) → ℂ := fun p =>
    nPointMinkFourierPos m φ p -
      ∑ α : Fin D → Fin (2 * M * N), (w : ℂ) * φ (gridCorner m M N α) * Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p)
  have hR_deriv := riemann_remainder_deriv_bound (Nmax := Nmax) hN_pos φ hKφ'_nn hδ_φ_nn hKφ'
    (fun α x hx => by
      rw [← dist_eq_norm]
      exact (hrφ x (gridCell_subset_gridCBox hN_pos α hx) (gridCorner m M N α) (gridCorner_mem_gridCBox hN_pos α)
        (by rw [dist_eq_norm]; exact (norm_sub_gridCorner_le α hx).trans_lt hN_rφ)).le)
  let E_tot : ℝ := (∑ r ∈ Finset.range (Nmax + 1), ∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) +
    volM * δ_φ * (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r) + volM * Kφ' * Ksum * (1 / (N : ℝ))
  have hE_tot_nn : 0 ≤ E_tot := add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ => setIntegral_nonneg (measurableSet_gridBox m M).compl fun _ _ => by positivity)
    (mul_nonneg (mul_nonneg hvolM_pos.le hδ_φ_nn) hS_nn))
    (mul_nonneg (mul_nonneg (mul_nonneg hvolM_pos.le hKφ'_nn) hKsum_nn) (by positivity))
  have hΨ_err : ‖T_hat (Ψ - S_MN)‖ ≤ CA * E_tot := by
    have hR_unif (r : ℕ) (hr : r ≤ Nmax) (p : Fin m → Momentum) :
        ‖iteratedFDeriv ℝ r R_fun p‖ ≤ E_tot * (1 + ‖p‖) := by
      refine (hR_deriv r hr p).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hmem : r ∈ Finset.range (Nmax + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
      have h1 : ∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r ≤
          ∑ k ∈ Finset.range (Nmax + 1), ∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ k :=
        Finset.single_le_sum (f := fun k => ∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ k)
          (fun _ _ => setIntegral_nonneg (measurableSet_gridBox m M).compl fun _ _ => by positivity) hmem
      have h2 : R_M ^ r ≤ ∑ k ∈ Finset.range (Nmax + 1), R_M ^ k :=
        Finset.single_le_sum (f := fun k => R_M ^ k) (fun k _ => pow_nonneg hRM_nn k) hmem
      have h3 : (R_M ^ r + (r : ℝ) * R_M ^ (r - 1)) * (4 * (m : ℝ) + 1) ≤ Ksum :=
        Finset.single_le_sum (f := fun k : ℕ => (R_M ^ k + (k : ℝ) * R_M ^ (k - 1)) * (4 * (m : ℝ) + 1))
          (fun k _ => mul_nonneg (add_nonneg (pow_nonneg hRM_nn k) (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hRM_nn _))) (by positivity)) hmem
      have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg hvolM_pos.le hδ_φ_nn)
      have h3' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (mul_nonneg hvolM_pos.le hKφ'_nn)) (by positivity : 0 ≤ 1 / (N : ℝ))
      dsimp only [E_tot]; linarith
    have hdiff_fn : (⇑(Ψ - S_MN) : (Fin m → Momentum) → ℂ) = fun p => A p * R_fun p := by
      funext p
      change (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A) p -
        (∑ α : Fin D → Fin (2 * M * N), ((w : ℂ) * φ (gridCorner m M N α)) • modulateSchwartz A (gridCorner m M N α)) p = _
      rw [SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE m φ).hasTemperateGrowth,
        smul_eq_mul, nPointMinkFourierPosCLE_apply, _root_.sum_apply]
      simp_rw [_root_.smul_apply, smul_eq_mul, modulateSchwartz_apply]
      dsimp only [R_fun]; rw [mul_sub, Finset.mul_sum, mul_comm (A p)]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hR_smooth : ContDiff ℝ (⊤ : ℕ∞) R_fun := by
      have hfn_eq : R_fun = (⇑(nPointMinkFourierPosCLE m φ) : (Fin m → Momentum) → ℂ) -
          fun p => ∑ α : Fin D → Fin (2 * M * N), (w : ℂ) * φ (gridCorner m M N α) * Complex.exp (phaseCLM (ofRealConfig (gridCorner m M N α)) p) :=
        funext fun p => by dsimp only [R_fun, Pi.sub_apply]; rw [nPointMinkFourierPosCLE_apply]
      rw [hfn_eq]
      exact ((nPointMinkFourierPosCLE m φ).smooth ⊤).sub
        (ContDiff.sum fun α _ => contDiff_const.mul (contDiff_cexp_real.comp (phaseCLM (ofRealConfig (gridCorner m M N α))).contDiff))
    have hsem_bd (kn : ℕ × ℕ) (hkn : kn ∈ s) :
        SchwartzMap.seminorm ℂ kn.1 kn.2 (Ψ - S_MN) ≤
          (∑ i ∈ Finset.range (kn.2 + 1), (kn.2.choose i : ℝ) *
            (SchwartzMap.seminorm ℂ kn.1 i A + SchwartzMap.seminorm ℂ (kn.1 + 1) i A)) * E_tot := by
      refine SchwartzMap.seminorm_le_bound ℂ kn.1 kn.2 _
        (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hE_tot_nn) fun p => ?_
      rw [hdiff_fn]
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (A.smooth ⊤) hR_smooth p (n := kn.2) (WithTop.coe_le_coe.mpr le_top)
      refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) kn.1)).trans ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ => ?_
      have hkn_le : kn.2 - i ≤ Nmax := le_trans (Nat.sub_le _ _) (Finset.le_sup (f := Prod.snd) hkn)
      calc ‖p‖ ^ kn.1 * ((kn.2.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ * ‖iteratedFDeriv ℝ (kn.2 - i) R_fun p‖)
          ≤ ‖p‖ ^ kn.1 * ((kn.2.choose i : ℝ) * ‖iteratedFDeriv ℝ i A p‖ * (E_tot * (1 + ‖p‖))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hR_unif (kn.2 - i) hkn_le p) (by positivity)) (pow_nonneg (norm_nonneg p) kn.1)
        _ = (kn.2.choose i : ℝ) * (‖p‖ ^ kn.1 * ‖iteratedFDeriv ℝ i A p‖ + ‖p‖ ^ (kn.1 + 1) * ‖iteratedFDeriv ℝ i A p‖) * E_tot := by
            rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (SchwartzMap.le_seminorm ℂ kn.1 i A p) (SchwartzMap.le_seminorm ℂ (kn.1 + 1) i A p))
            (Nat.cast_nonneg _)) hE_tot_nn
    refine (hT_sum (Ψ - S_MN)).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsem_bd) C_T.coe_nonneg).trans_eq ?_)
    rw [← Finset.sum_mul, ← mul_assoc]
  have hvol_δG : volM * δ_G = ε / 6 := by dsimp only [δ_G]; field_simp [hvolM_pos.ne']
  have hvol_δφ : CA * volM * δ_φ * (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r) ≤ ε / 6 := by
    have hpos : 0 < (CA + 1) * volM * (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r + 1) :=
      mul_pos (mul_pos (by linarith [hCA_nn]) hvolM_pos) (by linarith)
    dsimp only [δ_φ]
    have h_alg : ∀ a b c : ℝ, b ≠ 0 → a * (ε / (6 * b)) * c = (ε / 6) * ((a * c) / b) :=
      fun a b c hb => by field_simp [hb]
    have hden : 6 * (CA + 1) * volM * (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r + 1) =
        6 * ((CA + 1) * volM * (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r + 1)) := by ring
    rw [hden, h_alg (CA * volM) ((CA + 1) * volM * (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r + 1))
      (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r) hpos.ne']
    refine mul_le_of_le_one_right (by linarith) ((div_le_one hpos).mpr ?_)
    nlinarith [mul_nonneg hCA_nn hvolM_pos.le]
  have htri : ‖(∫ x, φ x * T_hat (modulateSchwartz A x)) - T_hat Ψ‖ ≤
      ‖(∫ x, φ x * T_hat (modulateSchwartz A x)) - T_hat S_MN‖ + ‖T_hat (Ψ - S_MN)‖ := by
    rw [map_sub, norm_sub_rev (T_hat Ψ) (T_hat S_MN)]
    exact norm_sub_le_norm_sub_add_norm_sub _ (T_hat S_MN) _
  have hΨ_err' : ‖T_hat (Ψ - S_MN)‖ ≤
      CA * (∑ r ∈ Finset.range (Nmax + 1), ∫ x in (gridBox m M)ᶜ, ‖φ x‖ * (4 * (m : ℝ) * ‖x‖) ^ r) +
      CA * volM * δ_φ * (∑ r ∈ Finset.range (Nmax + 1), R_M ^ r) +
      CA * volM * Kφ' * Ksum * (1 / (N : ℝ)) :=
    hΨ_err.trans_eq (by dsimp only [E_tot]; ring)
  have hfin_aux : ∀ a b c d e₁ e₂ : ℝ,
      e₁ ≤ a + b → e₂ ≤ c + d + (CA * volM * Kφ' * Ksum * (1 / (N : ℝ))) →
      a + c ≤ ε / 2 → b ≤ ε / 6 → d ≤ ε / 6 → CA * volM * Kφ' * Ksum * (1 / (N : ℝ)) ≤ ε / 6 →
      e₁ + e₂ ≤ ε := fun a b c d e₁ e₂ h1 h2 h3 h4 h5 h6 => by linarith
  exact htri.trans (hfin_aux _ _ _ _ _ _ hG_err hΨ_err' hM_small.le hvol_δG.le hvol_δφ hN_Lip.le)

end
end SymmetryPhysics.Spacetime.Wightman
