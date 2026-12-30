/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellOS
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsTileBounds
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.ChessboardBound

/-!
# Exponential Chessboard and Unit-Cell Moment Bounds for Double-Well `φ⁴₂`

Establishes the 2D Fröhlich–Simon exponential chessboard bound for the rescaled continuum
double-well `φ⁴₂` measure on `T²_{2^q}` at mass `m₀ = 1/32`:

1. `torusGFF_exp_two_phiSmeared_le`: Gaussian MGF `∫ exp (2 φ(N² h)) ≤ exp (2 N² (M/m₀)²)`.
2. `dw_chessboard_exp_phi_unitCell`: for any `h` supported on `[0, 2^{-q}]²` with `|h| ≤ M`,
   `∫⁻ exp (φ((2^q)² h)) ∂dwMeasure ≤ exp (m²/(2 lam)) * √neuDwNelsonConst * exp ((1/600) σ²) * exp ((M/m₀)²)`.
3. `dw_cellAvg0_moments_le`: volume-uniform second- and fourth-moment bounds on `φ̄_{0,0}` with exponent `(1/600) σ²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Axis-1 Doubling and Coordinate Swap for Exponentials under `dwMeasure` -/

private lemma doubleAxis1_ae_eq_sum_dw {w : ℝ} (hw0 : 0 < w) (hw2 : w ≤ 1 / 2) {h : ℝ × ℝ → ℝ}
    (hh_supp : ∀ y ∈ unitSquare, w < y.1 → h y = 0) :
    ∀ᵐ y ∂(volume.restrict unitSquare),
      doubleAxis1 w h y =
        h (fractPt (y.1 - w, y.2)) + h (timeReflect (fractPt (y.1 - w, y.2))) := by
  have hz : ∀ c : ℝ, volume {y : ℝ × ℝ | y.1 = c} = 0 := fun c => by
    rw [show {y : ℝ × ℝ | y.1 = c} = {c} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : volume {y : ℝ × ℝ | y.2 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.2 = 1} = (Set.univ : Set ℝ) ×ˢ {(1 : ℝ)} by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 0 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz w : ∀ᵐ y : ℝ × ℝ, y.1 ≠ w),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy h0 hne h1 hy2
  have hy2_f : Int.fract y.2 = y.2 := Int.fract_eq_self.mpr ⟨hy.2.1, lt_of_le_of_ne hy.2.2 hy2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hf1 : Int.fract (y.1 - w) = y.1 - w + 1 := by
      conv_lhs => rw [show y.1 - w = (y.1 - w + 1) + ((-1 : ℤ) : ℝ) by push_cast; ring]
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [hy.1.1], by linarith⟩]
    have hzero : h (fractPt (y.1 - w, y.2)) = 0 :=
      hh_supp _ (fractPt_mem_unitSquare _) (by dsimp only [fractPt]; rw [hf1]; linarith [lt_of_le_of_ne hy.1.1 (Ne.symm h0)])
    unfold doubleAxis1; rw [if_pos hlt.le, hzero, zero_add]; congr 1
    unfold fractPt timeReflect; rw [hf1, hy2_f]; refine Prod.ext (by dsimp; ring) rfl
  · have hf1 : Int.fract (y.1 - w) = y.1 - w := Int.fract_eq_self.mpr ⟨by linarith, by linarith [hy.1.2]⟩
    have hzero : h (timeReflect (fractPt (y.1 - w, y.2))) = 0 :=
      hh_supp _ (timeReflect_mem_unitSquare.mpr (fractPt_mem_unitSquare _))
        (by unfold fractPt timeReflect; rw [hf1]; linarith [lt_of_le_of_ne hy.1.2 h1])
    unfold doubleAxis1; rw [if_neg (not_le.mpr hgt), hzero, add_zero]; congr 1
    unfold fractPt; rw [hf1, hy2_f]

private lemma dw_lintegral_exp_wickLimit_double {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c0 : ℝ) (c : ℝ) {w : ℝ} (hw0 : 0 < w) (hw2 : w ≤ 1 / 2)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (hh_supp : ∀ y ∈ unitSquare, w < y.1 → h y = 0)
    (X : GFFSample → ℝ) (hX_meas : Measurable X) (hX_pos : InPosTimeL2Closure m hm X)
    (hX_ae : X =ᵐ[gffMeasure m hm] fun ω => c * (wickSmearedLimit m hm le_rfl hh_meas hM hh_bd : GFFSample → ℝ) ω)
    (Xd : GFFSample → ℝ)
    (hXd_ae : Xd =ᵐ[gffMeasure m hm] fun ω => c * (wickSmearedLimit m hm le_rfl (measurable_doubleAxis1 w hh_meas) hM
        (abs_doubleAxis1_le hw0.le (by linarith) hh_bd) : GFFSample → ℝ) ω) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂dwMeasure m hm lam hlam b c0) ^ 2 ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (Xd ω)) ∂dwMeasure m hm lam hlam b c0 := by
  refine (dw_lintegral_exp_os_cauchy_schwarz m hm hlam b c0 hX_meas hX_pos).trans_eq ?_
  rw [← (measurePreserving_gffTranslate_dw m hm hlam b c0 (w, 0)).lintegral_comp_emb (gffTranslateEquiv (w, 0)).measurableEmbedding]
  refine lintegral_congr_ae (ae_dw_of_ae_gff hm hlam ?_)
  have htr_m : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hfr_m : Measurable (fun y : ℝ × ℝ => fractPt (y.1 - w, y.2)) :=
    measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  have h1 := wickSmearedLimit_comp_mp hm le_rfl gffTimeReflectEquiv (measurePreserving_gffTimeReflect m hm)
    hh_meas (hh_meas.comp htr_m) hM hM hh_bd (fun y hy => hh_bd _ (timeReflect_mem_unitSquare.mpr hy))
    (fun N ω => wickSmeared_timeReflect m N 1 hh_meas hM hh_bd ω)
  have hsum_ae := wickSmearedLimit_add_ae hm le_rfl hh_meas (hh_meas.comp htr_m) hM hM hh_bd
    (fun y hy => hh_bd _ (timeReflect_mem_unitSquare.mpr hy))
  have h2 := wickSmearedLimit_comp_mp hm le_rfl (gffTranslateEquiv (w, 0)) (measurePreserving_gffTranslate m hm (w, 0))
    (hh_meas.add (hh_meas.comp htr_m))
    ((hh_meas.comp hfr_m).add (hh_meas.comp (htr_m.comp hfr_m)))
    (add_nonneg hM hM) (add_nonneg hM hM)
    (fun y hy => (abs_add_le _ _).trans (add_le_add (hh_bd y hy) (hh_bd _ (timeReflect_mem_unitSquare.mpr hy))))
    (fun y _ => (abs_add_le _ _).trans (add_le_add (hh_bd _ (fractPt_mem_unitSquare _))
      (hh_bd _ (timeReflect_mem_unitSquare.mpr (fractPt_mem_unitSquare _)))))
    (fun N ω => by
      have ht := wickSmeared_translate m N 1 (w, 0) (hh_meas.add (hh_meas.comp htr_m)) (add_nonneg hM hM)
        (fun y hy => (abs_add_le _ _).trans (add_le_add (hh_bd y hy) (hh_bd _ (timeReflect_mem_unitSquare.mpr hy)))) ω
      have hfn : (fun x : ℝ × ℝ => (h + h ∘ timeReflect) (fractPt (x.1 - w, x.2 - 0))) =
          ((h ∘ fun y => fractPt (y.1 - w, y.2)) + (h ∘ timeReflect ∘ fun y => fractPt (y.1 - w, y.2))) := by
        funext x; simp only [sub_zero, Pi.add_apply, Function.comp_apply]
      exact ht.trans (by rw [hfn]))
  have h3 := wickSmearedLimit_ae_eq_of_ae_test hm le_rfl (measurable_doubleAxis1 w hh_meas)
    ((hh_meas.comp hfr_m).add (hh_meas.comp (htr_m.comp hfr_m))) hM (add_nonneg hM hM)
    (abs_doubleAxis1_le hw0.le (by linarith) hh_bd)
    (fun y _ => (abs_add_le _ _).trans (add_le_add (hh_bd _ (fractPt_mem_unitSquare _))
      (hh_bd _ (timeReflect_mem_unitSquare.mpr (fractPt_mem_unitSquare _)))))
    (doubleAxis1_ae_eq_sum_dw hw0 hw2 hh_supp)
  have hX_tr := (measurePreserving_gffTimeReflect m hm).quasiMeasurePreserving.ae hX_ae
  have hX_tr_t := (measurePreserving_gffTranslate m hm (w, 0)).quasiMeasurePreserving.ae hX_tr
  have hX_t := (measurePreserving_gffTranslate m hm (w, 0)).quasiMeasurePreserving.ae hX_ae
  have h1_t := (measurePreserving_gffTranslate m hm (w, 0)).quasiMeasurePreserving.ae h1
  have hsum_t := (measurePreserving_gffTranslate m hm (w, 0)).quasiMeasurePreserving.ae hsum_ae
  filter_upwards [hX_tr_t, hX_t, h1_t, hsum_t, h2, hXd_ae] with ω ha hb hc hd_ae he hf
  change (wickSmearedLimit m hm le_rfl hh_meas hM hh_bd : GFFSample → ℝ) (gffTimeReflect (gffTranslate (w, 0) ω)) = _ at hc
  change (wickSmearedLimit m hm le_rfl _ _ _ : GFFSample → ℝ) (gffTranslate (w, 0) ω) = _ at he
  rw [ha, hb, hc, ← mul_add, add_comm, ← hd_ae, he, ← h3, hf]

private lemma dw_lintegral_exp_wickLimit_swap {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (b c0 : ℝ) (c : ℝ) {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M)
    (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) (X Xs : GFFSample → ℝ)
    (hX_ae : X =ᵐ[gffMeasure m hm] fun ω => c * (wickSmearedLimit m hm le_rfl hh_meas hM hh_bd : GFFSample → ℝ) ω)
    (hXs_ae : Xs =ᵐ[gffMeasure m hm] fun ω => c * (wickSmearedLimit m hm le_rfl (hh_meas.comp measurable_swap) hM
        (fun _ hy => hh_bd _ ⟨hy.2, hy.1⟩) : GFFSample → ℝ) ω) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂dwMeasure m hm lam hlam b c0 =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (Xs ω)) ∂dwMeasure m hm lam hlam b c0 := by
  rw [← (measurePreserving_gffSwap_dw m hm hlam b c0).lintegral_comp_emb gffSwapEquiv.measurableEmbedding]
  refine lintegral_congr_ae (ae_dw_of_ae_gff hm hlam ?_)
  have hsw := wickSmearedLimit_comp_mp hm le_rfl gffSwapEquiv (measurePreserving_gffSwap m hm)
    hh_meas (hh_meas.comp measurable_swap) hM hM hh_bd (fun _ hy => hh_bd _ ⟨hy.2, hy.1⟩)
    (fun N ω => wickSmeared_swap m N 1 ω)
  filter_upwards [(measurePreserving_gffSwap m hm).quasiMeasurePreserving.ae hX_ae, hsw, hXs_ae] with ω ha hb hc
  change (wickSmearedLimit m hm le_rfl hh_meas hM hh_bd : GFFSample → ℝ) (gffSwap ω) = _ at hb
  rw [ha, hb, hc]

private lemma ennreal_pow_le_pow_imp_dw {a b : ℝ≥0∞} {n : ℕ} (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (a ^ n) ^ ((n : ℝ)⁻¹) ≤ (b ^ n) ^ ((n : ℝ)⁻¹) := ENNReal.rpow_le_rpow h (by positivity)
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hn'.ne', ENNReal.rpow_one] using h1

/-! ### 2. Gaussian MGF and Unit-Cell Exponential Chessboard Bound for Double-Well `φ⁴₂` -/

/-- **Gaussian MGF Bound on `T²_N`:** for any bounded measurable `h` with `|h| ≤ M`,
`∫ exp (2 * φ(N² h)) ∂torusGFFMeasure N m₀ ≤ exp (2 * N² * (M / m₀)²)`. -/
theorem torusGFF_exp_two_phiSmeared_le {N : ℕ} (hN : 1 ≤ N) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) :
    let hNm : 0 < torusMass N m₀ := torusMass_pos hN hm₀
    let f : ℝ × ℝ → ℝ := fun y => (N : ℝ) ^ 2 * h y
    let hf_meas : Measurable f := measurable_const.mul hh_meas
    let hf_bd : ∀ y ∈ unitSquare, |f y| ≤ (N : ℝ) ^ 2 * M := fun y hy => by
      dsimp only [f]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hh_bd y hy) (sq_nonneg _)
    Integrable (fun ω => Real.exp (2 * phiSmeared (torusMass N m₀) hNm hf_meas (by positivity) hf_bd ω))
      (torusGFFMeasure N hN m₀ hm₀) ∧
      ∫ ω, Real.exp (2 * phiSmeared (torusMass N m₀) hNm hf_meas (by positivity) hf_bd ω)
        ∂torusGFFMeasure N hN m₀ hm₀ ≤ Real.exp (2 * ((N : ℝ) ^ 2 * (M / m₀) ^ 2)) := by
  intro hNm f hf_meas hf_bd
  let μ := torusGFFMeasure N hN m₀ hm₀
  let Φ := phiSmeared (torusMass N m₀) hNm hf_meas (by positivity) hf_bd
  let v : ℝ≥0 := (∫ ω, (Φ ω) ^ 2 ∂μ).toNNReal
  have hnorm_sq : ∀ {F : GFFSample → ℝ} (hF : MemLp F 2 μ), ‖hF.toLp F‖ ^ 2 = ∫ ω, (F ω) ^ 2 ∂μ := fun {F} hF => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hF.coeFn_toLp.mono fun ω hω => by dsimp only; rw [hω, RCLike.inner_apply, conj_trivial, sq])
  have hv_le : (v : ℝ) ≤ (N : ℝ) ^ 2 * (M / m₀) ^ 2 := by
    rw [Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
    have hL2_K : ∀ K : ℕ, ∫ ω, (wickSmeared (torusMass N m₀) K 1 f ω) ^ 2 ∂μ ≤ (N : ℝ) ^ 2 * (M / m₀) ^ 2 := fun K => by
      have h1 := integral_wickSmeared_mul (torusMass N m₀) hNm (le_rfl : K ≤ K) 1 1 hf_meas hf_meas (by positivity) (by positivity) hf_bd hf_bd
      have h2 := integral_gffCov_pow_mul_eq_convSum (torusMass N m₀) K 1 hf_meas (by positivity) hf_bd
      simp only [↓reduceIte, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h1 h2
      have hsq : ∫ ω, (wickSmeared (torusMass N m₀) K 1 f ω) ^ 2 ∂μ = ∑ k ∈ box2D K, (gffEig (torusMass N m₀) k)⁻¹ * ‖fHat f k‖ ^ 2 := by
        dsimp only [μ, torusGFFMeasure]
        rw [show (fun ω => (wickSmeared (torusMass N m₀) K 1 f ω) ^ 2) = fun ω => wickSmeared (torusMass N m₀) K 1 f ω * wickSmeared (torusMass N m₀) K 1 f ω from funext fun _ => sq _, h1, h2]
        exact Finset.sum_nbij (fun p => p 0) (fun p hp => Fintype.mem_piFinset.mp hp 0)
          (fun _ _ _ _ h => funext fun i => by fin_cases i; exact h)
          (fun k hk => ⟨fun _ => k, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun _ => hk), rfl⟩) fun p _ => by simp
      rw [hsq]
      have hLm_le : ∀ k ∈ box2D K, (gffEig (torusMass N m₀) k)⁻¹ ≤ ((torusMass N m₀) ^ 2)⁻¹ := fun k _ =>
        inv_anti₀ (sq_pos_of_pos hNm) (by unfold gffEig; nlinarith [sq_nonneg (2 * Real.pi * (k.1 : ℝ)), sq_nonneg (2 * Real.pi * (k.2 : ℝ))])
      have hbes := bessel_unitSquare hf_meas (by positivity) hf_bd (box2D K)
      have hf_L2 : ∫ y in unitSquare, (f y) ^ 2 ≤ ((N : ℝ) ^ 2 * M) ^ 2 :=
        (setIntegral_mono_on ((integrableOn_const (C := ((N : ℝ) ^ 2 * M) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hf_meas.pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd y hy) 2))
          (integrableOn_const (C := ((N : ℝ) ^ 2 * M) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
          measurableSet_unitSquare fun y hy => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd y hy) 2).trans_eq (by simp [Measure.real_def])
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      calc ∑ k ∈ box2D K, (gffEig (torusMass N m₀) k)⁻¹ * ‖fHat f k‖ ^ 2
          ≤ ∑ k ∈ box2D K, ((torusMass N m₀) ^ 2)⁻¹ * ‖fHat f k‖ ^ 2 := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hLm_le k hk) (sq_nonneg _)
        _ = ((torusMass N m₀) ^ 2)⁻¹ * ∑ k ∈ box2D K, ‖fHat f k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ ((torusMass N m₀) ^ 2)⁻¹ * ∫ y in unitSquare, (f y) ^ 2 := mul_le_mul_of_nonneg_left hbes (by positivity)
        _ ≤ ((torusMass N m₀) ^ 2)⁻¹ * ((N : ℝ) ^ 2 * M) ^ 2 := mul_le_mul_of_nonneg_left hf_L2 (by positivity)
        _ = (N : ℝ) ^ 2 * (M / m₀) ^ 2 := by unfold torusMass; field_simp [hNpos.ne', hm₀.ne']
    have hLp := ((tendsto_wickSmearedLp (torusMass N m₀) hNm le_rfl hf_meas (by positivity) hf_bd).norm).pow 2
    have hmem_Φ : MemLp Φ 2 μ := (Lp.memLp _).ae_eq (phiSmeared_ae_eq (torusMass N m₀) hNm hf_meas (by positivity) hf_bd).symm
    have hEqLim : ‖wickSmearedLimit (torusMass N m₀) hNm le_rfl hf_meas (by positivity) hf_bd‖ ^ 2 = ∫ ω, (Φ ω) ^ 2 ∂μ := by
      have hto : wickSmearedLimit (torusMass N m₀) hNm le_rfl hf_meas (by positivity) hf_bd = hmem_Φ.toLp Φ :=
        Lp.ext ((phiSmeared_ae_eq (torusMass N m₀) hNm hf_meas (by positivity) hf_bd).symm.trans (MemLp.coeFn_toLp hmem_Φ).symm)
      rw [hto]; exact hnorm_sq hmem_Φ
    rw [hEqLim] at hLp
    exact le_of_tendsto (hLp.congr fun K => hnorm_sq (memLp_wickSmeared (torusMass N m₀) hNm K 1 hf_meas (by positivity) hf_bd 2 (by simp)))
      (Eventually.of_forall hL2_K)
  have hlaw_Φ : μ.map Φ = gaussianReal 0 v := by
    have hΦ_meas : Measurable Φ := measurable_phiSmeared (torusMass N m₀) hNm hf_meas (by positivity) hf_bd
    have : IsProbabilityMeasure (μ.map Φ) := Measure.isProbabilityMeasure_map hΦ_meas.aemeasurable
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map hΦ_meas.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable, charFun_gaussianReal]
    have htf_bd : ∀ y ∈ unitSquare, |(t * f y)| ≤ |t| * ((N : ℝ) ^ 2 * M) := fun y hy => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bd y hy) (abs_nonneg t)
    have hae_t : phiSmeared (torusMass N m₀) hNm (measurable_const.mul hf_meas) (by positivity) htf_bd =ᵐ[μ] fun ω => t * Φ ω := by
      have hLp_eq := wickSmearedLimit_const_mul hNm le_rfl t hf_meas (by positivity) hf_bd
      filter_upwards [phiSmeared_ae_eq (torusMass N m₀) hNm (measurable_const.mul hf_meas) (by positivity) htf_bd,
        phiSmeared_ae_eq (torusMass N m₀) hNm hf_meas (by positivity) hf_bd,
        Lp.coeFn_smul t (wickSmearedLimit (torusMass N m₀) hNm le_rfl hf_meas (by positivity) hf_bd)] with ω h1 h2 h3
      dsimp only [Φ]; rw [h1, hLp_eq, h3, Pi.smul_apply, smul_eq_mul, ← h2]
    have hint_cf : ∫ ω, Complex.exp (Complex.I * ((t * Φ ω : ℝ) : ℂ)) ∂μ = Complex.exp (-((t ^ 2 * ∫ ω, (Φ ω) ^ 2 ∂μ : ℝ) : ℂ) / 2) := by
      dsimp only [μ, torusGFFMeasure]
      rw [show ∫ ω, Complex.exp (Complex.I * ((t * Φ ω : ℝ) : ℂ)) ∂gffMeasure (torusMass N m₀) hNm =
          ∫ ω, Complex.exp (Complex.I * (phiSmeared (torusMass N m₀) hNm (measurable_const.mul hf_meas) (by positivity) htf_bd ω : ℂ)) ∂gffMeasure (torusMass N m₀) hNm from
          integral_congr_ae (hae_t.symm.mono fun ω hω => by dsimp only at hω ⊢; rw [hω]),
        integral_cexp_phiSmeared (torusMass N m₀) hNm (measurable_const.mul hf_meas) (by positivity) htf_bd]
      congr 1; congr 1; congr 1
      rw [show ∫ ω, (phiSmeared (torusMass N m₀) hNm (measurable_const.mul hf_meas) (by positivity) htf_bd ω) ^ 2 ∂gffMeasure (torusMass N m₀) hNm =
          ∫ ω, t ^ 2 * (Φ ω) ^ 2 ∂gffMeasure (torusMass N m₀) hNm from integral_congr_ae (hae_t.mono fun ω hω => by dsimp only at hω ⊢; rw [hω, mul_pow]),
        integral_const_mul]
    rw [show (fun x : GFFSample => Complex.exp ((t : ℂ) * (Φ x : ℂ) * Complex.I)) = fun ω => Complex.exp (Complex.I * ((t * Φ ω : ℝ) : ℂ)) from
      funext fun _ => by push_cast; ring_nf, hint_cf]
    simp only [Complex.ofReal_zero, mul_zero, v, Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
    congr 1; push_cast; ring
  have hi : Integrable (fun x : ℝ => Real.exp (2 * x)) (gaussianReal 0 v) := integrable_exp_mul_gaussianReal 2
  have hi_Φ : Integrable (fun ω => Real.exp (2 * Φ ω)) μ := by
    rw [← hlaw_Φ] at hi; exact (integrable_map_measure hi.1 (measurable_phiSmeared (torusMass N m₀) hNm hf_meas (by positivity) hf_bd).aemeasurable).mp hi
  have hmgf := mgf_gaussianReal hlaw_Φ 2
  unfold mgf at hmgf
  refine ⟨hi_Φ, ?_⟩
  rw [show ∫ ω, Real.exp (2 * Φ ω) ∂μ = Real.exp (2 * (v : ℝ)) by simpa [mul_comm, show (2 : ℝ) ^ 2 * (v : ℝ) / 2 = 2 * (v : ℝ) by ring] using hmgf]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **2D Exponential Chessboard Bound for Rescaled Double-Well `φ⁴₂` on a Unit Cell of `T²_{2^q}`:**
for any `q : ℕ`, `m, lam > 0`, `σ ≥ 2`, `a ∈ (1/2, 2]`, `b̃ ∈ [a, a + 1/1024]`, `hZ`, and bounded
measurable `h` supported on `[0, 2^{-q}]²` with `|h| ≤ M`,
`∫⁻ exp (φ((2^q)² h)) ∂dwMeasure ≤ exp (m²/(2 lam)) * √neuDwNelsonConst * exp ((1/600) σ²) * exp ((M/m₀)²)`,
completely independent of `q`. -/
theorem dw_chessboard_exp_phi_unitCell (q : ℕ) {m lam σ a bTilde : ℝ}
    (_hm : 0 < m) (_hlam : 0 < lam) (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024)
    (hZ : Real.exp (-(((2 ^ q : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 ^ q) dwRescaleMass) (torusMass_pos Nat.one_le_two_pow dwRescaleMass_pos)
        (((2 ^ q : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 ^ q : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 ^ q : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)))
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (hh_s1 : ∀ y ∈ unitSquare, ((2 ^ q : ℕ) : ℝ)⁻¹ < y.1 → h y = 0)
    (hh_s2 : ∀ y ∈ unitSquare, ((2 ^ q : ℕ) : ℝ)⁻¹ < y.2 → h y = 0) :
    have hNm0 : 0 < torusMass (2 ^ q) dwRescaleMass := torusMass_pos Nat.one_le_two_pow dwRescaleMass_pos
    have hlamN : 0 < ((2 ^ q : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2)) := by positivity
    let f : ℝ × ℝ → ℝ := fun y => ((2 ^ q : ℕ) : ℝ) ^ 2 * h y
    let hf_meas : Measurable f := hh_meas.const_mul _
    let hf_bd : ∀ y ∈ unitSquare, |f y| ≤ ((2 ^ q : ℕ) : ℝ) ^ 2 * M := fun y hy => by
      dsimp only [f]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hh_bd y hy) (sq_nonneg _)
    ∫⁻ ω, ENNReal.ofReal (Real.exp (phiSmeared (torusMass (2 ^ q) dwRescaleMass) hNm0 hf_meas (by positivity) hf_bd ω))
      ∂dwMeasure (torusMass (2 ^ q) dwRescaleMass) hNm0 (((2 ^ q : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
        (((2 ^ q : ℕ) : ℝ) ^ 2 * bTilde) (((2 ^ q : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)) ≤
      ENNReal.ofReal (Real.exp (m ^ 2 / (2 * lam)) * Real.sqrt neuDwNelsonConst *
        Real.exp ((1 / 600 : ℝ) * σ ^ 2) * Real.exp ((M / dwRescaleMass) ^ 2)) := by
  intro hNm0 hlamN f hf_meas hf_bd
  let N : ℕ := 2 ^ q
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  let lamTilde : ℝ := a / (2 * σ ^ 2)
  let cTilde : ℝ := a * σ ^ 2 / 2
  let μ := dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) hlamN ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde)
  let c : ℝ := (N : ℝ) ^ 2
  have hc0 : 0 ≤ c := sq_nonneg _
  have hscale_ae : ∀ (v : ℝ × ℝ → ℝ) (hv_m : Measurable v) (hv_bd : ∀ y ∈ unitSquare, |v y| ≤ M),
      phiSmeared (torusMass N dwRescaleMass) hNm0 (hv_m.const_mul c) (mul_nonneg hc0 hM)
        (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hv_bd y hy) hc0) =ᵐ[gffMeasure (torusMass N dwRescaleMass) hNm0]
      fun ω => c * (wickSmearedLimit (torusMass N dwRescaleMass) hNm0 le_rfl hv_m hM hv_bd : GFFSample → ℝ) ω := fun v hv_m hv_bd => by
    have hLp : wickSmearedLimit (torusMass N dwRescaleMass) hNm0 le_rfl (hv_m.const_mul c) (mul_nonneg hc0 hM)
        (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hv_bd y hy) hc0) =
        c • wickSmearedLimit (torusMass N dwRescaleMass) hNm0 le_rfl hv_m hM hv_bd := by
      simpa [abs_of_nonneg hc0] using wickSmearedLimit_const_mul hNm0 le_rfl c hv_m hM hv_bd
    filter_upwards [phiSmeared_ae_eq _ _ _ _ _, Lp.coeFn_smul c (wickSmearedLimit _ _ le_rfl hv_m hM hv_bd)] with ω h1 h2
    rw [h1, hLp, h2, Pi.smul_apply, smul_eq_mul]
  have h1d : ∀ (r : ℕ) (u : ℝ × ℝ → ℝ) (hu_m : Measurable u) (hu_bd : ∀ y ∈ unitSquare, |u y| ≤ M)
      (hu_s1 : ∀ y ∈ unitSquare, ((2 ^ r : ℕ) : ℝ)⁻¹ < y.1 → u y = 0),
      ∃ (u' : ℝ × ℝ → ℝ) (hu'_m : Measurable u') (hu'_bd : ∀ y ∈ unitSquare, |u' y| ≤ M),
        (∀ b0 : ℝ, (∀ y ∈ unitSquare, b0 < y.2 → u y = 0) → ∀ y ∈ unitSquare, b0 < y.2 → u' y = 0) ∧
        (∫⁻ ω, ENNReal.ofReal (Real.exp (phiSmeared (torusMass N dwRescaleMass) hNm0 (hu_m.const_mul c) (mul_nonneg hc0 hM)
          (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hu_bd y hy) hc0) ω)) ∂μ) ^ (2 ^ r) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (phiSmeared (torusMass N dwRescaleMass) hNm0 (hu'_m.const_mul c) (mul_nonneg hc0 hM)
          (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hu'_bd y hy) hc0) ω)) ∂μ := by
    intro r; induction r with
    | zero => intro u hu_m hu_bd _; exact ⟨u, hu_m, hu_bd, fun _ h' => h', by simp⟩
    | succ s ih =>
      intro u hu_m hu_bd hu_s1
      let w : ℝ := ((2 ^ (s + 1) : ℕ) : ℝ)⁻¹
      have hw0 : 0 < w := by dsimp [w]; positivity
      have hw2 : w ≤ 1 / 2 := by
        dsimp [w]; rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        exact_mod_cast (show 2 ≤ 2 ^ (s + 1) from calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
      let ud := doubleAxis1 w u
      have hud_m : Measurable ud := measurable_doubleAxis1 w hu_m
      have hud_bd : ∀ y ∈ unitSquare, |ud y| ≤ M := abs_doubleAxis1_le hw0.le (by linarith) hu_bd
      have hud_s1 : ∀ y ∈ unitSquare, ((2 ^ s : ℕ) : ℝ)⁻¹ < y.1 → ud y = 0 := fun y hy hy1 =>
        doubleAxis1_support hw0.le hu_s1 hy (by
          have heq : 2 * w = ((2 ^ s : ℕ) : ℝ)⁻¹ := by dsimp [w]; rw [pow_succ]; push_cast; field_simp
          linarith)
      obtain ⟨u', hu'_m, hu'_bd, hu'_s2, hpow_s⟩ := ih ud hud_m hud_bd hud_s1
      refine ⟨u', hu'_m, hu'_bd, fun b0 hb0 => hu'_s2 b0 (fun y hy hy2 => doubleAxis1_support_snd hb0 hw0.le (by linarith) hy hy2), ?_⟩
      let pt : PosTimeTest :=
        ⟨fun y => c * u y, hu_m.const_mul c, c * M, mul_nonneg hc0 hM,
          fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hu_bd y hy) hc0,
          fun y hy hy1 => by rw [hu_s1 y hy (lt_of_le_of_lt hw2 hy1), mul_zero]⟩
      have hX_pos : InPosTimeL2Closure (torusMass N dwRescaleMass) hNm0
          (phiSmeared (torusMass N dwRescaleMass) hNm0 pt.measurable pt.bound_nonneg pt.abs_le) := by
        simpa [phiSmearedPos, pow_one] using inPosTimeL2Closure_phiSmearedPos_pow (torusMass N dwRescaleMass) hNm0 pt 1
      have hstep := dw_lintegral_exp_wickLimit_double hNm0 hlamN ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde)
        c hw0 hw2 hu_m hM hu_bd hu_s1 _ (measurable_phiSmeared _ _ _ _ _) hX_pos (hscale_ae u hu_m hu_bd)
        _ (hscale_ae ud hud_m hud_bd)
      rw [pow_succ', pow_mul]
      exact (pow_le_pow_left' hstep (2 ^ s)).trans hpow_s
  obtain ⟨h₁, hh₁_m, hh₁_bd, hh₁_s2, hpow₁⟩ := h1d q h hh_meas hh_bd hh_s1
  have hh₁_s2' := hh₁_s2 ((2 ^ q : ℕ) : ℝ)⁻¹ hh_s2
  let h₁s : ℝ × ℝ → ℝ := fun y => h₁ (y.2, y.1)
  have hh₁s_m : Measurable h₁s := hh₁_m.comp measurable_swap
  have hh₁s_bd : ∀ y ∈ unitSquare, |h₁s y| ≤ M := fun y hy => hh₁_bd _ ⟨hy.2, hy.1⟩
  have hh₁s_s1 : ∀ y ∈ unitSquare, ((2 ^ q : ℕ) : ℝ)⁻¹ < y.1 → h₁s y = 0 := fun y hy hy1 => hh₁_s2' _ ⟨hy.2, hy.1⟩ hy1
  obtain ⟨h₂, hh₂_m, hh₂_bd, _, hpow₂⟩ := h1d q h₁s hh₁s_m hh₁s_bd hh₁s_s1
  have hswap_eq := dw_lintegral_exp_wickLimit_swap hNm0 hlamN ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde)
    c hh₁_m hM hh₁_bd _ _ (hscale_ae h₁ hh₁_m hh₁_bd) (hscale_ae h₁s hh₁s_m hh₁s_bd)
  -- Final full-torus integral bound via Cauchy–Schwarz + `torus_dw_nelson_2_le` + `torusGFF_exp_two_phiSmeared_le`
  let Φ₂ := phiSmeared (torusMass N dwRescaleMass) hNm0 (hh₂_m.const_mul c) (mul_nonneg hc0 hM)
    (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hh₂_bd y hy) hc0)
  have hnel2 := torus_dw_nelson_2_le hN1 hσ ha_lo ha_hi hb_lo hb_hi
  have hmgf2 := torusGFF_exp_two_phiSmeared_le hN1 dwRescaleMass_pos hh₂_m hM hh₂_bd
  let ν := gffMeasure (torusMass N dwRescaleMass) hNm0
  let G : GFFSample → ℝ := fun ω => Real.exp (-dwAction (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω)
  let H : GFFSample → ℝ := fun ω => Real.exp (Φ₂ ω)
  have hG_L2 : MemLp G 2 ν :=
    (memLp_two_iff_integrable_sq (Real.continuous_exp.measurable.comp (measurable_dwAction _ _ _ _ _).neg).aestronglyMeasurable).mpr
      (hnel2.1.congr (Eventually.of_forall fun ω => by dsimp only [G, Function.comp_apply, Pi.neg_apply]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring))
  have hH_L2 : MemLp H 2 ν :=
    (memLp_two_iff_integrable_sq (Real.continuous_exp.measurable.comp (measurable_phiSmeared _ _ _ _ _)).aestronglyMeasurable).mpr
      (hmgf2.1.congr (Eventually.of_forall fun ω => by dsimp only [H, Φ₂, Function.comp_apply]; rw [← Real.exp_nat_mul]; push_cast; rfl))
  have hnorm_sq : ∀ {F : GFFSample → ℝ} (hF : MemLp F 2 ν), ‖hF.toLp F‖ ^ 2 = ∫ ω, (F ω) ^ 2 ∂ν := fun {F} hF => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hF.coeFn_toLp.mono fun ω hω => by dsimp only; rw [hω, RCLike.inner_apply, conj_trivial, sq])
  have hcs : ∫ ω, G ω * H ω ∂ν ≤ Real.sqrt (∫ ω, (G ω) ^ 2 ∂ν) * Real.sqrt (∫ ω, (H ω) ^ 2 ∂ν) := by
    have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (hG_L2.toLp G) (hH_L2.toLp H))
    have hin : inner ℝ (hG_L2.toLp G) (hH_L2.toLp H) = ∫ ω, G ω * H ω ∂ν := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hG_L2.coeFn_toLp, hH_L2.coeFn_toLp] with ω ha hb
      rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hin, ← Real.sqrt_sq (norm_nonneg (hG_L2.toLp G)), ← Real.sqrt_sq (norm_nonneg (hH_L2.toLp H)),
      hnorm_sq hG_L2, hnorm_sq hH_L2] at h1
    exact h1
  have hsqrt_pow : ∀ (x : ℝ) (n : ℕ), 0 ≤ x → Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := fun x n hx => by
    induction n with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx r), ih]
  have hGH_le : ∫ ω, G ω * H ω ∂ν ≤ (Real.sqrt neuDwNelsonConst * Real.exp ((1 / 600 : ℝ) * σ ^ 2) * Real.exp ((M / dwRescaleMass) ^ 2)) ^ (N ^ 2) := by
    have hG2 : ∫ ω, (G ω) ^ 2 ∂ν ≤ (neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2)) ^ (N ^ 2) := by
      refine (integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [G]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)).trans_le hnel2.2
    have hH2 : ∫ ω, (H ω) ^ 2 ∂ν ≤ Real.exp (2 * ((N : ℝ) ^ 2 * (M / dwRescaleMass) ^ 2)) := by
      refine (integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [H, Φ₂]; rw [← Real.exp_nat_mul]; push_cast; rfl)).trans_le hmgf2.2
    calc ∫ ω, G ω * H ω ∂ν
        ≤ Real.sqrt ((neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2)) ^ (N ^ 2)) *
            Real.sqrt (Real.exp (2 * ((N : ℝ) ^ 2 * (M / dwRescaleMass) ^ 2))) :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hG2) (Real.sqrt_le_sqrt hH2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (Real.sqrt neuDwNelsonConst * Real.exp ((1 / 600 : ℝ) * σ ^ 2) * Real.exp ((M / dwRescaleMass) ^ 2)) ^ (N ^ 2) := by
          rw [hsqrt_pow _ _ (mul_nonneg neuDwNelsonConst_pos.le (Real.exp_pos _).le),
            Real.sqrt_mul neuDwNelsonConst_pos.le, ← Real.exp_half, ← Real.exp_half,
            show 2 * ((N : ℝ) ^ 2 * (M / dwRescaleMass) ^ 2) / 2 = ((N ^ 2 : ℕ) : ℝ) * (M / dwRescaleMass) ^ 2 by push_cast; ring,
            Real.exp_nat_mul, ← mul_pow,
            show (1 / 300 : ℝ) * σ ^ 2 / 2 = (1 / 600 : ℝ) * σ ^ 2 by ring]
  have hZinv : (dwPartition (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde))⁻¹ ≤
      (Real.exp (m ^ 2 / (2 * lam))) ^ (N ^ 2) := by
    have h1 := inv_anti₀ (Real.exp_pos _) hZ
    refine h1.trans_eq ?_; rw [← Real.exp_neg, neg_neg, ← Real.exp_nat_mul]; congr 1; dsimp only [N]; push_cast; ring
  have hfinal_bd : ∫⁻ ω, ENNReal.ofReal (Real.exp (Φ₂ ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (m ^ 2 / (2 * lam)) * Real.sqrt neuDwNelsonConst *
        Real.exp ((1 / 600 : ℝ) * σ ^ 2) * Real.exp ((M / dwRescaleMass) ^ 2)) ^ (N ^ 2) := by
    dsimp only [μ, dwMeasure]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun ω => ENNReal.ofReal (Real.exp (-dwAction (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) ω))
        from ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_dwAction _ _ _ _ _).neg))
      (show Measurable fun ω => ENNReal.ofReal (Real.exp (Φ₂ ω))
        from ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_phiSmeared _ _ _ _ _)))]
    have hrew : ∫⁻ ω, ENNReal.ofReal (G ω) * ENNReal.ofReal (H ω) ∂ν = ENNReal.ofReal (∫ ω, G ω * H ω ∂ν) := by
      have hGH_int : Integrable (fun ω => G ω * H ω) ν := hG_L2.integrable_mul hH_L2
      rw [lintegral_congr fun ω => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm,
        ← ofReal_integral_eq_lintegral_ofReal hGH_int (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    change ENNReal.ofReal (dwPartition (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * lamTilde) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde))⁻¹ *
        ∫⁻ ω, ENNReal.ofReal (G ω) * ENNReal.ofReal (H ω) ∂ν ≤ _
    rw [hrew, ← ENNReal.ofReal_mul (inv_nonneg.mpr (dwPartition_pos _ hNm0 hlamN _ _).le),
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ Real.exp (m ^ 2 / (2 * lam)) * Real.sqrt neuDwNelsonConst *
        Real.exp ((1 / 600 : ℝ) * σ ^ 2) * Real.exp ((M / dwRescaleMass) ^ 2))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (Real.exp (m ^ 2 / (2 * lam))) ^ (N ^ 2) *
            (Real.sqrt neuDwNelsonConst * Real.exp ((1 / 600 : ℝ) * σ ^ 2) * Real.exp ((M / dwRescaleMass) ^ 2)) ^ (N ^ 2) :=
          mul_le_mul hZinv hGH_le (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  refine ennreal_pow_le_pow_imp_dw (n := N ^ 2) (by positivity) ?_
  have hexp : N ^ 2 = (2 ^ q) * (2 ^ q) := sq _
  conv_lhs => rw [hexp, pow_mul]
  exact ((pow_le_pow_left' hpow₁ (2 ^ q)).trans (by rw [hswap_eq]; exact hpow₂)).trans hfinal_bd

/-! ### 3. Volume-Uniform Exponential, Second-Moment, and Fourth-Moment Bounds on `φ̄_{0,0}` -/

/-- Uniform prefactor `exp (m²/(2 lam)) * √neuDwNelsonConst * exp (1 / m₀²)` for unit-cell MGF. -/
def dwCellExpConst (m lam : ℝ) : ℝ :=
  Real.exp (m ^ 2 / (2 * lam)) * Real.sqrt neuDwNelsonConst * Real.exp ((1 / dwRescaleMass) ^ 2)

theorem dwCellExpConst_pos (m lam : ℝ) : 0 < dwCellExpConst m lam := by
  unfold dwCellExpConst
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr neuDwNelsonConst_pos)) (Real.exp_pos _)

/-- **Unit-Cell Exponential, Second-Moment, and Fourth-Moment Bounds on `T²_{2^q}`:**
for any `q : ℕ`, `σ ≥ 2`, `a ∈ (1/2, 2]`, `b̃ ∈ [a, a + 1/1024]`, `hZ`, the unit-cell average
`φ̄_{0,0}` satisfies `∫ exp (±φ̄_{0,0}) ≤ dwCellExpConst m lam * exp ((1/600) σ²)`,
`∫ φ̄_{0,0}² ≤ 4 * dwCellExpConst m lam * exp ((1/600) σ²)`, and
`∫ φ̄_{0,0}⁴ ≤ 48 * dwCellExpConst m lam * exp ((1/600) σ²)`. -/
theorem dw_cellAvg0_moments_le (q : ℕ) {m lam σ a bTilde : ℝ}
    (hm : 0 < m) (hlam : 0 < lam) (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024)
    (hZ : Real.exp (-(((2 ^ q : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 ^ q) dwRescaleMass) (torusMass_pos Nat.one_le_two_pow dwRescaleMass_pos)
        (((2 ^ q : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 ^ q : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 ^ q : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2))) :
    have hNm0 : 0 < torusMass (2 ^ q) dwRescaleMass := torusMass_pos Nat.one_le_two_pow dwRescaleMass_pos
    have hlamN : 0 < ((2 ^ q : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2)) := by positivity
    let μ := dwMeasure (torusMass (2 ^ q) dwRescaleMass) hNm0 (((2 ^ q : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) hlamN
      (((2 ^ q : ℕ) : ℝ) ^ 2 * bTilde) (((2 ^ q : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2))
    let X : GFFSample → ℝ := cellAvgRep (2 ^ q) Nat.one_le_two_pow dwRescaleMass dwRescaleMass_pos 0 0
    (Integrable (fun ω => (X ω) ^ 2) μ ∧
      ∫ ω, (X ω) ^ 2 ∂μ ≤ 4 * dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2)) ∧
    (Integrable (fun ω => (X ω) ^ 4) μ ∧
      ∫ ω, (X ω) ^ 4 ∂μ ≤ 48 * dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2)) := by
  intro hNm0 hlamN μ X
  let N : ℕ := 2 ^ q
  let h0 : ℝ × ℝ → ℝ := fun y =>
    if 0 ≤ y.1 ∧ y.1 ≤ (N : ℝ)⁻¹ ∧ 0 ≤ y.2 ∧ y.2 ≤ (N : ℝ)⁻¹ then 1 else 0
  have hh0_m : Measurable h0 := Measurable.ite
    ((measurableSet_Ici.preimage measurable_fst).inter ((measurableSet_Iic.preimage measurable_fst).inter
      ((measurableSet_Ici.preimage measurable_snd).inter (measurableSet_Iic.preimage measurable_snd))))
    measurable_const measurable_const
  have hh0_bd : ∀ y ∈ unitSquare, |h0 y| ≤ 1 := fun y _ => by dsimp [h0]; split_ifs <;> norm_num
  have hh0_s1 : ∀ y ∈ unitSquare, (N : ℝ)⁻¹ < y.1 → h0 y = 0 := fun y _ hy => by dsimp [h0]; rw [if_neg]; intro h; linarith [h.2.1]
  have hh0_s2 : ∀ y ∈ unitSquare, (N : ℝ)⁻¹ < y.2 → h0 y = 0 := fun y _ hy => by dsimp [h0]; rw [if_neg]; intro h; linarith [h.2.2.2]
  have hcb_pos := dw_chessboard_exp_phi_unitCell q hm hlam hσ ha_lo ha_hi hb_lo hb_hi hZ hh0_m zero_le_one hh0_bd hh0_s1 hh0_s2
  have hcell_eq : (fun y => (N : ℝ) ^ 2 * h0 y) = cellInd N 0 0 := funext fun y => by
    unfold cellInd; dsimp only [h0]; simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]; split_ifs <;> ring
  have hae_pos : phiSmeared (torusMass N dwRescaleMass) hNm0 (hh0_m.const_mul _) (mul_nonneg (sq_nonneg (N : ℝ)) zero_le_one)
      (fun y hy => by rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]; exact mul_le_mul_of_nonneg_left (hh0_bd y hy) (sq_nonneg (N : ℝ))) =ᵐ[μ] X := by
    refine ae_dw_of_ae_gff hNm0 hlamN ?_
    have hlim := wickSmearedLimit_ae_eq_of_ae_test hNm0 le_rfl (hh0_m.const_mul _) (measurable_cellInd N 0 0)
      (mul_nonneg (sq_nonneg (N : ℝ)) zero_le_one) (sq_nonneg (N : ℝ))
      (fun y hy => by rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]; exact mul_le_mul_of_nonneg_left (hh0_bd y hy) (sq_nonneg (N : ℝ)))
      (fun y _ => abs_cellInd_le N 0 0 y) (Eventually.of_forall fun y => congrFun hcell_eq y)
    filter_upwards [phiSmeared_ae_eq (torusMass N dwRescaleMass) hNm0 (hh0_m.const_mul _) (mul_nonneg (sq_nonneg (N : ℝ)) zero_le_one) _,
      wickLimitRep_ae_eq (torusMass N dwRescaleMass) hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y)] with ω h1 h2
    change _ = wickLimitRep _ _ _ _ _ _ ω
    rw [h1, hlim, ← h2]
  have hCeq : Real.exp (m ^ 2 / (2 * lam)) * Real.sqrt neuDwNelsonConst * Real.exp ((1 / 600 : ℝ) * σ ^ 2) *
      Real.exp ((1 / dwRescaleMass) ^ 2) = dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by
    unfold dwCellExpConst; ring
  have hlint_pos : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂μ ≤
      ENNReal.ofReal (dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2)) := by
    rw [← hCeq]
    refine (lintegral_congr_ae (hae_pos.symm.mono fun ω hω => congrArg (fun t => ENNReal.ofReal (Real.exp t)) hω)).trans_le ?_
    exact hcb_pos
  have hint_pos : Integrable (fun ω => Real.exp (X ω)) μ ∧
      ∫ ω, Real.exp (X ω) ∂μ ≤ dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by
    have hi : Integrable (fun ω => Real.exp (X ω)) μ := by
      refine ⟨(Real.continuous_exp.measurable.comp (measurable_cellAvgRep _ _ _ _ _ _)).aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      rw [lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
      exact hlint_pos.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hi, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint_pos
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (dwCellExpConst_pos m lam).le (Real.exp_pos _).le)).mp hlint_pos
  have hae_neg : (fun ω => X (gffNeg ω)) =ᵐ[μ] fun ω => -X ω := by
    refine ae_dw_of_ae_gff hNm0 hlamN ?_
    have h1 := wickSmearedLimit_comp_mp hNm0 le_rfl gffNegEquiv (measurePreserving_gffNeg _ hNm0)
      (measurable_cellInd N 0 0) ((measurable_cellInd N 0 0).const_mul (-1)) (sq_nonneg _) (sq_nonneg (N : ℝ))
      (fun y _ => abs_cellInd_le N 0 0 y) (fun y _ => by rw [abs_mul, abs_neg, abs_one, one_mul]; exact abs_cellInd_le N 0 0 y)
      (fun K ω => by
        change wickSmeared _ K 1 _ (gffNeg ω) = _
        rw [wickSmeared_neg_one]; unfold wickSmeared; rw [← integral_neg]
        exact setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by simp only [wickPoly_one]; ring)
    have hcm := wickSmearedLimit_const_mul hNm0 le_rfl (-1) (measurable_cellInd N 0 0) (sq_nonneg _) (fun y _ => abs_cellInd_le N 0 0 y)
    filter_upwards [(measurePreserving_gffNeg _ hNm0).quasiMeasurePreserving.ae
        (wickLimitRep_ae_eq _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg _) (fun y _ => abs_cellInd_le N 0 0 y)),
      h1, wickLimitRep_ae_eq _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg _) (fun y _ => abs_cellInd_le N 0 0 y),
      Lp.coeFn_smul (-1 : ℝ) (wickSmearedLimit _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg _) (fun y _ => abs_cellInd_le N 0 0 y))] with ω a1 a2 a3 a4
    change wickLimitRep _ _ _ _ _ _ (gffNeg ω) = -wickLimitRep _ _ _ _ _ _ ω
    rw [a1]; have a2' : (wickSmearedLimit _ hNm0 le_rfl _ _ _ : GFFSample → ℝ) (gffNeg ω) = _ := a2
    rw [a2']; have hcm' : wickSmearedLimit _ hNm0 le_rfl ((measurable_cellInd N 0 0).const_mul (-1)) (sq_nonneg (N : ℝ))
        (fun y _ => by rw [abs_mul, abs_neg, abs_one, one_mul]; exact abs_cellInd_le N 0 0 y) =
        (-1 : ℝ) • wickSmearedLimit _ hNm0 le_rfl (measurable_cellInd N 0 0) (sq_nonneg _) (fun y _ => abs_cellInd_le N 0 0 y) := by
      simpa only [abs_neg, abs_one, one_mul] using hcm
    rw [hcm', a4, Pi.smul_apply, smul_eq_mul, neg_one_mul, ← a3]
  have hint_neg : Integrable (fun ω => Real.exp (-X ω)) μ ∧
      ∫ ω, Real.exp (-X ω) ∂μ ≤ dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by
    have hcomp := measurePreserving_gffNeg_dw (torusMass N dwRescaleMass) hNm0 hlamN
      (((2 ^ q : ℕ) : ℝ) ^ 2 * bTilde) (((2 ^ q : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2))
    have hi : Integrable (fun ω => Real.exp (-X ω)) μ :=
      ((hcomp.integrable_comp_emb gffNegEquiv.measurableEmbedding).mpr hint_pos.1).congr
        (hae_neg.mono fun ω hω => by dsimp only [Function.comp_apply] at hω ⊢; rw [hω])
    refine ⟨hi, ?_⟩
    rw [show ∫ ω, Real.exp (-X ω) ∂μ = ∫ ω, Real.exp (X (gffNeg ω)) ∂μ from
        integral_congr_ae (hae_neg.symm.mono fun ω hω => by dsimp only at hω ⊢; rw [hω]),
      hcomp.integral_comp gffNegEquiv.measurableEmbedding (fun ω => Real.exp (X ω))]
    exact hint_pos.2
  have hsum_int : Integrable (fun ω => Real.exp (X ω) + Real.exp (-X ω)) μ := hint_pos.1.add hint_neg.1
  have hsum_bd : ∫ ω, (Real.exp (X ω) + Real.exp (-X ω)) ∂μ ≤ 2 * dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by
    rw [integral_add hint_pos.1 hint_neg.1]; linarith [hint_pos.2, hint_neg.2]
  have hpow_le : ∀ (n : ℕ) (t : ℝ), |t| ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t + Real.exp (-t) := fun n t => by
    have h1 := Real.pow_div_factorial_le_exp |t| (abs_nonneg t) n
    have h2 : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-t)]
      · rw [abs_of_nonpos ht]; linarith [Real.exp_pos t]
    exact h1.trans h2
  have h2_pt : ∀ ω, (X ω) ^ 2 ≤ 2 * (Real.exp (X ω) + Real.exp (-X ω)) := fun ω => by
    have h1 := hpow_le 2 (X ω); rw [sq_abs, show (Nat.factorial 2 : ℝ) = 2 by norm_num] at h1; linarith
  have h4_pt : ∀ ω, (X ω) ^ 4 ≤ 24 * (Real.exp (X ω) + Real.exp (-X ω)) := fun ω => by
    have h1 := hpow_le 4 (X ω)
    rw [show |X ω| ^ 4 = (X ω) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
      show (Nat.factorial 4 : ℝ) = 24 by norm_num] at h1
    linarith
  have hi2 : Integrable (fun ω => (X ω) ^ 2) μ := (hsum_int.const_mul 2).mono'
    ((measurable_cellAvgRep _ _ _ _ _ _).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h2_pt ω)
  have hi4 : Integrable (fun ω => (X ω) ^ 4) μ := (hsum_int.const_mul 24).mono'
    ((measurable_cellAvgRep _ _ _ _ _ _).pow_const 4).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h4_pt ω)
  refine ⟨⟨hi2, ?_⟩, ⟨hi4, ?_⟩⟩
  · calc ∫ ω, (X ω) ^ 2 ∂μ ≤ ∫ ω, 2 * (Real.exp (X ω) + Real.exp (-X ω)) ∂μ := integral_mono hi2 (hsum_int.const_mul 2) h2_pt
      _ = 2 * ∫ ω, (Real.exp (X ω) + Real.exp (-X ω)) ∂μ := integral_const_mul _ _
      _ ≤ 4 * dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by linarith
  · calc ∫ ω, (X ω) ^ 4 ∂μ ≤ ∫ ω, 24 * (Real.exp (X ω) + Real.exp (-X ω)) ∂μ := integral_mono hi4 (hsum_int.const_mul 24) h4_pt
      _ = 24 * ∫ ω, (Real.exp (X ω) + Real.exp (-X ω)) ∂μ := integral_const_mul _ _
      _ ≤ 48 * dwCellExpConst m lam * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by linarith

end

end SymmetryPhysics.QFT2D.Phi42D
