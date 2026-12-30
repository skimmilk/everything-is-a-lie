/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.NeumannMartingaleCutoff

/-!
# Continuum `T²_L` Double-Well + Cell-Barrier Martingale Conditioning Inequality

Proves `torus_dw_barrier_martingale_le`: for any `L ≥ 1`, `m > 0`, `lam > 0`, `b c σ : ℝ`,
`s ≥ 0`, and any single-cell uniform Neumann exponential bound `B > 0`, the continuum periodic
`T²_L` GFF expectation satisfies:
`∫ exp (-(dwAction (torusMass L m) (L² lam) (L² b) (L² c) ω + s ∑_j ((cellAvgRep L hL m j ω)² - σ²/4))) ∂torusGFFMeasure ≤ (exp (s / m²) * B)^{L²}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Product-Neumann upper bound at fixed `(N, K)`. -/
private lemma dw_martingale_K_bound {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    (lam b c : ℝ) {s : ℝ} (hs : 0 ≤ s) (σ : ℝ) (N K : ℕ) {B : ℝ} (_hB : 0 < B)
    (hsingle : Integrable (fun ω => Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω -
        b * neuWick m K 2 (fun _ => 1) ω + c + s * ((2 * ω (0, 0)) ^ 2 - σ ^ 2 / 4)))) (gffMeasure (2 * m) (by positivity)) ∧
      ∫ ω, Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω -
        b * neuWick m K 2 (fun _ => 1) ω + c + s * ((2 * ω (0, 0)) ^ 2 - σ ^ 2 / 4))) ∂gffMeasure (2 * m) (by positivity) ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-dwCellFK L m lam b c s σ N K ω)) ∂torusGFFMeasure L hL m hm ≤
      ENNReal.ofReal ((Real.exp (s / m ^ 2) * B) ^ (L ^ 2)) := by
  have h2m : 0 < 2 * m := by positivity
  let μ₁ := torusGFFMeasure L hL m hm
  let ν := stdGaussianPi (NeuIdx L K)
  obtain ⟨S, hS⟩ := psd_exists_sqrt (periodic_le_neumann_psd hm hL N K)
  let μ₂ : Measure ((Fin L × Fin L) → GFFSample) := Measure.pi fun _ => gffMeasure (2 * m) h2m
  let W : ((Fin L × Fin L) → GFFSample) → NeuIdx L K → ℝ := fun η α => 2 * η α.1 ((α.2.1.1 : ℤ), (α.2.2.1 : ℤ))
  let Φ : (NeuIdx L K → ℝ) → ℝ := fun v => ∑ j : Fin L × Fin L,
    ((∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x) -
      b * wickPoly 2 (neuVar m K x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x) + c)) +
      s * ((v (j, (0, 0))) ^ 2 - σ ^ 2 / 4))
  have hΦ_cont : Continuous Φ := by
    refine continuous_finsetSum Finset.univ fun j _ => Continuous.add ?_ (by fun_prop)
    have hc_int : Continuous (Function.uncurry fun (v : NeuIdx L K → ℝ) (x : ℝ × ℝ) =>
        lam * wickPoly 4 (neuVar m K x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x) -
        b * wickPoly 2 (neuVar m K x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x) + c) := by
      have hphi_c : Continuous fun p : (NeuIdx L K → ℝ) × (ℝ × ℝ) =>
          ∑ n : Fin (K + 1) × Fin (K + 1), p.1 (j, n) * cos2D (n.1.1, n.2.1) p.2 :=
        continuous_finsetSum _ fun n _ => ((continuous_apply (j, n)).comp continuous_fst).mul ((continuous_cos2D _).comp continuous_snd)
      have hv_c : Continuous fun p : (NeuIdx L K → ℝ) × (ℝ × ℝ) => neuVar m K p.2 :=
        (continuous_neuVar m K).comp continuous_snd
      exact ((continuous_const.mul ((continuous_wickPoly_twoArg 4).comp (hv_c.prodMk hphi_c))).sub
        (continuous_const.mul ((continuous_wickPoly_twoArg 2).comp (hv_c.prodMk hphi_c)))).add continuous_const
    exact continuous_parametric_integral_of_continuous hc_int (isCompact_Icc.prod isCompact_Icc)
  have hX_meas : Measurable (dwCellX L N K) := measurable_pi_lambda _ fun α =>
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  have hY_meas : Measurable (fun z : NeuIdx L K → ℝ => S *ᵥ z) := measurable_pi_lambda _ fun α =>
    Finset.measurable_sum Finset.univ fun β' _ => measurable_const.mul (measurable_pi_apply β')
  have hW_meas : Measurable W := measurable_pi_lambda _ fun α =>
    measurable_const.mul ((measurable_pi_apply _).comp (measurable_pi_apply α.1))
  have hΦ_W : ∀ η : (Fin L × Fin L) → GFFSample,
      Real.exp (-Φ (W η)) = ∏ j : Fin L × Fin L,
        Real.exp (-(lam * neuWick m K 4 (fun _ => 1) (η j) - b * neuWick m K 2 (fun _ => 1) (η j) + c +
          s * ((2 * η j (0, 0)) ^ 2 - σ ^ 2 / 4))) := fun η => by
    dsimp only [Φ]; rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    refine congrArg Real.exp (Finset.sum_congr rfl fun j _ => congrArg Neg.neg ?_)
    have hphi_eq : ∀ x, ∑ n : Fin (K + 1) × Fin (K + 1), W η (j, n) * cos2D (n.1.1, n.2.1) x = phiNeu K (η j) x := fun x => by
      unfold phiNeu linMode
      refine Finset.sum_nbij (fun n : Fin (K + 1) × Fin (K + 1) => ((n.1.1 : ℤ), (n.2.1 : ℤ)))
        (fun n _ => by simp [natBox2D]; exact ⟨Nat.le_of_lt_succ n.1.isLt, Nat.le_of_lt_succ n.2.isLt⟩)
        (fun a _ b _ h => by rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (Fin.ext (Int.ofNat.inj h1)) (Fin.ext (Int.ofNat.inj h2)))
        (fun k hk => by
          simp only [Finset.mem_coe, natBox2D, Finset.mem_product, Finset.mem_Icc] at hk
          exact ⟨(⟨k.1.toNat, by omega⟩, ⟨k.2.toNat, by omega⟩), Finset.mem_coe.mpr (Finset.mem_univ _),
            Prod.ext (Int.toNat_of_nonneg hk.1.1) (Int.toNat_of_nonneg hk.2.1)⟩)
        fun n _ => by simp [W]; ring
    simp_rw [hphi_eq]
    have hphi_c : Continuous (phiNeu K (η j)) := continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_cos2D _)).mul continuous_const
    have hcw : ∀ d, Continuous (fun x => wickPoly d (neuVar m K x) (phiNeu K (η j) x)) := fun d =>
      (continuous_wickPoly_twoArg d).comp ((continuous_neuVar m K).prodMk hphi_c)
    have hi4 : IntegrableOn (fun x => lam * wickPoly 4 (neuVar m K x) (phiNeu K (η j) x)) unitSquare volume :=
      (continuous_const.mul (hcw 4)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi2 : IntegrableOn (fun x => b * wickPoly 2 (neuVar m K x) (phiNeu K (η j) x)) unitSquare volume :=
      (continuous_const.mul (hcw 2)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi42 : IntegrableOn (fun x => lam * wickPoly 4 (neuVar m K x) (phiNeu K (η j) x) -
        b * wickPoly 2 (neuVar m K x) (phiNeu K (η j) x)) unitSquare volume := hi4.sub hi2
    rw [integral_add hi42 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)),
      integral_sub hi4 hi2, integral_const_mul, integral_const_mul, setIntegral_const]
    simp only [Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul, W, Fin.val_zero, Nat.cast_zero]
    unfold neuWick; simp only [mul_one]
  have hG_eq : ∀ ω z, (∑ j : Fin L × Fin L,
      ((∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x)
          (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
        b * wickPoly 2 (neuVar m K x)
          (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) + c)) +
        s * ((dwCellX L N K ω (j, (0, 0)) + (S *ᵥ z) (j, (0, 0))) ^ 2 - σ ^ 2 / 4))) =
      Φ (dwCellX L N K ω + S *ᵥ z) := fun ω z =>
    Finset.sum_congr rfl fun j _ => by
      congr 1
      refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
      have hs' : dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x =
          ∑ n : Fin (K + 1) × Fin (K + 1), (dwCellX L N K ω + S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x := by
        dsimp only [dwCellPhiP]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ => by simp [Pi.add_apply]; ring
      rw [hs']
  let hshift_c := ENNReal.ofReal (Real.exp ((L : ℝ) ^ 2 * (s / m ^ 2)))
  have hpt_jensen : ∀ ω, ENNReal.ofReal (Real.exp (-dwCellFK L m lam b c s σ N K ω)) ≤
      hshift_c * ∫⁻ z, ENNReal.ofReal (Real.exp (-Φ (dwCellX L N K ω + S *ᵥ z))) ∂ν := fun ω => by
    have hm' := dw_martingale_K hL hm lam b c hs σ N K hS ω
    have hle : Real.exp (-dwCellFK L m lam b c s σ N K ω) ≤
        Real.exp ((L : ℝ) ^ 2 * (s / m ^ 2)) * Real.exp (-(∫ z, Φ (dwCellX L N K ω + S *ᵥ z) ∂ν)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
        have h2 := hm'.2; simp_rw [hG_eq ω] at h2; linarith)
    calc ENNReal.ofReal (Real.exp (-dwCellFK L m lam b c s σ N K ω))
        ≤ ENNReal.ofReal (Real.exp ((L : ℝ) ^ 2 * (s / m ^ 2)) * Real.exp (-(∫ z, Φ (dwCellX L N K ω + S *ᵥ z) ∂ν))) :=
          ENNReal.ofReal_le_ofReal hle
      _ = hshift_c * ENNReal.ofReal (Real.exp (-(∫ z, Φ (dwCellX L N K ω + S *ᵥ z) ∂ν))) :=
          ENNReal.ofReal_mul (Real.exp_pos _).le
      _ ≤ hshift_c * ∫⁻ z, ENNReal.ofReal (Real.exp (-Φ (dwCellX L N K ω + S *ᵥ z))) ∂ν := by
          gcongr
          have h1 := hm'.1; simp_rw [hG_eq ω] at h1
          exact lintegral_exp_neg_ge_of_integrable h1
  have hprod_meas : Measurable fun p : GFFSample × (NeuIdx L K → ℝ) =>
      ENNReal.ofReal (Real.exp (-Φ (dwCellX L N K p.1 + S *ᵥ p.2))) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp
      (hΦ_cont.measurable.comp ((hX_meas.comp measurable_fst).add (hY_meas.comp measurable_snd))))
  have hfm : Measurable (fun v : NeuIdx L K → ℝ => ENNReal.ofReal (Real.exp (-Φ v))) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp hΦ_cont.measurable)
  have hgm : Measurable (fun p : GFFSample × (NeuIdx L K → ℝ) => dwCellX L N K p.1 + S *ᵥ p.2) :=
    (hX_meas.comp measurable_fst).add (hY_meas.comp measurable_snd)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (-dwCellFK L m lam b c s σ N K ω)) ∂μ₁
      ≤ ∫⁻ ω, hshift_c * ∫⁻ z, ENNReal.ofReal (Real.exp (-Φ (dwCellX L N K ω + S *ᵥ z))) ∂ν ∂μ₁ :=
        lintegral_mono hpt_jensen
    _ = hshift_c * ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Real.exp (-Φ (dwCellX L N K ω + S *ᵥ z))) ∂ν ∂μ₁ :=
        lintegral_const_mul _ hprod_meas.lintegral_prod_right'
    _ = hshift_c * ∫⁻ p, ENNReal.ofReal (Real.exp (-Φ (dwCellX L N K p.1 + S *ᵥ p.2))) ∂(μ₁.prod ν) := by
        rw [lintegral_prod _ hprod_meas.aemeasurable]
    _ = hshift_c * ∫⁻ v, ENNReal.ofReal (Real.exp (-Φ v)) ∂((μ₁.prod ν).map (fun p => dwCellX L N K p.1 + S *ᵥ p.2)) := by
        rw [lintegral_map hfm hgm]
    _ = hshift_c * ∫⁻ v, ENNReal.ofReal (Real.exp (-Φ v)) ∂(μ₂.map W) := by
        dsimp only [μ₁, ν]; unfold dwCellX; rw [gaussian_periodic_add_law_eq hm hL N K hS]
    _ = hshift_c * ∫⁻ η, ENNReal.ofReal (Real.exp (-Φ (W η))) ∂μ₂ := by
        rw [lintegral_map hfm hW_meas]
    _ ≤ hshift_c * ENNReal.ofReal (B ^ (L ^ 2)) := by
        gcongr
        have hint_prod : Integrable (fun η : (Fin L × Fin L) → GFFSample => Real.exp (-Φ (W η))) μ₂ := by
          simp_rw [hΦ_W]; exact Integrable.fintype_prod fun _ => hsingle.1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        simp_rw [hΦ_W]; dsimp only [μ₂]
        rw [integral_fintype_prod_eq_prod (E := fun _ => GFFSample)
          (f := fun _ ω => Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω -
            b * neuWick m K 2 (fun _ => 1) ω + c + s * ((2 * ω (0, 0)) ^ 2 - σ ^ 2 / 4))))]
        calc ∏ _j : Fin L × Fin L, ∫ ω, Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω -
                b * neuWick m K 2 (fun _ => 1) ω + c + s * ((2 * ω (0, 0)) ^ 2 - σ ^ 2 / 4))) ∂gffMeasure (2 * m) h2m
            ≤ ∏ _j : Fin L × Fin L, B :=
              Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun _ _ => hsingle.2
          _ = B ^ (L ^ 2) := by simp [Fintype.card_prod, Fintype.card_fin, sq]
    _ = ENNReal.ofReal ((Real.exp (s / m ^ 2) * B) ^ (L ^ 2)) := by
        dsimp only [hshift_c]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
        congr 1; congr 1; congr 1; push_cast; ring

/-- Pointwise `K → ∞` convergence of `dwCellFK` to the UV-cutoff `N` torus action + barrier sum. -/
private lemma dwCellFK_tendsto {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    (lam b c s σ : ℝ) (N : ℕ) (ω : GFFSample) :
    Tendsto (fun K => dwCellFK L m lam b c s σ N K ω) atTop
      (𝓝 (dwActionCutoff (torusMass L m) N ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
        s * ∑ j : Fin L × Fin L, ((wickSmeared (torusMass L m) N 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4))) := by
  have hLm : 0 < torusMass L m := torusMass_pos hL hm
  have hcell_lim : ∀ j : Fin L × Fin L, Tendsto (fun K =>
      (∫ x in unitSquare, (lam * wickPoly 4 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) -
        b * wickPoly 2 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) + c)) +
      s * ((dwCellX L N K ω (j, (0, 0))) ^ 2 - σ ^ 2 / 4))
      atTop (𝓝 ((∫ x in unitSquare, (lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) -
        b * wickPoly 2 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) + c)) +
      s * ((wickSmeared (torusMass L m) N 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4))) := fun j => by
    have hconst : ∀ K, s * ((dwCellX L N K ω (j, (0, 0))) ^ 2 - σ ^ 2 / 4) =
        s * ((wickSmeared (torusMass L m) N 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4) := fun K => by
      rw [dwCellX_zero_eq_cellAvg hL (torusMass L m) N K j ω]
    simp_rw [hconst]
    refine Filter.Tendsto.add ?_ tendsto_const_nhds
    choose Bk hBk using fun (k : ℤ × ℤ) => (tendsto_cos2D_proj_fourierBasis2D L j k).1
    let Bphi : ℝ := ∑ k ∈ box2D N, |ω k| * max (Bk k) 0
    let Bvar : ℝ := ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * (max (Bk k) 0) ^ 2
    let Cdom : ℝ := |lam| * (Bphi ^ 4 + 6 * Bvar * Bphi ^ 2 + 3 * Bvar ^ 2) + |b| * (Bphi ^ 2 + Bvar) + |c|
    refine tendsto_integral_of_dominated_convergence (fun _ => Cdom) (fun K => ?_)
      (integrableOn_const (C := Cdom) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) (fun K => ?_) ?_
    · have hphi_c : Continuous (dwCellPhiP L N K ω j) := continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)
      have hvar_c : Continuous (dwCellVarP L m N K j) := continuous_finsetSum _ fun _ _ => continuous_const.mul ((continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)).pow 2)
      exact (((continuous_const.mul ((continuous_wickPoly_twoArg 4).comp (hvar_c.prodMk hphi_c))).sub
        (continuous_const.mul ((continuous_wickPoly_twoArg 2).comp (hvar_c.prodMk hphi_c)))).add continuous_const).measurable.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      have hp_bd : |dwCellPhiP L N K ω j x| ≤ Bphi := by
        have hrew : dwCellPhiP L N K ω j x = ∑ k ∈ box2D N, ω k * ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x := by
          dsimp only [dwCellPhiP, dwCellX]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        rw [hrew]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hBk k K x hx).trans (le_max_left _ _)) (abs_nonneg _))
      have hv_nn : 0 ≤ dwCellVarP L m N K j x := Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (gffEig_pos hLm k).le) (sq_nonneg _)
      have hv_bd : dwCellVarP L m N K j x ≤ Bvar := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hBk k K x hx).trans (le_max_left _ _)) 2) (inv_nonneg.mpr (gffEig_pos hLm k).le)
      rw [Real.norm_eq_abs]
      have h4 := abs_wickPoly_four_le hv_nn hv_bd hp_bd
      have h2 : |wickPoly 2 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x)| ≤ Bphi ^ 2 + Bvar := by
        rw [wickPoly_two]
        have h1 := abs_sub ((dwCellPhiP L N K ω j x) ^ 2) (dwCellVarP L m N K j x)
        rw [abs_of_nonneg (sq_nonneg (dwCellPhiP L N K ω j x)), abs_of_nonneg hv_nn] at h1
        have hsq : (dwCellPhiP L N K ω j x) ^ 2 ≤ Bphi ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp_bd 2
        linarith
      have htri1 := abs_add_le (lam * wickPoly 4 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) -
        b * wickPoly 2 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x)) c
      have htri2 := abs_sub (lam * wickPoly 4 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x))
        (b * wickPoly 2 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x))
      rw [abs_mul, abs_mul] at htri2
      nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg lam), mul_le_mul_of_nonneg_left h2 (abs_nonneg b)]
    · filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      have hphi_t : Tendsto (fun K => dwCellPhiP L N K ω j x) atTop (𝓝 (gffCutoff N ω (cellPt L j x))) := by
        have hrew : ∀ K, dwCellPhiP L N K ω j x = ∑ k ∈ box2D N, ω k * ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x := fun K => by
          dsimp only [dwCellPhiP, dwCellX]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        simp_rw [hrew]; unfold gffCutoff
        refine tendsto_finsetSum (box2D N) fun k _ => ?_
        simpa [mul_comm] using ((tendsto_cos2D_proj_fourierBasis2D L j k).2 x hx).const_mul (ω k)
      have hvar_t : Tendsto (fun K => dwCellVarP L m N K j x) atTop (𝓝 (gffVar (torusMass L m) N)) := by
        have hgv : gffVar (torusMass L m) N = ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * (fourierBasis2D k (cellPt L j x)) ^ 2 := by
          rw [← gffCov_self (torusMass L m) N (cellPt L j x)]; unfold gffCov
          simpa [sq, mul_assoc] using (sum_box2D_pair_cos N (fun k => (gffEig (torusMass L m) k)⁻¹)
            (fun k => by rw [gffEig_neg]) (cellPt L j x) (cellPt L j x)).symm
        rw [hgv]; unfold dwCellVarP
        refine tendsto_finsetSum (box2D N) fun k _ => ?_
        simpa [sq, mul_comm, mul_left_comm] using (((tendsto_cos2D_proj_fourierBasis2D L j k).2 x hx).pow 2).const_mul (gffEig (torusMass L m) k)⁻¹
      exact ((((continuous_wickPoly_twoArg 4).continuousAt.tendsto.comp (hvar_t.prodMk_nhds hphi_t)).const_mul lam).sub
        (((continuous_wickPoly_twoArg 2).continuousAt.tendsto.comp (hvar_t.prodMk_nhds hphi_t)).const_mul b)).add tendsto_const_nhds
  have hsum_eq : ∑ j : Fin L × Fin L,
      ((∫ x in unitSquare, (lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) -
        b * wickPoly 2 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) + c)) +
      s * ((wickSmeared (torusMass L m) N 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4)) =
      dwActionCutoff (torusMass L m) N ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
      s * ∑ j : Fin L × Fin L, ((wickSmeared (torusMass L m) N 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4) := by
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hc_int : Continuous fun y : ℝ × ℝ =>
        lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω y) -
        b * wickPoly 2 (gffVar (torusMass L m) N) (gffCutoff N ω y) + c := by
      have hφ : Continuous (gffCutoff N ω) := continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)
      exact ((continuous_const.mul ((continuous_wickPoly 4 _).comp hφ)).sub
        (continuous_const.mul ((continuous_wickPoly 2 _).comp hφ))).add continuous_const
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    have hpart := integral_unitSquare_eq_sum_cells hL hc_int
    have hsum_cells : ∑ j : Fin L × Fin L, ∫ x in unitSquare,
        (lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) -
          b * wickPoly 2 (gffVar (torusMass L m) N) (gffCutoff N ω (cellPt L j x)) + c) =
        (L : ℝ) ^ 2 * ∫ y in unitSquare,
          (lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω y) -
            b * wickPoly 2 (gffVar (torusMass L m) N) (gffCutoff N ω y) + c) := by
      rw [hpart, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hLpos.ne'), one_mul]
    rw [hsum_cells]
    have hφ : Continuous (gffCutoff N ω) := continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)
    have hi4 : IntegrableOn (fun y => lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω y)) unitSquare volume :=
      (continuous_const.mul ((continuous_wickPoly 4 _).comp hφ)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi2 : IntegrableOn (fun y => b * wickPoly 2 (gffVar (torusMass L m) N) (gffCutoff N ω y)) unitSquare volume :=
      (continuous_const.mul ((continuous_wickPoly 2 _).comp hφ)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi42 : IntegrableOn (fun y => lam * wickPoly 4 (gffVar (torusMass L m) N) (gffCutoff N ω y) -
        b * wickPoly 2 (gffVar (torusMass L m) N) (gffCutoff N ω y)) unitSquare volume := hi4.sub hi2
    rw [integral_add hi42 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)),
      integral_sub hi4 hi2, integral_const_mul, integral_const_mul, setIntegral_const]
    simp only [Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, one_mul]
    unfold dwActionCutoff wickAction wickSmeared; simp only [mul_one]; ring
  rw [← hsum_eq]; exact tendsto_finsetSum Finset.univ fun j _ => hcell_lim j

/-- Extract a common strictly increasing subsequence along which a finite family of `L²`-convergent
sequences all converge almost everywhere. -/
private lemma exists_common_ae_subseq {μ : Measure GFFSample} {ι : Type*} [Fintype ι]
    (F : ι → ℕ → Lp ℝ 2 μ) (L : ι → Lp ℝ 2 μ)
    (hlim : ∀ i, Tendsto (F i) atTop (𝓝 (L i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ᵐ ω ∂μ, Tendsto (fun r => (F i (φ r) : GFFSample → ℝ) ω) atTop (𝓝 ((L i : GFFSample → ℝ) ω)) := by
  classical
  suffices hfin : ∀ S : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ S, ∀ᵐ ω ∂μ, Tendsto (fun r => (F i (φ r) : GFFSample → ℝ) ω) atTop (𝓝 ((L i : GFFSample → ℝ) ω)) by
    obtain ⟨φ, hmono, hae⟩ := hfin Finset.univ
    exact ⟨φ, hmono, fun i => hae i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, fun _ h => by simp at h⟩
  | @insert a S ha ih =>
    obtain ⟨φ₁, hmono₁, hae₁⟩ := ih
    obtain ⟨φ₂, hmono₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp (p := 2) ((hlim a).comp hmono₁.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨φ₁ ∘ φ₂, hmono₁.comp hmono₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact hae₂
    · exact (hae₁ i hiS).mono fun ω hω => hω.comp hmono₂.tendsto_atTop

/-- **Continuum `T²_L` Double-Well + Cell-Barrier Martingale Conditioning Inequality:**
passes the product-Neumann bound through both `K → ∞` and the continuum UV limit `N → ∞`. -/
theorem torus_dw_barrier_martingale_le {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m)
    (lam b c : ℝ) {s : ℝ} (hs : 0 ≤ s) (σ : ℝ) {B : ℝ} (hB : 0 < B)
    (hsingle : ∀ K : ℕ,
      Integrable (fun ω => Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω -
        b * neuWick m K 2 (fun _ => 1) ω + c + s * ((2 * ω (0, 0)) ^ 2 - σ ^ 2 / 4)))) (gffMeasure (2 * m) (by positivity)) ∧
      ∫ ω, Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω -
        b * neuWick m K 2 (fun _ => 1) ω + c + s * ((2 * ω (0, 0)) ^ 2 - σ ^ 2 / 4))) ∂gffMeasure (2 * m) (by positivity) ≤ B) :
    let hLm : 0 < torusMass L m := torusMass_pos hL hm
    Integrable (fun ω => Real.exp (-(dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
        s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4))))
        (torusGFFMeasure L hL m hm) ∧
    ∫ ω, Real.exp (-(dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
        s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4)))
        ∂torusGFFMeasure L hL m hm ≤ (Real.exp (s / m ^ 2) * B) ^ (L ^ 2) := by
  intro hLm
  let μ := torusGFFMeasure L hL m hm
  have hcutoff : ∀ N : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (-(dwActionCutoff (torusMass L m) N ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
        s * ∑ j : Fin L × Fin L, ((wickSmeared (torusMass L m) N 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4)))) ∂μ ≤
        ENNReal.ofReal ((Real.exp (s / m ^ 2) * B) ^ (L ^ 2)) := fun N => by
    have hFK_m : ∀ K, Measurable (fun ω => ENNReal.ofReal (Real.exp (-dwCellFK L m lam b c s σ N K ω))) := fun K => by
      refine ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable.comp ?_)
      have hX_c : Continuous (dwCellX L N K) :=
        continuous_pi fun α => continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
      refine Finset.measurable_sum Finset.univ fun j _ => Measurable.add ?_ (by
        have h0 : Continuous fun ω => dwCellX L N K ω (j, (0, 0)) := (continuous_apply (j, (0, 0))).comp hX_c
        exact (continuous_const.mul ((h0.pow 2).sub continuous_const)).measurable)
      have hc_int : Continuous (Function.uncurry fun (v : NeuIdx L K → ℝ) (x : ℝ × ℝ) =>
          lam * wickPoly 4 (dwCellVarP L m N K j x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x) -
          b * wickPoly 2 (dwCellVarP L m N K j x) (∑ n : Fin (K + 1) × Fin (K + 1), v (j, n) * cos2D (n.1.1, n.2.1) x) + c) := by
        have hphi_c : Continuous fun p : (NeuIdx L K → ℝ) × (ℝ × ℝ) =>
            ∑ n : Fin (K + 1) × Fin (K + 1), p.1 (j, n) * cos2D (n.1.1, n.2.1) p.2 :=
          continuous_finsetSum _ fun n _ => ((continuous_apply (j, n)).comp continuous_fst).mul ((continuous_cos2D _).comp continuous_snd)
        have hv_c : Continuous fun p : (NeuIdx L K → ℝ) × (ℝ × ℝ) => dwCellVarP L m N K j p.2 :=
          (continuous_finsetSum _ fun _ _ => continuous_const.mul ((continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)).pow 2)).comp continuous_snd
        exact ((continuous_const.mul ((continuous_wickPoly_twoArg 4).comp (hv_c.prodMk hphi_c))).sub
          (continuous_const.mul ((continuous_wickPoly_twoArg 2).comp (hv_c.prodMk hphi_c)))).add continuous_const
      exact ((continuous_parametric_integral_of_continuous hc_int (isCompact_Icc.prod isCompact_Icc)).comp hX_c).measurable
    have hlim_eq : ∀ ω, ENNReal.ofReal (Real.exp (-(dwActionCutoff (torusMass L m) N ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
        s * ∑ j : Fin L × Fin L, ((wickSmeared (torusMass L m) N 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4)))) =
        liminf (fun K => ENNReal.ofReal (Real.exp (-dwCellFK L m lam b c s σ N K ω))) atTop := fun ω =>
      (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto.comp
        (dwCellFK_tendsto hL hm lam b c s σ N ω)).liminf_eq).symm
    simp_rw [hlim_eq]
    exact (lintegral_liminf_le hFK_m).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun K =>
      dw_martingale_K_bound hL hm lam b c hs σ N K hB (hsingle K)))
  let idx := Option (Option (Fin L × Fin L))
  let Fseq : idx → ℕ → Lp ℝ 2 μ := fun i N => match i with
    | none => wickActionLp (torusMass L m) hLm N 4
    | some none => wickActionLp (torusMass L m) hLm N 2
    | some (some j) => wickSmearedLp (torusMass L m) hLm N 1 (measurable_cellInd L j.1.1 j.2.1) (sq_nonneg _) (fun y _ => abs_cellInd_le L j.1.1 j.2.1 y)
  let Flim : idx → Lp ℝ 2 μ := fun i => match i with
    | none => wickActionLimit (torusMass L m) hLm (by omega : 1 ≤ 4)
    | some none => wickActionLimit (torusMass L m) hLm (by omega : 1 ≤ 2)
    | some (some j) => wickSmearedLimit (torusMass L m) hLm le_rfl (measurable_cellInd L j.1.1 j.2.1) (sq_nonneg _) (fun y _ => abs_cellInd_le L j.1.1 j.2.1 y)
  have hlim_all : ∀ i : idx, Tendsto (Fseq i) atTop (𝓝 (Flim i)) := fun i => by
    rcases i with _ | _ | j
    · exact tendsto_wickActionLp (torusMass L m) hLm (by omega : 1 ≤ 4)
    · exact tendsto_wickActionLp (torusMass L m) hLm (by omega : 1 ≤ 2)
    · exact tendsto_wickSmearedLp (torusMass L m) hLm le_rfl (measurable_cellInd L j.1.1 j.2.1) (sq_nonneg _) (fun y _ => abs_cellInd_le L j.1.1 j.2.1 y)
  obtain ⟨φ, _, hφ_ae⟩ := exists_common_ae_subseq Fseq Flim hlim_all
  have h4_ae : ∀ᵐ ω ∂μ, Tendsto (fun r => wickAction (torusMass L m) (φ r) 4 ω) atTop (𝓝 (wickActionLimitRep (torusMass L m) hLm ω)) := by
    have hcoe : ∀ r, (wickActionLp (torusMass L m) hLm (φ r) 4 : GFFSample → ℝ) =ᵐ[μ] wickAction (torusMass L m) (φ r) 4 := fun r =>
      MemLp.coeFn_toLp (memLp_wickSmeared _ hLm (φ r) 4 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp))
    filter_upwards [hφ_ae none, wickActionLimitRep_ae_eq (torusMass L m) hLm, ae_all_iff.mpr hcoe] with ω h1 h2 h3
    rw [h2]; exact h1.congr fun r => h3 r
  have h2_ae : ∀ᵐ ω ∂μ, Tendsto (fun r => wickAction (torusMass L m) (φ r) 2 ω) atTop (𝓝 (wickQuadActionRep (torusMass L m) hLm ω)) := by
    have hcoe : ∀ r, (wickActionLp (torusMass L m) hLm (φ r) 2 : GFFSample → ℝ) =ᵐ[μ] wickAction (torusMass L m) (φ r) 2 := fun r =>
      MemLp.coeFn_toLp (memLp_wickSmeared _ hLm (φ r) 2 measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp))
    filter_upwards [hφ_ae (some none), wickQuadActionRep_ae_eq (torusMass L m) hLm, ae_all_iff.mpr hcoe] with ω h1 h2 h3
    rw [h2]; exact h1.congr fun r => h3 r
  have hj_ae : ∀ j : Fin L × Fin L, ∀ᵐ ω ∂μ, Tendsto (fun r => wickSmeared (torusMass L m) (φ r) 1 (cellInd L j.1.1 j.2.1) ω)
      atTop (𝓝 (cellAvgRep L hL m hm j.1.1 j.2.1 ω)) := fun j => by
    have hcoe : ∀ r, (wickSmearedLp (torusMass L m) hLm (φ r) 1 (measurable_cellInd L j.1.1 j.2.1) (sq_nonneg _)
        (fun y _ => abs_cellInd_le L j.1.1 j.2.1 y) : GFFSample → ℝ) =ᵐ[μ]
        wickSmeared (torusMass L m) (φ r) 1 (cellInd L j.1.1 j.2.1) := fun r =>
      MemLp.coeFn_toLp (memLp_wickSmeared _ hLm (φ r) 1 (measurable_cellInd L j.1.1 j.2.1) (sq_nonneg _)
        (fun y _ => abs_cellInd_le L j.1.1 j.2.1 y) 2 (by simp))
    filter_upwards [hφ_ae (some (some j)), wickLimitRep_ae_eq (torusMass L m) hLm le_rfl (measurable_cellInd L j.1.1 j.2.1)
        (sq_nonneg _) (fun y _ => abs_cellInd_le L j.1.1 j.2.1 y), ae_all_iff.mpr hcoe] with ω h1 h2 h3
    dsimp only [cellAvgRep]; rw [h2]; exact h1.congr fun r => h3 r
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (-(dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
      s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4)))) ∂μ ≤
      ENNReal.ofReal ((Real.exp (s / m ^ 2) * B) ^ (L ^ 2)) := by
    have hmeas_r : ∀ r, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-(dwActionCutoff (torusMass L m) (φ r) ((L : ℝ) ^ 2 * lam)
        ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
        s * ∑ j : Fin L × Fin L, ((wickSmeared (torusMass L m) (φ r) 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4))))) μ := fun r => by
      have hws_m : ∀ j : Fin L × Fin L, AEMeasurable (wickSmeared (torusMass L m) (φ r) 1 (cellInd L j.1.1 j.2.1)) μ := fun j =>
        (memLp_wickSmeared (torusMass L m) hLm (φ r) 1 (measurable_cellInd L j.1.1 j.2.1) (sq_nonneg _)
          (fun y _ => abs_cellInd_le L j.1.1 j.2.1 y) 2 (by simp)).1.aemeasurable
      have hsum_m : AEMeasurable (fun ω => ∑ j : Fin L × Fin L, ((wickSmeared (torusMass L m) (φ r) 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4)) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ => ((hws_m j).pow_const 2).sub aemeasurable_const
      exact ENNReal.measurable_ofReal.comp_aemeasurable ((Real.continuous_exp.comp continuous_neg).measurable.comp_aemeasurable
        ((measurable_dwActionCutoff _ _ _ _ _).aemeasurable.add (aemeasurable_const.mul hsum_m)))
    have hae_lim : (fun ω => ENNReal.ofReal (Real.exp (-(dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
        s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4))))) =ᵐ[μ]
        fun ω => liminf (fun r => ENNReal.ofReal (Real.exp (-(dwActionCutoff (torusMass L m) (φ r) ((L : ℝ) ^ 2 * lam)
          ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
          s * ∑ j : Fin L × Fin L, ((wickSmeared (torusMass L m) (φ r) 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4))))) atTop := by
      filter_upwards [h4_ae, h2_ae, ae_all_iff.mpr hj_ae] with ω h4 h2 hj
      have hact : Tendsto (fun r => dwActionCutoff (torusMass L m) (φ r) ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω) atTop
          (𝓝 (dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω)) :=
        (((h4.const_mul _).sub (h2.const_mul _)).add tendsto_const_nhds)
      have hbar : Tendsto (fun r => s * ∑ j : Fin L × Fin L, ((wickSmeared (torusMass L m) (φ r) 1 (cellInd L j.1.1 j.2.1) ω) ^ 2 - σ ^ 2 / 4)) atTop
          (𝓝 (s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4))) :=
        (tendsto_finsetSum Finset.univ fun j _ => ((hj j).pow 2).sub tendsto_const_nhds).const_mul s
      exact (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto.comp
        (hact.add hbar)).liminf_eq).symm
    rw [lintegral_congr_ae hae_lim]
    exact (lintegral_liminf_le' hmeas_r).trans (liminf_le_of_frequently_le' (Frequently.of_forall fun r => hcutoff (φ r)))
  have hmeas_lim : Measurable (fun ω => Real.exp (-(dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
      s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4)))) :=
    (Real.continuous_exp.comp continuous_neg).measurable.comp
      ((measurable_dwAction _ _ _ _ _).add (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ =>
        ((measurable_cellAvgRep L hL m hm j.1.1 j.2.1).pow_const 2).sub measurable_const)))
  have hint : Integrable (fun ω => Real.exp (-(dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
      s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4)))) μ := by
    refine ⟨hmeas_lim.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [show ∫⁻ ω, ‖Real.exp (-(dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
        s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4)))‖ₑ ∂μ =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (-(dwAction (torusMass L m) hLm ((L : ℝ) ^ 2 * lam) ((L : ℝ) ^ 2 * b) ((L : ℝ) ^ 2 * c) ω +
          s * ∑ j : Fin L × Fin L, ((cellAvgRep L hL m hm j.1.1 j.2.1 ω) ^ 2 - σ ^ 2 / 4)))) ∂μ from
      lintegral_congr fun _ => Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (mul_nonneg (Real.exp_pos _).le hB.le) _)).mp hlint

end

end SymmetryPhysics.QFT2D.Phi42D
