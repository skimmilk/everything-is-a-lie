/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.Q1PolymerDomain

/-!
# Charge-1 Plaquette-Cluster Moment Bound & Unified Kotecký–Preiss Decay

Proves the two key analytical estimates on the unified complex domain `OmegaU1FS`:

1. **General 4D Plaquette-Set Higgs Moment Bound (`higgs_plaqSet_moment_le`):**
   For every `x ≥ 1` and every finite plaquette set `S : Finset PlaqZ4`,
   `E_x[∏_{q ∈ S} (1 - cos((d₁ A)_q))] ≤ (2880 / x) ^ S.card`.
2. **Unified Activity Decay (`exists_activity_rate_of_mem_omegaU1FS`) & Complex Kotecký–Preiss
   Decay (`u1Q1_kpDecay_and_origin`):**
   Throughout ALL of `OmegaU1FS = OmegaSmallBetaU1 ∪ OmegaHiggsWedgeU1`, `‖zU1C p γ‖ ≤ t ^ |γ|`
   with `2 ^ 36 * t < 1`, yielding `KoteckyPreissDecayCond` with `a(γ) = |γ|`, `b(γ) = 2|γ|` and
   origin-anchor sum `≤ 1 / 4`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

/-- **General 4D Plaquette-Set Higgs Moment Bound (`x ≥ 1`):**
For every `x ≥ 1` and every finite set of 4D plaquettes `S : Finset PlaqZ4`,
`E_x[∏_{q ∈ S} (1 - u1Cos (plaqAngleZ4 A q))] ≤ (2880 / x) ^ S.card`. -/
theorem higgs_plaqSet_moment_le {x : ℝ} (hx : 1 ≤ x) (S : Finset PlaqZ4) :
    ((z1HiggsR x) ^ (plaqSetLinksZ4 S).card)⁻¹ *
      ∫ A : plaqSetLinksZ4 S → U1,
        (∏ q ∈ S, (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) *
          (∏ e : plaqSetLinksZ4 S, Real.exp (x * u1Cos (A e))) ∂(μLinkSetZ4 (plaqSetLinksZ4 S)) ≤
      (2880 / x) ^ S.card := by
  classical
  set E := plaqSetLinksZ4 S
  have hZpos : 0 < (z1HiggsR x) ^ E.card := pow_pos (z1HiggsR_pos x) _
  let choices : Finset (S → LinkZ4) := Fintype.piFinset fun q : S => plaqEdgesZ4 q.1
  have hCardChoices : choices.card = 4 ^ S.card := by
    rw [Fintype.card_piFinset]
    calc ∏ q : S, (plaqEdgesZ4 q.1).card = ∏ _q : S, 4 := Finset.prod_congr rfl fun q _ => card_plaqEdgesZ4 q.1
      _ = 4 ^ S.card := by simp
  have hPtLe : ∀ A : E → U1,
      (∏ q ∈ S, (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) *
        (∏ e : E, Real.exp (x * u1Cos (A e))) ≤
      (4 : ℝ) ^ S.card * ∑ φ ∈ choices,
        (∏ q : S, (1 - u1Cos (extLinkCfg A (φ q)))) * (∏ e : E, Real.exp (x * u1Cos (A e))) := fun A => by
    have hEach : ∀ q ∈ S, 1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q) ≤
        4 * ∑ e ∈ plaqEdgesZ4 q, (1 - u1Cos (extLinkCfg A e)) := fun q _ => by
      have h1 := one_sub_cos_plaq_le (extLinkCfg A (q.1.1.1, q.2))
        (extLinkCfg A (q.1.1.2, stepZ4 q.2 q.1.1.1))
        (extLinkCfg A (q.1.1.1, stepZ4 q.2 q.1.1.2))
        (extLinkCfg A (q.1.1.2, q.2))
      have hSum : ∑ e ∈ plaqEdgesZ4 q, (1 - u1Cos (extLinkCfg A e)) =
          (1 - u1Cos (extLinkCfg A (q.1.1.1, q.2))) +
          (1 - u1Cos (extLinkCfg A (q.1.1.2, stepZ4 q.2 q.1.1.1))) +
          (1 - u1Cos (extLinkCfg A (q.1.1.1, stepZ4 q.2 q.1.1.2))) +
          (1 - u1Cos (extLinkCfg A (q.1.1.2, q.2))) := by
        rcases q with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hne : μ ≠ ν := ne_of_lt hlt
        have h13 : (μ, v) ≠ (μ, stepZ4 v ν) := fun h => (stepZ4_ne_self v ν).symm (congrArg Prod.snd h)
        have h24 : (ν, stepZ4 v μ) ≠ (ν, v) := fun h => stepZ4_ne_self v μ (congrArg Prod.snd h)
        have hD : ∀ {a b : Fin 4} {u w : SiteZ4}, a ≠ b → (a, u) ≠ (b, w) := fun h hEq => h (congrArg Prod.fst hEq)
        simp only [plaqEdgesZ4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          h13, h24, hD hne, hD hne.symm, or_self, not_false_eq_true]; ring
      rw [hSum]; exact h1
    have hProd : ∏ q ∈ S, (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q)) ≤
        (4 : ℝ) ^ S.card * ∑ φ ∈ choices, ∏ q : S, (1 - u1Cos (extLinkCfg A (φ q))) := by
      calc ∏ q ∈ S, (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))
          ≤ ∏ q ∈ S, (4 * ∑ e ∈ plaqEdgesZ4 q, (1 - u1Cos (extLinkCfg A e))) :=
            Finset.prod_le_prod (fun q _ => by linarith [(abs_le.mp (abs_u1Cos_le_one (plaqAngleZ4 (extLinkCfg A) q))).2]) hEach
        _ = (4 : ℝ) ^ S.card * ∏ q ∈ S, ∑ e ∈ plaqEdgesZ4 q, (1 - u1Cos (extLinkCfg A e)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = (4 : ℝ) ^ S.card * ∏ q : S, ∑ e ∈ plaqEdgesZ4 q.1, (1 - u1Cos (extLinkCfg A e)) := by
            congr 1; exact (Finset.prod_attach S fun q => ∑ e ∈ plaqEdgesZ4 q, (1 - u1Cos (extLinkCfg A e))).symm
        _ = (4 : ℝ) ^ S.card * ∑ φ ∈ choices, ∏ q : S, (1 - u1Cos (extLinkCfg A (φ q))) := by
            congr 1; exact Finset.prod_univ_sum (fun q : S => plaqEdgesZ4 q.1) (fun _ e => 1 - u1Cos (extLinkCfg A e))
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hProd (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hChoiceInt : ∀ φ ∈ choices,
      ((z1HiggsR x) ^ E.card)⁻¹ *
        ∫ A : E → U1, (∏ q : S, (1 - u1Cos (extLinkCfg A (φ q)))) *
          (∏ e : E, Real.exp (x * u1Cos (A e))) ∂(μLinkSetZ4 E) ≤
        (180 / x) ^ S.card := fun φ hφ => by
    let mult : E → ℕ := fun e => (Finset.univ.filter fun q : S => φ q = e.1).card
    have hMemE : ∀ q : S, φ q ∈ E := fun q =>
      Finset.mem_biUnion.mpr ⟨q.1, q.2, Fintype.mem_piFinset.mp hφ q⟩
    have hMultLe6 : ∀ e : E, mult e ≤ 6 := fun e => by
      have hInj : Set.InjOn (Subtype.val : S → PlaqZ4) (Finset.univ.filter fun q : S => φ q = e.1) :=
        fun _ _ _ _ h => Subtype.ext h
      have hMaps : ∀ q ∈ Finset.univ.filter (fun q : S => φ q = e.1), q.1 ∈ incidentPlaqsZ4 e.1 := fun q hq => by
        have hEq : φ q = e.1 := (Finset.mem_filter.mp hq).2
        exact mem_incidentPlaqsZ4_of_mem_edges (hEq ▸ Fintype.mem_piFinset.mp hφ q)
      exact (Finset.card_le_card_of_injOn Subtype.val hMaps hInj).trans (card_incidentPlaqsZ4_le_six e.1)
    have hSumMult : ∑ e : E, mult e = S.card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset S))
        (t := (Finset.univ : Finset E)) (g := fun q : S => (⟨φ q, hMemE q⟩ : E))
      have hEq : ∀ e : E, (Finset.univ.filter fun q : S => (⟨φ q, hMemE q⟩ : E) = e).card = mult e := fun e => by
        congr 1; ext q; simp [Subtype.ext_iff]
      simp_rw [hEq] at h
      simpa using h
    have hGroup : ∀ A : E → U1,
        (∏ q : S, (1 - u1Cos (extLinkCfg A (φ q)))) * (∏ e : E, Real.exp (x * u1Cos (A e))) =
          ∏ e : E, ((1 - u1Cos (A e)) ^ mult e * Real.exp (x * u1Cos (A e))) := fun A => by
      rw [Finset.prod_mul_distrib]; congr 1
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun q : S => (⟨φ q, hMemE q⟩ : E))
        (t := (Finset.univ : Finset E)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hF : ∀ q ∈ Finset.univ.filter (fun q : S => (⟨φ q, hMemE q⟩ : E) = e),
          1 - u1Cos (extLinkCfg A (φ q)) = 1 - u1Cos (A e) := fun q hq => by
        have hEq : φ q = e.1 := congrArg Subtype.val (Finset.mem_filter.mp hq).2
        rw [hEq]; simp [extLinkCfg, e.2]
      rw [Finset.prod_congr rfl hF, Finset.prod_const]
      congr 1; congr 1; ext q; simp [Subtype.ext_iff]
    simp_rw [hGroup]
    have hProdInt : ∫ A : E → U1, (∏ e : E, ((1 - u1Cos (A e)) ^ mult e * Real.exp (x * u1Cos (A e)))) ∂(μLinkSetZ4 E) =
        ∏ e : E, ∫ u : U1, (1 - u1Cos u) ^ mult e * Real.exp (x * u1Cos u) ∂u1HaarMeasure := by
      unfold μLinkSetZ4
      exact MeasureTheory.integral_fintype_prod_eq_prod (f := fun (e : E) (u : U1) => (1 - u1Cos u) ^ mult e * Real.exp (x * u1Cos u))
    rw [hProdInt, show ((z1HiggsR x) ^ E.card)⁻¹ = ∏ _e : E, (z1HiggsR x)⁻¹ by simp,
      ← Finset.prod_mul_distrib]
    calc ∏ e : E, (z1HiggsR x)⁻¹ * ∫ u : U1, (1 - u1Cos u) ^ mult e * Real.exp (x * u1Cos u) ∂u1HaarMeasure
        ≤ ∏ e : E, (180 / x) ^ mult e := Finset.prod_le_prod
          (fun e _ => mul_nonneg (inv_nonneg.mpr (z1HiggsR_pos x).le)
            (integral_nonneg fun u => mul_nonneg (pow_nonneg (by linarith [(abs_le.mp (abs_u1Cos_le_one u)).2]) _)
              (Real.exp_pos _).le))
          (fun e _ => by rw [inv_mul_eq_div]; exact higgs_one_sub_cos_moment_le hx (hMultLe6 e))
      _ = (180 / x) ^ ∑ e : E, mult e := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (180 / x) ^ S.card := by rw [hSumMult]
  have hContL : Continuous (fun A : E → U1 =>
      (∏ q ∈ S, (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) * (∏ e : E, Real.exp (x * u1Cos (A e)))) :=
    (continuous_finsetProd _ fun q _ => continuous_const.sub (continuous_u1Cos.comp (continuous_plaqAngleZ4_ext q))).mul
      (continuous_finsetProd _ fun e _ => Real.continuous_exp.comp (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e))))
  have hContTerm : ∀ φ : S → LinkZ4, Continuous (fun A : E → U1 =>
      (∏ q : S, (1 - u1Cos (extLinkCfg A (φ q)))) * (∏ e : E, Real.exp (x * u1Cos (A e)))) := fun φ =>
    (continuous_finsetProd _ fun q _ => continuous_const.sub (continuous_u1Cos.comp (continuous_extLinkCfg_apply (φ q)))).mul
      (continuous_finsetProd _ fun e _ => Real.continuous_exp.comp (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e))))
  have hContR : Continuous (fun A : E → U1 =>
      (4 : ℝ) ^ S.card * ∑ φ ∈ choices, (∏ q : S, (1 - u1Cos (extLinkCfg A (φ q)))) * (∏ e : E, Real.exp (x * u1Cos (A e)))) :=
    continuous_const.mul (continuous_finsetSum choices fun φ _ => hContTerm φ)
  have hIntLe := integral_mono
    (hContL.integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _))
    (hContR.integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _))
    hPtLe
  rw [integral_const_mul, integral_finsetSum _ fun φ _ =>
    (hContTerm φ).integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _)] at hIntLe
  calc ((z1HiggsR x) ^ E.card)⁻¹ * _
      ≤ ((z1HiggsR x) ^ E.card)⁻¹ * ((4 : ℝ) ^ S.card * ∑ φ ∈ choices,
          ∫ A : E → U1, (∏ q : S, (1 - u1Cos (extLinkCfg A (φ q)))) *
            (∏ e : E, Real.exp (x * u1Cos (A e))) ∂(μLinkSetZ4 E)) :=
        mul_le_mul_of_nonneg_left hIntLe (inv_nonneg.mpr hZpos.le)
    _ = (4 : ℝ) ^ S.card * ∑ φ ∈ choices,
          (((z1HiggsR x) ^ E.card)⁻¹ * ∫ A : E → U1, (∏ q : S, (1 - u1Cos (extLinkCfg A (φ q)))) *
            (∏ e : E, Real.exp (x * u1Cos (A e))) ∂(μLinkSetZ4 E)) := by rw [← mul_assoc, mul_comm _ ((4 : ℝ) ^ S.card), mul_assoc, Finset.mul_sum]
    _ ≤ (4 : ℝ) ^ S.card * ∑ _φ ∈ choices, (180 / x) ^ S.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hChoiceInt) (by positivity)
    _ = (4 : ℝ) ^ S.card * ((4 : ℝ) ^ S.card * (180 / x) ^ S.card) := by
        rw [Finset.sum_const, hCardChoices, nsmul_eq_mul]; push_cast; rfl
    _ = (2880 / x) ^ S.card := by
        rw [← mul_assoc, ← mul_pow, ← mul_pow]; congr 1; ring

private lemma continuous_etaVillainC_at {β : ℂ} (hβ : 0 < β.re) :
    Continuous (fun u : U1 => etaVillainC β u) := by
  have hOpen : IsOpen ({z : ℂ | 0 < z.re} ×ˢ (Set.univ : Set U1)) :=
    (isOpen_lt continuous_const Complex.continuous_re).prod isOpen_univ
  have hHat : Continuous (fun u : U1 => hatVillainC β u) :=
    continuous_iff_continuousAt.mpr fun u =>
      ContinuousAt.comp (g := fun q : ℂ × U1 => hatVillainC q.1 q.2) (f := fun v : U1 => (β, v))
        (continuousOn_hatVillainC.continuousAt (hOpen.mem_nhds (x := (β, u)) ⟨hβ, Set.mem_univ _⟩))
        (continuousAt_const.prodMk continuousAt_id)
  exact (hHat.div_const _).sub continuous_const

/-- Unified exponential activity bound across BOTH `OmegaSmallBetaU1` and `OmegaHiggsWedgeU1`. -/
lemma exists_activity_rate_of_mem_omegaU1FS {p : ℂ × ℂ} (hp : p ∈ OmegaU1FS) :
    ∃ t : ℝ, 0 ≤ t ∧ (2 : ℝ) ^ 36 * t < 1 ∧ ∀ γ : PlaqClusterZ4, ‖zU1C p γ‖ ≤ t ^ γ.plaqs.card := by
  have hIm : |p.2.im| < 1 / 4 := (mem_omegaU1FS_hatVillain_re_gt_half hp).2.2
  have hZ1 := z1HiggsC_slitPlane_and_ratio hIm
  have hNormHiggs : ∀ u : U1, ‖higgsLinkWeightC p.2 u‖ = Real.exp (p.2.re * u1Cos u) := fun u => by
    unfold higgsLinkWeightC; rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hZPowRatio : ∀ E : Finset LinkZ4, (z1HiggsR p.2.re) ^ E.card / ‖z1HiggsC p.2‖ ^ E.card ≤ 2 ^ E.card := fun E => by
    rw [← div_pow]; exact pow_le_pow_left₀ (div_nonneg (z1HiggsR_pos _).le (norm_nonneg _)) hZ1.2.2 _
  rcases hp with hSB | hHW
  · refine ⟨160 * Real.exp (-invRe p.1 / 2), by positivity, hSB.2.2.2, fun γ => ?_⟩
    set E := plaqSetLinksZ4 γ.plaqs
    set r := Real.exp (-invRe p.1 / 2)
    have hEtaBnd : ∀ u : U1, ‖etaVillainC p.1 u‖ ≤ 10 * r := fun u =>
      (norm_etaVillainC_smallBeta hSB.1 hSB.2.2.1.le u).2.2
    have hIntNorm : ‖∫ A : E → U1, (∏ q ∈ γ.plaqs, etaVillainC p.1 (plaqAngleZ4 (extLinkCfg A) q)) *
        (∏ e : E, higgsLinkWeightC p.2 (A e)) ∂(μLinkSetZ4 E)‖ ≤
        (10 * r) ^ γ.plaqs.card * (z1HiggsR p.2.re) ^ E.card := by
      have hContN : Continuous (fun A : E → U1 =>
          (∏ q ∈ γ.plaqs, etaVillainC p.1 (plaqAngleZ4 (extLinkCfg A) q)) * (∏ e : E, higgsLinkWeightC p.2 (A e))) :=
        (continuous_finsetProd _ fun q _ => (continuous_etaVillainC_at hSB.1).comp (continuous_plaqAngleZ4_ext q)).mul
          (continuous_finsetProd _ fun e _ => Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_u1Cos.comp (continuous_apply e)))))
      have hProdExp : ∫ A : E → U1, (∏ e : E, Real.exp (p.2.re * u1Cos (A e))) ∂(μLinkSetZ4 E) = (z1HiggsR p.2.re) ^ E.card := by
        unfold μLinkSetZ4
        rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : E) (u : U1) => Real.exp (p.2.re * u1Cos u))]
        simp [z1HiggsR]
      calc ‖∫ A : E → U1, _ ∂(μLinkSetZ4 E)‖
          ≤ ∫ A : E → U1, ‖(∏ q ∈ γ.plaqs, etaVillainC p.1 (plaqAngleZ4 (extLinkCfg A) q)) *
              (∏ e : E, higgsLinkWeightC p.2 (A e))‖ ∂(μLinkSetZ4 E) := norm_integral_le_integral_norm _
        _ ≤ ∫ A : E → U1, (10 * r) ^ γ.plaqs.card * (∏ e : E, Real.exp (p.2.re * u1Cos (A e))) ∂(μLinkSetZ4 E) :=
            integral_mono
              (hContN.integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _)).norm
              ((continuous_const.mul (continuous_finsetProd _ fun e _ => Real.continuous_exp.comp
                (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e))))).integrable_of_hasCompactSupport
                (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _))
              fun A => by
                rw [norm_mul, norm_prod, norm_prod]
                simp_rw [hNormHiggs]
                exact mul_le_mul_of_nonneg_right
                  ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => hEtaBnd _).trans_eq (Finset.prod_const _))
                  (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        _ = (10 * r) ^ γ.plaqs.card * (z1HiggsR p.2.re) ^ E.card := by rw [integral_const_mul, hProdExp]
    unfold zU1C; rw [norm_mul, norm_inv, norm_pow]
    calc (‖z1HiggsC p.2‖ ^ E.card)⁻¹ * ‖∫ A : E → U1, _ ∂(μLinkSetZ4 E)‖
        ≤ (‖z1HiggsC p.2‖ ^ E.card)⁻¹ * ((10 * r) ^ γ.plaqs.card * (z1HiggsR p.2.re) ^ E.card) :=
          mul_le_mul_of_nonneg_left hIntNorm (by positivity)
      _ = (10 * r) ^ γ.plaqs.card * ((z1HiggsR p.2.re) ^ E.card / ‖z1HiggsC p.2‖ ^ E.card) := by ring
      _ ≤ (10 * r) ^ γ.plaqs.card * (2 : ℝ) ^ E.card :=
          mul_le_mul_of_nonneg_left (hZPowRatio E) (by positivity)
      _ ≤ (10 * r) ^ γ.plaqs.card * (2 : ℝ) ^ (4 * γ.plaqs.card) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_plaqSetLinksZ4_le γ.plaqs)) (by positivity)
      _ = (160 * r) ^ γ.plaqs.card := by rw [pow_mul, ← mul_pow]; congr 1; ring
  · have hP2Pos : 0 < p.2.re := by linarith [hHW.2.2.2.1]
    refine ⟨184320 * villainTailBound (invRe p.1) / p.2.re,
      div_nonneg (mul_nonneg (by norm_num) (villainTailBound_nonneg (invRe_pos hHW.1))) hP2Pos.le,
      hHW.2.2.2.2, fun γ => ?_⟩
    set E := plaqSetLinksZ4 γ.plaqs
    set C := 4 * villainTailBound (invRe p.1)
    have hC0 : 0 ≤ C := mul_nonneg (by norm_num) (villainTailBound_nonneg (invRe_pos hHW.1))
    have hEtaBnd : ∀ u : U1, ‖etaVillainC p.1 u‖ ≤ C * (1 - u1Cos u) := fun u =>
      norm_etaVillainC_higgsWedge hHW.1 hHW.2.1 u
    have hMom := higgs_plaqSet_moment_le hHW.2.2.2.1.le γ.plaqs
    have hIntNorm : ‖∫ A : E → U1, (∏ q ∈ γ.plaqs, etaVillainC p.1 (plaqAngleZ4 (extLinkCfg A) q)) *
        (∏ e : E, higgsLinkWeightC p.2 (A e)) ∂(μLinkSetZ4 E)‖ ≤
        C ^ γ.plaqs.card * ((z1HiggsR p.2.re) ^ E.card * (2880 / p.2.re) ^ γ.plaqs.card) := by
      have hContN : Continuous (fun A : E → U1 =>
          (∏ q ∈ γ.plaqs, etaVillainC p.1 (plaqAngleZ4 (extLinkCfg A) q)) * (∏ e : E, higgsLinkWeightC p.2 (A e))) :=
        (continuous_finsetProd _ fun q _ => (continuous_etaVillainC_at hHW.1).comp (continuous_plaqAngleZ4_ext q)).mul
          (continuous_finsetProd _ fun e _ => Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_u1Cos.comp (continuous_apply e)))))
      have hContM : Continuous (fun A : E → U1 =>
          (∏ q ∈ γ.plaqs, (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) * (∏ e : E, Real.exp (p.2.re * u1Cos (A e)))) :=
        (continuous_finsetProd _ fun q _ => continuous_const.sub (continuous_u1Cos.comp (continuous_plaqAngleZ4_ext q))).mul
          (continuous_finsetProd _ fun e _ => Real.continuous_exp.comp (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e))))
      have hMom' : ∫ A : E → U1, (∏ q ∈ γ.plaqs, (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) *
          (∏ e : E, Real.exp (p.2.re * u1Cos (A e))) ∂(μLinkSetZ4 E) ≤
          (z1HiggsR p.2.re) ^ E.card * (2880 / p.2.re) ^ γ.plaqs.card := by
        have hZpos : 0 < (z1HiggsR p.2.re) ^ E.card := pow_pos (z1HiggsR_pos _) _
        have := mul_le_mul_of_nonneg_left hMom hZpos.le
        rwa [mul_inv_cancel_left₀ hZpos.ne'] at this
      calc ‖∫ A : E → U1, _ ∂(μLinkSetZ4 E)‖
          ≤ ∫ A : E → U1, ‖(∏ q ∈ γ.plaqs, etaVillainC p.1 (plaqAngleZ4 (extLinkCfg A) q)) *
              (∏ e : E, higgsLinkWeightC p.2 (A e))‖ ∂(μLinkSetZ4 E) := norm_integral_le_integral_norm _
        _ ≤ ∫ A : E → U1, C ^ γ.plaqs.card *
              ((∏ q ∈ γ.plaqs, (1 - u1Cos (plaqAngleZ4 (extLinkCfg A) q))) *
                (∏ e : E, Real.exp (p.2.re * u1Cos (A e)))) ∂(μLinkSetZ4 E) :=
            integral_mono
              (hContN.integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _)).norm
              ((continuous_const.mul hContM).integrable_of_hasCompactSupport
                (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _))
              fun A => by
                rw [norm_mul, norm_prod, norm_prod, ← mul_assoc]
                simp_rw [hNormHiggs]
                exact mul_le_mul_of_nonneg_right
                  ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => hEtaBnd _).trans_eq
                    (by rw [Finset.prod_mul_distrib, Finset.prod_const]))
                  (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        _ = C ^ γ.plaqs.card * ∫ A : E → U1, _ ∂(μLinkSetZ4 E) := integral_const_mul _ _
        _ ≤ C ^ γ.plaqs.card * ((z1HiggsR p.2.re) ^ E.card * (2880 / p.2.re) ^ γ.plaqs.card) :=
            mul_le_mul_of_nonneg_left hMom' (pow_nonneg hC0 _)
    unfold zU1C; rw [norm_mul, norm_inv, norm_pow]
    calc (‖z1HiggsC p.2‖ ^ E.card)⁻¹ * ‖∫ A : E → U1, _ ∂(μLinkSetZ4 E)‖
        ≤ (‖z1HiggsC p.2‖ ^ E.card)⁻¹ * (C ^ γ.plaqs.card * ((z1HiggsR p.2.re) ^ E.card * (2880 / p.2.re) ^ γ.plaqs.card)) :=
          mul_le_mul_of_nonneg_left hIntNorm (by positivity)
      _ = (C * (2880 / p.2.re)) ^ γ.plaqs.card * ((z1HiggsR p.2.re) ^ E.card / ‖z1HiggsC p.2‖ ^ E.card) := by
          have h1 : (C * (2880 / p.2.re)) ^ γ.plaqs.card = C ^ γ.plaqs.card * (2880 / p.2.re) ^ γ.plaqs.card :=
            mul_pow C (2880 / p.2.re) γ.plaqs.card
          rw [h1]; ring
      _ ≤ (C * (2880 / p.2.re)) ^ γ.plaqs.card * (2 : ℝ) ^ (4 * γ.plaqs.card) :=
          mul_le_mul_of_nonneg_left ((hZPowRatio E).trans (pow_le_pow_right₀ (by norm_num) (card_plaqSetLinksZ4_le γ.plaqs)))
            (pow_nonneg (mul_nonneg hC0 (div_nonneg (by norm_num) hP2Pos.le)) _)
      _ = (184320 * villainTailBound (invRe p.1) / p.2.re) ^ γ.plaqs.card := by
          rw [pow_mul, ← mul_pow]; congr 1; dsimp only [C]; ring

/-- **Unified Complex Kotecký–Preiss Decay & Origin-Anchor Bound on ALL of `OmegaU1FS`.** -/
theorem u1Q1_kpDecay_and_origin {p : ℂ × ℂ} (hp : p ∈ OmegaU1FS) :
    (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond incompatPlaq (zU1C p) aPlaq bPlaq (clustersIn U)) ∧
    (∀ U : Finset PlaqZ4, ∑ γ ∈ lexEq anchorPlaq (clustersIn U) 0,
      ‖zU1C p γ‖ * Real.exp (aPlaq γ + bPlaq γ) ≤ 1 / 4) := by
  classical
  obtain ⟨t, ht0, htSmall, hAct⟩ := exists_activity_rate_of_mem_omegaU1FS hp
  set q : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * t
  have hq0 : 0 ≤ q := by positivity
  have hqSmall : q < 1 / 1024 := by
    have h1 : q ≤ (2 : ℝ) ^ 20 * 64 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exp_three_le_64' (by positivity)) ht0
    linarith
  have hPlaq : ∀ (U : Finset PlaqZ4) (p₀ : PlaqZ4),
      ∑ γ ∈ (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r),
        ‖zU1C p γ‖ * Real.exp (aPlaq γ + bPlaq γ) ≤ 1 / 24 := fun U p₀ => by
    set T := (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r)
    have hCard : ∀ m : ℕ, (T.filter (fun γ => γ.plaqs.card = m)).card ≤ 42 * (2 ^ 20) ^ m := fun m => by
      let R := insert p₀ (plaqNeighborsZ4 p₀)
      have hRcard : R.card ≤ 21 := (Finset.card_insert_le p₀ _).trans (by have := card_plaqNeighborsZ4_le_twenty p₀; omega)
      have hMaps : ∀ γ ∈ T.filter (fun γ => γ.plaqs.card = m), γ.plaqs ∈ R.biUnion (fun r => frontierClustersZ4 U {r} m) := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hT, hC⟩; rcases Finset.mem_filter.mp hT with ⟨hIn, r, hrγ, hSh⟩
        exact Finset.mem_biUnion.mpr ⟨r,
          if hrp : r = p₀ then hrp ▸ Finset.mem_insert_self _ _ else Finset.mem_insert_of_mem (mem_plaqNeighborsZ4_iff.mpr ⟨hrp, hSh⟩),
          mem_frontierClustersZ4_iff.mpr ⟨mem_clustersIn_iff.mp hIn, hC, fun x hx => ⟨r, hrγ, Finset.mem_singleton_self r, γ.connected r hrγ x hx⟩⟩⟩
      calc (T.filter (fun γ => γ.plaqs.card = m)).card ≤ (R.biUnion (fun r => frontierClustersZ4 U {r} m)).card :=
            Finset.card_le_card_of_injOn PlaqClusterZ4.plaqs hMaps (fun _ _ _ _ h => PlaqClusterZ4.ext h)
        _ ≤ ∑ r ∈ R, (frontierClustersZ4 U {r} m).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ R, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun r _ => by simpa using card_frontierClustersZ4_le U m {r}
        _ ≤ 21 * (2 * (2 ^ 20) ^ m) := by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hRcard
        _ = 42 * (2 ^ 20) ^ m := by ring
    have hTerm : ∀ γ : PlaqClusterZ4, ‖zU1C p γ‖ * Real.exp (aPlaq γ + bPlaq γ) ≤ (Real.exp 3 * t) ^ γ.plaqs.card := fun γ => by
      change ‖zU1C p γ‖ * Real.exp ((γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ)) ≤ _
      rw [show (γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ) = (γ.plaqs.card : ℝ) * 3 by ring,
        Real.exp_nat_mul, mul_comm (Real.exp 3), mul_pow]
      exact mul_le_mul_of_nonneg_right (hAct γ) (pow_nonneg (Real.exp_nonneg 3) _)
    calc _ ≤ ∑ γ ∈ T, (Real.exp 3 * t) ^ γ.plaqs.card := Finset.sum_le_sum fun γ _ => hTerm γ
      _ = ∑ m ∈ Finset.Icc 1 U.card, ((T.filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 3 * t) ^ m := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : PlaqClusterZ4 => γ.plaqs.card) (t := Finset.Icc 1 U.card)]
            · exact Finset.sum_congr rfl fun m _ => by
                rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2], Finset.sum_const, nsmul_eq_mul]
            · intro γ hγ
              exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
                Finset.card_le_card (mem_clustersIn_iff.mp (Finset.mem_filter.mp hγ).1)⟩
      _ ≤ ∑ m ∈ Finset.Icc 1 U.card, 42 * q ^ m := Finset.sum_le_sum fun m _ => by
            have hC : ((T.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 42 * ((2 : ℝ) ^ 20) ^ m := by exact_mod_cast hCard m
            exact (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)).trans_eq
              (by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc])
      _ = 42 * ∑ m ∈ Finset.Icc 1 U.card, q ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 42 * (q ^ 1 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq0 (by linarith) 1 U.card) (by norm_num)
      _ ≤ 1 / 24 := by rw [pow_one, mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - q)]; linarith
  refine ⟨fun U => ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => by change 0 ≤ 2 * _; positivity, fun γ _ => ?_⟩, fun U => ?_⟩
  · have hSub : closedNbhd incompatPlaq (clustersIn U) γ ⊆
        γ.plaqs.biUnion (fun p₀ => (clustersIn U).filter (fun γ' => ∃ r ∈ γ'.plaqs, sharesLinkZ4 p₀ r)) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hIn, p₀, hp₀, r, hr, hSh⟩
      exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hIn, r, hr, hSh⟩⟩
    calc _ ≤ ∑ γ' ∈ γ.plaqs.biUnion _, ‖zU1C p γ'‖ * Real.exp (aPlaq γ' + bPlaq γ') :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ (clustersIn U).filter (fun γ' => ∃ r ∈ γ'.plaqs, sharesLinkZ4 p₀ r),
            ‖zU1C p γ'‖ * Real.exp (aPlaq γ' + bPlaq γ') :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => (hPlaq U p₀).trans (by norm_num)
      _ = aPlaq γ := by simp [aPlaq, PlaqPolymerSystem4D.a]; rfl
  · have hSub : lexEq anchorPlaq (clustersIn U) 0 ⊆
        originPlaqsZ4.biUnion (fun p₀ => (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r)) := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hIn, hAnc⟩
      obtain ⟨p₀, hp₀, hp₀Eq⟩ := (ghSmallBetaSystem 0 0).exists_plaq_base_eq_anchor γ
      change p₀.2 = anchorPlaq γ at hp₀Eq; rw [hAnc] at hp₀Eq
      exact Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_image.mpr ⟨p₀.1, Finset.mem_univ _, Prod.ext rfl hp₀Eq.symm⟩,
        Finset.mem_filter.mpr ⟨hIn, p₀, hp₀, sharesLinkZ4_refl p₀⟩⟩
    calc _ ≤ ∑ γ ∈ originPlaqsZ4.biUnion _, ‖zU1C p γ‖ * Real.exp (aPlaq γ + bPlaq γ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ p₀ ∈ originPlaqsZ4, ∑ γ ∈ (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r),
            ‖zU1C p γ‖ * Real.exp (aPlaq γ + bPlaq γ) :=
            sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ ∑ _p₀ ∈ originPlaqsZ4, (1 / 24 : ℝ) := Finset.sum_le_sum fun p₀ _ => hPlaq U p₀
      _ = 1 / 4 := by rw [Finset.sum_const, card_originPlaqsZ4, nsmul_eq_mul]; norm_num

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
