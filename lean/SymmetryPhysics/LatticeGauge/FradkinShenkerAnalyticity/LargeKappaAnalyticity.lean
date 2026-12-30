/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LargeKappaPolymer

/-!
# Large-`κ` Infinite-Volume Free-Energy Density, BC Independence & Joint Analyticity

Builds on `LargeKappaPolymer.lean` to prove across the entire large-`κ` strip `StripLargeKappa`
(ALL `β ≥ 0`) and its open complex neighborhood `OmegaLargeKappa ⊂ ℂ × ℂ`:

1. **Joint Complex Analyticity (`analyticOnNhd_largeKappaC`):**
   Both `procaFreeEnergyLargeKappaC` and `ghFreeEnergyLargeKappaC` satisfy `AnalyticOnNhd ℂ` on
   `OmegaLargeKappa`, and agree with `procaFreeEnergyLargeKappa` and `ghFreeEnergyLargeKappa` on
   the entire real slice `{p : ℝ × ℝ | ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaLargeKappa}`.
2. **Thermodynamic Limit & Boundary-Condition Independence (`tendsto_freeEnergyLargeKappa_of_mem_omega`):**
   For every real `(β, κ)` in the real slice of `OmegaLargeKappa` (hence all `(β, κ) ∈ StripLargeKappa`),
   every growing 4D box sequence (`∀ ρ, L_k ρ → ∞`), and every fixed boundary condition
   `(E_bdry k, U_bdry k)`, `(1 / ∏ L_k) log Z → freeEnergyLargeKappa`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

private lemma differentiableAt_finset_prod_lk {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℂ → ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun ζ => ∏ i ∈ s, f i ζ) z := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | insert a t ha ih =>
    have hEq : (fun ζ => ∏ i ∈ insert a t, f i ζ) = fun ζ => f a ζ * ∏ i ∈ t, f i ζ :=
      funext fun ζ => Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Complex infinite-volume defect-link polymer free-energy density on `OmegaLargeKappa`. -/
def polyFreeEnergyLargeKappaC (p : ℂ × ℂ) : ℂ :=
  limUnder atTop (fun d => centeredLinkIncC (zLargeKappaC p) d)

/-- Complex infinite-volume unitary-gauge (Proca) free-energy density per site on `OmegaLargeKappa`. -/
def procaFreeEnergyLargeKappaC (p : ℂ × ℂ) : ℂ :=
  6 * p.1 + 4 * p.2 + polyFreeEnergyLargeKappaC p

/-- Complex infinite-volume full gauge–Higgs free-energy density per site on `OmegaLargeKappa`. -/
def ghFreeEnergyLargeKappaC (p : ℂ × ℂ) : ℂ :=
  Complex.log 2 + procaFreeEnergyLargeKappaC p

/-- Real infinite-volume unitary-gauge (Proca) free-energy density per site on the large-`κ` real slice. -/
def procaFreeEnergyLargeKappa (p : ℝ × ℝ) : ℝ :=
  6 * p.1 + 4 * p.2 + linkFreeEnergyDensity (zLargeKappaR p.1 p.2)

/-- Real infinite-volume full gauge–Higgs free-energy density per site on the large-`κ` real slice. -/
def ghFreeEnergyLargeKappa (p : ℝ × ℝ) : ℝ :=
  Real.log 2 + procaFreeEnergyLargeKappa p

private lemma diffAt_neg_log_ratio (z1 : ℂ → LinkClusterZ4 → ℂ) (B T : Finset LinkClusterZ4) (z : ℂ)
    (hPDiff : ∀ U, DifferentiableAt ℂ (fun ζ => polymerZ incompatLink (z1 ζ) U) z)
    (hZne : polymerZ incompatLink (z1 z) B ≠ 0)
    (hHalf : ‖polymerZ incompatLink (z1 z) (B \ T) / polymerZ incompatLink (z1 z) B - 1‖ ≤ 1 / 2) :
    DifferentiableAt ℂ (fun ζ => -(Complex.log (polymerZ incompatLink (z1 ζ) (B \ T) /
      polymerZ incompatLink (z1 ζ) B))) z :=
  (((Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half hHalf)).differentiableAt.comp z
    ((hPDiff (B \ T)).fun_div (hPDiff B) hZne)).neg)

private lemma analyticOnNhd_linkC (zC : ℂ × ℂ → LinkClusterZ4 → ℂ)
    (Ω : Set (ℂ × ℂ)) (hΩ : IsOpen Ω)
    (hKP : ∀ p ∈ Ω, ∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink (zC p) aLink bLink (linkClustersIn U))
    (hOrig : ∀ p ∈ Ω, ∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖zC p δ‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4)
    (hzCont : ∀ δ : LinkClusterZ4, ContinuousOn (fun p => zC p δ) Ω)
    (hzDiff1 : ∀ δ : LinkClusterZ4, ∀ p ∈ Ω, DifferentiableAt ℂ (fun ζ => zC (ζ, p.2) δ) p.1)
    (hzDiff2 : ∀ δ : LinkClusterZ4, ∀ p ∈ Ω, DifferentiableAt ℂ (fun η => zC (p.1, η) δ) p.2) :
    AnalyticOnNhd ℂ (fun p => limUnder atTop (fun d => centeredLinkIncC (zC p) d)) Ω := by
  have hExp0 : Tendsto (fun d : ℕ => 3 * Real.exp (-(d : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le)
        (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
        fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    simpa only [mul_zero] using h1.const_mul 3
  have hUnif : TendstoUniformlyOn (fun d p => centeredLinkIncC (zC p) d)
      (fun p => limUnder atTop (fun d => centeredLinkIncC (zC p) d)) atTop Ω := by
    have hLimAll : ∀ p ∈ Ω, ∀ d : ℕ,
        ‖centeredLinkIncC (zC p) d - limUnder atTop (fun k => centeredLinkIncC (zC p) k)‖ ≤
          3 * Real.exp (-(d : ℝ)) := fun p hp => by
      have hCauchy : CauchySeq (fun d => centeredLinkIncC (zC p) d) := by
        rw [Metric.cauchySeq_iff]; intro ε hε; obtain ⟨N, hN⟩ := ((tendsto_order.mp hExp0).2 ε hε).exists
        refine ⟨N, fun m hm n hn => ?_⟩; rw [dist_eq_norm]
        rcases le_total n m with hnm | hmn
        · exact lt_of_le_of_lt ((norm_centeredLinkIncC_sub_le (hKP p hp) (hOrig p hp) hnm).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(n : ℤ) ≤ -(N : ℤ) by omega))) (by norm_num))) hN
        · rw [norm_sub_rev]
          exact lt_of_le_of_lt ((norm_centeredLinkIncC_sub_le (hKP p hp) (hOrig p hp) hmn).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast (show -(m : ℤ) ≤ -(N : ℤ) by omega))) (by norm_num))) hN
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
      rw [hL.limUnder_eq]; intro d; rw [norm_sub_rev]
      exact le_of_tendsto ((continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hL)
        (Filter.eventually_atTop.mpr ⟨d, fun m hm => norm_centeredLinkIncC_sub_le (hKP p hp) (hOrig p hp) hm⟩)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hExp0.eventually (gt_mem_nhds hε))
    exact Filter.eventually_atTop.mpr ⟨N, fun d hd p hp => by
      rw [dist_eq_norm, norm_sub_rev]; exact (hLimAll p hp d).trans_lt (hN d hd)⟩
  have hPolyZCont : ∀ (U : Finset LinkClusterZ4), ContinuousOn (fun p => polymerZ incompatLink (zC p) U) Ω := fun U => by
    unfold polymerZ; exact continuousOn_finsetSum _ fun Γ _ => continuousOn_finsetProd _ fun δ _ => hzCont δ
  have hContInc : ∀ d : ℕ, ContinuousOn (fun p => centeredLinkIncC (zC p) d) Ω := fun d p hp => by
    let B := lexLe linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let T := lexEq linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    have hZne : polymerZ incompatLink (zC p) B ≠ 0 :=
      polymerZ_ne_zero incompatLink_refl incompatLink_symm
        ((hKP p hp (shiftedBoxLinks (centeredBox d).lo (centeredBox d).L)).mono (A := B) (Finset.filter_subset _ _)).toKoteckyPreissCond
    have hRatioCont : ContinuousWithinAt (fun q =>
        polymerZ incompatLink (zC q) (B \ T) / polymerZ incompatLink (zC q) B) Ω p :=
      (hPolyZCont (B \ T) p hp).div (hPolyZCont B p hp) hZne
    have hLogCont : ContinuousAt Complex.log
        (polymerZ incompatLink (zC p) (B \ T) / polymerZ incompatLink (zC p) B) :=
      (Complex.hasDerivAt_log (mem_slitPlane_of_norm_sub_one_le_half
        (link_ratio_in_half_ball (hKP p hp) (hOrig p hp) d))).continuousAt
    exact (ContinuousAt.comp_continuousWithinAt
      (f := fun q => polymerZ incompatLink (zC q) (B \ T) / polymerZ incompatLink (zC q) B)
      hLogCont hRatioCont).neg
  have hDiff1 : ∀ d (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      ∀ w ∈ closedBall b R, DifferentiableOn ℂ (fun z => centeredLinkIncC (zC (z, w)) d) (ball a R) := fun d a b R _ hSub w hw z hz => by
    have hzw : (z, w) ∈ Ω := hSub ⟨ball_subset_closedBall hz, hw⟩
    let B := lexLe linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let T := lexEq linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    have hPDiff : ∀ U, DifferentiableAt ℂ (fun ζ => polymerZ incompatLink (zC (ζ, w)) U) z := fun U => by
      unfold polymerZ; exact DifferentiableAt.fun_sum fun Γ _ => differentiableAt_finset_prod_lk _ fun δ _ => hzDiff1 δ (z, w) hzw
    have hZne : polymerZ incompatLink (zC (z, w)) B ≠ 0 :=
      polymerZ_ne_zero incompatLink_refl incompatLink_symm
        ((hKP (z, w) hzw (shiftedBoxLinks (centeredBox d).lo (centeredBox d).L)).mono (A := B) (Finset.filter_subset _ _)).toKoteckyPreissCond
    exact (diffAt_neg_log_ratio (fun ζ => zC (ζ, w)) B T z hPDiff hZne
      (link_ratio_in_half_ball (hKP (z, w) hzw) (hOrig (z, w) hzw) d)).differentiableWithinAt
  have hDiff2 : ∀ d (a b : ℂ) (R : ℝ≥0), 0 < R → closedBall a R ×ˢ closedBall b R ⊆ Ω →
      ∀ z ∈ closedBall a R, DifferentiableOn ℂ (fun w => centeredLinkIncC (zC (z, w)) d) (ball b R) := fun d a b R _ hSub z hz w hw => by
    have hzw : (z, w) ∈ Ω := hSub ⟨hz, ball_subset_closedBall hw⟩
    let B := lexLe linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    let T := lexEq linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
    have hPDiff : ∀ U, DifferentiableAt ℂ (fun η => polymerZ incompatLink (zC (z, η)) U) w := fun U => by
      unfold polymerZ; exact DifferentiableAt.fun_sum fun Γ _ => differentiableAt_finset_prod_lk _ fun δ _ => hzDiff2 δ (z, w) hzw
    have hZne : polymerZ incompatLink (zC (z, w)) B ≠ 0 :=
      polymerZ_ne_zero incompatLink_refl incompatLink_symm
        ((hKP (z, w) hzw (shiftedBoxLinks (centeredBox d).lo (centeredBox d).L)).mono (A := B) (Finset.filter_subset _ _)).toKoteckyPreissCond
    exact (diffAt_neg_log_ratio (fun η => zC (z, η)) B T w hPDiff hZne
      (link_ratio_in_half_ball (hKP (z, w) hzw) (hOrig (z, w) hzw) d)).differentiableWithinAt
  exact analyticOnNhd_of_tendstoUniformlyOn_polydiscs hΩ (fun a b R _ hSub => hUnif.mono hSub) hContInc hDiff1 hDiff2

/-- **Joint Complex Analyticity on `OmegaLargeKappa`:** Both `procaFreeEnergyLargeKappaC` and
`ghFreeEnergyLargeKappaC` are `AnalyticOnNhd ℂ` on the open complex domain `OmegaLargeKappa`. -/
theorem analyticOnNhd_largeKappaC :
    AnalyticOnNhd ℂ polyFreeEnergyLargeKappaC OmegaLargeKappa ∧
    AnalyticOnNhd ℂ procaFreeEnergyLargeKappaC OmegaLargeKappa ∧
    AnalyticOnNhd ℂ ghFreeEnergyLargeKappaC OmegaLargeKappa := by
  have hPolyAnalytic : AnalyticOnNhd ℂ polyFreeEnergyLargeKappaC OmegaLargeKappa :=
    analyticOnNhd_linkC zLargeKappaC OmegaLargeKappa isOpen_omegaLargeKappa
      (fun _ hp => (largeKappa_kpDecay_and_origin hp).1)
      (fun _ hp => (largeKappa_kpDecay_and_origin hp).2)
      (fun δ => by
        unfold zLargeKappaC
        exact (Complex.continuous_exp.comp (((continuous_const.mul continuous_snd).mul continuous_const).sub
          ((continuous_const.mul continuous_fst).mul continuous_const))).continuousOn)
      (fun δ p _ => by
        unfold zLargeKappaC; dsimp only
        exact Complex.differentiable_exp.differentiableAt.comp p.1
          ((differentiableAt_const (-2 * p.2 * (δ.links.card : ℂ))).fun_sub
            (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_id).fun_mul
              (differentiableAt_const ((frustPlaqsZ4 δ.links).card : ℂ)))))
      (fun δ p _ => by
        unfold zLargeKappaC; dsimp only
        exact Complex.differentiable_exp.differentiableAt.comp p.2
          ((((differentiableAt_const (-2 : ℂ)).fun_mul differentiableAt_id).fun_mul
            (differentiableAt_const (δ.links.card : ℂ))).fun_sub
            (differentiableAt_const (2 * p.1 * ((frustPlaqsZ4 δ.links).card : ℂ)))))
  have hLin : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => 6 * p.1 + 4 * p.2) OmegaLargeKappa := fun p _ =>
    (analyticAt_const.mul (analyticAt_fst (𝕜 := ℂ))).add (analyticAt_const.mul (analyticAt_snd (𝕜 := ℂ)))
  have hProcaAnalytic : AnalyticOnNhd ℂ procaFreeEnergyLargeKappaC OmegaLargeKappa := hLin.add hPolyAnalytic
  exact ⟨hPolyAnalytic, hProcaAnalytic, analyticOnNhd_const.add hProcaAnalytic⟩

private lemma centeredLinkIncC_ofReal (zR : LinkClusterZ4 → ℝ)
    (hKP : ∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink (fun δ => (zR δ : ℂ)) aLink bLink (linkClustersIn U))
    (d : ℕ) :
    centeredLinkIncC (fun δ => (zR δ : ℂ)) d = ((centeredLinkIncR zR d : ℝ) : ℂ) := by
  let B := lexLe linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
  let T := lexEq linkAnchor (linkBoxPolymers (centeredBox d).lo (centeredBox d).L) 0
  change -(Complex.log (polymerZ incompatLink (fun δ => (zR δ : ℂ)) (B \ T) /
    polymerZ incompatLink (fun δ => (zR δ : ℂ)) B)) =
    ((-(Real.log (polymerZR incompatLink zR (B \ T) / polymerZR incompatLink zR B)) : ℝ) : ℂ)
  rw [← polymerZR_ofReal zR (B \ T), ← polymerZR_ofReal zR B, ← Complex.ofReal_div]
  have hKPd : KoteckyPreissCond incompatLink (fun δ => (zR δ : ℂ)) aLink B :=
    ((hKP (shiftedBoxLinks (centeredBox d).lo (centeredBox d).L)).mono (A := B) (Finset.filter_subset _ _)).toKoteckyPreissCond
  have hPos1 : 0 < polymerZR incompatLink zR (B \ T) :=
    (polymerZR_pos_and_erase_bounds incompatLink_refl incompatLink_symm hKPd (B \ T) Finset.sdiff_subset).1
  have hPos2 : 0 < polymerZR incompatLink zR B :=
    (polymerZR_pos_and_erase_bounds incompatLink_refl incompatLink_symm hKPd B Finset.Subset.rfl).1
  rw [← Complex.ofReal_log (div_pos hPos1 hPos2).le, Complex.ofReal_neg]

private lemma limUnder_centeredLinkIncC_ofReal (zR : LinkClusterZ4 → ℝ)
    (hShift : ∀ w δ, zR (shiftLinkClusterZ4 w δ) = zR δ)
    (hKP : ∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink (fun δ => (zR δ : ℂ)) aLink bLink (linkClustersIn U))
    (hOrig : ∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖(zR δ : ℂ)‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4) :
    limUnder atTop (fun d => centeredLinkIncC (fun δ => (zR δ : ℂ)) d) = ((linkFreeEnergyDensity zR : ℝ) : ℂ) := by
  let LSeq : ℕ → (Fin 4 → ℕ) := fun k _ => k + 1
  have hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop := fun _ => tendsto_add_atTop_nat 1
  have hLimReal := (tendsto_log_linkPolymerZR_div_volume hShift hKP hOrig LSeq hGrow).2
  have hLimC : Tendsto (fun d => centeredLinkIncC (fun δ => (zR δ : ℂ)) d) atTop
      (𝓝 ((linkFreeEnergyDensity zR : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hLimReal).congr
      fun d => (centeredLinkIncC_ofReal zR hKP d).symm
  exact hLimC.limUnder_eq

lemma procaFreeEnergyLargeKappa_eq_re {p : ℝ × ℝ} (hp : ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaLargeKappa) :
    procaFreeEnergyLargeKappa p = (procaFreeEnergyLargeKappaC ((p.1 : ℂ), (p.2 : ℂ))).re := by
  have ⟨hKP, hOrig⟩ := largeKappa_kpDecay_and_origin hp
  have hEq : zLargeKappaC ((p.1 : ℂ), (p.2 : ℂ)) = fun δ => (zLargeKappaR p.1 p.2 δ : ℂ) :=
    funext fun δ => (zLargeKappaR_ofReal p.1 p.2 δ).symm
  rw [hEq] at hKP hOrig
  have hPolyEq : polyFreeEnergyLargeKappaC ((p.1 : ℂ), (p.2 : ℂ)) =
      ((linkFreeEnergyDensity (zLargeKappaR p.1 p.2) : ℝ) : ℂ) := by
    unfold polyFreeEnergyLargeKappaC; rw [hEq]
    exact limUnder_centeredLinkIncC_ofReal (zLargeKappaR p.1 p.2) (zLargeKappaR_shift p.1 p.2) hKP hOrig
  unfold procaFreeEnergyLargeKappa procaFreeEnergyLargeKappaC
  rw [hPolyEq]; simp

lemma ghFreeEnergyLargeKappa_eq_re {p : ℝ × ℝ} (hp : ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaLargeKappa) :
    ghFreeEnergyLargeKappa p = (ghFreeEnergyLargeKappaC ((p.1 : ℂ), (p.2 : ℂ))).re := by
  unfold ghFreeEnergyLargeKappa ghFreeEnergyLargeKappaC
  have h2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [Complex.add_re, ← procaFreeEnergyLargeKappa_eq_re hp, h2, ← Complex.ofReal_log (by norm_num),
    Complex.ofReal_re]

/-- **Thermodynamic Limit & BC Independence on the Large-`κ` Open Real Slice:**
For EVERY real `(β, κ)` with `((β : ℂ), (κ : ℂ)) ∈ OmegaLargeKappa`, EVERY growing box sequence,
and EVERY fixed boundary condition `(E_bdry k, U_bdry k)`, the per-site free-energy densities
converge to `procaFreeEnergyLargeKappa (β, κ)` and `ghFreeEnergyLargeKappa (β, κ)`. -/
theorem tendsto_freeEnergyLargeKappa_of_mem_omega {β κ : ℝ} (hp : ((β : ℂ), (κ : ℂ)) ∈ OmegaLargeKappa)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergyLargeKappa (β, κ))) ∧
    Tendsto (fun k => Real.log (partitionFnGH4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergyLargeKappa (β, κ))) ∧
    (∀ (E_bdry : ∀ k, Finset (Link4D (LSeq k))) (_ : ∀ k, E_bdry k ⊆ boxBoundaryLinks (LSeq k))
      (U_bdry : ∀ k, Z2Config4D (LSeq k)),
      Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (procaFreeEnergyLargeKappa (β, κ))) ∧
      Tendsto (fun k => Real.log (partitionFnGHBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (ghFreeEnergyLargeKappa (β, κ)))) := by
  have ⟨hKP, hOrig⟩ := largeKappa_kpDecay_and_origin hp
  have hEqZ : (fun δ => (zLargeKappaR β κ δ : ℂ)) = zLargeKappaC ((β : ℂ), (κ : ℂ)) :=
    funext (zLargeKappaR_ofReal β κ)
  have hKPr : ∀ U : Finset LinkZ4, KoteckyPreissDecayCond incompatLink (fun δ => (zLargeKappaR β κ δ : ℂ)) aLink bLink (linkClustersIn U) :=
    fun U => by rw [hEqZ]; exact hKP U
  have hOrigR : ∀ U : Finset LinkZ4, ∑ δ ∈ lexEq linkAnchor (linkClustersIn U) 0,
      ‖(zLargeKappaR β κ δ : ℂ)‖ * Real.exp (aLink δ + bLink δ) ≤ 1 / 4 :=
    fun U => by simp_rw [zLargeKappaR_ofReal]; exact hOrig U
  have hPoly := (tendsto_log_linkPolymerZR_div_volume (zLargeKappaR_shift β κ) hKPr hOrigR LSeq hGrow).1
  have hPlaqR := tendsto_card_plaq4D_div_volume LSeq hGrow
  have hLinkR := tendsto_card_link4D_div_volume LSeq hGrow
  have hSiteR := tendsto_card_site4D_div_volume LSeq hGrow
  have hDefDiff0 : Tendsto (fun k => Real.log (defectZ4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)) -
      Real.log (polymerZR incompatLink (zLargeKappaR β κ) (linkBoxPolymers 0 (LSeq k))) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 0) := by
    have hB0 := (tendsto_card_boxBoundaryLinks_div_volume LSeq hGrow).const_mul (12 * |β|)
    rw [mul_zero] at hB0
    refine squeeze_zero_norm' ?_ hB0
    filter_upwards [Filter.eventually_all.mpr fun ρ => (tendsto_atTop.mp (hGrow ρ)) 1] with k hk
    have hVpos : 0 < ∏ ρ : Fin 4, (LSeq k ρ : ℝ) := Finset.prod_pos fun ρ _ => Nat.cast_pos.mpr (by have := hk ρ; omega)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hVpos]
    exact (div_le_div_of_nonneg_right (abs_log_defectZ4D_sub_polymerZR_le _ _ _) hVpos.le).trans_eq (by ring)
  have hDefLim : Tendsto (fun k => Real.log (defectZ4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (linkFreeEnergyDensity (zLargeKappaR β κ))) := by
    have h := hDefDiff0.add hPoly; rw [zero_add] at h; exact h.congr fun k => by ring
  have hProcaFact : ∀ L : Fin 4 → ℕ, partitionFnProca4D L β κ =
      Real.exp (β * (Fintype.card (Z2D4.Plaq4D L) : ℝ) + κ * (Fintype.card (Link4D L) : ℝ)) * defectZ4D L β κ := fun L => by
    rw [partitionFnProca4D, defectZ4D, Finset.mul_sum]
    exact Fintype.sum_equiv (defectConfigEquiv4D L) _ _ fun U => by
      have hU := (defectConfigEquiv4D L).left_inv U
      conv_lhs => rw [← hU]
      exact boltzmannWeightProca4D_eq_vac_mul_defect β κ (defectConfigEquiv4D L U)
  have hProca : Tendsto (fun k => Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergyLargeKappa (β, κ))) := by
    have hSum := ((hPlaqR.mul_const β).add (hLinkR.mul_const κ)).add hDefLim
    refine hSum.congr fun k => ?_
    rw [hProcaFact, Real.log_mul (Real.exp_pos _).ne' (defectZ4D_pos _ _ _).ne', Real.log_exp]
    ring
  have hGH : Tendsto (fun k => Real.log (partitionFnGH4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergyLargeKappa (β, κ))) := by
    have hSum := (hSiteR.mul_const (Real.log 2)).add hProca; rw [one_mul] at hSum
    refine hSum.congr fun k => ?_
    rw [partitionFnGH4D_eq_unitary_gauge, Real.log_mul (by positivity) (partitionFnProca4D_pos _ _ _).ne',
      Real.log_pow, add_div, mul_div_right_comm]
  refine ⟨hProca, hGH, fun E_bdry hEsub U_bdry => ?_⟩
  have hDiff0 : Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)) -
      Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (𝓝 0) := by
    have hBdry0 := (tendsto_card_boxBoundaryLinks_div_volume LSeq hGrow).const_mul (12 * |β| + 2 * |κ| + Real.log 2)
    rw [mul_zero] at hBdry0
    refine squeeze_zero_norm' ?_ hBdry0
    filter_upwards [Filter.eventually_all.mpr fun ρ => (tendsto_atTop.mp (hGrow ρ)) 1] with k hk
    have hVpos : 0 < ∏ ρ : Fin 4, (LSeq k ρ : ℝ) := Finset.prod_pos fun ρ _ => Nat.cast_pos.mpr (by have := hk ρ; omega)
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hVpos]
    calc _ ≤ ((12 * |β| + 2 * |κ| + Real.log 2) * ((E_bdry k).card : ℝ)) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)) :=
          div_le_div_of_nonneg_right (abs_log_partitionFnProcaBC4D_sub_free_le _ _ _ _ _) hVpos.le
      _ ≤ ((12 * |β| + 2 * |κ| + Real.log 2) * ((boxBoundaryLinks (LSeq k)).card : ℝ)) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)) := by
          gcongr; exact hEsub k
      _ = _ := by ring
  have hProcaBC : Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergyLargeKappa (β, κ))) := by
    have h := hDiff0.add hProca; rw [zero_add] at h; exact h.congr fun k => by ring
  have hGHBC : Tendsto (fun k => Real.log (partitionFnGHBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergyLargeKappa (β, κ))) := by
    have hSum := (hSiteR.mul_const (Real.log 2)).add hProcaBC; rw [one_mul] at hSum
    refine hSum.congr fun k => ?_
    rw [partitionFnGHBC4D, Real.log_mul (by positivity) (partitionFnProcaBC4D_pos _ _ _ _ _).ne',
      Real.log_pow, add_div, mul_div_right_comm]
  exact ⟨hProcaBC, hGHBC⟩

/-- **Thermodynamic Limit & BC Independence on `StripLargeKappa`.** -/
theorem tendsto_freeEnergyLargeKappa {β κ : ℝ} (hMem : (β, κ) ∈ StripLargeKappa)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (partitionFnProca4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (procaFreeEnergyLargeKappa (β, κ))) ∧
    Tendsto (fun k => Real.log (partitionFnGH4D (LSeq k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (ghFreeEnergyLargeKappa (β, κ))) ∧
    (∀ (E_bdry : ∀ k, Finset (Link4D (LSeq k))) (_ : ∀ k, E_bdry k ⊆ boxBoundaryLinks (LSeq k))
      (U_bdry : ∀ k, Z2Config4D (LSeq k)),
      Tendsto (fun k => Real.log (partitionFnProcaBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (procaFreeEnergyLargeKappa (β, κ))) ∧
      Tendsto (fun k => Real.log (partitionFnGHBC4D (LSeq k) (E_bdry k) (U_bdry k) β κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
        atTop (𝓝 (ghFreeEnergyLargeKappa (β, κ)))) :=
  tendsto_freeEnergyLargeKappa_of_mem_omega (stripLargeKappa_subset_omegaLargeKappa hMem) LSeq hGrow

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
