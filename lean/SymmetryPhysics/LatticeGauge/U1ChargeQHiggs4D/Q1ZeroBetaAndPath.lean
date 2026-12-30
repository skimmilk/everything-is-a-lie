/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.Q1Analyticity

/-!
# Charge-1 Exact `β = 0` Benchmark, Path-Connectedness & Real-Analytic Curve

Completes the global geometry and boundary-value checks for the 4D compact `U(1)` charge-1
Villain–Higgs analyticity region `OpenRegionU1FS ⊃ RegionU1FS`:

1. **Exact `β = 0` Benchmark & `β → 0⁺` Right-Limit (`tendsto_u1Q1FreeEnergy_beta_zero`,
   `tendsto_u1Q1FreeEnergyDensity_nhdsWithin_zero`):**
   At `β = 0`, the infinite-volume per-site free-energy density equals `4 * Real.log (z1HiggsR κ)`
   for every `κ ∈ ℝ`, and `u1Q1FreeEnergyDensity (β, κ) → 4 * Real.log (z1HiggsR κ)` as `β → 0⁺`.
2. **Real-Analytic Connecting Polynomial Curve (`u1Q1BenchmarkCurve`,
   `u1Q1BenchmarkCurve_mem_region`, `u1Q1BenchmarkCurve_analytic`):**
   Explicit degree-80 real-analytic polynomial path joining `(1 / 210, 1 / 100)` in the small-`β`
   strip to `(170, 1 / 100 + 2 ^ 76)` in the deep Higgs wedge inside `RegionU1FS`, along which
   `u1Q1FreeEnergyDensity ∘ u1Q1BenchmarkCurve` is real-analytic on `[0, 1]`.
3. **Path-Connectedness (`isPathConnected_regionU1FS_and_openRegionU1FS`):**
   Both `RegionU1FS` and `OpenRegionU1FS` are path-connected (hence connected).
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

noncomputable section

/-! ### 1. Exact `β = 0` Benchmark & `β → 0⁺` Right-Limit -/

/-- **Exact `β = 0` Per-Site Free-Energy Limit:** For EVERY `κ ∈ ℝ` and every growing box sequence,
`(1 / ∏ L_k) log Z_full(L_k + 1, 1, 0, κ) → 4 * Real.log (z1HiggsR κ)`. -/
theorem tendsto_u1Q1FreeEnergy_beta_zero (κ : ℝ)
    (LSeq : ℕ → (Fin 4 → ℕ)) (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => Real.log (u1ChargeQFullZ (Lplus1 (LSeq k)) 1 0 κ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ)))
      atTop (𝓝 (4 * Real.log (z1HiggsR κ))) := by
  refine ((tendsto_card_link4D_div_volume LSeq hGrow).mul_const (Real.log (z1HiggsR κ))).congr fun k => ?_
  rw [u1ChargeQFullZ_eq_unitaryZ, u1ChargeQUnitaryZ_beta_zero,
    Fintype.card_congr (boxCell1EquivLink4D (LSeq k)), Real.log_pow, mul_div_right_comm]

private lemma abs_hatVillainR_zero_sub_one_le {β : ℝ} (hβ : 0 < β)
    (hSmall : Real.exp (-((1 : ℝ) / β) / 2) ≤ 1 / 8) :
    |hatVillainR β 0 - 1| ≤ 3 * Real.exp (-((1 : ℝ) / β) / 2) := by
  have hβC : 0 < (β : ℂ).re := by simpa using hβ
  set r : ℝ := Real.exp (-((1 : ℝ) / β) / 2)
  have hrPos : 0 < r := Real.exp_pos _
  have hrLt1 : r < 1 := lt_of_le_of_lt hSmall (by norm_num)
  have hTermLe : ∀ k : ℤ, k ≠ 0 →
      ‖Complex.exp (-((k : ℂ) ^ 2) / (2 * (β : ℂ))) * u1Char k 0‖ ≤ r ^ k.natAbs := fun k hk0 => by
    rw [norm_hatVillainC_term, invRe_ofReal hβ,
      show r ^ k.natAbs = Real.exp (-((k.natAbs : ℝ) * (1 / β) / 2)) from by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    refine Real.exp_le_exp.mpr ?_
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk0
    have hkSq : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hEq : (k : ℝ) ^ 2 = (k.natAbs : ℝ) ^ 2 := by
        rw [← sq_abs (k : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hEq]; nlinarith
    nlinarith [one_div_pos.mpr hβ]
  have hS := summable_hatVillainC hβC 0
  set S0 : Finset ℤ := {0}
  have hMem0 : ∀ k : ((S0 : Set ℤ)ᶜ : Set ℤ), k.1 ≠ 0 := fun k hk => k.2 (by simp [S0, hk])
  have hFinLe : ∀ F : Finset ((S0 : Set ℤ)ᶜ : Set ℤ),
      ∑ k ∈ F, ‖Complex.exp (-((k.1 : ℂ) ^ 2) / (2 * (β : ℂ))) * u1Char k.1 0‖ ≤ 2 * (r / (1 - r)) := fun F => by
    set N : ℕ := F.sup (fun k => k.1.natAbs)
    have hPart : ∀ P : ((S0 : Set ℤ)ᶜ : Set ℤ) → Prop, [DecidablePred P] →
        Set.InjOn (fun k : ((S0 : Set ℤ)ᶜ : Set ℤ) => k.1.natAbs) (F.filter P) →
        ∑ k ∈ F.filter P, r ^ k.1.natAbs ≤ r / (1 - r) := fun P _ hInj => by
      have hMaps : ∀ k ∈ F.filter P, k.1.natAbs ∈ Finset.Icc 1 N := fun k hk =>
        Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (hMem0 k),
          Finset.le_sup (f := fun j : ((S0 : Set ℤ)ᶜ : Set ℤ) => j.1.natAbs) (Finset.mem_filter.mp hk).1⟩
      have hSumImg : ∑ k ∈ F.filter P, r ^ k.1.natAbs = ∑ m ∈ (F.filter P).image (fun k => k.1.natAbs), r ^ m :=
        (Finset.sum_image (fun a ha b hb h => hInj ha hb h)).symm
      rw [hSumImg]
      calc _ ≤ ∑ m ∈ Finset.Icc 1 N, r ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hMaps) fun _ _ _ => pow_nonneg hrPos.le _
        _ ≤ r ^ 1 / (1 - r) := geom_sum_Icc_le hrPos.le hrLt1 1 N
        _ = r / (1 - r) := by rw [pow_one]
    have hSplitF : ∑ k ∈ F, r ^ k.1.natAbs =
        ∑ k ∈ F.filter (fun k => 0 < k.1), r ^ k.1.natAbs + ∑ k ∈ F.filter (fun k => ¬ 0 < k.1), r ^ k.1.natAbs :=
      (Finset.sum_filter_add_sum_filter_not F (fun k => 0 < k.1) (fun k => r ^ k.1.natAbs)).symm
    have hPos : ∑ k ∈ F.filter (fun k => 0 < k.1), r ^ k.1.natAbs ≤ r / (1 - r) :=
      hPart _ fun a ha b hb hab => by
        dsimp only at hab
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        exact Subtype.ext (by omega)
    have hNeg : ∑ k ∈ F.filter (fun k => ¬ 0 < k.1), r ^ k.1.natAbs ≤ r / (1 - r) :=
      hPart _ fun a ha b hb hab => by
        dsimp only at hab
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        have ha0 : a.1 ≠ 0 := hMem0 a
        have hb0 : b.1 ≠ 0 := hMem0 b
        exact Subtype.ext (by omega)
    calc ∑ k ∈ F, ‖Complex.exp (-((k.1 : ℂ) ^ 2) / (2 * (β : ℂ))) * u1Char k.1 0‖
        ≤ ∑ k ∈ F, r ^ k.1.natAbs := Finset.sum_le_sum fun k _ => hTermLe k.1 (hMem0 k)
      _ ≤ 2 * (r / (1 - r)) := by linarith
  have hB0 : ‖hatVillainC (β : ℂ) 0 - 1‖ ≤ 2 * (r / (1 - r)) := by
    have hSplit := hS.sum_add_tsum_compl (s := S0)
    have h0 : Complex.exp (-(((0 : ℤ) : ℂ) ^ 2) / (2 * (β : ℂ))) * u1Char 0 0 = 1 := by
      rw [show u1Char 0 0 = 1 from by rw [show (0 : U1) = ((0 : ℝ) : U1) from rfl, u1Char_coe]; simp]; simp
    rw [show ∑ x ∈ S0, Complex.exp (-((x : ℂ) ^ 2) / (2 * (β : ℂ))) * u1Char x 0 = 1 by
      rw [Finset.sum_singleton]; exact h0] at hSplit
    have hSub : hatVillainC (β : ℂ) 0 - 1 =
        ∑' k : ((S0 : Set ℤ)ᶜ : Set ℤ), Complex.exp (-((k.1 : ℂ) ^ 2) / (2 * (β : ℂ))) * u1Char k.1 0 := by
      unfold hatVillainC; exact sub_eq_of_eq_add' hSplit.symm
    rw [hSub]
    exact (norm_tsum_le_tsum_norm (hS.norm.subtype _)).trans
      (le_of_tendsto (hS.norm.subtype _).hasSum (Filter.Eventually.of_forall hFinLe))
  have hEqAbs : |hatVillainR β 0 - 1| = ‖hatVillainC (β : ℂ) 0 - 1‖ := by
    rw [hatVillainC_ofReal hβ, show (hatVillainR β 0 : ℂ) - 1 = (((hatVillainR β 0 - 1 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]
  have hS2 : 2 * (r / (1 - r)) ≤ 3 * r := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - r)]; nlinarith [Real.exp_pos (-((1 : ℝ) / β) / 2)]
  rw [hEqAbs]; linarith

/-- **Exact `β → 0⁺` Right-Limit:** For EVERY `κ ∈ ℝ`, `u1Q1FreeEnergyDensity (β, κ) → 4 * Real.log (z1HiggsR κ)`
as `β → 0⁺`. -/
theorem tendsto_u1Q1FreeEnergyDensity_nhdsWithin_zero (κ : ℝ) :
    Tendsto (fun β : ℝ => u1Q1FreeEnergyDensity (β, κ)) (𝓝[>] 0) (𝓝 (4 * Real.log (z1HiggsR κ))) := by
  have hInvInf : Tendsto (fun β : ℝ => -((1 : ℝ) / β) / 2) (𝓝[>] 0) atBot := by
    have h1 : Tendsto (fun β : ℝ => (1 : ℝ) / β) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have h2 : Tendsto (fun β : ℝ => -((1 : ℝ) / β)) (𝓝[>] 0) atBot := tendsto_neg_atTop_atBot.comp h1
    have h3 : Tendsto (fun x : ℝ => x / 2) atBot atBot :=
      Filter.tendsto_atBot.mpr fun b => Filter.eventually_atBot.mpr ⟨2 * b, fun x hx => by linarith⟩
    exact h3.comp h2
  have hR0 : Tendsto (fun β : ℝ => Real.exp (-((1 : ℝ) / β) / 2)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hInvInf
  have hHatLim : Tendsto (fun β : ℝ => Real.log (hatVillainR β 0)) (𝓝[>] 0) (𝓝 0) := by
    have hHat1 : Tendsto (fun β : ℝ => hatVillainR β 0) (𝓝[>] 0) (𝓝 1) := by
      have hEv : ∀ᶠ β : ℝ in 𝓝[>] 0, |hatVillainR β 0 - 1| ≤ 3 * Real.exp (-((1 : ℝ) / β) / 2) := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 200 by norm_num)] with β hβ
        have hMem := stripSmallBetaU1_subset_omegaSmallBetaU1 (p := (β, κ)) ⟨hβ.1, hβ.2.le⟩
        exact abs_hatVillainR_zero_sub_one_le hβ.1 (by have := hMem.2.2.1.le; rwa [invRe_ofReal hβ.1] at this)
      have hSub0 : Tendsto (fun β : ℝ => hatVillainR β 0 - 1) (𝓝[>] 0) (𝓝 0) :=
        squeeze_zero_norm' hEv (by simpa only [mul_zero] using hR0.const_mul 3)
      have h1 := hSub0.add (tendsto_const_nhds (x := (1 : ℝ)))
      simpa only [sub_add_cancel, zero_add] using h1
    have hL := (Real.continuousAt_log one_ne_zero).tendsto.comp hHat1
    rw [Real.log_one] at hL; exact hL
  have hPolyLim : Tendsto (fun β : ℝ => (u1Q1PolymerSystem β κ).freeEnergyDensity) (𝓝[>] 0) (𝓝 0) := by
    set C : ℝ := 6 * 84 * (2 : ℝ) ^ 20 * 64 * 160
    have hEv : ∀ᶠ β : ℝ in 𝓝[>] 0, |(u1Q1PolymerSystem β κ).freeEnergyDensity| ≤ C * Real.exp (-((1 : ℝ) / β) / 2) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 200 by norm_num)] with β hβ
      have hSB : ((β : ℂ), (κ : ℂ)) ∈ OmegaSmallBetaU1 :=
        stripSmallBetaU1_subset_omegaSmallBetaU1 (p := (β, κ)) ⟨hβ.1, hβ.2.le⟩
      have hp : (β, κ) ∈ OpenRegionU1FS := Or.inl hSB
      obtain ⟨hKPr, _⟩ := u1Q1PolymerSystem_kp_real hp
      set r : ℝ := Real.exp (-((1 : ℝ) / β) / 2)
      set t : ℝ := 160 * r
      set q : ℝ := (2 : ℝ) ^ 20 * Real.exp 3 * t
      have hInv : invRe (β : ℂ) = 1 / β := invRe_ofReal hβ.1
      have hqSmall : q < 1 / 1024 := by
        have h1 : q ≤ (2 : ℝ) ^ 20 * 64 * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exp_three_le_64' (by positivity)) (by positivity)
        have h2 : (2 : ℝ) ^ 36 * t < 1 := by simpa [t, r, hInv] using hSB.2.2.2
        linarith
      have hAct : ∀ γ : PlaqClusterZ4, |zU1R β κ γ| ≤ t ^ γ.plaqs.card := fun γ => by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, zU1R_ofReal hβ.1 κ]
        set E := plaqSetLinksZ4 γ.plaqs
        have hEtaBnd : ∀ u : U1, ‖etaVillainC (β : ℂ) u‖ ≤ 10 * r := fun u => by
          have := (norm_etaVillainC_smallBeta (by simpa using hβ.1) hSB.2.2.1.le u).2.2
          rwa [hInv] at this
        have hNormHiggs : ∀ u : U1, ‖higgsLinkWeightC (κ : ℂ) u‖ = Real.exp (κ * u1Cos u) := fun u => by
          unfold higgsLinkWeightC; rw [Complex.norm_exp]; simp [Complex.mul_re]
        have hProdExp : ∫ A : E → U1, (∏ e : E, Real.exp (κ * u1Cos (A e))) ∂(μLinkSetZ4 E) = (z1HiggsR κ) ^ E.card := by
          unfold μLinkSetZ4
          rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : E) (u : U1) => Real.exp (κ * u1Cos u))]; simp [z1HiggsR]
        have hIntNorm : ‖∫ A : E → U1, (∏ q ∈ γ.plaqs, etaVillainC (β : ℂ) (plaqAngleZ4 (extLinkCfg A) q)) *
            (∏ e : E, higgsLinkWeightC (κ : ℂ) (A e)) ∂(μLinkSetZ4 E)‖ ≤ (10 * r) ^ γ.plaqs.card * (z1HiggsR κ) ^ E.card := by
          have hOpen : IsOpen ({z : ℂ | 0 < z.re} ×ˢ (Set.univ : Set U1)) :=
            (isOpen_lt continuous_const Complex.continuous_re).prod isOpen_univ
          have hEtaC : Continuous (fun u : U1 => etaVillainC (β : ℂ) u) :=
            ((continuous_iff_continuousAt.mpr fun u =>
              ContinuousAt.comp (g := fun q : ℂ × U1 => hatVillainC q.1 q.2) (f := fun v : U1 => ((β : ℂ), v))
                (continuousOn_hatVillainC.continuousAt (hOpen.mem_nhds (x := ((β : ℂ), u)) ⟨by simpa using hβ.1, Set.mem_univ _⟩))
                (continuousAt_const.prodMk continuousAt_id)).div_const _).sub continuous_const
          have hContN : Continuous (fun A : E → U1 =>
              (∏ q ∈ γ.plaqs, etaVillainC (β : ℂ) (plaqAngleZ4 (extLinkCfg A) q)) * (∏ e : E, higgsLinkWeightC (κ : ℂ) (A e))) :=
            (continuous_finsetProd _ fun q _ => hEtaC.comp (continuous_plaqAngleZ4_ext q)).mul
              (continuous_finsetProd _ fun e _ => Complex.continuous_exp.comp
                (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_u1Cos.comp (continuous_apply e)))))
          calc _ ≤ ∫ A : E → U1, ‖(∏ q ∈ γ.plaqs, etaVillainC (β : ℂ) (plaqAngleZ4 (extLinkCfg A) q)) *
                (∏ e : E, higgsLinkWeightC (κ : ℂ) (A e))‖ ∂(μLinkSetZ4 E) := norm_integral_le_integral_norm _
            _ ≤ ∫ A : E → U1, (10 * r) ^ γ.plaqs.card * (∏ e : E, Real.exp (κ * u1Cos (A e))) ∂(μLinkSetZ4 E) :=
                integral_mono (hContN.integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _)).norm
                  ((continuous_const.mul (continuous_finsetProd _ fun e _ => Real.continuous_exp.comp
                    (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e))))).integrable_of_hasCompactSupport
                    (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _))
                  fun A => by
                    rw [norm_mul, norm_prod, norm_prod]; simp_rw [hNormHiggs]
                    exact mul_le_mul_of_nonneg_right
                      ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => hEtaBnd _).trans_eq (Finset.prod_const _))
                      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
            _ = (10 * r) ^ γ.plaqs.card * (z1HiggsR κ) ^ E.card := by rw [integral_const_mul, hProdExp]
        unfold zU1C; rw [norm_mul, norm_inv, norm_pow, z1HiggsC_ofReal, Complex.norm_real, Real.norm_of_nonneg (z1HiggsR_pos κ).le]
        calc ((z1HiggsR κ) ^ E.card)⁻¹ * ‖∫ A : E → U1, _ ∂(μLinkSetZ4 E)‖
            ≤ ((z1HiggsR κ) ^ E.card)⁻¹ * ((10 * r) ^ γ.plaqs.card * (z1HiggsR κ) ^ E.card) :=
              mul_le_mul_of_nonneg_left hIntNorm (inv_nonneg.mpr (pow_nonneg (z1HiggsR_pos κ).le _))
          _ = (10 * r) ^ γ.plaqs.card := by field_simp [(pow_pos (z1HiggsR_pos κ) _).ne']
          _ ≤ (160 * r) ^ γ.plaqs.card := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.exp_pos _).le)
              (by nlinarith [Real.exp_pos (-((1 : ℝ) / β) / 2)]) _
      have hOrigM : ∀ U : Finset PlaqZ4,
          ∑ γ ∈ lexEq (u1Q1PolymerSystem β κ).anchor ((u1Q1PolymerSystem β κ).polymersIn U) 0,
            |(u1Q1PolymerSystem β κ).zR γ| * Real.exp ((u1Q1PolymerSystem β κ).a γ + (u1Q1PolymerSystem β κ).b γ) ≤
            C * r := fun U => by
        have hPlaq : ∀ p₀ : PlaqZ4,
            ∑ γ ∈ (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r),
              |zU1R β κ γ| * Real.exp (aPlaq γ + bPlaq γ) ≤ 84 * (2 : ℝ) ^ 20 * 64 * 160 * r := fun p₀ => by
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
          have hTerm : ∀ γ : PlaqClusterZ4, |zU1R β κ γ| * Real.exp (aPlaq γ + bPlaq γ) ≤ (Real.exp 3 * t) ^ γ.plaqs.card := fun γ => by
            change |zU1R β κ γ| * Real.exp ((γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ)) ≤ _
            rw [show (γ.plaqs.card : ℝ) + 2 * (γ.plaqs.card : ℝ) = (γ.plaqs.card : ℝ) * 3 by ring,
              Real.exp_nat_mul, mul_comm (Real.exp 3), mul_pow]
            exact mul_le_mul_of_nonneg_right (hAct γ) (pow_nonneg (Real.exp_nonneg 3) _)
          calc _ ≤ ∑ γ ∈ T, (Real.exp 3 * t) ^ γ.plaqs.card := Finset.sum_le_sum fun γ _ => hTerm γ
            _ = ∑ m ∈ Finset.Icc 1 U.card, ((T.filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 3 * t) ^ m := by
                  rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : PlaqClusterZ4 => γ.plaqs.card) (t := Finset.Icc 1 U.card)]
                  · exact Finset.sum_congr rfl fun m _ => by
                      rw [Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2], Finset.sum_const, nsmul_eq_mul]
                  · intro γ hγ; exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
                      Finset.card_le_card (mem_clustersIn_iff.mp (Finset.mem_filter.mp hγ).1)⟩
            _ ≤ ∑ m ∈ Finset.Icc 1 U.card, 42 * q ^ m := Finset.sum_le_sum fun m _ => by
                  have hC : ((T.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 42 * ((2 : ℝ) ^ 20) ^ m := by exact_mod_cast hCard m
                  exact (mul_le_mul_of_nonneg_right hC (pow_nonneg (by positivity) m)).trans_eq
                    (by rw [mul_assoc, ← mul_pow]; simp only [q, mul_assoc])
            _ = 42 * ∑ m ∈ Finset.Icc 1 U.card, q ^ m := (Finset.mul_sum _ _ _).symm
            _ ≤ 42 * (q ^ 1 / (1 - q)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le (by positivity) (by linarith) 1 U.card) (by norm_num)
            _ ≤ 84 * q := by rw [pow_one, mul_div_assoc', div_le_iff₀ (by linarith : 0 < 1 - q)]; nlinarith [show 0 ≤ q by positivity]
            _ ≤ 84 * (2 : ℝ) ^ 20 * 64 * 160 * r := by
                have hE := exp_three_le_64'
                dsimp only [q, t]; nlinarith [Real.exp_pos (-((1 : ℝ) / β) / 2)]
        have hSub : lexEq anchorPlaq (clustersIn U) 0 ⊆
            originPlaqsZ4.biUnion (fun p₀ => (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r)) := fun γ hγ => by
          rcases Finset.mem_filter.mp hγ with ⟨hIn, hAnc⟩
          obtain ⟨p₀, hp₀, hp₀Eq⟩ := (ghSmallBetaSystem 0 0).exists_plaq_base_eq_anchor γ
          change p₀.2 = anchorPlaq γ at hp₀Eq; rw [hAnc] at hp₀Eq
          exact Finset.mem_biUnion.mpr ⟨p₀, Finset.mem_image.mpr ⟨p₀.1, Finset.mem_univ _, Prod.ext rfl hp₀Eq.symm⟩,
            Finset.mem_filter.mpr ⟨hIn, p₀, hp₀, sharesLinkZ4_refl p₀⟩⟩
        calc _ ≤ ∑ γ ∈ originPlaqsZ4.biUnion _, |zU1R β κ γ| * Real.exp (aPlaq γ + bPlaq γ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
          _ ≤ ∑ p₀ ∈ originPlaqsZ4, ∑ γ ∈ (clustersIn U).filter (fun γ => ∃ r ∈ γ.plaqs, sharesLinkZ4 p₀ r),
                |zU1R β κ γ| * Real.exp (aPlaq γ + bPlaq γ) :=
                sum_biUnion_le_of_nonneg _ _ _ fun _ => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
          _ ≤ ∑ _p₀ ∈ originPlaqsZ4, (84 * (2 : ℝ) ^ 20 * 64 * 160 * r) := Finset.sum_le_sum fun p₀ _ => hPlaq p₀
          _ = C * r := by rw [Finset.sum_const, card_originPlaqsZ4, nsmul_eq_mul]; dsimp only [C]; ring
      exact ((u1Q1PolymerSystem β κ).tendsto_centeredIncrement (M₀ := C * r) (by positivity) hKPr hOrigM).2.1
    exact squeeze_zero_norm' hEv (by simpa only [mul_zero] using hR0.const_mul C)
  have hSum := ((tendsto_const_nhds (x := 4 * Real.log (z1HiggsR κ))).add (hHatLim.const_mul 6)).add hPolyLim
  simpa only [u1Q1FreeEnergyDensity, mul_zero, add_zero] using hSum

/-! ### 2. Connectedness of `OpenRegionU1FS` & Explicit Real-Analytic Connecting Curve -/

/-- Explicit degree-80 real-analytic polynomial curve connecting the small-`β`, small-`κ` corner
`(1 / 210, 1 / 100)` to the deep Higgs point `(170, 1 / 100 + 2 ^ 76)` inside `RegionU1FS`. -/
def u1Q1BenchmarkCurve (t : ℝ) : ℝ × ℝ :=
  (1 / 210 + (170 - 1 / 210) * t ^ 80, 1 / 100 + (2 : ℝ) ^ 76 * t)

lemma u1Q1BenchmarkCurve_zero : u1Q1BenchmarkCurve 0 = (1 / 210, 1 / 100) := by
  unfold u1Q1BenchmarkCurve; norm_num

lemma u1Q1BenchmarkCurve_one : u1Q1BenchmarkCurve 1 = (170, 1 / 100 + (2 : ℝ) ^ 76) := by
  unfold u1Q1BenchmarkCurve; norm_num

lemma u1Q1BenchmarkCurve_mem_region {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    u1Q1BenchmarkCurve t ∈ RegionU1FS := by
  have hβPos : 0 < (u1Q1BenchmarkCurve t).1 := by
    unfold u1Q1BenchmarkCurve; dsimp only; have : 0 ≤ t ^ 80 := pow_nonneg ht.1 80; linarith
  by_cases hHalf : t ≤ 1 / 2
  · left; refine ⟨hβPos, ?_⟩
    unfold u1Q1BenchmarkCurve; dsimp only
    have hPow : t ^ 80 ≤ (1 / 2 : ℝ) ^ 80 := pow_le_pow_left₀ ht.1 hHalf 80
    have hSmall : (170 - 1 / 210 : ℝ) * (1 / 2 : ℝ) ^ 80 ≤ 1 / 200 - 1 / 210 := by norm_num
    nlinarith
  · right; refine ⟨hβPos, ?_⟩
    push Not at hHalf
    unfold u1Q1BenchmarkCurve at hβPos ⊢; dsimp only at hβPos ⊢
    have hβLe : 1 / 210 + (170 - 1 / 210) * t ^ 80 ≤ 170 := by
      have : t ^ 80 ≤ 1 := pow_le_one₀ ht.1 ht.2; nlinarith
    have hSq : (1 / 210 + (170 - 1 / 210) * t ^ 80) ^ 2 ≤ 170 ^ 2 := by
      nlinarith [hβPos, hβLe]
    have hConst : (2 : ℝ) ^ 58 * (170 ^ 2 + 1) ≤ (2 : ℝ) ^ 75 := by norm_num
    nlinarith

/-- **Real Analyticity Along the Connecting Polynomial Curve:**
`u1Q1FreeEnergyDensity ∘ u1Q1BenchmarkCurve` is real-analytic (`AnalyticOnNhd ℝ`) on `[0, 1]`. -/
theorem u1Q1BenchmarkCurve_analytic :
    AnalyticOnNhd ℝ (u1Q1FreeEnergyDensity ∘ u1Q1BenchmarkCurve) (Set.Icc 0 1) := fun t ht => by
  have hAn1 : AnalyticAt ℝ (fun s : ℝ => (1 / 210 : ℝ) + (170 - 1 / 210) * s ^ 80) t :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 80))
  have hAn2 : AnalyticAt ℝ (fun s : ℝ => (1 / 100 : ℝ) + (2 : ℝ) ^ 76 * s) t :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact (analyticOnNhd_u1Q1FreeEnergyDensity.1 _ (regionU1FS_subset_openRegionU1FS (u1Q1BenchmarkCurve_mem_region ht))).comp
    (hAn1.prod hAn2)

/-- **Path-Connectedness of `RegionU1FS` and `OpenRegionU1FS`.** -/
theorem isPathConnected_regionU1FS_and_openRegionU1FS :
    IsPathConnected RegionU1FS ∧ IsPathConnected OpenRegionU1FS ∧ IsConnected OpenRegionU1FS := by
  have hOvl : ((1 / 210 : ℝ), (2 : ℝ) ^ 74) ∈ RegionU1FS := Or.inl ⟨by norm_num, by norm_num⟩
  have hOvlOpen : ((1 / 210 : ℝ), (2 : ℝ) ^ 74) ∈ OpenRegionU1FS := regionU1FS_subset_openRegionU1FS hOvl
  have hJoinSmall : ∀ p ∈ StripSmallBetaU1, JoinedIn RegionU1FS p (1 / 210, (2 : ℝ) ^ 74) := fun p hp =>
    (Convex.isPathConnected (s := StripSmallBetaU1) (by
      intro x hx y hy a b ha hb hab
      have hmin : 0 < min x.1 y.1 := lt_min hx.1 hy.1
      refine ⟨?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      · nlinarith [min_le_left x.1 y.1, min_le_right x.1 y.1, hmin, ha, hb, hab]
      · nlinarith [hx.2, hy.2, ha, hb, hab])
      ⟨(1 / 210, (2 : ℝ) ^ 74), ⟨by norm_num, by norm_num⟩⟩).joinedIn
      p hp (1 / 210, (2 : ℝ) ^ 74) ⟨by norm_num, by norm_num⟩ |>.mono Set.subset_union_left
  have hJoinWedge : ∀ p ∈ WedgeHiggsU1, JoinedIn RegionU1FS p (1 / 210, (2 : ℝ) ^ 74) := fun p hp => by
    set M : ℝ := max p.2 ((2 : ℝ) ^ 58 * ((max p.1 (1 / 210)) ^ 2 + 1)) + (2 : ℝ) ^ 74
    have hMge : ∀ β : ℝ, 0 < β → β ≤ max p.1 (1 / 210) → (2 : ℝ) ^ 58 * (β ^ 2 + 1) ≤ M := fun β hβ hLe => by
      have hSq : β ^ 2 ≤ (max p.1 (1 / 210)) ^ 2 := by nlinarith
      have h1 : (2 : ℝ) ^ 58 * (β ^ 2 + 1) ≤ (2 : ℝ) ^ 58 * ((max p.1 (1 / 210)) ^ 2 + 1) := by nlinarith
      have h2 : (2 : ℝ) ^ 58 * ((max p.1 (1 / 210)) ^ 2 + 1) ≤ max p.2 ((2 : ℝ) ^ 58 * ((max p.1 (1 / 210)) ^ 2 + 1)) := le_max_right _ _
      dsimp only [M]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 74 by positivity]
    have hSeg1 : JoinedIn RegionU1FS p (p.1, M) := by
      refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * M), by fun_prop⟩, by simp, by simp⟩, fun t => Or.inr ⟨hp.1, ?_⟩⟩
      change (2 : ℝ) ^ 58 * (p.1 ^ 2 + 1) ≤ (1 - (t : ℝ)) * p.2 + (t : ℝ) * M
      have hM1 : p.2 ≤ M := by dsimp only [M]; linarith [le_max_left p.2 ((2 : ℝ) ^ 58 * ((max p.1 (1 / 210)) ^ 2 + 1)), show (0 : ℝ) ≤ (2 : ℝ) ^ 74 by positivity]
      have hConv : p.2 ≤ (1 - (t : ℝ)) * p.2 + (t : ℝ) * M := by nlinarith [t.2.1, t.2.2]
      exact hp.2.trans hConv
    have hSeg2 : JoinedIn RegionU1FS (p.1, M) (1 / 210, M) := by
      refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) * p.1 + (t : ℝ) * (1 / 210), M), by fun_prop⟩, by simp, by simp⟩, fun t => Or.inr ⟨?_, ?_⟩⟩
      · change 0 < (1 - (t : ℝ)) * p.1 + (t : ℝ) * (1 / 210)
        have hmin : 0 < min p.1 (1 / 210) := lt_min hp.1 (by norm_num)
        nlinarith [min_le_left p.1 (1 / 210), min_le_right p.1 (1 / 210), hmin, t.2.1, t.2.2]
      · change (2 : ℝ) ^ 58 * (((1 - (t : ℝ)) * p.1 + (t : ℝ) * (1 / 210)) ^ 2 + 1) ≤ M
        have hmin : 0 < min p.1 (1 / 210) := lt_min hp.1 (by norm_num)
        exact hMge _ (by nlinarith [min_le_left p.1 (1 / 210), min_le_right p.1 (1 / 210), hmin, t.2.1, t.2.2])
          (by nlinarith [le_max_left p.1 (1 / 210), le_max_right p.1 (1 / 210), t.2.1, t.2.2])
    have hSeg3 : JoinedIn RegionU1FS (1 / 210, M) (1 / 210, (2 : ℝ) ^ 74) :=
      (hJoinSmall (1 / 210, M) ⟨by norm_num, by norm_num⟩)
    exact (hSeg1.trans hSeg2).trans hSeg3
  have hPCReg : IsPathConnected RegionU1FS := ⟨(1 / 210, (2 : ℝ) ^ 74), hOvl, fun p hp =>
    (hp.elim (hJoinSmall p) (hJoinWedge p)).symm⟩
  have hPCOpen : IsPathConnected OpenRegionU1FS := by
    refine ⟨(1 / 210, (2 : ℝ) ^ 74), hOvlOpen, fun p hp => ?_⟩
    rcases hp with hSB | hHW
    · have hβPos : 0 < p.1 := by simpa using hSB.1
      have hJoin : JoinedIn OpenRegionU1FS p (1 / 210, (2 : ℝ) ^ 74) := by
        have hSeg1 : JoinedIn OpenRegionU1FS p (min p.1 (1 / 210), p.2) := by
          refine ⟨⟨⟨fun t => ((1 - (t : ℝ)) * p.1 + (t : ℝ) * min p.1 (1 / 210), p.2), by fun_prop⟩, by simp, by simp⟩, fun t => Or.inl ?_⟩
          have hmin : 0 < min p.1 (1 / 210) := lt_min hβPos (by norm_num)
          have hbPos : 0 < (1 - (t : ℝ)) * p.1 + (t : ℝ) * min p.1 (1 / 210) := by
            have hle : min p.1 (1 / 210) ≤ p.1 := min_le_left _ _
            nlinarith [t.2.1, t.2.2, hmin, hle]
          have hbLe : (1 - (t : ℝ)) * p.1 + (t : ℝ) * min p.1 (1 / 210) ≤ p.1 := by
            nlinarith [min_le_left p.1 (1 / 210), t.2.1, t.2.2]
          have hInvGe : invRe (p.1 : ℂ) ≤ invRe (((1 - (t : ℝ)) * p.1 + (t : ℝ) * min p.1 (1 / 210) : ℝ) : ℂ) := by
            rw [invRe_ofReal hβPos, invRe_ofReal hbPos]; exact one_div_le_one_div_of_le hbPos hbLe
          have hExpLe : Real.exp (-invRe (((1 - (t : ℝ)) * p.1 + (t : ℝ) * min p.1 (1 / 210) : ℝ) : ℂ) / 2) ≤
              Real.exp (-invRe (p.1 : ℂ) / 2) := Real.exp_le_exp.mpr (by linarith)
          exact ⟨by simpa using hbPos, by simp, lt_of_le_of_lt hExpLe hSB.2.2.1,
            lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExpLe (by norm_num)) (by positivity)) hSB.2.2.2⟩
        have hSeg2 : JoinedIn OpenRegionU1FS (min p.1 (1 / 210), p.2) (1 / 210, (2 : ℝ) ^ 74) :=
          (hJoinSmall (min p.1 (1 / 210), p.2) ⟨lt_min hβPos (by norm_num), (min_le_right _ _).trans (by norm_num)⟩).mono
            regionU1FS_subset_openRegionU1FS
        exact hSeg1.trans hSeg2
      exact hJoin.symm
    · have hβPos : 0 < p.1 := by simpa using hHW.1
      set M : ℝ := max p.2 ((2 : ℝ) ^ 58 * (p.1 ^ 2 + 1))
      have hSeg1 : JoinedIn OpenRegionU1FS p (p.1, M) := by
        refine ⟨⟨⟨fun t => (p.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * M), by fun_prop⟩, by simp, by simp⟩, fun t => Or.inr ?_⟩
        have hκGe : p.2 ≤ (1 - (t : ℝ)) * p.2 + (t : ℝ) * M := by nlinarith [le_max_left p.2 ((2 : ℝ) ^ 58 * (p.1 ^ 2 + 1)), t.2.1, t.2.2]
        have hκ1 : 1 < (1 - (t : ℝ)) * p.2 + (t : ℝ) * M := lt_of_lt_of_le (by simpa using hHW.2.2.2.1) hκGe
        have hDivLe : 184320 * villainTailBound (invRe (p.1 : ℂ)) / ((1 - (t : ℝ)) * p.2 + (t : ℝ) * M) ≤
            184320 * villainTailBound (invRe (p.1 : ℂ)) / p.2 :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (villainTailBound_nonneg (invRe_pos hHW.1)))
            (by linarith [show (1 : ℝ) < p.2 by simpa using hHW.2.2.2.1]) hκGe
        exact ⟨hHW.1, hHW.2.1, by simp, by simpa using hκ1,
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hDivLe (by positivity)) (by simpa using hHW.2.2.2.2)⟩
      have hSeg2 : JoinedIn OpenRegionU1FS (p.1, M) (1 / 210, (2 : ℝ) ^ 74) :=
        (hJoinWedge (p.1, M) ⟨hβPos, le_max_right _ _⟩).mono regionU1FS_subset_openRegionU1FS
      exact (hSeg1.trans hSeg2).symm
  exact ⟨hPCReg, hPCOpen, hPCOpen.isConnected⟩

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
