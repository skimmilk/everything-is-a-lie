/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4BulkLimit

/-!
# Coupled 4D `SU(N)` Bulk Limit: Non-Vacuity, Strict `1 × 1` Positivity, Pure `SU(3)` Benchmark & Master Theorem

Establishes non-vacuity and strict non-triviality of the coupled 4D pure `SU(N)` Yang–Mills
(`N ≥ 2`, including pure `SU(3)` Yang–Mills, the QCD gauge group) bulk infinite-volume limit
constructed in `LatticeSUND4BulkLimit.lean`:
1. Explicit non-vacuity witnesses: `bulkWindow_nonempty` (`0 < β` with
   `2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`, corresponding to `β ≲ 10⁻¹⁶`) and `bulkPosWindow_nonempty`
   (`0 < β` with `2²⁹ · N² · 2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`, i.e. `2⁷⁴ · N² · e⁵ · (e^{2β} - 1) < 1`).
2. Exact leading boundary-cluster integral `wilsonClusterIntSUNZ4_singlePlaq_eq_fundEigenvalue`
   (`wilsonClusterIntSUNZ4 N v₀ 1 1 β {plaq03At v₀} = (fundEigenvalue N β : ℂ)`), second-moment
   Haar bound `1 / 2 ≤ ∫ (Re Tr W)² dμ` (`integral_suNReTr_sq_ge_half`), and explicit all-`N`
   lower bound `β / (8 N²) ≤ fundEigenvalue N β` for `0 < β ≤ 1 / 4` (`fundEigenvalue_ge`).
3. Uniform strict lower bound `β / (32 N²) ≤ (wilsonRectBulkSUN N lo L v₀ 1 1 β).re` on every
   finite box containing `(v₀, 1, 1)` (`wilsonRectBulkSUN_singlePlaq_re_ge`), passing to strict
   positivity `0 < (wilsonRectBulkLimitSUN N v₀ 1 1 β).re` and nonvanishing
   `wilsonRectBulkLimitSUN N v₀ 1 1 β ≠ 0` (`wilsonRectBulkLimitSUN_singlePlaq_pos`).
4. Explicit pure `SU(3)` Yang–Mills (the QCD gauge group) benchmark
   `su3_ym_bulk_thermodynamic_limit_benchmark` and all-`N` master summary theorem
   `coupled_4d_suN_bulk_thermodynamic_limit_master`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 Filter Topology MeasureTheory
open EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox BoxSubset shiftSiteZ4 boxPlaqsZ4 mem_boxPlaqsZ4_iff boxPolymersSU2
   mem_boxPolymersSU2_iff PolymerSU2Z4 incompatSU2Z4 incompatSU2Z4_refl incompatSU2Z4_symm
   polymersSU2In aSU2 bSU2 plaqTouchingPolymersSU2 LoopFitsInBox rectLink0Z4 rectLink3Z4
   site03Z4 rectLoopEdgesZ4 bdryClustersZ4 forbiddenPolymersZ4 mem_bdryClustersZ4_iff
   mem_forbiddenPolymersZ4_iff forbiddenPolymersZ4_subset loopFitsInBox_of_margin centeredBox_hasMargin)
open EverythingIsALie.LatticeGauge.Z2D4Thermo
  (SiteZ4 LinkZ4 DirPair4 PlaqZ4 stepZ4 plaqEdgesZ4 sharesLinkZ4 sharesLinkZ4_refl
   sharesLinkZ4_symm exp_one_le_four)
noncomputable section

/-! ### 1. Non-Vacuity of `InBulkWindow` and Leading Single-Plaquette Cluster Integral -/

/-- Explicit `N`-independent witness `β₀ > 0` in `InBulkWindow β₀` with `0 < suNBulkStringTension β₀`. -/
theorem bulkWindow_nonempty : ∃ β₀ : ℝ, InBulkWindow β₀ ∧ 0 < suNBulkStringTension β₀ := by
  let β₀ : ℝ := Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) / 2
  have hinv : 0 < ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hq : suNBulkDecayBase β₀ = 1 / 2 := by
    have hexp : Real.exp (2 * β₀) - 1 = ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by
      rw [show 2 * β₀ = Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) by ring, Real.exp_log (by linarith)]; ring
    unfold suNBulkDecayBase; rw [hexp]; have hne : (2 : ℝ) ^ 45 * Real.exp 5 ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ 46 * Real.exp 5 = 2 * ((2 : ℝ) ^ 45 * Real.exp 5) by ring]; field_simp [hne]
  exact ⟨β₀, ⟨hβ0, by rw [hq]; norm_num⟩, suNBulkStringTension_pos ⟨hβ0, by rw [hq]; norm_num⟩⟩

private def plaq03At (v₀ : SiteZ4) : PlaqZ4 := (⟨(0, 3), by decide⟩, v₀)

private lemma rectLoopEdgesZ4_one_one (v₀ : SiteZ4) : rectLoopEdgesZ4 v₀ 1 1 = plaqEdgesZ4 (plaq03At v₀) := by
  ext e; simp only [rectLoopEdgesZ4, plaqEdgesZ4, plaq03At, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  have hFin1 : ∀ (P : Fin 1 → Prop), (∃ x : Fin 1, P x) ↔ P 0 := fun P =>
    ⟨fun ⟨x, hx⟩ => by rw [Fin.eq_zero x] at hx; exact hx, fun h => ⟨0, h⟩⟩
  simp only [hFin1, Fin.val_zero, Nat.cast_one]
  have h1 : rectLink0Z4 v₀ 0 (v₀ 3) = (0, v₀) :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, site03Z4])
  have h2 : rectLink3Z4 v₀ (v₀ 0 + 1) 0 = (3, stepZ4 v₀ 0) :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink3Z4, site03Z4, stepZ4])
  have h3 : rectLink0Z4 v₀ 0 (v₀ 3 + 1) = (0, stepZ4 v₀ 3) :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, site03Z4, stepZ4])
  have h4 : rectLink3Z4 v₀ (v₀ 0) 0 = (3, v₀) :=
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink3Z4, site03Z4])
  rw [h1, h2, h3, h4]; tauto

/-- Exact single-plaquette boundary-cluster integral equals `(fundEigenvalue N β : ℂ)` for all `N ≥ 2`. -/
lemma wilsonClusterIntSUNZ4_singlePlaq_eq_fundEigenvalue {N : ℕ} (hN : 2 ≤ N) (v₀ : SiteZ4) (β : ℝ) :
    wilsonClusterIntSUNZ4 N v₀ 1 1 β {plaq03At v₀} = (fundEigenvalue N β : ℂ) := by
  classical
  have hFit : LoopFitsInBox v₀ SU2D4Coupled.singlePlaqBox v₀ 1 1 := by
    unfold LoopFitsInBox SU2D4Coupled.singlePlaqBox; simp
  have hBox : boxPlaqsZ4 v₀ SU2D4Coupled.singlePlaqBox = {plaq03At v₀} := by
    ext p; rw [mem_boxPlaqsZ4_iff, Finset.mem_singleton]; constructor
    · rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; rintro ⟨hlo, hhi, h1, h2⟩
      have hl1 := hlo 1; have hl2 := hlo 2; dsimp only at hl1 hl2
      fin_cases μ <;> fin_cases ν <;> simp [SU2D4Coupled.singlePlaqBox] at hlt h1 h2 <;> try omega
      have hv : v = v₀ := funext fun ρ => by
        have h1ρ := hlo ρ; have h2ρ := hhi ρ; fin_cases ρ <;> simp [SU2D4Coupled.singlePlaqBox] at h1ρ h2ρ ⊢ <;> omega
      exact Prod.ext (by ext <;> rfl) hv
    · rintro rfl; simp [plaq03At, SU2D4Coupled.singlePlaqBox]
  set γ₀ : PolymerSU2Z4 := ⟨{plaq03At v₀}, Finset.singleton_nonempty _,
    fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
  have hPol : boxPolymersSU2 v₀ SU2D4Coupled.singlePlaqBox = {γ₀} := by
    ext γ; rw [mem_boxPolymersSU2_iff, hBox, Finset.mem_singleton]; constructor
    · intro hSub; rcases γ.nonempty with ⟨p, hp⟩
      exact PolymerSU2Z4.ext (Finset.Subset.antisymm hSub
        (Finset.singleton_subset_iff.mpr (by rwa [Finset.mem_singleton.mp (hSub hp)] at hp)))
    · rintro rfl; exact Finset.Subset.rfl
  have hZden : polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 v₀ SU2D4Coupled.singlePlaqBox) = 1 := by
    rw [hPol, polymerZ_eq_erase_add_mul_sdiff_closedNbhd incompatSU2Z4_refl incompatSU2Z4_symm _ (Finset.mem_singleton_self γ₀)]
    have hz0 : polymerActivitySUNZ4C N β γ₀ = 0 := by simp [polymerActivitySUNZ4C, γ₀, polymerActivitySUNZ4_singleton]
    rw [Finset.erase_singleton, polymerZ_empty, hz0, zero_mul, add_zero]
  have hForb : boxPolymersSU2 v₀ SU2D4Coupled.singlePlaqBox \
      forbiddenPolymersZ4 (boxPolymersSU2 v₀ SU2D4Coupled.singlePlaqBox) (rectLoopEdgesZ4 v₀ 1 1) {plaq03At v₀} = ∅ := by
    ext γ; simp only [Finset.mem_sdiff, mem_forbiddenPolymersZ4_iff, hPol, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hNot⟩; exact hNot ⟨rfl, plaq03At v₀, Finset.mem_singleton_self _, Or.inr ⟨plaq03At v₀, rfl, sharesLinkZ4_refl _⟩⟩
  have hSum := wilsonRectBulkSUN_eq_polymer_sum N hFit β
  rw [wilsonRectBulkSUN_singlePlaq_exact] at hSum
  have hMemP0 : {plaq03At v₀} ∈ bdryClustersZ4 (boxPlaqsZ4 v₀ SU2D4Coupled.singlePlaqBox) (rectLoopEdgesZ4 v₀ 1 1) :=
    mem_bdryClustersZ4_iff.mpr ⟨by rw [hBox], fun q hq => by
      rw [Finset.mem_singleton.mp hq]
      exact ⟨plaq03At v₀, Finset.mem_singleton_self _,
        ⟨(0, v₀), by rw [rectLoopEdgesZ4_one_one]; simp [plaqEdgesZ4, plaq03At], by simp [plaqEdgesZ4, plaq03At]⟩, .refl⟩⟩
  have hSingle : ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 v₀ SU2D4Coupled.singlePlaqBox) (rectLoopEdgesZ4 v₀ 1 1),
      wilsonClusterIntSUNZ4 N v₀ 1 1 β C₀ * (polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β)
        (boxPolymersSU2 v₀ SU2D4Coupled.singlePlaqBox \
          forbiddenPolymersZ4 (boxPolymersSU2 v₀ SU2D4Coupled.singlePlaqBox) (rectLoopEdgesZ4 v₀ 1 1) C₀) /
        polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (boxPolymersSU2 v₀ SU2D4Coupled.singlePlaqBox)) =
      wilsonClusterIntSUNZ4 N v₀ 1 1 β {plaq03At v₀} := by
    rw [Finset.sum_eq_single {plaq03At v₀}]
    · rw [hForb, hZden, polymerZ_empty, div_one, mul_one]
    · intro C₀ hC₀ hne
      have hSub : C₀ ⊆ {plaq03At v₀} := hBox ▸ (mem_bdryClustersZ4_iff.mp hC₀).1
      have hEmp : C₀ = ∅ := (Finset.subset_singleton_iff.mp hSub).resolve_right hne
      have hZero : wilsonClusterIntSUNZ4 N v₀ 1 1 β C₀ = 0 := by
        by_contra hne0
        have := area_le_card_of_wilsonClusterIntSUNZ4_ne_zero hN hFit β (mem_bdryClustersZ4_iff.mp hC₀).1 hne0
        rw [hEmp, Finset.card_empty] at this; omega
      simp [hZero]
    · intro h; exact absurd hMemP0 h
  rw [hSingle] at hSum; exact hSum.symm

/-! ### 2. All-`N` (`N ≥ 2`) Fundamental Eigenvalue Lower Bound `β / (8 N²) ≤ fundEigenvalue N β` -/

private lemma su2_trace_im_eq_zero (W : CompactSU 2) : (W.1.trace).im = 0 := by
  have hdet : W.1 0 0 * W.1 1 1 - W.1 0 1 * W.1 1 0 = 1 := by
    have h : W.1.det = 1 := W.2.2; rwa [Matrix.det_fin_two] at h
  have h00 : star (W.1 0 0) * W.1 0 0 + star (W.1 1 0) * W.1 1 0 = 1 := by
    have h := congrFun (congrFun W.2.1.1 0) 0
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  have h01 : star (W.1 0 0) * W.1 0 1 + star (W.1 1 0) * W.1 1 1 = 0 := by
    have h := congrFun (congrFun W.2.1.1 0) 1
    simpa [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] using h
  have h11 : W.1 1 1 = star (W.1 0 0) := by
    have hdiff : W.1 1 1 - star (W.1 0 0) = 0 := by
      linear_combination -(W.1 1 1 * h00) + star (W.1 0 0) * hdet + W.1 1 0 * h01
    exact sub_eq_zero.mp hdiff
  simp [Matrix.trace, Fin.sum_univ_two, h11]

private lemma suNCenterPhase_sq_ne_one {N : ℕ} (hN : 3 ≤ N) : (suNCenterPhase N) ^ 2 ≠ 1 := by
  intro hEq; rw [suNCenterPhase, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hEq
  rcases hEq with ⟨k, hk⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (k : ℂ) * (N : ℂ) = 2 := by
    have hmul := congrArg (· * (N : ℂ)) hk
    rw [mul_div_assoc', div_mul_cancel₀ _ hN0] at hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((k : ℂ) * (N : ℂ) - 2) * (2 * Real.pi * Complex.I) = 0 by
      push_cast at hmul; linear_combination -hmul)).resolve_right h2piI)
  have hre : (k : ℝ) * (N : ℝ) = 2 := by simpa using congrArg Complex.re h1
  have hNge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0; nlinarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    nlinarith

/-- Second moment of `Re Tr(W)` on `CompactSU N`: `1 / 2 ≤ ∫ (Re Tr W)² dμ(W)` for every `N ≥ 2`. -/
theorem integral_suNReTr_sq_ge_half {N : ℕ} (hN : 2 ≤ N) :
    (1 / 2 : ℝ) ≤ ∫ W : CompactSU N, (suNReTr N W) ^ 2 ∂(suNHaarMeasure N) := by
  have hnorm1 : ∫ W : CompactSU N, ‖W.1.trace‖ ^ 2 ∂(suNHaarMeasure N) = 1 := by
    have h := suN_haar_integral_trace_norm_sq hN
    rw [show (∫ W : CompactSU N, ((‖W.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N)) =
        ((∫ W : CompactSU N, ‖W.1.trace‖ ^ 2 ∂(suNHaarMeasure N) : ℝ) : ℂ) from integral_ofReal] at h
    exact Complex.ofReal_injective h
  by_cases h2 : N = 2
  · subst h2
    have hEq : ∀ W : CompactSU 2, (suNReTr 2 W) ^ 2 = ‖W.1.trace‖ ^ 2 := fun W => by
      rw [Complex.sq_norm, Complex.normSq_apply, su2_trace_im_eq_zero W, mul_zero, add_zero, sq]; rfl
    simp_rw [hEq, hnorm1]; norm_num
  · have hN3 : 3 ≤ N := by omega
    have hTrSq0 : ∫ W : CompactSU N, (W.1.trace) ^ 2 ∂(suNHaarMeasure N) = 0 := by
      have hL := integral_mul_left_eq_self (μ := suNHaarMeasure N) (fun W : CompactSU N => (W.1.trace) ^ 2) (suNCenterGen N hN)
      have hmul : ∀ W : CompactSU N, ((suNCenterGen N hN * W).1.trace) ^ 2 = (suNCenterPhase N) ^ 2 * (W.1.trace) ^ 2 :=
        fun W => by rw [trace_suNCenterGen_mul hN W, mul_pow]
      simp_rw [hmul, integral_const_mul] at hL
      exact (mul_eq_zero.mp (show ((suNCenterPhase N) ^ 2 - 1) * ∫ W : CompactSU N, (W.1.trace) ^ 2 ∂(suNHaarMeasure N) = 0 by
        linear_combination hL)).resolve_left (sub_ne_zero.mpr (suNCenterPhase_sq_ne_one hN3))
    have hSplit : ∀ W : CompactSU N, (suNReTr N W) ^ 2 = (1 / 2 : ℝ) * ‖W.1.trace‖ ^ 2 + (1 / 2 : ℝ) * ((W.1.trace) ^ 2).re :=
      fun W => by
        rw [Complex.sq_norm, Complex.normSq_apply, sq (W.1.trace), Complex.mul_re, suNReTr]; ring
    have hInt1 : Integrable (fun W : CompactSU N => (1 / 2 : ℝ) * ‖W.1.trace‖ ^ 2) (suNHaarMeasure N) :=
      (continuous_const.mul ((continuous_norm.comp (continuous_suN_trace N)).pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hInt2 : Integrable (fun W : CompactSU N => (1 / 2 : ℝ) * ((W.1.trace) ^ 2).re) (suNHaarMeasure N) :=
      (continuous_const.mul (Complex.continuous_re.comp ((continuous_suN_trace N).pow 2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hRe0 : ∫ W : CompactSU N, ((W.1.trace) ^ 2).re ∂(suNHaarMeasure N) = 0 := by
      have hIntC : Integrable (fun W : CompactSU N => (W.1.trace) ^ 2) (suNHaarMeasure N) :=
        ((continuous_suN_trace N).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hre := Complex.reCLM.integral_comp_comm hIntC
      change ∫ W : CompactSU N, ((W.1.trace) ^ 2).re ∂(suNHaarMeasure N) =
        (∫ W : CompactSU N, (W.1.trace) ^ 2 ∂(suNHaarMeasure N)).re at hre
      rw [hre, hTrSq0, Complex.zero_re]
    simp_rw [hSplit]
    rw [integral_add hInt1 hInt2, integral_const_mul, integral_const_mul, hnorm1, hRe0]; norm_num

/-- Explicit all-`N` (`N ≥ 2`) quantitative lower bound `β / (8 N²) ≤ fundEigenvalue N β` for `0 < β ≤ 1 / 4`. -/
theorem fundEigenvalue_ge {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 < β) (hβq : β ≤ 1 / 4) :
    β / (8 * (N : ℝ) ^ 2) ≤ fundEigenvalue N β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPt : ∀ W : CompactSU N, (β / (2 * (N : ℝ))) * (suNReTr N W) ^ 2 ≤ (linkWeight N β W - 1) * suNReTr N W := fun W => by
    set s := suNReTr N W; set x := (β / (N : ℝ)) * s
    have hs : |s| ≤ (N : ℝ) := abs_suNReTr_le N W
    have hxAbs : |x| ≤ β := by
      rw [abs_mul, abs_div, abs_of_pos hβ0, abs_of_pos hNpos]
      calc (β / (N : ℝ)) * |s| ≤ (β / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
        _ = β := div_mul_cancel₀ _ hNpos.ne'
    have hxHalf : x ≤ 1 / 2 := by linarith [(abs_le.mp hxAbs).2]
    have hExpLo : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hExpHi : Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 : (1 - x) * Real.exp x ≤ 1 := by
        have hp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        nlinarith [Real.exp_pos x]
      have h3 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
        have : (1 - x) * (1 + x + 2 * x ^ 2) - 1 = x ^ 2 * (1 - 2 * x) := by ring
        nlinarith [sq_nonneg x]
      nlinarith
    have hRem : -(Real.exp x - 1 - x) * s ≤ 2 * x ^ 2 * (N : ℝ) := by
      have hnn : 0 ≤ Real.exp x - 1 - x := by linarith
      have hle : Real.exp x - 1 - x ≤ 2 * x ^ 2 := by linarith
      have habs := abs_le.mp hs
      nlinarith
    have h2x : 2 * x ^ 2 * (N : ℝ) = (2 * β ^ 2 / (N : ℝ)) * s ^ 2 := by
      simp only [x]; field_simp [hNpos.ne']
    have hxs : x * s = (β / (N : ℝ)) * s ^ 2 := by simp only [x]; ring
    have hMain : (β / (N : ℝ)) * (1 - 2 * β) * s ^ 2 ≤ (Real.exp x - 1) * s := by
      have hId : (Real.exp x - 1) * s = x * s + (Real.exp x - 1 - x) * s := by ring
      rw [hId, hxs]; rw [h2x] at hRem
      have : (β / (N : ℝ)) * (1 - 2 * β) * s ^ 2 = (β / (N : ℝ)) * s ^ 2 - (2 * β ^ 2 / (N : ℝ)) * s ^ 2 := by ring
      linarith
    have hHalf : (β / (2 * (N : ℝ))) * s ^ 2 ≤ (β / (N : ℝ)) * (1 - 2 * β) * s ^ 2 := by
      have h1 : β / (2 * (N : ℝ)) ≤ (β / (N : ℝ)) * (1 - 2 * β) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hNpos]
        have hβ2 : β ≤ 2 * β * (1 - 2 * β) := by nlinarith
        nlinarith [mul_pos hβ0 hNpos]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
    exact hHalf.trans hMain
  have hReTr0 : ∫ W : CompactSU N, suNReTr N W ∂(suNHaarMeasure N) = 0 := by
    have hint : ∀ i : Fin N, Integrable (fun W : CompactSU N => (W.1 i i).re) (suNHaarMeasure N) :=
      fun i => (Complex.continuous_re.comp (continuous_suN_entry N i i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [suNReTr_eq_sum_diag]; rw [integral_finsetSum _ fun i _ => hint i]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hre := Complex.reCLM.integral_comp_comm
      ((continuous_suN_entry N i i).integrable_of_hasCompactSupport (μ := suNHaarMeasure N) (HasCompactSupport.of_compactSpace _))
    change ∫ W : CompactSU N, (W.1 i i).re ∂(suNHaarMeasure N) = (∫ W : CompactSU N, W.1 i i ∂(suNHaarMeasure N)).re at hre
    rw [hre, integral_fund_entry_zero hN i i, Complex.zero_re]
  have hIntNum : β / (4 * (N : ℝ)) ≤ ∫ W : CompactSU N, linkWeight N β W * suNReTr N W ∂(suNHaarMeasure N) := by
    have hi1 : Integrable (fun W : CompactSU N => linkWeight N β W * suNReTr N W) (suNHaarMeasure N) :=
      ((continuous_linkWeight N β).mul (suNReTr_continuous N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun W : CompactSU N => suNReTr N W) (suNHaarMeasure N) :=
      (suNReTr_continuous N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiL : Integrable (fun W : CompactSU N => (β / (2 * (N : ℝ))) * (suNReTr N W) ^ 2) (suNHaarMeasure N) :=
      (continuous_const.mul ((suNReTr_continuous N).pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiR : Integrable (fun W : CompactSU N => (linkWeight N β W - 1) * suNReTr N W) (suNHaarMeasure N) :=
      (((continuous_linkWeight N β).sub continuous_const).mul (suNReTr_continuous N)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hEqSub : ∫ W : CompactSU N, (linkWeight N β W - 1) * suNReTr N W ∂(suNHaarMeasure N) =
        ∫ W : CompactSU N, linkWeight N β W * suNReTr N W ∂(suNHaarMeasure N) := by
      rw [show (fun W => (linkWeight N β W - 1) * suNReTr N W) = fun W => linkWeight N β W * suNReTr N W - suNReTr N W from
          funext fun _ => by ring, integral_sub hi1 hi2, hReTr0, sub_zero]
    have hMono := integral_mono hiL hiR hPt
    rw [integral_const_mul, hEqSub] at hMono
    have hSq := integral_suNReTr_sq_ge_half hN
    calc β / (4 * (N : ℝ)) = (β / (2 * (N : ℝ))) * (1 / 2) := by ring
      _ ≤ (β / (2 * (N : ℝ))) * ∫ W : CompactSU N, (suNReTr N W) ^ 2 ∂(suNHaarMeasure N) :=
          mul_le_mul_of_nonneg_left hSq (by positivity)
      _ ≤ ∫ W : CompactSU N, linkWeight N β W * suNReTr N W ∂(suNHaarMeasure N) := hMono
  have hZle : linkPartition N β ≤ 2 := by
    have h1 : linkPartition N β ≤ Real.exp β := (linkPartition_bounds N hβ0.le).2
    have h2 : Real.exp β ≤ Real.exp (1 / 4 : ℝ) := Real.exp_le_exp.mpr hβq
    have h3 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      have hp : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 4 : ℝ)]
    linarith
  have hEqK : ∫ W, linkKernel N β 1 W * suNReTr N W ∂(suNHaarMeasure N) =
      (∫ W, linkWeight N β W * suNReTr N W ∂(suNHaarMeasure N)) / linkPartition N β := by
    simp_rw [show ∀ W : CompactSU N, linkKernel N β 1 W * suNReTr N W = (linkWeight N β W * suNReTr N W) / linkPartition N β from
      fun W => by unfold linkKernel; rw [one_mul, linkWeight_inv, div_mul_eq_mul_div], integral_div]
  rw [fundEigenvalue, hEqK]
  have hZpos := linkPartition_pos N β
  have hIntNN : 0 ≤ ∫ W, linkWeight N β W * suNReTr N W ∂(suNHaarMeasure N) :=
    (by positivity : (0 : ℝ) ≤ β / (4 * (N : ℝ))).trans hIntNum
  have hDiv : (β / (4 * (N : ℝ))) / 2 ≤ (∫ W, linkWeight N β W * suNReTr N W ∂(suNHaarMeasure N)) / linkPartition N β :=
    div_le_div₀ hIntNN hIntNum hZpos hZle
  calc β / (8 * (N : ℝ) ^ 2) = (1 / (N : ℝ)) * ((β / (4 * (N : ℝ))) / 2) := by ring
    _ ≤ (1 / (N : ℝ)) * ((∫ W, linkWeight N β W * suNReTr N W ∂(suNHaarMeasure N)) / linkPartition N β) :=
        mul_le_mul_of_nonneg_left hDiv (by positivity)

/-! ### 3. Strict Positivity of the Infinite-Volume `1 × 1` Plaquette Limit for All `N ≥ 2` -/

/-- Explicit per-`N` sub-window (`2⁷⁴ · N² · e⁵ · (e^{2β} - 1) < 1`) guaranteeing strict positivity
of `(wilsonRectBulkLimitSUN N v₀ 1 1 β).re`. -/
def InBulkPosWindow (N : ℕ) (β : ℝ) : Prop :=
  0 < β ∧ (2 : ℝ) ^ 29 * (N : ℝ) ^ 2 * suNBulkDecayBase β < 1

lemma inBulkWindow_of_posWindow {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hP : InBulkPosWindow N β) : InBulkWindow β := by
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hP.1] : (0 : ℝ) < 2 * β)]
  have hpos : 0 < suNBulkDecayBase β := mul_pos (by positivity) he2β
  have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  exact ⟨hP.1, by nlinarith [hP.2, hpos, show (1 : ℝ) ≤ (2 : ℝ) ^ 29 * (N : ℝ) ^ 2 by nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 29 by norm_num]]⟩

/-- Uniform strict lower bound `β / (32 N²) ≤ (wilsonRectBulkSUN N lo L v₀ 1 1 β).re` on every box
containing `(v₀, 1, 1)` for every `N ≥ 2` and `InBulkPosWindow N β`. -/
theorem wilsonRectBulkSUN_singlePlaq_re_ge {N : ℕ} (hN : 2 ≤ N) {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4}
    (hFit : LoopFitsInBox lo L v₀ 1 1) {β : ℝ} (hP : InBulkPosWindow N β) :
    β / (32 * (N : ℝ) ^ 2) ≤ (wilsonRectBulkSUN N lo L v₀ 1 1 β).re := by
  classical
  have hW := inBulkWindow_of_posWindow hN hP; have hSmall3 := kp_small3_of_bulkWindow hW
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hP.1] : (0 : ℝ) < 2 * β)]
  have hβQuarter : β ≤ 1 / 4 := by
    have h2β : 2 * β ≤ Real.exp (2 * β) - 1 := by linarith [Real.add_one_le_exp (2 * β)]
    have hE5 : (1 : ℝ) ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
    have : 2 * β * (2 : ℝ) ^ 45 ≤ suNBulkDecayBase β := by
      unfold suNBulkDecayBase; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 45 by positivity]
    nlinarith [hW.2, show (4 : ℝ) ≤ (2 : ℝ) ^ 45 by norm_num]
  have he2β_le : Real.exp (2 * β) - 1 ≤ 4 * β := by
    have h1 : 1 - 2 * β ≤ Real.exp (-2 * β) := by linarith [Real.add_one_le_exp (-2 * β)]
    have hprod : Real.exp (2 * β) * Real.exp (-2 * β) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (2 * β)]
  set U := boxPlaqsZ4 lo L; set B := rectLoopEdgesZ4 v₀ 1 1; set Λ := boxPolymersSU2 lo L; set p₀ := plaq03At v₀
  have hp₀U : p₀ ∈ U := mem_boxPlaqsZ4_iff.mpr (by
    rcases hFit with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨fun ρ => by fin_cases ρ <;> simp [p₀, plaq03At] <;> omega,
      fun ρ => by fin_cases ρ <;> simp [p₀, plaq03At] <;> omega,
      by simp [p₀, plaq03At]; omega, by simp [p₀, plaq03At]; omega⟩)
  have hp₀Mem : {p₀} ∈ bdryClustersZ4 U B := mem_bdryClustersZ4_iff.mpr ⟨Finset.singleton_subset_iff.mpr hp₀U, fun q hq => by
    rw [Finset.mem_singleton.mp hq]
    exact ⟨p₀, Finset.mem_singleton_self _,
      ⟨(0, v₀), by change (0, v₀) ∈ rectLoopEdgesZ4 v₀ 1 1; rw [rectLoopEdgesZ4_one_one]; simp [plaqEdgesZ4, plaq03At],
        by simp [plaqEdgesZ4, p₀, plaq03At]⟩, .refl⟩⟩
  let term (C₀ : Finset PlaqZ4) : ℂ := wilsonClusterIntSUNZ4 N v₀ 1 1 β C₀ *
    (polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (Λ \ forbiddenPolymersZ4 Λ B C₀) /
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) Λ)
  have hDecomp : wilsonRectBulkSUN N lo L v₀ 1 1 β =
      term {p₀} + ∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card), term C₀ := by
    rw [wilsonRectBulkSUN_eq_polymer_sum N hFit β,
      ← Finset.sum_filter_add_sum_filter_not (bdryClustersZ4 U B) (fun S => S.card ≤ 1)]
    have hSmall : ∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => S.card ≤ 1), term C₀ = term {p₀} := by
      rw [Finset.sum_eq_single {p₀}]
      · intro C₀ hC₀ hne; rcases Finset.mem_filter.mp hC₀ with ⟨hBC, hCard1⟩
        have hZero : wilsonClusterIntSUNZ4 N v₀ 1 1 β C₀ = 0 := by
          by_contra hne0
          have hGe := area_le_card_of_wilsonClusterIntSUNZ4_ne_zero hN hFit β (mem_bdryClustersZ4_iff.mp hBC).1 hne0
          rcases Finset.card_eq_one.mp (by omega : C₀.card = 1) with ⟨p, rfl⟩
          have hFiber : p.1.1.1 = 0 ∧ p.1.1.2 = 3 ∧ p.2 0 = v₀ 0 ∧ p.2 3 = v₀ 3 := by
            by_contra hNot; exact hne0 (wilsonClusterIntSUNZ4_eq_zero_of_missing_fiber hN hFit β
              (mem_bdryClustersZ4_iff.mp hBC).1 0 0 fun q hq => by rw [Finset.mem_singleton.mp hq]; simpa using hNot)
          rcases (mem_bdryClustersZ4_iff.mp hBC).2 p (Finset.mem_singleton_self p) with ⟨q, hq, ⟨e, heB, heq⟩, _⟩
          rw [Finset.mem_singleton.mp hq] at heq
          have he12 : e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 := by
            change e ∈ rectLoopEdgesZ4 v₀ 1 1 at heB
            rw [rectLoopEdgesZ4_one_one] at heB; simp only [plaqEdgesZ4, plaq03At, Finset.mem_insert, Finset.mem_singleton] at heB
            rcases heB with rfl | rfl | rfl | rfl <;> simp [stepZ4]
          have hp12 : p.2 1 = e.2 1 ∧ p.2 2 = e.2 2 := by
            rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; dsimp only at hFiber; rcases hFiber with ⟨rfl, rfl, _, _⟩
            simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at heq
            rcases heq with rfl | rfl | rfl | rfl <;> simp [stepZ4]
          exact hne (congrArg (fun x : PlaqZ4 => ({x} : Finset PlaqZ4)) (Prod.ext (Subtype.ext (Prod.ext hFiber.1 hFiber.2.1))
            (funext fun ρ => by fin_cases ρ <;> simp [p₀, plaq03At] <;> omega)))
        simp [term, hZero]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hp₀Mem, by simp⟩) h
    have hGe2 : (bdryClustersZ4 U B).filter (fun S => ¬ S.card ≤ 1) = (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card) := by
      ext S; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
    rw [hSmall, hGe2]
  have hLeadRe : (1 / 2 : ℝ) * fundEigenvalue N β ≤ (term {p₀}).re := by
    set R := polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) (Λ \ forbiddenPolymersZ4 Λ B {p₀}) /
      polymerZ incompatSU2Z4 (polymerActivitySUNZ4C N β) Λ
    have hFsub : forbiddenPolymersZ4 Λ B {p₀} ⊆ plaqTouchingPolymersSU2 Λ p₀ := fun γ hγ => by
      rcases mem_forbiddenPolymersZ4_iff.mp hγ with ⟨hIn, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hq, hSh⟩⟩
      · exact Finset.mem_filter.mpr ⟨hIn, p, hpγ, ⟨e, rectLoopEdgesZ4_one_one v₀ ▸ heB, hep⟩⟩
      · rw [Finset.mem_singleton.mp hq] at hSh; exact Finset.mem_filter.mpr ⟨hIn, p, hpγ, sharesLinkZ4_symm hSh⟩
    have hSumF : ∑ γ ∈ forbiddenPolymersZ4 Λ B {p₀}, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) ≤ 1 / 4 := by
      have h1 : ∑ γ ∈ forbiddenPolymersZ4 Λ B {p₀}, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) ≤
          ∑ γ ∈ plaqTouchingPolymersSU2 Λ p₀, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ + bSU2 γ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans
          (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _))
      have h2 := h1.trans (sum_plaqTouchingPolymersSUN_le N U p₀ hP.1.le hSmall3)
      have h3 : 4 * (84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1))) ≤ suNBulkDecayBase β := by
        unfold suNBulkDecayBase; rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.exp_add]
        have hE2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
        have h336 : (336 : ℝ) ≤ (2 : ℝ) ^ 25 * Real.exp 2 := by nlinarith [show (336 : ℝ) ≤ (2 : ℝ) ^ 25 by norm_num]
        nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20 * Real.exp 3) he2β]
      linarith [hW.2]
    have hDiff : ‖R - 1‖ ≤ 1 / 2 := by
      have h1 : ‖R - 1‖ ≤ Real.exp (∑ γ ∈ forbiddenPolymersZ4 Λ B {p₀}, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) - 1 :=
        polymerZ_sdiff_ratio_sub_one_le incompatSU2Z4_refl incompatSU2Z4_symm
          (koteckyPreissDecayCond_suN_z4 N U hP.1.le hSmall3).toKoteckyPreissCond (forbiddenPolymersZ4_subset Λ B {p₀})
      have hExp : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
        have : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
        have hp : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (1 / 4 : ℝ)]
      linarith [h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr hSumF) 1)]
    have hReR : 1 / 2 ≤ R.re := by
      have := (Complex.abs_re_le_norm (R - 1)).trans hDiff; simp only [Complex.sub_re, Complex.one_re] at this
      linarith [(abs_le.mp this).1]
    have hfPos : 0 < fundEigenvalue N β := (fundEigenvalue_bounds hN hP.1).1
    change (1 / 2 : ℝ) * fundEigenvalue N β ≤ (wilsonClusterIntSUNZ4 N v₀ 1 1 β {p₀} * R).re
    rw [wilsonClusterIntSUNZ4_singlePlaq_eq_fundEigenvalue hN, Complex.re_ofReal_mul]; nlinarith
  have hTailNorm : ‖∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card), term C₀‖ ≤ β / (32 * (N : ℝ) ^ 2) := by
    set u₁ : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)
    have h1 : ‖∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card), term C₀‖ ≤
        2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (1 + 1) * u₁ ^ 2 :=
      (norm_sum_le _ _).trans (bdryClustersZ4_tail_sum_suN_le N lo L v₀ 1 1 2 hW)
    have hEq : 2 * ((2 : ℝ) ^ 12 * Real.exp 2) ^ (1 + 1) * u₁ ^ 2 = suNBulkDecayBase β * u₁ := by
      simp only [u₁, suNBulkDecayBase]; rw [show (5 : ℝ) = 2 + 2 + 1 by norm_num, Real.exp_add, Real.exp_add]; ring
    have hu₁_le : u₁ ≤ (2 : ℝ) ^ 24 * β := by
      have := exp_one_le_four; simp only [u₁]; nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 20 by positivity]
    have hBase : suNBulkDecayBase β ≤ 1 / ((2 : ℝ) ^ 29 * (N : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 29 * (N : ℝ) ^ 2)]; linarith [hP.2]
    calc _ ≤ suNBulkDecayBase β * u₁ := by linarith [h1, hEq]
      _ ≤ (1 / ((2 : ℝ) ^ 29 * (N : ℝ) ^ 2)) * ((2 : ℝ) ^ 24 * β) := mul_le_mul hBase hu₁_le (by positivity) (by positivity)
      _ = β / (32 * (N : ℝ) ^ 2) := by field_simp [hNpos.ne']; ring
  have hReEq : (wilsonRectBulkSUN N lo L v₀ 1 1 β).re =
      (term {p₀}).re + (∑ C₀ ∈ (bdryClustersZ4 U B).filter (fun S => 2 ≤ S.card), term C₀).re := by
    rw [hDecomp, Complex.add_re]
  have hTailRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans hTailNorm)).1
  have hFund := fundEigenvalue_ge hN hP.1 hβQuarter
  have hLeadGe : β / (16 * (N : ℝ) ^ 2) ≤ (term {p₀}).re := by
    have : β / (16 * (N : ℝ) ^ 2) = (1 / 2 : ℝ) * (β / (8 * (N : ℝ) ^ 2)) := by ring
    linarith
  have hHalf32 : β / (32 * (N : ℝ) ^ 2) = β / (16 * (N : ℝ) ^ 2) - β / (32 * (N : ℝ) ^ 2) := by ring
  linarith

/-- **Strict Positivity and Nonvanishing of the Infinite-Volume `1 × 1` Plaquette Limit for All `N ≥ 2`:**
`0 < β / (32 N²) ≤ (wilsonRectBulkLimitSUN N v₀ 1 1 β).re` and `wilsonRectBulkLimitSUN N v₀ 1 1 β ≠ 0`. -/
theorem wilsonRectBulkLimitSUN_singlePlaq_pos {N : ℕ} (hN : 2 ≤ N) (v₀ : SiteZ4) {β : ℝ} (hP : InBulkPosWindow N β) :
    β / (32 * (N : ℝ) ^ 2) ≤ (wilsonRectBulkLimitSUN N v₀ 1 1 β).re ∧
      0 < (wilsonRectBulkLimitSUN N v₀ 1 1 β).re ∧
      wilsonRectBulkLimitSUN N v₀ 1 1 β ≠ 0 := by
  have hW := inBulkWindow_of_posWindow hN hP
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨K, hK⟩ := centeredBox_hasMargin v₀ 1 1 0
  have hLimRe : Tendsto (fun n : ℕ => (wilsonRectBulkSUN N (centeredBox n).lo (centeredBox n).L v₀ 1 1 β).re)
      atTop (nhds (wilsonRectBulkLimitSUN N v₀ 1 1 β).re) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_wilsonRectBulkSUN_centeredBox N v₀ 1 1 hW)
  have hLo : β / (32 * (N : ℝ) ^ 2) ≤ (wilsonRectBulkLimitSUN N v₀ 1 1 β).re :=
    ge_of_tendsto hLimRe
      (Filter.eventually_atTop.mpr ⟨K, fun n hn =>
        wilsonRectBulkSUN_singlePlaq_re_ge hN (loopFitsInBox_of_margin (hK n hn)) hP⟩)
  have hPos : 0 < (wilsonRectBulkLimitSUN N v₀ 1 1 β).re :=
    lt_of_lt_of_le (div_pos hP.1 (by positivity)) hLo
  exact ⟨hLo, hPos, fun h0 => by rw [h0, Complex.zero_re] at hPos; exact lt_irrefl 0 hPos⟩

/-- Explicit witness `β₀ > 0` in `InBulkPosWindow N β₀ ∩ InBulkWindow β₀` with `σ(β₀) > 0` for every `N ≥ 2`. -/
theorem bulkPosWindow_nonempty {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ : ℝ, InBulkPosWindow N β₀ ∧ InBulkWindow β₀ ∧ 0 < suNBulkStringTension β₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let β₀ : ℝ := Real.log (1 + ((2 : ℝ) ^ 75 * (N : ℝ) ^ 2 * Real.exp 5)⁻¹) / 2
  have hinv : 0 < ((2 : ℝ) ^ 75 * (N : ℝ) ^ 2 * Real.exp 5)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hq : (2 : ℝ) ^ 29 * (N : ℝ) ^ 2 * suNBulkDecayBase β₀ = 1 / 2 := by
    have hexp : Real.exp (2 * β₀) - 1 = ((2 : ℝ) ^ 75 * (N : ℝ) ^ 2 * Real.exp 5)⁻¹ := by
      rw [show 2 * β₀ = Real.log (1 + ((2 : ℝ) ^ 75 * (N : ℝ) ^ 2 * Real.exp 5)⁻¹) by ring,
        Real.exp_log (by linarith)]; ring
    unfold suNBulkDecayBase; rw [hexp]
    have hne : (2 : ℝ) ^ 74 * (N : ℝ) ^ 2 * Real.exp 5 ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ 75 * (N : ℝ) ^ 2 * Real.exp 5 = 2 * ((2 : ℝ) ^ 74 * (N : ℝ) ^ 2 * Real.exp 5) by ring,
      show (2 : ℝ) ^ 29 * (N : ℝ) ^ 2 * ((2 : ℝ) ^ 45 * Real.exp 5 * (2 * ((2 : ℝ) ^ 74 * (N : ℝ) ^ 2 * Real.exp 5))⁻¹) =
        ((2 : ℝ) ^ 74 * (N : ℝ) ^ 2 * Real.exp 5) * (2 * ((2 : ℝ) ^ 74 * (N : ℝ) ^ 2 * Real.exp 5))⁻¹ by ring]
    field_simp [hne]
  have hP : InBulkPosWindow N β₀ := ⟨hβ0, by rw [hq]; norm_num⟩
  exact ⟨β₀, hP, inBulkWindow_of_posWindow hN hP, suNBulkStringTension_pos (inBulkWindow_of_posWindow hN hP)⟩

/-! ### 4. Pure `SU(3)` Yang–Mills Benchmark and All-`N` Master Theorem -/

/-- **Pure `SU(3)` Yang–Mills (the QCD gauge group, `N = 3`) Bulk `ℤ⁴` Infinite-Volume Limit Benchmark:**
establishes explicit strong-coupling non-vacuity with strictly positive real part of the `1 × 1`
plaquette limit, centered-cube and arbitrary-exhaustion convergence to the unique complex bulk
limit, exact bulk `ℤ⁴` translation invariance, and the strict infinite-volume area law. -/
theorem su3_ym_bulk_thermodynamic_limit_benchmark :
    (∃ β₀ : ℝ, InBulkPosWindow 3 β₀ ∧ InBulkWindow β₀ ∧ 0 < suNBulkStringTension β₀ ∧
      ∀ v₀ : SiteZ4, 0 < (wilsonRectBulkLimitSUN 3 v₀ 1 1 β₀).re ∧ wilsonRectBulkLimitSUN 3 v₀ 1 1 β₀ ≠ 0) ∧
    (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ w : SiteZ4) (R T : ℕ) (β : ℝ),
      wilsonRectBulkSUN 3 (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T β = wilsonRectBulkSUN 3 lo L v₀ R T β) ∧
    (∀ (v₀ : SiteZ4) (β : ℝ),
      wilsonRectBulkSUN 3 v₀ SU2D4Coupled.singlePlaqBox v₀ 1 1 β = (fundEigenvalue 3 β : ℂ)) ∧
    (∀ {β : ℝ}, InBulkWindow β → 0 < suNBulkStringTension β ∧
      (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond incompatSU2Z4 (polymerActivitySUNZ4C 3 β) aSU2 bSU2 (polymersSU2In U)) ∧
      (∀ (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        Tendsto (fun n : ℕ => wilsonRectBulkSUN 3 (centeredBox n).lo (centeredBox n).L v₀ R T β)
          atTop (nhds (wilsonRectBulkLimitSUN 3 v₀ R T β)) ∧
        ‖wilsonRectBulkLimitSUN 3 v₀ R T β‖ ≤ Real.exp (-suNBulkStringTension β * ((R * T : ℕ) : ℝ)) ∧
        (∀ (lo : ℕ → SiteZ4) (L : ℕ → Fin 4 → ℕ), IsExhaustionZ4 lo L →
          Tendsto (fun k : ℕ => wilsonRectBulkSUN 3 (lo k) (L k) v₀ R T β)
            atTop (nhds (wilsonRectBulkLimitSUN 3 v₀ R T β))) ∧
        (∀ v₁ : SiteZ4, wilsonRectBulkLimitSUN 3 v₀ R T β = wilsonRectBulkLimitSUN 3 v₁ R T β))) := by
  refine ⟨?_, wilsonRectBulkSUN_translate 3, wilsonRectBulkSUN_singlePlaq_exact 3, fun {_β} hW =>
    ⟨suNBulkStringTension_pos hW, fun U => koteckyPreissDecayCond_suN_z4 3 U hW.1.le (kp_small3_of_bulkWindow hW),
      fun v₀ R T hR1 hT1 => ⟨tendsto_wilsonRectBulkSUN_centeredBox 3 v₀ R T hW,
        wilsonRectBulkLimitSUN_area_law (N := 3) (by decide) v₀ R T hR1 hT1 hW,
        fun _ _ hExh => tendsto_wilsonRectBulkSUN_arbitrary_exhaustion 3 hExh v₀ R T hW,
        fun v₁ => wilsonRectBulkLimitSUN_translation_invariant 3 v₀ v₁ R T hW⟩⟩⟩
  obtain ⟨β₀, hP₀, hW₀, hσ₀⟩ := bulkPosWindow_nonempty (N := 3) (by decide)
  exact ⟨β₀, hP₀, hW₀, hσ₀, fun v₀ =>
    let h := wilsonRectBulkLimitSUN_singlePlaq_pos (N := 3) (by decide) v₀ hP₀; ⟨h.2.1, h.2.2⟩⟩

/-- **Master Summary Theorem for Coupled 4D Pure `SU(N)` Yang–Mills (`N ≥ 2`) Bulk `ℤ⁴` Theory:**
Combines explicit strong-coupling non-vacuity and strict `1 × 1` positivity for every `N ≥ 2`,
finite-volume `ℤ⁴` translation invariance, single-plaquette exactness, `N`-uniform and
volume-uniform two-weight Kotecký–Preiss decay, bulk infinite-volume convergence along centered
cubes and every arbitrary `IsExhaustionZ4` exhaustion, exact bulk `ℤ⁴` translation invariance,
and the strict infinite-volume area law. -/
theorem coupled_4d_suN_bulk_thermodynamic_limit_master :
    (∀ {N : ℕ}, 2 ≤ N → ∃ β₀ : ℝ, InBulkPosWindow N β₀ ∧ InBulkWindow β₀ ∧ 0 < suNBulkStringTension β₀ ∧
      ∀ v₀ : SiteZ4, 0 < (wilsonRectBulkLimitSUN N v₀ 1 1 β₀).re ∧ wilsonRectBulkLimitSUN N v₀ 1 1 β₀ ≠ 0) ∧
    (∀ (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ w : SiteZ4) (R T : ℕ) (β : ℝ),
      wilsonRectBulkSUN N (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T β = wilsonRectBulkSUN N lo L v₀ R T β) ∧
    (∀ (N : ℕ) (v₀ : SiteZ4) (β : ℝ),
      wilsonRectBulkSUN N v₀ SU2D4Coupled.singlePlaqBox v₀ 1 1 β = (fundEigenvalue N β : ℂ)) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ {β : ℝ}, InBulkWindow β → 0 < suNBulkStringTension β ∧
      (∀ U : Finset PlaqZ4, KoteckyPreissDecayCond incompatSU2Z4 (polymerActivitySUNZ4C N β) aSU2 bSU2 (polymersSU2In U)) ∧
      (∀ (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        Tendsto (fun n : ℕ => wilsonRectBulkSUN N (centeredBox n).lo (centeredBox n).L v₀ R T β)
          atTop (nhds (wilsonRectBulkLimitSUN N v₀ R T β)) ∧
        ‖wilsonRectBulkLimitSUN N v₀ R T β‖ ≤ Real.exp (-suNBulkStringTension β * ((R * T : ℕ) : ℝ)) ∧
        (∀ (lo : ℕ → SiteZ4) (L : ℕ → Fin 4 → ℕ), IsExhaustionZ4 lo L →
          Tendsto (fun k : ℕ => wilsonRectBulkSUN N (lo k) (L k) v₀ R T β)
            atTop (nhds (wilsonRectBulkLimitSUN N v₀ R T β))) ∧
        (∀ v₁ : SiteZ4, wilsonRectBulkLimitSUN N v₀ R T β = wilsonRectBulkLimitSUN N v₁ R T β))) := by
  refine ⟨fun {N} hN => ?_, wilsonRectBulkSUN_translate, wilsonRectBulkSUN_singlePlaq_exact,
    fun {N} hN {_β} hW =>
      ⟨suNBulkStringTension_pos hW, fun U => koteckyPreissDecayCond_suN_z4 N U hW.1.le (kp_small3_of_bulkWindow hW),
        fun v₀ R T hR1 hT1 => ⟨tendsto_wilsonRectBulkSUN_centeredBox N v₀ R T hW,
          wilsonRectBulkLimitSUN_area_law hN v₀ R T hR1 hT1 hW,
          fun _ _ hExh => tendsto_wilsonRectBulkSUN_arbitrary_exhaustion N hExh v₀ R T hW,
          fun v₁ => wilsonRectBulkLimitSUN_translation_invariant N v₀ v₁ R T hW⟩⟩⟩
  obtain ⟨β₀, hP₀, hW₀, hσ₀⟩ := bulkPosWindow_nonempty hN
  exact ⟨β₀, hP₀, hW₀, hσ₀, fun v₀ =>
    let h := wilsonRectBulkLimitSUN_singlePlaq_pos hN v₀ hP₀; ⟨h.2.1, h.2.2⟩⟩

end
end EverythingIsALie.LatticeGauge.SUND4Bulk
