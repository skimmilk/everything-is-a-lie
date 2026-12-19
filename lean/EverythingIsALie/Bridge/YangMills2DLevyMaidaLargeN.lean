/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DDouglasKazakovStrongSaddle
import EverythingIsALie.Bridge.YangMills2DLevyMaidaQuantile

/-!
# Lévy–Maïda Finite-`N` to Large-`N` Free-Energy Convergence on `S²` for 2D `U(N)` and `SU(N)` Yang–Mills

Proves the exact Lévy–Maïda (2015) / Douglas–Kazakov finite-`N` to large-`N` free-energy
convergence theorem on the 2-sphere `S²` for both continuum `U(N)` and `SU(N)` 2D Yang–Mills
theory across ALL continuum areas `A > 0` (covering both the small-area Wigner semicircle
phase `0 < A ≤ π²` and the strong-coupling elliptic phase `A > π²`):

1. **Weyl-denominator Stirling asymptotics (`weylDenomLogNorm_bounds`, `tendsto_weylDenomLogNorm`):**
   exact limit `-(2 / N²) ∑_{i < j} log((j - i) / N) → 3 / 2` via `dkBoxDensity`.
2. **Large-`N` upper bound (`uNSphereZ_largeN_upper_bound`):**
   area splitting `A = (A - δ) + δ`, empirical box-density smoothing `empDensity N h` +
   `dk_variational_free_energy_eq`, and 1D product Gaussian tail bound.
3. **Large-`N` lower bound (`uNSphereZ_largeN_lower_bound`):**
   stretched saddle density `stretchDensity (1 - η) (dkSaddleDensity A)` + unified quantile
   witness `exists_quantile_witness_capped`, valid simultaneously for `0 < A ≤ π²` and `A > π²`.
4. **Main convergence and master phase-transition theorems:**
   `tendsto_uN_sphere_free_energy_dk`, `tendsto_suN_sphere_free_energy_dk`, and
   `yang_mills_2d_levy_maida_largeN_master`.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.Bridge.YangMills2DSUN
open scoped BigOperators Real

noncomputable section

/-! ### Section 1: Weyl-Denominator Asymptotics (`weylDenomLogNorm N → 3 / 2`) -/

/-- Normalized logarithmic Weyl denominator `-(2 / N²) ∑_{i < j} log((j - i) / N)`. -/
def weylDenomLogNorm (N : ℕ) : ℝ :=
  -(2 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
    if i < j then Real.log (((j.1 - i.1 : ℕ) : ℝ) / (N : ℝ)) else 0

lemma log_uNShiftedDim_sq {N : ℕ} (hN : 1 ≤ N) {h : Fin N → ℤ} (hh : StrictAnti h) :
    (1 / (N : ℝ) ^ 2) * Real.log ((uNShiftedDim N h) ^ 2) =
      (2 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) else 0) +
        weylDenomLogNorm N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [Real.log_pow, Nat.cast_ofNat]
  have hlog_prod : Real.log (uNShiftedDim N h) =
      ∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) - Real.log (((j.1 - i.1 : ℕ) : ℝ) / (N : ℝ)) else 0 := by
    have hne_ij : ∀ i j : Fin N, (if i < j then (((h i - h j : ℤ) : ℝ) / ((j.1 - i.1 : ℕ) : ℝ)) else 1) ≠ 0 := fun i j => by
      split_ifs with hij
      · exact div_ne_zero (by exact_mod_cast (Int.sub_pos.mpr (hh hij)).ne') (by exact_mod_cast (Nat.sub_pos_of_lt hij).ne')
      · exact one_ne_zero
    unfold uNShiftedDim
    rw [Real.log_prod fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hne_ij i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_prod fun j _ => hne_ij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · have h1 : (0 : ℝ) < ((h i - h j : ℤ) : ℝ) := by exact_mod_cast Int.sub_pos.mpr (hh hij)
      have h2 : (0 : ℝ) < ((j.1 - i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hij
      rw [Real.log_div h1.ne' h2.ne', Real.log_div h1.ne' hNpos.ne', Real.log_div h2.ne' hNpos.ne']; ring
    · exact Real.log_one
  rw [hlog_prod]
  have hsplit : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) -
          Real.log (((j.1 - i.1 : ℕ) : ℝ) / (N : ℝ)) else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i < j then Real.log (((h i - h j : ℤ) : ℝ) / (N : ℝ)) else 0) -
      (∑ i : Fin N, ∑ j : Fin N, if i < j then Real.log (((j.1 - i.1 : ℕ) : ℝ) / (N : ℝ)) else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [hsplit, weylDenomLogNorm]; ring

/-- Quantitative two-sided Stirling bounds on `weylDenomLogNorm N` via `dkBoxDensity`. -/
theorem weylDenomLogNorm_bounds {N : ℕ} (hN : 2 ≤ N) :
    (3 / 2 : ℝ) - (Real.log (N : ℝ) + 6) / (N : ℝ) ≤ weylDenomLogNorm N ∧
      weylDenomLogNorm N ≤ (3 / 2 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let h₀ : Fin N → ℤ := fun i => ((N - 1 - i.1 : ℕ) : ℤ)
  have hh₀ : StrictAnti h₀ := fun i j hij => by
    dsimp only [h₀]; have hj : j.1 < N := j.isLt; have hij' : i.1 < j.1 := hij; omega
  have hdiff : ∀ i j : Fin N, i < j → ((h₀ i - h₀ j : ℤ) : ℝ) = ((j.1 - i.1 : ℕ) : ℝ) := fun i j hij => by
    dsimp only [h₀]; have hj : j.1 < N := j.isLt; have hij' : i.1 < j.1 := hij
    exact_mod_cast (show ((N - 1 - i.1 : ℕ) : ℤ) - ((N - 1 - j.1 : ℕ) : ℤ) = ((j.1 - i.1 : ℕ) : ℤ) by omega)
  have hae : empDensity N h₀ =ᵐ[volume] dkBoxDensity := by
    have hbox_eq : ∀ i : Fin N,
        empBox N h₀ i = Ioc (1 / 2 - ((i.1 : ℝ) + 1) / (N : ℝ)) (1 / 2 - (i.1 : ℝ) / (N : ℝ)) := fun i => by
      unfold empBox empCenter h₀
      have hc : ((N - 1 - i.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (i.1 : ℝ) := by
        have hi : i.1 < N := i.isLt
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      push_cast; rw [hc]
      congr 1 <;> (field_simp [hNpos.ne']; ring)
    have hne : ∀ᵐ x ∂volume, x ≠ -(1 / 2 : ℝ) := by
      rw [ae_iff]; simp only [not_not]; exact measure_singleton _
    filter_upwards [hne] with x hx
    by_cases hin : -(1 / 2 : ℝ) < x ∧ x ≤ 1 / 2
    · rw [dkBoxDensity, if_pos (abs_le.mpr ⟨hin.1.le, hin.2⟩)]
      let k : ℕ := Int.toNat ⌊(N : ℝ) * (1 / 2 - x)⌋
      have hfl_nn : 0 ≤ ⌊(N : ℝ) * (1 / 2 - x)⌋ := Int.floor_nonneg.mpr (by nlinarith [hin.2])
      have hk_ltN : k < N := by
        have h1 : (⌊(N : ℝ) * (1 / 2 - x)⌋ : ℝ) < (N : ℝ) := lt_of_le_of_lt (Int.floor_le _) (by nlinarith [hin.1])
        have h2 : ⌊(N : ℝ) * (1 / 2 - x)⌋ < (N : ℤ) := by exact_mod_cast h1
        omega
      let i₀ : Fin N := ⟨k, hk_ltN⟩
      have hmem : x ∈ empBox N h₀ i₀ := by
        rw [hbox_eq i₀, mem_Ioc]
        have hcast : (i₀.1 : ℝ) = (⌊(N : ℝ) * (1 / 2 - x)⌋ : ℝ) := by
          dsimp only [i₀, k]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
        have hfl1 : (i₀.1 : ℝ) ≤ (N : ℝ) * (1 / 2 - x) := by rw [hcast]; exact Int.floor_le _
        have hfl2 : (N : ℝ) * (1 / 2 - x) < (i₀.1 : ℝ) + 1 := by rw [hcast]; exact Int.lt_floor_add_one _
        exact ⟨by linarith [(lt_div_iff₀ hNpos).mpr (by linarith : (1 / 2 - x) * (N : ℝ) < (i₀.1 : ℝ) + 1)],
          by linarith [(div_le_iff₀ hNpos).mpr (by linarith : (i₀.1 : ℝ) ≤ (1 / 2 - x) * (N : ℝ))]⟩
      unfold empDensity; rw [Finset.sum_eq_single i₀]
      · simp [hmem]
      · intro j _ hji
        exact Set.indicator_of_notMem (Set.disjoint_left.mp (empBox_disjoint (by omega) hh₀ hji.symm) hmem) _
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dkBoxDensity, if_neg (fun habs => hin ⟨lt_of_le_of_ne (abs_le.mp habs).1 hx.symm, (abs_le.mp habs).2⟩)]
      unfold empDensity
      refine Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun hmem => hin ?_) _
      rw [hbox_eq i, mem_Ioc] at hmem
      have hi_le : ((i.1 : ℝ) + 1) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast i.isLt)
      have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) / (N : ℝ) := by positivity
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hlogE : dkLogEnergy (empDensity N h₀) = -(3 / 2 : ℝ) := by
    rw [dkLogEnergy_congr_ae (empDensity_csb (by omega) h₀) dkBoxDensity_csb hae, dkLogEnergy_dkBoxDensity]
  have hsum_eq : (∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h₀ i - h₀ j : ℤ) : ℝ) / (N : ℝ)) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then Real.log (((j.1 - i.1 : ℕ) : ℝ) / (N : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [hdiff i j hij]
    · rfl
  constructor
  · have hup := discrete_log_le_dkLogEnergy_empDensity hN hh₀
    rw [hsum_eq, hlogE] at hup; unfold weylDenomLogNorm; linarith
  · have hlow : -(3 / 2 : ℝ) ≤ (2 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((j.1 - i.1 : ℕ) : ℝ) / (N : ℝ)) else 0 := by
      rw [← hlogE, dkLogEnergy_empDensity (by omega) h₀, sum_boxLogPair_split]
      have hdiag_nonpos : (1 / (N : ℝ) ^ 2) * ((N : ℝ) * (-(3 / 2 : ℝ) - Real.log (N : ℝ))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hNpos.le
          (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N))]))
      have hpair_ub : (∑ i : Fin N, ∑ j : Fin N,
            if i < j then (boxLogPair ((h₀ i - h₀ j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) ≤
          ∑ i : Fin N, ∑ j : Fin N, if i < j then Real.log (((j.1 - i.1 : ℕ) : ℝ) / (N : ℝ)) else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs with hij
        · rw [hdiff i j hij, Real.log_div (by exact_mod_cast (Nat.sub_pos_of_lt hij).ne') hNpos.ne']
          linarith [boxLogPair_le_log (Nat.sub_pos_of_lt hij)]
        · exact le_rfl
      have hmul := mul_le_mul_of_nonneg_left hpair_ub (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2)
      rw [mul_add, show (1 / (N : ℝ) ^ 2) * (2 * ∑ i : Fin N, ∑ j : Fin N,
            if i < j then (boxLogPair ((h₀ i - h₀ j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0) =
          (2 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N,
            if i < j then (boxLogPair ((h₀ i - h₀ j : ℤ) : ℝ) - Real.log (N : ℝ)) else 0 by ring]
      linarith
    unfold weylDenomLogNorm; linarith

private lemma tendsto_log_div_nat :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, pow_one, one_mul, add_zero] using h

/-- Exact Stirling limit `weylDenomLogNorm N → 3 / 2` as `N → ∞`. -/
theorem tendsto_weylDenomLogNorm : Tendsto weylDenomLogNorm atTop (nhds (3 / 2 : ℝ)) := by
  have h6 : Tendsto (fun N : ℕ => (6 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo : Tendsto (fun N : ℕ => (3 / 2 : ℝ) - (Real.log (N : ℝ) + 6) / (N : ℝ))
      atTop (nhds (3 / 2 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub (tendsto_log_div_nat.add h6)
    rw [add_zero, sub_zero] at h; exact h.congr fun N => by ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    (by filter_upwards [eventually_ge_atTop 2] with N hN; exact (weylDenomLogNorm_bounds hN).1)
    (by filter_upwards [eventually_ge_atTop 2] with N hN; exact (weylDenomLogNorm_bounds hN).2)

/-! ### Section 2: Large-`N` Upper Bound via Area Splitting and Product Gaussian Tail -/

private lemma summable_and_tsum_prod_fin {f : ℤ → ℝ} (hf_nn : ∀ m, 0 ≤ f m) (hf : Summable f) :
    ∀ N : ℕ, Summable (fun g : Fin N → ℤ => ∏ i : Fin N, f (g i)) ∧
      ∑' g : Fin N → ℤ, ∏ i : Fin N, f (g i) = (∑' m : ℤ, f m) ^ N := by
  intro N
  induction N with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton]; simp
  | succ n ih =>
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ => ℤ)
    have hcongr : (fun p : ℤ × (Fin n → ℤ) => ∏ i : Fin (n + 1), f (e p i)) =
        fun p => f p.1 * ∏ i : Fin n, f (p.2 i) := funext fun p => by
      simp [e, Fin.prod_univ_succ]
    have hprod_sum : Summable (fun p : ℤ × (Fin n → ℤ) => f p.1 * ∏ i : Fin n, f (p.2 i)) := by
      refine (summable_prod_of_nonneg (fun p => mul_nonneg (hf_nn p.1) (Finset.prod_nonneg fun _ _ => hf_nn _))).mpr
        ⟨fun m => ih.1.mul_left (f m), ?_⟩
      change Summable (fun m : ℤ => ∑' g : Fin n → ℤ, f m * ∏ i : Fin n, f (g i))
      rw [show (fun m : ℤ => ∑' g : Fin n → ℤ, f m * ∏ i : Fin n, f (g i)) = fun m => f m * (∑' k : ℤ, f k) ^ n from
        funext fun m => by rw [tsum_mul_left, ih.2]]
      exact hf.mul_right _
    have hsum_succ : Summable (fun g : Fin (n + 1) → ℤ => ∏ i : Fin (n + 1), f (g i)) := by
      rw [← e.summable_iff]; change Summable (fun p : ℤ × (Fin n → ℤ) => ∏ i : Fin (n + 1), f (e p i)); rwa [hcongr]
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq]; change (∑' p : ℤ × (Fin n → ℤ), ∏ i : Fin (n + 1), f (e p i)) = _
    rw [hcongr, hprod_sum.tsum_prod]
    change (∑' m : ℤ, ∑' g : Fin n → ℤ, f m * ∏ i : Fin n, f (g i)) = _
    rw [show (fun m : ℤ => ∑' g : Fin n → ℤ, f m * ∏ i : Fin n, f (g i)) = fun m => f m * (∑' k : ℤ, f k) ^ n from
      funext fun m => by rw [tsum_mul_left, ih.2], tsum_mul_right, pow_succ']

/-- Large-`N` upper bound for the `U(N)` 2-sphere free energy for every continuum area `A > 0`. -/
theorem uNSphereZ_largeN_upper_bound {A : ℝ} (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ) ^ 2) * Real.log (uNSphereZ N A) < dkFreeEnergy A + A / 24 + 3 / 2 + ε := by
  have hcont_F : ContinuousAt dkFreeEnergy A :=
    ((douglas_kazakov_third_order_phase_transition.1.continuousOn).continuousAt (Ioi_mem_nhds hA))
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (hcont_F.tendsto.eventually (Metric.ball_mem_nhds (dkFreeEnergy A) (by linarith : 0 < ε / 2)))
  let δ : ℝ := min (A / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_ltA : δ < A := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_ltr : δ < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let B : ℝ := A - δ
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have hFB_lt : dkFreeEnergy B < dkFreeEnergy A + ε / 2 := by
    have hdist : dist B A < r := by
      rw [Real.dist_eq, show B - A = -δ by dsimp only [B]; ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_ltr
    have hball := Metric.mem_ball.mp (hr hdist)
    rw [Real.dist_eq] at hball; linarith [(abs_lt.mp hball).2]
  have herr_tendsto : Tendsto (fun N : ℕ =>
      (weylDenomLogNorm N - 3 / 2) + (Real.log (N : ℝ) + 6) / (N : ℝ) +
        Real.log (1 + 16 * (N : ℝ) / δ) / (N : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => weylDenomLogNorm N - 3 / 2) atTop (nhds 0) := by
      simpa [sub_self] using tendsto_weylDenomLogNorm.sub_const (3 / 2 : ℝ)
    have h2 : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + 6) / (N : ℝ)) atTop (nhds 0) := by
      have h := tendsto_log_div_nat.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
        Tendsto (fun N : ℕ => (6 : ℝ) / (N : ℝ)) atTop (nhds 0))
      rw [add_zero] at h; exact h.congr fun N => by ring
    have h3 : Tendsto (fun N : ℕ => Real.log (1 + 16 * (N : ℝ) / δ) / (N : ℝ)) atTop (nhds 0) := by
      have hC : 0 < 1 + 16 / δ := by positivity
      have hup : Tendsto (fun N : ℕ => (Real.log (1 + 16 / δ) + Real.log (N : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
        have h := ((tendsto_const_nhds (x := Real.log (1 + 16 / δ))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))).add tendsto_log_div_nat
        rw [add_zero] at h; exact h.congr fun N => by ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (by
          filter_upwards [eventually_ge_atTop 2] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          exact div_nonneg (Real.log_nonneg (by linarith [show (0 : ℝ) < 16 * (N : ℝ) / δ by positivity])) hNpos.le)
        (by
          filter_upwards [eventually_ge_atTop 2] with N hN
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          rw [← Real.log_mul hC.ne' hNpos.ne']
          exact Real.log_le_log (by positivity) (by
            have : (16 / δ) * (N : ℝ) = 16 * (N : ℝ) / δ := by ring
            nlinarith))
    simpa using (h1.add h2).add h3
  filter_upwards [eventually_ge_atTop 2, herr_tendsto.eventually (Iio_mem_nhds (show 0 < ε / 2 by linarith))] with N hN herr
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let M : ℝ := Real.exp ((N : ℝ) ^ 2 * (dkFreeEnergy B + weylDenomLogNorm N + A / 24 + (Real.log (N : ℝ) + 6) / (N : ℝ)))
  let g1 : ℤ → ℝ := fun m => Real.exp (-(δ / (2 * (N : ℝ))) * ((m : ℝ) - ((N : ℝ) - 1) / 2) ^ 2)
  have hg1_nn : ∀ m, 0 ≤ g1 m := fun _ => (Real.exp_pos _).le
  have hg1_sum : Summable g1 := by
    have h := summable_exp_neg_sq_shift_int (show 0 < δ / (2 * (N : ℝ)) by positivity) (-(((N : ℝ) - 1) / 2))
    exact h.congr fun m => by simp [g1, sub_eq_add_neg]
  have hg1_le : ∑' m : ℤ, g1 m ≤ 1 + 16 * (N : ℝ) / δ := by
    have h := tsum_shift_int_le (show 0 < δ / (2 * (N : ℝ)) by positivity) (-(((N : ℝ) - 1) / 2))
    have heq : (∑' m : ℤ, g1 m) = ∑' m : ℤ, Real.exp (-(δ / (2 * (N : ℝ))) * ((m : ℝ) + -(((N : ℝ) - 1) / 2)) ^ 2) :=
      tsum_congr fun m => by simp [g1, sub_eq_add_neg]
    have hdiv : 1 + 8 / (δ / (2 * (N : ℝ))) = 1 + 16 * (N : ℝ) / δ := by field_simp [hδ_pos.ne', hNpos.ne']; ring
    linarith
  have hterm_le : ∀ h : {h : Fin N → ℤ // StrictAnti h},
      uNSphereTerm N A h.1 ≤ M * ∏ i : Fin N, g1 (h.1 i) := fun h => by
    have hdim_pos : 0 < (uNShiftedDim N h.1) ^ 2 := sq_pos_of_pos (uNShiftedDim_pos h.2)
    have hlog_dim := log_uNShiftedDim_sq (by omega : 1 ≤ N) h.2
    have hlog_disc := discrete_log_le_dkLogEnergy_empDensity hN h.2
    have hmom := integral_sq_mul_empDensity (by omega : 1 ≤ N) h.1
    have hopt := ((dk_variational_free_energy_eq hB_pos).2.2 (empDensity N h.1) (empDensity_admissible (by omega) h.2)).1
    have hquad_eq : ∑ i : Fin N, ((h.1 i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 =
        (N : ℝ) ^ 2 * ∑ i : Fin N, empCenter N h.1 i ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      unfold empCenter; field_simp [hNpos.ne']
    have hexp_bound : Real.log ((uNShiftedDim N h.1) ^ 2) -
        (B / (2 * (N : ℝ))) * (∑ i : Fin N, ((h.1 i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) +
        A * ((N : ℝ) ^ 2 - 1) / 24 ≤
        (N : ℝ) ^ 2 * (dkFreeEnergy B + weylDenomLogNorm N + A / 24 + (Real.log (N : ℝ) + 6) / (N : ℝ)) := by
      have hlog_mul : Real.log ((uNShiftedDim N h.1) ^ 2) =
          (N : ℝ) ^ 2 * ((2 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N,
            if i < j then Real.log (((h.1 i - h.1 j : ℤ) : ℝ) / (N : ℝ)) else 0) + weylDenomLogNorm N) := by
        have := congrArg ((N : ℝ) ^ 2 * ·) hlog_dim
        rwa [← mul_assoc, mul_one_div_cancel (sq_pos_of_pos hNpos).ne', one_mul] at this
      have hq_scaled : (B / (2 * (N : ℝ))) * (∑ i : Fin N, ((h.1 i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) =
          (N : ℝ) ^ 2 * ((B / 2) * (∫ x : ℝ, x ^ 2 * empDensity N h.1 x)) - B / 24 := by
        rw [hquad_eq, hmom]; field_simp [hNpos.ne']; ring
      have hBA : B / 24 + A * ((N : ℝ) ^ 2 - 1) / 24 ≤ (N : ℝ) ^ 2 * (A / 24) := by
        dsimp only [B]; nlinarith
      have hdk_step : (2 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N,
            if i < j then Real.log (((h.1 i - h.1 j : ℤ) : ℝ) / (N : ℝ)) else 0) -
          (B / 2) * (∫ x : ℝ, x ^ 2 * empDensity N h.1 x) ≤
          dkFreeEnergy B + (Real.log (N : ℝ) + 6) / (N : ℝ) := by
        unfold dkEnergy at hopt; linarith
      have hN2_step := mul_le_mul_of_nonneg_left hdk_step (sq_nonneg (N : ℝ))
      rw [hlog_mul, hq_scaled]; nlinarith
    have hprod_exp : ∏ i : Fin N, g1 (h.1 i) =
        Real.exp (-(δ / (2 * (N : ℝ))) * ∑ i : Fin N, ((h.1 i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) := by
      dsimp only [g1]; rw [← Real.exp_sum, Finset.mul_sum]
    rw [hprod_exp, uNSphereTerm, ← Real.exp_log hdim_pos, ← Real.exp_add]
    dsimp only [M]; rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcas_split : -(A / (N : ℝ)) * uNShiftedCasimir N h.1 =
        -(B / (2 * (N : ℝ))) * (∑ i : Fin N, ((h.1 i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) +
        A * ((N : ℝ) ^ 2 - 1) / 24 +
        -(δ / (2 * (N : ℝ))) * (∑ i : Fin N, ((h.1 i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2) := by
      unfold uNShiftedCasimir; dsimp only [B]; field_simp [hNpos.ne']; ring
    linarith
  have hprod_all := summable_and_tsum_prod_fin hg1_nn hg1_sum N
  have hsum_sub : Summable (fun h : {h : Fin N → ℤ // StrictAnti h} => ∏ i : Fin N, g1 (h.1 i)) :=
    hprod_all.1.comp_injective Subtype.val_injective
  have htsum_sub_le : ∑' h : {h : Fin N → ℤ // StrictAnti h}, (∏ i : Fin N, g1 (h.1 i)) ≤
      (1 + 16 * (N : ℝ) / δ) ^ N := by
    have hle_all : ∑' h : {h : Fin N → ℤ // StrictAnti h}, (∏ i : Fin N, g1 (h.1 i)) ≤
        ∑' g : Fin N → ℤ, ∏ i : Fin N, g1 (g i) := by
      refine le_of_tendsto hsum_sub.hasSum (Eventually.of_forall fun s => ?_)
      have himg : ∑ h ∈ s, ∏ i : Fin N, g1 (h.1 i) =
          ∑ g ∈ s.image Subtype.val, ∏ i : Fin N, g1 (g i) :=
        (Finset.sum_image (f := fun g : Fin N → ℤ => ∏ i : Fin N, g1 (g i)) (g := Subtype.val)
          fun _ _ _ _ heq => Subtype.ext heq).symm
      rw [himg]
      exact hprod_all.1.sum_le_tsum _ fun _ _ => Finset.prod_nonneg fun _ _ => hg1_nn _
    rw [hprod_all.2] at hle_all
    exact hle_all.trans (pow_le_pow_left₀ (tsum_nonneg hg1_nn) hg1_le N)
  have hZ_le : uNSphereZ N A ≤ M * (1 + 16 * (N : ℝ) / δ) ^ N := by
    unfold uNSphereZ
    calc ∑' h : {h : Fin N → ℤ // StrictAnti h}, uNSphereTerm N A h.1
        ≤ ∑' h : {h : Fin N → ℤ // StrictAnti h}, M * ∏ i : Fin N, g1 (h.1 i) :=
          Summable.tsum_le_tsum hterm_le (summable_uNSphereTerm hN hA) (hsum_sub.mul_left M)
      _ = M * ∑' h : {h : Fin N → ℤ // StrictAnti h}, ∏ i : Fin N, g1 (h.1 i) := tsum_mul_left
      _ ≤ M * (1 + 16 * (N : ℝ) / δ) ^ N := mul_le_mul_of_nonneg_left htsum_sub_le (Real.exp_pos _).le
  have hlogZ : Real.log (uNSphereZ N A) ≤
      (N : ℝ) ^ 2 * (dkFreeEnergy B + weylDenomLogNorm N + A / 24 + (Real.log (N : ℝ) + 6) / (N : ℝ)) +
        (N : ℝ) * Real.log (1 + 16 * (N : ℝ) / δ) := by
    have h1 := Real.log_le_log (uNSphereZ_pos hN hA) hZ_le
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero N (by positivity)), Real.log_exp, Real.log_pow] at h1
    exact h1
  have hdiv := mul_le_mul_of_nonneg_left hlogZ (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)
  have hsimp : (1 / (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * (dkFreeEnergy B + weylDenomLogNorm N + A / 24 +
        (Real.log (N : ℝ) + 6) / (N : ℝ)) + (N : ℝ) * Real.log (1 + 16 * (N : ℝ) / δ)) =
      dkFreeEnergy B + A / 24 + 3 / 2 +
        ((weylDenomLogNorm N - 3 / 2) + (Real.log (N : ℝ) + 6) / (N : ℝ) +
          Real.log (1 + 16 * (N : ℝ) / δ) / (N : ℝ)) := by
    field_simp [hNpos.ne']; ring
  rw [hsimp] at hdiv
  linarith

/-! ### Section 3: Stretched Saddle Density and Large-`N` Lower Bound -/

/-- Stretched density `s * ρ₀ (s * x)` with uniform height cap `s`. -/
def stretchDensity (s : ℝ) (ρ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  s * ρ₀ (s * x)

private lemma ae_comp_mul_left_pos {s : ℝ} (hs : 0 < s) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂volume, p x) : ∀ᵐ x ∂volume, p (s * x) := by
  let N : Set ℝ := toMeasurable volume {x | ¬ p x}
  have hN0 : volume N = 0 := by rw [measure_toMeasurable]; simpa [ae_iff] using hp
  have hpre : volume ((fun x : ℝ => s * x) ⁻¹' N) = 0 := by
    rw [Real.volume_preimage_mul_left hs.ne', hN0, mul_zero]
  rw [ae_iff]; exact measure_mono_null (fun x hx => show s * x ∈ N from subset_toMeasurable volume {x | ¬ p x} hx) hpre

private lemma stretchDensity_probDensity {s : ℝ} (hs : 0 < s) {ρ₀ : ℝ → ℝ}
    (hρ₀ : DKAdmissibleDensity ρ₀) :
    DKProbDensity (stretchDensity s ρ₀) ∧ ∀ x, stretchDensity s ρ₀ x ≤ s := by
  obtain ⟨R₀, hR₀, hsupp⟩ := hρ₀.csb.support_bound
  obtain ⟨M, hM0, hM⟩ := hρ₀.csb.bounded
  have hcsb : CompactlySupportedBounded (stretchDensity s ρ₀) := by
    refine ⟨?_, ⟨R₀ / s, div_pos hR₀ hs, fun x hx => ?_⟩, ⟨s * M, mul_nonneg hs.le hM0, fun x => ?_⟩⟩
    · have h1 : AEStronglyMeasurable (fun x => hρ₀.csb.aestronglyMeasurable.mk ρ₀ (s * x)) volume :=
        (hρ₀.csb.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
          (measurable_const.mul measurable_id)).aestronglyMeasurable
      exact aestronglyMeasurable_const.mul
        (h1.congr (ae_comp_mul_left_pos hs hρ₀.csb.aestronglyMeasurable.ae_eq_mk.symm))
    · unfold stretchDensity
      rw [hsupp (s * x) (by rw [abs_mul, abs_of_pos hs]; exact (div_lt_iff₀' hs).mp hx), mul_zero]
    · unfold stretchDensity; rw [abs_mul, abs_of_pos hs]; exact mul_le_mul_of_nonneg_left (hM _) hs.le
  have hint : ∫ x : ℝ, stretchDensity s ρ₀ x = 1 := by
    unfold stretchDensity
    rw [integral_const_mul, Measure.integral_comp_mul_left ρ₀ s, smul_eq_mul, abs_inv,
      abs_of_pos hs, hρ₀.integral_eq_one, mul_one, mul_inv_cancel₀ hs.ne']
  exact ⟨⟨hcsb, fun x => mul_nonneg hs.le (hρ₀.nonneg _), hint⟩,
    fun x => by simpa [stretchDensity] using mul_le_mul_of_nonneg_left (hρ₀.le_one (s * x)) hs.le⟩

private lemma integral_sq_mul_stretchDensity {s : ℝ} (hs : 0 < s) (ρ₀ : ℝ → ℝ) :
    ∫ x : ℝ, x ^ 2 * stretchDensity s ρ₀ x = (1 / s ^ 2) * ∫ u : ℝ, u ^ 2 * ρ₀ u := by
  have hrew : (fun x : ℝ => x ^ 2 * stretchDensity s ρ₀ x) =
      fun x => (1 / s) * ((s * x) ^ 2 * ρ₀ (s * x)) := funext fun x => by
    unfold stretchDensity; field_simp [hs.ne']
  rw [hrew, integral_const_mul, Measure.integral_comp_mul_left (fun u => u ^ 2 * ρ₀ u) s,
    smul_eq_mul, abs_inv, abs_of_pos hs]; ring

private lemma dkLogEnergy_stretchDensity {s : ℝ} (hs : 0 < s) {ρ₀ : ℝ → ℝ}
    (hρ₀ : DKAdmissibleDensity ρ₀) :
    dkLogEnergy (stretchDensity s ρ₀) = dkLogEnergy ρ₀ - Real.log s := by
  have hpot : ∀ x : ℝ, dkLogPotential (stretchDensity s ρ₀) x = dkLogPotential ρ₀ (s * x) - Real.log s := fun x => by
    unfold dkLogPotential stretchDensity
    have h1 : (∫ y : ℝ, Real.log |x - y| * (s * ρ₀ (s * y))) =
        s * ∫ y : ℝ, Real.log |x - (s * y) / s| * ρ₀ (s * y) := by
      rw [← integral_const_mul]; congr 1; funext y; rw [mul_div_cancel_left₀ y hs.ne']; ring
    rw [h1, Measure.integral_comp_mul_left (fun u => Real.log |x - u / s| * ρ₀ u) s,
      smul_eq_mul, abs_inv, abs_of_pos hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    have hae : ∀ᵐ u ∂volume, u ≠ s * x := by rw [ae_iff]; simp only [not_not]; exact measure_singleton _
    have hcongr : (fun u : ℝ => Real.log |x - u / s| * ρ₀ u) =ᵐ[volume]
        fun u => Real.log |s * x - u| * ρ₀ u - Real.log s * ρ₀ u := by
      filter_upwards [hae] with u hu
      have hne : |s * x - u| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hu.symm)
      have hfac : |x - u / s| = |s * x - u| / s := by
        rw [show x - u / s = (s * x - u) / s by field_simp [hs.ne'], abs_div, abs_of_pos hs]
      rw [hfac, Real.log_div hne hs.ne']; ring
    rw [integral_congr_ae hcongr,
      integral_sub (integrable_log_abs_mul_csb hρ₀.csb (s * x)) (hρ₀.csb.integrable.const_mul _),
      integral_const_mul, hρ₀.integral_eq_one, mul_one]
  unfold dkLogEnergy dkCrossLogEnergy; simp_rw [hpot]; unfold stretchDensity
  have h1 : (∫ x : ℝ, s * ρ₀ (s * x) * (dkLogPotential ρ₀ (s * x) - Real.log s)) =
      s * ∫ x : ℝ, ρ₀ (s * x) * (dkLogPotential ρ₀ (s * x) - Real.log s) := by
    rw [← integral_const_mul]; congr 1; funext x; ring
  rw [h1, Measure.integral_comp_mul_left (fun u => ρ₀ u * (dkLogPotential ρ₀ u - Real.log s)) s,
    smul_eq_mul, abs_inv, abs_of_pos hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hsub : (fun u : ℝ => ρ₀ u * (dkLogPotential ρ₀ u - Real.log s)) =
      fun u => ρ₀ u * dkLogPotential ρ₀ u - Real.log s * ρ₀ u := funext fun _ => by ring
  rw [hsub, integral_sub (integrable_mul_dkLogPotential_csb hρ₀.csb hρ₀.csb)
    (hρ₀.csb.integrable.const_mul _), integral_const_mul, hρ₀.integral_eq_one, mul_one]

/-- Large-`N` lower bound for the `U(N)` 2-sphere free energy for every continuum area `A > 0`. -/
theorem uNSphereZ_largeN_lower_bound {A : ℝ} (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      dkFreeEnergy A + A / 24 + 3 / 2 - ε < (1 / (N : ℝ) ^ 2) * Real.log (uNSphereZ N A) := by
  let ρ₀ := dkSaddleDensity A
  have hρ₀ : DKAdmissibleDensity ρ₀ := (dk_variational_free_energy_eq hA).1
  have hE₀ : dkEnergy A ρ₀ = dkFreeEnergy A := (dk_variational_free_energy_eq hA).2.1
  let M₂ : ℝ := ∫ u : ℝ, u ^ 2 * ρ₀ u
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun u => mul_nonneg (sq_nonneg u) (hρ₀.nonneg u)
  -- Choose `s ∈ (1 / 2, 1)` close enough to `1` so `(A / 2) * (1 / s² - 1) * M₂ < ε / 2`
  have hcont_s : Tendsto (fun s : ℝ => (A / 2) * (1 / s ^ 2 - 1) * M₂) (𝓝 1) (𝓝 0) := by
    have h1 : ContinuousAt (fun s : ℝ => (A / 2) * (1 / s ^ 2 - 1) * M₂) 1 := by
      have : ContinuousAt (fun s : ℝ => s ^ 2) 1 := (continuous_pow 2).continuousAt
      exact ((continuousAt_const.mul ((continuousAt_const.div this (by norm_num)).sub continuousAt_const)).mul
        continuousAt_const)
    simpa using h1.tendsto
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (hcont_s.eventually (Iio_mem_nhds (show 0 < ε / 2 by linarith)))
  let s : ℝ := 1 - min (1 / 4) (r / 2)
  have hs0 : 0 < s := by dsimp only [s]; linarith [min_le_left (1 / 4 : ℝ) (r / 2)]
  have hs1 : s < 1 := by dsimp only [s]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by linarith : 0 < r / 2)]
  have hstretch_gap : (A / 2) * (1 / s ^ 2 - 1) * M₂ < ε / 2 := by
    have hdist : dist s 1 < r := by
      rw [Real.dist_eq, show s - 1 = -min (1 / 4) (r / 2) by dsimp only [s]; ring,
        abs_neg, abs_of_pos (lt_min (by norm_num) (by linarith))]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact mem_Iio.mp (hr hdist)
  obtain ⟨hρ_prob, hρ_le⟩ := stretchDensity_probDensity hs0 hρ₀
  obtain ⟨C₁, C₂, hC₁0, hC₂0, hwit⟩ := exists_quantile_witness_capped hs0 hs1 hρ_prob hρ_le
  have herr_tendsto : Tendsto (fun N : ℕ =>
      (3 / 2 - weylDenomLogNorm N) + A / (24 * (N : ℝ) ^ 2) +
        (A / 2) * (C₁ / (N : ℝ)) + C₂ * (1 + Real.log (N : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => 3 / 2 - weylDenomLogNorm N) atTop (nhds 0) := by
      simpa [sub_self] using (tendsto_const_nhds (x := (3 / 2 : ℝ))).sub tendsto_weylDenomLogNorm
    have h2 : Tendsto (fun N : ℕ => A / (24 * (N : ℝ) ^ 2)) atTop (nhds 0) := by
      have hN2 : Tendsto (fun N : ℕ => 24 * (N : ℝ) ^ 2) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          (Filter.tendsto_atTop_mono (fun N : ℕ => by
            have hc : (N : ℝ) ≤ ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_mul_self N)
            simpa [sq] using hc) (tendsto_natCast_atTop_atTop (R := ℝ)))
      exact tendsto_const_nhds.div_atTop hN2
    have h3 : Tendsto (fun N : ℕ => (A / 2) * (C₁ / (N : ℝ))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) :
        Tendsto (fun N : ℕ => C₁ / (N : ℝ)) atTop (nhds 0)).const_mul (A / 2)
    have h4 : Tendsto (fun N : ℕ => C₂ * (1 + Real.log (N : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
      have h1N : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      have h := (h1N.add tendsto_log_div_nat).const_mul C₂
      rw [add_zero, mul_zero] at h; exact h.congr fun N => by ring
    simpa using ((h1.add h2).add h3).add h4
  filter_upwards [eventually_ge_atTop 2, herr_tendsto.eventually (Iio_mem_nhds (show 0 < ε / 2 by linarith))] with N hN herr
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨h, hmom_h, hlog_h⟩ := hwit N hN
  have hterm_pos : 0 < uNSphereTerm N A h.1 :=
    mul_pos (sq_pos_of_pos (uNShiftedDim_pos h.2)) (Real.exp_pos _)
  have hterm_leZ : uNSphereTerm N A h.1 ≤ uNSphereZ N A :=
    (summable_uNSphereTerm hN hA).le_tsum h fun g _ => uNSphereTerm_nonneg N A g.1
  have hlog_le : (1 / (N : ℝ) ^ 2) * Real.log (uNSphereTerm N A h.1) ≤
      (1 / (N : ℝ) ^ 2) * Real.log (uNSphereZ N A) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hterm_pos hterm_leZ) (by positivity)
  have hterm_log : (1 / (N : ℝ) ^ 2) * Real.log (uNSphereTerm N A h.1) =
      (2 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N,
        if i < j then Real.log (((h.1 i - h.1 j : ℤ) : ℝ) / (N : ℝ)) else 0) +
      weylDenomLogNorm N - (A / 2) * ((1 / (N : ℝ)) * ∑ i : Fin N, empCenter N h.1 i ^ 2) +
      A / 24 - A / (24 * (N : ℝ) ^ 2) := by
    rw [uNSphereTerm, Real.log_mul (sq_pos_of_pos (uNShiftedDim_pos h.2)).ne' (Real.exp_pos _).ne',
      Real.log_exp, mul_add, log_uNShiftedDim_sq (by omega) h.2]
    have hcas_eq : (1 / (N : ℝ) ^ 2) * (-(A / (N : ℝ)) * uNShiftedCasimir N h.1) =
        -(A / 2) * ((1 / (N : ℝ)) * ∑ i : Fin N, empCenter N h.1 i ^ 2) +
        A / 24 - A / (24 * (N : ℝ) ^ 2) := by
      unfold uNShiftedCasimir
      have hq : ∑ i : Fin N, ((h.1 i : ℝ) - ((N : ℝ) - 1) / 2) ^ 2 =
          (N : ℝ) ^ 2 * ∑ i : Fin N, empCenter N h.1 i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        unfold empCenter; field_simp [hNpos.ne']
      rw [hq]; field_simp [hNpos.ne']; ring
    linarith
  rw [integral_sq_mul_stretchDensity hs0 ρ₀] at hmom_h
  rw [dkLogEnergy_stretchDensity hs0 hρ₀, sub_add_cancel] at hlog_h
  have hE_expand : dkFreeEnergy A = -(A / 2) * M₂ + dkLogEnergy ρ₀ := by
    rw [← hE₀, dkEnergy]
  have hmom_mul : (A / 2) * ((1 / (N : ℝ)) * ∑ i : Fin N, empCenter N h.1 i ^ 2) ≤
      (A / 2) * M₂ + (A / 2) * (1 / s ^ 2 - 1) * M₂ + (A / 2) * (C₁ / (N : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hmom_h (by positivity : (0 : ℝ) ≤ A / 2)
    dsimp only [M₂] at *; linarith
  linarith

/-! ### Section 4: Exact Lévy–Maïda Convergence Theorems for `U(N)` and `SU(N)` -/

/-- **Lévy–Maïda (2015) / Douglas–Kazakov Large-`N` Convergence for Continuum `U(N)` 2D Yang–Mills on `S²`:**
    for every continuum area `A > 0` (covering both `0 < A ≤ π²` and `A > π²`),
    `(1 / N²) log Z_{U(N)}(S², A / N) → dkFreeEnergy A + A / 24 + 3 / 2`. -/
theorem tendsto_uN_sphere_free_energy_dk {A : ℝ} (hA : 0 < A) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNSphereZ N A))
      atTop (nhds (dkFreeEnergy A + A / 24 + 3 / 2)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((uNSphereZ_largeN_upper_bound hA hε).and (uNSphereZ_largeN_lower_bound hA hε))
  exact ⟨N₀, fun N hN => by rw [Real.dist_eq, abs_lt]; have ⟨hup, hlo⟩ := hN₀ N hN; exact ⟨by linarith, by linarith⟩⟩

/-- **Lévy–Maïda (2015) / Douglas–Kazakov Large-`N` Convergence for Continuum `SU(N)` 2D Yang–Mills on `S²`:**
    for every continuum area `A > 0` (covering both `0 < A ≤ π²` and `A > π²`),
    `(1 / N²) log Z_{SU(N)}(S², A / N) → dkFreeEnergy A + A / 24 + 3 / 2`. -/
theorem tendsto_suN_sphere_free_energy_dk {A : ℝ} (hA : 0 < A) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (suNMigdalWittenZ N 0 (A / (N : ℝ))))
      atTop (nhds (dkFreeEnergy A + A / 24 + 3 / 2)) := by
  have hN2_atTop : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
    Filter.tendsto_atTop_mono (fun N : ℕ => by
      have hc : (N : ℝ) ≤ ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_mul_self N)
      simpa [sq] using hc) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo_t : Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNSphereZ N A) - Real.log (1 + 16 / A) / (N : ℝ) ^ 2)
      atTop (nhds (dkFreeEnergy A + A / 24 + 3 / 2)) := by
    simpa [sub_zero] using (tendsto_uN_sphere_free_energy_dk hA).sub
      (tendsto_const_nhds.div_atTop hN2_atTop : Tendsto (fun N : ℕ => Real.log (1 + 16 / A) / (N : ℝ) ^ 2) atTop (nhds 0))
  have hhi_t : Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNSphereZ N A) + (A / 8) / (N : ℝ) ^ 2)
      atTop (nhds (dkFreeEnergy A + A / 24 + 3 / 2)) := by
    simpa [add_zero] using (tendsto_uN_sphere_free_energy_dk hA).add
      (tendsto_const_nhds.div_atTop hN2_atTop : Tendsto (fun N : ℕ => (A / 8) / (N : ℝ) ^ 2) atTop (nhds 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hZsuN := suNMigdalWittenZ_pos hN 0 (div_pos hA (show (0 : ℝ) < (N : ℝ) by positivity))
    have h1 := Real.log_le_log (uNSphereZ_pos hN hA) (uNSphereZ_bounds_suN hN hA).2
    rw [Real.log_mul (by positivity) hZsuN.ne'] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)
    rw [mul_add] at hmul; linarith [show (1 / (N : ℝ) ^ 2) * Real.log (1 + 16 / A) = Real.log (1 + 16 / A) / (N : ℝ) ^ 2 by ring]
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hZsuN := suNMigdalWittenZ_pos hN 0 (div_pos hA (show (0 : ℝ) < (N : ℝ) by positivity))
    have h1 := Real.log_le_log (mul_pos (Real.exp_pos _) hZsuN) (uNSphereZ_bounds_suN hN hA).1
    rw [Real.log_mul (Real.exp_pos _).ne' hZsuN.ne', Real.log_exp] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)
    rw [mul_add] at hmul; linarith [show (1 / (N : ℝ) ^ 2) * (-A / 8) = -((A / 8) / (N : ℝ) ^ 2) by ring]

/-- **Master Finite-`N` → Large-`N` Lévy–Maïda / Douglas–Kazakov Phase Transition Theorem on `S²`:**
    combines exact finite-`N` `U(N)` and `SU(N)` convergence to `dkFreeEnergy A + A / 24 + 3 / 2`
    for ALL `A > 0` with the full-domain variational Douglas–Kazakov third-order phase transition
    at critical area `A_c = π²` (third-derivative jump `-2 / π⁶ ≠ 0`). -/
theorem yang_mills_2d_levy_maida_largeN_master :
    (∀ A > 0, Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (uNSphereZ N A))
      atTop (nhds (dkFreeEnergy A + A / 24 + 3 / 2))) ∧
    (∀ A > 0, Tendsto (fun N : ℕ => (1 / (N : ℝ) ^ 2) * Real.log (suNMigdalWittenZ N 0 (A / (N : ℝ))))
      atTop (nhds (dkFreeEnergy A + A / 24 + 3 / 2))) ∧
    (∀ (N : ℕ) (A : ℝ), 2 ≤ N → 0 < A →
      Real.exp (-A / 8) * suNMigdalWittenZ N 0 (A / (N : ℝ)) ≤ uNSphereZ N A ∧
      uNSphereZ N A ≤ (1 + 16 / A) * suNMigdalWittenZ N 0 (A / (N : ℝ))) ∧
    Tendsto weylDenomLogNorm atTop (nhds (3 / 2 : ℝ)) ∧
    ContDiffOn ℝ 2 dkFreeEnergy (Ioi 0) ∧
    deriv^[3] dkFreeEnergyStrong (Real.pi ^ 2) - deriv^[3] dkFreeEnergyWeak (Real.pi ^ 2) =
      -(2 / Real.pi ^ 6) ∧
    ¬ DifferentiableAt ℝ (deriv (deriv dkFreeEnergy)) (Real.pi ^ 2) := by
  have htr := dk_variational_third_order_phase_transition
  exact ⟨fun _ hA => tendsto_uN_sphere_free_energy_dk hA,
    fun _ hA => tendsto_suN_sphere_free_energy_dk hA,
    fun _ _ hN hA => uNSphereZ_bounds_suN hN hA,
    tendsto_weylDenomLogNorm,
    htr.2.1,
    htr.2.2.2.2.2.2.2.1,
    htr.2.2.2.2.2.2.2.2.1⟩

end
end EverythingIsALie.Bridge.YangMills2D
