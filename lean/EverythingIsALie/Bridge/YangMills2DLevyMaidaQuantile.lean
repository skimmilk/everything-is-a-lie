/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DLevyMaidaEmpirical

/-!
# Quantile-Witness Construction for the Large-`N` Lower Bound

Constructs explicit finite-`N` strictly decreasing shifted `U(N)` weight witnesses
approximating any compactly supported bounded probability density `ρ` with strict height
cap `0 ≤ ρ ≤ s < 1`:

1. **Logarithmic integrability lemmas (`integrable_log_abs_mul_csb`, `integrable_mul_dkLogPotential_csb`):**
   unconditional integrability of `y ↦ log|x - y| ρ(y)` and `x ↦ f(x) dkLogPotential g x`
   for compactly supported bounded functions.
2. **CDF quantile partition `-R = a₀ ≤ a₁ ≤ … ≤ a_N = R`:**
   defined via `sInf`, giving exact mass `1 / N` per cell and spacing
   `a_l - a_k ≥ (l - k) / (s * N)`.
3. **Integer rounding and unified moment/log-energy comparison (`exists_quantile_witness_capped`):**
   rounding `b_k = ⌊N a_k + (N - 1)/2⌋` and `h_i = b_{N - 1 - i}` yields `StrictAnti h`,
   a telescoping quadratic-moment upper bound, and a far-pair logarithmic-energy lower bound.
-/

namespace EverythingIsALie.Bridge.YangMills2D

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Real

noncomputable section

/-! ### Section 1: Logarithmic Potential Integrability for Compactly Supported Bounded Functions -/

private lemma intervalIntegrable_log_abs_sub' (x a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => Real.log |x - y|) volume a b := by
  simpa [Real.log_abs, sub_sub_cancel] using
    ((intervalIntegral.intervalIntegrable_log' (a := x - b) (b := x - a)).comp_sub_left x).symm

lemma integrable_log_abs_mul_csb {ρ : ℝ → ℝ} (hρ : CompactlySupportedBounded ρ) (x : ℝ) :
    Integrable (fun y : ℝ => Real.log |x - y| * ρ y) volume := by
  obtain ⟨R, hR, hsupp⟩ := hρ.support_bound
  obtain ⟨M, _, hM⟩ := hρ.bounded
  have hlog : IntegrableOn (fun y : ℝ => Real.log |x - y|) (Ioc (-R) R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      (intervalIntegrable_log_abs_sub' x (-R) R)
  have hprod : Integrable (fun y : ℝ => ρ y * Real.log |x - y|) (volume.restrict (Ioc (-R) R)) :=
    hlog.bdd_mul (c := M) hρ.aestronglyMeasurable.restrict
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hM y)
  have hprod' : IntegrableOn (fun y : ℝ => Real.log |x - y| * ρ y) (Ioc (-R) R) volume :=
    hprod.congr (ae_of_all _ fun _ => mul_comm _ _)
  have hne : ∀ᵐ y ∂volume, y ≠ -R := by rw [ae_iff]; simp only [not_not]; exact measure_singleton _
  refine ((integrable_indicator_iff measurableSet_Ioc).mpr hprod').congr ?_
  filter_upwards [hne] with y hy
  by_cases hmem : y ∈ Ioc (-R) R
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem, hsupp y (by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hmem
      rcases hmem with h | h
      · exact lt_of_lt_of_le (by linarith [lt_of_le_of_ne h hy] : R < -y) (neg_le_abs y)
      · exact lt_of_lt_of_le h (le_abs_self y)), mul_zero]

lemma integrable_mul_dkLogPotential_csb {f g : ℝ → ℝ}
    (hf : CompactlySupportedBounded f) (hg : CompactlySupportedBounded g) :
    Integrable (fun x : ℝ => f x * dkLogPotential g x) volume := by
  obtain ⟨Rf, hRf, hsf⟩ := hf.support_bound; obtain ⟨Rg, _, hsg⟩ := hg.support_bound
  obtain ⟨Mf, hMf0, hMf⟩ := hf.bounded; obtain ⟨Mg, hMg0, hMg⟩ := hg.bounded
  let R : ℝ := max Rf Rg
  have hR : 0 < R := lt_max_of_lt_left hRf
  have hsf' : ∀ x, R < |x| → f x = 0 := fun x hx => hsf x (lt_of_le_of_lt (le_max_left _ _) hx)
  have hsg' : ∀ y, R < |y| → g y = 0 := fun y hy => hsg y (lt_of_le_of_lt (le_max_right _ _) hy)
  let μ := volume.restrict (Icc (-R) R)
  have hpot_meas : AEStronglyMeasurable (dkLogPotential g) μ := by
    have hker : Measurable (fun p : ℝ × ℝ => Real.log |p.1 - p.2|) :=
      Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
    have hprod : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.log |p.1 - p.2| * g p.2) (μ.prod μ) :=
      hker.aestronglyMeasurable.mul hg.aestronglyMeasurable.restrict.comp_snd
    exact hprod.integral_prod_right'.congr (ae_of_all _ fun x => by
      dsimp only [μ]
      rw [dkLogPotential, integral_eq_setIntegral_Ioo_of_support (R := R) (fun y hy => by rw [hsg' y hy, mul_zero]),
        ← integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioc])
  let C : ℝ := Mg * ∫ u in (-2 * R)..(2 * R), abs (Real.log |u|)
  have hlog_int : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => abs (Real.log |u|)) volume a b := fun a b => by
    simpa [Real.log_abs] using (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).abs
  have hpot_bdd : ∀ x ∈ Icc (-R) R, |dkLogPotential g x| ≤ C := fun x hx => by
    rw [dkLogPotential, integral_eq_setIntegral_Ioo_of_support (R := R) (fun y hy => by rw [hsg' y hy, mul_zero]),
      ← integral_Ioc_eq_integral_Ioo]
    have hdom : IntegrableOn (fun y => Mg * abs (Real.log |x - y|)) (Ioc (-R) R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp ((intervalIntegrable_log_abs_sub' x (-R) R).abs.const_mul Mg)
    calc |∫ y in Ioc (-R) R, Real.log |x - y| * g y|
        ≤ ∫ y in Ioc (-R) R, |Real.log |x - y| * g y| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun y => Real.log |x - y| * g y) (μ := volume.restrict (Ioc (-R) R))
      _ ≤ ∫ y in Ioc (-R) R, Mg * abs (Real.log |x - y|) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom (ae_of_all _ fun y => by
            dsimp only; rw [abs_mul, mul_comm]; exact mul_le_mul (hMg y) le_rfl (abs_nonneg _) hMg0)
      _ = Mg * ∫ u in (x - R)..(x + R), abs (Real.log |u|) := by
          rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R), intervalIntegral.integral_const_mul]
          congr 1; simpa [sub_neg_eq_add] using intervalIntegral.integral_comp_sub_left (fun u => abs (Real.log |u|)) x (a := -R) (b := R)
      _ ≤ C := by
          refine mul_le_mul_of_nonneg_left ?_ hMg0
          have h1 : 0 ≤ ∫ u in (-2 * R)..(x - R), abs (Real.log |u|) := intervalIntegral.integral_nonneg (by linarith [hx.1]) fun _ _ => abs_nonneg _
          have h2 : 0 ≤ ∫ u in (x + R)..(2 * R), abs (Real.log |u|) := intervalIntegral.integral_nonneg (by linarith [hx.2]) fun _ _ => abs_nonneg _
          have ha1 := intervalIntegral.integral_add_adjacent_intervals (hlog_int (-2 * R) (x - R)) (hlog_int (x - R) (x + R))
          have ha2 := intervalIntegral.integral_add_adjacent_intervals (hlog_int (-2 * R) (x + R)) (hlog_int (x + R) (2 * R))
          linarith
  have hnot_mem : ∀ x, x ∉ Icc (-R) R → R < |x| := fun x hx => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · exact lt_of_lt_of_le (by linarith : R < -x) (neg_le_abs x)
    · exact lt_of_lt_of_le h (le_abs_self x)
  have hrew : (fun x => f x * dkLogPotential g x) = (Icc (-R) R).indicator (fun x => f x * dkLogPotential g x) := funext fun x => by
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hsf' x (hnot_mem x hx), zero_mul]
  have hmeas : AEStronglyMeasurable (fun x => f x * dkLogPotential g x) volume := by
    rw [hrew, aestronglyMeasurable_indicator_iff measurableSet_Icc]; exact hf.aestronglyMeasurable.restrict.mul hpot_meas
  have hdom_all : Integrable ((Icc (-R) R).indicator (fun _ : ℝ => Mf * C)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Mf * C))
  refine hdom_all.mono' hmeas (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]; by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx, abs_mul]; exact mul_le_mul (hMf x) (hpot_bdd x hx) (abs_nonneg _) hMf0
  · rw [indicator_of_notMem hx, hsf' x (hnot_mem x hx), zero_mul, abs_zero]

/-! ### Section 2: CDF Quantile Partition and Pair-Counting Bounds -/

private lemma exists_quantile_partition {ρ : ℝ → ℝ} {R s : ℝ} (hR : 1 ≤ R) (hs : 0 < s)
    (hcsb : CompactlySupportedBounded ρ) (hle : ∀ x, ρ x ≤ s)
    (hsupp : ∀ x, R < |x| → ρ x = 0) (hint1 : ∫ x : ℝ, ρ x = 1) {N : ℕ} (hN : 2 ≤ N) :
    ∃ a : ℕ → ℝ,
      a 0 = -R ∧ a N = R ∧
      (∀ k ≤ N, -R ≤ a k ∧ a k ≤ R) ∧
      (∀ k l, k ≤ l → l ≤ N → a k ≤ a l) ∧
      (∀ k < N, ∫ t in (a k)..(a (k + 1)), ρ t = 1 / (N : ℝ)) ∧
      (∀ k l, k ≤ l → l ≤ N → ((l - k : ℕ) : ℝ) / (s * (N : ℝ)) ≤ a l - a k) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let cdf : ℝ → ℝ := fun x => ∫ t in (-R)..x, ρ t
  have hcdf_cont : Continuous cdf :=
    intervalIntegral.continuous_primitive (fun _ _ => hcsb.integrable.intervalIntegrable) (-R)
  have hcdf_lo : cdf (-R) = 0 := intervalIntegral.integral_same
  have hcdf_hi : cdf R = 1 := by
    dsimp only [cdf]
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      ← integral_eq_setIntegral_Ioo_of_support hsupp, hint1]
  have hcdf_sub : ∀ x y : ℝ, cdf y - cdf x = ∫ t in x..y, ρ t := fun x y => by
    dsimp only [cdf]
    have := intervalIntegral.integral_add_adjacent_intervals
      (hcsb.integrable.intervalIntegrable (a := -R) (b := x))
      (hcsb.integrable.intervalIntegrable (a := x) (b := y))
    linarith
  let S : ℕ → Set ℝ := fun k => {x ∈ Icc (-R) R | (k : ℝ) / (N : ℝ) ≤ cdf x}
  have hS_closed : ∀ k, IsClosed (S k) := fun _ => isClosed_Icc.inter (isClosed_le continuous_const hcdf_cont)
  have hS_ne : ∀ k ≤ N, (S k).Nonempty := fun k hk =>
    ⟨R, ⟨by linarith, le_rfl⟩, by rw [hcdf_hi]; exact (div_le_one hNpos).mpr (Nat.cast_le.mpr hk)⟩
  have hS_bdd : ∀ k, BddBelow (S k) := fun _ => ⟨-R, fun _ hx => hx.1.1⟩
  let a : ℕ → ℝ := fun k => if k = N then R else sInf (S k)
  have ha0 : a 0 = -R := by
    simp only [a, show (0 : ℕ) ≠ N by omega, ↓reduceIte]
    exact le_antisymm (csInf_le (hS_bdd 0) ⟨⟨le_rfl, by linarith⟩, by simp [hcdf_lo]⟩)
      ((hS_closed 0).csInf_mem (hS_ne 0 (Nat.zero_le N)) (hS_bdd 0)).1.1
  have haN : a N = R := by simp [a]
  have ha_mem : ∀ k ≤ N, -R ≤ a k ∧ a k ≤ R := fun k hk => by
    by_cases hkN : k = N
    · subst hkN; rw [haN]; exact ⟨by linarith, le_rfl⟩
    · simp only [a, hkN, ↓reduceIte]; exact ((hS_closed k).csInf_mem (hS_ne k hk) (hS_bdd k)).1
  have ha_cdf : ∀ k ≤ N, cdf (a k) = (k : ℝ) / (N : ℝ) := fun k hk => by
    by_cases hkN : k = N
    · subst hkN; rw [haN, hcdf_hi, div_self hNpos.ne']
    · by_cases hk0 : k = 0
      · subst hk0; rw [ha0, hcdf_lo]; simp
      · have hmem := (hS_closed k).csInf_mem (hS_ne k hk) (hS_bdd k)
        simp only [a, hkN, ↓reduceIte]
        refine le_antisymm ?_ hmem.2
        by_contra hgt; push Not at hgt
        have hgt_lo : -R < sInf (S k) := lt_of_le_of_ne hmem.1.1 fun heq => by
          have : (k : ℝ) / (N : ℝ) < cdf (-R) := heq ▸ hgt
          rw [hcdf_lo] at this
          linarith [div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0 : (0 : ℝ) < (k : ℝ)) hNpos]
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
          (hcdf_cont.continuousAt.eventually (Ioi_mem_nhds hgt))
        let x' : ℝ := max (-R) (sInf (S k) - δ / 2)
        have hx'_lt : x' < sInf (S k) := max_lt hgt_lo (by linarith)
        have hx'_dist : dist x' (sInf (S k)) < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx'_lt)]; linarith [le_max_right (-R) (sInf (S k) - δ / 2)]
        linarith [csInf_le (hS_bdd k) ⟨⟨le_max_left _ _, hx'_lt.le.trans hmem.1.2⟩, (hball hx'_dist).le⟩]
  have ha_mono : ∀ k l, k ≤ l → l ≤ N → a k ≤ a l := fun k l hkl hlN => by
    by_cases hl : l = N
    · subst hl; rw [haN]; exact (ha_mem k (hkl.trans hlN)).2
    · simp only [a, show k ≠ N by omega, hl, ↓reduceIte]
      exact csInf_le_csInf (hS_bdd k) (hS_ne l hlN) fun x hx =>
        ⟨hx.1, (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkl) hNpos.le).trans hx.2⟩
  refine ⟨a, ha0, haN, ha_mem, ha_mono, fun k hk => ?_, fun k l hkl hlN => ?_⟩
  · rw [← hcdf_sub, ha_cdf (k + 1) hk, ha_cdf k hk.le]; push_cast; ring
  · have hdiff : ((l - k : ℕ) : ℝ) / (N : ℝ) = ∫ t in (a k)..(a l), ρ t := by
      rw [← hcdf_sub, ha_cdf l hlN, ha_cdf k (hkl.trans hlN), ← sub_div, Nat.cast_sub hkl]
    have hle_int : ∫ t in (a k)..(a l), ρ t ≤ s * (a l - a k) :=
      (intervalIntegral.integral_mono_on (ha_mono k l hkl hlN) hcsb.integrable.intervalIntegrable
        intervalIntegrable_const fun t _ => hle t).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    rw [div_le_iff₀ (mul_pos hs hNpos)]
    have hmul := mul_le_mul_of_nonneg_right (hdiff ▸ hle_int) hNpos.le
    rw [div_mul_cancel₀ _ hNpos.ne'] at hmul; linarith

private lemma sum_bad_pairs_card_le (N K : ℕ) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p =>
      ¬ (p.1.1 + K ≤ p.2.1 ∧ p.2.1 + 1 < N) ∧ ¬ (p.2.1 + K ≤ p.1.1 ∧ p.1.1 + 1 < N))).card ≤
      (2 * K + 2) * N := by
  let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p =>
    ¬ (p.1.1 + K ≤ p.2.1 ∧ p.2.1 + 1 < N) ∧ ¬ (p.2.1 + K ≤ p.1.1 ∧ p.1.1 + 1 < N))
  let A := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 = N - 1)
  let B := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2.1 = N - 1)
  let C := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2.1 < p.1.1 + K ∧ p.1.1 < p.2.1 + K)
  have hsub : S ⊆ A ∪ (B ∪ C) := fun p hp => by
    have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have := p.1.isLt; have := p.2.isLt; omega
  have hA : A.card ≤ N := by
    simpa using Finset.card_le_card_of_injOn (s := A) (t := (Finset.univ : Finset (Fin N))) Prod.snd
      (fun _ _ => Finset.mem_univ _) fun p hp q hq h =>
      Prod.ext (Fin.ext (by have := (Finset.mem_filter.mp hp).2; have := (Finset.mem_filter.mp hq).2; omega)) h
  have hB : B.card ≤ N := by
    simpa using Finset.card_le_card_of_injOn (s := B) (t := (Finset.univ : Finset (Fin N))) Prod.fst
      (fun _ _ => Finset.mem_univ _) fun p hp q hq h =>
      Prod.ext h (Fin.ext (by have := (Finset.mem_filter.mp hp).2; have := (Finset.mem_filter.mp hq).2; omega))
  have hC : C.card ≤ 2 * K * N := by
    simpa [Finset.card_product, mul_comm] using Finset.card_le_card_of_injOn (s := C)
      (t := (Finset.univ : Finset (Fin N)) ×ˢ Finset.range (2 * K)) (fun p => (p.1, p.2.1 + K - p.1.1))
      (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by dsimp only; have := (Finset.mem_filter.mp hp).2; omega)⟩)
      fun p hp q hq h => by
        dsimp only at h; rw [Prod.mk.injEq] at h
        have := (Finset.mem_filter.mp hp).2; have := (Finset.mem_filter.mp hq).2; have := congrArg Fin.val h.1
        exact Prod.ext h.1 (Fin.ext (by omega))
  have hBC := Finset.card_union_le B C
  calc S.card ≤ (A ∪ (B ∪ C)).card := Finset.card_le_card hsub
    _ ≤ A.card + (B ∪ C).card := Finset.card_union_le _ _
    _ ≤ (2 * K + 2) * N := by nlinarith

private lemma sum_near_upper_card_le (N K : ℕ) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2 ∧ p.2.1 < p.1.1 + K + 1)).card ≤ K * N := by
  let S := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2 ∧ p.2.1 < p.1.1 + K + 1)
  simpa [S, Finset.card_product, mul_comm] using Finset.card_le_card_of_injOn (s := S)
    (t := (Finset.univ : Finset (Fin N)) ×ˢ Finset.range K) (fun p => (p.1, p.2.1 - p.1.1 - 1))
    (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by
      dsimp only; have : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2.1; have := (Finset.mem_filter.mp hp).2.2; omega)⟩)
    fun p hp q hq h => by
      dsimp only at h; rw [Prod.mk.injEq] at h
      have : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2.1; have : q.1.1 < q.2.1 := (Finset.mem_filter.mp hq).2.1
      have := congrArg Fin.val h.1; exact Prod.ext h.1 (Fin.ext (by omega))

/-! ### Section 3: Quantile-Witness Theorem for Strictly Capped Densities -/

/-- **Quantile-Witness Theorem for Strictly Capped Densities:** for any compactly supported
    bounded probability density `ρ` satisfying `0 ≤ ρ ≤ s < 1` (with `0 < s < 1`), there exist
    constants `C₁, C₂ ≥ 0` (independent of `N`) such that for every `N ≥ 2` there is a strictly
    decreasing shifted `U(N)` weight `h` with
    `(1 / N) ∑ x_i² ≤ ∫ t² ρ(t) dt + C₁ / N` and
    `dkLogEnergy ρ + log s ≤ (2 / N²) ∑_{i < j} log((h_i - h_j) / N) + C₂ (1 + log N) / N`. -/
theorem exists_quantile_witness_capped {ρ : ℝ → ℝ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hρ_prob : DKProbDensity ρ) (hρ_le : ∀ x, ρ x ≤ s) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (N : ℕ), 2 ≤ N →
      ∃ h : {h : Fin N → ℤ // StrictAnti h},
        (1 / (N : ℝ)) * (∑ i : Fin N, empCenter N h.1 i ^ 2) ≤
          (∫ t : ℝ, t ^ 2 * ρ t) + C₁ / (N : ℝ) ∧
        dkLogEnergy ρ + Real.log s ≤
          (2 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N,
            if i < j then Real.log (((h.1 i - h.1 j : ℤ) : ℝ) / (N : ℝ)) else 0) +
            C₂ * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
  have hρ_csb := hρ_prob.csb
  have hρ_nn := hρ_prob.nonneg
  let η : ℝ := 1 - s
  have hη0 : 0 < η := by dsimp only [η]; linarith
  obtain ⟨R₀, _, hsupp₀⟩ := hρ_csb.support_bound
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  have hsupp : ∀ x, R < |x| → ρ x = 0 := fun x hx => hsupp₀ x (lt_of_le_of_lt (le_max_left _ _) hx)
  let K : ℕ := Int.toNat ⌈1 / η⌉ + 1
  have hK_gt : 1 / η < (K : ℝ) := by
    have hnn : 0 ≤ ⌈1 / η⌉ := Int.ceil_nonneg (by positivity)
    have hcast : (K : ℝ) = (⌈1 / η⌉ : ℝ) + 1 := by
      dsimp only [K]; push_cast; congr 1; exact_mod_cast Int.toNat_of_nonneg hnn
    linarith [Int.le_ceil (1 / η)]
  have hK2 : 2 ≤ K := by
    have : 1 ≤ ⌈1 / η⌉ := Int.ceil_pos.mpr (by positivity)
    dsimp only [K]; omega
  let C₁ : ℝ := R ^ 2 + 2 * R + 1
  let C₂ : ℝ := (2 * (K : ℝ) + 2) * Real.log (2 * R) + 2 * (K : ℝ)
  have hlog2R_nn : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  refine ⟨C₁, C₂, by dsimp only [C₁]; positivity, by dsimp only [C₂]; positivity, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨a, ha0, haN, ha_mem, ha_mono, ha_mass, ha_gap⟩ :=
    exists_quantile_partition hR1 hs0 hρ_csb hρ_le hsupp hρ_prob.integral_eq_one hN
  let b : Fin N → ℤ := fun k => ⌊(N : ℝ) * a k.1 + ((N : ℝ) - 1) / 2⌋
  have hb_mono : StrictMono b := fun i j hij => by
    have hgap := ha_gap i.1 j.1 hij.le j.isLt.le
    have hji : (1 : ℝ) ≤ ((j.1 - i.1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hij
    have h1 : 1 / s ≤ (N : ℝ) * (a j.1 - a i.1) := by
      have hmul := mul_le_mul_of_nonneg_left hgap hNpos.le
      rw [show (N : ℝ) * (((j.1 - i.1 : ℕ) : ℝ) / (s * (N : ℝ))) = ((j.1 - i.1 : ℕ) : ℝ) / s by
        field_simp [hNpos.ne', hs0.ne']] at hmul
      exact (div_le_div_of_nonneg_right hji hs0.le).trans hmul
    have hfl : b i + 1 ≤ b j := by
      dsimp only [b]; rw [← Int.floor_add_one]
      exact Int.floor_mono (by linarith [(one_lt_div hs0).mpr hs1])
    omega
  let rev : Fin N ≃ Fin N := Fin.revPerm
  let hfun : Fin N → ℤ := fun i => b (rev i)
  have hh : StrictAnti hfun := fun i j hij => hb_mono (Fin.rev_lt_rev.mpr hij)
  refine ⟨⟨hfun, hh⟩, ?_, ?_⟩
  · -- Quadratic moment bound via exact telescoping
    let y : Fin N → ℝ := fun k => ((b k : ℝ) - ((N : ℝ) - 1) / 2) / (N : ℝ)
    have hsum_rev : (∑ i : Fin N, empCenter N hfun i ^ 2) = ∑ k : Fin N, y k ^ 2 := by
      simpa [empCenter, hfun, y] using rev.sum_comp (fun k : Fin N => y k ^ 2)
    rw [hsum_rev]
    have hy_diff : ∀ k : Fin N, y k ^ 2 ≤ a k.1 ^ 2 + (2 * R + 1) / (N : ℝ) := fun k => by
      have hfl1 : (b k : ℝ) ≤ (N : ℝ) * a k.1 + ((N : ℝ) - 1) / 2 := Int.floor_le _
      have hfl2 : (N : ℝ) * a k.1 + ((N : ℝ) - 1) / 2 - 1 < (b k : ℝ) := by
        linarith [Int.lt_floor_add_one ((N : ℝ) * a k.1 + ((N : ℝ) - 1) / 2)]
      have hy_hi : y k ≤ a k.1 := by dsimp only [y]; rw [div_le_iff₀ hNpos]; linarith
      have hy_lo : a k.1 - 1 / (N : ℝ) < y k := by
        dsimp only [y]; rw [lt_div_iff₀ hNpos, sub_mul, one_div_mul_cancel hNpos.ne']; linarith
      have hya : |y k - a k.1| ≤ 1 / (N : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hysum : |y k + a k.1| ≤ 2 * R + 1 := by
        have hN1 : (1 : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast (by omega : 1 ≤ N))
        rw [abs_le]; constructor <;> linarith [ha_mem k.1 k.isLt.le]
      have hprod : y k ^ 2 - a k.1 ^ 2 ≤ (2 * R + 1) / (N : ℝ) :=
        calc y k ^ 2 - a k.1 ^ 2 ≤ |y k ^ 2 - a k.1 ^ 2| := le_abs_self _
          _ = |y k - a k.1| * |y k + a k.1| := by rw [← abs_mul]; congr 1; ring
          _ ≤ (1 / (N : ℝ)) * (2 * R + 1) := mul_le_mul hya hysum (abs_nonneg _) (by positivity)
          _ = (2 * R + 1) / (N : ℝ) := by ring
      linarith
    let u : ℕ → ℝ := fun k => if 0 ≤ a k then a k else if a (k + 1) ≤ 0 then a (k + 1) else 0
    have hu_le : ∀ k : Fin N, (1 / (N : ℝ)) * u k.1 ^ 2 ≤ ∫ t in (a k.1)..(a (k.1 + 1)), t ^ 2 * ρ t := fun k => by
      calc (1 / (N : ℝ)) * u k.1 ^ 2
          = ∫ t in (a k.1)..(a (k.1 + 1)), u k.1 ^ 2 * ρ t := by rw [intervalIntegral.integral_const_mul, ha_mass k.1 k.isLt]; ring
        _ ≤ ∫ t in (a k.1)..(a (k.1 + 1)), t ^ 2 * ρ t :=
            intervalIntegral.integral_mono_on (ha_mono k.1 (k.1 + 1) (Nat.le_succ _) k.isLt)
              (hρ_csb.integrable.const_mul _).intervalIntegrable
              (hρ_csb.mul_continuous (continuous_pow 2)).integrable.intervalIntegrable fun t ht =>
              mul_le_mul_of_nonneg_right (by dsimp only [u]; split_ifs <;> nlinarith [ht.1, ht.2]) (hρ_nn t)
    have htel : ∑ k ∈ Finset.range N, (a k ^ 2 - u k ^ 2) = R ^ 2 := by
      have hstep : ∀ k ∈ Finset.range N, a k ^ 2 - u k ^ 2 = (max (-a k) 0) ^ 2 - (max (-a (k + 1)) 0) ^ 2 := fun k hk => by
        have hmono := ha_mono k (k + 1) (Nat.le_succ _) (Finset.mem_range.mp hk)
        dsimp only [u]; split_ifs with h1 h2
        · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub' (fun k => (max (-a k) 0) ^ 2) N,
        ha0, haN, neg_neg, max_eq_left hR_pos.le, max_eq_right (by linarith : -R ≤ 0)]; ring
    have hsum_int : ∑ k ∈ Finset.range N, ∫ t in (a k)..(a (k + 1)), t ^ 2 * ρ t = ∫ t : ℝ, t ^ 2 * ρ t := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ =>
        (hρ_csb.mul_continuous (continuous_pow 2)).integrable.intervalIntegrable), ha0, haN,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
        ← integral_eq_setIntegral_Ioo_of_support (fun x hx => by rw [hsupp x hx, mul_zero])]
    have hsum_u : (1 / (N : ℝ)) * (∑ k : Fin N, u k.1 ^ 2) ≤ ∫ t : ℝ, t ^ 2 * ρ t := by
      rw [Finset.mul_sum, ← hsum_int, ← Fin.sum_univ_eq_sum_range (fun k => ∫ t in (a k)..(a (k + 1)), t ^ 2 * ρ t)]
      exact Finset.sum_le_sum fun k _ => hu_le k
    have hsum_a : ∑ k : Fin N, a k.1 ^ 2 = (∑ k : Fin N, u k.1 ^ 2) + R ^ 2 := by
      have h1 : ∑ k : Fin N, (a k.1 ^ 2 - u k.1 ^ 2) = R ^ 2 := by rwa [Fin.sum_univ_eq_sum_range (fun k => a k ^ 2 - u k ^ 2)]
      rw [Finset.sum_sub_distrib] at h1; linarith
    have hsum_y : (1 / (N : ℝ)) * (∑ k : Fin N, y k ^ 2) ≤ (1 / (N : ℝ)) * (∑ k : Fin N, a k.1 ^ 2) + (2 * R + 1) / (N : ℝ) := by
      have h1 : ∑ k : Fin N, y k ^ 2 ≤ (∑ k : Fin N, a k.1 ^ 2) + (N : ℝ) * ((2 * R + 1) / (N : ℝ)) :=
        (Finset.sum_le_sum fun k _ => hy_diff k).trans_eq (by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      rwa [mul_add, ← mul_assoc, one_div_mul_cancel hNpos.ne', one_mul] at h2
    have hC1 : (1 / (N : ℝ)) * R ^ 2 + (2 * R + 1) / (N : ℝ) = C₁ / (N : ℝ) := by dsimp only [C₁]; ring
    rw [hsum_a, mul_add] at hsum_y; linarith
  · -- Logarithmic energy lower bound via far-pair quantile comparison
    let I : Fin N → Fin N → ℝ := fun r s' =>
      ∫ x in (a r.1)..(a (r.1 + 1)), ρ x * ∫ y in (a s'.1)..(a (s'.1 + 1)), Real.log |x - y| * ρ y
    have hcell_int : ∀ (s' : Fin N),
        Integrable (fun x : ℝ => ρ x * ∫ y in (a s'.1)..(a (s'.1 + 1)), Real.log |x - y| * ρ y) volume := by
      intro s'
      let ρs : ℝ → ℝ := (Ioc (a s'.1) (a (s'.1 + 1))).indicator ρ
      have hρs_csb : CompactlySupportedBounded ρs := by
        obtain ⟨M, hM0, hM⟩ := hρ_csb.bounded
        refine ⟨hρ_csb.aestronglyMeasurable.indicator measurableSet_Ioc,
          ⟨R, hR_pos, fun x hx => by dsimp only [ρs]; by_cases hm : x ∈ Ioc (a s'.1) (a (s'.1 + 1)) <;> simp [hm, hsupp x hx]⟩,
          ⟨M, hM0, fun x => by dsimp only [ρs]; by_cases hm : x ∈ Ioc (a s'.1) (a (s'.1 + 1)) <;> simp [hm, hM x, hM0]⟩⟩
      have hpot_s : ∀ x : ℝ, dkLogPotential ρs x = ∫ y in (a s'.1)..(a (s'.1 + 1)), Real.log |x - y| * ρ y := fun x => by
        rw [dkLogPotential, intervalIntegral.integral_of_le (ha_mono s'.1 (s'.1 + 1) (Nat.le_succ _) s'.isLt),
          show (fun y : ℝ => Real.log |x - y| * ρs y) = (Ioc (a s'.1) (a (s'.1 + 1))).indicator (fun y => Real.log |x - y| * ρ y) from
            funext fun y => by dsimp only [ρs]; by_cases hy : y ∈ Ioc (a s'.1) (a (s'.1 + 1)) <;> simp [hy],
          integral_indicator measurableSet_Ioc]
      simp_rw [← hpot_s]; exact integrable_mul_dkLogPotential_csb hρ_csb hρs_csb
    have hlog_split : dkLogEnergy ρ = ∑ r : Fin N, ∑ s' : Fin N, I r s' := by
      have hpot_split : ∀ x : ℝ, dkLogPotential ρ x =
          ∑ s' : Fin N, ∫ y in (a s'.1)..(a (s'.1 + 1)), Real.log |x - y| * ρ y := fun x => by
        rw [dkLogPotential, integral_eq_setIntegral_Ioo_of_support (fun y hy => by rw [hsupp y hy, mul_zero]),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
          ← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ =>
            (integrable_log_abs_mul_csb hρ_csb x).intervalIntegrable),
          ← Fin.sum_univ_eq_sum_range]
      rw [dkLogEnergy, dkCrossLogEnergy,
        integral_eq_setIntegral_Ioo_of_support (fun x hx => by rw [hsupp x hx, zero_mul]),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
        ← ha0, ← haN, ← intervalIntegral.sum_integral_adjacent_intervals (fun k _ =>
          (integrable_mul_dkLogPotential_csb hρ_csb hρ_csb).intervalIntegrable),
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmul_sum : (fun x => ρ x * dkLogPotential ρ x) =
          fun x => ∑ s' : Fin N, ρ x * ∫ y in (a s'.1)..(a (s'.1 + 1)), Real.log |x - y| * ρ y :=
        funext fun x => by rw [hpot_split x, Finset.mul_sum]
      rw [hmul_sum, intervalIntegral.integral_finsetSum (fun s' _ => (hcell_int s').intervalIntegrable)]
    have hI_le_const : ∀ r s' : Fin N, ∀ M : ℝ,
        (∀ x ∈ Icc (a r.1) (a (r.1 + 1)), ∀ y ∈ Icc (a s'.1) (a (s'.1 + 1)), Real.log |x - y| ≤ M) →
        I r s' ≤ M / (N : ℝ) ^ 2 := fun r s' M hM => by
      dsimp only [I]
      have hinner : ∀ x ∈ Icc (a r.1) (a (r.1 + 1)),
          (∫ y in (a s'.1)..(a (s'.1 + 1)), Real.log |x - y| * ρ y) ≤ M / (N : ℝ) := fun x hx =>
        (intervalIntegral.integral_mono_on (ha_mono s'.1 (s'.1 + 1) (Nat.le_succ _) s'.isLt)
          (integrable_log_abs_mul_csb hρ_csb x).intervalIntegrable (hρ_csb.integrable.const_mul M).intervalIntegrable
          fun y hy => mul_le_mul_of_nonneg_right (hM x hx y hy) (hρ_nn y)).trans_eq
          (by rw [intervalIntegral.integral_const_mul, ha_mass s'.1 s'.isLt]; ring)
      exact (intervalIntegral.integral_mono_on (ha_mono r.1 (r.1 + 1) (Nat.le_succ _) r.isLt)
        (hcell_int s').intervalIntegrable (hρ_csb.integrable.mul_const _).intervalIntegrable
        fun x hx => mul_le_mul_of_nonneg_left (hinner x hx) (hρ_nn x)).trans_eq
        (by rw [intervalIntegral.integral_mul_const, ha_mass r.1 r.isLt]; ring)
    have hfar_bound : ∀ u v : Fin N, u.1 + K + 1 ≤ v.1 →
        Real.log (a v.1 - a u.1) ≤ Real.log (((b v - b u : ℤ) : ℝ) / (N : ℝ)) - Real.log s := fun u v huv => by
      have hgap := ha_gap u.1 v.1 (by omega) v.isLt.le
      have hK_le : (K : ℝ) + 1 ≤ ((v.1 - u.1 : ℕ) : ℝ) := by exact_mod_cast (show K + 1 ≤ v.1 - u.1 by omega)
      have hNdiff : (1 / η) < (N : ℝ) * (a v.1 - a u.1) := by
        have hmul := mul_le_mul_of_nonneg_left hgap hNpos.le
        rw [show (N : ℝ) * (((v.1 - u.1 : ℕ) : ℝ) / (s * (N : ℝ))) = ((v.1 - u.1 : ℕ) : ℝ) / s by
          field_simp [hNpos.ne', hs0.ne']] at hmul
        have h1 : (K : ℝ) < ((v.1 - u.1 : ℕ) : ℝ) / s := by rw [lt_div_iff₀ hs0]; nlinarith
        linarith
      have hfl1 : (N : ℝ) * a v.1 + ((N : ℝ) - 1) / 2 - 1 < (b v : ℝ) := by
        linarith [Int.lt_floor_add_one ((N : ℝ) * a v.1 + ((N : ℝ) - 1) / 2)]
      have hfl2 : (b u : ℝ) ≤ (N : ℝ) * a u.1 + ((N : ℝ) - 1) / 2 := Int.floor_le _
      have hb_gt : s * (N : ℝ) * (a v.1 - a u.1) < ((b v - b u : ℤ) : ℝ) := by
        have hη_mul : 1 < η * ((N : ℝ) * (a v.1 - a u.1)) := by
          have := (div_lt_iff₀ hη0).mp hNdiff; linarith
        push_cast; dsimp only [η] at hη_mul; nlinarith
      have hpos1 : 0 < a v.1 - a u.1 := by nlinarith [div_pos one_pos hη0]
      have hle_arg : s * (a v.1 - a u.1) ≤ ((b v - b u : ℤ) : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hNpos]; linarith
      have hlog := Real.log_le_log (mul_pos hs0 hpos1) hle_arg
      rw [Real.log_mul hs0.ne' hpos1.ne'] at hlog; linarith
    have hI_all : ∀ r s' : Fin N, I r s' ≤ Real.log (2 * R) / (N : ℝ) ^ 2 := fun r s' =>
      hI_le_const r s' (Real.log (2 * R)) fun x hx y hy => by
        have hdist : |x - y| ≤ 2 * R := abs_le.mpr ⟨by linarith [hx.1, hy.2, ha_mem r.1 r.isLt.le, ha_mem (s'.1 + 1) s'.isLt],
          by linarith [hx.2, hy.1, ha_mem (r.1 + 1) r.isLt, ha_mem s'.1 s'.isLt.le]⟩
        rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | hpos
        · rw [← h0, Real.log_zero]; exact hlog2R_nn
        · exact Real.log_le_log hpos hdist
    have hI_far : ∀ r s' : Fin N, r.1 + K ≤ s'.1 → ∀ hs' : s'.1 + 1 < N,
        I r s' ≤ (Real.log (((b ⟨s'.1 + 1, hs'⟩ - b r : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2 ∧
        I s' r ≤ (Real.log (((b ⟨s'.1 + 1, hs'⟩ - b r : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2 := by
      intro r s' hrs hs'
      have hpos_gap : 0 < a s'.1 - a (r.1 + 1) := by
        have hg := ha_gap (r.1 + 1) s'.1 (by omega) s'.isLt.le
        have h1 : (0 : ℝ) < ((s'.1 - (r.1 + 1) : ℕ) : ℝ) / (s * (N : ℝ)) :=
          div_pos (by exact_mod_cast (show 0 < s'.1 - (r.1 + 1) by omega)) (mul_pos hs0 hNpos)
        linarith
      refine ⟨hI_le_const r s' _ fun x hx y hy => ?_, hI_le_const s' r _ fun x hx y hy => ?_⟩
      · have hxy_pos : 0 < y - x := by linarith [hx.2, hy.1]
        rw [abs_sub_comm, abs_of_pos hxy_pos]
        exact (Real.log_le_log hxy_pos (by linarith [hx.1, hy.2])).trans (hfar_bound r ⟨s'.1 + 1, hs'⟩ (by dsimp; omega))
      · have hxy_pos : 0 < x - y := by linarith [hx.1, hy.2]
        rw [abs_of_pos hxy_pos]
        exact (Real.log_le_log hxy_pos (by linarith [hx.2, hy.1])).trans (hfar_bound r ⟨s'.1 + 1, hs'⟩ (by dsimp; omega))
    set P1 := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 + K ≤ p.2.1 ∧ p.2.1 + 1 < N)
    set P2 := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2.1 + K ≤ p.1.1 ∧ p.1.1 + 1 < N)
    set PB := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p =>
      ¬ (p.1.1 + K ≤ p.2.1 ∧ p.2.1 + 1 < N) ∧ ¬ (p.2.1 + K ≤ p.1.1 ∧ p.1.1 + 1 < N))
    set Q := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 + K + 1 ≤ p.2.1)
    have hdisj12 : Disjoint P1 P2 := Finset.disjoint_filter.mpr fun p _ h1 h2 => by omega
    have hdisjB : Disjoint (P1 ∪ P2) PB := Finset.disjoint_left.mpr fun p hp1 hp2 => by
      have ⟨hn1, hn2⟩ := (Finset.mem_filter.mp hp2).2
      rcases Finset.mem_union.mp hp1 with h | h
      · exact hn1 (Finset.mem_filter.mp h).2
      · exact hn2 (Finset.mem_filter.mp h).2
    have hcov : (P1 ∪ P2) ∪ PB = Finset.univ := by
      ext p; simp only [P1, P2, PB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h1 : p.1.1 + K ≤ p.2.1 ∧ p.2.1 + 1 < N
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : p.2.1 + K ≤ p.1.1 ∧ p.1.1 + 1 < N
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h1, h2⟩
    have hP1Q_sum : ∀ g : Fin N × Fin N → ℝ,
        ∑ p ∈ P1, (if hs' : p.2.1 + 1 < N then g (p.1, ⟨p.2.1 + 1, hs'⟩) else 0) = ∑ q ∈ Q, g q := fun g =>
      Finset.sum_bij (fun p hp => (p.1, ⟨p.2.1 + 1, (Finset.mem_filter.mp hp).2.2⟩))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hp).2.1; dsimp; omega⟩)
        (fun _ _ _ _ h => by
          rw [Prod.mk.injEq] at h
          exact Prod.ext h.1 (Fin.ext (by have := congrArg Fin.val h.2; dsimp at this; omega)))
        (fun q hq => ⟨(q.1, ⟨q.2.1 - 1, by have := q.2.isLt; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hq).2; have := q.2.isLt; dsimp; omega⟩,
          Prod.ext rfl (Fin.ext (by have := (Finset.mem_filter.mp hq).2; dsimp; omega))⟩)
        (fun p hp => by simp [(Finset.mem_filter.mp hp).2.2])
    have hP1_Q : ∀ f : Fin N × Fin N → ℝ,
        (∀ p : Fin N × Fin N, p ∈ P1 → ∀ hs' : p.2.1 + 1 < N,
          f p ≤ (Real.log (((b ⟨p.2.1 + 1, hs'⟩ - b p.1 : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2) →
        ∑ p ∈ P1, f p ≤ ∑ q ∈ Q, (Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2 := fun f hf => by
      rw [← hP1Q_sum (fun q => (Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2)]
      exact Finset.sum_le_sum fun p hp => by rw [dif_pos (Finset.mem_filter.mp hp).2.2]; exact hf p hp _
    have hsum_P1 : ∑ p ∈ P1, I p.1 p.2 ≤
        ∑ q ∈ Q, (Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2 :=
      hP1_Q (fun p => I p.1 p.2) fun p hp hs' => (hI_far p.1 p.2 (Finset.mem_filter.mp hp).2.1 hs').1
    have hP2_swap : ∀ f : Fin N × Fin N → ℝ, ∑ p ∈ P2, f p = ∑ p ∈ P1, f (p.2, p.1) := fun f =>
      Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
        (fun _ _ => rfl)
    have hsum_P2 : ∑ p ∈ P2, I p.1 p.2 ≤
        ∑ q ∈ Q, (Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2 := by
      rw [hP2_swap (fun p => I p.1 p.2)]
      exact hP1_Q (fun p => I p.2 p.1) fun p hp hs' => (hI_far p.1 p.2 (Finset.mem_filter.mp hp).2.1 hs').2
    have hsum_PB : ∑ p ∈ PB, I p.1 p.2 ≤ (2 * (K : ℝ) + 2) * Real.log (2 * R) / (N : ℝ) := by
      calc ∑ p ∈ PB, I p.1 p.2
          ≤ ∑ _p ∈ PB, Real.log (2 * R) / (N : ℝ) ^ 2 := Finset.sum_le_sum fun p _ => hI_all p.1 p.2
        _ = (PB.card : ℝ) * (Real.log (2 * R) / (N : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((2 * K + 2) * N : ℕ) : ℝ) * (Real.log (2 * R) / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (sum_bad_pairs_card_le N K)) (by positivity)
        _ = (2 * (K : ℝ) + 2) * Real.log (2 * R) / (N : ℝ) := by push_cast; field_simp [hNpos.ne']
    have hQ_card : (Q.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
      have hP1Q : (P1.card : ℝ) = (Q.card : ℝ) := by
        have h := hP1Q_sum (fun _ => (1 : ℝ))
        have h1 : ∑ p ∈ P1, (if _ : p.2.1 + 1 < N then (1 : ℝ) else 0) = (P1.card : ℝ) := by
          rw [Finset.sum_congr rfl fun p hp => dif_pos (Finset.mem_filter.mp hp).2.2]; simp
        rw [h1] at h; simpa using h
      have hP1P2 : (P2.card : ℝ) = (P1.card : ℝ) := by simpa using hP2_swap (fun _ => (1 : ℝ))
      have h1 : ((P1 ∪ P2).card : ℝ) ≤ ((Finset.univ : Finset (Fin N × Fin N)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ _)
      rw [Finset.card_union_of_disjoint hdisj12, Nat.cast_add, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul, ← sq, hP1P2, hP1Q] at h1
      linarith
    have hQ_split : 2 * (∑ q ∈ Q, (Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2) ≤
        (2 / (N : ℝ) ^ 2) * (∑ q ∈ Q, Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ))) - Real.log s := by
      have hexp : ∑ q ∈ Q, (Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ)) - Real.log s) / (N : ℝ) ^ 2 =
          (1 / (N : ℝ) ^ 2) * (∑ q ∈ Q, Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ))) +
          ((Q.card : ℝ) / (N : ℝ) ^ 2) * (-Real.log s) := by
        simp_rw [sub_div, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hexp]
      have hlogs_nn : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs1.le)
      have h2Q : 2 * ((Q.card : ℝ) / (N : ℝ) ^ 2) ≤ 1 := by
        rw [mul_div_assoc', div_le_one (sq_pos_of_pos hNpos)]; linarith
      have hscale2 : 2 * ((1 / (N : ℝ) ^ 2) * ∑ q ∈ Q, Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ))) =
          (2 / (N : ℝ) ^ 2) * ∑ q ∈ Q, Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ)) := by ring
      nlinarith
    set U := (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
    have hQ_sub : Q ⊆ U := fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by have := (Finset.mem_filter.mp hq).2; omega)⟩
    have hU_diff : (∑ q ∈ Q, Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ))) ≤
        (∑ p ∈ U, Real.log (((b p.2 - b p.1 : ℤ) : ℝ) / (N : ℝ))) + (K : ℝ) * (N : ℝ) * Real.log (N : ℝ) := by
      have hsplitU := Finset.sum_sdiff hQ_sub (f := fun p : Fin N × Fin N => Real.log (((b p.2 - b p.1 : ℤ) : ℝ) / (N : ℝ)))
      have hnear_sub : U \ Q ⊆ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2 ∧ p.2.1 < p.1.1 + K + 1) := fun p hp => by
        rw [Finset.mem_sdiff] at hp; have h1 := (Finset.mem_filter.mp hp.1).2
        have h2 : ¬ (p.1.1 + K + 1 ≤ p.2.1) := fun h => hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by omega⟩
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hc : ((U \ Q).card : ℝ) ≤ (K : ℝ) * (N : ℝ) := by
        exact_mod_cast (Finset.card_le_card hnear_sub).trans (sum_near_upper_card_le N K)
      have hnear_lb : -(((U \ Q).card : ℝ) * Real.log (N : ℝ)) ≤ ∑ p ∈ U \ Q, Real.log (((b p.2 - b p.1 : ℤ) : ℝ) / (N : ℝ)) := by
        rw [show -(((U \ Q).card : ℝ) * Real.log (N : ℝ)) = ∑ _p ∈ U \ Q, (-Real.log (N : ℝ)) by rw [Finset.sum_const, nsmul_eq_mul]; ring]
        exact Finset.sum_le_sum fun p hp => by
          have hstep : b p.1 + 1 ≤ b p.2 := Int.add_one_le_iff.mpr (hb_mono (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
          have hb1 : (1 : ℝ) ≤ ((b p.2 - b p.1 : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ b p.2 - b p.1 by omega)
          rw [Real.log_div (by linarith) hNpos.ne']; linarith [Real.log_nonneg hb1]
      nlinarith
    have hU_eq_h : ∑ p ∈ U, Real.log (((b p.2 - b p.1 : ℤ) : ℝ) / (N : ℝ)) =
        ∑ i : Fin N, ∑ j : Fin N, if i < j then Real.log (((hfun i - hfun j : ℤ) : ℝ) / (N : ℝ)) else 0 := by
      have hrhs : (∑ i : Fin N, ∑ j : Fin N, if i < j then Real.log (((hfun i - hfun j : ℤ) : ℝ) / (N : ℝ)) else 0) =
          ∑ q ∈ U, Real.log (((hfun q.1 - hfun q.2 : ℤ) : ℝ) / (N : ℝ)) := by
        rw [← Fintype.sum_prod_type', Finset.sum_filter]
      rw [hrhs]
      refine Finset.sum_bij (fun p _ => (rev p.2, rev p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (rev.injective (congrArg Prod.snd h)) (rev.injective (congrArg Prod.fst h)))
        (fun q hq => ⟨(rev q.2, rev q.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [rev] using Fin.rev_lt_rev.mpr (Finset.mem_filter.mp hq).2⟩,
          Prod.ext (by simp [rev]) (by simp [rev])⟩)
        (fun p _ => by simp [hfun, rev])
    have hsum_all : dkLogEnergy ρ = (∑ p ∈ P1, I p.1 p.2) + (∑ p ∈ P2, I p.1 p.2) + ∑ p ∈ PB, I p.1 p.2 := by
      rw [hlog_split, ← Fintype.sum_prod_type', ← hcov, Finset.sum_union hdisjB, Finset.sum_union hdisj12]
    have hmul_U : (2 / (N : ℝ) ^ 2) * (∑ q ∈ Q, Real.log (((b q.2 - b q.1 : ℤ) : ℝ) / (N : ℝ))) ≤
        (2 / (N : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N,
          if i < j then Real.log (((hfun i - hfun j : ℤ) : ℝ) / (N : ℝ)) else 0) +
        2 * (K : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hU_diff (by positivity : (0 : ℝ) ≤ 2 / (N : ℝ) ^ 2)
      rw [hU_eq_h, mul_add] at h1
      have hKN : (2 / (N : ℝ) ^ 2) * ((K : ℝ) * (N : ℝ) * Real.log (N : ℝ)) =
          2 * (K : ℝ) * Real.log (N : ℝ) / (N : ℝ) := by field_simp [hNpos.ne']
      rwa [hKN] at h1
    have hC2_le : (2 * (K : ℝ) + 2) * Real.log (2 * R) / (N : ℝ) + 2 * (K : ℝ) * Real.log (N : ℝ) / (N : ℝ) ≤
        C₂ * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hNpos.le
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hprod_nn : 0 ≤ (2 * (K : ℝ) + 2) * Real.log (2 * R) * Real.log (N : ℝ) := by positivity
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      dsimp only [C₂]; linarith only [hprod_nn, hK0]
    linarith only [hsum_all, hsum_P1, hsum_P2, hsum_PB, hQ_split, hmul_U, hC2_le]

end
end EverythingIsALie.Bridge.YangMills2D
