/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletSDUV

/-!
# Uniform Dirichlet-Sine Convergence and Projected `L²` Wick Limits

Proves uniform `O(1 / K)` convergence of Dirichlet-sine partial sums for smooth compactly
supported test functions `g : TestFnR2` supported in `R < L / 2`, and deduces `L²` convergence
of projected smeared Dirichlet Wick powers with arbitrary `L²([0, 1]²)` weights (including the
unbounded Half-Dirichlet Wick shift `dirWickShiftUnit (L * m)`):

1. `tendsto_dirPartialSum_uniform`: `|dirPartialSum K u x - u x| ≤ C / K` uniformly on `[0, 1]²`.
2. `tendsto_dirWick_mul_partialSum_L2`: `dirWick mL K d (v * dirPartialSum K u) → dirWickLimitRep (v * u)` in `L²`.
3. `tendsto_integral_mul_dirPartialSum`: `∫ v * dirPartialSum K u → ∫ v * u` for every `v ∈ L¹([0, 1]²)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma sum_inv_sq_le_two (K : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℕ) K, ((n : ℝ) ^ 2)⁻¹ ≤ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    cases K with
    | zero => norm_num
    | succ K =>
      have htel : ∀ M : ℕ, ∑ n ∈ Finset.Icc 2 (M + 2), (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) = 1 - ((M + 2 : ℕ) : ℝ)⁻¹ := fun M => by
        induction M with
        | zero => norm_num
        | succ M ihm =>
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 3), ihm]
          have : ((M + 3 - 1 : ℕ) : ℝ) = ((M + 2 : ℕ) : ℝ) := by norm_cast
          rw [this]; ring
      have hIcc : Finset.Icc 1 (K + 2) = insert 1 (Finset.Icc 2 (K + 2)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit : ∑ n ∈ Finset.Icc 1 (K + 2), ((n : ℝ) ^ 2)⁻¹ =
          1 + ∑ n ∈ Finset.Icc 2 (K + 2), ((n : ℝ) ^ 2)⁻¹ := by
        rw [hIcc, Finset.sum_insert (by simp)]; norm_num
      rw [hsplit]
      have hle : ∑ n ∈ Finset.Icc 2 (K + 2), ((n : ℝ) ^ 2)⁻¹ ≤
          ∑ n ∈ Finset.Icc 2 (K + 2), (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hpos1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
        have hpos2 : (0 : ℝ) < (n : ℝ) := by positivity
        have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = n - 1 + 1)
          linarith
        rw [inv_sub_inv hpos1.ne' hpos2.ne', hsub, one_div]
        exact inv_anti₀ (mul_pos hpos1 hpos2) (by
          have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
          nlinarith)
      linarith [htel K, inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (K + 2))]

private lemma sum_inv_sq_tail_le {K₁ K₂ : ℕ} (hK₁ : 1 ≤ K₁) :
    ∑ n ∈ Finset.Icc (K₁ + 1) K₂, ((n : ℝ) ^ 2)⁻¹ ≤ (K₁ : ℝ)⁻¹ := by
  rcases lt_or_ge K₂ (K₁ + 1) with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega)]; simp [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) K₁)]
  · have htel : ∀ m : ℕ, ∑ n ∈ Finset.Icc (K₁ + 1) (K₁ + 1 + m), (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) =
        (K₁ : ℝ)⁻¹ - ((K₁ + 1 + m : ℕ) : ℝ)⁻¹ := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show K₁ + 1 + (m + 1) = K₁ + 1 + m + 1 by omega, Finset.sum_Icc_succ_top (by omega), ihm]
        have : ((K₁ + 1 + m + 1 - 1 : ℕ) : ℝ) = ((K₁ + 1 + m : ℕ) : ℝ) := by norm_cast
        rw [this]; ring
    have hcomp : ∑ n ∈ Finset.Icc (K₁ + 1) K₂, ((n : ℝ) ^ 2)⁻¹ ≤
        ∑ n ∈ Finset.Icc (K₁ + 1) K₂, (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hpos1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hpos2 : (0 : ℝ) < (n : ℝ) := by positivity
      have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = n - 1 + 1)
        linarith
      rw [inv_sub_inv hpos1.ne' hpos2.ne', hsub, one_div]
      exact inv_anti₀ (mul_pos hpos1 hpos2) (by
        have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
        nlinarith)
    have hK2 : K₂ = K₁ + 1 + (K₂ - (K₁ + 1)) := by omega
    rw [hK2] at hcomp ⊢
    linarith [htel (K₂ - (K₁ + 1)), inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (K₁ + 1 + (K₂ - (K₁ + 1))))]

/-- **Uniform `O(1 / K)` convergence of Dirichlet-sine partial sums** for every smooth `g : TestFnR2`
supported in `R < L / 2`. -/
theorem tendsto_dirPartialSum_uniform {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ x ∈ unitSquare,
      |dirPartialSum K (dirPullback 0 (0, 0) L g) x - dirPullback 0 (0, 0) L g x| ≤ C / (K : ℝ) := by
  let u := dirPullback 0 (0, 0) L g
  let g1 := g.massiveLap 1
  let g2 := g1.massiveLap 1
  have hg1 : g1.SupportedIn R := TestFnR2.massiveLap_supportedIn 1 hg
  let M₂ : ℝ := 2 * g2.supNorm
  have hM₂ : 0 ≤ M₂ := mul_nonneg (by norm_num) g2.supNorm_nonneg
  have hcoeff_bd : ∀ k : ℤ × ℤ, 1 ≤ k.1 → 1 ≤ k.2 →
      |dirCoeff u k| ≤ (L ^ 4 * M₂ / (4 * Real.pi ^ 4)) * (((k.1.toNat : ℝ) ^ 2)⁻¹ * ((k.2.toNat : ℝ) ^ 2)⁻¹) := fun k hk1 hk2 => by
    have h1 := dirCoeff_dirPullback_massiveLap hL R hLR 1 g hg k
    have h2 := dirCoeff_dirPullback_massiveLap hL R hLR 1 g1 hg1 k
    have heig_pos : 0 < dirEig (L * 1) (k.1.toNat, k.2.toNat) := by
      unfold dirEig neuEig; positivity
    have heig_ge : 2 * Real.pi ^ 2 * ((k.1.toNat : ℝ) * (k.2.toNat : ℝ)) ≤ dirEig (L * 1) (k.1.toNat, k.2.toNat) := by
      unfold dirEig neuEig
      have hsq : 0 ≤ ((k.1.toNat : ℝ) - (k.2.toNat : ℝ)) ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg Real.pi, sq_nonneg (L * 1)]
    have heig2_ge : 4 * Real.pi ^ 4 * ((k.1.toNat : ℝ) ^ 2 * (k.2.toNat : ℝ) ^ 2) ≤
        (dirEig (L * 1) (k.1.toNat, k.2.toNat)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) heig_ge 2
      linarith
    have hmul : (dirEig (L * 1) (k.1.toNat, k.2.toNat)) ^ 2 * dirCoeff u k =
        L ^ 4 * dirCoeff (dirPullback 0 (0, 0) L g2) k := by
      calc (dirEig (L * 1) (k.1.toNat, k.2.toNat)) ^ 2 * dirCoeff u k
          = dirEig (L * 1) (k.1.toNat, k.2.toNat) * (dirEig (L * 1) (k.1.toNat, k.2.toNat) * dirCoeff u k) := by ring
        _ = dirEig (L * 1) (k.1.toNat, k.2.toNat) * (L ^ 2 * dirCoeff (dirPullback 0 (0, 0) L g1) k) := by rw [← h1]
        _ = L ^ 2 * (dirEig (L * 1) (k.1.toNat, k.2.toNat) * dirCoeff (dirPullback 0 (0, 0) L g1) k) := by ring
        _ = L ^ 2 * (L ^ 2 * dirCoeff (dirPullback 0 (0, 0) L g2) k) := by rw [← h2]
        _ = _ := by ring
    have hg2_bd : |dirCoeff (dirPullback 0 (0, 0) L g2) k| ≤ M₂ := by
      unfold dirCoeff
      refine (abs_integral_le_integral_abs).trans ?_
      have hi : IntegrableOn (fun y => |dirPullback 0 (0, 0) L g2 y * sin2D (k.1.toNat, k.2.toNat) y|) unitSquare volume :=
        ((continuous_dirPullback 0 (0, 0) L g2).mul (continuous_sin2D _)).abs.continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hc : IntegrableOn (fun _ : ℝ × ℝ => M₂) unitSquare volume :=
        integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
      refine (setIntegral_mono_on hi hc measurableSet_unitSquare fun y _ => ?_).trans_eq (by simp [Measure.real_def])
      rw [abs_mul]; exact (mul_le_mul (g2.abs_le_supNorm _) (abs_sin2D_le _ y) (abs_nonneg _) g2.supNorm_nonneg).trans_eq (by dsimp only [M₂]; ring)
    have hkn1 : (0 : ℝ) < (k.1.toNat : ℝ) := by exact_mod_cast (by omega : 0 < k.1.toNat)
    have hkn2 : (0 : ℝ) < (k.2.toNat : ℝ) := by exact_mod_cast (by omega : 0 < k.2.toNat)
    have hden_pos : 0 < 4 * Real.pi ^ 4 * ((k.1.toNat : ℝ) ^ 2 * (k.2.toNat : ℝ) ^ 2) := by positivity
    have hdiv : |dirCoeff u k| = L ^ 4 * |dirCoeff (dirPullback 0 (0, 0) L g2) k| / (dirEig (L * 1) (k.1.toNat, k.2.toNat)) ^ 2 := by
      have hab := congrArg abs hmul
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos heig_pos), abs_of_pos (pow_pos hL 4)] at hab
      exact eq_div_of_mul_eq (sq_pos_of_pos heig_pos).ne' (by linarith)
    rw [hdiv]
    calc L ^ 4 * |dirCoeff (dirPullback 0 (0, 0) L g2) k| / (dirEig (L * 1) (k.1.toNat, k.2.toNat)) ^ 2
        ≤ L ^ 4 * M₂ / (4 * Real.pi ^ 4 * ((k.1.toNat : ℝ) ^ 2 * (k.2.toNat : ℝ) ^ 2)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hg2_bd (by positivity)) hden_pos heig2_ge
      _ = _ := by field_simp [Real.pi_pos.ne', hkn1.ne', hkn2.ne']
  let C₀ : ℝ := 2 * (L ^ 4 * M₂ / (4 * Real.pi ^ 4))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hcauchy : ∀ {K₁ K₂ : ℕ}, 1 ≤ K₁ → K₁ ≤ K₂ → ∀ x : ℝ × ℝ,
      |dirPartialSum K₂ u x - dirPartialSum K₁ u x| ≤ (4 * C₀) / (K₁ : ℝ) := fun {K₁ K₂} hK₁ hK x => by
    unfold dirPartialSum
    rw [← Finset.sum_sdiff (posBox2D_mono hK), add_sub_cancel_right]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∑ k ∈ posBox2D K₂ \ posBox2D K₁, |dirCoeff u k * sin2D (k.1.toNat, k.2.toNat) x| ≤
        C₀ * ∑ k ∈ posBox2D K₂ \ posBox2D K₁, (((k.1.toNat : ℝ) ^ 2)⁻¹ * ((k.2.toNat : ℝ) ^ 2)⁻¹) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
      have hk2 : k ∈ posBox2D K₂ := (Finset.mem_sdiff.mp hk).1
      have hge : 1 ≤ k.1 ∧ 1 ≤ k.2 := by simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk2; omega
      rw [abs_mul]
      calc |dirCoeff u k| * |sin2D (k.1.toNat, k.2.toNat) x|
          ≤ ((L ^ 4 * M₂ / (4 * Real.pi ^ 4)) * (((k.1.toNat : ℝ) ^ 2)⁻¹ * ((k.2.toNat : ℝ) ^ 2)⁻¹)) * 2 :=
            mul_le_mul (hcoeff_bd k hge.1 hge.2) (abs_sin2D_le _ x) (abs_nonneg _) (by positivity)
        _ = _ := by dsimp only [C₀]; ring
    let S₁ := Finset.Icc ((K₁ : ℤ) + 1) K₂ ×ˢ Finset.Icc (1 : ℤ) K₂
    let S₂ := Finset.Icc (1 : ℤ) K₂ ×ˢ Finset.Icc ((K₁ : ℤ) + 1) K₂
    have hsplit_set : posBox2D K₂ \ posBox2D K₁ ⊆ S₁ ∪ S₂ := fun k hk => by
      simp only [S₁, S₂, Finset.mem_sdiff, posBox2D, Finset.mem_product, Finset.mem_Icc, Finset.mem_union] at hk ⊢
      omega
    have hsum_box : ∀ A₁ B₁ A₂ B₂ : ℕ, 1 ≤ A₁ → 1 ≤ A₂ →
        ∑ k ∈ Finset.Icc (A₁ : ℤ) B₁ ×ˢ Finset.Icc (A₂ : ℤ) B₂,
          (((k.1.toNat : ℝ) ^ 2)⁻¹ * ((k.2.toNat : ℝ) ^ 2)⁻¹) =
        (∑ n₁ ∈ Finset.Icc A₁ B₁, ((n₁ : ℝ) ^ 2)⁻¹) * (∑ n₂ ∈ Finset.Icc A₂ B₂, ((n₂ : ℝ) ^ 2)⁻¹) := fun A₁ B₁ A₂ B₂ hA₁ hA₂ => by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_nbij (fun a : ℤ => a.toNat) (fun a ha => ?_) (fun a₁ ha₁ a₂ ha₂ h => ?_)
        (fun n hn => ⟨(n : ℤ), ?_, Int.toNat_natCast n⟩) fun a _ => ?_
      · simp only [Finset.mem_Icc] at ha ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂; dsimp only at h; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega
      · rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun b : ℤ => b.toNat) (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ h => ?_)
          (fun m hm => ⟨(m : ℤ), ?_, Int.toNat_natCast m⟩) fun _ _ => rfl
        · simp only [Finset.mem_Icc] at hb ⊢; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂; dsimp only at h; omega
        · simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
    have hsum_tail : ∑ k ∈ posBox2D K₂ \ posBox2D K₁, (((k.1.toNat : ℝ) ^ 2)⁻¹ * ((k.2.toNat : ℝ) ^ 2)⁻¹) ≤
        4 * (K₁ : ℝ)⁻¹ := by
      let tf : ℤ × ℤ → ℝ := fun k => ((k.1.toNat : ℝ) ^ 2)⁻¹ * ((k.2.toNat : ℝ) ^ 2)⁻¹
      have h1 : ∑ k ∈ posBox2D K₂ \ posBox2D K₁, tf k ≤ ∑ k ∈ S₁ ∪ S₂, tf k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit_set fun _ _ _ => by dsimp only [tf]; positivity
      have h2 : ∑ k ∈ S₁ ∪ S₂, tf k ≤ (∑ k ∈ S₁, tf k) + (∑ k ∈ S₂, tf k) := by
        have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := tf)
        have hinter_nn : 0 ≤ ∑ k ∈ S₁ ∩ S₂, tf k := Finset.sum_nonneg fun _ _ => by dsimp only [tf]; positivity
        linarith
      have hs1 := hsum_box (K₁ + 1) K₂ 1 K₂ (by omega) le_rfl
      have hs2 := hsum_box 1 K₂ (K₁ + 1) K₂ le_rfl (by omega)
      simp only [Nat.cast_add, Nat.cast_one] at hs1 hs2
      have hS1_eq : ∑ k ∈ S₁, tf k = (∑ n₁ ∈ Finset.Icc (K₁ + 1) K₂, ((n₁ : ℝ) ^ 2)⁻¹) *
          (∑ n₂ ∈ Finset.Icc 1 K₂, ((n₂ : ℝ) ^ 2)⁻¹) := hs1
      have hS2_eq : ∑ k ∈ S₂, tf k = (∑ n₁ ∈ Finset.Icc 1 K₂, ((n₁ : ℝ) ^ 2)⁻¹) *
          (∑ n₂ ∈ Finset.Icc (K₁ + 1) K₂, ((n₂ : ℝ) ^ 2)⁻¹) := hs2
      have ha := sum_inv_sq_tail_le (K₂ := K₂) hK₁
      have hb := sum_inv_sq_le_two K₂
      have hnn : 0 ≤ ∑ n ∈ Finset.Icc (K₁ + 1) K₂, ((n : ℝ) ^ 2)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
      have hnn2 : 0 ≤ ∑ n ∈ Finset.Icc 1 K₂, ((n : ℝ) ^ 2)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
      change ∑ k ∈ posBox2D K₂ \ posBox2D K₁, tf k ≤ 4 * (K₁ : ℝ)⁻¹
      nlinarith
    exact hterm.trans ((mul_le_mul_of_nonneg_left hsum_tail hC₀).trans_eq (by ring))
  have hconv : ∀ x : ℝ × ℝ, ∃ y : ℝ, Tendsto (fun K => dirPartialSum K u x) atTop (nhds y) := fun x => by
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * C₀ / ε)
    refine ⟨max N₀ 1, fun a ha b hb => ?_⟩
    rw [Real.dist_eq]
    have hpair : ∀ {p q : ℕ}, max N₀ 1 ≤ p → p ≤ q → |dirPartialSum q u x - dirPartialSum p u x| < ε := fun {p q} hp hpq => by
      have hp1 : 1 ≤ p := le_trans (le_max_right _ _) hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
      have h1 : 4 * C₀ / ε < (p : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hp)
      have h2 := (div_lt_iff₀ hε).mp h1
      exact (hcauchy hp1 hpq x).trans_lt ((div_lt_iff₀ hp_pos).mpr (by linarith))
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm]; exact hpair ha hab
    · exact hpair hb hba
  let w : ℝ × ℝ → ℝ := fun x => Classical.choose (hconv x)
  have hw_lim : ∀ x, Tendsto (fun K => dirPartialSum K u x) atTop (nhds (w x)) := fun x => Classical.choose_spec (hconv x)
  have hw_unif : ∀ K : ℕ, 1 ≤ K → ∀ x : ℝ × ℝ, |dirPartialSum K u x - w x| ≤ (4 * C₀) / (K : ℝ) := fun K hK x => by
    rw [abs_sub_comm]
    have h1 : Tendsto (fun M => |dirPartialSum M u x - dirPartialSum K u x|) atTop (nhds |w x - dirPartialSum K u x|) :=
      ((hw_lim x).sub tendsto_const_nhds).abs
    exact le_of_tendsto h1 (eventually_atTop.mpr ⟨K, fun M hM => hcauchy hK hM x⟩)
  have hw_cont : Continuous w := by
    refine Metric.continuous_iff.mpr fun x ε hε => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (12 * C₀ / ε)
    let K' := max K 1
    have hK'1 : 1 ≤ K' := le_max_right _ _
    have hK'_bd : (4 * C₀) / (K' : ℝ) < ε / 3 := by
      have hK'_pos : (0 : ℝ) < (K' : ℝ) := by positivity
      have h1 : 12 * C₀ / ε < (K' : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast le_max_left K 1)
      have h2 := (div_lt_iff₀ hε).mp h1
      rw [div_lt_div_iff₀ hK'_pos (by norm_num : (0 : ℝ) < 3)]; linarith
    have hP_cont : Continuous (dirPartialSum K' u) :=
      continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)
    obtain ⟨δ, hδ, hPδ⟩ := Metric.continuous_iff.mp hP_cont x (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h3 := hPδ y hy
    rw [Real.dist_eq] at h3 ⊢
    have h1 := hw_unif K' hK'1 y; have h2 := hw_unif K' hK'1 x
    have htri : |w y - w x| ≤ |dirPartialSum K' u y - w y| + |dirPartialSum K' u y - dirPartialSum K' u x| +
        |dirPartialSum K' u x - w x| := by
      have ha1 := abs_add_le (w y - dirPartialSum K' u y) ((dirPartialSum K' u y - dirPartialSum K' u x) + (dirPartialSum K' u x - w x))
      have ha2 := abs_add_le (dirPartialSum K' u y - dirPartialSum K' u x) (dirPartialSum K' u x - w x)
      rw [show (w y - dirPartialSum K' u y) + ((dirPartialSum K' u y - dirPartialSum K' u x) + (dirPartialSum K' u x - w x)) =
        w y - w x by ring, abs_sub_comm (w y) (dirPartialSum K' u y)] at ha1
      linarith
    linarith
  have hL2_zero : ∫ x in unitSquare, (w x - u x) ^ 2 = 0 := by
    have hL2_u := tendsto_dirPartialSum_L2 hL R hLR g hg
    have hle : ∀ K : ℕ, 1 ≤ K → ∫ x in unitSquare, (w x - u x) ^ 2 ≤
        2 * ((4 * C₀) / (K : ℝ)) ^ 2 + 2 * ∫ x in unitSquare, (dirPartialSum K u x - u x) ^ 2 := fun K hK => by
      have hi_wu : IntegrableOn (fun x => (w x - u x) ^ 2) unitSquare volume :=
        ((hw_cont.sub (continuous_dirPullback 0 (0, 0) L g)).pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hi_Pu : IntegrableOn (fun x => (dirPartialSum K u x - u x) ^ 2) unitSquare volume :=
        (((continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)).sub
          (continuous_dirPullback 0 (0, 0) L g)).pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hi_c : IntegrableOn (fun _ : ℝ × ℝ => 2 * ((4 * C₀) / (K : ℝ)) ^ 2) unitSquare volume :=
        integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
      refine (setIntegral_mono_on hi_wu (hi_c.add (hi_Pu.const_mul 2)) measurableSet_unitSquare fun x _ => ?_).trans_eq ?_
      · dsimp only [Pi.add_apply]
        have h1 : (w x - dirPartialSum K u x) ^ 2 ≤ ((4 * C₀) / (K : ℝ)) ^ 2 := by
          rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) (hw_unif K hK x) 2
        nlinarith [sq_nonneg ((w x - dirPartialSum K u x) - (dirPartialSum K u x - u x))]
      · dsimp only [Pi.add_apply]; rw [integral_add hi_c (hi_Pu.const_mul 2), integral_const_mul]; simp [Measure.real_def, integral_const_mul]
    have hrhs_lim : Tendsto (fun K : ℕ => 2 * ((4 * C₀) / (K : ℝ)) ^ 2 + 2 * ∫ x in unitSquare, (dirPartialSum K u x - u x) ^ 2)
        atTop (nhds 0) := by
      have hinv : Tendsto (fun K : ℕ => (4 * C₀) / (K : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ((hinv.pow 2).const_mul 2).add (hL2_u.const_mul 2)
    have hle0 : ∫ x in unitSquare, (w x - u x) ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_lim (eventually_atTop.mpr ⟨1, hle⟩)
    exact le_antisymm hle0 (integral_nonneg fun _ => sq_nonneg _)
  have hw_eq : ∀ x ∈ unitSquare, w x = u x := fun x hx => by
    by_contra hne
    have hpos : 0 < (w x - u x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hcont_sq : Continuous (fun y => (w y - u y) ^ 2) := (hw_cont.sub (continuous_dirPullback 0 (0, 0) L g)).pow 2
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont_sq x ((w x - u x) ^ 2 / 2) (by positivity)
    let r := min (δ / 2) (1 / 2)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    let a₁ := if x.1 ≤ 1 / 2 then x.1 else x.1 - r
    let a₂ := if x.2 ≤ 1 / 2 then x.2 else x.2 - r
    let box := Set.Icc a₁ (a₁ + r) ×ˢ Set.Icc a₂ (a₂ + r)
    have hsub_sq : box ⊆ unitSquare := fun y hy => by
      simp only [box, unitSquare, Set.mem_prod, Set.mem_Icc] at hy hx ⊢
      dsimp only [a₁, a₂] at hy
      have hr12 : r ≤ 1 / 2 := min_le_right _ _
      split_ifs at hy <;> constructor <;> constructor <;> linarith
    have hsub_ball : ∀ y ∈ box, (w x - u x) ^ 2 / 2 ≤ (w y - u y) ^ 2 := fun y hy => by
      have hd : dist y x < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        simp only [box, Set.mem_prod, Set.mem_Icc] at hy
        dsimp only [a₁, a₂] at hy
        have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        constructor
        · rw [Real.dist_eq]; split_ifs at hy <;> rw [abs_lt] <;> constructor <;> linarith
        · rw [Real.dist_eq]; split_ifs at hy <;> rw [abs_lt] <;> constructor <;> linarith
      have hb := hball y hd; rw [Real.dist_eq] at hb; linarith [(abs_le.mp hb.le).1]
    have hvol_box : volume box = ENNReal.ofReal (r ^ 2) := by
      simp only [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, add_sub_cancel_left]
      rw [← ENNReal.ofReal_mul hr.le, sq]
    have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
    have hi_wu : IntegrableOn (fun y => (w y - u y) ^ 2) unitSquare volume :=
      hcont_sq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hpos_int : (w x - u x) ^ 2 / 2 * r ^ 2 ≤ ∫ y in unitSquare, (w y - u y) ^ 2 := by
      calc (w x - u x) ^ 2 / 2 * r ^ 2
          = ∫ _ in box, (w x - u x) ^ 2 / 2 := by
            rw [setIntegral_const, Measure.real_def, hvol_box, ENNReal.toReal_ofReal (sq_nonneg r), smul_eq_mul]; ring
        _ ≤ ∫ y in box, (w y - u y) ^ 2 :=
            setIntegral_mono_on (integrableOn_const (by rw [hvol_box]; exact ENNReal.ofReal_ne_top))
              (hi_wu.mono_set hsub_sq) hbox_meas hsub_ball
        _ ≤ ∫ y in unitSquare, (w y - u y) ^ 2 :=
            setIntegral_mono_set hi_wu (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub_sq)
    nlinarith [sq_pos_of_pos hr]
  refine ⟨4 * C₀, by positivity, fun K hK x hx => ?_⟩
  change |dirPartialSum K u x - u x| ≤ (4 * C₀) / (K : ℝ)
  rw [← hw_eq x hx]; exact hw_unif K hK x

/-- **Projected `L²` Wick limit (`d ≥ 1`, any `v ∈ L²([0, 1]²)`):**
`dirWick mL K d (v * dirPartialSum K u) → dirWickLimitRep mL hmL hd (v * u)` in `L²(gffMeasure (2 * mL))`. -/
theorem tendsto_dirWick_mul_partialSum_L2 {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {v : ℝ × ℝ → ℝ} (hv_m : Measurable v) (hv_int : IntegrableOn v unitSquare volume)
    (hv_sq : IntegrableOn (fun x => (v x) ^ 2) unitSquare volume)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let mL := L * m
    let hmL : 0 < mL := mul_pos hL hm
    let u := dirPullback 0 (0, 0) L g
    let hvu_m : Measurable (fun x => v x * u x) := hv_m.mul (measurable_dirPullback 0 (0, 0) L g)
    let hvu_int : IntegrableOn (fun x => v x * u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (continuous_dirPullback 0 (0, 0) L g) hv_int).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    let hvu_sq : IntegrableOn (fun x => (v x * u x) ^ 2) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := fun x => (u x) ^ 2) ((continuous_dirPullback 0 (0, 0) L g).pow 2) hv_sq).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    Tendsto (fun K => ∫ ω, (dirWick mL K d (fun x => v x * dirPartialSum K u x) ω -
        dirWickLimitRep mL hmL hd hvu_m hvu_int hvu_sq ω) ^ 2 ∂gffMeasure (2 * mL) (by positivity))
      atTop (nhds 0) := by
  intro mL hmL u hvu_m hvu_int hvu_sq
  have h2mL : 0 < 2 * mL := by positivity
  let μ := gffMeasure (2 * mL) h2mL
  obtain ⟨C, hC, hunif⟩ := tendsto_dirPartialSum_uniform hL R hLR g hg
  have hW_lim := (tendsto_dirWick_pow2q mL hmL hd 1 le_rfl hvu_m hvu_int hvu_sq
    (measurable_dirWickLimitRep mL hmL hd hvu_m hvu_int hvu_sq)
    (dirWickLimitRep_ae_eq mL hmL hd hvu_m hvu_int hvu_sq)).2
  let W₀ := dirWickLimitRep mL hmL hd hvu_m hvu_int hvu_sq
  have hbd : ∀ K : ℕ, 1 ≤ K → ∫ ω, (dirWick mL K d (fun x => v x * dirPartialSum K u x) ω - W₀ ω) ^ 2 ∂μ ≤
      2 * ((4 : ℝ) ^ d * wickConvConst (2 * mL) d * ((C / (K : ℝ)) ^ 2 * ∫ x in unitSquare, (v x) ^ 2)) +
      2 * ∫ ω, (dirWick mL K d (fun x => v x * u x) ω - W₀ ω) ^ 2 ∂μ := fun K hK => by
    let δu : ℝ × ℝ → ℝ := fun x => dirPartialSum K u x - u x
    have hδu_c : Continuous δu := (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)).sub
      (continuous_dirPullback 0 (0, 0) L g)
    have hvP_int : IntegrableOn (fun x => v x * dirPartialSum K u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := dirPartialSum K u)
        (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)) hv_int).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    have hvδ_int : IntegrableOn (fun x => v x * δu x) unitSquare volume :=
      (integrableOn_cont_mul_L1 hδu_c hv_int).congr_fun (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    have hvδ_sq : IntegrableOn (fun x => (v x * δu x) ^ 2) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := fun x => (δu x) ^ 2) (hδu_c.pow 2) hv_sq).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    have hlin : ∀ ω, dirWick mL K d (fun x => v x * dirPartialSum K u x) ω - dirWick mL K d (fun x => v x * u x) ω =
        dirWick mL K d (fun x => v x * δu x) ω := fun ω => by
      have hwc : Continuous (fun x => wickPoly d (dirVar mL K x) (phiDir K ω x)) := by
        have hphi_c : Continuous (phiDir K ω) :=
          continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
        have hW_c : ∀ r : ℕ, Continuous (fun q : ℝ × ℝ => wickPoly r q.1 q.2) := fun r => by
          induction r using Nat.strong_induction_on with
          | h r ih => match r with
            | 0 => exact continuous_const | 1 => exact continuous_snd
            | s + 2 => exact (continuous_snd.mul (ih (s + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih s (by omega)))
        exact (hW_c d).comp ((continuous_dirVar mL K).prodMk hphi_c)
      unfold dirWick
      rw [← integral_sub (integrableOn_cont_mul_L1 hwc hvP_int) (integrableOn_cont_mul_L1 hwc hvu_int)]
      refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => by dsimp only [δu]; ring
    have hi1 : Integrable (fun ω => (dirWick mL K d (fun x => v x * δu x) ω) ^ 2) μ :=
      (memLp_dirWick mL hmL K d hvδ_int 2 (by simp)).integrable_sq
    have hi2 : Integrable (fun ω => (dirWick mL K d (fun x => v x * u x) ω - W₀ ω) ^ 2) μ :=
      (gff_hypercontractivity_dirWick_sub_limit mL hmL K hd 1 le_rfl hvu_m hvu_int hvu_sq
        (measurable_dirWickLimitRep mL hmL hd hvu_m hvu_int hvu_sq)
        (dirWickLimitRep_ae_eq mL hmL hd hvu_m hvu_int hvu_sq)).1.congr (Eventually.of_forall fun ω => by dsimp only [W₀]; ring)
    have hi1' := hi1.const_mul 2
    have hi2' := hi2.const_mul 2
    have hlhs : Integrable (fun ω => (dirWick mL K d (fun x => v x * dirPartialSum K u x) ω - W₀ ω) ^ 2) μ :=
      (hi1'.add hi2').mono'
        (((measurable_dirWick_posBox2D mL K d hvP_int).sub
          (measurable_dirWickLimitRep mL hmL hd hvu_m hvu_int hvu_sq)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          have hsplit : dirWick mL K d (fun x => v x * dirPartialSum K u x) ω - W₀ ω =
              dirWick mL K d (fun x => v x * δu x) ω + (dirWick mL K d (fun x => v x * u x) ω - W₀ ω) := by
            linarith [hlin ω]
          rw [hsplit]; nlinarith [sq_nonneg (dirWick mL K d (fun x => v x * δu x) ω - (dirWick mL K d (fun x => v x * u x) ω - W₀ ω))])
    have hmono := integral_mono hlhs (hi1'.add hi2') fun ω => by
      dsimp only [Pi.add_apply]
      have hsplit : dirWick mL K d (fun x => v x * dirPartialSum K u x) ω - W₀ ω =
          dirWick mL K d (fun x => v x * δu x) ω + (dirWick mL K d (fun x => v x * u x) ω - W₀ ω) := by
        linarith [hlin ω]
      rw [hsplit]; nlinarith [sq_nonneg (dirWick mL K d (fun x => v x * δu x) ω - (dirWick mL K d (fun x => v x * u x) ω - W₀ ω))]
    have hadd := integral_add hi1' hi2'
    simp only [Pi.add_apply, integral_const_mul] at hadd hmono
    have hL2_δ := integral_dirWick_sq_le mL hmL K hd (hv_m.mul hδu_c.measurable) hvδ_int hvδ_sq
    have hδ_int_le : ∫ x in unitSquare, (v x * δu x) ^ 2 ≤ (C / (K : ℝ)) ^ 2 * ∫ x in unitSquare, (v x) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hvδ_sq (hv_sq.const_mul _) measurableSet_unitSquare fun x hx => ?_
      rw [mul_pow, mul_comm ((v x) ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hunif K hK x hx) 2
    have h1_le : ∫ ω, (dirWick mL K d (fun x => v x * δu x) ω) ^ 2 ∂μ ≤
        (4 : ℝ) ^ d * wickConvConst (2 * mL) d * ((C / (K : ℝ)) ^ 2 * ∫ x in unitSquare, (v x) ^ 2) :=
      hL2_δ.trans (mul_le_mul_of_nonneg_left hδ_int_le
        (mul_nonneg (by positivity) (wickConvConst_nonneg (2 * mL) h2mL d)))
    linarith
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (eventually_atTop.mpr ⟨1, hbd⟩) ?_
  have hinv : Tendsto (fun K : ℕ => C / (K : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun K : ℕ => 2 * ((4 : ℝ) ^ d * wickConvConst (2 * mL) d * ((C / (K : ℝ)) ^ 2 * ∫ x in unitSquare, (v x) ^ 2)))
      atTop (nhds 0) := by
    simpa using (((hinv.pow 2).mul_const (∫ x in unitSquare, (v x) ^ 2)).const_mul ((4 : ℝ) ^ d * wickConvConst (2 * mL) d)).const_mul 2
  simpa [add_zero] using h1.add (hW_lim.const_mul 2)

/-- Convergence of `∫ v * dirPartialSum K u → ∫ v * u` for any `v ∈ L¹([0, 1]²)` and `g` supported in `R < L / 2`. -/
theorem tendsto_integral_mul_dirPartialSum {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {v : ℝ × ℝ → ℝ} (hv_int : IntegrableOn v unitSquare volume) (g : TestFnR2) (hg : g.SupportedIn R) :
    Tendsto (fun K => ∫ x in unitSquare, v x * dirPartialSum K (dirPullback 0 (0, 0) L g) x)
      atTop (nhds (∫ x in unitSquare, v x * dirPullback 0 (0, 0) L g x)) := by
  let u := dirPullback 0 (0, 0) L g
  obtain ⟨C, hC, hunif⟩ := tendsto_dirPartialSum_uniform hL R hLR g hg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun K : ℕ => (C / (K : ℝ)) * ∫ x in unitSquare, ‖v x‖)
    (Eventually.of_forall fun _ => norm_nonneg _) (eventually_atTop.mpr ⟨1, fun K hK => ?_⟩) ?_
  · have hvP : IntegrableOn (fun x => v x * dirPartialSum K u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (q := dirPartialSum K u)
        (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_sin2D _)) hv_int).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    have hvu : IntegrableOn (fun x => v x * u x) unitSquare volume :=
      (integrableOn_cont_mul_L1 (continuous_dirPullback 0 (0, 0) L g) hv_int).congr_fun
        (fun _ _ => by dsimp only; ring) measurableSet_unitSquare
    rw [Real.norm_eq_abs, ← integral_sub hvP hvu]
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hvP.sub hvu).abs (hv_int.norm.const_mul (C / (K : ℝ))) measurableSet_unitSquare fun x hx => ?_
    rw [show v x * dirPartialSum K u x - v x * u x = v x * (dirPartialSum K u x - u x) by ring,
      abs_mul, Real.norm_eq_abs, mul_comm (C / (K : ℝ))]
    exact mul_le_mul_of_nonneg_left (hunif K hK x hx) (abs_nonneg _)
  · have hinv : Tendsto (fun K : ℕ => C / (K : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [zero_mul] using hinv.mul_const (∫ x in unitSquare, ‖v x‖)

end

end SymmetryPhysics.QFT2D.Phi42D
