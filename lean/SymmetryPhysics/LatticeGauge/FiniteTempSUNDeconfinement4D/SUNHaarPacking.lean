/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNMatrixExp
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNGivensParam

/-!
# Haar-Ball Upper Bounds, `linkPartition` Decay, and Grassmannian Commutator Integral Bounds

Uses the skew-Hermitian traceless matrix exponential `suNExp` (`SUNMatrixExp.lean`) together with
disjoint left-translate packing and linear-shell integration on `CompactSU N` (`N ≥ 2`) to prove:

1. **Abstract Packing & Shell-Integral Tools (`haar_le_of_disjoint_translates`,
   `integral_exp_neg_sq_le_of_ball_bound`):** converts a disjoint left-translate packing into a
   Haar-measure upper bound, and converts a polynomial sublevel-set bound `μ({f < r}) ≤ C r^d` into
   `∫ exp(-γ f²) ≤ C' γ^{-d/2}`.
2. **All-`N` Haar-Ball Upper Bound & `linkPartition` Asymptotics (`suNHaar_ball_le`,
   `linkPartition_le`):** for all `N ≥ 2` and `β > 0`,
   `linkPartition N β ≤ Real.exp β * linkPartitionUpperConst N * β ^ (-((N * N - 1 : ℕ) : ℝ) / 2)`.
3. **All-`N` Grassmannian Commutator Integral Bound (`suN_commutator_integral_le`):**
   for all `N ≥ 2`, `W ∈ badRegion N (sectorRadius2 N)`, and `γ > 0`,
   `∫ V, Real.exp (-(γ / (2 * N)) * hsDistSq N (W * V) (V * W)) dV ≤ suNCommIntegralConst N * γ ^ (-((N - 1 : ℕ) : ℝ))`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUNTemporal
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Disjoint-Translate Packing and Linear-Shell Integral Bounds -/

/-- Disjoint left-translate packing on `CompactSU N`: if `(g i)⁻¹ • A` are pairwise disjoint,
then `(Fintype.card ι) * (suNHaarMeasure N A).toReal ≤ 1`. -/
lemma haar_le_of_disjoint_translates {N : ℕ} {ι : Type*} [Fintype ι]
    (A : Set (CompactSU N)) (hAm : MeasurableSet A) (g : ι → CompactSU N)
    (hDisj : ∀ a b : ι, a ≠ b → ∀ U : CompactSU N, (g a)⁻¹ * U ∈ A → (g b)⁻¹ * U ∈ A → False) :
    (Fintype.card ι : ℝ) * (suNHaarMeasure N A).toReal ≤ 1 := by
  let S : ι → Set (CompactSU N) := fun i => (fun U => (g i)⁻¹ * U) ⁻¹' A
  have hSm : ∀ i, MeasurableSet (S i) := fun i =>
    hAm.preimage (continuous_const.mul continuous_id).measurable
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun a b hab =>
    Set.disjoint_left.mpr fun U ha hb => hDisj a b hab U ha hb
  have hSeq : ∀ i, suNHaarMeasure N (S i) = suNHaarMeasure N A := fun i =>
    (measurePreserving_mul_left (suNHaarMeasure N) (g i)⁻¹).measure_preimage hAm.nullMeasurableSet
  have hle_enn : ((Fintype.card ι : ℕ) : ENNReal) * suNHaarMeasure N A ≤ 1 := by
    calc ((Fintype.card ι : ℕ) : ENNReal) * suNHaarMeasure N A
        = ∑ _i : ι, suNHaarMeasure N A := by simp
      _ = ∑ i : ι, suNHaarMeasure N (S i) := Finset.sum_congr rfl fun i _ => (hSeq i).symm
      _ = ∑' i : ι, suNHaarMeasure N (S i) := (tsum_fintype _).symm
      _ = suNHaarMeasure N (⋃ i : ι, S i) := (measure_iUnion hSdisj hSm).symm
      _ ≤ suNHaarMeasure N Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at htr

/-- Linear-shell Gaussian integral bound: if `f ≥ 0` is continuous and satisfies
`μ({ U | f U < r }).toReal ≤ C * r ^ d` for all `r > 0`, then for all `γ > 0`,
`∫ U, exp(-γ * (f U)²) ≤ C * (5 * 2^d * d!) * γ ^ (-(d : ℝ) / 2)`. -/
theorem integral_exp_neg_sq_le_of_ball_bound {N : ℕ} {f : CompactSU N → ℝ}
    (hfCont : Continuous f) (hfNN : ∀ U, 0 ≤ f U) {d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hBall : ∀ r : ℝ, 0 < r → (suNHaarMeasure N { U : CompactSU N | f U < r }).toReal ≤ C * r ^ d)
    {γ : ℝ} (hγ : 0 < γ) :
    ∫ U, Real.exp (-γ * (f U) ^ 2) ∂(suNHaarMeasure N) ≤
      C * (5 * (2 : ℝ) ^ d * (d.factorial : ℝ)) * γ ^ (-(d : ℝ) / 2) := by
  let r₀ : ℝ := γ ^ (-(1 / 2 : ℝ))
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hγ _
  have hr₀_sq : γ * r₀ ^ 2 = 1 := by
    dsimp only [r₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]
    norm_num; rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hγ.ne'
  have hr₀_pow : r₀ ^ d = γ ^ (-(d : ℝ) / 2) := by
    dsimp only [r₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ.le]; congr 1; ring
  let S : ℕ → Set (CompactSU N) := fun k =>
    { U : CompactSU N | (k : ℝ) * r₀ ≤ f U ∧ f U < ((k + 1 : ℕ) : ℝ) * r₀ }
  have hSm : ∀ k, MeasurableSet (S k) := fun k =>
    (isClosed_le continuous_const hfCont).measurableSet.inter (isOpen_lt hfCont continuous_const).measurableSet
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun a b hab => Set.disjoint_left.mpr fun U ha hb => by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h1 : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlt
      have h2 : ((a + 1 : ℕ) : ℝ) * r₀ ≤ (b : ℝ) * r₀ := mul_le_mul_of_nonneg_right h1 hr₀_pos.le
      linarith [ha.2, hb.1]
    · have h1 : ((b + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hgt
      have h2 : ((b + 1 : ℕ) : ℝ) * r₀ ≤ (a : ℝ) * r₀ := mul_le_mul_of_nonneg_right h1 hr₀_pos.le
      linarith [hb.2, ha.1]
  have hScov : (⋃ k : ℕ, S k) = Set.univ := by
    ext U; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Nat.floor (f U / r₀), ?_, ?_⟩
    · have h1 := Nat.floor_le (div_nonneg (hfNN U) hr₀_pos.le)
      exact (le_div_iff₀ hr₀_pos).mp h1
    · have h1 := Nat.lt_floor_add_one (f U / r₀)
      push_cast; exact (div_lt_iff₀ hr₀_pos).mp h1
  have hInt : Integrable (fun U => Real.exp (-γ * (f U) ^ 2)) (suNHaarMeasure N) :=
    Continuous.integrable_of_hasCompactSupport
      (Real.continuous_exp.comp (continuous_const.mul (hfCont.pow 2))) (HasCompactSupport.of_compactSpace _)
  have hShellBd : ∀ k : ℕ,
      ∫ U in S k, Real.exp (-γ * (f U) ^ 2) ∂(suNHaarMeasure N) ≤
        Real.exp (-((k : ℝ) ^ 2)) * (C * (((k + 1 : ℕ) : ℝ) * r₀) ^ d) := fun k => by
    have hpt : ∀ U ∈ S k, Real.exp (-γ * (f U) ^ 2) ≤ Real.exp (-((k : ℝ) ^ 2)) := fun U hU => by
      refine Real.exp_le_exp.mpr ?_
      have hsq : ((k : ℝ) * r₀) ^ 2 ≤ (f U) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) hr₀_pos.le) hU.1 2
      have hmul : γ * ((k : ℝ) * r₀) ^ 2 ≤ γ * (f U) ^ 2 := mul_le_mul_of_nonneg_left hsq hγ.le
      have hEq : γ * ((k : ℝ) * r₀) ^ 2 = (k : ℝ) ^ 2 := by
        calc γ * ((k : ℝ) * r₀) ^ 2 = (k : ℝ) ^ 2 * (γ * r₀ ^ 2) := by ring
          _ = (k : ℝ) ^ 2 := by rw [hr₀_sq, mul_one]
      linarith
    have hle1 : ∫ U in S k, Real.exp (-γ * (f U) ^ 2) ∂(suNHaarMeasure N) ≤
        ∫ _U in S k, Real.exp (-((k : ℝ) ^ 2)) ∂(suNHaarMeasure N) :=
      setIntegral_mono_on hInt.integrableOn (integrableOn_const (measure_ne_top _ _)) (hSm k) hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at hle1
    refine hle1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hsub : S k ⊆ { U : CompactSU N | f U < ((k + 1 : ℕ) : ℝ) * r₀ } := fun U hU => hU.2
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans
      (hBall (((k + 1 : ℕ) : ℝ) * r₀) (by positivity))
  -- Compare each shell `k` to a geometric series with ratio `exp(-1/2) ≤ 3/4`
  have hTermLe : ∀ k : ℕ,
      Real.exp (-((k : ℝ) ^ 2)) * (C * (((k + 1 : ℕ) : ℝ) * r₀) ^ d) ≤
        (C * ((2 : ℝ) ^ d * (d.factorial : ℝ)) * r₀ ^ d) *
          (if k = 0 then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ)) ^ (k - 1)) := fun k => by
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.cast_zero, zero_add, Nat.cast_one, one_mul, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, neg_zero, Real.exp_zero, ↓reduceIte, mul_one]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d * (d.factorial : ℝ) := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have hf : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
        nlinarith
      have hnn : 0 ≤ C * r₀ ^ d := mul_nonneg hC (pow_nonneg hr₀_pos.le d)
      nlinarith
    · rw [if_neg hk0, mul_pow]
      have hk1 : (1 : ℕ) ≤ k := Nat.pos_of_ne_zero hk0
      have hpow_fac : ((k + 1 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) / 2) := by
        have h1 := Real.pow_div_factorial_le_exp (((k + 1 : ℕ) : ℝ) / 2) (by positivity) d
        rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (d.factorial : ℝ))] at h1
        have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)] at h1
        linarith
      have hexp_comb : Real.exp (-((k : ℝ) ^ 2)) * Real.exp (((k + 1 : ℕ) : ℝ) / 2) ≤
          Real.exp (-(1 / 2 : ℝ)) ^ (k - 1) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hsub]; push_cast; nlinarith
      have hnn1 : 0 ≤ C * r₀ ^ d := mul_nonneg hC (pow_nonneg hr₀_pos.le d)
      calc Real.exp (-((k : ℝ) ^ 2)) * (C * (((k + 1 : ℕ) : ℝ) ^ d * r₀ ^ d))
          ≤ Real.exp (-((k : ℝ) ^ 2)) * (C * (((2 : ℝ) ^ d * (d.factorial : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) / 2)) * r₀ ^ d)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_fac (pow_nonneg hr₀_pos.le d)) hC)
              (Real.exp_pos _).le
        _ = (C * ((2 : ℝ) ^ d * (d.factorial : ℝ)) * r₀ ^ d) * (Real.exp (-((k : ℝ) ^ 2)) * Real.exp (((k + 1 : ℕ) : ℝ) / 2)) := by ring
        _ ≤ (C * ((2 : ℝ) ^ d * (d.factorial : ℝ)) * r₀ ^ d) * Real.exp (-(1 / 2 : ℝ)) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  have hGeomLt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hGeomSum : Summable (fun k : ℕ => if k = 0 then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ)) ^ (k - 1)) := by
    refine (summable_nat_add_iff 1).mp ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le hGeomLt
  have hTsumLe : ∑' k : ℕ, (if k = 0 then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ)) ^ (k - 1)) ≤ 5 := by
    rw [hGeomSum.tsum_eq_zero_add]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
      tsum_geometric_of_lt_one (Real.exp_pos _).le hGeomLt]
    have hExpLe : Real.exp (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      rw [Real.exp_neg]
      have h2 : (Real.exp (1 / 2 : ℝ))⁻¹ ≤ (3 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      norm_num at h2; linarith
    have hInv : (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ ≤ 4 := by
      have hpos : (0 : ℝ) < 1 - Real.exp (-(1 / 2 : ℝ)) := by linarith
      rw [inv_le_iff_one_le_mul₀' hpos]; linarith
    linarith
  have hIntSum : ∫ U, Real.exp (-γ * (f U) ^ 2) ∂(suNHaarMeasure N) =
      ∑' k : ℕ, ∫ U in S k, Real.exp (-γ * (f U) ^ 2) ∂(suNHaarMeasure N) := by
    rw [← setIntegral_univ, ← hScov]
    exact integral_iUnion hSm hSdisj hInt.integrableOn
  have hSummableInt : Summable (fun k : ℕ => ∫ U in S k, Real.exp (-γ * (f U) ^ 2) ∂(suNHaarMeasure N)) :=
    Summable.of_nonneg_of_le
      (fun k => setIntegral_nonneg (hSm k) fun U _ => (Real.exp_pos _).le)
      (fun k => (hShellBd k).trans (hTermLe k))
      (hGeomSum.mul_left _)
  rw [hIntSum]
  calc ∑' k : ℕ, ∫ U in S k, Real.exp (-γ * (f U) ^ 2) ∂(suNHaarMeasure N)
      ≤ ∑' k : ℕ, (C * ((2 : ℝ) ^ d * (d.factorial : ℝ)) * r₀ ^ d) *
          (if k = 0 then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ)) ^ (k - 1)) :=
        hSummableInt.tsum_le_tsum (fun k => (hShellBd k).trans (hTermLe k)) (hGeomSum.mul_left _)
    _ = (C * ((2 : ℝ) ^ d * (d.factorial : ℝ)) * r₀ ^ d) *
          ∑' k : ℕ, (if k = 0 then (1 : ℝ) else Real.exp (-(1 / 2 : ℝ)) ^ (k - 1)) := tsum_mul_left
    _ ≤ (C * ((2 : ℝ) ^ d * (d.factorial : ℝ)) * r₀ ^ d) * 5 :=
        mul_le_mul_of_nonneg_left hTsumLe (by positivity)
    _ = C * (5 * (2 : ℝ) ^ d * (d.factorial : ℝ)) * γ ^ (-(d : ℝ) / 2) := by rw [hr₀_pow]; ring

/-! ### 2. All-`N` Haar-Ball Upper Bound and `linkPartition` Decay -/

/-- Explicit linear map `ℝ^{N(N-1)/2} × ℝ^{N(N-1)/2} × ℝ^{N-1} → su(N)` into skew-Hermitian
traceless `N × N` complex matrices. -/
private def suNLieElem {N : ℕ} (a b : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ)
    (c : Fin (N - 1) → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j =>
    if hlt : i.1 < j.1 then
      (a ⟨(i, j), hlt⟩ : ℂ) + Complex.I * (b ⟨(i, j), hlt⟩ : ℂ)
    else if hgt : j.1 < i.1 then
      -(a ⟨(j, i), hgt⟩ : ℂ) + Complex.I * (b ⟨(j, i), hgt⟩ : ℂ)
    else
      if hi : i.1 < N - 1 then Complex.I * (c ⟨i.1, hi⟩ : ℂ)
      else Complex.I * (-(∑ k : Fin (N - 1), (c k : ℂ)))

private lemma suNLieElem_skew {N : ℕ} (a b : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ)
    (c : Fin (N - 1) → ℝ) : (suNLieElem a b c)ᴴ = -suNLieElem a b c := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, suNLieElem, Complex.star_def]
  by_cases hlt : i.1 < j.1
  · have hnot : ¬ j.1 < i.1 := by omega
    simp only [hlt, hnot, ↓reduceDIte, map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  · by_cases hgt : j.1 < i.1
    · simp only [hlt, hgt, ↓reduceDIte, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp only [lt_irrefl, ↓reduceDIte]
      by_cases hi : i.1 < N - 1
      · simp only [hi, ↓reduceDIte, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      · simp only [hi, ↓reduceDIte, map_mul, map_neg, map_sum, Complex.conj_I, Complex.conj_ofReal]; ring

private lemma suNLieElem_trace {N : ℕ} (hN : 1 ≤ N) (a b : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ)
    (c : Fin (N - 1) → ℝ) : (suNLieElem a b c).trace = 0 := by
  cases N with
  | zero => omega
  | succ m =>
    unfold Matrix.trace Matrix.diag
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ k : Fin m, suNLieElem a b c k.castSucc k.castSucc = Complex.I * (c k : ℂ) := fun k => by
      simp [suNLieElem, k.2]
    have h2 : suNLieElem a b c (Fin.last m) (Fin.last m) = Complex.I * (-(∑ k : Fin m, (c k : ℂ))) := by
      simp [suNLieElem]
    simp_rw [h1, h2, ← Finset.mul_sum]; ring

private lemma suNLieElem_sub {N : ℕ} (a₁ b₁ a₂ b₂ : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ)
    (c₁ c₂ : Fin (N - 1) → ℝ) :
    suNLieElem a₁ b₁ c₁ - suNLieElem a₂ b₂ c₂ = suNLieElem (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i j; simp only [Matrix.sub_apply, suNLieElem, Pi.sub_apply]
  split_ifs <;> push_cast <;> (try simp only [Finset.sum_sub_distrib]) <;> ring

private lemma suNLieElem_hsNorm_bounds {N : ℕ} (hN : 2 ≤ N)
    (a b : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ) (c : Fin (N - 1) → ℝ) :
    (∀ p, |a p| ≤ matHSNorm (suNLieElem a b c) ∧ |b p| ≤ matHSNorm (suNLieElem a b c)) ∧
    (∀ k, |c k| ≤ matHSNorm (suNLieElem a b c)) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ p, |a p| ≤ M ∧ |b p| ≤ M) → (∀ k, |c k| ≤ M) →
      matHSNorm (suNLieElem a b c) ≤ 3 * (N : ℝ) * M := by
  refine ⟨fun p => ?_, fun k => ?_, fun M hM hab hc => ?_⟩
  · have hent := norm_entry_le_matHSNorm (suNLieElem a b c) p.1.1 p.1.2
    have hval : suNLieElem a b c p.1.1 p.1.2 = (a p : ℂ) + Complex.I * (b p : ℂ) := by
      simp [suNLieElem, p.2]
    rw [hval] at hent
    have hre : |a p| ≤ ‖(a p : ℂ) + Complex.I * (b p : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm ((a p : ℂ) + Complex.I * (b p : ℂ))
    have him : |b p| ≤ ‖(a p : ℂ) + Complex.I * (b p : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm ((a p : ℂ) + Complex.I * (b p : ℂ))
    exact ⟨hre.trans hent, him.trans hent⟩
  · let fk : Fin N := ⟨k.1, by omega⟩
    have hent := norm_entry_le_matHSNorm (suNLieElem a b c) fk fk
    have hval : suNLieElem a b c fk fk = Complex.I * (c k : ℂ) := by
      simp [suNLieElem, fk, k.2]
    rw [hval, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at hent
    exact hent
  · have hsq : matHSNormSq (suNLieElem a b c) ≤ (3 * (N : ℝ) * M) ^ 2 := by
      have hent : ∀ i j : Fin N, ‖suNLieElem a b c i j‖ ≤ 2 * (N : ℝ) * M := fun i j => by
        simp only [suNLieElem]
        split_ifs with hlt hgt hi
        · refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith [(hab ⟨(i, j), hlt⟩).1, (hab ⟨(i, j), hlt⟩).2]
        · refine (norm_add_le _ _).trans ?_
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith [(hab ⟨(j, i), hgt⟩).1, (hab ⟨(j, i), hgt⟩).2]
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith [hc ⟨i.1, hi⟩]
        · rw [norm_mul, Complex.norm_I, one_mul, norm_neg]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ k : Fin (N - 1), ‖(c k : ℂ)‖ ≤ ∑ _k : Fin (N - 1), M :=
                Finset.sum_le_sum fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc k
            _ = ((N - 1 : ℕ) : ℝ) * M := by simp
            _ ≤ 2 * (N : ℝ) * M := by
                have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
                nlinarith
      -- Tighter per-entry bound for the sum: `‖X_{ij}‖ ≤ 2 M` for `(i,j) ≠ (N-1,N-1)`, `≤ (N-1) M` at `(N-1,N-1)`
      have hent2 : ∀ i j : Fin N, ‖suNLieElem a b c i j‖ ^ 2 ≤
          if i.1 = N - 1 ∧ j.1 = N - 1 then ((N : ℝ) * M) ^ 2 else (2 * M) ^ 2 := fun i j => by
        by_cases hlast : i.1 = N - 1 ∧ j.1 = N - 1
        · rw [if_pos hlast]
          have hne : ¬ i.1 < j.1 ∧ ¬ j.1 < i.1 ∧ ¬ i.1 < N - 1 := by omega
          have hle : ‖suNLieElem a b c i j‖ ≤ (N : ℝ) * M := by
            simp only [suNLieElem, hne.1, hne.2.1, hne.2.2, ↓reduceDIte, norm_mul, Complex.norm_I, one_mul, norm_neg]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ k : Fin (N - 1), ‖(c k : ℂ)‖ ≤ ∑ _k : Fin (N - 1), M :=
                  Finset.sum_le_sum fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc k
              _ = ((N - 1 : ℕ) : ℝ) * M := by simp
              _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hM
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        · rw [if_neg hlast]
          have hle : ‖suNLieElem a b c i j‖ ≤ 2 * M := by
            simp only [suNLieElem]
            split_ifs with hlt hgt hi
            · refine (norm_add_le _ _).trans ?_
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              linarith [(hab ⟨(i, j), hlt⟩).1, (hab ⟨(i, j), hlt⟩).2]
            · refine (norm_add_le _ _).trans ?_
              rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              linarith [(hab ⟨(j, i), hgt⟩).1, (hab ⟨(j, i), hgt⟩).2]
            · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
              linarith [hc ⟨i.1, hi⟩]
            · exfalso; exact hlast ⟨by omega, by omega⟩
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      unfold matHSNormSq
      have htot : ∑ i : Fin N, ∑ j : Fin N,
          (if i.1 = N - 1 ∧ j.1 = N - 1 then ((N : ℝ) * M) ^ 2 else (2 * M) ^ 2) ≤ (3 * (N : ℝ) * M) ^ 2 := by
        have hle : ∀ i j : Fin N,
            (if i.1 = N - 1 ∧ j.1 = N - 1 then ((N : ℝ) * M) ^ 2 else (2 * M) ^ 2) ≤
            (if i = ⟨N - 1, by omega⟩ ∧ j = ⟨N - 1, by omega⟩ then ((N : ℝ) * M) ^ 2 else 0) + (2 * M) ^ 2 := fun i j => by
          by_cases h1 : i.1 = N - 1 ∧ j.1 = N - 1
          · have h2 : i = ⟨N - 1, by omega⟩ ∧ j = ⟨N - 1, by omega⟩ := ⟨Fin.ext h1.1, Fin.ext h1.2⟩
            simp [h2]; positivity
          · have h2 : ¬ (i = ⟨N - 1, by omega⟩ ∧ j = ⟨N - 1, by omega⟩) := fun h => h1 ⟨congrArg Fin.val h.1, congrArg Fin.val h.2⟩
            simp [h1, h2]
        refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j).trans ?_
        simp_rw [Finset.sum_add_distrib]
        have hsing : ∑ i : Fin N, ∑ j : Fin N,
            (if i = ⟨N - 1, by omega⟩ ∧ j = ⟨N - 1, by omega⟩ then ((N : ℝ) * M) ^ 2 else 0) = ((N : ℝ) * M) ^ 2 := by
          rw [Finset.sum_eq_single ⟨N - 1, by omega⟩
            (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single ⟨N - 1, by omega⟩ (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
          simp
        rw [hsing]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith [sq_nonneg M, sq_nonneg ((N : ℝ) * M)]
      exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent2 i j).trans htot
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- **All-`N` Haar-Ball Upper Bound (`N ≥ 2`):**
for all `r > 0`, `(suNHaarMeasure N { U | hsDist N U 1 < r }).toReal ≤ (96 * N)^{N² - 1} * r^{N² - 1}`. -/
theorem suNHaar_ball_le {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 < r) :
    (suNHaarMeasure N { U : CompactSU N | hsDist N U 1 < r }).toReal ≤
      (96 * (N : ℝ)) ^ (N * N - 1) * r ^ (N * N - 1) := by
  set d : ℕ := N * N - 1
  by_cases hbig : 1 ≤ 48 * (N : ℝ) * r
  · have h1 : (suNHaarMeasure N { U : CompactSU N | hsDist N U 1 < r }).toReal ≤ 1 := by
      have hle : suNHaarMeasure N { U : CompactSU N | hsDist N U 1 < r } ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
    exact h1.trans (by rw [← mul_pow]; exact one_le_pow₀ (by linarith))
  · push Not at hbig
    let K : ℕ := Nat.floor (1 / (48 * (N : ℝ) * r))
    have hK_ge1 : 1 ≤ K := by
      have h1 : (1 : ℝ) ≤ 1 / (48 * (N : ℝ) * r) := (one_le_div (by positivity)).mpr hbig.le
      exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne'
    have hK_gt : 1 / (96 * (N : ℝ) * r) ≤ (K : ℝ) := by
      have hfl := Nat.lt_floor_add_one (1 / (48 * (N : ℝ) * r))
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge1
      have h2 : 1 / (48 * (N : ℝ) * r) < 2 * (K : ℝ) := by linarith
      have h3 : 1 / (96 * (N : ℝ) * r) = (1 / (48 * (N : ℝ) * r)) / 2 := by ring
      linarith
    have hK_le : (K : ℝ) ≤ 1 / (48 * (N : ℝ) * r) := Nat.floor_le (by positivity)
    have hd_eq : Fintype.card ({ p : Fin N × Fin N // p.1.1 < p.2.1 } ⊕
        { p : Fin N × Fin N // p.1.1 < p.2.1 } ⊕ Fin (N - 1)) = d := by
      simp only [Fintype.card_sum, Fintype.card_fin]; have := card_upperPairs N; omega
    let eIdx : ({ p : Fin N × Fin N // p.1.1 < p.2.1 } ⊕
        { p : Fin N × Fin N // p.1.1 < p.2.1 } ⊕ Fin (N - 1)) ≃ Fin d :=
      Fintype.equivFinOfCardEq hd_eq
    let Xof : (Fin d → Fin K) → Matrix (Fin N) (Fin N) ℂ := fun m =>
      suNLieElem
        (fun p => 4 * r * ((m (eIdx (Sum.inl p))).1 : ℝ))
        (fun p => 4 * r * ((m (eIdx (Sum.inr (Sum.inl p)))).1 : ℝ))
        (fun k => 4 * r * ((m (eIdx (Sum.inr (Sum.inr k)))).1 : ℝ))
    have hXnorm : ∀ m, matHSNorm (Xof m) ≤ 1 / 4 := fun m => by
      have hbd : ∀ j : Fin K, |4 * r * (j.1 : ℝ)| ≤ 1 / (12 * (N : ℝ)) := fun j => by
        rw [abs_of_nonneg (by positivity)]
        have hjK : (j.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast j.2.le
        have h1 : 4 * r * (j.1 : ℝ) ≤ 4 * r * (1 / (48 * (N : ℝ) * r)) :=
          mul_le_mul_of_nonneg_left (hjK.trans hK_le) (by positivity)
        have h2 : 4 * r * (1 / (48 * (N : ℝ) * r)) = 1 / (12 * (N : ℝ)) := by
          have hN0 : (N : ℝ) ≠ 0 := by positivity
          field_simp [hr.ne', hN0]; ring
        linarith
      refine ((suNLieElem_hsNorm_bounds hN _ _ _).2.2 (1 / (12 * (N : ℝ))) (by positivity)
        (fun p => ⟨hbd _, hbd _⟩) (fun k => hbd _)).trans_eq ?_
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp [hN0]; norm_num
    let g : (Fin d → Fin K) → CompactSU N := fun m =>
      suNExp (Xof m) (suNLieElem_skew _ _ _) (suNLieElem_trace (by omega) _ _ _)
    have hPack := haar_le_of_disjoint_translates { U : CompactSU N | hsDist N U 1 < r }
      (isOpen_lt (continuous_hsDist_right N 1) continuous_const).measurableSet g fun m₁ m₂ hne U h1 h2 => by
      have hdiff : ∃ α : Fin d, m₁ α ≠ m₂ α := by
        by_contra h; push Not at h; exact hne (funext h)
      obtain ⟨α, hα⟩ := hdiff
      have h4r : 4 * r ≤ matHSNorm (Xof m₁ - Xof m₂) := by
        have hsub := suNLieElem_sub
          (fun p => 4 * r * ((m₁ (eIdx (Sum.inl p))).1 : ℝ))
          (fun p => 4 * r * ((m₁ (eIdx (Sum.inr (Sum.inl p)))).1 : ℝ))
          (fun p => 4 * r * ((m₂ (eIdx (Sum.inl p))).1 : ℝ))
          (fun p => 4 * r * ((m₂ (eIdx (Sum.inr (Sum.inl p)))).1 : ℝ))
          (fun k => 4 * r * ((m₁ (eIdx (Sum.inr (Sum.inr k)))).1 : ℝ))
          (fun k => 4 * r * ((m₂ (eIdx (Sum.inr (Sum.inr k)))).1 : ℝ))
        have hge1 : (1 : ℝ) ≤ |((m₁ α).1 : ℝ) - ((m₂ α).1 : ℝ)| := by
          have hv : (m₁ α).1 ≠ (m₂ α).1 := fun h => hα (Fin.ext h)
          rcases lt_or_gt_of_ne hv with hlt | hgt
          · have h1 : ((m₁ α).1 : ℝ) + 1 ≤ ((m₂ α).1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : ((m₂ α).1 : ℝ) + 1 ≤ ((m₁ α).1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have h4 : 4 * r ≤ |4 * r * ((m₁ α).1 : ℝ) - 4 * r * ((m₂ α).1 : ℝ)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
          nlinarith
        dsimp only [Xof]; rw [hsub]
        let da : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ :=
          (fun p => 4 * r * ((m₁ (eIdx (Sum.inl p))).1 : ℝ)) - fun p => 4 * r * ((m₂ (eIdx (Sum.inl p))).1 : ℝ)
        let db : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ :=
          (fun p => 4 * r * ((m₁ (eIdx (Sum.inr (Sum.inl p)))).1 : ℝ)) - fun p => 4 * r * ((m₂ (eIdx (Sum.inr (Sum.inl p)))).1 : ℝ)
        let dc : Fin (N - 1) → ℝ :=
          (fun k => 4 * r * ((m₁ (eIdx (Sum.inr (Sum.inr k)))).1 : ℝ)) - fun k => 4 * r * ((m₂ (eIdx (Sum.inr (Sum.inr k)))).1 : ℝ)
        have hbd := suNLieElem_hsNorm_bounds hN da db dc
        cases h : eIdx.symm α with
        | inl p =>
          have hαp : eIdx (Sum.inl p) = α := by rw [← h, Equiv.apply_symm_apply]
          exact h4.trans (by simpa [hαp, da, db, dc] using (hbd.1 p).1)
        | inr x =>
          cases x with
          | inl p =>
            have hαp : eIdx (Sum.inr (Sum.inl p)) = α := by rw [← h, Equiv.apply_symm_apply]
            exact h4.trans (by simpa [hαp, da, db, dc] using (hbd.1 p).2)
          | inr k =>
            have hαk : eIdx (Sum.inr (Sum.inr k)) = α := by rw [← h, Equiv.apply_symm_apply]
            exact h4.trans (by simpa [hαk, da, db, dc] using hbd.2.1 k)
      have hdistG : 2 * r ≤ hsDist N (g m₁) (g m₂) := by
        have := hsDist_suNExp_ge (suNLieElem_skew _ _ _) (suNLieElem_trace (by omega) _ _ _)
          (suNLieElem_skew _ _ _) (suNLieElem_trace (by omega) _ _ _) (hXnorm m₁) (hXnorm m₂)
        linarith
      have hdistU : hsDist N (g m₁) (g m₂) < 2 * r := by
        have hA : hsDist N U (g m₁) < r := by
          have hEq := hsDist_mul_left N (g m₁) ((g m₁)⁻¹ * U) 1
          rw [mul_inv_cancel_left, mul_one] at hEq; rw [hEq]; exact h1
        have hB : hsDist N U (g m₂) < r := by
          have hEq := hsDist_mul_left N (g m₂) ((g m₂)⁻¹ * U) 1
          rw [mul_inv_cancel_left, mul_one] at hEq; rw [hEq]; exact h2
        linarith [hsDist_triangle N (g m₁) U (g m₂), hsDist_symm N (g m₁) U]
      linarith
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hPack
    have hKpow : (1 / (96 * (N : ℝ) * r)) ^ d ≤ (K : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hK_gt d
    have hKpos : 0 < (K : ℝ) ^ d := pow_pos (by exact_mod_cast hK_ge1) d
    have h1 : (suNHaarMeasure N { U : CompactSU N | hsDist N U 1 < r }).toReal ≤ ((K : ℝ) ^ d)⁻¹ := by
      rw [← one_div, le_div_iff₀ hKpos, mul_comm]; exact hPack
    have h2 : ((K : ℝ) ^ d)⁻¹ ≤ ((1 / (96 * (N : ℝ) * r)) ^ d)⁻¹ :=
      inv_anti₀ (by positivity) hKpow
    refine h1.trans (h2.trans_eq ?_)
    rw [one_div, inv_pow, inv_inv, mul_pow]

/-- **Single-Link `SU(N)` Wilson Integral Upper Bound (`N ≥ 2`, `β > 0`):**
`∫ U, exp((β / N) Re Tr U) dU ≤ suNLinkIntegralConst N * β^{-(N² - 1)/2} * exp(β)`. -/
def suNLinkIntegralConst (N : ℕ) : ℝ :=
  5 * (2 : ℝ) ^ (N * N - 1) * ((Nat.factorial (N * N - 1) : ℕ) : ℝ) *
    ((96 * (N : ℝ)) ^ (N * N - 1) * (2 * (N : ℝ)) ^ (((N * N - 1 : ℕ) : ℝ) / 2))

lemma suNLinkIntegralConst_pos {N : ℕ} (hN : 2 ≤ N) : 0 < suNLinkIntegralConst N := by
  unfold suNLinkIntegralConst; positivity

theorem linkPartition_le {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    (∫ U : CompactSU N, linkWeight N β U ∂(suNHaarMeasure N)) ≤
      suNLinkIntegralConst N * β ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * Real.exp β := by
  have hNpos : 0 < N := by omega
  have hEq : (∫ U : CompactSU N, linkWeight N β U ∂(suNHaarMeasure N)) =
      Real.exp β * ∫ U : CompactSU N,
        Real.exp (-(β / (2 * (N : ℝ))) * hsDist N U 1 ^ 2) ∂(suNHaarMeasure N) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [← Real.exp_add]
    unfold linkWeight
    congr 1
    have hpen := hsDistSq_one N U
    have hre : SUND4.suNReTr N U = (N : ℝ) - hsDistSq N U 1 / 2 := by linarith
    have hsq : hsDist N U 1 ^ 2 = hsDistSq N U 1 := Real.sq_sqrt (hsDistSq_nonneg N U 1)
    rw [hsq, hre]; field_simp [show (N : ℝ) ≠ 0 by positivity]; ring
  rw [hEq]
  have hInt := integral_exp_neg_sq_le_of_ball_bound (continuous_hsDist_right N 1)
    (fun U => hsDist_nonneg N U 1) (by positivity : (0 : ℝ) ≤ (96 * (N : ℝ)) ^ (N * N - 1))
    (fun r hr => suNHaar_ball_le hN hr) (by positivity : 0 < β / (2 * (N : ℝ)))
  have hdiv : (β / (2 * (N : ℝ))) ^ (-((N * N - 1 : ℕ) : ℝ) / 2) =
      (2 * (N : ℝ)) ^ (((N * N - 1 : ℕ) : ℝ) / 2) * β ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) := by
    rw [Real.div_rpow hβ.le (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)),
      show -(-((N * N - 1 : ℕ) : ℝ) / 2) = ((N * N - 1 : ℕ) : ℝ) / 2 by ring,
      show -((N * N - 1 : ℕ) : ℝ) / 2 = -(((N * N - 1 : ℕ) : ℝ) / 2) by ring, mul_comm]
  rw [hdiv] at hInt
  calc Real.exp β * ∫ U : CompactSU N, Real.exp (-(β / (2 * (N : ℝ))) * hsDist N U 1 ^ 2) ∂(suNHaarMeasure N)
      ≤ Real.exp β * ((96 * (N : ℝ)) ^ (N * N - 1) *
          (5 * (2 : ℝ) ^ (N * N - 1) * ((Nat.factorial (N * N - 1) : ℕ) : ℝ)) *
          ((2 * (N : ℝ)) ^ (((N * N - 1 : ℕ) : ℝ) / 2) * β ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)))) :=
        mul_le_mul_of_nonneg_left hInt (Real.exp_pos β).le
    _ = suNLinkIntegralConst N * β ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * Real.exp β := by
        unfold suNLinkIntegralConst; ring

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
