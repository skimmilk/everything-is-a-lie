/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletIBP
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# `L²` Completeness and Parseval Identity for the 2D Dirichlet Sine Basis

Proves via Stone–Weierstrass on `[0, 1] × [0, 1]` that for every smooth test function
`f : TestFnR2` supported strictly inside `(-L/2, L/2)²`:
1. `tendsto_dirPartialSum_L2`: `∫_{[0,1]²} (dirPartialSum K (dirPullback f) - dirPullback f)² → 0`.
2. `tendsto_sum_dirCoeff_mul_L2`: Parseval pairing against any `v ∈ L²([0, 1]²)`.
3. `tendsto_sum_dirCoeff_mul`: `L² ∑_{k ∈ posBox2D K} dirCoeff (dirPullback f) k * dirCoeff (dirPullback g) k → ⟨f, g⟩_{L²(ℝ²)}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private abbrev UnitInt := Set.Icc (0 : ℝ) 1

private def cosGen1 : C(UnitInt × UnitInt, ℝ) :=
  ⟨fun p => Real.cos (Real.pi * p.1.1), by fun_prop⟩

private def cosGen2 : C(UnitInt × UnitInt, ℝ) :=
  ⟨fun p => Real.cos (Real.pi * p.2.1), by fun_prop⟩

private def cosSubalg : Subalgebra ℝ C(UnitInt × UnitInt, ℝ) :=
  Algebra.adjoin ℝ {cosGen1, cosGen2}

private lemma cosSubalg_separatesPoints : cosSubalg.SeparatesPoints := by
  intro p q hpq
  by_contra h; push Not at h
  have hmem : ∀ f ∈ ({cosGen1, cosGen2} : Set C(UnitInt × UnitInt, ℝ)), f p = f q :=
    fun f hf => h f ⟨f, Algebra.subset_adjoin hf, rfl⟩
  have h1 : Real.cos (Real.pi * p.1.1) = Real.cos (Real.pi * q.1.1) := hmem cosGen1 (by simp)
  have h2 : Real.cos (Real.pi * p.2.1) = Real.cos (Real.pi * q.2.1) := hmem cosGen2 (by simp)
  have hinj : ∀ a b : UnitInt, Real.cos (Real.pi * a.1) = Real.cos (Real.pi * b.1) → a = b := fun a b hab => by
    have hpi := Real.strictAntiOn_cos.injOn
      (Set.mem_Icc.mpr ⟨mul_nonneg Real.pi_pos.le a.2.1, mul_le_of_le_one_right Real.pi_pos.le a.2.2⟩)
      (Set.mem_Icc.mpr ⟨mul_nonneg Real.pi_pos.le b.2.1, mul_le_of_le_one_right Real.pi_pos.le b.2.2⟩) hab
    exact Subtype.ext (mul_left_cancel₀ Real.pi_ne_zero hpi)
  exact hpq (Prod.ext (hinj p.1 q.1 h1) (hinj p.2 q.2 h2))

private def IsCosSpan (h : C(UnitInt × UnitInt, ℝ)) : Prop :=
  ∃ (N : ℕ) (a : ℕ × ℕ → ℝ), ∀ y : UnitInt × UnitInt,
    h y = ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
      a (n₁, n₂) * (Real.cos (Real.pi * (n₁ : ℝ) * y.1.1) * Real.cos (Real.pi * (n₂ : ℝ) * y.2.1))

private lemma isCosSpan_of_mem (h : C(UnitInt × UnitInt, ℝ)) (hh : h ∈ cosSubalg) : IsCosSpan h := by
  have hcos_mul : ∀ (a b : ℕ) (t : ℝ),
      Real.cos (Real.pi * (a : ℝ) * t) * Real.cos (Real.pi * (b : ℝ) * t) =
        (1 / 2 : ℝ) * Real.cos (Real.pi * ((a + b : ℕ) : ℝ) * t) +
        (1 / 2 : ℝ) * Real.cos (Real.pi * ((if b ≤ a then a - b else b - a : ℕ) : ℝ) * t) := fun a b t => by
    have hadd : Real.pi * ((a + b : ℕ) : ℝ) * t = Real.pi * (a : ℝ) * t + Real.pi * (b : ℝ) * t := by push_cast; ring
    rw [hadd, Real.cos_add]
    by_cases hba : b ≤ a
    · rw [if_pos hba, Nat.cast_sub hba,
        show Real.pi * ((a : ℝ) - (b : ℝ)) * t = Real.pi * (a : ℝ) * t - Real.pi * (b : ℝ) * t by ring,
        Real.cos_sub]; ring
    · have hab : a ≤ b := by omega
      rw [if_neg hba, Nat.cast_sub hab,
        show Real.pi * ((b : ℝ) - (a : ℝ)) * t = -(Real.pi * (a : ℝ) * t - Real.pi * (b : ℝ) * t) by ring,
        Real.cos_neg, Real.cos_sub]; ring
  refine Algebra.adjoin_induction (p := fun x _ => IsCosSpan x) ?_ ?_ ?_ ?_ hh
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨1, fun p => if p = (1, 0) then 1 else 0, fun y => ?_⟩
      simp [cosGen1, Finset.sum_range_succ]
    · refine ⟨1, fun p => if p = (0, 1) then 1 else 0, fun y => ?_⟩
      simp [cosGen2, Finset.sum_range_succ]
  · intro r; refine ⟨0, fun _ => r, fun y => ?_⟩; simp
  · intro x y _ _ ⟨N₁, a₁, h₁⟩ ⟨N₂, a₂, h₂⟩
    refine ⟨max N₁ N₂, fun p => (if p.1 ≤ N₁ ∧ p.2 ≤ N₁ then a₁ p else 0) + (if p.1 ≤ N₂ ∧ p.2 ≤ N₂ then a₂ p else 0), fun q => ?_⟩
    change x q + y q = _; rw [h₁ q, h₂ q]
    have hs : ∀ (M : ℕ) (hM : M ≤ max N₁ N₂) (c : ℕ × ℕ → ℝ),
        ∑ n₁ ∈ Finset.range (max N₁ N₂ + 1), ∑ n₂ ∈ Finset.range (max N₁ N₂ + 1),
          (if n₁ ≤ M ∧ n₂ ≤ M then c (n₁, n₂) else 0) * (Real.cos (Real.pi * (n₁ : ℝ) * q.1.1) * Real.cos (Real.pi * (n₂ : ℝ) * q.2.1)) =
        ∑ n₁ ∈ Finset.range (M + 1), ∑ n₂ ∈ Finset.range (M + 1),
          c (n₁, n₂) * (Real.cos (Real.pi * (n₁ : ℝ) * q.1.1) * Real.cos (Real.pi * (n₂ : ℝ) * q.2.1)) := fun M hM c => by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ max N₁ N₂ + 1)) fun n₁ _ hn₁ =>
        Finset.sum_eq_zero fun n₂ _ => by rw [if_neg (fun h => hn₁ (Finset.mem_range.mpr (by omega))), zero_mul]]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      rw [← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ max N₁ N₂ + 1)) fun n₂ _ hn₂ => by
        rw [if_neg (fun h => hn₂ (Finset.mem_range.mpr (by omega))), zero_mul]]
      exact Finset.sum_congr rfl fun n₂ hn₂ => by
        rw [if_pos ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁), Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₂)⟩]
    rw [← hs N₁ (le_max_left _ _) a₁, ← hs N₂ (le_max_right _ _) a₂]
    simp_rw [add_mul, Finset.sum_add_distrib]
  · intro x y _ _ ⟨N₁, a₁, h₁⟩ ⟨N₂, a₂, h₂⟩
    let d1 : ℕ → ℕ → ℕ → ℝ := fun p r k =>
      (1 / 2 : ℝ) * ((if k = p + r then 1 else 0) + (if k = (if r ≤ p then p - r else r - p) then 1 else 0))
    have hd1 : ∀ p r : ℕ, p ≤ N₁ → r ≤ N₂ → ∀ t : ℝ,
        Real.cos (Real.pi * (p : ℝ) * t) * Real.cos (Real.pi * (r : ℝ) * t) =
          ∑ k ∈ Finset.range (N₁ + N₂ + 1), d1 p r k * Real.cos (Real.pi * (k : ℝ) * t) := fun p r hp hr t => by
      rw [hcos_mul p r t]; dsimp only [d1]
      simp_rw [mul_add, add_mul, mul_assoc (1 / 2 : ℝ), Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ k ∈ Finset.range (N₁ + N₂ + 1), (if k = p + r then (1 : ℝ) else 0) * Real.cos (Real.pi * (k : ℝ) * t) =
          Real.cos (Real.pi * ((p + r : ℕ) : ℝ) * t) := by
        rw [Finset.sum_eq_single (p + r) (fun k _ hk => by rw [if_neg hk, zero_mul]) (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
          if_pos rfl, one_mul]
      have hdiff_lt : (if r ≤ p then p - r else r - p) < N₁ + N₂ + 1 := by split_ifs <;> omega
      have hs2 : ∑ k ∈ Finset.range (N₁ + N₂ + 1), (if k = (if r ≤ p then p - r else r - p) then (1 : ℝ) else 0) * Real.cos (Real.pi * (k : ℝ) * t) =
          Real.cos (Real.pi * ((if r ≤ p then p - r else r - p : ℕ) : ℝ) * t) := by
        rw [Finset.sum_eq_single (if r ≤ p then p - r else r - p) (fun k _ hk => by rw [if_neg hk, zero_mul])
          (fun h => absurd (Finset.mem_range.mpr hdiff_lt) h), if_pos rfl, one_mul]
      rw [hs1, hs2]
    let S₁ := Finset.range (N₁ + 1) ×ˢ Finset.range (N₁ + 1)
    let S₂ := Finset.range (N₂ + 1) ×ˢ Finset.range (N₂ + 1)
    let SK := Finset.range (N₁ + N₂ + 1) ×ˢ Finset.range (N₁ + N₂ + 1)
    refine ⟨N₁ + N₂, fun k => ∑ p ∈ S₁, ∑ r ∈ S₂, a₁ p * a₂ r * d1 p.1 r.1 k.1 * d1 p.2 r.2 k.2, fun q => ?_⟩
    change x q * y q = _; rw [h₁ q, h₂ q]
    have hlhs : (∑ p₁ ∈ Finset.range (N₁ + 1), ∑ p₂ ∈ Finset.range (N₁ + 1),
          a₁ (p₁, p₂) * (Real.cos (Real.pi * (p₁ : ℝ) * q.1.1) * Real.cos (Real.pi * (p₂ : ℝ) * q.2.1))) *
        (∑ r₁ ∈ Finset.range (N₂ + 1), ∑ r₂ ∈ Finset.range (N₂ + 1),
          a₂ (r₁, r₂) * (Real.cos (Real.pi * (r₁ : ℝ) * q.1.1) * Real.cos (Real.pi * (r₂ : ℝ) * q.2.1))) =
        ∑ p ∈ S₁, ∑ r ∈ S₂, ∑ k ∈ SK,
          (a₁ p * a₂ r * d1 p.1 r.1 k.1 * d1 p.2 r.2 k.2) *
            (Real.cos (Real.pi * (k.1 : ℝ) * q.1.1) * Real.cos (Real.pi * (k.2 : ℝ) * q.2.1)) := by
      rw [← Finset.sum_product', ← Finset.sum_product', Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
      have hp1 : p.1 ≤ N₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
      have hp2 : p.2 ≤ N₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
      have hr1 : r.1 ≤ N₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hr).1)
      have hr2 : r.2 ≤ N₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hr).2)
      calc a₁ p * (Real.cos (Real.pi * (p.1 : ℝ) * q.1.1) * Real.cos (Real.pi * (p.2 : ℝ) * q.2.1)) *
            (a₂ r * (Real.cos (Real.pi * (r.1 : ℝ) * q.1.1) * Real.cos (Real.pi * (r.2 : ℝ) * q.2.1)))
          = a₁ p * a₂ r * ((Real.cos (Real.pi * (p.1 : ℝ) * q.1.1) * Real.cos (Real.pi * (r.1 : ℝ) * q.1.1)) *
              (Real.cos (Real.pi * (p.2 : ℝ) * q.2.1) * Real.cos (Real.pi * (r.2 : ℝ) * q.2.1))) := by ring
        _ = a₁ p * a₂ r * ((∑ k₁ ∈ Finset.range (N₁ + N₂ + 1), d1 p.1 r.1 k₁ * Real.cos (Real.pi * (k₁ : ℝ) * q.1.1)) *
              (∑ k₂ ∈ Finset.range (N₁ + N₂ + 1), d1 p.2 r.2 k₂ * Real.cos (Real.pi * (k₂ : ℝ) * q.2.1))) := by
            rw [hd1 p.1 r.1 hp1 hr1 q.1.1, hd1 p.2 r.2 hp2 hr2 q.2.1]
        _ = _ := by
            dsimp only [SK]; rw [Finset.sum_product]; simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hlhs]
    conv_rhs => rw [← Finset.sum_product']
    calc ∑ p ∈ S₁, ∑ r ∈ S₂, ∑ k ∈ SK,
            (a₁ p * a₂ r * d1 p.1 r.1 k.1 * d1 p.2 r.2 k.2) *
              (Real.cos (Real.pi * (k.1 : ℝ) * q.1.1) * Real.cos (Real.pi * (k.2 : ℝ) * q.2.1))
        = ∑ p ∈ S₁, ∑ k ∈ SK, ∑ r ∈ S₂,
            (a₁ p * a₂ r * d1 p.1 r.1 k.1 * d1 p.2 r.2 k.2) *
              (Real.cos (Real.pi * (k.1 : ℝ) * q.1.1) * Real.cos (Real.pi * (k.2 : ℝ) * q.2.1)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k ∈ SK, ∑ p ∈ S₁, ∑ r ∈ S₂,
            (a₁ p * a₂ r * d1 p.1 r.1 k.1 * d1 p.2 r.2 k.2) *
              (Real.cos (Real.pi * (k.1 : ℝ) * q.1.1) * Real.cos (Real.pi * (k.2 : ℝ) * q.2.1)) := Finset.sum_comm
      _ = ∑ k ∈ SK, (∑ p ∈ S₁, ∑ r ∈ S₂, a₁ p * a₂ r * d1 p.1 r.1 k.1 * d1 p.2 r.2 k.2) *
            (Real.cos (Real.pi * (k.1 : ℝ) * q.1.1) * Real.cos (Real.pi * (k.2 : ℝ) * q.2.1)) :=
          Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.sum_mul _ _ _).symm

private lemma cos_mul_sin_eq_sin1D_sum (N n : ℕ) (hn : n ≤ N) (t : ℝ) :
    Real.cos (Real.pi * (n : ℝ) * t) * Real.sin (Real.pi * t) =
      ∑ j ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ),
        ((if j = (n + 1 : ℤ) then (if n = 0 then (Real.sqrt 2)⁻¹ else (2 * Real.sqrt 2)⁻¹) else 0) +
         (if 2 ≤ n ∧ j = (n - 1 : ℤ) then -(2 * Real.sqrt 2)⁻¹ else 0)) * sin1D j.toNat t := by
  simp_rw [add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ),
      (if j = (n + 1 : ℤ) then (if n = 0 then (Real.sqrt 2)⁻¹ else (2 * Real.sqrt 2)⁻¹) else 0) * sin1D j.toNat t =
      (if n = 0 then (Real.sqrt 2)⁻¹ else (2 * Real.sqrt 2)⁻¹) * sin1D (n + 1) t := by
    rw [Finset.sum_eq_single ((n + 1 : ℕ) : ℤ) (fun j _ hj => by rw [if_neg (by omega), zero_mul])
      (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
    simp only [Nat.cast_add, Nat.cast_one, ↓reduceIte]
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega]
  rw [h1]
  by_cases hn2 : 2 ≤ n
  · have h2 : ∑ j ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ),
        (if 2 ≤ n ∧ j = (n - 1 : ℤ) then -(2 * Real.sqrt 2)⁻¹ else 0) * sin1D j.toNat t =
        -(2 * Real.sqrt 2)⁻¹ * sin1D (n - 1) t := by
      rw [Finset.sum_eq_single ((n - 1 : ℕ) : ℤ) (fun j _ hj => by rw [if_neg (by omega), zero_mul])
        (fun h => absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
      simp only [hn2, true_and, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ↓reduceIte]
      rw [show ((n : ℤ) - 1).toNat = n - 1 by omega]
    rw [h2, if_neg (by omega : n ≠ 0)]
    simp only [sin1D, Nat.succ_ne_zero, show n - 1 ≠ 0 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : 1 ≤ n)]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hadd : Real.pi * ((n : ℝ) + 1) * t = Real.pi * (n : ℝ) * t + Real.pi * t := by ring
    have hsub : Real.pi * ((n : ℝ) - 1) * t = Real.pi * (n : ℝ) * t - Real.pi * t := by ring
    rw [hadd, hsub, Real.sin_add, Real.sin_sub]; field_simp [hs2]; ring
  · have h2 : ∑ j ∈ Finset.Icc (1 : ℤ) ((N + 1 : ℕ) : ℤ),
        (if 2 ≤ n ∧ j = (n - 1 : ℤ) then -(2 * Real.sqrt 2)⁻¹ else 0) * sin1D j.toNat t = 0 :=
      Finset.sum_eq_zero fun _ _ => by rw [if_neg (by omega), zero_mul]
    rw [h2, add_zero]
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl
    · simp only [↓reduceIte, zero_add, sin1D, one_ne_zero, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero,
        one_mul, Nat.cast_one, mul_one, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]
    · simp only [one_ne_zero, ↓reduceIte, sin1D, Nat.reduceEqDiff, Nat.cast_one, mul_one]
      have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
      rw [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, show Real.pi * 2 * t = 2 * (Real.pi * t) by ring,
        Real.sin_two_mul]; field_simp [hs2]

/-- Exact `L²([0, 1]²)` convergence of Dirichlet sine-basis partial sums for every smooth
test function supported strictly inside `(-L/2, L/2)²`. -/
theorem tendsto_dirPartialSum_L2 {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    (f : TestFnR2) (hf : f.SupportedIn R) :
    Tendsto (fun K => ∫ y in unitSquare, (dirPartialSum K (dirPullback 0 (0, 0) L f) y - dirPullback 0 (0, 0) L f y) ^ 2)
      atTop (nhds 0) := by
  let u : ℝ × ℝ → ℝ := dirPullback 0 (0, 0) L f
  have hu_pb : ∀ y, u y = f.toFun (L * (y.1 - 1 / 2), L * (y.2 - 1 / 2)) := fun y => by
    unfold u dirPullback unitToDirSquare euclidIsom; simp [rot2D_zero]
  let δ : ℝ := (1 / 2 - (R : ℝ) / L) / 2
  have hδ : 0 < δ := by
    have : (R : ℝ) / L < 1 / 2 := (div_lt_iff₀ hL).mpr (by linarith)
    dsimp only [δ]; linarith
  have hu_zero_near : ∀ y : ℝ × ℝ, (y.1 < δ ∨ 1 - δ < y.1 ∨ y.2 < δ ∨ 1 - δ < y.2) → u y = 0 := fun y hy => by
    rw [hu_pb]; refine hf _ ?_
    have hδL : L * (1 / 2 - δ) > (R : ℝ) := by dsimp only [δ]; field_simp [hL.ne']; linarith
    rcases hy with h | h | h | h
    · exact Or.inl (by nlinarith)
    · exact Or.inr (Or.inl (by nlinarith))
    · exact Or.inr (Or.inr (Or.inl (by nlinarith)))
    · exact Or.inr (Or.inr (Or.inr (by nlinarith)))
  let H : UnitInt × UnitInt → ℝ := fun p =>
    if 0 < p.1.1 ∧ p.1.1 < 1 ∧ 0 < p.2.1 ∧ p.2.1 < 1 then
      u (p.1.1, p.2.1) / (Real.sin (Real.pi * p.1.1) * Real.sin (Real.pi * p.2.1))
    else 0
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]; intro ⟨a, b⟩
    by_cases hbd : a.1 < δ ∨ 1 - δ < a.1 ∨ b.1 < δ ∨ 1 - δ < b.1
    · have hopen : IsOpen {p : UnitInt × UnitInt | p.1.1 < δ ∨ 1 - δ < p.1.1 ∨ p.2.1 < δ ∨ 1 - δ < p.2.1} :=
        (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_fst)).union
        ((isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_fst)).union
        ((isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)).union
          (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd))))
      have hev : H =ᶠ[𝓝 (a, b)] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hbd] with p hp
        dsimp only [H]; split_ifs
        · rw [hu_zero_near (p.1.1, p.2.1) hp, zero_div]
        · rfl
      exact continuousAt_const.congr hev.symm
    · push Not at hbd
      have hint : 0 < a.1 ∧ a.1 < 1 ∧ 0 < b.1 ∧ b.1 < 1 := ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hopen : IsOpen {p : UnitInt × UnitInt | 0 < p.1.1 ∧ p.1.1 < 1 ∧ 0 < p.2.1 ∧ p.2.1 < 1} :=
        (isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_fst)).inter
        ((isOpen_Iio.preimage (continuous_subtype_val.comp continuous_fst)).inter
        ((isOpen_Ioi.preimage (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd))))
      have hev : H =ᶠ[𝓝 (a, b)] fun p => u (p.1.1, p.2.1) / (Real.sin (Real.pi * p.1.1) * Real.sin (Real.pi * p.2.1)) := by
        filter_upwards [hopen.mem_nhds hint] with p hp; dsimp only [H]; rw [if_pos hp]
      have hsin_ne : Real.sin (Real.pi * a.1) * Real.sin (Real.pi * b.1) ≠ 0 :=
        mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hint.1) (by nlinarith [Real.pi_pos, hint.2.1])).ne'
          (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hint.2.2.1) (by nlinarith [Real.pi_pos, hint.2.2.2])).ne'
      have hca : ContinuousAt (fun p : UnitInt × UnitInt =>
          u (p.1.1, p.2.1) / (Real.sin (Real.pi * p.1.1) * Real.sin (Real.pi * p.2.1))) (a, b) :=
        ((continuous_dirPullback 0 (0, 0) L f).comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).continuousAt.div
          (by fun_prop : Continuous fun p : UnitInt × UnitInt => Real.sin (Real.pi * p.1.1) * Real.sin (Real.pi * p.2.1)).continuousAt hsin_ne
      exact hca.congr hev.symm
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨⟨p, hp_mem⟩, hp_dist⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    cosSubalg cosSubalg_separatesPoints H hH_cont (Real.sqrt (ε / 2)) (Real.sqrt_pos.mpr (half_pos hε))
  obtain ⟨N₀, a, ha⟩ := isCosSpan_of_mem p hp_mem
  let coeff1 : ℕ → ℤ → ℝ := fun n j =>
    (if j = (n + 1 : ℤ) then (if n = 0 then (Real.sqrt 2)⁻¹ else (2 * Real.sqrt 2)⁻¹) else 0) +
    (if 2 ≤ n ∧ j = (n - 1 : ℤ) then -(2 * Real.sqrt 2)⁻¹ else 0)
  let c : ℤ × ℤ → ℝ := fun k =>
    if k ∈ posBox2D (N₀ + 1) then
      ∑ n₁ ∈ Finset.range (N₀ + 1), ∑ n₂ ∈ Finset.range (N₀ + 1), a (n₁, n₂) * coeff1 n₁ k.1 * coeff1 n₂ k.2
    else 0
  refine ⟨N₀ + 1, fun K hK => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  let Q : ℝ × ℝ → ℝ := fun y => ∑ k ∈ posBox2D K, c k * sin2D (k.1.toNat, k.2.toNat) y
  have hQ_eq : ∀ y : UnitInt × UnitInt, Q (y.1.1, y.2.1) = p y * (Real.sin (Real.pi * y.1.1) * Real.sin (Real.pi * y.2.1)) := fun y => by
    rw [ha y]; dsimp only [Q, c]
    rw [← Finset.sum_subset (posBox2D_mono hK) fun k _ hk => by rw [if_neg hk, zero_mul]]
    have hsin : ∀ n₁ ∈ Finset.range (N₀ + 1), ∀ n₂ ∈ Finset.range (N₀ + 1),
        a (n₁, n₂) * (Real.cos (Real.pi * (n₁ : ℝ) * y.1.1) * Real.cos (Real.pi * (n₂ : ℝ) * y.2.1)) *
          (Real.sin (Real.pi * y.1.1) * Real.sin (Real.pi * y.2.1)) =
        ∑ k ∈ posBox2D (N₀ + 1), (a (n₁, n₂) * coeff1 n₁ k.1 * coeff1 n₂ k.2) * sin2D (k.1.toNat, k.2.toNat) (y.1.1, y.2.1) := fun n₁ hn₁ n₂ hn₂ => by
      have hc1 := cos_mul_sin_eq_sin1D_sum N₀ n₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₁)) y.1.1
      have hc2 := cos_mul_sin_eq_sin1D_sum N₀ n₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₂)) y.2.1
      calc a (n₁, n₂) * (Real.cos (Real.pi * (n₁ : ℝ) * y.1.1) * Real.cos (Real.pi * (n₂ : ℝ) * y.2.1)) *
            (Real.sin (Real.pi * y.1.1) * Real.sin (Real.pi * y.2.1))
          = a (n₁, n₂) * ((Real.cos (Real.pi * (n₁ : ℝ) * y.1.1) * Real.sin (Real.pi * y.1.1)) *
              (Real.cos (Real.pi * (n₂ : ℝ) * y.2.1) * Real.sin (Real.pi * y.2.1))) := by ring
        _ = a (n₁, n₂) * ((∑ j₁ ∈ Finset.Icc (1 : ℤ) ((N₀ + 1 : ℕ) : ℤ), coeff1 n₁ j₁ * sin1D j₁.toNat y.1.1) *
              (∑ j₂ ∈ Finset.Icc (1 : ℤ) ((N₀ + 1 : ℕ) : ℤ), coeff1 n₂ j₂ * sin1D j₂.toNat y.2.1)) := by
            rw [hc1, hc2]
        _ = _ := by
            unfold posBox2D sin2D; rw [Finset.sum_product]; simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_mul]
    trans (∑ k ∈ posBox2D (N₀ + 1), (∑ n₁ ∈ Finset.range (N₀ + 1), ∑ n₂ ∈ Finset.range (N₀ + 1),
        a (n₁, n₂) * coeff1 n₁ k.1 * coeff1 n₂ k.2) * sin2D (k.1.toNat, k.2.toNat) (y.1.1, y.2.1))
    · exact Finset.sum_congr rfl fun k hk => by rw [if_pos hk]
    · simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
      exact (hsin n₁ hn₁ n₂ hn₂).symm
  have hparseval_lin : ∀ b : ℤ × ℤ → ℝ,
      ∫ y in unitSquare, ((∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) - u y) ^ 2 =
      (∫ y in unitSquare, u y ^ 2) - ∑ k ∈ posBox2D K, dirCoeff u k ^ 2 +
        ∑ k ∈ posBox2D K, (b k - dirCoeff u k) ^ 2 := fun b => by
    have hu2_int : IntegrableOn (fun y => u y ^ 2) unitSquare volume :=
      ((continuous_dirPullback 0 (0, 0) L f).pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hlin_int : IntegrableOn (fun y => (∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) ^ 2) unitSquare volume :=
      ((continuous_finsetSum (posBox2D K) fun k _ => continuous_const.mul (continuous_sin2D _)).pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hcr_int : IntegrableOn (fun y => (∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) * u y) unitSquare volume :=
      ((continuous_finsetSum (posBox2D K) fun k _ => continuous_const.mul (continuous_sin2D _)).mul
        (continuous_dirPullback 0 (0, 0) L f)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsq_sum : ∫ y in unitSquare, (∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) ^ 2 = ∑ k ∈ posBox2D K, b k ^ 2 := by
      have hexp : ∀ y, (∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) ^ 2 =
          ∑ j ∈ posBox2D K, ∑ k ∈ posBox2D K, (b j * b k) * (sin2D (j.1.toNat, j.2.toNat) y * sin2D (k.1.toNat, k.2.toNat) y) := fun y => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hexp]
      have hjk : ∀ j k : ℤ × ℤ, IntegrableOn (fun y => (b j * b k) * (sin2D (j.1.toNat, j.2.toNat) y * sin2D (k.1.toNat, k.2.toNat) y)) unitSquare volume := fun j k =>
        (continuous_const.mul ((continuous_sin2D _).mul (continuous_sin2D _))).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [integral_finsetSum (μ := volume.restrict unitSquare) (posBox2D K) fun j _ => integrable_finsetSum _ fun k _ => hjk j k]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [integral_finsetSum (μ := volume.restrict unitSquare) (posBox2D K) fun k _ => hjk j k]
      have hjpos : 1 ≤ j.1.toNat ∧ 1 ≤ j.2.toNat := by simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hj; omega
      have hinner : ∀ k ∈ posBox2D K,
          ∫ y in unitSquare, (b j * b k) * (sin2D (j.1.toNat, j.2.toNat) y * sin2D (k.1.toNat, k.2.toNat) y) =
            if j = k then b j ^ 2 else 0 := fun k hk => by
        have hkpos : 1 ≤ k.1.toNat ∧ 1 ≤ k.2.toNat := by simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk; omega
        rw [integral_const_mul, integral_unitSquare_sin2D_mul hjpos.1 hjpos.2 hkpos.1 hkpos.2]
        have heq : ((j.1.toNat, j.2.toNat) = (k.1.toNat, k.2.toNat)) ↔ j = k := by
          simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hj hk
          constructor
          · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (by omega) (by omega)
          · rintro rfl; rfl
        by_cases hjk_eq : j = k
        · subst hjk_eq; simp [sq]
        · rw [if_neg (mt heq.mp hjk_eq), if_neg hjk_eq, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single j (fun k _ hk => if_neg (Ne.symm hk)) (fun h => absurd hj h), if_pos rfl]
    have hcr_sum : ∫ y in unitSquare, (∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) * u y = ∑ k ∈ posBox2D K, b k * dirCoeff u k := by
      have hexp : ∀ y, (∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) * u y =
          ∑ k ∈ posBox2D K, b k * (u y * sin2D (k.1.toNat, k.2.toNat) y) := fun y => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hexp]
      rw [integral_finsetSum (μ := volume.restrict unitSquare) (posBox2D K)
        (f := fun k y => b k * (u y * sin2D (k.1.toNat, k.2.toNat) y)) fun k _ =>
        (continuous_const.mul ((continuous_dirPullback 0 (0, 0) L f).mul (continuous_sin2D _))).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)]
      exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; rfl
    have hexp2 : (fun y => ((∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) - u y) ^ 2) =
        fun y => ((∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) ^ 2 -
          2 * ((∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) * u y)) + u y ^ 2 := funext fun _ => by ring
    have hsub_int : IntegrableOn (fun y => (∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) ^ 2 -
        2 * ((∑ k ∈ posBox2D K, b k * sin2D (k.1.toNat, k.2.toNat) y) * u y)) unitSquare volume :=
      hlin_int.sub (hcr_int.const_mul 2)
    rw [hexp2, integral_add hsub_int hu2_int,
      integral_sub hlin_int (hcr_int.const_mul 2), integral_const_mul, hsq_sum, hcr_sum]
    have halg : ∑ k ∈ posBox2D K, (b k - dirCoeff u k) ^ 2 =
        ∑ k ∈ posBox2D K, b k ^ 2 - 2 * ∑ k ∈ posBox2D K, b k * dirCoeff u k + ∑ k ∈ posBox2D K, dirCoeff u k ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    linarith
  have hproj_le : ∫ y in unitSquare, (dirPartialSum K u y - u y) ^ 2 ≤ ∫ y in unitSquare, (Q y - u y) ^ 2 := by
    have h1 := hparseval_lin (dirCoeff u)
    have h2 := hparseval_lin c
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, add_zero] at h1
    change ∫ y in unitSquare, (∑ k ∈ posBox2D K, dirCoeff u k * sin2D (k.1.toNat, k.2.toNat) y - u y) ^ 2 ≤ _
    rw [h1, h2]; linarith [Finset.sum_nonneg (s := posBox2D K) fun k _ => sq_nonneg (c k - dirCoeff u k)]
  have hQ_le : ∫ y in unitSquare, (Q y - u y) ^ 2 ≤ ε / 2 := by
    have hQ_int : IntegrableOn (fun y => (Q y - u y) ^ 2) unitSquare volume :=
      (((continuous_finsetSum (posBox2D K) fun k _ => continuous_const.mul (continuous_sin2D _)).sub
        (continuous_dirPullback 0 (0, 0) L f)).pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hpt : ∀ y ∈ unitSquare, (Q y - u y) ^ 2 ≤ ε / 2 := fun y hy => by
      let yp : UnitInt × UnitInt := (⟨y.1, hy.1⟩, ⟨y.2, hy.2⟩)
      have hH_mul : H yp * (Real.sin (Real.pi * y.1) * Real.sin (Real.pi * y.2)) = u y := by
        dsimp only [H, yp]; split_ifs with hint
        · have hne : Real.sin (Real.pi * y.1) * Real.sin (Real.pi * y.2) ≠ 0 :=
            mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hint.1) (by nlinarith [Real.pi_pos, hint.2.1])).ne'
              (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hint.2.2.1) (by nlinarith [Real.pi_pos, hint.2.2.2])).ne'
          exact div_mul_cancel₀ _ hne
        · rw [zero_mul]; symm; refine hu_zero_near y ?_
          have h1 : y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1 := by
            by_contra h; push Not at h
            exact hint ⟨lt_of_le_of_ne hy.1.1 (Ne.symm h.1), lt_of_le_of_ne hy.1.2 h.2.1,
              lt_of_le_of_ne hy.2.1 (Ne.symm h.2.2.1), lt_of_le_of_ne hy.2.2 h.2.2.2⟩
          rcases h1 with h | h | h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (Or.inl (by linarith))
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
          · exact Or.inr (Or.inr (Or.inr (by linarith)))
      have hdiff : |Q y - u y| ≤ Real.sqrt (ε / 2) := by
        rw [show Q y = p yp * (Real.sin (Real.pi * y.1) * Real.sin (Real.pi * y.2)) from hQ_eq yp,
          ← hH_mul, ← sub_mul, abs_mul]
        have hd : |p yp - H yp| < Real.sqrt (ε / 2) := by simpa [Real.norm_eq_abs] using hp_dist yp
        have hsin1 : |Real.sin (Real.pi * y.1) * Real.sin (Real.pi * y.2)| ≤ 1 := by
          rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
        exact (mul_le_of_le_one_right (abs_nonneg _) hsin1).trans hd.le
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (Real.sq_sqrt (half_pos hε).le)
    calc ∫ y in unitSquare, (Q y - u y) ^ 2
        ≤ ∫ _ in unitSquare, (ε / 2 : ℝ) :=
          setIntegral_mono_on hQ_int (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            measurableSet_unitSquare hpt
      _ = ε / 2 := by rw [setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_smul]
  linarith

private lemma integral_mul_abs_le_sqrt_mul_sqrt {μ : Measure (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hf2 : Integrable (fun x => (f x) ^ 2) μ) (hg2 : Integrable (fun x => (g x) ^ 2) μ)
    (hfg : Integrable (fun x => |f x * g x|) μ) :
    ∫ x, |f x * g x| ∂μ ≤ Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  set A := ∫ x, (f x) ^ 2 ∂μ
  set B := ∫ x, (g x) ^ 2 ∂μ
  set C := ∫ x, |f x * g x| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t => by
    have hpt : ∀ x, (t * |f x| - |g x|) ^ 2 = (t ^ 2 * (f x) ^ 2 - 2 * t * |f x * g x|) + (g x) ^ 2 := fun x => by
      rw [sub_sq, mul_pow, sq_abs, sq_abs, abs_mul]; ring
    have hi : Integrable (fun x => t ^ 2 * (f x) ^ 2 - 2 * t * |f x * g x|) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    have hnn : 0 ≤ ∫ x, (t * |f x| - |g x|) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    simp_rw [hpt] at hnn
    rw [integral_add hi hg2, integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt; rw [hA0, zero_mul] at hgt
      have hCp : 0 < C := lt_of_le_of_ne hC (fun h => by rw [← h] at hgt; norm_num at hgt)
      have := hquad ((B + 1) / (2 * C)); rw [hA0] at this
      have heq : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCp.ne']
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hquad (C / A)
      have heq : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by field_simp [hAp.ne']; ring
      rw [heq, div_nonneg_iff] at this
      rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hC2
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

/-- General Parseval pairing `∑_{k ∈ posBox2D K} dirCoeff (dirPullback f) k * dirCoeff v k → ∫ dirPullback f * v`
for any `v ∈ L²([0, 1]²)`. -/
theorem tendsto_sum_dirCoeff_mul_L2 {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    (f : TestFnR2) (hf : f.SupportedIn R) {v : ℝ × ℝ → ℝ} (hv_meas : Measurable v)
    (hv_int : IntegrableOn v unitSquare volume) (hv_sq : IntegrableOn (fun y => (v y) ^ 2) unitSquare volume) :
    Tendsto (fun K => ∑ k ∈ posBox2D K, dirCoeff (dirPullback 0 (0, 0) L f) k * dirCoeff v k)
      atTop (nhds (∫ y in unitSquare, dirPullback 0 (0, 0) L f y * v y)) := by
  let u : ℝ × ℝ → ℝ := dirPullback 0 (0, 0) L f
  have hsum_eq : ∀ K : ℕ, ∑ k ∈ posBox2D K, dirCoeff u k * dirCoeff v k =
      ∫ y in unitSquare, dirPartialSum K u y * v y := fun K => by
    unfold dirPartialSum
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum (μ := volume.restrict unitSquare) (posBox2D K)
      (f := fun k y => dirCoeff u k * sin2D (k.1.toNat, k.2.toNat) y * v y) fun k _ =>
      (hv_int.norm.const_mul (|dirCoeff u k| * 2)).mono'
        (((continuous_const.mul (continuous_sin2D _)).measurable).mul hv_meas).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
          have h2 : |sin2D (k.1.toNat, k.2.toNat) y| ≤ 2 := abs_sin2D_le _ y
          have hnn : 0 ≤ |dirCoeff u k| * |v y| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
          nlinarith)]
    exact Finset.sum_congr rfl fun k _ => by
      rw [show (fun y => dirCoeff u k * sin2D (k.1.toNat, k.2.toNat) y * v y) =
        fun y => dirCoeff u k * (v y * sin2D (k.1.toNat, k.2.toNat) y) from funext fun _ => by ring, integral_const_mul]; rfl
  have huv_int : IntegrableOn (fun y => u y * v y) unitSquare volume :=
    (hv_int.norm.const_mul f.supNorm).mono' ((measurable_dirPullback 0 (0, 0) L f).mul hv_meas).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_dirPullback_le 0 (0, 0) L f y) (abs_nonneg _))
  have hbound : ∀ K : ℕ, |(∑ k ∈ posBox2D K, dirCoeff u k * dirCoeff v k) - ∫ y in unitSquare, u y * v y| ≤
      Real.sqrt (∫ y in unitSquare, (dirPartialSum K u y - u y) ^ 2) * Real.sqrt (∫ y in unitSquare, (v y) ^ 2) := fun K => by
    have hP_cont : Continuous (dirPartialSum K u) :=
      continuous_finsetSum (posBox2D K) fun k _ => continuous_const.mul (continuous_sin2D _)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hP_cont.continuousOn
    have hP_int : IntegrableOn (fun y => dirPartialSum K u y * v y) unitSquare volume :=
      (hv_int.norm.const_mul (max C 0)).mono' (hP_cont.measurable.mul hv_meas).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hC y hy : |dirPartialSum K u y| ≤ C).trans (le_max_left _ _)) (abs_nonneg _))
    rw [hsum_eq K, ← integral_sub hP_int huv_int]
    have hrew : (fun y => dirPartialSum K u y * v y - u y * v y) = fun y => (dirPartialSum K u y - u y) * v y :=
      funext fun _ => by ring
    rw [hrew]
    have hdiff2 : IntegrableOn (fun y => (dirPartialSum K u y - u y) ^ 2) unitSquare volume :=
      ((hP_cont.sub (continuous_dirPullback 0 (0, 0) L f)).pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hprod_abs : IntegrableOn (fun y => |(dirPartialSum K u y - u y) * v y|) unitSquare volume :=
      (hP_int.sub huv_int).norm.congr (Eventually.of_forall fun y => by
        dsimp only [Pi.sub_apply]; rw [Real.norm_eq_abs, sub_mul])
    exact (abs_integral_le_integral_abs).trans (integral_mul_abs_le_sqrt_mul_sqrt hdiff2 hv_sq hprod_abs)
  rw [Metric.tendsto_atTop]
  have hlim0 : Tendsto (fun K => Real.sqrt (∫ y in unitSquare, (dirPartialSum K u y - u y) ^ 2) *
      Real.sqrt (∫ y in unitSquare, (v y) ^ 2)) atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp (tendsto_dirPartialSum_L2 hL R hLR f hf)).mul_const
      (Real.sqrt (∫ y in unitSquare, (v y) ^ 2))
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
  refine ⟨K₀, fun K hK => ?_⟩
  rw [Real.dist_eq]
  have hlt := hK₀ K hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hlt
  exact (hbound K).trans_lt hlt

/-- Exact Parseval identity on `(-L/2, L/2)²` for two smooth test functions supported in `[-R, R)²`. -/
theorem tendsto_sum_dirCoeff_mul {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    (f g : TestFnR2) (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    Tendsto (fun K => L ^ 2 * ∑ k ∈ posBox2D K,
        dirCoeff (dirPullback 0 (0, 0) L f) k * dirCoeff (dirPullback 0 (0, 0) L g) k)
      atTop (nhds (TestFnR2.l2Inner f g)) := by
  rw [← integral_dirPullback_mul_eq_l2Inner hL R hLR f g hf hg]
  exact (tendsto_sum_dirCoeff_mul_L2 hL R hLR f hf (measurable_dirPullback 0 (0, 0) L g)
    (integrableOn_dirPullback 0 (0, 0) L g).1 (integrableOn_dirPullback 0 (0, 0) L g).2).const_mul (L ^ 2)

end

end SymmetryPhysics.QFT2D.Phi42D
