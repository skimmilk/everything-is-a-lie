/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Matrix.Basic

/-!
# Shared Algebraic, Combinatorial, and Analytic Helpers for Dirac `η`-Invariants

Provides reusable primitives shared across the spherical and lens-space Dirac `η`-invariant modules:
1. Multi-index degree simplices `degN n k` and their cardinality `C(k + n, n)`.
2. Explicit `2×2` Euclidean Pauli / quaternion blocks `sigmaBlock`, `sigmaBarBlock` and their
   Clifford anticommutation identities `sigma_anticomm` for `Cl(4)` and `Cl(5)`.
3. Signed complex and Kramers-halved spectral asymmetries (`finrankAsym`, `halfFinrankAsym`) and
   a uniform Abel limit lemma (`tendsto_abel_one_add_pow`) on `(1 + t)⁻ᵖ`.
4. Equivariant trace additivity (`trace_ker_add_codomain`), product trace (`trace_prodMap_eq`),
   kernel invariance (`ker_inv_of_eq`), and top-submodule restriction (`trace_ker_eq_top`).
-/

noncomputable section
namespace SymmetryPhysics.Topology.DiracEtaHelpers
open Complex Real Filter _root_.Topology Matrix BigOperators

/-! ## 1. Degree-`k` Multi-Index Simplices -/

/-- The finite set of `(n + 1)`-tuples of natural numbers summing to `k`. -/
def degN (n k : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (k + 1)).filter fun d => ∑ i, d i = k

lemma mem_degN_iff {n k : ℕ} {d : Fin (n + 1) → ℕ} : d ∈ degN n k ↔ ∑ i, d i = k := by
  simp only [degN, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma sum_choose_hockey (n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose (j + n) n = Nat.choose (k + n + 1) (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + n + 1 = (k + n + 1) + 1 by omega,
      Nat.choose_succ_succ (k + n + 1) n, show k + 1 + n = k + n + 1 by omega, add_comm]

lemma card_degN (n k : ℕ) : (degN n k).card = Nat.choose (k + n) n := by
  induction n generalizing k with
  | zero =>
    rw [show degN 0 k = {fun _ : Fin 1 => k} by
        ext d; simp only [mem_degN_iff, Finset.mem_singleton]
        exact ⟨fun h => funext fun i => by fin_cases i; simpa using h, fun h => by subst h; simp⟩,
      Finset.card_singleton, Nat.choose_zero_right]
  | succ n ih =>
    let snocN : ℕ → (Fin (n + 1) → ℕ) → (Fin (n + 2) → ℕ) := fun m f => Fin.snoc (α := fun _ => ℕ) f m
    have hpart : degN (n + 1) k = (Finset.range (k + 1)).biUnion fun m => (degN n (k - m)).image (snocN m) := by
      ext d; simp only [mem_degN_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      refine ⟨fun hd => ⟨d (Fin.last (n + 1)),
        by have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last (n + 1))); omega,
        Fin.init d, by rw [Fin.sum_univ_castSucc] at hd; change ∑ i : Fin (n + 1), d i.castSucc = k - d (Fin.last (n + 1)); omega,
        Fin.snoc_init_self d⟩,
        fun ⟨m, hm, f, hf, hEq⟩ => by
          subst hEq; rw [Fin.sum_univ_castSucc]; simp only [snocN, Fin.snoc_castSucc, Fin.snoc_last]; omega⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) fun m => (degN n (k - m)).image (snocN m) :=
      fun m₁ _ m₂ _ hne => by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
        have := congrFun hEq (Fin.last (n + 1)); simp [snocN] at this; exact hne this.symm
    rw [hpart, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun m _ => Finset.card_image_of_injective _ fun f g h =>
        funext fun i => by simpa [snocN] using congrFun h (Fin.castSucc i),
      Finset.sum_congr rfl fun m _ => ih (k - m),
      show ∑ m ∈ Finset.range (k + 1), Nat.choose (k - m + n) n =
        ∑ m ∈ Finset.range (k + 1), Nat.choose (k + 1 - 1 - m + n) n from rfl,
      Finset.sum_range_reflect (fun j => Nat.choose (j + n) n) (k + 1), sum_choose_hockey]
    rfl

/-! ## 2. `2×2` Euclidean Pauli / Quaternion Blocks for `Cl(4)` and `Cl(5)` -/

/-- Off-diagonal `2×2` blocks `σ_μ = (I₂, iσ₁, iσ₂, iσ₃)` for Euclidean `Cl(4)` and `Cl(5)`. -/
def sigmaBlock : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, I; I, 0]
  | 2 => !![0, 1; -1, 0]
  | 3 => !![I, 0; 0, -I]

/-- Conjugate off-diagonal `2×2` blocks `σ̄_μ = (I₂, -iσ₁, -iσ₂, -iσ₃)`. -/
def sigmaBarBlock : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, -I; -I, 0]
  | 2 => !![0, -1; 1, 0]
  | 3 => !![-I, 0; 0, I]

lemma sigma_anticomm (μ ν : Fin 4) :
    sigmaBlock μ * sigmaBarBlock ν + sigmaBlock ν * sigmaBarBlock μ = (if μ = ν then (2 : ℂ) else 0) • 1 ∧
    sigmaBarBlock μ * sigmaBlock ν + sigmaBarBlock ν * sigmaBlock μ = (if μ = ν then (2 : ℂ) else 0) • 1 := by
  constructor <;> (fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigmaBlock, sigmaBarBlock] <;> ring_nf)

/-! ## 3. Spectral Asymmetry Differences & Abel Limit Helper -/

/-- Signed complex spectral asymmetry from positive and negative eigenspace dimensions. -/
def finrankAsym (pos neg : ℕ) : ℂ := (pos : ℂ) - (neg : ℂ)

/-- Kramers-halved spectral asymmetry from even positive and negative eigenspace dimensions. -/
def halfFinrankAsym (pos neg : ℕ) : ℂ := ((pos / 2 : ℕ) : ℂ) - ((neg / 2 : ℕ) : ℂ)

lemma halfFinrankAsym_eq_half {pos neg : ℕ} (hp : Even pos) (hn : Even neg) :
    halfFinrankAsym pos neg = finrankAsym pos neg / 2 := by
  obtain ⟨m₁, hm₁⟩ := hp
  obtain ⟨m₂, hm₂⟩ := hn
  rw [halfFinrankAsym, finrankAsym, hm₁, hm₂,
    show (m₁ + m₁) / 2 = m₁ by omega, show (m₂ + m₂) / 2 = m₂ by omega]
  push_cast; ring

lemma ioo_mem_nhdsWithin_Iio : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
  rw [show Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 by ext x; simp [and_comm]]
  exact inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds zero_lt_one)

lemma tendsto_abel_one_add_pow (f : ℕ → ℂ) (c : ℂ) (p d : ℕ)
    (hsum : ∀ {t : ℝ}, |t| < 1 → HasSum (fun k : ℕ => f k * (t : ℂ) ^ k) (c / (1 + (t : ℂ)) ^ p)) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, f k * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / (2 : ℂ) ^ p)) ∧
    Tendsto (fun t : ℝ => ∑' k : ℕ, f k * (t : ℂ) ^ (k + d)) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / (2 : ℂ) ^ p)) := by
  have hbase : Tendsto (fun t : ℝ => c / (1 + (t : ℂ)) ^ p) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / (2 : ℂ) ^ p)) := by
    have hcont : ContinuousAt (fun t : ℝ => c / (1 + (t : ℂ)) ^ p) 1 :=
      continuousAt_const.div ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).pow p)
        (pow_ne_zero p (by norm_num))
    simpa [show (1 + (1 : ℂ)) = (2 : ℂ) by norm_num] using hcont.continuousWithinAt.tendsto
  refine ⟨hbase.congr' (by
    filter_upwards [ioo_mem_nhdsWithin_Iio] with t ⟨ht0, ht1⟩
    exact (hsum (abs_lt.mpr ⟨by linarith, ht1⟩)).tsum_eq.symm), ?_⟩
  have hmul : Tendsto (fun t : ℝ => (c / (1 + (t : ℂ)) ^ p) * (t : ℂ) ^ d)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (c / (2 : ℂ) ^ p)) := by
    simpa using hbase.mul ((Complex.continuous_ofReal.continuousAt.pow d).continuousWithinAt.tendsto)
  exact hmul.congr' (by
    filter_upwards [ioo_mem_nhdsWithin_Iio] with t ⟨ht0, ht1⟩
    have hs := (hsum (abs_lt.mpr ⟨by linarith, ht1⟩)).mul_right ((t : ℂ) ^ d)
    rw [show (fun k : ℕ => f k * (t : ℂ) ^ k * (t : ℂ) ^ d) = fun k : ℕ => f k * (t : ℂ) ^ (k + d)
      from funext fun k => by rw [pow_add, mul_assoc]] at hs
    exact hs.tsum_eq.symm)

/-! ## 4. Equivariant Trace Additivity on Surjective Linear Maps -/

lemma ker_inv_of_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {D : V →ₗ[ℂ] W} {gV : V →ₗ[ℂ] V} {gW : W →ₗ[ℂ] W} (heq : D.comp gV = gW.comp D) :
    ∀ x ∈ LinearMap.ker D, gV x ∈ LinearMap.ker D := fun x hx => by
  rw [LinearMap.mem_ker] at hx ⊢
  have h := LinearMap.congr_fun heq x
  simp only [LinearMap.comp_apply] at h
  rw [h, hx, map_zero]

lemma trace_prodMap_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (f : V →ₗ[ℂ] V) (g : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ (V × W) (LinearMap.prodMap f g) = LinearMap.trace ℂ V f + LinearMap.trace ℂ W g := by
  let bV := Module.finBasis ℂ V; let bW := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ (bV.prod bW), LinearMap.trace_eq_matrix_trace ℂ bV,
    LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]

lemma trace_ker_add_codomain {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (D : V →ₗ[ℂ] W) (hD : Function.Surjective D)
    (TV : V →ₗ[ℂ] V) (TW : W →ₗ[ℂ] W) (hcomm : D.comp TV = TW.comp D)
    (hinv : ∀ x ∈ LinearMap.ker D, TV x ∈ LinearMap.ker D) :
    LinearMap.trace ℂ (LinearMap.ker D) (TV.restrict hinv) + LinearMap.trace ℂ W TW =
      LinearMap.trace ℂ V TV := by
  obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hsy : ∀ y : W, D (s y) = y := fun y => by simpa using LinearMap.congr_fun hs y
  let e : (LinearMap.ker D × W) ≃ₗ[ℂ] V :=
    { toFun := fun p => p.1.1 + s p.2
      invFun := fun v => (⟨v - s (D v), by rw [LinearMap.mem_ker, map_sub, hsy, sub_self]⟩, D v)
      left_inv := fun ⟨⟨x, hx⟩, y⟩ => by
        rw [LinearMap.mem_ker] at hx; exact Prod.ext (Subtype.ext (by simp [hx, hsy])) (by simp [hx, hsy])
      right_inv := fun _ => by simp
      map_add' := fun _ _ => by simp; abel
      map_smul' := fun _ _ => by simp }
  rw [(LinearMap.trace_conj' TV e.symm).symm]
  let bK := Module.finBasis ℂ (LinearMap.ker D); let bW := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ (bK.prod bW), LinearMap.trace_eq_matrix_trace ℂ bK,
    LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · have hD0 : D (TV (bK i).1) = 0 := hinv _ (bK i).2
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, Module.Basis.prod_repr_inl,
      show e (bK i, 0) = (bK i).1 by simp [e],
      show (e.symm (TV (bK i).1)).1 = TV.restrict hinv (bK i) from Subtype.ext (by simp [e, hD0])]
  · have hDs : D (TV (s (bW j))) = TW (bW j) := by
      have h1 := LinearMap.congr_fun hcomm (s (bW j)); simp only [LinearMap.comp_apply] at h1; rw [h1, hsy]
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, e, hDs, Module.Basis.prod_repr_inr]

lemma trace_ker_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {K : Submodule ℂ V} (hK : K = ⊤) (g : V →ₗ[ℂ] V) (hinv : ∀ x ∈ K, g x ∈ K) :
    LinearMap.trace ℂ K (g.restrict hinv) = LinearMap.trace ℂ V g := by
  let e : K ≃ₗ[ℂ] V := (LinearEquiv.ofEq _ _ hK).trans Submodule.topEquiv
  have hc := LinearMap.trace_conj' (g.restrict hinv) e
  rw [show e.conj (g.restrict hinv) = g by ext; rfl] at hc
  exact hc.symm

/-! ### Sanity Checks -/

example : (degN 2 3).card = 10 ∧ (degN 4 2).card = 15 ∧
    sigmaBlock 0 * sigmaBarBlock 0 = 1 ∧ halfFinrankAsym 8 4 = 2 := by
  refine ⟨by rw [card_degN]; decide, by rw [card_degN]; decide,
    by ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaBlock, sigmaBarBlock],
    by rw [halfFinrankAsym]; norm_num⟩

end SymmetryPhysics.Topology.DiracEtaHelpers
