/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator
import EverythingIsALie.Lie.Anomalies.HighestWeightAnomalyIndices
import EverythingIsALie.Lie.Representations.WeylDimensionFormula

/-!
# Bounded Dominant-Weight Enumeration Up to a Dimension Cutoff

Proves Dynkin-label upper bounds from the Weyl dimension expression and builds a provably sound,
complete, duplicate-free, branch-and-bound dominant-weight enumerator up to any dimension cutoff `D`:
1. Universal root-system bound `⟨μ, α^∨⟩ + 1 ≤ weylDim b μ` for any finite reduced crystallographic
   `RootPairing` over an ordered field `F`.
2. `SU(N)` partition cutoff `a_i + 1 ≤ suWeylDim N λ` and monotonicity of `suWeylDim` in every
   Dynkin label, making branch-and-bound pruning provably complete.
3. Computable `SU(N)` enumerator (`enumerateSUDominantWeightsUpToDim`) using pure-`ℕ` Weyl
   numerator/denominator arithmetic, proved sound, complete, and duplicate-free.
4. Automatic pool-free anomaly calculator (`enumerateSUProductSpectraUpToDim`) for `SU`-product
   reductive groups, plus kernel-checked completions for `SU(2)`, `SU(3)`, and `SU(5)`.
-/

namespace EverythingIsALie.Gauge.BoundedWeightEnumerator

open scoped BigOperators
open RootPairing
open EverythingIsALie.Gauge.CertifiedAnomalyEnumerator EverythingIsALie.Gauge.CertifiedReductive
open EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Lie.WeylDimension

/-! ### 1. Universal Abstract Root-System Dynkin-Label Bound -/
section AbstractRootBound
variable {ι F M N : Type*} [Fintype ι] [DecidableEq ι] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  {P : RootPairing ι F M N} [P.IsCrystallographic] [P.IsReduced]

/-- For any finite reduced crystallographic root pairing over an ordered field, dominant integral
weight `μ`, and simple root `α ∈ b.support`, `⟨μ, α^∨⟩ + 1 ≤ weylDim b μ`. -/
theorem dynkin_label_add_one_le_weylDim {b : P.Base} {μ : M} (hμ : IsDominantIntegral b μ)
    {α : ι} (hα : α ∈ b.support) : P.toLinearMap μ (P.coroot α) + 1 ≤ weylDim b μ := by
  unfold weylDim; rw [← Finset.mul_prod_erase (posRoots b) _ (support_subset_posRoots b hα)]
  have hα_fac : P.toLinearMap (μ + weylRho b) (P.coroot α) / P.toLinearMap (weylRho b) (P.coroot α) =
      P.toLinearMap μ (P.coroot α) + 1 := by rw [map_add, LinearMap.add_apply, weylRho_pairing_simple hα, div_one]
  have hα_nn : (0 : F) ≤ P.toLinearMap μ (P.coroot α) + 1 := by obtain ⟨n, hn⟩ := hμ α hα; rw [hn]; positivity
  have hrest : (1 : F) ≤ ∏ i ∈ (posRoots b).erase α,
      P.toLinearMap (μ + weylRho b) (P.coroot i) / P.toLinearMap (weylRho b) (P.coroot i) :=
    Finset.one_le_prod fun i hi => by
      have hi' := Finset.mem_of_mem_erase hi
      obtain ⟨m, hm⟩ := dominantIntegral_pairing_pos_nat hμ hi'
      obtain ⟨hρ, hge⟩ := weylRho_pairing_pos_eq_height hi'
      have hρpos : (0 : F) < P.toLinearMap (weylRho b) (P.coroot i) := by rw [hρ]; exact Int.cast_pos.mpr (by lia)
      rw [one_le_div hρpos, map_add, LinearMap.add_apply, hm]; linarith [Nat.cast_nonneg (α := F) m]
  rw [hα_fac]; simpa using mul_le_mul_of_nonneg_left hrest hα_nn

/-- Corollary: if `weylDim b μ ≤ D` and `⟨μ, α^∨⟩ = n`, then `n < D`. -/
theorem dynkin_label_lt_of_weylDim_le {b : P.Base} {μ : M} (hμ : IsDominantIntegral b μ)
    {α : ι} (hα : α ∈ b.support) {n D : ℕ} (hn : P.toLinearMap μ (P.coroot α) = (n : F))
    (hD : weylDim b μ ≤ (D : F)) : n < D :=
  Nat.cast_le.mp (by simpa using le_trans (hn ▸ dynkin_label_add_one_le_weylDim hμ hα) hD : ((n + 1 : ℕ) : F) ≤ D)
end AbstractRootBound

/-! ### 2. `SU(N)` Exact Partition / Dynkin-Label Cutoff Bounds -/

/-- Canonical dominant `SU(N)` partition: weakly decreasing with `λ_{N-1} = 0`. -/
def IsDominantSUPartition (N : ℕ) (lam : Fin N → ℕ) : Prop :=
  Antitone lam ∧ (∀ h : 0 < N, lam ⟨N - 1, by omega⟩ = 0)
private lemma suWeylDim_eq_prod_div (N : ℕ) (lam : Fin N → ℕ) :
    suWeylDim N lam = ∏ p ∈ suPosPairs N, (shiftedWeight N lam p.1 - shiftedWeight N lam p.2) / ((p.2 : ℚ) - (p.1 : ℚ)) := by
  unfold suWeylDim; rw [Finset.prod_div_distrib]
/-- For every `Antitone` partition and positive pair `p ∈ suPosPairs N`, each Weyl factor is `≥ 1`. -/
theorem one_le_suWeylDim_factor {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) {p : Fin N × Fin N} (hp : p ∈ suPosPairs N) :
    (1 : ℚ) ≤ (shiftedWeight N lam p.1 - shiftedWeight N lam p.2) / ((p.2 : ℚ) - (p.1 : ℚ)) := by
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hden : (0 : ℚ) < (p.2 : ℚ) - (p.1 : ℚ) := by have : (p.1.1 : ℚ) < (p.2.1 : ℚ) := Nat.cast_lt.mpr hlt; linarith
  have hle : (lam p.2 : ℚ) ≤ (lam p.1 : ℚ) := Nat.cast_le.mpr (hlam hlt.le)
  rw [one_le_div hden]; unfold shiftedWeight; linarith
/-- Every dominant `SU(N)` partition satisfies `1 ≤ suWeylDim N lam`. -/
theorem one_le_suWeylDim {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) : (1 : ℚ) ≤ suWeylDim N lam := by
  rw [suWeylDim_eq_prod_div]; exact Finset.one_le_prod fun _ hp => one_le_suWeylDim_factor hlam hp
/-- For any dominant `SU(N)` partition `λ` and adjacent index `i + 1 < N`,
`((λ_i - λ_{i+1}) : ℚ) + 1 ≤ suWeylDim N λ`. -/
theorem su_adj_dynkin_add_one_le_suWeylDim {N : ℕ} {lam : Fin N → ℕ}
    (hlam : IsDominantSUPartition N lam) {i : ℕ} (hi : i + 1 < N) :
    ((lam ⟨i, by omega⟩ - lam ⟨i + 1, by omega⟩ : ℕ) : ℚ) + 1 ≤ suWeylDim N lam := by
  let p₀ : Fin N × Fin N := (⟨i, by omega⟩, ⟨i + 1, hi⟩)
  have hp₀ : p₀ ∈ suPosPairs N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)⟩
  rw [suWeylDim_eq_prod_div, ← Finset.mul_prod_erase (suPosPairs N) _ hp₀]
  have hle : lam ⟨i + 1, hi⟩ ≤ lam ⟨i, by omega⟩ := hlam.1 (Fin.mk_le_mk.mpr (by omega))
  have hfac : (shiftedWeight N lam p₀.1 - shiftedWeight N lam p₀.2) / ((p₀.2 : ℚ) - (p₀.1 : ℚ)) =
      ((lam ⟨i, by omega⟩ - lam ⟨i + 1, hi⟩ : ℕ) : ℚ) + 1 := by
    simp only [p₀, shiftedWeight, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]; ring
  have hrest : (1 : ℚ) ≤ ∏ p ∈ (suPosPairs N).erase p₀,
      (shiftedWeight N lam p.1 - shiftedWeight N lam p.2) / ((p.2 : ℚ) - (p.1 : ℚ)) :=
    Finset.one_le_prod fun p hp => one_le_suWeylDim_factor hlam.1 (Finset.mem_of_mem_erase hp)
  rw [hfac]; have hnn : (0 : ℚ) ≤ ((lam ⟨i, by omega⟩ - lam ⟨i + 1, hi⟩ : ℕ) : ℚ) + 1 := by positivity
  simpa using mul_le_mul_of_nonneg_left hrest hnn
/-- Dynkin-label cutoff corollary: if `suWeylDim N lam ≤ D`, then every Dynkin label satisfies `a_i < D` (and `a_i ≤ D - 1` when `1 ≤ D`). -/
theorem su_dynkin_label_le_of_dim_le {N D : ℕ} {lam : Fin N → ℕ}
    (hlam : IsDominantSUPartition N lam) {i : ℕ} (hi : i + 1 < N) (hdim : suWeylDim N lam ≤ (D : ℚ)) :
    lam ⟨i, by omega⟩ - lam ⟨i + 1, by omega⟩ < D ∧ (1 ≤ D → lam ⟨i, by omega⟩ - lam ⟨i + 1, by omega⟩ ≤ D - 1) := by
  have hle : ((lam ⟨i, by omega⟩ - lam ⟨i + 1, hi⟩ : ℕ) : ℚ) + 1 ≤ D := le_trans (su_adj_dynkin_add_one_le_suWeylDim hlam hi) hdim
  have hlt : lam ⟨i, by omega⟩ - lam ⟨i + 1, hi⟩ < D := Nat.cast_le.mp (by push_cast; exact hle)
  exact ⟨hlt, fun _ => by omega⟩

/-! ### 3. Dynkin-Label / Partition Bijection and Pure-`ℕ` Weyl Dimension -/

/-- Suffix-sum partition `λ_i = ∑_{k ≥ i} a_k` (`λ_{N-1} = 0`) associated to Dynkin labels `a`. -/
def partitionOfDynkin (N : ℕ) (a : Fin (N - 1) → ℕ) : Fin N → ℕ :=
  fun i => ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1), a k
/-- Dynkin labels `a_k = λ_k - λ_{k+1}` extracted from a partition `λ : Fin N → ℕ`. -/
def dynkinOfPartition (N : ℕ) (lam : Fin N → ℕ) : Fin (N - 1) → ℕ :=
  fun k => lam ⟨k.1, by omega⟩ - lam ⟨k.1 + 1, by omega⟩
/-- Canonical length-`N` `HighestWeight` corresponding to Dynkin labels `a : Fin (N - 1) → ℕ`. -/
def weightListOfDynkin (N : ℕ) (a : Fin (N - 1) → ℕ) : HighestWeight :=
  List.ofFn (fun i : Fin N => (partitionOfDynkin N a i : ℚ))
/-- A `HighestWeight` is canonical dominant for `SU(N)` iff it is the length-`N` rational cast of a dominant `SU(N)` partition. -/
def IsCanonicalSUDominantWeight (N : ℕ) (w : HighestWeight) : Prop :=
  ∃ lam : Fin N → ℕ, IsDominantSUPartition N lam ∧ w = List.ofFn (fun i : Fin N => (lam i : ℚ))
private lemma partitionOfDynkin_step (N : ℕ) (a : Fin (N - 1) → ℕ) (k : Fin (N - 1)) :
    partitionOfDynkin N a ⟨k.1, by omega⟩ = a k + partitionOfDynkin N a ⟨k.1 + 1, by omega⟩ := by
  unfold partitionOfDynkin
  have hset : Finset.univ.filter (fun m : Fin (N - 1) => k.1 ≤ m.1) =
      insert k (Finset.univ.filter (fun m : Fin (N - 1) => k.1 + 1 ≤ m.1)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
  rw [hset, Finset.sum_insert (by simp)]
theorem partitionOfDynkin_isDominant (N : ℕ) (a : Fin (N - 1) → ℕ) :
    IsDominantSUPartition N (partitionOfDynkin N a) := by
  refine ⟨fun i j hij => Finset.sum_le_sum_of_subset fun k hk => ?_, fun hN => Finset.sum_eq_zero fun k hk => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact le_trans hij hk
  · have hk' : N - 1 ≤ k.1 := (Finset.mem_filter.mp hk).2; have := k.isLt; omega
theorem dynkinOfPartition_partitionOfDynkin (N : ℕ) (a : Fin (N - 1) → ℕ) :
    dynkinOfPartition N (partitionOfDynkin N a) = a := by
  ext k; simp [dynkinOfPartition, partitionOfDynkin_step]
theorem partitionOfDynkin_dynkinOfPartition (N : ℕ) {lam : Fin N → ℕ} (hlam : IsDominantSUPartition N lam) :
    partitionOfDynkin N (dynkinOfPartition N lam) = lam := by
  ext i
  suffices ∀ d (j : Fin N), N - 1 - j.1 = d → partitionOfDynkin N (dynkinOfPartition N lam) j = lam j from
    this (N - 1 - i.1) i rfl
  intro d; induction d with
  | zero =>
    intro j hj; have hlt := j.isLt; have hj_eq : j = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hj_eq, (partitionOfDynkin_isDominant N _).2 (by omega), hlam.2 (by omega)]
  | succ d ih =>
    intro j hj; have hlt := j.isLt; let k : Fin (N - 1) := ⟨j.1, by omega⟩
    have hj_eq : j = ⟨k.1, by omega⟩ := Fin.ext rfl
    have hnext := ih ⟨k.1 + 1, by omega⟩ (by dsimp [k]; omega)
    have hle : lam ⟨k.1 + 1, by omega⟩ ≤ lam ⟨k.1, by omega⟩ := hlam.1 (Fin.mk_le_mk.mpr (by omega))
    rw [hj_eq, partitionOfDynkin_step, hnext, dynkinOfPartition, Nat.sub_add_cancel hle]
/-- Explicit bijection between Dynkin-label tuples and dominant `SU(N)` partitions. -/
def dynkinPartitionEquiv (N : ℕ) : (Fin (N - 1) → ℕ) ≃ { lam : Fin N → ℕ // IsDominantSUPartition N lam } where
  toFun a := ⟨partitionOfDynkin N a, partitionOfDynkin_isDominant N a⟩
  invFun p := dynkinOfPartition N p.1
  left_inv a := dynkinOfPartition_partitionOfDynkin N a
  right_inv p := Subtype.ext (partitionOfDynkin_dynkinOfPartition N p.2)
theorem listToPartition_ofFn_nat {N : ℕ} (lam : Fin N → ℕ) :
    listToPartition N (List.ofFn (fun i : Fin N => (lam i : ℚ))) = lam := by
  ext i; simp [listToPartition, List.getD_eq_getElem?_getD, ratToNat]
theorem listToPartition_weightListOfDynkin (N : ℕ) (a : Fin (N - 1) → ℕ) :
    listToPartition N (weightListOfDynkin N a) = partitionOfDynkin N a :=
  listToPartition_ofFn_nat (partitionOfDynkin N a)

private lemma partitionOfDynkin_sub (N : ℕ) (a : Fin (N - 1) → ℕ) {i j : Fin N} (hij : i ≤ j) :
    partitionOfDynkin N a i - partitionOfDynkin N a j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1), a k := by
  have hunion : Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1) =
      Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1) ∪
      Finset.univ.filter (fun k : Fin (N - 1) => j.1 ≤ k.1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1))
      (Finset.univ.filter (fun k : Fin (N - 1) => j.1 ≤ k.1)) := by
    rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
  have hsum : partitionOfDynkin N a i =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (N - 1) => i.1 ≤ k.1 ∧ k.1 < j.1), a k) +
      partitionOfDynkin N a j := by unfold partitionOfDynkin; rw [hunion, Finset.sum_union hdisj]
  omega

/-- Pure-`ℕ` row product `∏_j (x - y_j + d + j)` along a partition tail `ys`. -/
def partRowProd (x d : ℕ) : List ℕ → ℕ
  | [] => 1 | y :: ys => (x - y + d) * partRowProd x (d + 1) ys
/-- Pure-`ℕ` Weyl dimension numerator `∏_{i < j} (p_i - p_j + (j - i))` for a partition list `p`. -/
def partDimNum : List ℕ → ℕ
  | [] => 1 | x :: xs => partRowProd x 1 xs * partDimNum xs
/-- Pure-`ℕ` Weyl dimension denominator `∏_{0 ≤ i < j < N} (j - i) = ∏_{k = 0}^{N - 1} k!`. -/
def suDimDen : ℕ → ℕ
  | 0 => 1 | n + 1 => Nat.factorial n * suDimDen n
/-- Convert a Dynkin-label list `[a_0, ..., a_{r-1}]` to its suffix-sum partition list of length `r + 1`. -/
def partitionListOfDynkin : List ℕ → List ℕ
  | [] => [0] | a :: rest => let p := partitionListOfDynkin rest; (a + p.headD 0) :: p
/-- Convert a Dynkin-label list to its canonical `HighestWeight`. -/
def weightListOfDynkinList (ds : List ℕ) : HighestWeight := (partitionListOfDynkin ds).map fun n : ℕ => (n : ℚ)

private lemma suDimDen_pos (N : ℕ) : 0 < suDimDen N := by
  induction N with | zero => decide | succ n ih => exact Nat.mul_pos (Nat.factorial_pos n) ih
private lemma prod_fin_succ_eq_factorial (n : ℕ) : ∏ j : Fin n, (j.1 + 1) = Nat.factorial n := by
  induction n with | zero => simp | succ m ih => rw [Fin.prod_univ_castSucc]; simp [ih, Nat.factorial_succ, mul_comm]
private lemma prod_suPosPairs_succ {M : Type*} [CommMonoid M] (n : ℕ) (g : Fin (n + 1) × Fin (n + 1) → M) :
    ∏ p ∈ suPosPairs (n + 1), g p = (∏ j : Fin n, g (0, j.succ)) * ∏ p ∈ suPosPairs n, g (p.1.succ, p.2.succ) := by
  have hdp : ∀ m (h : Fin m × Fin m → M),
      ∏ p ∈ suPosPairs m, h p = ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), h (i, j) := by
    intro m h; unfold suPosPairs; rw [Finset.prod_filter, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun _ _ => (Finset.prod_filter _ _).symm
  rw [hdp (n + 1) g, Fin.prod_univ_succ, hdp n]; congr 1
  · refine (Finset.prod_bij (fun (j : Fin n) _ => j.succ) (fun _ _ => by simp)
      (fun _ _ _ _ h => Fin.succ_injective _ h) (fun j hj => ?_) (fun _ _ => rfl)).symm
    have hj0 : 0 < j.1 := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
  · refine Finset.prod_congr rfl fun i _ => (Finset.prod_bij (fun (j : Fin n) _ => j.succ)
      (fun _ hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Fin.succ_lt_succ_iff.mpr hj)
      (fun _ _ _ _ h => Fin.succ_injective _ h) (fun j hj => ?_) (fun _ _ => rfl)).symm
    have hij : i.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩, Fin.ext (by simp; omega)⟩
private lemma partRowProd_ofFn (x d : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    partRowProd x d (List.ofFn f) = ∏ j : Fin n, (x - f j + (d + j.1)) := by
  induction n generalizing d with
  | zero => simp [partRowProd]
  | succ m ih =>
    rw [List.ofFn_succ, partRowProd, ih (d + 1), Fin.prod_univ_succ]
    congr 1; exact Finset.prod_congr rfl fun j _ => by simp; omega
private lemma partDimNum_ofFn (N : ℕ) (lam : Fin N → ℕ) :
    partDimNum (List.ofFn lam) = ∏ p ∈ suPosPairs N, (lam p.1 - lam p.2 + (p.2.1 - p.1.1)) := by
  induction N with
  | zero => simp [partDimNum, suPosPairs]
  | succ n ih =>
    rw [List.ofFn_succ, partDimNum, partRowProd_ofFn, ih, prod_suPosPairs_succ]; congr 1
    · exact Finset.prod_congr rfl fun _ _ => by simp [Nat.add_comm]
    · exact Finset.prod_congr rfl fun _ _ => by simp
private lemma suDimDen_eq_prod (N : ℕ) : suDimDen N = ∏ p ∈ suPosPairs N, (p.2.1 - p.1.1) := by
  induction N with
  | zero => simp [suDimDen, suPosPairs]
  | succ n ih =>
    rw [suDimDen, ih, prod_suPosPairs_succ, ← prod_fin_succ_eq_factorial]
    congr 1; exact Finset.prod_congr rfl fun _ _ => by simp

/-- Exact rational identity expressing `suWeylDim` as `partDimNum / suDimDen` for any antitone partition. -/
theorem suWeylDim_eq_partDimNum_div {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) :
    suWeylDim N lam = (partDimNum (List.ofFn lam) : ℚ) / (suDimDen N : ℚ) := by
  unfold suWeylDim; rw [partDimNum_ofFn, suDimDen_eq_prod, Nat.cast_prod, Nat.cast_prod]; congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hle : lam p.2 ≤ lam p.1 := hlam hlt.le
    simp only [shiftedWeight, Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hlt.le]; ring
  · refine Finset.prod_congr rfl fun p hp => (Nat.cast_sub (Finset.mem_filter.mp hp).2.le).symm

/-- Pure-`ℕ` decision criterion for `suWeylDim N lam ≤ D`. -/
theorem suWeylDim_le_iff_partDimNum_le {N D : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) :
    suWeylDim N lam ≤ (D : ℚ) ↔ partDimNum (List.ofFn lam) ≤ D * suDimDen N := by
  have hpos : (0 : ℚ) < (suDimDen N : ℚ) := Nat.cast_pos.mpr (suDimDen_pos N)
  rw [suWeylDim_eq_partDimNum_div hlam, div_le_iff₀ hpos]; exact_mod_cast Iff.rfl

private lemma partitionListOfDynkin_ofFn :
    ∀ {r : ℕ} (a : Fin r → ℕ), partitionListOfDynkin (List.ofFn a) = List.ofFn (partitionOfDynkin (r + 1) a)
  | 0, a => by simp [partitionListOfDynkin, partitionOfDynkin]
  | r + 1, a => by
    rw [List.ofFn_succ, partitionListOfDynkin, partitionListOfDynkin_ofFn (fun i => a i.succ)]
    have htail : partitionOfDynkin (r + 1) (fun i : Fin r => a i.succ) =
        fun i : Fin (r + 1) => partitionOfDynkin (r + 2) a i.succ := by
      ext i; unfold partitionOfDynkin
      refine Finset.sum_bij (fun k _ => k.succ)
        (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hk ⊢; omega)
        (fun _ _ _ _ h => Fin.succ_injective _ h) (fun k hk => ?_) (fun _ _ => rfl)
      have hk' : i.1 + 1 ≤ k.1 := (Finset.mem_filter.mp hk).2; have hkl : k.1 < r + 1 := k.isLt
      exact ⟨⟨k.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp; omega)⟩
    have h0 : a 0 + partitionOfDynkin (r + 2) a (Fin.succ 0) = partitionOfDynkin (r + 2) a 0 :=
      (partitionOfDynkin_step (r + 2) a ⟨0, Nat.succ_pos r⟩).symm
    have hhead : (List.ofFn (partitionOfDynkin (r + 1) fun i : Fin r => a i.succ)).headD 0 =
        partitionOfDynkin (r + 2) a (Fin.succ 0) := by
      rw [List.ofFn_succ]; exact congrFun htail 0
    rw [List.ofFn_succ (f := partitionOfDynkin (r + 2) a)]
    exact congrArg₂ List.cons (hhead ▸ h0) (congrArg List.ofFn htail)

/-- Monotonicity of `partDimNum` in the Dynkin labels (key invariant for branch-and-bound pruning). -/
theorem partDimNum_partitionOfDynkin_mono {N : ℕ} {a₁ a₂ : Fin (N - 1) → ℕ} (hle : ∀ k, a₁ k ≤ a₂ k) :
    partDimNum (List.ofFn (partitionOfDynkin N a₁)) ≤ partDimNum (List.ofFn (partitionOfDynkin N a₂)) := by
  rw [partDimNum_ofFn, partDimNum_ofFn]; refine Finset.prod_le_prod' fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rw [partitionOfDynkin_sub N a₁ hlt.le, partitionOfDynkin_sub N a₂ hlt.le]
  exact Nat.add_le_add_right (Finset.sum_le_sum fun k _ => hle k) _

/-- Monotonicity of `suWeylDim` in every Dynkin label. -/
theorem suWeylDim_partitionOfDynkin_mono {N : ℕ} {a₁ a₂ : Fin (N - 1) → ℕ} (hle : ∀ k, a₁ k ≤ a₂ k) :
    suWeylDim N (partitionOfDynkin N a₁) ≤ suWeylDim N (partitionOfDynkin N a₂) := by
  rw [suWeylDim_eq_partDimNum_div (partitionOfDynkin_isDominant N a₁).1,
      suWeylDim_eq_partDimNum_div (partitionOfDynkin_isDominant N a₂).1]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (partDimNum_partitionOfDynkin_mono hle)) (Nat.cast_nonneg _)

/-! ### 4. Branch-and-Bound `SU(N)` Dominant-Weight Enumerator -/

/-- Branch-and-bound enumerator of length-`k` Dynkin-label suffixes `ds` whose left-zero-padded
rank-`r` completion has `partDimNum ≤ bound` and every entry `< maxLabel`. -/
def enumDynkinAux (r bound maxLabel : ℕ) : ℕ → List (List ℕ)
  | 0 => if partDimNum (partitionListOfDynkin (List.replicate r 0)) ≤ bound then [[]] else []
  | k + 1 =>
    (enumDynkinAux r bound maxLabel k).flatMap fun tail =>
      (List.range maxLabel).filterMap fun a =>
        if partDimNum (partitionListOfDynkin (List.replicate (r - (k + 1)) 0 ++ a :: tail)) ≤ bound
        then some (a :: tail) else none

/-- Computable, branch-and-bound enumerator of all canonical `SU(N)` dominant weights with
`repDim (.su N) w ≤ D`. -/
def enumerateSUDominantWeightsUpToDim (N D : ℕ) : List HighestWeight :=
  if 2 ≤ N then (enumDynkinAux (N - 1) (D * suDimDen N) D (N - 1)).map weightListOfDynkinList else []

private lemma partitionListOfDynkin_length (ds : List ℕ) : (partitionListOfDynkin ds).length = ds.length + 1 := by
  induction ds with | nil => rfl | cons _ _ ih => simp [partitionListOfDynkin, ih]
private lemma partitionListOfDynkin_injective : Function.Injective partitionListOfDynkin := by
  intro ds₁ ds₂ h; induction ds₁ generalizing ds₂ with
  | nil => cases ds₂ with | nil => rfl | cons _ _ => have := congrArg List.length h; simp [partitionListOfDynkin_length] at this
  | cons a s ih =>
    cases ds₂ with
    | nil => have := congrArg List.length h; simp [partitionListOfDynkin_length] at this
    | cons b t =>
      simp only [partitionListOfDynkin, List.cons.injEq] at h
      have hst : s = t := ih h.2; subst hst; exact congrArg (· :: s) (Nat.add_right_cancel h.1)
private lemma weightListOfDynkinList_injective : Function.Injective weightListOfDynkinList :=
  (List.map_injective_iff.mpr Nat.cast_injective).comp partitionListOfDynkin_injective
private lemma partDimNum_list_mono {r : ℕ} {ds₁ ds₂ : List ℕ}
    (h1 : ds₁.length = r) (h2 : ds₂.length = r) (hle : ∀ i : Fin r, ds₁.getD i.1 0 ≤ ds₂.getD i.1 0) :
    partDimNum (partitionListOfDynkin ds₁) ≤ partDimNum (partitionListOfDynkin ds₂) := by
  have hof : ∀ (ds : List ℕ) (hl : ds.length = r), List.ofFn (fun i : Fin r => ds.getD i.1 0) = ds := fun ds hl =>
    List.ext_getElem (by simp [hl]) fun i hi _ => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ds.length)]
  rw [← hof ds₁ h1, ← hof ds₂ h2, partitionListOfDynkin_ofFn, partitionListOfDynkin_ofFn]
  exact partDimNum_partitionOfDynkin_mono (N := r + 1) hle

private lemma mem_enumDynkinAux_iff (r bound maxLabel : ℕ) :
    ∀ k ≤ r, ∀ ds : List ℕ,
      ds ∈ enumDynkinAux r bound maxLabel k ↔
        ds.length = k ∧ (∀ x ∈ ds, x < maxLabel) ∧
        partDimNum (partitionListOfDynkin (List.replicate (r - k) 0 ++ ds)) ≤ bound
  | 0, _, ds => by
    simp only [enumDynkinAux, List.length_eq_zero_iff, Nat.sub_zero]
    split_ifs with h
    · exact ⟨fun hm => by rcases List.mem_singleton.mp hm with rfl; exact ⟨rfl, by simp, by simpa using h⟩,
        fun ⟨hl, _, _⟩ => by simp [hl]⟩
    · exact ⟨fun hm => (List.not_mem_nil hm).elim, fun ⟨hl, _, hle⟩ => by subst hl; exact absurd (by simpa using hle) h⟩
  | k + 1, hk, ds => by
    have ih := mem_enumDynkinAux_iff r bound maxLabel k (by omega)
    simp only [enumDynkinAux, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨tail, htail, a, ha, hif⟩
      by_cases hle : partDimNum (partitionListOfDynkin (List.replicate (r - (k + 1)) 0 ++ a :: tail)) ≤ bound
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hif; subst hif
        obtain ⟨htlen, htlt, _⟩ := (ih tail).mp htail
        exact ⟨by simp [htlen], fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha) (htlt x), hle⟩
      · simp [hle] at hif
    · rintro ⟨hlen, hlt, hle⟩
      cases ds with
      | nil => simp at hlen
      | cons a tail =>
        have htlen : tail.length = k := by simpa using hlen
        have hzero : partDimNum (partitionListOfDynkin (List.replicate (r - k) 0 ++ tail)) ≤ bound := by
          have hrep : List.replicate (r - k) 0 ++ tail = List.replicate (r - (k + 1)) 0 ++ (0 :: tail) := by
            rw [show r - k = (r - (k + 1)) + 1 by omega, List.replicate_succ', List.append_assoc]; rfl
          rw [hrep]; refine le_trans (partDimNum_list_mono (r := r) (by simp [htlen]; omega)
            (by simp [htlen]; omega) fun i => ?_) hle
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs with h1
          · exact le_rfl
          · cases hm : i.1 - (r - (k + 1)) with | zero => simp [hm] | succ m => simp [hm]
        exact ⟨tail, (ih tail).mpr ⟨htlen, fun x hx => hlt x (by simp [hx]), hzero⟩,
          a, hlt a (by simp), by simp [hle]⟩

private lemma enumDynkinAux_nodup (r bound maxLabel : ℕ) : ∀ k, (enumDynkinAux r bound maxLabel k).Nodup
  | 0 => by unfold enumDynkinAux; split_ifs <;> simp
  | k + 1 => by
    rw [enumDynkinAux, List.nodup_flatMap]
    refine ⟨fun tail _ => List.nodup_range.filterMap fun a₁ a₂ ds h₁ h₂ => ?_,
      (enumDynkinAux_nodup r bound maxLabel k).imp fun {t₁ t₂} hne => List.disjoint_left.mpr fun ds h₁ h₂ => ?_⟩
    · simp only [Option.mem_def] at h₁ h₂; split_ifs at h₁ h₂
      exact (List.cons.inj (Option.some.inj (h₁.trans h₂.symm))).1
    · rcases List.mem_filterMap.mp h₁ with ⟨a₁, _, h₁'⟩; rcases List.mem_filterMap.mp h₂ with ⟨a₂, _, h₂'⟩
      split_ifs at h₁' h₂'; exact hne (List.cons.inj (Option.some.inj (h₁'.trans h₂'.symm))).2

/-- Duplicate-freeness of `enumerateSUDominantWeightsUpToDim`. -/
theorem enumerateSUDominantWeightsUpToDim_nodup (N D : ℕ) : (enumerateSUDominantWeightsUpToDim N D).Nodup := by
  unfold enumerateSUDominantWeightsUpToDim
  split_ifs
  · exact (enumDynkinAux_nodup _ _ _ _).map weightListOfDynkinList_injective
  · exact List.nodup_nil

/-- Exact soundness and completeness of `enumerateSUDominantWeightsUpToDim`: returns every
canonical `SU(N)` dominant weight with `repDim (.su N) w ≤ D`, and no others. -/
theorem mem_enumerateSUDominantWeightsUpToDim_iff (N D : ℕ) (hN : 2 ≤ N) (w : HighestWeight) :
    w ∈ enumerateSUDominantWeightsUpToDim N D ↔
      IsCanonicalSUDominantWeight N w ∧ repDim (.su N) w ≤ (D : ℚ) := by
  obtain ⟨r, rfl⟩ : ∃ r, N = r + 1 := ⟨N - 1, by omega⟩
  simp only [enumerateSUDominantWeightsUpToDim, hN, ↓reduceIte, Nat.add_sub_cancel, List.mem_map,
    mem_enumDynkinAux_iff r (D * suDimDen (r + 1)) D r le_rfl, Nat.sub_self, List.replicate_zero, List.nil_append]
  constructor
  · rintro ⟨ds, ⟨hlen, -, hnum⟩, rfl⟩
    let a : Fin r → ℕ := fun i => ds.getD i.1 0
    have hds : List.ofFn a = ds := List.ext_getElem (by simp [hlen]) fun i hi _ => by
      simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < ds.length)]
    have hpart : partitionListOfDynkin ds = List.ofFn (partitionOfDynkin (r + 1) a) := by
      rw [← hds, partitionListOfDynkin_ofFn]
    have hw : weightListOfDynkinList ds = List.ofFn (fun i : Fin (r + 1) => (partitionOfDynkin (r + 1) a i : ℚ)) := by
      simp [weightListOfDynkinList, hpart, List.map_ofFn, Function.comp_def]
    refine ⟨⟨partitionOfDynkin (r + 1) a, partitionOfDynkin_isDominant (r + 1) a, hw⟩, ?_⟩
    rw [hw, repDim, listToPartition_ofFn_nat,
      suWeylDim_le_iff_partDimNum_le (partitionOfDynkin_isDominant (r + 1) a).1, ← hpart]; exact hnum
  · rintro ⟨⟨lam, hdom, rfl⟩, hdim⟩
    let a : Fin r → ℕ := dynkinOfPartition (r + 1) lam
    have hpart : partitionListOfDynkin (List.ofFn a) = List.ofFn lam := by
      rw [partitionListOfDynkin_ofFn, partitionOfDynkin_dynkinOfPartition (r + 1) hdom]
    rw [repDim, listToPartition_ofFn_nat] at hdim
    refine ⟨List.ofFn a, ⟨by simp, fun x hx => ?_, by rw [hpart]; exact (suWeylDim_le_iff_partDimNum_le hdom.1).mp hdim⟩, ?_⟩
    · rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
      exact (su_dynkin_label_le_of_dim_le hdom (by omega : k.1 + 1 < r + 1) hdim).1
    · simp [weightListOfDynkinList, hpart, List.map_ofFn, Function.comp_def]

/-! ### 5. End-to-End Automatic Pool-Free Bounded Anomaly Calculator -/

/-- Automatic bounded dominant-weight list for a single `SU(N)` factor (empty for non-`SU`). -/
def enumerateFactorWeightsUpToDim : SimpleFactor → ℕ → List HighestWeight
  | .su n, D => enumerateSUDominantWeightsUpToDim n D | _, _ => []
/-- Canonical dominant-weight predicate for a single `SU(N)` (`N ≥ 2`) factor. -/
def IsCanonicalFactorDominantWeight : SimpleFactor → HighestWeight → Prop
  | .su n, w => 2 ≤ n ∧ IsCanonicalSUDominantWeight n w | _, _ => False
/-- Every simple factor of `G` is `SU(N)` with `N ≥ 2`. -/
def IsSUProductGroup (G : ReductiveGroup) : Prop :=
  ∀ i : Fin G.simpleFactors.length, ∃ N : ℕ, 2 ≤ N ∧ G.simpleFactors[i] = .su N
/-- Automatic pool-free Cartesian product of bounded dominant-weight lists over `fs`. -/
def enumerateFactorTupleWeightsUpToDim : (fs : List SimpleFactor) → ℕ → List (Fin fs.length → HighestWeight)
  | [], _ => [Fin.elim0]
  | F :: fs, D => (enumerateFactorWeightsUpToDim F D).flatMap fun w =>
      (enumerateFactorTupleWeightsUpToDim fs D).map (Fin.cons w)
/-- Automatic pool-free product dominant-weight list for `G` with per-factor dimension `≤ D`. -/
def enumerateReductiveWeightsUpToDim (G : ReductiveGroup) (D : ℕ) :
    List (Fin G.simpleFactors.length → HighestWeight) :=
  enumerateFactorTupleWeightsUpToDim G.simpleFactors D
/-- Automatic pool-free bounded anomaly-free spectrum enumerator for `SU`-product reductive groups:
returns every anomaly-free `m`-multiplet spectrum whose per-factor canonical dominant weights
have `repDim ≤ D` and whose `U(1)` charges lie in `[-B, B]`. -/
def enumerateSUProductSpectraUpToDim (G : ReductiveGroup) (D m B : ℕ) : List (List (ChiralMultiplet G)) :=
  enumerateFullReductiveSpectra G (enumerateReductiveWeightsUpToDim G D) m B

private lemma mem_enumerateFactorWeightsUpToDim_iff (F : SimpleFactor) (D : ℕ) (w : HighestWeight) :
    w ∈ enumerateFactorWeightsUpToDim F D ↔ IsCanonicalFactorDominantWeight F w ∧ repDim F w ≤ (D : ℚ) := by
  cases F with
  | su n =>
    by_cases hn : 2 ≤ n
    · simp [enumerateFactorWeightsUpToDim, IsCanonicalFactorDominantWeight, hn, mem_enumerateSUDominantWeightsUpToDim_iff n D hn]
    · simp [enumerateFactorWeightsUpToDim, enumerateSUDominantWeightsUpToDim, IsCanonicalFactorDominantWeight, hn]
  | _ => simp [enumerateFactorWeightsUpToDim, IsCanonicalFactorDominantWeight]
private lemma enumerateFactorWeightsUpToDim_nodup (F : SimpleFactor) (D : ℕ) : (enumerateFactorWeightsUpToDim F D).Nodup := by
  cases F with | su n => exact enumerateSUDominantWeightsUpToDim_nodup n D | _ => exact List.nodup_nil
private lemma mem_enumerateFactorTupleWeightsUpToDim_iff (fs : List SimpleFactor) (D : ℕ)
    (r : Fin fs.length → HighestWeight) :
    r ∈ enumerateFactorTupleWeightsUpToDim fs D ↔
      ∀ i : Fin fs.length, IsCanonicalFactorDominantWeight fs[i] (r i) ∧ repDim fs[i] (r i) ≤ (D : ℚ) := by
  induction fs with
  | nil =>
    simp only [enumerateFactorTupleWeightsUpToDim, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | cons F fs ih =>
    simp only [enumerateFactorTupleWeightsUpToDim, List.mem_flatMap, List.mem_map, ih, mem_enumerateFactorWeightsUpToDim_iff]
    exact ⟨fun ⟨w, hw, t, ht, h⟩ i => h ▸ Fin.cases hw ht i,
      fun hr => ⟨r 0, hr 0, fun j => r j.succ, fun j => hr j.succ, Fin.cons_self_tail r⟩⟩
private lemma enumerateFactorTupleWeightsUpToDim_nodup (fs : List SimpleFactor) (D : ℕ) :
    (enumerateFactorTupleWeightsUpToDim fs D).Nodup := by
  induction fs with
  | nil => simp [enumerateFactorTupleWeightsUpToDim]
  | cons F fs ih =>
    rw [enumerateFactorTupleWeightsUpToDim, List.nodup_flatMap]
    refine ⟨fun _ _ => ih.map fun _ _ h => funext fun j => by simpa using congrFun h j.succ,
      (enumerateFactorWeightsUpToDim_nodup F D).imp fun {w₁ w₂} hne => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩
    rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩
    exact hne (by simpa using (congrFun hEq 0).symm)

theorem mem_enumerateReductiveWeightsUpToDim_iff (G : ReductiveGroup) (D : ℕ)
    (r : Fin G.simpleFactors.length → HighestWeight) :
    r ∈ enumerateReductiveWeightsUpToDim G D ↔
      ∀ i : Fin G.simpleFactors.length,
        IsCanonicalFactorDominantWeight G.simpleFactors[i] (r i) ∧ repDim G.simpleFactors[i] (r i) ≤ (D : ℚ) :=
  mem_enumerateFactorTupleWeightsUpToDim_iff G.simpleFactors D r
theorem enumerateReductiveWeightsUpToDim_nodup (G : ReductiveGroup) (D : ℕ) :
    (enumerateReductiveWeightsUpToDim G D).Nodup :=
  enumerateFactorTupleWeightsUpToDim_nodup G.simpleFactors D
/-- End-to-end soundness and completeness of the automatic pool-free bounded anomaly enumerator. -/
theorem mem_enumerateSUProductSpectraUpToDim_iff (G : ReductiveGroup) (_hG : IsSUProductGroup G)
    (D m B : ℕ) (spec : List (ChiralMultiplet G)) :
    spec ∈ enumerateSUProductSpectraUpToDim G D m B ↔
      spec.length = m ∧
      (∀ f ∈ spec,
        (∀ i : Fin G.simpleFactors.length,
          IsCanonicalFactorDominantWeight G.simpleFactors[i] (f.reps i) ∧
          repDim G.simpleFactors[i] (f.reps i) ≤ (D : ℚ)) ∧
        InChargeBox B f.u1Charges) ∧
      IsReductiveAnomalyFree G spec := by
  simp only [enumerateSUProductSpectraUpToDim, mem_enumerateFullReductiveSpectra_iff, mem_enumerateReductiveWeightsUpToDim_iff]
theorem enumerateSUProductSpectraUpToDim_nodup (G : ReductiveGroup) (D m B : ℕ) :
    (enumerateSUProductSpectraUpToDim G D m B).Nodup :=
  enumerateFullReductiveSpectra_nodup G (enumerateReductiveWeightsUpToDim_nodup G D) m B

/-! ### 6. Verified Kernel-Checked Completions -/

/-- Complete list of canonical `SU(2)` dominant weights with `dim ≤ 6`: the 6 irreps `1..6`. -/
theorem su2_dominant_weights_dim_le_six :
    let expected : List HighestWeight := [[0, 0], [1, 0], [2, 0], [3, 0], [4, 0], [5, 0]]
    enumerateSUDominantWeightsUpToDim 2 6 = expected ∧ expected.length = 6 ∧
    (∀ w : HighestWeight, IsCanonicalSUDominantWeight 2 w ∧ repDim (.su 2) w ≤ 6 ↔ w ∈ expected) := by
  have heq : enumerateSUDominantWeightsUpToDim 2 6 = [[0, 0], [1, 0], [2, 0], [3, 0], [4, 0], [5, 0]] := by decide
  refine ⟨heq, rfl, fun w => ?_⟩
  have h := (mem_enumerateSUDominantWeightsUpToDim_iff 2 6 (by omega) w).symm; rw [heq] at h; simpa using h
/-- Complete list of canonical `SU(3)` dominant weights with `dim ≤ 10`: the 8 irreps `1, 3, 3̄, 6, 6̄, 8, 10, 10̄`. -/
theorem su3_dominant_weights_dim_le_ten :
    let expected : List HighestWeight :=
      [[0, 0, 0], [1, 0, 0], [2, 0, 0], [3, 0, 0], [1, 1, 0], [2, 1, 0], [2, 2, 0], [3, 3, 0]]
    enumerateSUDominantWeightsUpToDim 3 10 = expected ∧ expected.length = 8 ∧
    (∀ w : HighestWeight, IsCanonicalSUDominantWeight 3 w ∧ repDim (.su 3) w ≤ 10 ↔ w ∈ expected) := by
  have heq : enumerateSUDominantWeightsUpToDim 3 10 =
      [[0, 0, 0], [1, 0, 0], [2, 0, 0], [3, 0, 0], [1, 1, 0], [2, 1, 0], [2, 2, 0], [3, 3, 0]] := by decide
  refine ⟨heq, rfl, fun w => ?_⟩
  have h := (mem_enumerateSUDominantWeightsUpToDim_iff 3 10 (by omega) w).symm; rw [heq] at h; simpa using h
/-- Complete list of canonical `SU(5)` dominant weights with `dim ≤ 15`: the 7 irreps `1, 5, 5̄, 10, 10̄, 15, 15̄`. -/
theorem su5_dominant_weights_dim_le_fifteen :
    let expected : List HighestWeight :=
      [[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [2, 0, 0, 0, 0],
       [1, 1, 0, 0, 0], [1, 1, 1, 0, 0], [1, 1, 1, 1, 0], [2, 2, 2, 2, 0]]
    enumerateSUDominantWeightsUpToDim 5 15 = expected ∧ expected.length = 7 ∧
    (∀ w : HighestWeight, IsCanonicalSUDominantWeight 5 w ∧ repDim (.su 5) w ≤ 15 ↔ w ∈ expected) := by
  have heq : enumerateSUDominantWeightsUpToDim 5 15 =
      [[0, 0, 0, 0, 0], [1, 0, 0, 0, 0], [2, 0, 0, 0, 0],
       [1, 1, 0, 0, 0], [1, 1, 1, 0, 0], [1, 1, 1, 1, 0], [2, 2, 2, 2, 0]] := by decide
  refine ⟨heq, rfl, fun w => ?_⟩
  have h := (mem_enumerateSUDominantWeightsUpToDim_iff 5 15 (by omega) w).symm; rw [heq] at h; simpa using h
/-- Automatic pool-free enumeration of all 2-multiplet anomaly-free `SU(5)` spectra with `dim ≤ 10`:
recovers the 9 ordered pairs — `(1, 1)`, vector-like `(5, 5̄), (5̄, 5), (10, 10̄), (10̄, 10)`, and
chiral Georgi–Glashow `(5̄, 10), (10, 5̄)` and conjugates `(5, 10̄), (10̄, 5)`. -/
theorem su5_two_multiplet_chiral_dim_le_ten :
    let mkM (w : HighestWeight) : ChiralMultiplet su5Group := ⟨![w], Fin.elim0⟩
    let expected : List (List (ChiralMultiplet su5Group)) :=
      [[mkM [0, 0, 0, 0, 0], mkM [0, 0, 0, 0, 0]],
       [mkM [1, 0, 0, 0, 0], mkM [1, 1, 1, 0, 0]], [mkM [1, 0, 0, 0, 0], mkM [1, 1, 1, 1, 0]],
       [mkM [1, 1, 0, 0, 0], mkM [1, 1, 1, 0, 0]], [mkM [1, 1, 0, 0, 0], mkM [1, 1, 1, 1, 0]],
       [mkM [1, 1, 1, 0, 0], mkM [1, 0, 0, 0, 0]], [mkM [1, 1, 1, 0, 0], mkM [1, 1, 0, 0, 0]],
       [mkM [1, 1, 1, 1, 0], mkM [1, 0, 0, 0, 0]], [mkM [1, 1, 1, 1, 0], mkM [1, 1, 0, 0, 0]]]
    enumerateSUProductSpectraUpToDim su5Group 10 2 0 = expected ∧ expected.length = 9 ∧
    [mkM [1, 1, 1, 1, 0], mkM [1, 1, 0, 0, 0]] ∈ enumerateSUProductSpectraUpToDim su5Group 10 2 0 ∧
    [mkM [1, 0, 0, 0, 0], mkM [1, 1, 1, 0, 0]] ∈ enumerateSUProductSpectraUpToDim su5Group 10 2 0 ∧
    (∀ spec : List (ChiralMultiplet su5Group),
      spec.length = 2 ∧
      (∀ f ∈ spec, IsCanonicalSUDominantWeight 5 (f.reps 0) ∧ repDim (.su 5) (f.reps 0) ≤ 10) ∧
      IsReductiveAnomalyFree su5Group spec ↔ spec ∈ expected) := by
  intro mkM expected
  have heq : enumerateSUProductSpectraUpToDim su5Group 10 2 0 = expected := by decide +kernel
  have hG : IsSUProductGroup su5Group := fun i => by fin_cases i; exact ⟨5, by omega, rfl⟩
  refine ⟨heq, rfl, by rw [heq]; simp [expected], by rw [heq]; simp [expected], fun spec => ?_⟩
  have h := (mem_enumerateSUProductSpectraUpToDim_iff su5Group hG 10 2 0 spec).symm
  rw [heq] at h; simpa [su5Group, IsCanonicalFactorDominantWeight, InChargeBox, Fin.forall_fin_one] using h

end EverythingIsALie.Gauge.BoundedWeightEnumerator
