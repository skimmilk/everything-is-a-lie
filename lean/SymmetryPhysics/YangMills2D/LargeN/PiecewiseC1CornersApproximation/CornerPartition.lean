/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.PiecewiseC1Loop

/-!
# Corner-Preserving Partitions, Inscribed Polygons, and Pigeonhole Admissibility

Defines `CornerPreservingPartition m` (arbitrary finite strictly increasing partitions of each
piece `[0, 1]` always containing all `m` corner endpoints `0` and `1`), its mesh size `part.mesh`,
its cyclic vertex ordering `part.vertexEquiv : (Σ k, Fin (part.subCount k)) ≃ Fin part.totalVertices`,
uniform and shifted-uniform partitions, the corner-preserving inscribed polygon vertices
`γ.inscribedPolygonVertices part`, the crossing-avoidance predicate `γ.IsAdmissiblePartition c_gap part`,
and Pigeonhole existence of admissible corner-preserving partition sequences (`exists_admissible_partition_seq`).
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

/-! ### 1. Corner-Preserving Partitions -/

/-- A finite corner-preserving partition of `m` pieces `[0, 1]`, ALWAYS containing both endpoints
`0` and `1` (the `m` corner vertices) of every piece. -/
structure CornerPreservingPartition (m : ℕ) where
  subCount : Fin m → ℕ
  subCount_pos : ∀ k : Fin m, 0 < subCount k
  node : (k : Fin m) → Fin (subCount k + 1) → ℝ
  node_zero : ∀ k : Fin m, node k 0 = 0
  node_last : ∀ k : Fin m, node k (Fin.last (subCount k)) = 1
  node_strictMono : ∀ k : Fin m, StrictMono (node k)

namespace CornerPreservingPartition

variable {m : ℕ} (part : CornerPreservingPartition m)

lemma node_mem_Icc (k : Fin m) (j : Fin (part.subCount k + 1)) :
    part.node k j ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← part.node_zero k]; exact (part.node_strictMono k).monotone (Fin.zero_le j)
  · rw [← part.node_last k]; exact (part.node_strictMono k).monotone (Fin.le_last j)

/-- Length of the `j`-th sub-interval `[node k j, node k (j+1)]` on piece `k`. -/
def segLen (k : Fin m) (j : Fin (part.subCount k)) : ℝ :=
  part.node k j.succ - part.node k j.castSucc

lemma segLen_pos (k : Fin m) (j : Fin (part.subCount k)) : 0 < part.segLen k j :=
  sub_pos.mpr (part.node_strictMono k Fin.castSucc_lt_succ)

/-- Mesh size (maximum sub-interval length across all pieces and sub-intervals). -/
def mesh (hm : 0 < m) : ℝ :=
  let k₀ : Fin m := ⟨0, hm⟩
  let p₀ : Σ k : Fin m, Fin (part.subCount k) := ⟨k₀, ⟨0, part.subCount_pos k₀⟩⟩
  Finset.univ.sup' ⟨p₀, Finset.mem_univ p₀⟩ (fun p => part.segLen p.1 p.2)

lemma mesh_pos (hm : 0 < m) : 0 < part.mesh hm := by
  let k₀ : Fin m := ⟨0, hm⟩
  let p₀ : Σ k : Fin m, Fin (part.subCount k) := ⟨k₀, ⟨0, part.subCount_pos k₀⟩⟩
  exact (part.segLen_pos p₀.1 p₀.2).trans_le
    (Finset.le_sup' (f := fun p : Σ k : Fin m, Fin (part.subCount k) => part.segLen p.1 p.2)
      (Finset.mem_univ p₀))

lemma segLen_le_mesh (hm : 0 < m) (k : Fin m) (j : Fin (part.subCount k)) :
    part.segLen k j ≤ part.mesh hm :=
  Finset.le_sup' (f := fun p : Σ k : Fin m, Fin (part.subCount k) => part.segLen p.1 p.2)
    (Finset.mem_univ ⟨k, j⟩)

lemma subCount_mul_mesh_ge_one (hm : 0 < m) (k : Fin m) :
    (1 : ℝ) ≤ (part.subCount k : ℝ) * part.mesh hm := by
  have hsum : ∑ j : Fin (part.subCount k), part.segLen k j = 1 := by
    have htelesc : ∀ N : ℕ, ∀ f : Fin (N + 1) → ℝ,
        ∑ j : Fin N, (f j.succ - f j.castSucc) = f (Fin.last N) - f 0 := by
      intro N; induction N with
      | zero => intro f; simp
      | succ N ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin N, (f i.castSucc.succ - f i.castSucc.castSucc) =
            ∑ i : Fin N, (f i.succ.castSucc - f i.castSucc.castSucc) :=
          Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
        rw [h1, ih (fun i => f i.castSucc)]
        simp [Fin.succ_last]
    have h := htelesc (part.subCount k) (part.node k)
    rw [part.node_last k, part.node_zero k, sub_zero] at h
    exact h
  calc (1 : ℝ) = ∑ j : Fin (part.subCount k), part.segLen k j := hsum.symm
    _ ≤ ∑ _j : Fin (part.subCount k), part.mesh hm :=
        Finset.sum_le_sum fun j _ => part.segLen_le_mesh hm k j
    _ = (part.subCount k : ℝ) * part.mesh hm := by simp

/-- Total number of vertices `∑ k, subCount k` of the inscribed polygon. -/
def totalVertices : ℕ := ∑ k : Fin m, part.subCount k

lemma totalVertices_pos (hm : 0 < m) : 0 < part.totalVertices := by
  let k₀ : Fin m := ⟨0, hm⟩
  exact lt_of_lt_of_le (part.subCount_pos k₀)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀))

lemma totalVertices_ge_of_mesh_lt (hm : 0 < m) (hmesh : part.mesh hm < 1 / 3) :
    3 ≤ part.totalVertices := by
  let k₀ : Fin m := ⟨0, hm⟩
  have h1 := part.subCount_mul_mesh_ge_one hm k₀
  have hm_pos := part.mesh_pos hm
  have hgt3 : (3 : ℝ) < (part.subCount k₀ : ℝ) := by nlinarith only [h1, hmesh, hm_pos]
  have hge3 : 3 ≤ part.subCount k₀ := by
    by_contra hlt; push Not at hlt
    have : (part.subCount k₀ : ℝ) ≤ 2 := by exact_mod_cast (show part.subCount k₀ ≤ 2 by omega)
    linarith only [hgt3, this]
  exact hge3.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀))

/-- Cumulative vertex count before piece `k`. -/
def pieceOffset (k : Fin m) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < k.1), part.subCount i

lemma pieceOffset_zero (hm : 0 < m) : part.pieceOffset ⟨0, hm⟩ = 0 := by
  unfold pieceOffset; simp

lemma pieceOffset_add_subCount_le (k : Fin m) :
    part.pieceOffset k + part.subCount k ≤ part.totalVertices := by
  have hsub : insert k (Finset.univ.filter (fun i : Fin m => i.1 < k.1)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnotmem : k ∉ Finset.univ.filter (fun i : Fin m => i.1 < k.1) := by simp
  calc part.pieceOffset k + part.subCount k
      = ∑ i ∈ insert k (Finset.univ.filter (fun i : Fin m => i.1 < k.1)), part.subCount i := by
          rw [Finset.sum_insert hnotmem, add_comm]; rfl
    _ ≤ ∑ i : Fin m, part.subCount i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

lemma pieceOffset_succ {k : Fin m} (hk : k.1 + 1 < m) :
    part.pieceOffset ⟨k.1 + 1, hk⟩ = part.pieceOffset k + part.subCount k := by
  unfold pieceOffset
  have hset : Finset.univ.filter (fun i : Fin m => i.1 < k.1 + 1) =
      insert k (Finset.univ.filter (fun i : Fin m => i.1 < k.1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt) <;> omega
  have hnotmem : k ∉ Finset.univ.filter (fun i : Fin m => i.1 < k.1) := by simp
  rw [hset, Finset.sum_insert hnotmem, add_comm]

lemma pieceOffset_last_add {k : Fin m} (hk : k.1 + 1 = m) :
    part.pieceOffset k + part.subCount k = part.totalVertices := by
  have hset : insert k (Finset.univ.filter (fun i : Fin m => i.1 < k.1)) = Finset.univ := by
    ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases Nat.lt_or_eq_of_le (show i.1 ≤ k.1 by have := i.2; omega) with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (Fin.ext heq)
  have hnotmem : k ∉ Finset.univ.filter (fun i : Fin m => i.1 < k.1) := by simp
  unfold totalVertices
  rw [← hset, Finset.sum_insert hnotmem, add_comm]
  rfl

lemma pieceOffset_mono {k₁ k₂ : Fin m} (h : k₁.1 ≤ k₂.1) :
    part.pieceOffset k₁ ≤ part.pieceOffset k₂ := by
  unfold pieceOffset
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
    (fun _ _ _ => Nat.zero_le _)

/-- Linear cyclic index `Fin part.totalVertices` of sub-interval `(k, j)`. -/
def toLinearIdx (p : Σ k : Fin m, Fin (part.subCount k)) : Fin part.totalVertices :=
  ⟨part.pieceOffset p.1 + p.2.1,
    lt_of_lt_of_le (Nat.add_lt_add_left p.2.2 _) (part.pieceOffset_add_subCount_le p.1)⟩

lemma toLinearIdx_injective : Function.Injective part.toLinearIdx := by
  rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ heq
  have hv : part.pieceOffset k₁ + j₁.1 = part.pieceOffset k₂ + j₂.1 := congrArg Fin.val heq
  have hj₁ := j₁.2; have hj₂ := j₂.2
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hle : part.pieceOffset k₁ + part.subCount k₁ ≤ part.pieceOffset k₂ := by
        rw [← part.pieceOffset_succ (by omega : k₁.1 + 1 < m)]
        exact part.pieceOffset_mono (by dsimp; omega)
      omega
    · have hle : part.pieceOffset k₂ + part.subCount k₂ ≤ part.pieceOffset k₁ := by
        rw [← part.pieceOffset_succ (by omega : k₂.1 + 1 < m)]
        exact part.pieceOffset_mono (by dsimp; omega)
      omega
  subst hk
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hv)))

/-- Explicit cyclic-order bijection `(Σ k, Fin (subCount k)) ≃ Fin totalVertices`. -/
def vertexEquiv : (Σ k : Fin m, Fin (part.subCount k)) ≃ Fin part.totalVertices :=
  Equiv.ofBijective part.toLinearIdx
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨part.toLinearIdx_injective, by rw [Fintype.card_sigma, Fintype.card_fin]; simp [totalVertices]⟩)

lemma toLinearIdx_next (hm : 0 < m) (k : Fin m) (j : Fin (part.subCount k)) :
    finNext (part.totalVertices_pos hm) (part.toLinearIdx ⟨k, j⟩) =
      if h : j.1 + 1 < part.subCount k then
        part.toLinearIdx ⟨k, ⟨j.1 + 1, h⟩⟩
      else
        part.toLinearIdx ⟨finNext hm k, ⟨0, part.subCount_pos _⟩⟩ := by
  apply Fin.ext
  have hj_lt := j.2
  split_ifs with h
  · change (part.pieceOffset k + j.1 + 1) % part.totalVertices = part.pieceOffset k + (j.1 + 1)
    have hlt : part.pieceOffset k + j.1 + 1 < part.totalVertices :=
      lt_of_lt_of_le (by omega) (part.pieceOffset_add_subCount_le k)
    rw [Nat.mod_eq_of_lt hlt]; omega
  · change (part.pieceOffset k + j.1 + 1) % part.totalVertices = part.pieceOffset (finNext hm k) + 0
    have hj : j.1 + 1 = part.subCount k := by omega
    by_cases hk : k.1 + 1 < m
    · have hnext : finNext hm k = ⟨k.1 + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      have hpo : part.pieceOffset (finNext hm k) = part.pieceOffset k + part.subCount k := by
        rw [hnext, part.pieceOffset_succ hk]
      rw [hpo, add_zero]
      have hlt : part.pieceOffset k + j.1 + 1 < part.totalVertices := by
        have hpo_lt : part.pieceOffset ⟨k.1 + 1, hk⟩ < part.totalVertices :=
          lt_of_lt_of_le (Nat.lt_add_of_pos_right (part.subCount_pos _))
            (part.pieceOffset_add_subCount_le ⟨k.1 + 1, hk⟩)
        rw [part.pieceOffset_succ hk] at hpo_lt; omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    · have hk_eq : k.1 + 1 = m := by have := k.2; omega
      have hnext : finNext hm k = ⟨0, hm⟩ := Fin.ext (by simp [finNext, hk_eq])
      have hpo : part.pieceOffset (finNext hm k) = 0 := by rw [hnext, part.pieceOffset_zero hm]
      rw [hpo, add_zero]
      have htot : part.pieceOffset k + j.1 + 1 = part.totalVertices := by
        rw [← part.pieceOffset_last_add hk_eq]; omega
      rw [htot, Nat.mod_self]

lemma toLinearIdx_prev_zero (hm : 0 < m) (k : Fin m) :
    finPrev (part.totalVertices_pos hm) (part.toLinearIdx ⟨k, ⟨0, part.subCount_pos k⟩⟩) =
      part.toLinearIdx ⟨finPrev hm k, ⟨part.subCount (finPrev hm k) - 1,
        Nat.sub_lt (part.subCount_pos _) Nat.zero_lt_one⟩⟩ := by
  have hnext := part.toLinearIdx_next hm (finPrev hm k)
    ⟨part.subCount (finPrev hm k) - 1, Nat.sub_lt (part.subCount_pos _) Nat.zero_lt_one⟩
  have hnot : ¬ (part.subCount (finPrev hm k) - 1 + 1 < part.subCount (finPrev hm k)) := by
    have := part.subCount_pos (finPrev hm k); omega
  rw [dif_neg hnot, finNext_finPrev hm k] at hnext
  rw [← hnext, finPrev_finNext]

/-- Unique sub-interval `j` on piece `k` containing `t ∈ [0, 1)` (`node k j ≤ t < node k (j+1)`). -/
lemma exists_unique_subInterval (k : Fin m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃! j : Fin (part.subCount k), part.node k j.castSucc ≤ t ∧ t < part.node k j.succ := by
  let S : Finset (Fin (part.subCount k)) :=
    Finset.univ.filter (fun j : Fin (part.subCount k) => part.node k j.castSucc ≤ t)
  have h0_mem : (⟨0, part.subCount_pos k⟩ : Fin (part.subCount k)) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change part.node k 0 ≤ t; rwa [part.node_zero k]
  let j₀ : Fin (part.subCount k) := S.max' ⟨⟨0, part.subCount_pos k⟩, h0_mem⟩
  have hj₀_mem : j₀ ∈ S := Finset.max'_mem S _
  have hj₀_le : part.node k j₀.castSucc ≤ t := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_lt : t < part.node k j₀.succ := by
    by_cases hlast : j₀.1 + 1 = part.subCount k
    · have hs : j₀.succ = Fin.last (part.subCount k) := Fin.ext (by simp [hlast])
      rwa [hs, part.node_last k]
    · by_contra hge; push Not at hge
      let j₁ : Fin (part.subCount k) := ⟨j₀.1 + 1, by have := j₀.2; omega⟩
      have hj₁_mem : j₁ ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hge
      have hle : j₁ ≤ j₀ := Finset.le_max' S j₁ hj₁_mem
      have : j₀.1 + 1 ≤ j₀.1 := hle
      omega
  refine ⟨j₀, ⟨hj₀_le, hj₀_lt⟩, fun j hj => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j.succ ≤ j₀.castSucc := Fin.le_def.mpr (by simpa using Nat.succ_le_of_lt hlt)
    have hmon := (part.node_strictMono k).monotone hle
    linarith only [hj.2, hj₀_le, hmon]
  · have hle : j₀.succ ≤ j.castSucc := Fin.le_def.mpr (by simpa using Nat.succ_le_of_lt hgt)
    have hmon := (part.node_strictMono k).monotone hle
    linarith only [hj₀_lt, hj.1, hmon]

/-- Uniform corner-preserving partition subdividing every piece `[0, 1]` into `n` equal sub-intervals. -/
def uniformPartition (m n : ℕ) (hn : 0 < n) : CornerPreservingPartition m where
  subCount _ := n
  subCount_pos _ := hn
  node _ j := (j.1 : ℝ) / (n : ℝ)
  node_zero _ := by simp
  node_last _ := by
    change (n : ℝ) / (n : ℝ) = 1
    exact div_self (by positivity)
  node_strictMono _ i j hij :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hn)

lemma uniformPartition_mesh (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (uniformPartition m n hn).mesh hm = 1 / (n : ℝ) := by
  have hseg : ∀ k (j : Fin ((uniformPartition m n hn).subCount k)),
      (uniformPartition m n hn).segLen k j = 1 / (n : ℝ) := fun k j => by
    change ((j.1 + 1 : ℕ) : ℝ) / (n : ℝ) - (j.1 : ℝ) / (n : ℝ) = 1 / (n : ℝ)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp [hn']; ring
  apply le_antisymm
  · unfold mesh; exact Finset.sup'_le _ _ fun p _ => (hseg p.1 p.2).le
  · let p₀ : Σ k : Fin m, Fin ((uniformPartition m n hn).subCount k) := ⟨⟨0, hm⟩, ⟨0, hn⟩⟩
    exact (hseg p₀.1 p₀.2).symm.le.trans ((uniformPartition m n hn).segLen_le_mesh hm p₀.1 p₀.2)

/-- Shifted-uniform corner-preserving partition with interior nodes `(j + α) / n` (`0 < α < 1`)
plus fixed corners `0` and `1` (`n + 1` sub-intervals per piece, mesh `≤ 1 / n`). -/
def shiftedUniformPartition (m n : ℕ) (hn : 0 < n) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    CornerPreservingPartition m where
  subCount _ := n + 1
  subCount_pos _ := Nat.succ_pos n
  node _ j :=
    if j.1 = 0 then 0
    else if j.1 = n + 1 then 1
    else (((j.1 - 1 : ℕ) : ℝ) + α) / (n : ℝ)
  node_zero _ := rfl
  node_last _ := by simp
  node_strictMono _ i j hij := by
    dsimp only
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hi := i.2; have hj := j.2
    have hlt : i.1 < j.1 := hij
    split_ifs with h1 h2 h3 h4 h5 h6
    · omega
    · exact zero_lt_one
    · exact div_pos (by positivity) hn_rpos
    · omega
    · omega
    · omega
    · omega
    · rw [div_lt_one hn_rpos]
      have hle : ((i.1 - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i.1 - 1 ≤ n - 1 by omega)
      have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      linarith only [hle, hn1, hα1]
    · apply div_lt_div_of_pos_right _ hn_rpos
      have : ((i.1 - 1 : ℕ) : ℝ) < ((j.1 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i.1 - 1 < j.1 - 1 by omega)
      linarith only [this]

lemma shiftedUniformPartition_mesh_le (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (shiftedUniformPartition m n hn α hα0 hα1).mesh hm ≤ 1 / (n : ℝ) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold mesh
  refine Finset.sup'_le _ _ fun ⟨k, j⟩ _ => ?_
  have hj : j.1 < n + 1 := j.2
  change (if j.1 + 1 = 0 then (0 : ℝ) else if j.1 + 1 = n + 1 then 1 else (((j.1 + 1 - 1 : ℕ) : ℝ) + α) / (n : ℝ)) -
      (if j.1 = 0 then (0 : ℝ) else if j.1 = n + 1 then 1 else (((j.1 - 1 : ℕ) : ℝ) + α) / (n : ℝ)) ≤
      1 / (n : ℝ)
  by_cases h0 : j.1 = 0
  · rw [h0]
    simp only [↓reduceIte, sub_zero, zero_add, one_ne_zero,
      show ¬ (1 = n + 1) by omega, Nat.sub_self, Nat.cast_zero]
    exact div_le_div_of_nonneg_right hα1.le hn_rpos.le
  · by_cases hlast : j.1 + 1 = n + 1
    · have hj_eq : j.1 = n := by omega
      rw [hj_eq]
      simp only [↓reduceIte, show ¬ (n + 1 = 0) by omega, show ¬ (n = 0) by omega,
        show ¬ (n = n + 1) by omega]
      have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
      have hrew : 1 - (((n - 1 : ℕ) : ℝ) + α) / (n : ℝ) = (1 - α) / (n : ℝ) := by
        field_simp [hn_rpos.ne']; linarith only [hn1]
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith only [hα0]) hn_rpos.le
    · simp only [show ¬ (j.1 + 1 = 0) by omega, hlast, ↓reduceIte, h0,
        show ¬ (j.1 = n + 1) by omega]
      have hcast : ((j.1 : ℕ) : ℝ) = ((j.1 - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm
      rw [show j.1 + 1 - 1 = j.1 by omega, hcast]
      have hrew : (((j.1 - 1 : ℕ) : ℝ) + 1 + α) / (n : ℝ) -
          (((j.1 - 1 : ℕ) : ℝ) + α) / (n : ℝ) = 1 / (n : ℝ) := by
        field_simp [hn_rpos.ne']; ring
      rw [hrew]

end CornerPreservingPartition

/-! ### 2. Inscribed Polygons, Crossing Admissibility, and Pigeonhole Existence -/

namespace GenericPiecewiseC1Loop

variable (γ : GenericPiecewiseC1Loop)

/-- Vertices of the corner-preserving inscribed polygon `P(γ, part)` indexed by
`Fin part.totalVertices`. -/
def inscribedPolygonVertices (part : CornerPreservingPartition γ.numPieces) :
    Fin part.totalVertices → ℝ × ℝ :=
  fun i =>
    let p := part.vertexEquiv.symm i
    γ.piecePos p.1 (part.node p.1 p.2.castSucc)

lemma inscribedPolygonVertices_apply (part : CornerPreservingPartition γ.numPieces)
    (k : Fin γ.numPieces) (j : Fin (part.subCount k)) :
    γ.inscribedPolygonVertices part (part.toLinearIdx ⟨k, j⟩) = γ.piecePos k (part.node k j.castSucc) := by
  unfold inscribedPolygonVertices
  have h : part.vertexEquiv.symm (part.toLinearIdx ⟨k, j⟩) = ⟨k, j⟩ := part.vertexEquiv.left_inv ⟨k, j⟩
  rw [h]

lemma inscribedPolygonVertices_next (part : CornerPreservingPartition γ.numPieces)
    (k : Fin γ.numPieces) (j : Fin (part.subCount k)) :
    γ.inscribedPolygonVertices part
      (finNext (part.totalVertices_pos γ.numPieces_pos) (part.toLinearIdx ⟨k, j⟩)) =
      γ.piecePos k (part.node k j.succ) := by
  rw [part.toLinearIdx_next γ.numPieces_pos k j]
  split_ifs with h
  · rw [γ.inscribedPolygonVertices_apply]; rfl
  · rw [γ.inscribedPolygonVertices_apply]
    have h0 : part.node (finNext γ.numPieces_pos k) (⟨0, part.subCount_pos _⟩ : Fin _).castSucc = 0 :=
      part.node_zero _
    rw [h0, ← γ.piece_join k]
    congr 1
    have hj : j.succ = Fin.last (part.subCount k) := Fin.ext (by simp; omega)
    rw [hj, part.node_last]

/-- Every corner vertex `v_k = γ_k(0)` is preserved verbatim in `inscribedPolygonVertices`. -/
lemma inscribedPolygonVertices_preserves_corner (part : CornerPreservingPartition γ.numPieces)
    (k : Fin γ.numPieces) :
    γ.inscribedPolygonVertices part (part.toLinearIdx ⟨k, ⟨0, part.subCount_pos k⟩⟩) = γ.corner k := by
  rw [γ.inscribedPolygonVertices_apply]; exact congrArg (γ.piecePos k) (part.node_zero k)

/-- A corner-preserving partition `part` is `c_gap`-admissible for `γ` if every partition node on a
crossing piece stays at distance `≥ c_gap * part.mesh` from every crossing parameter on that piece. -/
def IsAdmissiblePartition (c_gap : ℝ) (part : CornerPreservingPartition γ.numPieces) : Prop :=
  ∀ p ∈ γ.crossingParams, ∀ j : Fin (part.subCount p.1 + 1),
    c_gap * part.mesh γ.numPieces_pos ≤ |part.node p.1 j - p.2|

/-- For simple piecewise-`C¹` loops (`γ.crossings = []`), EVERY corner-preserving partition is
automatically `c_gap`-admissible for every `c_gap`. -/
lemma isAdmissiblePartition_of_simple (hsimple : γ.crossings = [])
    (c_gap : ℝ) (part : CornerPreservingPartition γ.numPieces) :
    γ.IsAdmissiblePartition c_gap part := by
  intro p hp; simp [crossingParams, hsimple] at hp

/-- **Pigeonhole Existence of Admissible Corner-Preserving Partitions:**
for EVERY `γ : GenericPiecewiseC1Loop`, there exist `c_gap > 0` and `N₀ ≥ 1` such that for every
`n ≥ N₀` there is a `c_gap`-admissible shifted-uniform corner-preserving partition `partSeq n` with
`(partSeq n).mesh ≤ 1 / n`. -/
theorem exists_admissible_partition_seq :
    ∃ (c_gap : ℝ) (N₀ : ℕ) (partSeq : ℕ → CornerPreservingPartition γ.numPieces),
      0 < c_gap ∧ 1 ≤ N₀ ∧
      (∀ n : ℕ, N₀ ≤ n → (partSeq n).mesh γ.numPieces_pos ≤ 1 / (n : ℝ) ∧
        γ.IsAdmissiblePartition c_gap (partSeq n)) := by
  let M : ℕ := γ.crossingParams.length + 2
  let c_gap : ℝ := 1 / (2 * (M : ℝ))
  have hc_pos : 0 < c_gap := by positivity
  have hbd_end : ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ p ∈ γ.crossingParams, d₀ ≤ p.2 ∧ d₀ ≤ 1 - p.2 := by
    have hgen : ∀ l : List (Fin γ.numPieces × ℝ), (∀ p ∈ l, 0 < min p.2 (1 - p.2)) →
        ∃ d : ℝ, 0 < d ∧ ∀ p ∈ l, d ≤ min p.2 (1 - p.2) := by
      intro l; induction l with
      | nil => intro _; exact ⟨1, zero_lt_one, fun _ h => by cases h⟩
      | cons x xs ih =>
        intro h
        obtain ⟨d, hd, hle⟩ := ih fun p hp => h p (List.mem_cons_of_mem x hp)
        refine ⟨min (min x.2 (1 - x.2)) d, lt_min (h x (List.mem_cons_self ..)) hd, fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hxs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hle p hxs)
    obtain ⟨d₀, hd₀, hle⟩ := hgen γ.crossingParams fun p hp =>
      lt_min (γ.crossingParams_mem_Ioo hp).1 (sub_pos.mpr (γ.crossingParams_mem_Ioo hp).2)
    exact ⟨d₀, hd₀, fun p hp => ⟨(hle p hp).trans (min_le_left _ _), (hle p hp).trans (min_le_right _ _)⟩⟩
  obtain ⟨d₀, hd₀_pos, hd₀_spec⟩ := hbd_end
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / d₀)
  let N₀ : ℕ := max N₁ 2
  have hex_shift : ∀ n : ℕ, 1 ≤ n →
      ∃ α : ℝ, c_gap ≤ α ∧ α ≤ 1 - c_gap ∧
        ∀ p ∈ γ.crossingParams, c_gap ≤ circDist α ((n : ℝ) * p.2) := by
    intro n _
    let pts : List ℝ := 0 :: γ.crossingParams.map fun p => (n : ℝ) * p.2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let bin : ℝ → Fin M := fun x =>
      ⟨Nat.floor ((M : ℝ) * Int.fract x),
        (Nat.floor_lt (by positivity)).mpr (by nlinarith only [Int.fract_lt_one x, hM_pos])⟩
    have hused_card : (pts.map bin).toFinset.card < Fintype.card (Fin M) := by
      calc (pts.map bin).toFinset.card ≤ (pts.map bin).length := List.toFinset_card_le _
        _ = pts.length := List.length_map _
        _ < M := by simp [pts, M]
        _ = Fintype.card (Fin M) := (Fintype.card_fin M).symm
    obtain ⟨j, -, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_card
    let α : ℝ := ((j.1 : ℝ) + 1 / 2) / (M : ℝ)
    have hα_lo : c_gap ≤ α := by
      dsimp only [c_gap, α]; rw [div_le_div_iff₀ (by positivity) hM_pos]
      nlinarith only [Nat.cast_nonneg (α := ℝ) j.1, hM_pos]
    have hα_hi : c_gap ≤ 1 - α := by
      dsimp only [c_gap, α]
      have hjm : (j.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.2
      have h1 : 1 - ((j.1 : ℝ) + 1 / 2) / (M : ℝ) = ((M : ℝ) - (j.1 : ℝ) - 1 / 2) / (M : ℝ) := by
        field_simp [hM_pos.ne']; ring
      rw [h1, div_le_div_iff₀ (by positivity) hM_pos]; nlinarith only [hjm, hM_pos]
    have havoid : ∀ x ∈ pts, c_gap ≤ circDist α x := by
      intro x hx
      have hbin_ne : bin x ≠ j := fun heq =>
        hj_not (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, heq⟩))
      set u := Int.fract x
      have hu0 : 0 ≤ u := Int.fract_nonneg x
      have hu1 : u < 1 := Int.fract_lt_one x
      rw [show circDist α x = circDist α u by
        have hx_eq : x = u + (⌊x⌋ : ℝ) := by dsimp only [u]; linarith [Int.fract_add_floor x]
        rw [hx_eq, circDist_add_int_right]]
      obtain ⟨k, hk⟩ := exists_int_abs_eq_circDist α u
      rw [← hk]
      by_cases hk0 : k = 0
      · subst hk0; simp only [Int.cast_zero, sub_zero]
        have hb_ne : Nat.floor ((M : ℝ) * u) ≠ j.1 := fun h => hbin_ne (Fin.ext h)
        rcases lt_or_gt_of_ne hb_ne with hlt | hgt
        · have hle : (M : ℝ) * u < ((j.1 : ℕ) : ℝ) := by
            have h1 : (M : ℝ) * u < (Nat.floor ((M : ℝ) * u) : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 : (Nat.floor ((M : ℝ) * u) : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
            linarith only [h1, h2]
          have hu_lt : u < (j.1 : ℝ) / (M : ℝ) := (lt_div_iff₀ hM_pos).mpr (by linarith only [hle])
          have hdiff : c_gap ≤ α - u := by
            dsimp only [c_gap, α]
            have h1 : ((j.1 : ℝ) + 1 / 2) / (M : ℝ) - (j.1 : ℝ) / (M : ℝ) = 1 / (2 * (M : ℝ)) := by
              field_simp [hM_pos.ne']; ring
            linarith only [hu_lt, h1]
          exact hdiff.trans (le_abs_self _)
        · have hge : ((j.1 : ℕ) : ℝ) + 1 ≤ (M : ℝ) * u := by
            have h1 : (Nat.floor ((M : ℝ) * u) : ℝ) ≤ (M : ℝ) * u := Nat.floor_le (by positivity)
            have h2 : (j.1 : ℝ) + 1 ≤ (Nat.floor ((M : ℝ) * u) : ℝ) := by exact_mod_cast hgt
            linarith only [h1, h2]
          have hu_ge : ((j.1 : ℝ) + 1) / (M : ℝ) ≤ u := (div_le_iff₀ hM_pos).mpr (by linarith only [hge])
          have hdiff : c_gap ≤ u - α := by
            dsimp only [c_gap, α]
            have h1 : ((j.1 : ℝ) + 1) / (M : ℝ) - ((j.1 : ℝ) + 1 / 2) / (M : ℝ) = 1 / (2 * (M : ℝ)) := by
              field_simp [hM_pos.ne']; ring
            linarith only [hu_ge, h1]
          exact hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      · rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
        · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
          exact (hα_lo.trans (by linarith only [hu1, hk1])).trans (le_abs_self _)
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
          exact (hα_hi.trans (by linarith only [hu0, hk1])).trans (neg_le_abs _)
    exact ⟨α, hα_lo, by linarith only [hα_hi],
      fun p hp => havoid _ (List.mem_cons_of_mem 0 (List.mem_map.mpr ⟨p, hp, rfl⟩))⟩
  let partSeq : ℕ → CornerPreservingPartition γ.numPieces := fun n =>
    if hn : 1 ≤ n then
      let h := hex_shift n hn
      let α := Classical.choose h
      let hα := Classical.choose_spec h
      CornerPreservingPartition.shiftedUniformPartition γ.numPieces n (by omega) α
        (lt_of_lt_of_le hc_pos hα.1) (by linarith only [hc_pos, hα.2.1])
    else
      CornerPreservingPartition.uniformPartition γ.numPieces 1 Nat.zero_lt_one
  refine ⟨c_gap, N₀, partSeq, hc_pos, by omega, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  dsimp only [partSeq]; rw [dif_pos hn1]
  set α := Classical.choose (hex_shift n hn1)
  have hα := Classical.choose_spec (hex_shift n hn1)
  set P_sh := CornerPreservingPartition.shiftedUniformPartition γ.numPieces n hn_pos α
      (lt_of_lt_of_le hc_pos hα.1) (by linarith only [hc_pos, hα.2.1])
  have hmesh_le : P_sh.mesh γ.numPieces_pos ≤ 1 / (n : ℝ) :=
    CornerPreservingPartition.shiftedUniformPartition_mesh_le γ.numPieces n γ.numPieces_pos hn_pos _ _
  refine ⟨hmesh_le, fun p hp j => ?_⟩
  have hc_le_one : c_gap ≤ 1 := by
    dsimp only [c_gap, M]
    have hM1 : (1 : ℝ) ≤ (γ.crossingParams.length + 2 : ℕ) := by
      exact_mod_cast (by omega : 1 ≤ γ.crossingParams.length + 2)
    rw [div_le_one (by positivity)]; linarith only [hM1]
  have h1n_lt_d0 : 1 / (n : ℝ) < d₀ := by
    have hgt : 1 / d₀ < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_left _ _).trans hn))
    rw [div_lt_iff₀ hn_rpos]; linarith only [(div_lt_iff₀ hd₀_pos).mp hgt]
  have hd_p := hd₀_spec p hp
  have hnode_def : P_sh.node p.1 j =
      if j.1 = 0 then 0 else if j.1 = n + 1 then 1 else (((j.1 - 1 : ℕ) : ℝ) + α) / (n : ℝ) := rfl
  rw [hnode_def]
  split_ifs with h0 hlast
  · rw [zero_sub, abs_neg, abs_of_pos (γ.crossingParams_mem_Ioo hp).1]
    calc c_gap * P_sh.mesh γ.numPieces_pos
        ≤ 1 * (1 / (n : ℝ)) :=
          mul_le_mul hc_le_one hmesh_le (P_sh.mesh_pos _).le zero_le_one
      _ = 1 / (n : ℝ) := one_mul _
      _ ≤ d₀ := h1n_lt_d0.le
      _ ≤ p.2 := hd_p.1
  · rw [abs_of_pos (sub_pos.mpr (γ.crossingParams_mem_Ioo hp).2)]
    calc c_gap * P_sh.mesh γ.numPieces_pos
        ≤ 1 * (1 / (n : ℝ)) :=
          mul_le_mul hc_le_one hmesh_le (P_sh.mesh_pos _).le zero_le_one
      _ = 1 / (n : ℝ) := one_mul _
      _ ≤ d₀ := h1n_lt_d0.le
      _ ≤ 1 - p.2 := hd_p.2
  · have hcd := hα.2.2 p hp
    have hle_cd : circDist α ((n : ℝ) * p.2) ≤
        |α - (n : ℝ) * p.2 - ((-((j.1 - 1 : ℕ) : ℤ) : ℤ) : ℝ)| :=
      circDist_le_abs_sub_int α ((n : ℝ) * p.2) (-((j.1 - 1 : ℕ) : ℤ))
    have hrew : |(((j.1 - 1 : ℕ) : ℝ) + α) / (n : ℝ) - p.2| =
        |α - (n : ℝ) * p.2 - ((-((j.1 - 1 : ℕ) : ℤ) : ℤ) : ℝ)| / (n : ℝ) := by
      have heq1 : (((j.1 - 1 : ℕ) : ℝ) + α) / (n : ℝ) - p.2 =
          (α - (n : ℝ) * p.2 - ((-((j.1 - 1 : ℕ) : ℤ) : ℤ) : ℝ)) / (n : ℝ) := by
        push_cast; field_simp [hn_rpos.ne']; ring
      rw [heq1, abs_div, abs_of_pos hn_rpos]
    rw [hrew]
    calc c_gap * P_sh.mesh γ.numPieces_pos
        ≤ c_gap * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hmesh_le hc_pos.le
      _ = c_gap / (n : ℝ) := by ring
      _ ≤ |α - (n : ℝ) * p.2 - ((-((j.1 - 1 : ℕ) : ℤ) : ℤ) : ℝ)| / (n : ℝ) :=
          div_le_div_of_nonneg_right (hcd.trans hle_cd) hn_rpos.le

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
