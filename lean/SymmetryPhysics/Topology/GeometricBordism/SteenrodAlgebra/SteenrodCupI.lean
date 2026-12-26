/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SimplicialOrderFaces

/-!
# Simplicial Steenrod Cup-`i` Products and Fundamental Coboundary Identity over `ZMod 2`

This module constructs Steenrod's (1947) explicit combinatorial cup-`i` products `a ⌣_i b`
for all `i : ℕ` on mod-2 simplicial cochains of any `SimplicialFaceComplex`, identifies
`cupI 0` with the Alexander–Whitney cup product, proves `a ⌣_n a = a` on the diagonal over
`ZMod 2`, and proves Steenrod's fundamental coboundary identity for all `i : ℕ` by an exact
`Finset` telescoping argument.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces

universe u v

/-! ## Elementary `ZMod 2` Cancellation Helpers -/

lemma zmod2_cancel_pairs (sA sB tA tB : ZMod 2) :
    sA + sB + (sA + tA) + (sB + tB) = tA + tB := by
  calc sA + sB + (sA + tA) + (sB + tB) = (sA + sA) + (sB + sB) + (tA + tB) := by simp only [add_left_comm, add_comm]
    _ = tA + tB := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]

lemma zmod2_eq_of_add3_eq_zero {l a b : ZMod 2} (h : l + a + b = 0) : l = a + b := by
  have h1 := congrArg (· + (a + b)) h
  simpa only [zero_add, add_assoc, add_left_comm, add_comm, zmod2_add_self, add_zero] using
    (calc l = l + (a + a) + (b + b) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      _ = (l + a + b) + (a + b) := by simp only [add_left_comm, add_comm]
      _ = 0 + (a + b) := h1
      _ = a + b := zero_add _)

lemma zmod2_eq_of_add3_eq_add2 {l a b c d : ZMod 2} (h : l + a + b = c + d) : l = a + b + c + d := by
  calc l = l + (a + a) + (b + b) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
    _ = (l + a + b) + (a + b) := by simp only [add_left_comm, add_comm]
    _ = (c + d) + (a + b) := by rw [h]
    _ = a + b + c + d := by simp only [add_left_comm, add_comm]

lemma zmod2_cancel_quad (a b c d : ZMod 2) : a + b + (c + d) + (a + d) = b + c := by
  calc a + b + (c + d) + (a + d) = (a + a) + (d + d) + (b + c) := by simp only [add_left_comm, add_comm]
    _ = b + c := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add]

lemma zmod2_cancel_triple (x y z : ZMod 2) : x + y + z + (z + y) = x := by
  calc x + y + z + (z + y) = x + (y + y) + (z + z) := by simp only [add_left_comm, add_comm]
    _ = x := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

/-! ## Steenrod Alternating-Block Partitions and Cup-`i` Products -/

/-- Number of overlap vertices in `U` strictly less than `x`. -/
def blockIdx {n : ℕ} (U : Finset (Fin (n + 1))) (x : Fin (n + 1)) : ℕ :=
  (U.filter (· < x)).card

/-- The even-block vertex subset `A(U) ⊆ Fin (n + 1)` associated with overlap set `U`. -/
def cupASet {n : ℕ} (U : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun x => x ∈ U ∨ blockIdx U x % 2 = 0

/-- The odd-block vertex subset `B(U) ⊆ Fin (n + 1)` associated with overlap set `U`. -/
def cupBSet {n : ℕ} (U : Finset (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun x => x ∈ U ∨ blockIdx U x % 2 = 1

lemma subset_cupASet {n : ℕ} (U : Finset (Fin (n + 1))) : U ⊆ cupASet U := fun _ h => by simp [cupASet, h]
lemma subset_cupBSet {n : ℕ} (U : Finset (Fin (n + 1))) : U ⊆ cupBSet U := fun _ h => by simp [cupBSet, h]
lemma cupBSet_empty {n : ℕ} : cupBSet (∅ : Finset (Fin (n + 1))) = ∅ := by ext x; simp [cupBSet, blockIdx]
lemma cupASet_univ {n : ℕ} : cupASet (Finset.univ : Finset (Fin (n + 1))) = Finset.univ := by ext x; simp [cupASet]
lemma cupBSet_univ {n : ℕ} : cupBSet (Finset.univ : Finset (Fin (n + 1))) = Finset.univ := by ext x; simp [cupBSet]

lemma cupASet_sdiff_union_cupBSet_sdiff {n : ℕ} (U : Finset (Fin (n + 1))) :
    (cupASet U \ U) ∪ (cupBSet U \ U) = Finset.univ \ U := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, cupASet, cupBSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases h : x ∈ U
  · simp [h]
  · simp [h]; omega

lemma disjoint_cupASet_sdiff_cupBSet_sdiff {n : ℕ} (U : Finset (Fin (n + 1))) :
    Disjoint (cupASet U \ U) (cupBSet U \ U) := by
  rw [Finset.disjoint_left]
  intro x hA hB
  simp only [Finset.mem_sdiff, cupASet, cupBSet, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
  have h1 : blockIdx U x % 2 = 0 := hA.1.resolve_left hA.2
  have h2 : blockIdx U x % 2 = 1 := hB.1.resolve_left hB.2
  omega

lemma blockIdx_map_succAbove {n : ℕ} (U' : Finset (Fin (n + 1))) (k : Fin (n + 2))
    (x' : Fin (n + 1)) :
    blockIdx (U'.map k.succAboveOrderEmb.toEmbedding) (k.succAbove x') = blockIdx U' x' := by
  unfold blockIdx
  have h : (U'.map k.succAboveOrderEmb.toEmbedding).filter (· < k.succAbove x') =
      (U'.filter (· < x')).map k.succAboveOrderEmb.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Fin.succAboveOrderEmb_apply]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
      exact ⟨a, ⟨ha, (Fin.strictMono_succAbove k).lt_iff_lt.mp hlt⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, (Fin.strictMono_succAbove k) hlt⟩
  rw [h, Finset.card_map]

lemma cupASet_map_succAbove {n : ℕ} (U' : Finset (Fin (n + 1))) (k : Fin (n + 2)) :
    (cupASet U').map k.succAboveOrderEmb.toEmbedding =
      (cupASet (U'.map k.succAboveOrderEmb.toEmbedding)).erase k := by
  ext y
  simp only [Finset.mem_map, Finset.mem_erase, cupASet, Finset.mem_filter, Finset.mem_univ,
    true_and, RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
  refine ⟨fun ⟨x', hx', hxy⟩ => ⟨hxy ▸ Fin.succAbove_ne k x', by
      rw [← hxy, blockIdx_map_succAbove]
      exact hx'.elim (fun h => Or.inl ⟨x', h, rfl⟩) Or.inr⟩,
    fun ⟨hne, hy⟩ => by
      obtain ⟨x', rfl⟩ := Fin.exists_succAbove_eq hne
      rw [blockIdx_map_succAbove] at hy
      exact ⟨x', hy.elim (fun ⟨a, ha, heq⟩ => Or.inl ((Fin.strictMono_succAbove k).injective heq ▸ ha)) Or.inr, rfl⟩⟩

lemma cupBSet_map_succAbove {n : ℕ} (U' : Finset (Fin (n + 1))) (k : Fin (n + 2)) :
    (cupBSet U').map k.succAboveOrderEmb.toEmbedding =
      (cupBSet (U'.map k.succAboveOrderEmb.toEmbedding)).erase k := by
  ext y
  simp only [Finset.mem_map, Finset.mem_erase, cupBSet, Finset.mem_filter, Finset.mem_univ,
    true_and, RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
  refine ⟨fun ⟨x', hx', hxy⟩ => ⟨hxy ▸ Fin.succAbove_ne k x', by
      rw [← hxy, blockIdx_map_succAbove]
      exact hx'.elim (fun h => Or.inl ⟨x', h, rfl⟩) Or.inr⟩,
    fun ⟨hne, hy⟩ => by
      obtain ⟨x', rfl⟩ := Fin.exists_succAbove_eq hne
      rw [blockIdx_map_succAbove] at hy
      exact ⟨x', hy.elim (fun ⟨a, ha, heq⟩ => Or.inl ((Fin.strictMono_succAbove k).injective heq ▸ ha)) Or.inr, rfl⟩⟩

/-- Steenrod's cup-`i` product evaluated on `m`-simplices (explicit output degree `m`). -/
def cupIAt (S : SimplicialFaceComplex.{u}) (p q i m : ℕ) (a : Cochain S p) (b : Cochain S q) : Cochain S m :=
  fun σ => ∑ U ∈ (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (fun U => U.card = i + 1),
      evalFace S a (cupASet U) σ * evalFace S b (cupBSet U) σ

/-- Steenrod's cup-`i` product `a ⌣_i b : Cochain S (p + q - i)`. -/
def cupI (S : SimplicialFaceComplex.{u}) {p q : ℕ} (i : ℕ) (a : Cochain S p) (b : Cochain S q) :
    Cochain S (p + q - i) := cupIAt S p q i (p + q - i) a b

lemma cupIAt_add_left (S : SimplicialFaceComplex.{u}) (p q i m : ℕ) (a₁ a₂ : Cochain S p) (b : Cochain S q) :
    cupIAt S p q i m (a₁ + a₂) b = cupIAt S p q i m a₁ b + cupIAt S p q i m a₂ b := by
  funext σ; simp only [cupIAt, Pi.add_apply, evalFace_add, add_mul, Finset.sum_add_distrib]

lemma cupIAt_add_right (S : SimplicialFaceComplex.{u}) (p q i m : ℕ) (a : Cochain S p) (b₁ b₂ : Cochain S q) :
    cupIAt S p q i m a (b₁ + b₂) = cupIAt S p q i m a b₁ + cupIAt S p q i m a b₂ := by
  funext σ; simp only [cupIAt, Pi.add_apply, evalFace_add, mul_add, Finset.sum_add_distrib]

lemma cupIAt_smul_left (S : SimplicialFaceComplex.{u}) (p q i m : ℕ) (r : ZMod 2) (a : Cochain S p) (b : Cochain S q) :
    cupIAt S p q i m (r • a) b = r • cupIAt S p q i m a b := by
  funext σ; simp only [cupIAt, Pi.smul_apply, smul_eq_mul, evalFace_smul, mul_assoc, Finset.mul_sum]

lemma cupIAt_smul_right (S : SimplicialFaceComplex.{u}) (p q i m : ℕ) (r : ZMod 2) (a : Cochain S p) (b : Cochain S q) :
    cupIAt S p q i m a (r • b) = r • cupIAt S p q i m a b := by
  funext σ; simp only [cupIAt, Pi.smul_apply, smul_eq_mul, evalFace_smul, mul_left_comm, Finset.mul_sum]

lemma cupIAt_zero_left (S : SimplicialFaceComplex.{u}) (p q i m : ℕ) (b : Cochain S q) :
    cupIAt S p q i m 0 b = 0 := by funext σ; simp [cupIAt, evalFace_zero]

lemma cupIAt_zero_right (S : SimplicialFaceComplex.{u}) (p q i m : ℕ) (a : Cochain S p) :
    cupIAt S p q i m a 0 = 0 := by funext σ; simp [cupIAt, evalFace_zero]

lemma pullback_cupIAt {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) (p q i m : ℕ) (a : Cochain T p) (b : Cochain T q) :
    pullback φ m (cupIAt T p q i m a b) =
      cupIAt S p q i m (pullback φ p a) (pullback φ q b) := by
  funext σ
  show cupIAt T p q i m a b (φ.toFun σ) = cupIAt S p q i m (pullback φ p a) (pullback φ q b) σ
  unfold cupIAt
  exact Finset.sum_congr rfl fun U _ => by rw [evalFace_pullback, evalFace_pullback]

/-- On the diagonal `p = q = i = m = n`, `a ⌣_n a = a` on the cochain level over `ZMod 2`. -/
theorem cupIAt_diag_self (S : SimplicialFaceComplex.{u}) (n : ℕ) (a : Cochain S n) :
    cupIAt S n n n n a a = a := by
  funext σ
  unfold cupIAt
  have hfilt :
      (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun U => U.card = n + 1) =
        {Finset.univ} := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hc => Finset.eq_univ_of_card U (by simpa using hc), fun h => by subst h; simp⟩
  rw [hfilt, Finset.sum_singleton, cupASet_univ, cupBSet_univ]
  unfold evalFace
  have hcard : (Finset.univ : Finset (Fin (n + 1))).card = n + 1 := by simp
  rw [dif_pos hcard, orderEmb_fin_self_eq_refl ((Finset.univ : Finset (Fin (n + 1))).orderEmbOfFin hcard),
    S.restrictFace_refl, zmod2_mul_self]

/-! ## Identification of `cupI 0` with the Alexander–Whitney Cup Product -/

/-- Front `(p + 1)`-vertex face embedding `Fin (p + 1) ↪o Fin (p + q + 1)`. -/
def frontFaceEmb (p q : ℕ) : Fin (p + 1) ↪o Fin (p + q + 1) :=
  OrderEmbedding.ofStrictMono (fun j => ⟨j.val, by omega⟩) (fun _ _ h => h)

/-- Back `(q + 1)`-vertex face embedding `Fin (q + 1) ↪o Fin (p + q + 1)`. -/
def backFaceEmb (p q : ℕ) : Fin (q + 1) ↪o Fin (p + q + 1) :=
  OrderEmbedding.ofStrictMono (fun j => ⟨p + j.val, by omega⟩) (fun _ _ h => Nat.add_lt_add_left h p)

/-- The Alexander–Whitney cup product on mod-2 cochains. -/
def awCup (S : SimplicialFaceComplex.{u}) {p q : ℕ} (a : Cochain S p) (b : Cochain S q) : Cochain S (p + q) :=
  fun σ => a (S.restrictFace (frontFaceEmb p q) σ) * b (S.restrictFace (backFaceEmb p q) σ)

lemma blockIdx_singleton {n : ℕ} (k x : Fin (n + 1)) :
    blockIdx ({k} : Finset (Fin (n + 1))) x = if k < x then 1 else 0 := by
  unfold blockIdx
  by_cases h : k < x
  · rw [if_pos h, show ({k} : Finset (Fin (n + 1))).filter (· < x) = {k} from by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hy => hy.1, fun hy => ⟨hy, hy ▸ h⟩⟩, Finset.card_singleton]
  · rw [if_neg h, show ({k} : Finset (Fin (n + 1))).filter (· < x) = ∅ from by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]; rintro rfl; exact h, Finset.card_empty]

lemma cupASet_singleton {n : ℕ} (k : Fin (n + 1)) :
    cupASet ({k} : Finset (Fin (n + 1))) = Finset.univ.filter (· ≤ k) := by
  ext x; simp only [cupASet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, blockIdx_singleton]
  by_cases hx : x = k
  · subst hx; simp
  · by_cases hlt : k < x
    · simp [hx, hlt, not_le.mpr hlt]
    · simp [hlt, le_of_not_gt hlt]

lemma cupBSet_singleton {n : ℕ} (k : Fin (n + 1)) :
    cupBSet ({k} : Finset (Fin (n + 1))) = Finset.univ.filter (k ≤ ·) := by
  ext x; simp only [cupBSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, blockIdx_singleton]
  by_cases hx : x = k
  · subst hx; simp
  · by_cases hlt : k < x
    · simp [hlt, le_of_lt hlt]
    · simp [hx, hlt, show ¬ (k ≤ x) from fun h => hx (le_antisymm (le_of_not_gt hlt) h)]

lemma card_filter_le_fin {n : ℕ} (k : Fin (n + 1)) :
    (Finset.univ.filter (· ≤ k)).card = k.val + 1 := by
  let g : Fin (k.val + 1) → Fin (n + 1) :=
    fun j => ⟨j.val, by have := j.isLt; have := k.isLt; omega⟩
  have hginj : Function.Injective g :=
    fun a b h => Fin.ext (show a.val = b.val from congrArg (fun x : Fin (n + 1) => x.val) h)
  have hbij : Finset.univ.filter (· ≤ k) = Finset.univ.image g := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hle => ⟨⟨x.val, Nat.lt_succ_of_le hle⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ => by rw [← hj]; exact Nat.le_of_lt_succ j.isLt⟩
  rw [hbij, Finset.card_image_of_injective _ hginj]; simp

lemma card_filter_ge_fin {n : ℕ} (k : Fin (n + 1)) :
    (Finset.univ.filter (k ≤ ·)).card = n + 1 - k.val := by
  let g : Fin (n + 1 - k.val) → Fin (n + 1) :=
    fun j => ⟨k.val + j.val, by have := j.isLt; have := k.isLt; omega⟩
  have hginj : Function.Injective g := fun a b h =>
    Fin.ext (Nat.add_left_cancel (show k.val + a.val = k.val + b.val from
      congrArg (fun x : Fin (n + 1) => x.val) h))
  have hbij : Finset.univ.filter (k ≤ ·) = Finset.univ.image g := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hle => ⟨⟨x.val - k.val, by have := x.isLt; omega⟩, Fin.ext (Nat.add_sub_of_le hle)⟩,
      fun ⟨j, hj⟩ => by rw [← hj]; exact Nat.le_add_right k.val j.val⟩
  rw [hbij, Finset.card_image_of_injective _ hginj]; simp

/-- `cupI 0` coincides with the Alexander–Whitney cup product on cochains. -/
theorem cupI_zero_eq_awCup (S : SimplicialFaceComplex.{u}) {p q : ℕ}
    (a : Cochain S p) (b : Cochain S q) :
    cupI S 0 a b = awCup S a b := by
  funext σ
  change cupIAt S p q 0 (p + q) a b σ = awCup S a b σ
  unfold cupIAt
  let k₀ : Fin (p + q + 1) := ⟨p, by omega⟩
  have hmem : ({k₀} : Finset (Fin (p + q + 1))) ∈
      (Finset.univ : Finset (Finset (Fin (p + q + 1)))).filter (fun U => U.card = 1) := by simp
  rw [Finset.sum_eq_single ({k₀} : Finset (Fin (p + q + 1)))]
  · rw [cupASet_singleton, cupBSet_singleton]
    have hA : (Finset.univ.filter (· ≤ k₀)).card = p + 1 := card_filter_le_fin k₀
    have hB : (Finset.univ.filter (k₀ ≤ ·)).card = q + 1 := by
      rw [card_filter_ge_fin]; simp only [k₀]; omega
    unfold evalFace awCup
    rw [dif_pos hA, dif_pos hB]
    have heA : (Finset.univ.filter (· ≤ k₀)).orderEmbOfFin hA = frontFaceEmb p q := by
      symm
      exact Finset.orderEmbOfFin_unique' hA fun j => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.le_of_lt_succ j.isLt
    have heB : (Finset.univ.filter (k₀ ≤ ·)).orderEmbOfFin hB = backFaceEmb p q := by
      symm
      exact Finset.orderEmbOfFin_unique' hB fun j => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.le_add_right p j.val
    rw [heA, heB]
  · intro U hU hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hU
    have hk : k ≠ k₀ := fun h => hne (congrArg _ h)
    rw [cupASet_singleton]
    have hcard : (Finset.univ.filter (· ≤ k)).card ≠ p + 1 := by
      rw [card_filter_le_fin]; intro heq; exact hk (Fin.ext (by simp only [k₀]; omega))
    unfold evalFace; rw [dif_neg hcard, zero_mul]
  · intro h; exact absurd hmem h

/-! ## Steenrod's Fundamental Coboundary Identity (Telescoping Proof) -/

/-- Cut-position even-block subset interpolating from `cupBSet V` (`t = 0`) to `cupASet V`
(`t = Fin.last (n + 1)`). -/
def flipASet {n : ℕ} (V : Finset (Fin (n + 1))) (t : Fin (n + 2)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun y =>
    y ∈ V ∨ (if y.val < t.val then blockIdx V y % 2 = 0 else blockIdx V y % 2 = 1)

/-- Cut-position odd-block subset interpolating from `cupASet V` (`t = 0`) to `cupBSet V`
(`t = Fin.last (n + 1)`). -/
def flipBSet {n : ℕ} (V : Finset (Fin (n + 1))) (t : Fin (n + 2)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun y =>
    y ∈ V ∨ (if y.val < t.val then blockIdx V y % 2 = 1 else blockIdx V y % 2 = 0)

lemma flipASet_zero {n : ℕ} (V : Finset (Fin (n + 1))) : flipASet V 0 = cupBSet V := by
  ext y; simp [flipASet, cupBSet]
lemma flipBSet_zero {n : ℕ} (V : Finset (Fin (n + 1))) : flipBSet V 0 = cupASet V := by
  ext y; simp [flipBSet, cupASet]
lemma flipASet_last {n : ℕ} (V : Finset (Fin (n + 1))) : flipASet V (Fin.last (n + 1)) = cupASet V := by
  ext y; simp [flipASet, cupASet, Nat.le_of_lt_succ y.isLt]
lemma flipBSet_last {n : ℕ} (V : Finset (Fin (n + 1))) : flipBSet V (Fin.last (n + 1)) = cupBSet V := by
  ext y; simp [flipBSet, cupBSet, Nat.le_of_lt_succ y.isLt]

lemma flipASet_mem_eq {n : ℕ} (V : Finset (Fin (n + 1))) {x : Fin (n + 1)} (hx : x ∈ V) :
    flipASet V x.castSucc = flipASet V x.succ := by
  ext y; simp only [flipASet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
  by_cases hy : y = x
  · subst hy; simp [hx]
  · have : y.val ≠ x.val := fun h => hy (Fin.ext h)
    simp [show y.val < x.val ↔ y.val < x.val + 1 by omega]

lemma flipBSet_mem_eq {n : ℕ} (V : Finset (Fin (n + 1))) {x : Fin (n + 1)} (hx : x ∈ V) :
    flipBSet V x.castSucc = flipBSet V x.succ := by
  ext y; simp only [flipBSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
  by_cases hy : y = x
  · subst hy; simp [hx]
  · have : y.val ≠ x.val := fun h => hy (Fin.ext h)
    simp [show y.val < x.val ↔ y.val < x.val + 1 by omega]

lemma blockIdx_insert_of_not_mem {n : ℕ} (V : Finset (Fin (n + 1))) {x y : Fin (n + 1)}
    (hx : x ∉ V) :
    blockIdx (insert x V) y = blockIdx V y + if x < y then 1 else 0 := by
  unfold blockIdx
  by_cases hxy : x < y
  · have hf : (insert x V).filter (· < y) = insert x (V.filter (· < y)) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨by rintro ⟨rfl | hz, hlt⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hz, hlt⟩],
             by rintro (rfl | ⟨hz, hlt⟩) <;> [exact ⟨Or.inl rfl, hxy⟩; exact ⟨Or.inr hz, hlt⟩]⟩
    rw [hf, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_filter.mp h).1), if_pos hxy]
  · have hf : (insert x V).filter (· < y) = V.filter (· < y) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨by rintro ⟨rfl | hz, hlt⟩; exact absurd hlt hxy; exact ⟨hz, hlt⟩,
             fun ⟨hz, hlt⟩ => ⟨Or.inr hz, hlt⟩⟩
    rw [hf, if_neg hxy, add_zero]

private lemma flip_step_aux {n : ℕ} (V : Finset (Fin (n + 1))) {x y : Fin (n + 1)}
    (hx : x ∉ V) (hy : y ≠ x) (r : ℕ) (hr : r ≤ 1) :
    (y ∈ V ∨ (if y.val < x.val then blockIdx V y % 2 = r else blockIdx V y % 2 = 1 - r)) ↔
      (y ∈ insert x V ∨ blockIdx (insert x V) y % 2 = r) := by
  rw [blockIdx_insert_of_not_mem V hx]
  by_cases hlt : y.val < x.val
  · have hnot : ¬ (x < y) := not_lt.mpr (le_of_lt hlt)
    simp [hy, hlt, hnot]
  · have hgt : x < y := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hy)
    by_cases hyV : y ∈ V
    · simp [hy, hyV, hlt, hgt]
    · simp [hy, hyV, hlt, hgt]; omega

private lemma flip_step_succ_aux {n : ℕ} (V : Finset (Fin (n + 1))) {x y : Fin (n + 1)}
    (hx : x ∉ V) (hy : y ≠ x) (r : ℕ) (hr : r ≤ 1) :
    (y ∈ V ∨ (if y.val < x.val + 1 then blockIdx V y % 2 = r else blockIdx V y % 2 = 1 - r)) ↔
      (y ∈ insert x V ∨ blockIdx (insert x V) y % 2 = r) := by
  have hiff : y.val < x.val + 1 ↔ y.val < x.val := by
    have : y.val ≠ x.val := fun h => hy (Fin.ext h); omega
  simpa only [hiff] using flip_step_aux V hx hy r hr

lemma flip_not_mem_sum (S : SimplicialFaceComplex.{u}) {p q n : ℕ}
    (a : Cochain S p) (b : Cochain S q) (σ : S.simplex n)
    (V : Finset (Fin (n + 1))) {x : Fin (n + 1)} (hx : x ∉ V) :
    evalFace S a (flipASet V x.castSucc) σ * evalFace S b (flipBSet V x.castSucc) σ +
      evalFace S a (flipASet V x.succ) σ * evalFace S b (flipBSet V x.succ) σ =
    evalFace S a ((cupASet (insert x V)).erase x) σ * evalFace S b (cupBSet (insert x V)) σ +
      evalFace S a (cupASet (insert x V)) σ * evalFace S b ((cupBSet (insert x V)).erase x) σ := by
  have h1 := fun {y} (hy : y ≠ x) => flip_step_aux V hx hy 0 (by omega)
  have h2 := fun {y} (hy : y ≠ x) => flip_step_aux V hx hy 1 (by omega)
  have h3 := fun {y} (hy : y ≠ x) => flip_step_succ_aux V hx hy 0 (by omega)
  have h4 := fun {y} (hy : y ≠ x) => flip_step_succ_aux V hx hy 1 (by omega)
  rcases Nat.mod_two_eq_zero_or_one (blockIdx V x) with hp | hp
  · have h : flipASet V x.castSucc = (cupASet (insert x V)).erase x ∧
        flipBSet V x.castSucc = cupBSet (insert x V) ∧
        flipASet V x.succ = cupASet (insert x V) ∧
        flipBSet V x.succ = (cupBSet (insert x V)).erase x := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;>
        simp only [flipASet, flipBSet, cupASet, cupBSet, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ] <;>
        (by_cases hy : y = x
         · subst hy; simp [hx, hp]
         · try simp only [hy, ne_eq, not_false_eq_true, true_and]
           first | exact h1 hy | exact h2 hy | exact h3 hy | exact h4 hy)
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · have h : flipASet V x.castSucc = cupASet (insert x V) ∧
        flipBSet V x.castSucc = (cupBSet (insert x V)).erase x ∧
        flipASet V x.succ = (cupASet (insert x V)).erase x ∧
        flipBSet V x.succ = cupBSet (insert x V) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ext y <;>
        simp only [flipASet, flipBSet, cupASet, cupBSet, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ] <;>
        (by_cases hy : y = x
         · subst hy; simp [hx, hp]
         · try simp only [hy, ne_eq, not_false_eq_true, true_and]
           first | exact h1 hy | exact h2 hy | exact h3 hy | exact h4 hy)
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2, add_comm]

lemma zmod2_telescope : ∀ {n : ℕ} (f : Fin (n + 1) → ZMod 2),
    (∑ x : Fin n, (f x.castSucc + f x.succ)) = f 0 + f (Fin.last n)
  | 0, f => by simp [zmod2_add_self]
  | n + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have hih := zmod2_telescope (fun i : Fin (n + 1) => f i.castSucc)
      have hsum : (∑ i : Fin n, (f i.castSucc.castSucc + f i.castSucc.succ)) =
          ∑ i : Fin n, (f i.castSucc.castSucc + f i.succ.castSucc) :=
        Finset.sum_congr rfl fun i _ => by rw [Fin.succ_castSucc]
      rw [hsum, hih]
      change f 0 + f (Fin.last n).castSucc + (f (Fin.last n).castSucc + f (Fin.last (n + 1))) =
        f 0 + f (Fin.last (n + 1))
      rw [add_assoc, ← add_assoc (f (Fin.last n).castSucc), zmod2_add_self, zero_add]

/-- Core unconditional coboundary identity for `cupIAt` (holds for all `p, q, i, m : ℕ`). -/
theorem coboundary_cupIAt_core (S : SimplicialFaceComplex.{u}) (p q i m : ℕ)
    (a : Cochain S p) (b : Cochain S q) (σ : S.simplex (m + 1)) :
    coboundary S m (cupIAt S p q i m a b) σ +
      cupIAt S (p + 1) q i (m + 1) (coboundary S p a) b σ +
      cupIAt S p (q + 1) i (m + 1) a (coboundary S q b) σ =
    ∑ V ∈ (Finset.univ : Finset (Finset (Fin (m + 2)))).filter (fun V => V.card = i),
      (evalFace S a (cupASet V) σ * evalFace S b (cupBSet V) σ +
       evalFace S b (cupASet V) σ * evalFace S a (cupBSet V) σ) := by
  let S_U : Finset (Finset (Fin (m + 2))) := Finset.univ.filter (fun U => U.card = i + 1)
  let S_V : Finset (Finset (Fin (m + 2))) := Finset.univ.filter (fun V => V.card = i)
  let eA (A : Finset (Fin (m + 2))) := evalFace S a A σ
  let eB (B : Finset (Fin (m + 2))) := evalFace S b B σ
  have h1 :
      coboundary S m (cupIAt S p q i m a b) σ =
        ∑ U ∈ S_U, ((∑ k ∈ cupASet U \ U, eA ((cupASet U).erase k) * eB (cupBSet U)) +
           (∑ k ∈ cupBSet U \ U, eA (cupASet U) * eB ((cupBSet U).erase k))) := by
    simp only [coboundary_apply, cupIAt]
    rw [Finset.sum_sigma' (s := (Finset.univ : Finset (Fin (m + 2))))
      (t := fun _ => (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (fun U' => U'.card = i + 1))
      (f := fun k U' => evalFace S a (cupASet U') (S.face k σ) * evalFace S b (cupBSet U') (S.face k σ))]
    have hbij :
        (∑ p₁ ∈ (Finset.univ : Finset (Fin (m + 2))).sigma
            (fun _ => (Finset.univ : Finset (Finset (Fin (m + 1)))).filter (fun U' => U'.card = i + 1)),
          evalFace S a (cupASet p₁.2) (S.face p₁.1 σ) * evalFace S b (cupBSet p₁.2) (S.face p₁.1 σ)) =
        ∑ p₂ ∈ S_U.sigma (fun U => Finset.univ \ U),
          eA ((cupASet p₂.1).erase p₂.2) * eB ((cupBSet p₂.1).erase p₂.2) := by
      refine Finset.sum_bij
        (fun p₁ _ => ⟨p₁.2.map p₁.1.succAboveOrderEmb.toEmbedding, p₁.1⟩)
        (fun p₁ hp₁ => by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, S_U,
            Finset.mem_sdiff, Finset.mem_map, RelEmbedding.coe_toEmbedding,
            Fin.succAboveOrderEmb_apply, not_exists, not_and] at hp₁ ⊢
          exact ⟨by rw [Finset.card_map]; exact hp₁, fun x _ => Fin.succAbove_ne p₁.1 x⟩)
        (fun p₁ _ p₂ _ h => by
          have hk : p₁.1 = p₂.1 := congrArg Sigma.snd h
          cases p₁ with | mk k₁ U₁ => cases p₂ with | mk k₂ U₂ =>
          simp only at hk; subst hk
          have hU : U₁.map k₁.succAboveOrderEmb.toEmbedding =
              U₂.map k₁.succAboveOrderEmb.toEmbedding := by simpa using congrArg Sigma.fst h
          rw [Finset.map_inj.mp hU])
        (fun p₂ hp₂ => by
          rcases p₂ with ⟨U, k⟩
          simp only [Finset.mem_sigma, S_U, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff] at hp₂
          let U' : Finset (Fin (m + 1)) := Finset.univ.filter (fun x => k.succAbove x ∈ U)
          have hmap : U'.map k.succAboveOrderEmb.toEmbedding = U := by
            ext y; simp only [U', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
            exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => by
              have hne : y ≠ k := fun heq => hp₂.2 (heq ▸ hy)
              obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hne; exact ⟨x, hy, rfl⟩⟩
          refine ⟨⟨k, U'⟩, ?_, Sigma.ext hmap (heq_of_eq rfl)⟩
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          rw [← Finset.card_map k.succAboveOrderEmb.toEmbedding, hmap]; exact hp₂.1)
        (fun p₁ _ => by
          rw [evalFace_face, evalFace_face, cupASet_map_succAbove, cupBSet_map_succAbove])
    rw [hbij, ← Finset.sum_sigma' (f := fun U k => eA ((cupASet U).erase k) * eB ((cupBSet U).erase k))]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← cupASet_sdiff_union_cupBSet_sdiff U,
      Finset.sum_union (disjoint_cupASet_sdiff_cupBSet_sdiff U)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkB : k ∉ cupBSet U := fun h =>
        Finset.disjoint_left.mp (disjoint_cupASet_sdiff_cupBSet_sdiff U) hk
          (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hk).2⟩)
      rw [Finset.erase_eq_of_notMem hkB]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkA : k ∉ cupASet U := fun h =>
        Finset.disjoint_right.mp (disjoint_cupASet_sdiff_cupBSet_sdiff U) hk
          (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hk).2⟩)
      rw [Finset.erase_eq_of_notMem hkA]
  have h2 : cupIAt S (p + 1) q i (m + 1) (coboundary S p a) b σ =
      ∑ U ∈ S_U, ((∑ x ∈ cupASet U \ U, eA ((cupASet U).erase x) * eB (cupBSet U)) +
         (∑ x ∈ U, eA ((cupASet U).erase x) * eB (cupBSet U))) :=
    Finset.sum_congr rfl fun U _ => by
      change evalFace S (coboundary S p a) (cupASet U) σ * eB (cupBSet U) = _
      rw [evalFace_coboundary, Finset.sum_mul, ← Finset.sum_sdiff (subset_cupASet U), add_comm]
  have h3 : cupIAt S p (q + 1) i (m + 1) a (coboundary S q b) σ =
      ∑ U ∈ S_U, ((∑ x ∈ cupBSet U \ U, eA (cupASet U) * eB ((cupBSet U).erase x)) +
         (∑ x ∈ U, eA (cupASet U) * eB ((cupBSet U).erase x))) :=
    Finset.sum_congr rfl fun U _ => by
      change eA (cupASet U) * evalFace S (coboundary S q b) (cupBSet U) σ = _
      rw [evalFace_coboundary, Finset.mul_sum, ← Finset.sum_sdiff (subset_cupBSet U), add_comm]
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcancel :
      (∑ U ∈ S_U,
        ((∑ k ∈ cupASet U \ U, eA ((cupASet U).erase k) * eB (cupBSet U)) +
         (∑ k ∈ cupBSet U \ U, eA (cupASet U) * eB ((cupBSet U).erase k)) +
         ((∑ x ∈ cupASet U \ U, eA ((cupASet U).erase x) * eB (cupBSet U)) +
          (∑ x ∈ U, eA ((cupASet U).erase x) * eB (cupBSet U))) +
         ((∑ x ∈ cupBSet U \ U, eA (cupASet U) * eB ((cupBSet U).erase x)) +
          (∑ x ∈ U, eA (cupASet U) * eB ((cupBSet U).erase x))))) =
      ∑ U ∈ S_U, ∑ x ∈ U, (eA ((cupASet U).erase x) * eB (cupBSet U) +
         eA (cupASet U) * eB ((cupBSet U).erase x)) :=
    Finset.sum_congr rfl fun U _ => by rw [Finset.sum_add_distrib]; exact zmod2_cancel_pairs _ _ _ _
  rw [hcancel, Finset.sum_sigma' (s := S_U) (t := fun U => U)
    (f := fun U x => eA ((cupASet U).erase x) * eB (cupBSet U) + eA (cupASet U) * eB ((cupBSet U).erase x))]
  have hreindex :
      (∑ p₁ ∈ S_U.sigma (fun U => U),
        (eA ((cupASet p₁.1).erase p₁.2) * eB (cupBSet p₁.1) +
         eA (cupASet p₁.1) * eB ((cupBSet p₁.1).erase p₁.2))) =
      ∑ p₂ ∈ S_V.sigma (fun V => Finset.univ \ V),
        (eA (flipASet p₂.1 p₂.2.castSucc) * eB (flipBSet p₂.1 p₂.2.castSucc) +
         eA (flipASet p₂.1 p₂.2.succ) * eB (flipBSet p₂.1 p₂.2.succ)) := by
    refine Finset.sum_bij (fun p₁ _ => ⟨p₁.1.erase p₁.2, p₁.2⟩)
      (fun p₁ hp₁ => by
        simp only [Finset.mem_sigma, S_U, S_V, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff, Finset.mem_erase] at hp₁ ⊢
        exact ⟨by rw [Finset.card_erase_of_mem hp₁.2, hp₁.1]; rfl, fun h => h.1 rfl⟩)
      (fun p₁ hp₁ p₂ hp₂ h => by
        rcases p₁ with ⟨U₁, x₁⟩; rcases p₂ with ⟨U₂, x₂⟩
        simp only [Finset.mem_sigma] at hp₁ hp₂
        have hx : x₁ = x₂ := congrArg Sigma.snd h; subst hx
        have hU : U₁.erase x₁ = U₂.erase x₁ := congrArg Sigma.fst h
        have hEq : U₁ = U₂ := by rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hU]
        subst hEq; rfl)
      (fun p₂ hp₂ => by
        rcases p₂ with ⟨V, x⟩
        simp only [Finset.mem_sigma, S_V, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff] at hp₂
        refine ⟨⟨insert x V, x⟩, ?_, by simp [Finset.erase_insert hp₂.2]⟩
        simp only [Finset.mem_sigma, S_U, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [Finset.card_insert_of_notMem hp₂.2, hp₂.1], Finset.mem_insert_self x V⟩)
      (fun p₁ hp₁ => by
        rcases p₁ with ⟨U, x⟩; simp only [Finset.mem_sigma] at hp₁
        rw [flip_not_mem_sum S a b σ (U.erase x) (Finset.notMem_erase x U),
          Finset.insert_erase hp₁.2])
  rw [hreindex, ← Finset.sum_sigma' (f := fun V (x : Fin (m + 2)) =>
    eA (flipASet V x.castSucc) * eB (flipBSet V x.castSucc) +
      eA (flipASet V x.succ) * eB (flipBSet V x.succ))]
  refine Finset.sum_congr rfl fun V _ => ?_
  let F : Fin (m + 3) → ZMod 2 := fun t => eA (flipASet V t) * eB (flipBSet V t)
  have hext : (∑ x ∈ Finset.univ \ V, (F x.castSucc + F x.succ)) =
      ∑ x : Fin (m + 2), (F x.castSucc + F x.succ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ V)]
    have hVzero : (∑ x ∈ V, (F x.castSucc + F x.succ)) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp only [F, flipASet_mem_eq V hx, flipBSet_mem_eq V hx, zmod2_add_self]
    rw [hVzero, add_zero]
  change (∑ x ∈ Finset.univ \ V, (F x.castSucc + F x.succ)) = _
  rw [hext, zmod2_telescope F]
  simp only [F, eA, eB, flipASet_zero, flipBSet_zero, flipASet_last, flipBSet_last]
  rw [mul_comm (evalFace S a (cupBSet V) σ), add_comm]

/-- Steenrod coboundary formula for `i = 0` (Leibniz rule for `cupIAt 0`). -/
theorem coboundary_cupIAt_zero (S : SimplicialFaceComplex.{u}) (p q m : ℕ)
    (a : Cochain S p) (b : Cochain S q) :
    coboundary S m (cupIAt S p q 0 m a b) =
      cupIAt S (p + 1) q 0 (m + 1) (coboundary S p a) b +
        cupIAt S p (q + 1) 0 (m + 1) a (coboundary S q b) := by
  funext σ
  have h := coboundary_cupIAt_core S p q 0 m a b σ
  have hfilt : (Finset.univ : Finset (Finset (Fin (m + 2)))).filter (fun V => V.card = 0) = {∅} := by
    ext V; simp [Finset.card_eq_zero]
  rw [hfilt, Finset.sum_singleton, cupBSet_empty,
    show evalFace S a (∅ : Finset (Fin (m + 2))) σ = 0 from by unfold evalFace; simp,
    show evalFace S b (∅ : Finset (Fin (m + 2))) σ = 0 from by unfold evalFace; simp,
    mul_zero, mul_zero, add_zero] at h
  exact zmod2_eq_of_add3_eq_zero h

/-- Steenrod's fundamental coboundary identity for all `i + 1 ≥ 1` (mod 2). -/
theorem coboundary_cupIAt_succ (S : SimplicialFaceComplex.{u}) (p q i m : ℕ)
    (a : Cochain S p) (b : Cochain S q) :
    coboundary S m (cupIAt S p q (i + 1) m a b) =
      cupIAt S (p + 1) q (i + 1) (m + 1) (coboundary S p a) b +
        cupIAt S p (q + 1) (i + 1) (m + 1) a (coboundary S q b) +
        cupIAt S p q i (m + 1) a b +
        cupIAt S q p i (m + 1) b a := by
  funext σ
  have h := coboundary_cupIAt_core S p q (i + 1) m a b σ
  rw [Finset.sum_add_distrib] at h
  exact zmod2_eq_of_add3_eq_add2 h

end SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
