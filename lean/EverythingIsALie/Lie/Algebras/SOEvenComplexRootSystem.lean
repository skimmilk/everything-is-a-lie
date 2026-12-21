/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Algebras.SOEvenComplexKilling
import EverythingIsALie.CompactLie.General.ClassicalGeneralWeyl
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# All-Rank `so(2k, ℂ)` Root System, `D_k` Simple Base, `ρ_k`, and Even Signed-Permutation Weyl Group

Establishes uniformly for every `k ≥ 2`:
1. Complete classification of the roots and coroots of `IsKilling.rootSystem (soEvenCartanLie k)`
   (`±ε_i ± ε_j` for `i ≠ j`).
2. Positive simple base `soEvenPosBase k hk = {ε_0 - ε_1, …, ε_{k-2} - ε_{k-1}, ε_{k-2} + ε_{k-1}}`
   and Weyl vector `weylRho_soEven_eq : weylRho (soEvenPosBase k hk) = soEvenWtFun (fun i => k - 1 - i)`.
3. Explicit group isomorphism `soEvenWeylEquiv k : soEvenWeylD k ≃* (IsKilling.rootSystem (soEvenCartanLie k)).weylGroup`
   matching `EvenSignedPerm`, `signedFreq`, and `signedPermSign` from `CompactClassicalGeneralWeyl.lean`.
-/

namespace EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.CompactLie
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance
noncomputable section

local instance soEvenRoot_decEq (k : ℕ) : DecidableEq (soEvenCartanLie k).root := Classical.decEq _

/-! ### 1. Roots, Coroots, and Complete Root Classification of `D_k` -/

private def soEvenMkRoot {k : ℕ} (c : Fin k → ℂ) (X : SOEvenC k) (hX : X ≠ 0)
    (hbr : ∀ H : soEvenCartanLie k, ⁅(H : SOEvenC k), X⁆ = soEvenWtFun c H • X) (hne : ∃ i, c i ≠ 0) : (soEvenCartanLie k).root :=
  ⟨⟨⇑(soEvenWtFun c), fun hbot => hX (by have hm := soEven_mem_rootSpace hbr; rw [rootSpace, hbot] at hm; simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; intro h0; obtain ⟨i, hi⟩ := hne; have h := congrFun h0 (soEvenCartanH i); simp at h; exact hi h⟩

/-- Roots `ε_i - ε_j`, `ε_i + ε_j`, and `-(ε_i + ε_j)` (`i ≠ j`) of `so(2k, ℂ)`. -/
def soEvenRtDiff {k : ℕ} (i j : Fin k) (hij : i ≠ j) : (soEvenCartanLie k).root :=
  soEvenMkRoot (Pi.single i 1 - Pi.single j 1) (soEvenE i j) (fun h0 => by have := congrArg (fun M : SOEvenC k => M.val (Sum.inl i) (Sum.inl j)) h0; simp [soEvenE, Matrix.single] at this) (fun H => soEven_cartan_bracket_E H i j) ⟨i, by simp [hij]⟩
def soEvenRtSumPos {k : ℕ} (i j : Fin k) (hij : i ≠ j) : (soEvenCartanLie k).root :=
  soEvenMkRoot (Pi.single i 1 + Pi.single j 1) (soEvenB i j) (fun h0 => by have := congrArg (fun M : SOEvenC k => M.val (Sum.inl i) (Sum.inr j)) h0; simp [soEvenB, Matrix.single, hij] at this) (fun H => soEven_cartan_bracket_B H i j) ⟨i, by simp [hij]⟩
def soEvenRtSumNeg {k : ℕ} (i j : Fin k) (hij : i ≠ j) : (soEvenCartanLie k).root :=
  soEvenMkRoot (-(Pi.single i 1 + Pi.single j 1)) (soEvenC i j) (fun h0 => by have := congrArg (fun M : SOEvenC k => M.val (Sum.inr i) (Sum.inl j)) h0; simp [soEvenC, Matrix.single, hij] at this) (fun H => soEven_cartan_bracket_C H i j) ⟨i, by simp [hij]⟩
private lemma soEven_root_diff_val {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] {i j : Fin k} (hij : i ≠ j) : (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenRtDiff i j hij) = soEvenWtFun (Pi.single i 1 - Pi.single j 1) := LinearMap.ext fun _ => rfl
private lemma soEven_root_sumPos_val {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] {i j : Fin k} (hij : i ≠ j) : (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenRtSumPos i j hij) = soEvenWtFun (Pi.single i 1 + Pi.single j 1) := LinearMap.ext fun _ => rfl
private lemma soEven_root_sumNeg_val {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] {i j : Fin k} (hij : i ≠ j) : (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenRtSumNeg i j hij) = soEvenWtFun (-(Pi.single i 1 + Pi.single j 1)) := LinearMap.ext fun _ => rfl

private lemma soEven_coroot_pair {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)]
    {r₁ r₂ : (soEvenCartanLie k).root} {h : soEvenCartanLie k} {e f : SOEvenC k}
    (he : e ∈ rootSpace (soEvenCartanLie k) r₁.1) (hf : f ∈ rootSpace (soEvenCartanLie k) r₂.1)
    (hr : (-(r₁.1 : soEvenCartanLie k → ℂ)) = r₂.1) (hne : (h : SOEvenC k) ≠ 0) (hef : ⁅e, f⁆ = (h : SOEvenC k))
    (hhe : ⁅(h : SOEvenC k), e⁆ = (2 : ℕ) • e) (hhf : ⁅(h : SOEvenC k), f⁆ = -((2 : ℕ) • f)) :
    IsKilling.coroot r₁.1 = h ∧ IsKilling.coroot r₂.1 = -h := by
  have ht1 : IsSl2Triple (h : SOEvenC k) e f := ⟨hne, hef, hhe, hhf⟩
  have ht2 : IsSl2Triple (-(h : SOEvenC k)) f e :=
    ⟨by simpa using hne, by rw [← lie_skew, hef], by rw [neg_lie, hhf, neg_neg], by rw [neg_lie, hhe]⟩
  exact ⟨Subtype.ext (ht1.h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₁) he (hr ▸ hf)).symm,
    Subtype.ext (ht2.h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₂) hf (by rw [← hr, neg_neg]; exact he)).symm⟩

private lemma soEven_bracket_E_symm {k : ℕ} (i j : Fin k) :
    ⁅soEvenE i j, soEvenE j i⁆ = (soEvenCartanH i - soEvenCartanH j : SOEvenC k) := by
  have htr (a b : Fin k) : (Matrix.single a b (1 : ℂ))ᵀ = Matrix.single b a (1 : ℂ) := by ext r c; simp [Matrix.single, and_comm]
  apply Subtype.ext; change (soEvenE i j).val * (soEvenE j i).val - (soEvenE j i).val * (soEvenE i j).val = (soEvenH i).val - (soEvenH j).val
  dsimp only [soEvenE, soEvenH, soEvenMk]
  simp only [Matrix.transpose_zero, sub_self, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, htr, Matrix.single_mul_single_same, mul_one]
  ext (r | r) (c | c) <;> simp [sub_eq_add_neg, add_comm]

private lemma soEven_bracket_B_negC {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    ⁅soEvenB i j, -soEvenC i j⁆ = ((soEvenCartanH i + soEvenCartanH j : soEvenCartanLie k) : SOEvenC k) := by
  rw [lie_neg]; apply Subtype.ext
  change -((soEvenB i j).val * (soEvenC i j).val - (soEvenC i j).val * (soEvenB i j).val) = (soEvenH i).val + (soEvenH j).val
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.single i j 1 - (Matrix.single i j 1)ᵀ
  have hM : M * M = -(Matrix.single i i (1 : ℂ) + Matrix.single j j (1 : ℂ)) := by
    have htr : (Matrix.single i j (1 : ℂ))ᵀ = Matrix.single j i (1 : ℂ) := by ext r c; simp [Matrix.single, and_comm]
    dsimp only [M]; rw [htr, sub_mul, mul_sub, mul_sub, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne (h := hij.symm),
      Matrix.single_mul_single_of_ne (h := hij), mul_one]; abel
  dsimp only [soEvenB, soEvenC, soEvenH, soEvenMk]
  simp only [Matrix.transpose_zero, sub_self, neg_zero, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  change -(Matrix.fromBlocks (M * M) 0 0 0 - Matrix.fromBlocks 0 0 0 (M * M)) = _
  rw [hM]; ext (r | r) (c | c) <;> simp [Matrix.single, and_comm, add_comm]

lemma soEven_coroot_diff {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] {i j : Fin k} (hij : i ≠ j) :
    IsKilling.coroot (soEvenRtDiff i j hij).1 = soEvenCartanH i - soEvenCartanH j :=
  (soEven_coroot_pair (r₁ := soEvenRtDiff i j hij) (r₂ := soEvenRtDiff j i hij.symm)
    (soEven_mem_rootSpace fun H => soEven_cartan_bracket_E H i j)
    (soEven_mem_rootSpace fun H => soEven_cartan_bracket_E H j i)
    (funext fun H => by change -(soEvenWtFun (Pi.single i 1 - Pi.single j 1) H) = soEvenWtFun (Pi.single j 1 - Pi.single i 1) H; simp [soEvenWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply])
    (fun h0 => by have := congrArg (fun M : SOEvenC k => M.val (Sum.inl i) (Sum.inl i)) h0; simp [soEvenCartanH, soEvenH, Matrix.single, hij.symm] at this)
    (soEven_bracket_E_symm i j)
    (by rw [soEven_cartan_bracket_E, ← Nat.cast_smul_eq_nsmul ℂ, map_sub, soEvenWtFun_H, soEvenWtFun_H]; simp [hij, hij.symm]; norm_num)
    (by rw [soEven_cartan_bracket_E, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_sub, soEvenWtFun_H, soEvenWtFun_H]; simp [hij, hij.symm]; norm_num)).1

lemma soEven_coroot_sum {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] {i j : Fin k} (hij : i ≠ j) :
    IsKilling.coroot (soEvenRtSumPos i j hij).1 = soEvenCartanH i + soEvenCartanH j ∧
    IsKilling.coroot (soEvenRtSumNeg i j hij).1 = -(soEvenCartanH i + soEvenCartanH j) :=
  soEven_coroot_pair (r₁ := soEvenRtSumPos i j hij) (r₂ := soEvenRtSumNeg i j hij)
    (soEven_mem_rootSpace fun H => soEven_cartan_bracket_B H i j)
    (Submodule.neg_mem _ (soEven_mem_rootSpace fun H => soEven_cartan_bracket_C H i j))
    (funext fun H => by change -(soEvenWtFun (Pi.single i 1 + Pi.single j 1) H) = soEvenWtFun (-(Pi.single i 1 + Pi.single j 1)) H; simp [soEvenWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply])
    (fun h0 => by have := congrArg (fun M : SOEvenC k => M.val (Sum.inl i) (Sum.inl i)) h0; simp [soEvenCartanH, soEvenH, Matrix.single, hij.symm] at this)
    (soEven_bracket_B_negC hij)
    (by rw [soEven_cartan_bracket_B, ← Nat.cast_smul_eq_nsmul ℂ, map_add, soEvenWtFun_H, soEvenWtFun_H]; simp [hij, hij.symm]; norm_num)
    (by rw [lie_neg, soEven_cartan_bracket_C, ← Nat.cast_smul_eq_nsmul ℂ, map_add, soEvenWtFun_H, soEvenWtFun_H]; simp [hij, hij.symm, smul_neg]; norm_num)

lemma soEvenRoot_cases {k : ℕ} (α : (soEvenCartanLie k).root) :
    (∃ (i j : Fin k) (hij : i ≠ j), α = soEvenRtDiff i j hij) ∨
    (∃ (i j : Fin k) (hij : i < j), α = soEvenRtSumPos i j (ne_of_lt hij)) ∨
    (∃ (i j : Fin k) (hij : i < j), α = soEvenRtSumNeg i j (ne_of_lt hij)) := by
  by_contra hnot; push Not at hnot; obtain ⟨hE, hB, hC⟩ := hnot
  have hne (r : (soEvenCartanLie k).root) (hr : α ≠ r) : (r.1 : soEvenCartanLie k → ℂ) ≠ (α.1 : soEvenCartanLie k → ℂ) :=
    fun heq => hr (Subtype.ext (by ext H; exact (congrFun heq H).symm))
  have h0ne : (0 : soEvenCartanLie k → ℂ) ≠ (α.1 : soEvenCartanLie k → ℂ) :=
    fun heq => LieSubalgebra.isNonZero_coe_root α (by ext H; exact (congrFun heq H).symm)
  set U := ⨆ (χ : soEvenCartanLie k → ℂ) (_ : χ ≠ (α.1 : soEvenCartanLie k → ℂ)), genWeightSpace (SOEvenC k) χ
  have hHmem (i : Fin k) : soEvenH i ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne
    ((mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : SOEvenC k), soEvenH i⁆ - (0 : ℂ) • soEvenH i = 0; rw [zero_smul, sub_zero]
      exact congrArg Subtype.val (trivial_lie_zero (soEvenCartanLie k) (soEvenCartanLie k) H (soEvenCartanH i))⟩))
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => by
    rw [soEven_decomp X]
    refine U.add_mem (U.add_mem (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_)
      (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_)) (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_)
    · by_cases hij : p.1 = p.2; · rw [hij]; exact hHmem p.2
      · exact LieSubmodule.mem_iSup_of_mem (soEvenRtDiff p.1 p.2 hij).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hE p.1 p.2 hij)) (soEven_mem_rootSpace fun H => soEven_cartan_bracket_E H p.1 p.2))
    · exact LieSubmodule.mem_iSup_of_mem (soEvenRtSumPos p.1.1 p.1.2 (ne_of_lt p.2)).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hB p.1.1 p.1.2 p.2)) (soEven_mem_rootSpace fun H => soEven_cartan_bracket_B H p.1.1 p.1.2))
    · exact LieSubmodule.mem_iSup_of_mem (soEvenRtSumNeg p.1.1 p.1.2 (ne_of_lt p.2)).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hC p.1.1 p.1.2 p.2)) (soEven_mem_rootSpace fun H => soEven_cartan_bracket_C H p.1.1 p.1.2))
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ (soEvenCartanLie k) (SOEvenC k) (α.1 : soEvenCartanLie k → ℂ)
  change Disjoint (genWeightSpace (SOEvenC k) (α.1 : soEvenCartanLie k → ℂ)) U at hdisj
  rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

/-! ### 2. Positive Simple Base `D_k` (`k ≥ 2`) and Weyl Vector `ρ_k` -/

/-- The `k` simple roots of `D_k` (`k ≥ 2`): `ε_i - ε_{i+1}` (`i < k - 1`) and `ε_{k-2} + ε_{k-1}`. -/
def soEvenSimpleRoot (k : ℕ) (hk : 2 ≤ k) (i : Fin k) : (soEvenCartanLie k).root :=
  if h : i.1 + 1 < k then soEvenRtDiff i ⟨i.1 + 1, h⟩ (by simp [Fin.ext_iff])
  else soEvenRtSumPos ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (by simp [Fin.ext_iff]; omega)
private def soEvenSimpleVec (k : ℕ) (hk : 2 ≤ k) (i j : Fin k) : ℂ :=
  if h : i.1 + 1 < k then (if j = i then 1 else 0) - (if j = ⟨i.1 + 1, h⟩ then 1 else 0)
  else (if j = ⟨k - 2, by omega⟩ then 1 else 0) + (if j = ⟨k - 1, by omega⟩ then 1 else 0)
lemma soEvenSimpleRoot_root_H {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] (i j : Fin k) :
    (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i) (soEvenCartanH j) = soEvenSimpleVec k hk i j := by
  by_cases h : i.1 + 1 < k <;> simp only [soEvenSimpleRoot, soEvenSimpleVec, dif_pos, dif_neg, h, not_false_eq_true, soEven_root_diff_val, soEven_root_sumPos_val, soEvenWtFun_H, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
lemma soEvenSimpleRoot_coroot {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] (i : Fin k) :
    (IsKilling.rootSystem (soEvenCartanLie k)).coroot (soEvenSimpleRoot k hk i) =
      if h : i.1 + 1 < k then soEvenCartanH i - soEvenCartanH ⟨i.1 + 1, h⟩ else soEvenCartanH ⟨k - 2, by omega⟩ + soEvenCartanH ⟨k - 1, by omega⟩ := by
  change IsKilling.coroot (soEvenSimpleRoot k hk i).1 = _; by_cases h : i.1 + 1 < k
  · simp only [soEvenSimpleRoot, dif_pos h]; exact soEven_coroot_diff _
  · simp only [soEvenSimpleRoot, dif_neg h]; exact (soEven_coroot_sum _).1

private lemma soEvenSimpleRoot_injective {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] :
    Function.Injective (soEvenSimpleRoot k hk) := by
  intro i₁ i₂ h
  have ev (j : Fin k) : soEvenSimpleVec k hk i₁ j = soEvenSimpleVec k hk i₂ j := by
    rw [← soEvenSimpleRoot_root_H hk i₁ j, ← soEvenSimpleRoot_root_H hk i₂ j, h]
  by_cases h1 : i₁.1 + 1 < k <;> by_cases h2 : i₂.1 + 1 < k
  · have h0 := ev i₁; simp only [soEvenSimpleVec, dif_pos h1, dif_pos h2, ↓reduceIte, show i₁ ≠ ⟨i₁.1 + 1, h1⟩ from by simp [Fin.ext_iff], sub_zero] at h0
    by_contra hne; rw [if_neg hne] at h0; split_ifs at h0 <;> norm_num at h0
  · exfalso; have h0 := ev ⟨k - 1, by omega⟩
    simp only [soEvenSimpleVec, dif_pos h1, dif_neg h2, ↓reduceIte, show (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ from by simp [Fin.ext_iff]; omega, zero_add] at h0
    rw [if_neg (by simp [Fin.ext_iff]; omega)] at h0; split_ifs at h0 <;> norm_num at h0
  · exfalso; have h0 := ev ⟨k - 1, by omega⟩
    simp only [soEvenSimpleVec, dif_neg h1, dif_pos h2, ↓reduceIte, show (⟨k - 1, by omega⟩ : Fin k) ≠ ⟨k - 2, by omega⟩ from by simp [Fin.ext_iff]; omega, zero_add] at h0
    rw [if_neg (by simp [Fin.ext_iff]; omega)] at h0; split_ifs at h0 <;> norm_num at h0
  · exact Fin.ext (by omega)

private lemma soEven_simpleVec_linIndep {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℂ)
    (hf : ∀ j : Fin k, ∑ i : Fin k, f i * soEvenSimpleVec k hk i j = 0) : ∀ i : Fin k, f i = 0 := by
  let i2 : Fin k := ⟨k - 2, by omega⟩; let i1 : Fin k := ⟨k - 1, by omega⟩
  have hrow (j : Fin k) :
      (if j.1 + 1 < k then f j else 0) - (if h : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0) +
      (if j = i2 ∨ j = i1 then f i1 else 0) = 0 := by
    have hterm (i : Fin k) : f i * soEvenSimpleVec k hk i j =
        (if i = j ∧ j.1 + 1 < k then f i else 0) - (if 0 < j.1 ∧ i.1 = j.1 - 1 then f i else 0) +
        (if i = i1 ∧ (j = i2 ∨ j = i1) then f i else 0) := by
      unfold soEvenSimpleVec; by_cases hi : i.1 + 1 < k
      · have hne1 : i ≠ i1 := fun e => by rw [e] at hi; dsimp [i1] at hi; omega
        have h1 : (i = j ∧ j.1 + 1 < k) ↔ j = i := ⟨fun ⟨e, _⟩ => e.symm, fun e => ⟨e.symm, e ▸ hi⟩⟩
        have h2 : (0 < j.1 ∧ i.1 = j.1 - 1) ↔ j = ⟨i.1 + 1, hi⟩ :=
          ⟨fun ⟨hp, he⟩ => Fin.ext (by dsimp; omega), fun e => ⟨by rw [e]; simp, by rw [e]; simp⟩⟩
        rw [dif_pos hi]; simp only [h1, h2, hne1, false_and, ↓reduceIte, add_zero, mul_sub, mul_ite, mul_one, mul_zero]
      · have hil : i = i1 := Fin.ext (by have := i.isLt; dsimp [i1]; omega); subst hil
        have hno1 : ¬(i1 = j ∧ j.1 + 1 < k) := fun ⟨e, hlt⟩ => by rw [← e] at hlt; dsimp [i1] at hlt; omega
        have hno2 : ¬(0 < j.1 ∧ i1.1 = j.1 - 1) := fun ⟨_, he⟩ => by have := j.isLt; dsimp [i1] at he; omega
        rw [dif_neg hi, if_neg hno1, if_neg hno2, sub_self, zero_add]
        by_cases hj2 : j = i2; · subst hj2; simp [i1, i2, show k - 2 ≠ k - 1 by omega]
        · by_cases hj1 : j = i1; · subst hj1; simp [i1, i2, show k - 1 ≠ k - 2 by omega]
          · simp [show j ≠ ⟨k - 2, by omega⟩ from hj2, show j ≠ ⟨k - 1, by omega⟩ from hj1, hj2, hj1]
    have hsum : ∑ i : Fin k, f i * soEvenSimpleVec k hk i j =
        (if j.1 + 1 < k then f j else 0) - (if h : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0) +
        (if j = i2 ∨ j = i1 then f i1 else 0) := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have s1 : ∑ i : Fin k, (if i = j ∧ j.1 + 1 < k then f i else 0) = if j.1 + 1 < k then f j else 0 := by
        by_cases hj : j.1 + 1 < k <;> simp [hj]
      have s2 : ∑ i : Fin k, (if 0 < j.1 ∧ i.1 = j.1 - 1 then f i else 0) = if h : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ else 0 := by
        by_cases hj : 0 < j.1
        · rw [dif_pos hj, Finset.sum_eq_single ⟨j.1 - 1, by omega⟩
            (fun i _ hi => by rw [if_neg (fun h => hi (Fin.ext h.2))]) (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨hj, rfl⟩]
        · rw [dif_neg hj]; exact Finset.sum_eq_zero fun i _ => by simp [hj]
      have s3 : ∑ i : Fin k, (if i = i1 ∧ (j = i2 ∨ j = i1) then f i else 0) = if j = i2 ∨ j = i1 then f i1 else 0 := by
        by_cases hj : j = i2 ∨ j = i1 <;> simp [hj]
      rw [s1, s2, s3]
    rw [← hsum]; exact hf j
  have hlt : ∀ n : ℕ, ∀ j : Fin k, j.1 = n → j.1 + 2 < k → f j = 0 := fun n => by
    induction n with
    | zero => intro j hj0 hlt; have h := hrow j; simp [hj0, show j ≠ i2 from by intro e; rw [e] at hj0; dsimp [i2] at hj0; omega, show j ≠ i1 from by intro e; rw [e] at hj0; dsimp [i1] at hj0; omega] at h; exact h (by omega)
    | succ m ih => intro j hjm hlt; have h := hrow j; have hm0 : f ⟨j.1 - 1, by omega⟩ = 0 := ih ⟨j.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega); simp [show j.1 + 1 < k by omega, show 0 < j.1 by omega, hm0, show j ≠ i2 from by intro e; rw [e] at hlt; dsimp [i2] at hlt; omega, show j ≠ i1 from by intro e; rw [e] at hlt; dsimp [i1] at hlt; omega] at h; exact h
  have h2eq : f i2 + f i1 = 0 := by
    have h := hrow i2; have hprev : (if h0 : 0 < i2.1 then f ⟨i2.1 - 1, by omega⟩ else 0) = 0 := by
      by_cases h0 : 0 < i2.1; · rw [dif_pos h0]; exact hlt (i2.1 - 1) ⟨i2.1 - 1, by omega⟩ rfl (by dsimp [i2] at h0 ⊢; omega)
      · rw [dif_neg h0]
    rw [if_pos (by dsimp [i2]; omega), hprev, sub_zero, if_pos (Or.inl rfl)] at h; exact h
  have h1eq : -f i2 + f i1 = 0 := by
    have h := hrow i1; rw [if_neg (by dsimp [i1]; omega), dif_pos (by dsimp [i1]; omega), zero_sub, if_pos (Or.inr rfl), show (⟨i1.1 - 1, by omega⟩ : Fin k) = i2 from Fin.ext (by dsimp [i1, i2]; omega)] at h; exact h
  intro i; by_cases h : i.1 + 2 < k; · exact hlt i.1 i rfl h
  · by_cases hi2 : i = i2; · subst hi2; linear_combination (h2eq - h1eq) / 2
    · rw [show i = i1 from Fin.ext (by have := i.isLt; have : i.1 ≠ k - 2 := fun e => hi2 (Fin.ext e); dsimp [i1]; omega)]; linear_combination (h2eq + h1eq) / 2

private lemma soEvenPosBase_indep_of_eval {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)]
    {s : Finset (soEvenCartanLie k).root} (hs : s ⊆ Finset.univ.image (soEvenSimpleRoot k hk))
    (c : (soEvenCartanLie k).root → ℂ)
    (heval : ∀ j : Fin k, ∑ x ∈ s, c x * (if hx : ∃ i : Fin k, x = soEvenSimpleRoot k hk i then soEvenSimpleVec k hk hx.choose j else 0) = 0) :
    ∀ r ∈ s, c r = 0 := by
  let f : Fin k → ℂ := fun i => if soEvenSimpleRoot k hk i ∈ s then c (soEvenSimpleRoot k hk i) else 0
  have hf (j : Fin k) : ∑ i : Fin k, f i * soEvenSimpleVec k hk i j = 0 := by
    have hsub : s = (Finset.univ.filter fun i : Fin k => soEvenSimpleRoot k hk i ∈ s).image (soEvenSimpleRoot k hk) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hx => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hx); exact ⟨i, hx, rfl⟩, fun ⟨_, hi, hix⟩ => hix ▸ hi⟩
    calc ∑ i : Fin k, f i * soEvenSimpleVec k hk i j
        = ∑ i ∈ Finset.univ.filter (fun i : Fin k => soEvenSimpleRoot k hk i ∈ s), f i * soEvenSimpleVec k hk i j := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by by_cases hi : soEvenSimpleRoot k hk i ∈ s <;> simp [f, hi]
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin k => soEvenSimpleRoot k hk i ∈ s),
            c (soEvenSimpleRoot k hk i) * (if hx : ∃ m : Fin k, soEvenSimpleRoot k hk i = soEvenSimpleRoot k hk m then soEvenSimpleVec k hk hx.choose j else 0) :=
          Finset.sum_congr rfl fun i hi => by
            have hex : ∃ m : Fin k, soEvenSimpleRoot k hk i = soEvenSimpleRoot k hk m := ⟨i, rfl⟩
            rw [dif_pos hex, (soEvenSimpleRoot_injective hk hex.choose_spec).symm]; simp [f, (Finset.mem_filter.mp hi).2]
      _ = ∑ x ∈ s, c x * (if hx : ∃ i : Fin k, x = soEvenSimpleRoot k hk i then soEvenSimpleVec k hk hx.choose j else 0) := by
          conv_rhs => rw [hsub, Finset.sum_image (fun _ _ _ _ h => soEvenSimpleRoot_injective hk h)]
      _ = 0 := heval j
  intro r hr; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hr)
  simpa [f, hr] using soEven_simpleVec_linIndep hk f hf i

private lemma soEvenPosBase_indep_root {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] :
    LinearIndepOn ℂ (IsKilling.rootSystem (soEvenCartanLie k)).root
      (Finset.univ.image (soEvenSimpleRoot k hk) : Finset (soEvenCartanLie k).root) := by
  rw [linearIndepOn_iff']; intro s c hs hsum; refine soEvenPosBase_indep_of_eval hk hs c fun j => ?_
  have h0 := LinearMap.congr_fun hsum (soEvenCartanH j)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h0
  rw [← h0]; refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hx)
  have hex : ∃ m : Fin k, soEvenSimpleRoot k hk i = soEvenSimpleRoot k hk m := ⟨i, rfl⟩
  rw [dif_pos hex, (soEvenSimpleRoot_injective hk hex.choose_spec).symm, soEvenSimpleRoot_root_H]

private lemma soEvenPosBase_indep_coroot {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] :
    LinearIndepOn ℂ (IsKilling.rootSystem (soEvenCartanLie k)).coroot
      (Finset.univ.image (soEvenSimpleRoot k hk) : Finset (soEvenCartanLie k).root) := by
  rw [linearIndepOn_iff']; intro s c hs hsum; refine soEvenPosBase_indep_of_eval hk hs c fun j => ?_
  have h0 := congrArg (soEvenWtFun (Pi.single j 1)) hsum
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
  rw [← h0]; refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hx)
  have hex : ∃ m : Fin k, soEvenSimpleRoot k hk i = soEvenSimpleRoot k hk m := ⟨i, rfl⟩
  rw [dif_pos hex, (soEvenSimpleRoot_injective hk hex.choose_spec).symm, soEvenSimpleRoot_coroot]
  congr 1; unfold soEvenSimpleVec; by_cases h : i.1 + 1 < k
  · rw [dif_pos h, dif_pos h, map_sub, soEvenWtFun_H, soEvenWtFun_H]; simp [Pi.single_apply, eq_comm]
  · rw [dif_neg h, dif_neg h, map_add, soEvenWtFun_H, soEvenWtFun_H]; simp [Pi.single_apply, eq_comm]

private lemma soEvenPosBase_root_mem {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)]
    (α : (soEvenCartanLie k).root) :
    (IsKilling.rootSystem (soEvenCartanLie k)).root α ∈
      AddSubmonoid.closure ((IsKilling.rootSystem (soEvenCartanLie k)).root '' ↑(Finset.univ.image (soEvenSimpleRoot k hk))) ∨
    -(IsKilling.rootSystem (soEvenCartanLie k)).root α ∈
      AddSubmonoid.closure ((IsKilling.rootSystem (soEvenCartanLie k)).root '' ↑(Finset.univ.image (soEvenSimpleRoot k hk))) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem (soEvenCartanLie k)).root '' ↑(Finset.univ.image (soEvenSimpleRoot k hk)))
  have hsimp (i : Fin k) : (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenSimpleRoot k hk i) ∈ S :=
    AddSubmonoid.subset_closure ⟨soEvenSimpleRoot k hk i, by simp, rfl⟩
  have hdiff_le : ∀ d : ℕ, ∀ i j : Fin k, i.1 + d = j.1 → soEvenWtFun (Pi.single i 1 - Pi.single j 1) ∈ S := fun d => by
    induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega), sub_self]; convert S.zero_mem; ext H; simp [soEvenWtFun]
    | succ d ih =>
      intro i j hij; let i' : Fin k := ⟨i.1 + 1, by omega⟩
      have hstep : soEvenWtFun (Pi.single i 1 - Pi.single i' 1) ∈ S := by have hm := hsimp i; unfold soEvenSimpleRoot at hm; rwa [dif_pos (by omega : i.1 + 1 < k)] at hm
      convert S.add_mem hstep (ih i' j (by dsimp [i']; omega)) using 1; ext H; simp [soEvenWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  let i2 : Fin k := ⟨k - 2, by omega⟩; let i1 : Fin k := ⟨k - 1, by omega⟩
  have hlast : soEvenWtFun (Pi.single i2 1 + Pi.single i1 1) ∈ S := by have hm := hsimp i1; unfold soEvenSimpleRoot at hm; rwa [dif_neg (by dsimp [i1]; omega)] at hm
  have hsum_mem {i j : Fin k} (hij : i < j) : soEvenWtFun (Pi.single i 1 + Pi.single j 1) ∈ S := by
    convert S.add_mem (S.add_mem (hdiff_le (k - 2 - i.1) i i2 (by dsimp [i2]; omega)) (hdiff_le (k - 1 - j.1) j i1 (by dsimp [i1]; omega))) hlast using 1
    ext H; simp [soEvenWtFun, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]; ring
  rcases soEvenRoot_cases α with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt; · exact Or.inl (hdiff_le (j.1 - i.1) i j (by omega))
    · refine Or.inr ?_; convert hdiff_le (i.1 - j.1) j i (by omega) using 1; ext H; rw [LinearMap.neg_apply, soEven_root_diff_val]; simp [soEvenWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  · exact Or.inl (hsum_mem hij)
  · refine Or.inr ?_; convert hsum_mem hij using 1; ext H; rw [LinearMap.neg_apply, soEven_root_sumNeg_val]; simp [soEvenWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]

private lemma soEvenPosBase_coroot_mem {k : ℕ} (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] (α : (soEvenCartanLie k).root) :
    (IsKilling.rootSystem (soEvenCartanLie k)).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (soEvenCartanLie k)).coroot '' ↑(Finset.univ.image (soEvenSimpleRoot k hk))) ∨
    -(IsKilling.rootSystem (soEvenCartanLie k)).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (soEvenCartanLie k)).coroot '' ↑(Finset.univ.image (soEvenSimpleRoot k hk))) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem (soEvenCartanLie k)).coroot '' ↑(Finset.univ.image (soEvenSimpleRoot k hk)))
  have hsimp (i : Fin k) : (IsKilling.rootSystem (soEvenCartanLie k)).coroot (soEvenSimpleRoot k hk i) ∈ S := AddSubmonoid.subset_closure ⟨soEvenSimpleRoot k hk i, by simp, rfl⟩
  have hdiff_le : ∀ d : ℕ, ∀ i j : Fin k, i.1 + d = j.1 → soEvenCartanH i - soEvenCartanH j ∈ S := fun d => by
    induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega), sub_self]; exact S.zero_mem
    | succ d ih =>
      intro i j hij; let i' : Fin k := ⟨i.1 + 1, by omega⟩
      have hstep : soEvenCartanH i - soEvenCartanH i' ∈ S := by have hm := hsimp i; rwa [soEvenSimpleRoot_coroot, dif_pos (by omega : i.1 + 1 < k)] at hm
      convert S.add_mem hstep (ih i' j (by dsimp [i']; omega)) using 1; abel
  let i2 : Fin k := ⟨k - 2, by omega⟩; let i1 : Fin k := ⟨k - 1, by omega⟩
  have hlast : soEvenCartanH i2 + soEvenCartanH i1 ∈ S := by have hm := hsimp i1; rwa [soEvenSimpleRoot_coroot, dif_neg (by dsimp [i1]; omega)] at hm
  have hsum_mem {i j : Fin k} (hij : i < j) : soEvenCartanH i + soEvenCartanH j ∈ S := by
    convert S.add_mem (S.add_mem (hdiff_le (k - 2 - i.1) i i2 (by dsimp [i2]; omega)) (hdiff_le (k - 1 - j.1) j i1 (by dsimp [i1]; omega))) hlast using 1; abel
  rcases soEvenRoot_cases α with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · change IsKilling.coroot (soEvenRtDiff i j hij).1 ∈ S ∨ -IsKilling.coroot (soEvenRtDiff i j hij).1 ∈ S
    rw [soEven_coroot_diff hij]; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hdiff_le (j.1 - i.1) i j (by omega))
    · exact Or.inr (by convert hdiff_le (i.1 - j.1) j i (by omega) using 1; abel)
  · change IsKilling.coroot (soEvenRtSumPos i j _).1 ∈ S ∨ _; rw [(soEven_coroot_sum _).1]; exact Or.inl (hsum_mem hij)
  · change _ ∨ -IsKilling.coroot (soEvenRtSumNeg i j _).1 ∈ S; rw [(soEven_coroot_sum _).2, neg_neg]; exact Or.inr (hsum_mem hij)

/-- Positive simple base of `D_k` (`k ≥ 2`) and exact Weyl vector `ρ_k = (k - 1, …, 1, 0)`. -/
def soEvenPosBase (k : ℕ) (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] : (IsKilling.rootSystem (soEvenCartanLie k)).Base where
  support := Finset.univ.image (soEvenSimpleRoot k hk); linearIndepOn_root := soEvenPosBase_indep_root hk
  linearIndepOn_coroot := soEvenPosBase_indep_coroot hk; root_mem_or_neg_mem := soEvenPosBase_root_mem hk; coroot_mem_or_neg_mem := soEvenPosBase_coroot_mem hk

theorem weylRho_soEven_eq (k : ℕ) (hk : 2 ≤ k) [LieAlgebra.IsKilling ℂ (SOEvenC k)] :
    weylRho (soEvenPosBase k hk) = soEvenWtFun (fun i : Fin k => ((soEvenRhoWeight k i : ℤ) : ℂ)) := by
  refine (soEvenPosBase k hk).flip.toWeightBasis.ext fun r => ?_; rw [RootPairing.Base.toWeightBasis_apply]
  have hr : r.1 ∈ (soEvenPosBase k hk).support := by simpa [RootPairing.Base.flip_support] using r.2
  change (IsKilling.rootSystem (soEvenCartanLie k)).toLinearMap (weylRho (soEvenPosBase k hk)) ((IsKilling.rootSystem (soEvenCartanLie k)).coroot r.1) = _
  rw [weylRho_pairing_simple (b := soEvenPosBase k hk) hr]; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
  change (1 : ℂ) = soEvenWtFun (fun j : Fin k => ((soEvenRhoWeight k j : ℤ) : ℂ)) ((IsKilling.rootSystem (soEvenCartanLie k)).coroot r.1)
  rw [← hi, soEvenSimpleRoot_coroot]; split_ifs with h
  · rw [map_sub, soEvenWtFun_H, soEvenWtFun_H]; simp only [soEvenRhoWeight, Int.cast_natCast]
    rw [show k - 1 - i.1 = (k - 1 - (i.1 + 1)) + 1 by omega]; push_cast; ring
  · rw [map_add, soEvenWtFun_H, soEvenWtFun_H]; simp only [soEvenRhoWeight, Int.cast_natCast]
    rw [show k - 1 - (k - 2) = 1 by omega, show k - 1 - (k - 1) = 0 by omega]; norm_num

/-! ### 3. All-Rank Weyl Group Identification `soEvenWeylD k ≃* weylGroup` -/

/-- Flip-parity character on `WeylBC k` and its even-flip kernel `soEvenWeylD k ≃ EvenSignedPerm k`. -/
def soEvenFlipSign (k : ℕ) : WeylBC k →* ℤˣ where
  toFun w := ∏ i : Fin k, if w.flip i then (-1 : ℤˣ) else 1
  map_one' := by simp [show (1 : WeylBC k).flip = fun _ => false from rfl]
  map_mul' a b := by
    have hm (i : Fin k) : (if xor (a.flip i) (b.flip (a.perm.symm i)) then (-1 : ℤˣ) else 1) =
        (if a.flip i then (-1 : ℤˣ) else 1) * (if b.flip (a.perm.symm i) then (-1 : ℤˣ) else 1) := by
      cases a.flip i <;> cases b.flip (a.perm.symm i) <;> decide
    change (∏ i, if xor (a.flip i) (b.flip (a.perm.symm i)) then (-1 : ℤˣ) else 1) = _
    simp_rw [hm, Finset.prod_mul_distrib]; rw [Equiv.prod_comp a.perm.symm (fun i => if b.flip i then (-1 : ℤˣ) else 1)]

abbrev soEvenWeylD (k : ℕ) := (soEvenFlipSign k).ker

private lemma soEvenFlipSign_coe {k : ℕ} (w : WeylBC k) :
    (soEvenFlipSign k w : ℤ) = ∏ i : Fin k, if w.flip i then (-1 : ℤ) else 1 := by
  rw [show (soEvenFlipSign k w : ℤ) = Units.coeHom ℤ (∏ i : Fin k, if w.flip i then (-1 : ℤˣ) else 1) from rfl, map_prod]
  exact Finset.prod_congr rfl fun i _ => by by_cases hf : w.flip i = true <;> simp [hf]

private lemma soEvenFlipSign_eq_one_iff {k : ℕ} (w : WeylBC k) :
    soEvenFlipSign k w = 1 ↔ Even (Finset.univ.filter (fun i : Fin k => w.flip i = true)).card := by
  have hprod : (∏ i : Fin k, if w.flip i then (-1 : ℤ) else 1) =
      (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin k => w.flip i = true)).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => w.flip i = true),
      (Finset.prod_congr rfl fun x hx => by simp [(Finset.mem_filter.mp hx).2] : (∏ x ∈ _, _) = ∏ _ ∈ _, (-1 : ℤ)),
      Finset.prod_const, Finset.prod_eq_one fun x hx => by simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2], mul_one]
  rw [← Units.val_eq_one, soEvenFlipSign_coe, hprod, neg_one_pow_eq_one_iff_even (by norm_num)]

/-- Canonical bijection between `soEvenWeylD k` and `EvenSignedPerm k`. -/
def soEvenWeylDEquiv (k : ℕ) : soEvenWeylD k ≃ EvenSignedPerm k where
  toFun w := ⟨(w.1.perm.symm, w.1.flip), (soEvenFlipSign_eq_one_iff w.1).mp w.2⟩
  invFun p := ⟨⟨p.1.1.symm, p.1.2⟩, (soEvenFlipSign_eq_one_iff ⟨p.1.1.symm, p.1.2⟩).mpr p.2⟩
  left_inv _ := Subtype.ext (WeylBC.ext (by simp) rfl); right_inv _ := Subtype.ext (Prod.ext (by simp) rfl)

private def soEvenWeylCartanLin {k : ℕ} (w : soEvenWeylD k) : soEvenCartanLie k →ₗ[ℂ] soEvenCartanLie k where
  toFun H := ∑ i : Fin k, ((if w.1.flip (w.1.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inl (w.1.perm i)) (Sum.inl (w.1.perm i))) • soEvenCartanH i
  map_add' x y := by change ∑ i : Fin k, ((if w.1.flip (w.1.perm i) then (-1 : ℂ) else 1) * (x.1.val (Sum.inl (w.1.perm i)) (Sum.inl (w.1.perm i)) + y.1.val (Sum.inl (w.1.perm i)) (Sum.inl (w.1.perm i)))) • soEvenCartanH i = _; simp [mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp only [RingHom.id_apply]; change ∑ i : Fin k, ((if w.1.flip (w.1.perm i) then (-1 : ℂ) else 1) * (c * x.1.val (Sum.inl (w.1.perm i)) (Sum.inl (w.1.perm i)))) • soEvenCartanH i = _; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; congr 1; ring

private lemma soEvenWeylCartanLin_wtFun {k : ℕ} (w : soEvenWeylD k) (c : Fin k → ℂ) (H : soEvenCartanLie k) :
    soEvenWtFun c (soEvenWeylCartanLin w H) = soEvenWtFun (fun i => (if w.1.flip i then (-1 : ℂ) else 1) * c (w.1.perm.symm i)) H := by
  have hL : soEvenWtFun c (soEvenWeylCartanLin w H) = ∑ i : Fin k, ((if w.1.flip (w.1.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inl (w.1.perm i)) (Sum.inl (w.1.perm i))) * c i := by simp only [soEvenWeylCartanLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, soEvenWtFun_H, smul_eq_mul]
  rw [hL, show soEvenWtFun (fun i => (if w.1.flip i then (-1 : ℂ) else 1) * c (w.1.perm.symm i)) H = ∑ i : Fin k, ((if w.1.flip i then (-1 : ℂ) else 1) * c (w.1.perm.symm i)) * H.1.val (Sum.inl i) (Sum.inl i) from rfl]
  exact (Equiv.sum_comp w.1.perm.symm (fun i => (if w.1.flip (w.1.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inl (w.1.perm i)) (Sum.inl (w.1.perm i)) * c i)).symm.trans (Finset.sum_congr rfl fun i _ => by simp only [Equiv.apply_symm_apply]; ring)

private def soEvenWeylDualHom (k : ℕ) : soEvenWeylD k →* (Module.Dual ℂ (soEvenCartanLie k) ≃ₗ[ℂ] Module.Dual ℂ (soEvenCartanLie k)) where
  toFun w :=
    { toFun := fun μ => μ.comp (soEvenWeylCartanLin w), invFun := fun μ => μ.comp (soEvenWeylCartanLin w⁻¹)
      left_inv := fun μ => LinearMap.ext fun H => by
        rw [soEvenWtFun_ext_dual μ]; change soEvenWtFun _ (soEvenWeylCartanLin w (soEvenWeylCartanLin w⁻¹ H)) = _; rw [soEvenWeylCartanLin_wtFun, soEvenWeylCartanLin_wtFun]
        exact congrArg (fun f => soEvenWtFun f H) (funext fun i => by change (if w.1.flip (w.1.perm i) then (-1 : ℂ) else 1) * ((if w.1.flip (w.1.perm i) then (-1 : ℂ) else 1) * μ (soEvenCartanH (w.1.perm.symm (w.1⁻¹.perm.symm i)))) = _; rw [show w.1.perm.symm (w.1⁻¹.perm.symm i) = i by change w.1.perm.symm (w.1.perm i) = i; simp]; cases w.1.flip (w.1.perm i) <;> simp)
      right_inv := fun μ => LinearMap.ext fun H => by
        rw [soEvenWtFun_ext_dual μ]; change soEvenWtFun _ (soEvenWeylCartanLin w⁻¹ (soEvenWeylCartanLin w H)) = _; rw [soEvenWeylCartanLin_wtFun, soEvenWeylCartanLin_wtFun]
        exact congrArg (fun f => soEvenWtFun f H) (funext fun i => by change (if w.1.flip i then (-1 : ℂ) else 1) * ((if w.1.flip (w.1.perm (w.1.perm.symm i)) then (-1 : ℂ) else 1) * μ (soEvenCartanH (w.1⁻¹.perm.symm (w.1.perm.symm i)))) = _; rw [show w.1⁻¹.perm.symm (w.1.perm.symm i) = i by change w.1.perm (w.1.perm.symm i) = i; simp, Equiv.apply_symm_apply]; cases w.1.flip i <;> simp)
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl, map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  map_one' := LinearEquiv.ext fun μ => LinearMap.ext fun H => by
    rw [soEvenWtFun_ext_dual μ]; change soEvenWtFun _ (soEvenWeylCartanLin 1 H) = _; rw [soEvenWeylCartanLin_wtFun]
    exact congrArg (fun f => soEvenWtFun f H) (funext fun i => by change (if false then (-1 : ℂ) else 1) * μ (soEvenCartanH ((1 : Equiv.Perm (Fin k)).symm i)) = _; simp [Equiv.Perm.one_def])
  map_mul' a b := LinearEquiv.ext fun μ => LinearMap.ext fun H => by
    rw [soEvenWtFun_ext_dual μ]; change soEvenWtFun _ (soEvenWeylCartanLin (a * b) H) = soEvenWtFun _ (soEvenWeylCartanLin b (soEvenWeylCartanLin a H))
    rw [soEvenWeylCartanLin_wtFun, soEvenWeylCartanLin_wtFun, soEvenWeylCartanLin_wtFun]
    exact congrArg (fun f => soEvenWtFun f H) (funext fun i => by change (if xor (a.1.flip i) (b.1.flip (a.1.perm.symm i)) then (-1 : ℂ) else 1) * _ = (if a.1.flip i then (-1 : ℂ) else 1) * ((if b.1.flip (a.1.perm.symm i) then (-1 : ℂ) else 1) * _); rw [show (a * b).1.perm.symm i = b.1.perm.symm (a.1.perm.symm i) from rfl]; cases a.1.flip i <;> cases b.1.flip (a.1.perm.symm i) <;> simp)

private def soEvenWeylSwap {k : ℕ} (a b : Fin k) : soEvenWeylD k := ⟨⟨Equiv.swap a b, fun _ => false⟩, (soEvenFlipSign_eq_one_iff _).mpr (by simp)⟩
private def soEvenWeylPairFlipSwap {k : ℕ} (a b : Fin k) (hab : a ≠ b) : soEvenWeylD k :=
  ⟨⟨Equiv.swap a b, fun i => decide (i = a ∨ i = b)⟩, (soEvenFlipSign_eq_one_iff _).mpr <| by
    have hset : Finset.univ.filter (fun i : Fin k => decide (i = a ∨ i = b) = true) = {a, b} := by ext i; simp
    rw [hset, Finset.card_pair hab]; exact even_two⟩
private lemma soEvenWeylD_induction {k : ℕ} (P : soEvenWeylD k → Prop)
    (h1 : P 1) (hsw : ∀ a b : Fin k, a ≠ b → P (soEvenWeylSwap a b))
    (hpf : ∀ a b : Fin k, (hab : a ≠ b) → P (soEvenWeylPairFlipSwap a b hab)) (hmul : ∀ u v, P u → P v → P (u * v)) : ∀ w : soEvenWeylD k, P w := by
  have hfl : ∀ m : ℕ, ∀ (s : Finset (Fin k)), s.card = 2 * m → ∀ he : Even (Finset.univ.filter (fun i : Fin k => decide (i ∈ s) = true)).card,
        P ⟨⟨1, fun i => decide (i ∈ s)⟩, (soEvenFlipSign_eq_one_iff _).mpr he⟩ := fun m => by
    induction m with
    | zero => intro s hs he; have hse : s = ∅ := Finset.card_eq_zero.mp hs; subst hse; convert h1 using 1; exact Subtype.ext (WeylBC.ext rfl (funext fun _ => by simp [show (1 : WeylBC k).flip = fun _ => false from rfl]))
    | succ m ih =>
      intro s hs he; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card); let s' : Finset (Fin k) := (s.erase b).erase a
      have hs'_card : s'.card = 2 * m := by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, ha⟩), Finset.card_erase_of_mem hb]; omega
      have he' : Even (Finset.univ.filter (fun i : Fin k => decide (i ∈ s') = true)).card := by rw [show Finset.univ.filter (fun i : Fin k => decide (i ∈ s') = true) = s' by ext i; simp, hs'_card]; exact ⟨m, by omega⟩
      have heq : (soEvenWeylPairFlipSwap a b hab * soEvenWeylSwap a b) * ⟨⟨1, fun i => decide (i ∈ s')⟩, (soEvenFlipSign_eq_one_iff _).mpr he'⟩ = ⟨⟨1, fun i => decide (i ∈ s)⟩, (soEvenFlipSign_eq_one_iff _).mpr he⟩ := by
        have hpfv : (soEvenWeylPairFlipSwap a b hab * soEvenWeylSwap a b).1 = ⟨1, fun i => decide (i = a ∨ i = b)⟩ :=
          WeylBC.ext (by change Equiv.swap a b * Equiv.swap a b = 1; simp) (funext fun i => by change xor (decide (i = a ∨ i = b)) false = decide (i = a ∨ i = b); simp)
        apply Subtype.ext; change (soEvenWeylPairFlipSwap a b hab * soEvenWeylSwap a b).1 * _ = _; rw [hpfv]; refine WeylBC.ext (one_mul _) (funext fun i => ?_)
        change xor (decide (i = a ∨ i = b)) (decide (i ∈ s')) = decide (i ∈ s)
        by_cases hia : i = a; · subst hia; simp [s', ha]
        · by_cases hib : i = b; · subst hib; simp [s', hb, hab.symm]
          · simp [s', hia, hib]
      rw [← heq]; exact hmul _ _ (hmul _ _ (hpf a b hab) (hsw a b hab)) (ih s' hs'_card he')
  have hpm (σ : Equiv.Perm (Fin k)) : P ⟨⟨σ, fun _ => false⟩, (soEvenFlipSign_eq_one_iff _).mpr (by simp)⟩ := by
    induction σ using Equiv.Perm.swap_induction_on with | one => exact h1 | swap_mul τ a b hab ih => exact hmul (soEvenWeylSwap a b) _ (hsw a b hab) ih
  intro w; let s := Finset.univ.filter fun i : Fin k => w.1.flip i = true
  have hev := (soEvenFlipSign_eq_one_iff w.1).mp w.2; obtain ⟨m, hm⟩ := hev
  have he : Even (Finset.univ.filter (fun i : Fin k => decide (i ∈ s) = true)).card := by rw [show Finset.univ.filter (fun i : Fin k => decide (i ∈ s) = true) = s by ext i; simp]; exact ⟨m, hm⟩
  have hw : (⟨⟨1, fun i => decide (i ∈ s)⟩, (soEvenFlipSign_eq_one_iff _).mpr he⟩ : soEvenWeylD k) * ⟨⟨w.1.perm, fun _ => false⟩, (soEvenFlipSign_eq_one_iff _).mpr (by simp)⟩ = w :=
    Subtype.ext (WeylBC.ext (one_mul _) (funext fun i => by change xor (decide (i ∈ s)) false = w.1.flip i; simp [s]))
  rw [← hw]; exact hmul _ _ (hfl m s (by dsimp [s]; omega) he) (hpm w.1.perm)

private lemma soEvenWeylDualHom_swap {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] {a b : Fin k} (hab : a ≠ b) :
    soEvenWeylDualHom k (soEvenWeylSwap a b) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soEvenCartanLie k))
        (weylGroup.ofIdx (IsKilling.rootSystem (soEvenCartanLie k)) (soEvenRtDiff a b hab)).1 := by
  ext μ H; let c : Fin k → ℂ := fun i => μ (soEvenCartanH i); rw [soEvenWtFun_ext_dual μ]
  change soEvenWtFun c (soEvenWeylCartanLin (soEvenWeylSwap a b) H) =
    (soEvenWtFun c - soEvenWtFun c (IsKilling.coroot (soEvenRtDiff a b hab).1) • (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenRtDiff a b hab)) H
  rw [soEvenWeylCartanLin_wtFun, soEven_coroot_diff hab, soEven_root_diff_val, map_sub, soEvenWtFun_H, soEvenWtFun_H]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, soEvenWtFun, LinearMap.coe_mk, AddHom.coe_mk,
    soEvenWeylSwap, Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_swap, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  have h1 : (∑ i : Fin k, c (Equiv.swap a b i) * H.1.val (Sum.inl i) (Sum.inl i)) - (∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)) =
      -((c a - c b) * (H.1.val (Sum.inl a) (Sum.inl a) - H.1.val (Sum.inl b) (Sum.inl b))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin k)))
      (fun i _ hi => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]),
      Finset.sum_pair hab, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  rw [← sub_eq_zero]; linear_combination h1

private lemma soEvenWeylDualHom_sumRefl {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] {a b : Fin k} (hab : a ≠ b) :
    soEvenWeylDualHom k (soEvenWeylPairFlipSwap a b hab) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soEvenCartanLie k))
        (weylGroup.ofIdx (IsKilling.rootSystem (soEvenCartanLie k)) (soEvenRtSumPos a b hab)).1 := by
  ext μ H; let c : Fin k → ℂ := fun i => μ (soEvenCartanH i); rw [soEvenWtFun_ext_dual μ]
  change soEvenWtFun c (soEvenWeylCartanLin (soEvenWeylPairFlipSwap a b hab) H) =
    (soEvenWtFun c - soEvenWtFun c (IsKilling.coroot (soEvenRtSumPos a b hab).1) • (IsKilling.rootSystem (soEvenCartanLie k)).root (soEvenRtSumPos a b hab)) H
  rw [soEvenWeylCartanLin_wtFun, (soEven_coroot_sum hab).1, soEven_root_sumPos_val, map_add, soEvenWtFun_H, soEvenWtFun_H]
  have hrhs : soEvenWtFun (Pi.single a 1 + Pi.single b 1) H = H.1.val (Sum.inl a) (Sum.inl a) + H.1.val (Sum.inl b) (Sum.inl b) := by
    simp [soEvenWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hrhs]
  change (∑ i : Fin k, (if decide (i = a ∨ i = b) then (-1 : ℂ) else 1) * c (Equiv.swap a b i) * H.1.val (Sum.inl i) (Sum.inl i)) =
      (∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)) - (c a + c b) * (H.1.val (Sum.inl a) (Sum.inl a) + H.1.val (Sum.inl b) (Sum.inl b))
  have h1 : (∑ i : Fin k, (if decide (i = a ∨ i = b) then (-1 : ℂ) else 1) * c (Equiv.swap a b i) * H.1.val (Sum.inl i) (Sum.inl i)) -
      (∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)) =
      -((c a + c b) * (H.1.val (Sum.inl a) (Sum.inl a) + H.1.val (Sum.inl b) (Sum.inl b))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin k)))]
    · rw [Finset.sum_pair hab, Equiv.swap_apply_left, Equiv.swap_apply_right]; simp; ring
    · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]; simp [hi.1, hi.2]
  rw [← sub_eq_zero]; linear_combination h1

private lemma soEvenWeylDualHom_injective (k : ℕ) : Function.Injective (soEvenWeylDualHom k) := by
  rw [injective_iff_map_eq_one]; intro w hw
  let c : Fin k → ℂ := fun i => ((i.1 + 1 : ℕ) : ℂ)
  have heq (i : Fin k) : (if w.1.flip i then (-1 : ℂ) else 1) * c (w.1.perm.symm i) = c i := by
    have h := LinearMap.congr_fun (congrArg (fun f => f (soEvenWtFun c)) hw) (soEvenCartanH i)
    change soEvenWtFun c (soEvenWeylCartanLin w (soEvenCartanH i)) = soEvenWtFun c (soEvenCartanH i) at h
    rw [soEvenWeylCartanLin_wtFun, soEvenWtFun_H, soEvenWtFun_H] at h; exact h
  have hflip : w.1.flip = fun _ => false := funext fun i => by
    cases hf : w.1.flip i; · rfl
    · exfalso; have h := heq i; rw [hf, if_pos rfl] at h; dsimp only [c] at h
      have h0 : ((w.1.perm.symm i).1 + 1 + (i.1 + 1) : ℕ) = 0 :=
        Nat.cast_injective (R := ℂ) (by rw [Nat.cast_add]; linear_combination -h)
      omega
  have hperm : w.1.perm = 1 := Equiv.Perm.ext fun i => by
    have h := heq (w.1.perm i); rw [hflip] at h; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_apply_apply, c] at h
    exact Fin.ext (show (w.1.perm i).1 = i.1 by have := Nat.cast_injective (R := ℂ) h; omega)
  exact Subtype.ext (WeylBC.ext hperm hflip)

private lemma soEvenWeyl_mem_of_weylD {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] (w : soEvenWeylD k) :
    ∃ g : (IsKilling.rootSystem (soEvenCartanLie k)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soEvenCartanLie k)) g.1 = soEvenWeylDualHom k w := by
  let R := IsKilling.rootSystem (soEvenCartanLie k)
  let S := R.weylGroup.map (RootPairing.Equiv.weightHom R)
  have hmem : soEvenWeylDualHom k w ∈ S :=
    soEvenWeylD_induction (fun x => soEvenWeylDualHom k x ∈ S)
      (by rw [(soEvenWeylDualHom k).map_one]; exact S.one_mem)
      (fun a b hab => by rw [soEvenWeylDualHom_swap hab]; exact ⟨_, (weylGroup.ofIdx R (soEvenRtDiff a b hab)).2, rfl⟩)
      (fun a b hab => by rw [soEvenWeylDualHom_sumRefl hab]; exact ⟨_, (weylGroup.ofIdx R (soEvenRtSumPos a b hab)).2, rfl⟩)
      (fun u v hu hv => by rw [(soEvenWeylDualHom k).map_mul]; exact S.mul_mem hu hv) w
  obtain ⟨e, he, h⟩ := hmem; exact ⟨⟨e, he⟩, h⟩

private lemma soEvenWeyl_weylD_of_mem {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)]
    (g : (IsKilling.rootSystem (soEvenCartanLie k)).weylGroup) :
    ∃ w : soEvenWeylD k, soEvenWeylDualHom k w = RootPairing.Equiv.weightHom (IsKilling.rootSystem (soEvenCartanLie k)) g.1 := by
  let R := IsKilling.rootSystem (soEvenCartanLie k); obtain ⟨e, he⟩ := g
  induction he using RootPairing.weylGroup.induction with
  | mem α =>
    have hneg_refl (r₁ r₂ : (soEvenCartanLie k).root) (hr : R.root r₂ = -R.root r₁) (hc : R.coroot r₂ = -R.coroot r₁) :
        RootPairing.Equiv.weightHom R (RootPairing.Equiv.reflection R r₂) = RootPairing.Equiv.weightHom R (RootPairing.Equiv.reflection R r₁) := by
      ext μ H; change (μ - μ (R.coroot r₂) • R.root r₂) H = (μ - μ (R.coroot r₁) • R.root r₁) H
      rw [hr, hc, map_neg, neg_smul, smul_neg, neg_neg]
    rcases soEvenRoot_cases α with ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact ⟨soEvenWeylSwap a b, soEvenWeylDualHom_swap hab⟩
    · exact ⟨soEvenWeylPairFlipSwap a b (ne_of_lt hab), soEvenWeylDualHom_sumRefl (ne_of_lt hab)⟩
    · have hnegr := hneg_refl (soEvenRtSumPos a b (ne_of_lt hab)) (soEvenRtSumNeg a b (ne_of_lt hab))
        (LinearMap.ext fun H => by rw [soEven_root_sumNeg_val, LinearMap.neg_apply, soEven_root_sumPos_val]; simp only [soEvenWtFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib])
        (by change IsKilling.coroot (soEvenRtSumNeg a b _).1 = -IsKilling.coroot (soEvenRtSumPos a b _).1; rw [(soEven_coroot_sum (ne_of_lt hab)).1, (soEven_coroot_sum (ne_of_lt hab)).2])
      exact ⟨soEvenWeylPairFlipSwap a b (ne_of_lt hab), (soEvenWeylDualHom_sumRefl (ne_of_lt hab)).trans hnegr.symm⟩
  | one => exact ⟨1, (map_one (soEvenWeylDualHom k)).trans (RootPairing.Equiv.weightHom R).map_one.symm⟩
  | mul e₁ e₂ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, h₁⟩ := ih₁; obtain ⟨w₂, h₂⟩ := ih₂
    exact ⟨w₁ * w₂, ((soEvenWeylDualHom k).map_mul w₁ w₂).trans ((congrArg₂ (· * ·) h₁ h₂).trans ((RootPairing.Equiv.weightHom R).map_mul e₁ e₂).symm)⟩

/-- Explicit all-rank group isomorphism `soEvenWeylD k ≃* (IsKilling.rootSystem (soEvenCartanLie k)).weylGroup`. -/
def soEvenWeylEquiv (k : ℕ) [LieAlgebra.IsKilling ℂ (SOEvenC k)] :
    soEvenWeylD k ≃* (IsKilling.rootSystem (soEvenCartanLie k)).weylGroup where
  toFun w := (soEvenWeyl_mem_of_weylD w).choose
  invFun g := (soEvenWeyl_weylD_of_mem g).choose
  left_inv w := soEvenWeylDualHom_injective k ((soEvenWeyl_weylD_of_mem _).choose_spec.trans (soEvenWeyl_mem_of_weylD w).choose_spec)
  right_inv g := Subtype.ext (RootPairing.Equiv.weightHom_injective _ ((soEvenWeyl_mem_of_weylD _).choose_spec.trans (soEvenWeyl_weylD_of_mem g).choose_spec))
  map_mul' w₁ w₂ := Subtype.ext (RootPairing.Equiv.weightHom_injective _ <| by
    have h1 := (soEvenWeyl_mem_of_weylD (w₁ * w₂)).choose_spec
    have h2 := (soEvenWeyl_mem_of_weylD w₁).choose_spec; have h3 := (soEvenWeyl_mem_of_weylD w₂).choose_spec
    exact h1.trans (((soEvenWeylDualHom k).map_mul w₁ w₂).trans ((congrArg₂ (· * ·) h2.symm h3.symm).trans
      ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (soEvenCartanLie k))).map_mul _ _).symm)))

lemma soEvenWeylEquiv_smul {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] (w : soEvenWeylD k) (m : Fin k → ℤ) :
    (soEvenWeylEquiv k w) • soEvenWtFun (fun i => (m i : ℂ)) =
      soEvenWtFun (fun i => (signedFreq k (soEvenWeylDEquiv k w).1 m i : ℂ)) := by
  have h1 : (soEvenWeylEquiv k w) • soEvenWtFun (fun i => (m i : ℂ)) = soEvenWeylDualHom k w (soEvenWtFun fun i => (m i : ℂ)) :=
    congrArg (fun f => f (soEvenWtFun fun i => (m i : ℂ))) (soEvenWeyl_mem_of_weylD w).choose_spec
  rw [h1]; ext H; change soEvenWtFun _ (soEvenWeylCartanLin w H) = _; rw [soEvenWeylCartanLin_wtFun]
  exact congrArg (fun f => soEvenWtFun f H) (funext fun i => by cases hf : w.1.flip i <;> simp [signedFreq, soEvenWeylDEquiv, hf])

lemma soEvenWeylEquiv_sign {k : ℕ} [LieAlgebra.IsKilling ℂ (SOEvenC k)] (w : soEvenWeylD k) :
    weylSign (IsKilling.rootSystem (soEvenCartanLie k)) (soEvenWeylEquiv k w) =
      signedPermSign (soEvenWeylDEquiv k w).1 := by
  let R := IsKilling.rootSystem (soEvenCartanLie k)
  have hmain : ∀ x : soEvenWeylD k, weylSign R (soEvenWeylEquiv k x) = (Equiv.Perm.sign x.1.perm : ℤ) :=
    soEvenWeylD_induction (fun x => weylSign R (soEvenWeylEquiv k x) = (Equiv.Perm.sign x.1.perm : ℤ))
      (((congrArg (weylSign R) (soEvenWeylEquiv k).map_one).trans (WeylCharacterRing.weylSign_one R)).trans (by simp [show (1 : WeylBC k).perm = 1 from rfl]))
      (fun a b hab => by
        have hsw : soEvenWeylEquiv k (soEvenWeylSwap a b) = weylGroup.ofIdx R (soEvenRtDiff a b hab) :=
          Subtype.ext (RootPairing.Equiv.weightHom_injective R ((soEvenWeyl_mem_of_weylD _).choose_spec.trans (soEvenWeylDualHom_swap hab)))
        exact ((congrArg (weylSign R) hsw).trans (weylSign_ofIdx R (soEvenRtDiff a b hab))).trans (by simp [soEvenWeylSwap, Equiv.Perm.sign_swap hab]))
      (fun a b hab => by
        have hpf : soEvenWeylEquiv k (soEvenWeylPairFlipSwap a b hab) = weylGroup.ofIdx R (soEvenRtSumPos a b hab) :=
          Subtype.ext (RootPairing.Equiv.weightHom_injective R ((soEvenWeyl_mem_of_weylD _).choose_spec.trans (soEvenWeylDualHom_sumRefl hab)))
        exact ((congrArg (weylSign R) hpf).trans (weylSign_ofIdx R (soEvenRtSumPos a b hab))).trans (by simp [soEvenWeylPairFlipSwap, Equiv.Perm.sign_swap hab]))
      (fun u v hu hv => ((congrArg (weylSign R) ((soEvenWeylEquiv k).map_mul u v)).trans (weylSign_mul R _ _)).trans
        (by rw [hu, hv]; change _ = (Equiv.Perm.sign (u.1.perm * v.1.perm) : ℤ); rw [Equiv.Perm.sign.map_mul, Units.val_mul]))
  have hsgn : Equiv.Perm.sign w.1.perm.symm = Equiv.Perm.sign w.1.perm := by
    change Equiv.Perm.sign w.1.perm⁻¹ = _; rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign w.1.perm) with h | h <;> simp [h]
  have hprod1 : (∏ i : Fin k, if w.1.flip i then (-1 : ℤ) else 1) = 1 := by
    rw [← soEvenFlipSign_coe, show soEvenFlipSign k w.1 = 1 from w.2, Units.val_one]
  rw [hmain w]; change (Equiv.Perm.sign w.1.perm : ℤ) = (Equiv.Perm.sign w.1.perm.symm : ℤ) * ∏ i : Fin k, if w.1.flip i then (-1 : ℤ) else 1
  rw [hsgn, hprod1, mul_one]

end
end EverythingIsALie.Lie.Algebras