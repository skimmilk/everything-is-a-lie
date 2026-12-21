/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Algebras.Sp2kComplexKilling
import EverythingIsALie.CompactLie.General.ClassicalGeneralWeyl
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# All-Rank `sp(2k, ℂ)` Root System, `C_k` Simple Base, `ρ_k`, and `WeylBC k` Identification

Establishes uniformly for every `k ≥ 1`:
1. Complete classification of the roots and coroots of `IsKilling.rootSystem (sp2kCartanLie k)`.
2. Positive simple base `sp2kPosBase k hk = {ε_i - ε_{i+1} (i < k - 1), 2 ε_{k - 1}}` and
   Weyl vector `sp2k_weylRho_eq : weylRho (sp2kPosBase k hk) = sp2kWtFun (fun i => k - i)`.
3. Explicit group isomorphism `sp2kWeylEquiv k : WeylBC k ≃* (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup`
   matching both the signed-permutation weight action and `weylSign`.
-/

namespace EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.CompactLie
open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance
noncomputable section
local instance sp2kRoot_decEq (k : ℕ) : DecidableEq (sp2kCartanLie k).root := Classical.decEq _

/-! ### 1. Roots, Coroots, and Complete Root Classification of `C_k` -/
private def sp2kMkRoot {k : ℕ} (c : Fin k → ℂ) (X : Sp2kC k) (hX : X ≠ 0)
    (hbr : ∀ H : sp2kCartanLie k, ⁅(H : Sp2kC k), X⁆ = sp2kWtFun c H • X) (hne : ∃ i, c i ≠ 0) : (sp2kCartanLie k).root :=
  ⟨⟨⇑(sp2kWtFun c), fun hbot => hX (by have hm := sp2k_mem_rootSpace hbr; rw [rootSpace, hbot] at hm; simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; intro h0
      obtain ⟨i, hi⟩ := hne; have h := congrFun h0 (sp2kCartanH i); simp at h; exact hi h⟩
/-- Roots `ε_i - ε_j` (`i ≠ j`), `ε_i + ε_j`, and `-(ε_i + ε_j)` of `sp(2k, ℂ)`. -/
def sp2kRtDiff {k : ℕ} (i j : Fin k) (hij : i ≠ j) : (sp2kCartanLie k).root :=
  sp2kMkRoot (Pi.single i 1 - Pi.single j 1) (sp2kE i j)
    (fun h0 => by have := congrArg (fun M : Sp2kC k => M.val (Sum.inl i) (Sum.inl j)) h0; simp [sp2kE, sp2kMk, Matrix.single] at this)
    (fun H => sp2k_cartan_bracket_E H i j) ⟨i, by simp [hij]⟩
def sp2kRtSumPos {k : ℕ} (i j : Fin k) : (sp2kCartanLie k).root :=
  sp2kMkRoot (Pi.single i 1 + Pi.single j 1) (sp2kB i j)
    (fun h0 => by have := congrArg (fun M : Sp2kC k => M.val (Sum.inl i) (Sum.inr j)) h0; simp [sp2kB, sp2kMk, sp2kSymSingle] at this)
    (fun H => sp2k_cartan_bracket_B H i j) ⟨i, by by_cases hij : i = j <;> simp [hij]⟩
def sp2kRtSumNeg {k : ℕ} (i j : Fin k) : (sp2kCartanLie k).root :=
  sp2kMkRoot (-(Pi.single i 1 + Pi.single j 1)) (sp2kC i j)
    (fun h0 => by have := congrArg (fun M : Sp2kC k => M.val (Sum.inr i) (Sum.inl j)) h0; simp [sp2kC, sp2kMk, sp2kSymSingle] at this)
    (fun H => sp2k_cartan_bracket_C H i j) ⟨i, by by_cases hij : i = j <;> simp [hij]⟩
private lemma sp2k_root_diff_val {k : ℕ} {i j : Fin k} (hij : i ≠ j) : (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kRtDiff i j hij) = sp2kWtFun (Pi.single i 1 - Pi.single j 1) := LinearMap.ext fun _ => rfl
private lemma sp2k_root_sumPos_val {k : ℕ} (i j : Fin k) : (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kRtSumPos i j) = sp2kWtFun (Pi.single i 1 + Pi.single j 1) := LinearMap.ext fun _ => rfl
private lemma sp2k_root_sumNeg_val {k : ℕ} (i j : Fin k) : (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kRtSumNeg i j) = sp2kWtFun (-(Pi.single i 1 + Pi.single j 1)) := LinearMap.ext fun _ => rfl
private lemma sp2k_coroot_pair {k : ℕ} {r₁ r₂ : (sp2kCartanLie k).root} {h : sp2kCartanLie k} {e f : Sp2kC k}
    (he : e ∈ rootSpace (sp2kCartanLie k) r₁.1) (hf : f ∈ rootSpace (sp2kCartanLie k) r₂.1)
    (hr : (-(r₁.1 : sp2kCartanLie k → ℂ)) = r₂.1) (hne : (h : Sp2kC k) ≠ 0) (hef : ⁅e, f⁆ = (h : Sp2kC k))
    (hhe : ⁅(h : Sp2kC k), e⁆ = (2 : ℕ) • e) (hhf : ⁅(h : Sp2kC k), f⁆ = -((2 : ℕ) • f)) :
    IsKilling.coroot r₁.1 = h ∧ IsKilling.coroot r₂.1 = -h := by
  have ht1 : IsSl2Triple (h : Sp2kC k) e f := ⟨hne, hef, hhe, hhf⟩
  have ht2 : IsSl2Triple (-(h : Sp2kC k)) f e := ⟨by simpa using hne, by rw [← lie_skew, hef], by rw [neg_lie, hhf, neg_neg], by rw [neg_lie, hhe]⟩
  exact ⟨Subtype.ext (ht1.h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₁) he (hr ▸ hf)).symm, Subtype.ext (ht2.h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₂) hf (by rw [← hr, neg_neg]; exact he)).symm⟩
private lemma sp2k_bracket_E_symm {k : ℕ} (i j : Fin k) : ⁅sp2kE i j, sp2kE j i⁆ = (sp2kCartanH i - sp2kCartanH j : Sp2kC k) := by
  apply Subtype.ext; change (sp2kE i j).val * (sp2kE j i).val - (sp2kE j i).val * (sp2kE i j).val = (sp2kH i).val - (sp2kH j).val
  dsimp only [sp2kE, sp2kH, sp2kMk]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  have hsq (a b : Fin k) : Matrix.single a b (1 : ℂ) * Matrix.single b a (1 : ℂ) = Matrix.single a a (1 : ℂ) := by
    ext r c; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_and]
    by_cases hr : a = r <;> by_cases hc : a = c <;> simp [hr, hc, Finset.sum_ite_eq]
  have htr (a b : Fin k) : (Matrix.single a b (1 : ℂ))ᵀ = Matrix.single b a (1 : ℂ) := by ext r c; simp [Matrix.single, and_comm]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, htr, hsq]; congr 1; abel

private lemma sp2k_bracket_B_C {k : ℕ} (i j : Fin k) :
    ⁅sp2kB i j, sp2kC i j⁆ = ((if i = j then sp2kCartanH i else sp2kCartanH i + sp2kCartanH j : sp2kCartanLie k) : Sp2kC k) := by
  apply Subtype.ext
  have hb (M : Matrix (Fin k) (Fin k) ℂ) :
      Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) ℂ) M 0 (-(0 : Matrix (Fin k) (Fin k) ℂ)ᵀ) *
        Matrix.fromBlocks 0 0 M (-(0 : Matrix (Fin k) (Fin k) ℂ)ᵀ) -
      Matrix.fromBlocks 0 0 M (-(0 : Matrix (Fin k) (Fin k) ℂ)ᵀ) *
        Matrix.fromBlocks 0 M 0 (-(0 : Matrix (Fin k) (Fin k) ℂ)ᵀ) = Matrix.fromBlocks (M * M) 0 0 (-(M * M)) := by
    rw [Matrix.transpose_zero, neg_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]; simp
  change (sp2kB i j).val * (sp2kC i j).val - (sp2kC i j).val * (sp2kB i j).val = _
  dsimp only [sp2kB, sp2kC, sp2kMk]; rw [hb]
  have hsq : sp2kSymSingle i j * sp2kSymSingle i j = if i = j then Matrix.single i i 1 else Matrix.single i i 1 + Matrix.single j j 1 := by
    ext r c; simp only [Matrix.mul_apply, sp2kSymSingle, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, or_self, mul_ite, mul_one, mul_zero, Matrix.single, Matrix.of_apply]
      by_cases h1 : r = i ∧ c = i; · obtain ⟨rfl, rfl⟩ := h1; simp [Finset.sum_ite_eq']
      · rw [Finset.sum_eq_zero fun x _ => by
          by_cases hri : r = i
          · by_cases hxi : x = i; · subst hri; subst hxi; simp [show c ≠ x from fun h => h1 ⟨rfl, h⟩]
            · simp [hxi]
          · simp [hri]]
        simp [show ¬(i = r ∧ i = c) from fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩]
    · rw [if_neg hij]; simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin k)))
        (fun x _ hx => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [hx.1, hx.2]), Finset.sum_pair hij]
      by_cases hr1 : r = i
      · subst hr1; by_cases hc1 : c = r; · subst hc1; simp [hij, Ne.symm hij]
        · simp [hij, Ne.symm hij, hc1, Ne.symm hc1]
      · by_cases hr2 : r = j
        · subst hr2; by_cases hc2 : c = r; · subst hc2; simp [hij, Ne.symm hij]
          · simp [hij, Ne.symm hij, hc2, Ne.symm hc2]
        · simp [hr1, hr2, Ne.symm hr1, Ne.symm hr2]
  rw [hsq]; split_ifs with hij
  · subst hij; simp [sp2kCartanH, sp2kH, sp2kMk]
  · change _ = (sp2kH i).val + (sp2kH j).val; dsimp only [sp2kH, sp2kMk]
    rw [Matrix.fromBlocks_add, add_zero]; congr 1
    ext a b; simp [Matrix.single, and_comm, add_comm]

lemma sp2k_coroot_diff {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    IsKilling.coroot (sp2kRtDiff i j hij).1 = sp2kCartanH i - sp2kCartanH j :=
  (sp2k_coroot_pair (r₁ := sp2kRtDiff i j hij) (r₂ := sp2kRtDiff j i hij.symm)
    (sp2k_mem_rootSpace fun H => sp2k_cartan_bracket_E H i j)
    (sp2k_mem_rootSpace fun H => sp2k_cartan_bracket_E H j i)
    (funext fun H => by change -(sp2kWtFun (Pi.single i 1 - Pi.single j 1) H) = sp2kWtFun (Pi.single j 1 - Pi.single i 1) H; simp [sp2kWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply])
    (fun h0 => by have := congrArg (fun M : Sp2kC k => M.val (Sum.inl i) (Sum.inl i)) h0; simp [sp2kCartanH, sp2kH, sp2kMk, Matrix.single, hij.symm] at this)
    (sp2k_bracket_E_symm i j)
    (by rw [sp2k_cartan_bracket_E, ← Nat.cast_smul_eq_nsmul ℂ, map_sub, sp2kWtFun_H, sp2kWtFun_H]; simp [hij, hij.symm]; norm_num)
    (by rw [sp2k_cartan_bracket_E, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_sub, sp2kWtFun_H, sp2kWtFun_H]; simp [hij, hij.symm]; norm_num)).1

lemma sp2k_coroot_sum {k : ℕ} (i j : Fin k) :
    IsKilling.coroot (sp2kRtSumPos i j).1 = (if i = j then sp2kCartanH i else sp2kCartanH i + sp2kCartanH j) ∧
    IsKilling.coroot (sp2kRtSumNeg i j).1 = -(if i = j then sp2kCartanH i else sp2kCartanH i + sp2kCartanH j) :=
  sp2k_coroot_pair (r₁ := sp2kRtSumPos i j) (r₂ := sp2kRtSumNeg i j)
    (sp2k_mem_rootSpace fun H => sp2k_cartan_bracket_B H i j)
    (sp2k_mem_rootSpace fun H => sp2k_cartan_bracket_C H i j)
    (funext fun H => by change -(sp2kWtFun (Pi.single i 1 + Pi.single j 1) H) = sp2kWtFun (-(Pi.single i 1 + Pi.single j 1)) H; simp [sp2kWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply])
    (fun h0 => by
      have := congrArg (fun M : Sp2kC k => M.val (Sum.inl i) (Sum.inl i)) h0
      by_cases hij : i = j
      · subst hij; simp [sp2kCartanH, sp2kH, sp2kMk, Matrix.single] at this
      · rw [if_neg hij] at this; simp [sp2kCartanH, sp2kH, sp2kMk, Matrix.single, Ne.symm hij] at this)
    (sp2k_bracket_B_C i j)
    (by rw [sp2k_cartan_bracket_B, ← Nat.cast_smul_eq_nsmul ℂ]; split_ifs with hij <;>
      [ (subst hij; rw [sp2kWtFun_H]; simp; norm_num); (rw [map_add, sp2kWtFun_H, sp2kWtFun_H]; simp [hij, Ne.symm hij]; norm_num) ])
    (by rw [sp2k_cartan_bracket_C, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul]; split_ifs with hij <;>
      [ (subst hij; rw [sp2kWtFun_H]; simp; norm_num); (rw [map_add, sp2kWtFun_H, sp2kWtFun_H]; simp [hij, Ne.symm hij]; norm_num) ])

lemma sp2kRoot_cases {k : ℕ} (α : (sp2kCartanLie k).root) :
    (∃ (i j : Fin k) (hij : i ≠ j), α = sp2kRtDiff i j hij) ∨
    (∃ i j : Fin k, α = sp2kRtSumPos i j) ∨ (∃ i j : Fin k, α = sp2kRtSumNeg i j) := by
  by_contra hnot; push Not at hnot; obtain ⟨hE, hB, hC⟩ := hnot
  have hne (r : (sp2kCartanLie k).root) (hr : α ≠ r) : (r.1 : sp2kCartanLie k → ℂ) ≠ (α.1 : sp2kCartanLie k → ℂ) :=
    fun heq => hr (Subtype.ext (by ext H; exact (congrFun heq H).symm))
  have h0ne : (0 : sp2kCartanLie k → ℂ) ≠ (α.1 : sp2kCartanLie k → ℂ) :=
    fun heq => LieSubalgebra.isNonZero_coe_root α (by ext H; exact (congrFun heq H).symm)
  set U := ⨆ (χ : sp2kCartanLie k → ℂ) (_ : χ ≠ (α.1 : sp2kCartanLie k → ℂ)), genWeightSpace (Sp2kC k) χ
  have hHmem (i : Fin k) : sp2kH i ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne
    ((mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : Sp2kC k), sp2kH i⁆ - (0 : ℂ) • sp2kH i = 0; rw [zero_smul, sub_zero]
      exact congrArg Subtype.val (trivial_lie_zero (sp2kCartanLie k) (sp2kCartanLie k) H (sp2kCartanH i))⟩))
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => by
    rw [sp2k_decomp X]
    refine U.add_mem (U.add_mem (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_)
      (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_)) (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_)
    · by_cases hij : p.1 = p.2; · rw [hij]; exact hHmem p.2
      · exact LieSubmodule.mem_iSup_of_mem (sp2kRtDiff p.1 p.2 hij).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hE p.1 p.2 hij)) (sp2k_mem_rootSpace fun H => sp2k_cartan_bracket_E H p.1 p.2))
    · exact LieSubmodule.mem_iSup_of_mem (sp2kRtSumPos p.1.1 p.1.2).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hB p.1.1 p.1.2)) (sp2k_mem_rootSpace fun H => sp2k_cartan_bracket_B H p.1.1 p.1.2))
    · exact LieSubmodule.mem_iSup_of_mem (sp2kRtSumNeg p.1.1 p.1.2).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hC p.1.1 p.1.2)) (sp2k_mem_rootSpace fun H => sp2k_cartan_bracket_C H p.1.1 p.1.2))
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ (sp2kCartanLie k) (Sp2kC k) (α.1 : sp2kCartanLie k → ℂ)
  change Disjoint (genWeightSpace (Sp2kC k) (α.1 : sp2kCartanLie k → ℂ)) U at hdisj
  rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

/-! ### 2. Positive Simple Base `C_k` and Weyl Vector `ρ_k` -/

/-- The `k` simple roots of `C_k`: `α_i = ε_i - ε_{i+1}` (`i < k - 1`) and `α_{k-1} = 2 ε_{k-1}`. -/
def sp2kSimpleRoot (k : ℕ) (i : Fin k) : (sp2kCartanLie k).root :=
  if h : i.1 + 1 < k then sp2kRtDiff i ⟨i.1 + 1, h⟩ (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
  else sp2kRtSumPos i i

lemma sp2kSimpleRoot_root_H {k : ℕ} (i j : Fin k) :
    (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kSimpleRoot k i) (sp2kCartanH j) =
      if h : i.1 + 1 < k then (if j = i then 1 else 0) - (if j = ⟨i.1 + 1, h⟩ then 1 else 0)
      else if j = i then 2 else 0 := by
  by_cases h : i.1 + 1 < k
  · simp only [sp2kSimpleRoot, dif_pos h, sp2k_root_diff_val, sp2kWtFun_H, Pi.sub_apply, Pi.single_apply]
  · simp only [sp2kSimpleRoot, dif_neg h, sp2k_root_sumPos_val, sp2kWtFun_H, Pi.add_apply, Pi.single_apply]
    by_cases hji : j = i; · simp [hji]; norm_num
    · simp [hji]

lemma sp2kSimpleRoot_coroot {k : ℕ} (i : Fin k) :
    (IsKilling.rootSystem (sp2kCartanLie k)).coroot (sp2kSimpleRoot k i) =
      if h : i.1 + 1 < k then sp2kCartanH i - sp2kCartanH ⟨i.1 + 1, h⟩ else sp2kCartanH i := by
  change IsKilling.coroot (sp2kSimpleRoot k i).1 = _; by_cases h : i.1 + 1 < k
  · simp only [sp2kSimpleRoot, dif_pos h]; exact sp2k_coroot_diff _
  · simp only [sp2kSimpleRoot, dif_neg h]; simpa using (sp2k_coroot_sum i i).1

private lemma sp2kPosBase_indep_root (k : ℕ) :
    LinearIndepOn ℂ (IsKilling.rootSystem (sp2kCartanLie k)).root (Finset.univ.image (sp2kSimpleRoot k) : Finset (sp2kCartanLie k).root) := by
  rw [linearIndepOn_iff']; intro s c hs hsum r hr; obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp (hs hr)
  have hstep (i : Fin k) (his : sp2kSimpleRoot k i ∈ s)
      (hprev : ∀ j : Fin k, j.1 + 1 = i.1 → sp2kSimpleRoot k j ∈ s → c (sp2kSimpleRoot k j) = 0) : c (sp2kSimpleRoot k i) = 0 := by
    have hev : ∑ x ∈ s, c x * (IsKilling.rootSystem (sp2kCartanLie k)).root x (sp2kCartanH i) = 0 := by
      have h0 := LinearMap.congr_fun hsum (sp2kCartanH i); simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] using h0
    rw [Finset.sum_eq_single (sp2kSimpleRoot k i)] at hev
    · rw [sp2kSimpleRoot_root_H] at hev; by_cases h : i.1 + 1 < k
      · rw [dif_pos h, if_pos rfl, if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; omega), sub_zero, mul_one] at hev; exact hev
      · rw [dif_neg h, if_pos rfl] at hev; exact (mul_eq_zero.mp hev).resolve_right two_ne_zero
    · intro x hx hxi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      have hji : j ≠ i := fun h => hxi (congrArg _ h)
      by_cases hjm : j.1 + 1 = i.1; · rw [hprev j hjm hx, zero_mul]
      · rw [sp2kSimpleRoot_root_H]; by_cases h : j.1 + 1 < k
        · rw [dif_pos h, if_neg hji.symm, if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]; ring
        · rw [dif_neg h, if_neg hji.symm, mul_zero]
    · intro h; exact absurd his h
  have hall : ∀ n : ℕ, ∀ i : Fin k, i.1 = n → sp2kSimpleRoot k i ∈ s → c (sp2kSimpleRoot k i) = 0 := fun n => by
    induction n with | zero => intro i _ his; exact hstep i his fun j hj => by omega | succ m ih => intro i _ his; exact hstep i his fun j hj => ih j (by omega)
  exact hall i₀.1 i₀ rfl hr

private lemma sp2kPosBase_indep_coroot (k : ℕ) :
    LinearIndepOn ℂ (IsKilling.rootSystem (sp2kCartanLie k)).coroot (Finset.univ.image (sp2kSimpleRoot k) : Finset (sp2kCartanLie k).root) := by
  rw [linearIndepOn_iff']; intro s c hs hsum r hr; obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp (hs hr)
  have hstep (i : Fin k) (his : sp2kSimpleRoot k i ∈ s)
      (hprev : ∀ j : Fin k, j.1 + 1 = i.1 → sp2kSimpleRoot k j ∈ s → c (sp2kSimpleRoot k j) = 0) : c (sp2kSimpleRoot k i) = 0 := by
    have hev : ∑ x ∈ s, c x * sp2kWtFun (Pi.single i 1) ((IsKilling.rootSystem (sp2kCartanLie k)).coroot x) = 0 := by
      have h0 := congrArg (sp2kWtFun (Pi.single i 1)) hsum; simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h0
    rw [Finset.sum_eq_single (sp2kSimpleRoot k i)] at hev
    · rw [sp2kSimpleRoot_coroot] at hev; split_ifs at hev with h
      · rw [map_sub, sp2kWtFun_H, sp2kWtFun_H, Pi.single_eq_same, Pi.single_eq_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)] at hev; simpa using hev
      · rw [sp2kWtFun_H, Pi.single_eq_same] at hev; simpa using hev
    · intro x hx hxi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      have hji : j ≠ i := fun h => hxi (congrArg _ h)
      by_cases hjm : j.1 + 1 = i.1; · rw [hprev j hjm hx, zero_mul]
      · rw [sp2kSimpleRoot_coroot]; split_ifs with h
        · rw [map_sub, sp2kWtFun_H, sp2kWtFun_H, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]; ring
        · rw [sp2kWtFun_H, Pi.single_eq_of_ne hji, mul_zero]
    · intro h; exact absurd his h
  have hall : ∀ n : ℕ, ∀ i : Fin k, i.1 = n → sp2kSimpleRoot k i ∈ s → c (sp2kSimpleRoot k i) = 0 := fun n => by
    induction n with | zero => intro i _ his; exact hstep i his fun j hj => by omega | succ m ih => intro i _ his; exact hstep i his fun j hj => ih j (by omega)
  exact hall i₀.1 i₀ rfl hr

private lemma sp2kPosBase_root_mem {k : ℕ} (hk : 1 ≤ k) (α : (sp2kCartanLie k).root) :
    (IsKilling.rootSystem (sp2kCartanLie k)).root α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (sp2kCartanLie k)).root '' ↑(Finset.univ.image (sp2kSimpleRoot k))) ∨
    -(IsKilling.rootSystem (sp2kCartanLie k)).root α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (sp2kCartanLie k)).root '' ↑(Finset.univ.image (sp2kSimpleRoot k))) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem (sp2kCartanLie k)).root '' ↑(Finset.univ.image (sp2kSimpleRoot k)))
  have hsimp (i : Fin k) : (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kSimpleRoot k i) ∈ S := AddSubmonoid.subset_closure ⟨sp2kSimpleRoot k i, by simp, rfl⟩
  have hdiff_le : ∀ d : ℕ, ∀ i j : Fin k, i.1 + d = j.1 → sp2kWtFun (Pi.single i 1 - Pi.single j 1) ∈ S := fun d => by
    induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega), sub_self]; convert S.zero_mem; ext H; simp [sp2kWtFun]
    | succ d ih =>
      intro i j hij; let i' : Fin k := ⟨i.1 + 1, by omega⟩
      have hstep : sp2kWtFun (Pi.single i 1 - Pi.single i' 1) ∈ S := by
        have hm := hsimp i; unfold sp2kSimpleRoot at hm; rw [dif_pos (by omega : i.1 + 1 < k)] at hm; exact hm
      convert S.add_mem hstep (ih i' j (by dsimp [i']; omega)) using 1; ext H; simp [sp2kWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  let iL : Fin k := ⟨k - 1, by omega⟩
  have hlongL : sp2kWtFun (Pi.single iL 1 + Pi.single iL 1) ∈ S := by have hm := hsimp iL; unfold sp2kSimpleRoot at hm; rw [dif_neg (by dsimp [iL]; omega)] at hm; exact hm
  have hsum_mem (i j : Fin k) : sp2kWtFun (Pi.single i 1 + Pi.single j 1) ∈ S := by
    convert S.add_mem (S.add_mem (hdiff_le (k - 1 - i.1) i iL (by dsimp [iL]; omega)) (hdiff_le (k - 1 - j.1) j iL (by dsimp [iL]; omega))) hlongL using 1
    ext H; simp [sp2kWtFun, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Pi.single_apply]; ring
  rcases sp2kRoot_cases α with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hdiff_le (j.1 - i.1) i j (by omega))
    · refine Or.inr ?_; convert hdiff_le (i.1 - j.1) j i (by omega) using 1
      ext H; rw [LinearMap.neg_apply, sp2k_root_diff_val]; simp [sp2kWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  · exact Or.inl (hsum_mem i j)
  · refine Or.inr ?_; convert hsum_mem i j using 1
    ext H; rw [LinearMap.neg_apply, sp2k_root_sumNeg_val]; simp [sp2kWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]

private lemma sp2kPosBase_coroot_mem {k : ℕ} (hk : 1 ≤ k) (α : (sp2kCartanLie k).root) :
    (IsKilling.rootSystem (sp2kCartanLie k)).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (sp2kCartanLie k)).coroot '' ↑(Finset.univ.image (sp2kSimpleRoot k))) ∨
    -(IsKilling.rootSystem (sp2kCartanLie k)).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (sp2kCartanLie k)).coroot '' ↑(Finset.univ.image (sp2kSimpleRoot k))) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem (sp2kCartanLie k)).coroot '' ↑(Finset.univ.image (sp2kSimpleRoot k)))
  have hsimp (i : Fin k) : (IsKilling.rootSystem (sp2kCartanLie k)).coroot (sp2kSimpleRoot k i) ∈ S := AddSubmonoid.subset_closure ⟨sp2kSimpleRoot k i, by simp, rfl⟩
  have hdiff_le : ∀ d : ℕ, ∀ i j : Fin k, i.1 + d = j.1 → sp2kCartanH i - sp2kCartanH j ∈ S := fun d => by
    induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega), sub_self]; exact S.zero_mem
    | succ d ih =>
      intro i j hij; let i' : Fin k := ⟨i.1 + 1, by omega⟩
      have hstep : sp2kCartanH i - sp2kCartanH i' ∈ S := by have hm := hsimp i; rw [sp2kSimpleRoot_coroot, dif_pos (by omega : i.1 + 1 < k)] at hm; exact hm
      convert S.add_mem hstep (ih i' j (by dsimp [i']; omega)) using 1; abel
  let iL : Fin k := ⟨k - 1, by omega⟩
  have hHL : sp2kCartanH iL ∈ S := by have hm := hsimp iL; rw [sp2kSimpleRoot_coroot, dif_neg (by dsimp [iL]; omega)] at hm; exact hm
  have hH_mem (i : Fin k) : sp2kCartanH i ∈ S := by convert S.add_mem (hdiff_le (k - 1 - i.1) i iL (by dsimp [iL]; omega)) hHL using 1; abel
  rcases sp2kRoot_cases α with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · change IsKilling.coroot (sp2kRtDiff i j hij).1 ∈ S ∨ -IsKilling.coroot (sp2kRtDiff i j hij).1 ∈ S
    rw [sp2k_coroot_diff hij]; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hdiff_le (j.1 - i.1) i j (by omega))
    · exact Or.inr (by convert hdiff_le (i.1 - j.1) j i (by omega) using 1; abel)
  · change IsKilling.coroot (sp2kRtSumPos i j).1 ∈ S ∨ _; rw [(sp2k_coroot_sum i j).1]
    split_ifs; exact Or.inl (hH_mem i); exact Or.inl (S.add_mem (hH_mem i) (hH_mem j))
  · change _ ∨ -IsKilling.coroot (sp2kRtSumNeg i j).1 ∈ S; rw [(sp2k_coroot_sum i j).2, neg_neg]
    split_ifs; exact Or.inr (hH_mem i); exact Or.inr (S.add_mem (hH_mem i) (hH_mem j))

/-- Construct `sp2kPosBase` and `sp2k_weylRho_eq` for `k ≥ 1`. -/
def sp2kPosBase (k : ℕ) (hk : 1 ≤ k) : (IsKilling.rootSystem (sp2kCartanLie k)).Base where
  support := Finset.univ.image (sp2kSimpleRoot k)
  linearIndepOn_root := sp2kPosBase_indep_root k
  linearIndepOn_coroot := sp2kPosBase_indep_coroot k
  root_mem_or_neg_mem := sp2kPosBase_root_mem hk
  coroot_mem_or_neg_mem := sp2kPosBase_coroot_mem hk
theorem sp2k_weylRho_eq (k : ℕ) (hk : 1 ≤ k) :
    weylRho (sp2kPosBase k hk) = sp2kWtFun (fun i : Fin k => ((k - i.1 : ℕ) : ℂ)) := by
  refine (sp2kPosBase k hk).flip.toWeightBasis.ext fun r => ?_; rw [RootPairing.Base.toWeightBasis_apply]
  have hr : r.1 ∈ (sp2kPosBase k hk).support := by simpa [RootPairing.Base.flip_support] using r.2
  change (IsKilling.rootSystem (sp2kCartanLie k)).toLinearMap (weylRho (sp2kPosBase k hk)) ((IsKilling.rootSystem (sp2kCartanLie k)).coroot r.1) = _
  rw [weylRho_pairing_simple (b := sp2kPosBase k hk) hr]; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
  change (1 : ℂ) = sp2kWtFun (fun j : Fin k => ((k - j.1 : ℕ) : ℂ)) ((IsKilling.rootSystem (sp2kCartanLie k)).coroot r.1)
  rw [← hi, sp2kSimpleRoot_coroot]; split_ifs with h
  · rw [map_sub, sp2kWtFun_H, sp2kWtFun_H, show k - i.1 = (k - (i.1 + 1)) + 1 by omega]; push_cast; ring
  · rw [sp2kWtFun_H, show k - i.1 = 1 by omega]; norm_num

/-! ### 3. All-Rank Weyl Group Identification `WeylBC k ≃* weylGroup` -/

private def sp2kWeylCartanLin {k : ℕ} (w : WeylBC k) : sp2kCartanLie k →ₗ[ℂ] sp2kCartanLie k where
  toFun H := ∑ i : Fin k, ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inl (w.perm i)) (Sum.inl (w.perm i))) • sp2kCartanH i
  map_add' x y := by
    change ∑ i : Fin k, ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * (x.1.val (Sum.inl (w.perm i)) (Sum.inl (w.perm i)) + y.1.val (Sum.inl (w.perm i)) (Sum.inl (w.perm i)))) • sp2kCartanH i = _
    simp [mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    change ∑ i : Fin k, ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * (c * x.1.val (Sum.inl (w.perm i)) (Sum.inl (w.perm i)))) • sp2kCartanH i = _
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; congr 1; ring

private lemma sp2kWeylCartanLin_wtFun {k : ℕ} (w : WeylBC k) (c : Fin k → ℂ) (H : sp2kCartanLie k) :
    sp2kWtFun c (sp2kWeylCartanLin w H) =
      sp2kWtFun (fun i => (if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i)) H := by
  have hL : sp2kWtFun c (sp2kWeylCartanLin w H) =
      ∑ i : Fin k, ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inl (w.perm i)) (Sum.inl (w.perm i))) * c i := by
    simp only [sp2kWeylCartanLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, sp2kWtFun_H, smul_eq_mul]
  rw [hL, show sp2kWtFun (fun i => (if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i)) H =
      ∑ i : Fin k, ((if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i)) * H.1.val (Sum.inl i) (Sum.inl i) from rfl]
  exact (Equiv.sum_comp w.perm.symm (fun i => (if w.flip (w.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inl (w.perm i)) (Sum.inl (w.perm i)) * c i)).symm.trans
    (Finset.sum_congr rfl fun i _ => by simp only [Equiv.apply_symm_apply]; ring)

private def sp2kWeylDualHom (k : ℕ) :
    WeylBC k →* (Module.Dual ℂ (sp2kCartanLie k) ≃ₗ[ℂ] Module.Dual ℂ (sp2kCartanLie k)) where
  toFun w :=
    { toFun := fun μ => μ.comp (sp2kWeylCartanLin w), invFun := fun μ => μ.comp (sp2kWeylCartanLin w⁻¹)
      left_inv := fun μ => LinearMap.ext fun H => by
        rw [sp2kWtFun_ext_dual μ]; change sp2kWtFun _ (sp2kWeylCartanLin w (sp2kWeylCartanLin w⁻¹ H)) = _
        rw [sp2kWeylCartanLin_wtFun, sp2kWeylCartanLin_wtFun]
        exact congrArg (fun f => sp2kWtFun f H) (funext fun i => by
          change (if w.flip (w.perm i) then (-1 : ℂ) else 1) * ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * μ (sp2kCartanH (w.perm.symm (w⁻¹.perm.symm i)))) = _
          have hp : w.perm.symm (w⁻¹.perm.symm i) = i := by change w.perm.symm (w.perm i) = i; simp
          rw [hp]; cases w.flip (w.perm i) <;> simp)
      right_inv := fun μ => LinearMap.ext fun H => by
        rw [sp2kWtFun_ext_dual μ]; change sp2kWtFun _ (sp2kWeylCartanLin w⁻¹ (sp2kWeylCartanLin w H)) = _
        rw [sp2kWeylCartanLin_wtFun, sp2kWeylCartanLin_wtFun]
        exact congrArg (fun f => sp2kWtFun f H) (funext fun i => by
          change (if w.flip i then (-1 : ℂ) else 1) * ((if w.flip (w.perm (w.perm.symm i)) then (-1 : ℂ) else 1) * μ (sp2kCartanH (w⁻¹.perm.symm (w.perm.symm i)))) = _
          have hp : w⁻¹.perm.symm (w.perm.symm i) = i := by change w.perm (w.perm.symm i) = i; simp
          rw [hp, Equiv.apply_symm_apply]; cases w.flip i <;> simp)
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl, map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  map_one' := LinearEquiv.ext fun μ => LinearMap.ext fun H => by
    rw [sp2kWtFun_ext_dual μ]; change sp2kWtFun _ (sp2kWeylCartanLin 1 H) = _; rw [sp2kWeylCartanLin_wtFun]
    exact congrArg (fun f => sp2kWtFun f H) (funext fun i => by
      change (if false then (-1 : ℂ) else 1) * μ (sp2kCartanH ((1 : Equiv.Perm (Fin k)).symm i)) = _; simp [Equiv.Perm.one_def])
  map_mul' a b := LinearEquiv.ext fun μ => LinearMap.ext fun H => by
    rw [sp2kWtFun_ext_dual μ]
    change sp2kWtFun _ (sp2kWeylCartanLin (a * b) H) = sp2kWtFun _ (sp2kWeylCartanLin b (sp2kWeylCartanLin a H))
    rw [sp2kWeylCartanLin_wtFun, sp2kWeylCartanLin_wtFun, sp2kWeylCartanLin_wtFun]
    exact congrArg (fun f => sp2kWtFun f H) (funext fun i => by
      change (if xor (a.flip i) (b.flip (a.perm.symm i)) then (-1 : ℂ) else 1) * _ =
        (if a.flip i then (-1 : ℂ) else 1) * ((if b.flip (a.perm.symm i) then (-1 : ℂ) else 1) * _)
      rw [show (a * b).perm.symm i = b.perm.symm (a.perm.symm i) from rfl]
      cases a.flip i <;> cases b.flip (a.perm.symm i) <;> simp)

private def sp2kWeylSwap {k : ℕ} (a b : Fin k) : WeylBC k := ⟨Equiv.swap a b, fun _ => false⟩
private def sp2kWeylFlip {k : ℕ} (a : Fin k) : WeylBC k := ⟨1, fun i => decide (i = a)⟩

private lemma sp2kWeylDualHom_swap {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    sp2kWeylDualHom k (sp2kWeylSwap a b) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))
        (weylGroup.ofIdx (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kRtDiff a b hab)).1 := by
  ext μ H; let c : Fin k → ℂ := fun i => μ (sp2kCartanH i); rw [sp2kWtFun_ext_dual μ]
  change sp2kWtFun c (sp2kWeylCartanLin (sp2kWeylSwap a b) H) =
    (sp2kWtFun c - sp2kWtFun c (IsKilling.coroot (sp2kRtDiff a b hab).1) • (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kRtDiff a b hab)) H
  rw [sp2kWeylCartanLin_wtFun, sp2k_coroot_diff hab, sp2k_root_diff_val, map_sub, sp2kWtFun_H, sp2kWtFun_H]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sp2kWtFun, LinearMap.coe_mk, AddHom.coe_mk,
    sp2kWeylSwap, Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_swap, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  have h1 : (∑ i : Fin k, c (Equiv.swap a b i) * H.1.val (Sum.inl i) (Sum.inl i)) - (∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)) =
      -((c a - c b) * (H.1.val (Sum.inl a) (Sum.inl a) - H.1.val (Sum.inl b) (Sum.inl b))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin k)))
      (fun i _ hi => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]),
      Finset.sum_pair hab, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  rw [← sub_eq_zero]; linear_combination h1

private lemma sp2kWeylDualHom_flip {k : ℕ} (a : Fin k) :
    sp2kWeylDualHom k (sp2kWeylFlip a) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))
        (weylGroup.ofIdx (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kRtSumPos a a)).1 := by
  ext μ H; let c : Fin k → ℂ := fun i => μ (sp2kCartanH i); rw [sp2kWtFun_ext_dual μ]
  change sp2kWtFun c (sp2kWeylCartanLin (sp2kWeylFlip a) H) =
    (sp2kWtFun c - sp2kWtFun c (IsKilling.coroot (sp2kRtSumPos a a).1) • (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kRtSumPos a a)) H
  rw [sp2kWeylCartanLin_wtFun, (sp2k_coroot_sum a a).1, if_pos rfl, sp2k_root_sumPos_val, sp2kWtFun_H]
  have hrhs : sp2kWtFun (Pi.single a 1 + Pi.single a 1) H = 2 * H.1.val (Sum.inl a) (Sum.inl a) := by
    simp [sp2kWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]; ring
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hrhs]
  change (∑ i : Fin k, (if (sp2kWeylFlip a).flip i = true then (-1 : ℂ) else 1) * c i * H.1.val (Sum.inl i) (Sum.inl i)) =
    (∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)) - c a * (2 * H.1.val (Sum.inl a) (Sum.inl a))
  have hsub : (∑ i : Fin k, (if (sp2kWeylFlip a).flip i = true then (-1 : ℂ) else 1) * c i * H.1.val (Sum.inl i) (Sum.inl i)) -
      (∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)) = -(2 * c a * H.1.val (Sum.inl a) (Sum.inl a)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a (fun i _ hi => by simp [sp2kWeylFlip, hi]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [sp2kWeylFlip]; ring
  rw [← sub_eq_zero]; linear_combination hsub

private lemma sp2kWeylDualHom_sumRefl {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    sp2kWeylDualHom k (sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))
        (weylGroup.ofIdx (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kRtSumPos a b)).1 := by
  ext μ H; let c : Fin k → ℂ := fun i => μ (sp2kCartanH i); rw [sp2kWtFun_ext_dual μ]
  change sp2kWtFun c (sp2kWeylCartanLin _ H) =
    (sp2kWtFun c - sp2kWtFun c (IsKilling.coroot (sp2kRtSumPos a b).1) • (IsKilling.rootSystem (sp2kCartanLie k)).root (sp2kRtSumPos a b)) H
  rw [sp2kWeylCartanLin_wtFun, (sp2k_coroot_sum a b).1, if_neg hab, sp2k_root_sumPos_val, map_add, sp2kWtFun_H, sp2kWtFun_H]
  have hrhs : sp2kWtFun (Pi.single a 1 + Pi.single b 1) H = H.1.val (Sum.inl a) (Sum.inl a) + H.1.val (Sum.inl b) (Sum.inl b) := by
    simp [sp2kWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hrhs]
  change (∑ i : Fin k, (if (sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)).flip i = true then (-1 : ℂ) else 1) *
        c ((sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)).perm.symm i) * H.1.val (Sum.inl i) (Sum.inl i)) =
      (∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)) - (c a + c b) * (H.1.val (Sum.inl a) (Sum.inl a) + H.1.val (Sum.inl b) (Sum.inl b))
  have hp : (sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)).perm = Equiv.swap a b := by change (1 : Equiv.Perm (Fin k)) * (1 * Equiv.swap a b) = _; simp
  have h1 : (∑ i : Fin k, (if (sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)).flip i then (-1 : ℂ) else 1) *
        c ((sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)).perm.symm i) * H.1.val (Sum.inl i) (Sum.inl i)) -
      (∑ i : Fin k, c i * H.1.val (Sum.inl i) (Sum.inl i)) =
      -((c a + c b) * (H.1.val (Sum.inl a) (Sum.inl a) + H.1.val (Sum.inl b) (Sum.inl b))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin k)))]
    · rw [Finset.sum_pair hab, hp]
      have hfa : (sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)).flip a = true := by change xor (decide (a = a)) (xor (decide (a = b)) false) = true; simp [hab]
      have hfb : (sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)).flip b = true := by change xor (decide (b = a)) (xor (decide (b = b)) false) = true; simp [hab.symm]
      rw [hfa, hfb, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]; simp; ring
    · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hfi : (sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b)).flip i = false := by change xor (decide (i = a)) (xor (decide (i = b)) false) = false; simp [hi.1, hi.2]
      rw [hp, hfi, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]; simp
  rw [← sub_eq_zero]; linear_combination h1

private lemma sp2kWeylDualHom_injective (k : ℕ) : Function.Injective (sp2kWeylDualHom k) := by
  rw [injective_iff_map_eq_one]; intro w hw
  let c : Fin k → ℂ := fun i => ((i.1 + 1 : ℕ) : ℂ)
  have heq (i : Fin k) : (if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i) = c i := by
    have h := LinearMap.congr_fun (congrArg (fun f => f (sp2kWtFun c)) hw) (sp2kCartanH i)
    change sp2kWtFun c (sp2kWeylCartanLin w (sp2kCartanH i)) = sp2kWtFun c (sp2kCartanH i) at h
    rw [sp2kWeylCartanLin_wtFun, sp2kWtFun_H, sp2kWtFun_H] at h; exact h
  have hflip : w.flip = fun _ => false := funext fun i => by
    cases hf : w.flip i; · rfl
    · exfalso; have h := heq i; rw [hf, if_pos rfl] at h; dsimp only [c] at h
      have h0 : ((w.perm.symm i).1 + 1 + (i.1 + 1) : ℕ) = 0 :=
        Nat.cast_injective (R := ℂ) (by rw [Nat.cast_add]; linear_combination -h)
      omega
  have hperm : w.perm = 1 := Equiv.Perm.ext fun i => by
    have h := heq (w.perm i); rw [hflip] at h; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_apply_apply, c] at h
    have hn : i.1 + 1 = (w.perm i).1 + 1 := Nat.cast_injective (R := ℂ) h
    exact Fin.ext (show (w.perm i).1 = i.1 by omega)
  exact WeylBC.ext hperm hflip

private lemma sp2kWeyl_mem_of_weylBC {k : ℕ} (w : WeylBC k) :
    ∃ g : (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k)) g.1 = sp2kWeylDualHom k w := by
  have hfl (s : Finset (Fin k)) : ∃ g : (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k)) g.1 = sp2kWeylDualHom k ⟨1, fun i => decide (i ∈ s)⟩ := by
    induction s using Finset.induction with
    | empty =>
      refine ⟨1, ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))).map_one).trans
        ((map_one (sp2kWeylDualHom k)).symm.trans (congrArg (sp2kWeylDualHom k) (WeylBC.ext rfl (funext fun _ => by simp [show (1 : WeylBC k).flip = fun _ => false from rfl]))))⟩
    | insert a s ha ih =>
      obtain ⟨g, hg⟩ := ih; refine ⟨weylGroup.ofIdx (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kRtSumPos a a) * g, ?_⟩
      have hmul : sp2kWeylFlip a * (⟨1, fun i => decide (i ∈ s)⟩ : WeylBC k) = ⟨1, fun i => decide (i ∈ insert a s)⟩ :=
        WeylBC.ext (one_mul _) (funext fun i => by change xor (decide (i = a)) (decide (i ∈ s)) = decide (i ∈ insert a s); by_cases hia : i = a <;> [ (subst hia; simp [ha]); simp [hia] ])
      exact ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))).map_mul _ g.1).trans
        ((congrArg₂ (· * ·) (sp2kWeylDualHom_flip a).symm hg).trans (((sp2kWeylDualHom k).map_mul _ _).symm.trans (congrArg (sp2kWeylDualHom k) hmul)))
  have hpm (σ : Equiv.Perm (Fin k)) : ∃ g : (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k)) g.1 = sp2kWeylDualHom k ⟨σ, fun _ => false⟩ := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact ⟨1, ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))).map_one).trans (map_one (sp2kWeylDualHom k)).symm⟩
    | swap_mul τ a b hab ih =>
      obtain ⟨g, hg⟩ := ih; refine ⟨weylGroup.ofIdx (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kRtDiff a b hab) * g, ?_⟩
      have hmul : sp2kWeylSwap a b * (⟨τ, fun _ => false⟩ : WeylBC k) = ⟨Equiv.swap a b * τ, fun _ => false⟩ := WeylBC.ext rfl (funext fun _ => rfl)
      exact ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))).map_mul _ g.1).trans
        ((congrArg₂ (· * ·) (sp2kWeylDualHom_swap hab).symm hg).trans (((sp2kWeylDualHom k).map_mul _ _).symm.trans (congrArg (sp2kWeylDualHom k) hmul)))
  obtain ⟨g₁, hg₁⟩ := hfl (Finset.univ.filter fun i => w.flip i = true); obtain ⟨g₂, hg₂⟩ := hpm w.perm
  have hf_eq : (⟨1, fun i => decide (i ∈ Finset.univ.filter fun i => w.flip i = true)⟩ : WeylBC k) = ⟨1, w.flip⟩ := WeylBC.ext rfl (funext fun i => by simp)
  have hw : (⟨1, w.flip⟩ : WeylBC k) * ⟨w.perm, fun _ => false⟩ = w := WeylBC.ext (one_mul _) (funext fun i => by change xor (w.flip i) false = w.flip i; simp)
  exact ⟨g₁ * g₂, ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))).map_mul g₁.1 g₂.1).trans
    ((congrArg₂ (· * ·) (hg₁.trans (congrArg (sp2kWeylDualHom k) hf_eq)) hg₂).trans (((sp2kWeylDualHom k).map_mul _ _).symm.trans (congrArg (sp2kWeylDualHom k) hw)))⟩

private lemma sp2kWeyl_weylBC_of_mem {k : ℕ} (g : (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup) :
    ∃ w : WeylBC k, sp2kWeylDualHom k w = RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k)) g.1 := by
  let R := IsKilling.rootSystem (sp2kCartanLie k)
  obtain ⟨e, he⟩ := g
  induction he using RootPairing.weylGroup.induction with
  | mem α =>
    have hneg_refl (r₁ r₂ : (sp2kCartanLie k).root) (hr : R.root r₂ = -R.root r₁) (hc : R.coroot r₂ = -R.coroot r₁) :
        RootPairing.Equiv.weightHom R (RootPairing.Equiv.reflection R r₂) = RootPairing.Equiv.weightHom R (RootPairing.Equiv.reflection R r₁) := by
      ext μ H; change (μ - μ (R.coroot r₂) • R.root r₂) H = (μ - μ (R.coroot r₁) • R.root r₁) H
      rw [hr, hc, map_neg, neg_smul, smul_neg, neg_neg]
    rcases sp2kRoot_cases α with ⟨a, b, hab, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · exact ⟨sp2kWeylSwap a b, sp2kWeylDualHom_swap hab⟩
    · by_cases hab : a = b; · subst hab; exact ⟨sp2kWeylFlip a, sp2kWeylDualHom_flip a⟩
      · exact ⟨sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b), sp2kWeylDualHom_sumRefl hab⟩
    · have hnegr := hneg_refl (sp2kRtSumPos a b) (sp2kRtSumNeg a b)
        (LinearMap.ext fun H => by rw [sp2k_root_sumNeg_val, LinearMap.neg_apply, sp2k_root_sumPos_val]; simp only [sp2kWtFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib])
        (by change IsKilling.coroot (sp2kRtSumNeg a b).1 = -IsKilling.coroot (sp2kRtSumPos a b).1; rw [(sp2k_coroot_sum a b).1, (sp2k_coroot_sum a b).2])
      by_cases hab : a = b; · subst hab; exact ⟨sp2kWeylFlip a, (sp2kWeylDualHom_flip a).trans hnegr.symm⟩
      · exact ⟨sp2kWeylFlip a * (sp2kWeylFlip b * sp2kWeylSwap a b), (sp2kWeylDualHom_sumRefl hab).trans hnegr.symm⟩
  | one => exact ⟨1, (map_one (sp2kWeylDualHom k)).trans (RootPairing.Equiv.weightHom R).map_one.symm⟩
  | mul e₁ e₂ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, h₁⟩ := ih₁; obtain ⟨w₂, h₂⟩ := ih₂
    exact ⟨w₁ * w₂, ((sp2kWeylDualHom k).map_mul w₁ w₂).trans ((congrArg₂ (· * ·) h₁ h₂).trans ((RootPairing.Equiv.weightHom R).map_mul e₁ e₂).symm)⟩

/-- Explicit all-rank group isomorphism `WeylBC k ≃* (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup`. -/
def sp2kWeylEquiv (k : ℕ) : WeylBC k ≃* (IsKilling.rootSystem (sp2kCartanLie k)).weylGroup where
  toFun w := (sp2kWeyl_mem_of_weylBC w).choose
  invFun g := (sp2kWeyl_weylBC_of_mem g).choose
  left_inv w := sp2kWeylDualHom_injective k ((sp2kWeyl_weylBC_of_mem _).choose_spec.trans (sp2kWeyl_mem_of_weylBC w).choose_spec)
  right_inv g := Subtype.ext (RootPairing.Equiv.weightHom_injective _ ((sp2kWeyl_mem_of_weylBC _).choose_spec.trans (sp2kWeyl_weylBC_of_mem g).choose_spec))
  map_mul' w₁ w₂ := Subtype.ext (RootPairing.Equiv.weightHom_injective _ <| by
    have h1 := (sp2kWeyl_mem_of_weylBC (w₁ * w₂)).choose_spec
    have h2 := (sp2kWeyl_mem_of_weylBC w₁).choose_spec; have h3 := (sp2kWeyl_mem_of_weylBC w₂).choose_spec
    exact h1.trans (((sp2kWeylDualHom k).map_mul w₁ w₂).trans ((congrArg₂ (· * ·) h2.symm h3.symm).trans
      ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (sp2kCartanLie k))).map_mul _ _).symm)))

lemma sp2kWeylEquiv_smul {k : ℕ} (w : WeylBC k) (m : Fin k → ℤ) :
    (sp2kWeylEquiv k w) • sp2kWtFun (fun i => (m i : ℂ)) =
      sp2kWtFun (fun i => (signedFreq k (w.perm.symm, w.flip) m i : ℂ)) := by
  have h1 : (sp2kWeylEquiv k w) • sp2kWtFun (fun i => (m i : ℂ)) = sp2kWeylDualHom k w (sp2kWtFun fun i => (m i : ℂ)) :=
    congrArg (fun f => f (sp2kWtFun fun i => (m i : ℂ))) (sp2kWeyl_mem_of_weylBC w).choose_spec
  rw [h1]; ext H; change sp2kWtFun _ (sp2kWeylCartanLin w H) = _; rw [sp2kWeylCartanLin_wtFun]
  exact congrArg (fun f => sp2kWtFun f H) (funext fun i => by cases hf : w.flip i <;> simp [signedFreq, hf])

private lemma sp2kWeylEquiv_sign_step {k : ℕ} (u v : WeylBC k) :
    weylSign (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWeylEquiv k (u * v)) =
      weylSign (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWeylEquiv k u) *
        weylSign (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWeylEquiv k v) :=
  (congrArg (weylSign (IsKilling.rootSystem (sp2kCartanLie k))) ((sp2kWeylEquiv k).map_mul u v)).trans (weylSign_mul _ _ _)

private lemma sp2kWeylEquiv_sign_flip {k : ℕ} (s : Finset (Fin k)) :
    weylSign (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWeylEquiv k ⟨1, fun i => decide (i ∈ s)⟩) =
      ∏ i : Fin k, if decide (i ∈ s) then (-1 : ℤ) else 1 := by
  let R := IsKilling.rootSystem (sp2kCartanLie k)
  induction s using Finset.induction with
  | empty =>
    have h1 : (⟨1, fun i => decide (i ∈ (∅ : Finset (Fin k)))⟩ : WeylBC k) = 1 := WeylBC.ext rfl (funext fun _ => by simp [show (1 : WeylBC k).flip = fun _ => false from rfl])
    exact ((congrArg (fun x => weylSign R (sp2kWeylEquiv k x)) h1).trans ((congrArg (weylSign R) (sp2kWeylEquiv k).map_one).trans (WeylCharacterRing.weylSign_one R))).trans (by simp)
  | insert a s ha ih =>
    have hmul : sp2kWeylFlip a * (⟨1, fun i => decide (i ∈ s)⟩ : WeylBC k) = ⟨1, fun i => decide (i ∈ insert a s)⟩ :=
      WeylBC.ext (one_mul _) (funext fun i => by change xor (decide (i = a)) (decide (i ∈ s)) = decide (i ∈ insert a s); by_cases hia : i = a <;> [ (subst hia; simp [ha]); simp [hia] ])
    have hflip_eq : sp2kWeylEquiv k (sp2kWeylFlip a) = weylGroup.ofIdx R (sp2kRtSumPos a a) :=
      Subtype.ext (RootPairing.Equiv.weightHom_injective R ((sp2kWeyl_mem_of_weylBC (sp2kWeylFlip a)).choose_spec.trans (sp2kWeylDualHom_flip a)))
    have hws : weylSign R (sp2kWeylEquiv k (sp2kWeylFlip a)) = -1 := (congrArg (weylSign R) hflip_eq).trans (weylSign_ofIdx R (sp2kRtSumPos a a))
    have h1 : weylSign R (sp2kWeylEquiv k ⟨1, fun i => decide (i ∈ insert a s)⟩) = (-1 : ℤ) * ∏ i : Fin k, if decide (i ∈ s) then (-1 : ℤ) else 1 :=
      ((congrArg (fun x => weylSign R (sp2kWeylEquiv k x)) hmul.symm).trans (sp2kWeylEquiv_sign_step _ _)).trans (congrArg₂ (· * ·) hws ih)
    rw [h1, ← Finset.mul_prod_erase Finset.univ (fun i => if decide (i ∈ insert a s) then (-1 : ℤ) else 1) (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ (fun i => if decide (i ∈ s) then (-1 : ℤ) else 1) (Finset.mem_univ a)]
    have hrest : ∏ i ∈ Finset.univ.erase a, (if decide (i ∈ insert a s) then (-1 : ℤ) else 1) = ∏ i ∈ Finset.univ.erase a, (if decide (i ∈ s) then (-1 : ℤ) else 1) :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]; simp [ha]

private lemma sp2kWeylEquiv_sign_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    weylSign (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWeylEquiv k ⟨σ, fun _ => false⟩) = (Equiv.Perm.sign σ : ℤ) := by
  let R := IsKilling.rootSystem (sp2kCartanLie k)
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ((congrArg (weylSign R) (sp2kWeylEquiv k).map_one).trans (WeylCharacterRing.weylSign_one R)).trans (by simp)
  | swap_mul τ a b hab ih =>
    have hmul : sp2kWeylSwap a b * (⟨τ, fun _ => false⟩ : WeylBC k) = ⟨Equiv.swap a b * τ, fun _ => false⟩ := WeylBC.ext rfl (funext fun _ => rfl)
    have hsw_eq : sp2kWeylEquiv k (sp2kWeylSwap a b) = weylGroup.ofIdx R (sp2kRtDiff a b hab) :=
      Subtype.ext (RootPairing.Equiv.weightHom_injective R ((sp2kWeyl_mem_of_weylBC (sp2kWeylSwap a b)).choose_spec.trans (sp2kWeylDualHom_swap hab)))
    have hws : weylSign R (sp2kWeylEquiv k (sp2kWeylSwap a b)) = -1 := (congrArg (weylSign R) hsw_eq).trans (weylSign_ofIdx R (sp2kRtDiff a b hab))
    have h1 : weylSign R (sp2kWeylEquiv k ⟨Equiv.swap a b * τ, fun _ => false⟩) = (-1 : ℤ) * (Equiv.Perm.sign τ : ℤ) :=
      ((congrArg (fun x => weylSign R (sp2kWeylEquiv k x)) hmul.symm).trans (sp2kWeylEquiv_sign_step _ _)).trans (congrArg₂ (· * ·) hws ih)
    rw [h1, Equiv.Perm.sign.map_mul, Equiv.Perm.sign_swap hab]; simp

lemma sp2kWeylEquiv_sign {k : ℕ} (w : WeylBC k) :
    weylSign (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWeylEquiv k w) = signedPermSign (w.perm.symm, w.flip) := by
  have hf_eq : (⟨1, w.flip⟩ : WeylBC k) = ⟨1, fun i => decide (i ∈ Finset.univ.filter fun i => w.flip i = true)⟩ := WeylBC.ext rfl (funext fun i => by simp)
  have hw : (⟨1, w.flip⟩ : WeylBC k) * ⟨w.perm, fun _ => false⟩ = w := WeylBC.ext (one_mul _) (funext fun i => by change xor (w.flip i) false = w.flip i; simp)
  have hsgn : Equiv.Perm.sign w.perm.symm = Equiv.Perm.sign w.perm := by
    change Equiv.Perm.sign w.perm⁻¹ = _; rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign w.perm) with h | h <;> simp [h]
  have hcomb := (congrArg (fun x => weylSign (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWeylEquiv k x)) hw.symm).trans (sp2kWeylEquiv_sign_step _ _)
  have h1 := (congrArg (fun x => weylSign (IsKilling.rootSystem (sp2kCartanLie k)) (sp2kWeylEquiv k x)) hf_eq).trans
    (sp2kWeylEquiv_sign_flip (Finset.univ.filter fun i => w.flip i = true))
  rw [hcomb.trans (congrArg₂ (· * ·) h1 (sp2kWeylEquiv_sign_perm w.perm)), signedPermSign, hsgn, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun i _ => by simp

end
end EverythingIsALie.Lie.Algebras