/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Algebras.SOOddComplexKilling
import EverythingIsALie.CompactLie.General.ClassicalGeneralWeyl
import EverythingIsALie.Lie.Representations.ComplexWeylCharacterTheorem

/-!
# All-Rank `so(2k + 1, ℂ)` Root System, `B_k` Simple Base, `ρ_k`, and `WeylBC k` Identification

Establishes uniformly for every `k ≥ 1`:
1. Complete classification of the roots and coroots of `IsKilling.rootSystem (soOddCartanLie k)`.
2. Positive simple base `soOddPosBase k hk = {ε_i - ε_{i+1} (i < k - 1), ε_{k - 1}}` and
   Weyl vector `soOdd_weylRho_eq : weylRho (soOddPosBase k hk) = soOddWtFun (fun i => (2 * soOddRhoWeight k i + 1) / 2)`.
3. Explicit group isomorphism `soOddWeylEquiv k : WeylBC k ≃* (IsKilling.rootSystem (soOddCartanLie k)).weylGroup`
   matching both the signed-permutation weight action on arbitrary `ℂ`-valued weights and `weylSign`.
-/

namespace EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.CompactLie

open scoped Matrix BigOperators
open LieAlgebra LieModule Module RootPairing
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Lie.WeylGroupWeightInvariance

noncomputable section

local instance soOddRoot_decEq (k : ℕ) : DecidableEq (soOddCartanLie k).root := Classical.decEq _
instance soOddCartanLie_isTriangularizable (k : ℕ) : LieModule.IsTriangularizable ℂ (soOddCartanLie k) (SOOddC k) := inferInstance

/-! ### 1. Roots, Coroots, and Complete Root Classification of `B_k` -/

private def soOddMkRoot {k : ℕ} (c : Fin k → ℂ) (X : SOOddC k) (hX : X ≠ 0)
    (hbr : ∀ H : soOddCartanLie k, ⁅(H : SOOddC k), X⁆ = soOddWtFun c H • X) (hne : ∃ i, c i ≠ 0) :
    (soOddCartanLie k).root :=
  ⟨⟨⇑(soOddWtFun c), fun hbot => hX (by have hm := soOdd_mem_rootSpace hbr; rw [rootSpace, hbot] at hm; simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; intro h0
      obtain ⟨i, hi⟩ := hne; have h := congrFun h0 (soOddCartanH i); simp at h; exact hi h⟩

/-- Roots `ε_i - ε_j` (`i ≠ j`), `±(ε_i + ε_j)` (`i < j`), and `±ε_i` of `so(2k + 1, ℂ)`. -/
def soOddRtDiff {k : ℕ} (i j : Fin k) (hij : i ≠ j) : (soOddCartanLie k).root :=
  soOddMkRoot (Pi.single i 1 - Pi.single j 1) (soOddE i j) (fun h0 => by have := congrArg (fun M : SOOddC k => M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j))) h0; simp [soOddE, Matrix.single] at this) (fun H => soOdd_cartan_bracket_E H i j) ⟨i, by simp [hij]⟩
def soOddRtSumPos {k : ℕ} (i j : Fin k) (hij : i < j) : (soOddCartanLie k).root :=
  soOddMkRoot (Pi.single i 1 + Pi.single j 1) (soOddB i j) (fun h0 => by have := congrArg (fun M : SOOddC k => M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j))) h0; simp [soOddB, Matrix.single, ne_of_lt hij] at this) (fun H => soOdd_cartan_bracket_B H i j) ⟨i, by simp [ne_of_lt hij]⟩
def soOddRtSumNeg {k : ℕ} (i j : Fin k) (hij : i < j) : (soOddCartanLie k).root :=
  soOddMkRoot (-(Pi.single i 1 + Pi.single j 1)) (soOddC i j) (fun h0 => by have := congrArg (fun M : SOOddC k => M.val (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j))) h0; simp [soOddC, Matrix.single, ne_of_lt hij] at this) (fun H => soOdd_cartan_bracket_C H i j) ⟨i, by simp [ne_of_lt hij]⟩
def soOddRtShortPos {k : ℕ} (i : Fin k) : (soOddCartanLie k).root :=
  soOddMkRoot (Pi.single i 1) (soOddP i) (fun h0 => by have := congrArg (fun M : SOOddC k => M.val (Sum.inl ()) (Sum.inr (Sum.inr i))) h0; simp [soOddP] at this) (fun H => soOdd_cartan_bracket_P H i) ⟨i, by simp⟩
def soOddRtShortNeg {k : ℕ} (i : Fin k) : (soOddCartanLie k).root :=
  soOddMkRoot (-(Pi.single i 1)) (soOddQ i) (fun h0 => by have := congrArg (fun M : SOOddC k => M.val (Sum.inl ()) (Sum.inr (Sum.inl i))) h0; simp [soOddQ] at this) (fun H => soOdd_cartan_bracket_Q H i) ⟨i, by simp⟩
private lemma soOdd_root_diff_val {k : ℕ} {i j : Fin k} (hij : i ≠ j) : (IsKilling.rootSystem (soOddCartanLie k)).root (soOddRtDiff i j hij) = soOddWtFun (Pi.single i 1 - Pi.single j 1) := LinearMap.ext fun _ => rfl
private lemma soOdd_root_sumPos_val {k : ℕ} {i j : Fin k} (hij : i < j) : (IsKilling.rootSystem (soOddCartanLie k)).root (soOddRtSumPos i j hij) = soOddWtFun (Pi.single i 1 + Pi.single j 1) := LinearMap.ext fun _ => rfl
private lemma soOdd_root_sumNeg_val {k : ℕ} {i j : Fin k} (hij : i < j) : (IsKilling.rootSystem (soOddCartanLie k)).root (soOddRtSumNeg i j hij) = soOddWtFun (-(Pi.single i 1 + Pi.single j 1)) := LinearMap.ext fun _ => rfl
private lemma soOdd_root_shortPos_val {k : ℕ} (i : Fin k) : (IsKilling.rootSystem (soOddCartanLie k)).root (soOddRtShortPos i) = soOddWtFun (Pi.single i 1) := LinearMap.ext fun _ => rfl
private lemma soOdd_root_shortNeg_val {k : ℕ} (i : Fin k) : (IsKilling.rootSystem (soOddCartanLie k)).root (soOddRtShortNeg i) = soOddWtFun (-(Pi.single i 1)) := LinearMap.ext fun _ => rfl

private lemma soOdd_coroot_pair {k : ℕ} {r₁ r₂ : (soOddCartanLie k).root} {h : soOddCartanLie k} {e f : SOOddC k}
    (he : e ∈ rootSpace (soOddCartanLie k) r₁.1) (hf : f ∈ rootSpace (soOddCartanLie k) r₂.1) (hr : (-(r₁.1 : soOddCartanLie k → ℂ)) = r₂.1)
    (hne : (h : SOOddC k) ≠ 0) (hef : ⁅e, f⁆ = (h : SOOddC k)) (hhe : ⁅(h : SOOddC k), e⁆ = (2 : ℕ) • e) (hhf : ⁅(h : SOOddC k), f⁆ = -((2 : ℕ) • f)) :
    IsKilling.coroot r₁.1 = h ∧ IsKilling.coroot r₂.1 = -h := by
  have ht1 : IsSl2Triple (h : SOOddC k) e f := ⟨hne, hef, hhe, hhf⟩
  have ht2 : IsSl2Triple (-(h : SOOddC k)) f e := ⟨by simpa using hne, by rw [← lie_skew, hef], by rw [neg_lie, hhf, neg_neg], by rw [neg_lie, hhe]⟩
  exact ⟨Subtype.ext (ht1.h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₁) he (hr ▸ hf)).symm, Subtype.ext (ht2.h_eq_coroot (LieSubalgebra.isNonZero_coe_root r₂) hf (by rw [← hr, neg_neg]; exact he)).symm⟩

private lemma soOdd_bracket_E_symm {k : ℕ} {i j : Fin k} (hij : i ≠ j) : ⁅soOddE i j, soOddE j i⁆ = (soOddCartanH i - soOddCartanH j : SOOddC k) := by
  apply Subtype.ext; ext (⟨⟩ | a | a) (⟨⟩ | b | b) <;> simp [Ring.lie_def, soOddE, soOddCartanH, soOddH, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.single]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;> by_cases hb' : b = j <;> simp_all [eq_comm]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;> by_cases hb' : b = j <;> simp_all [eq_comm]
private lemma soOdd_bracket_B_C {k : ℕ} {i j : Fin k} (hij : i < j) : ⁅soOddB i j, -soOddC i j⁆ = (soOddCartanH i + soOddCartanH j : SOOddC k) := by
  have hne : i ≠ j := ne_of_lt hij; rw [lie_neg]; apply Subtype.ext; ext (⟨⟩ | a | a) (⟨⟩ | b | b) <;>
    simp [Ring.lie_def, soOddB, soOddC, soOddCartanH, soOddH, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.single, mul_sub, Finset.sum_sub_distrib]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;> by_cases hb' : b = j <;> simp_all [eq_comm]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;> by_cases hb' : b = j <;> simp_all [eq_comm]
private lemma soOdd_bracket_P_Q {k : ℕ} (i : Fin k) : ⁅soOddP i, -soOddQ i⁆ = (((2 : ℂ) • soOddCartanH i : soOddCartanLie k) : SOOddC k) := by
  rw [lie_neg]; apply Subtype.ext; ext (⟨⟩ | a | a) (⟨⟩ | b | b) <;>
    simp [Ring.lie_def, soOddP, soOddQ, soOddCartanH, soOddH, Matrix.mul_apply, Fintype.sum_sum_type, Pi.single_apply, Matrix.single]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [eq_comm]
  · by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [eq_comm]

lemma soOdd_coroot_diff {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    IsKilling.coroot (soOddRtDiff i j hij).1 = soOddCartanH i - soOddCartanH j :=
  (soOdd_coroot_pair (r₁ := soOddRtDiff i j hij) (r₂ := soOddRtDiff j i hij.symm)
    (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_E H i j)
    (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_E H j i)
    (funext fun H => by change -(soOddWtFun (Pi.single i 1 - Pi.single j 1) H) = soOddWtFun (Pi.single j 1 - Pi.single i 1) H; simp [soOddWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply])
    (fun h0 => by have := congrArg (fun M : SOOddC k => M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) h0; simp [soOddCartanH, soOddH, Matrix.single, hij.symm] at this)
    (soOdd_bracket_E_symm hij)
    (by rw [soOdd_cartan_bracket_E, ← Nat.cast_smul_eq_nsmul ℂ, map_sub, soOddWtFun_H, soOddWtFun_H]; simp [hij, hij.symm]; norm_num)
    (by rw [soOdd_cartan_bracket_E, ← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul, map_sub, soOddWtFun_H, soOddWtFun_H]; simp [hij, hij.symm]; norm_num)).1

lemma soOdd_coroot_sum {k : ℕ} {i j : Fin k} (hij : i < j) :
    IsKilling.coroot (soOddRtSumPos i j hij).1 = soOddCartanH i + soOddCartanH j ∧
    IsKilling.coroot (soOddRtSumNeg i j hij).1 = -(soOddCartanH i + soOddCartanH j) :=
  soOdd_coroot_pair (r₁ := soOddRtSumPos i j hij) (r₂ := soOddRtSumNeg i j hij)
    (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_B H i j)
    (neg_mem (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_C H i j))
    (funext fun H => by change -(soOddWtFun (Pi.single i 1 + Pi.single j 1) H) = soOddWtFun (-(Pi.single i 1 + Pi.single j 1)) H; simp [soOddWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply])
    (fun h0 => by have := congrArg (fun M : SOOddC k => M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) h0; simp [soOddCartanH, soOddH, Matrix.single, ne_of_gt hij] at this)
    (soOdd_bracket_B_C hij)
    (by rw [soOdd_cartan_bracket_B, ← Nat.cast_smul_eq_nsmul ℂ, map_add, soOddWtFun_H, soOddWtFun_H]; simp [ne_of_lt hij, ne_of_gt hij]; norm_num)
    (by rw [lie_neg, soOdd_cartan_bracket_C, ← Nat.cast_smul_eq_nsmul ℂ, map_add, soOddWtFun_H, soOddWtFun_H]; simp [ne_of_lt hij, ne_of_gt hij]; norm_num)

lemma soOdd_coroot_short {k : ℕ} (i : Fin k) :
    IsKilling.coroot (soOddRtShortPos i).1 = (2 : ℂ) • soOddCartanH i ∧
    IsKilling.coroot (soOddRtShortNeg i).1 = -((2 : ℂ) • soOddCartanH i) :=
  soOdd_coroot_pair (r₁ := soOddRtShortPos i) (r₂ := soOddRtShortNeg i)
    (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_P H i)
    (neg_mem (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_Q H i))
    (funext fun H => by change -(soOddWtFun (Pi.single i 1) H) = soOddWtFun (-(Pi.single i 1)) H; simp [soOddWtFun, Pi.single_apply])
    (fun h0 => by have := congrArg (fun M : SOOddC k => M.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) h0; simp [soOddCartanH, soOddH, Matrix.single] at this)
    (soOdd_bracket_P_Q i)
    (by rw [soOdd_cartan_bracket_P, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, soOddWtFun_H]; simp)
    (by rw [lie_neg, soOdd_cartan_bracket_Q, ← Nat.cast_smul_eq_nsmul ℂ, map_smul, soOddWtFun_H]; simp)

lemma soOddRoot_cases {k : ℕ} (α : (soOddCartanLie k).root) :
    (∃ (i j : Fin k) (hij : i ≠ j), α = soOddRtDiff i j hij) ∨
    (∃ (i j : Fin k) (hij : i < j), α = soOddRtSumPos i j hij) ∨
    (∃ (i j : Fin k) (hij : i < j), α = soOddRtSumNeg i j hij) ∨
    (∃ i : Fin k, α = soOddRtShortPos i) ∨ (∃ i : Fin k, α = soOddRtShortNeg i) := by
  by_contra hnot; push Not at hnot; obtain ⟨hE, hB, hC, hP, hQ⟩ := hnot
  have hne (r : (soOddCartanLie k).root) (hr : α ≠ r) : (r.1 : soOddCartanLie k → ℂ) ≠ (α.1 : soOddCartanLie k → ℂ) :=
    fun heq => hr (Subtype.ext (by ext H; exact (congrFun heq H).symm))
  have h0ne : (0 : soOddCartanLie k → ℂ) ≠ (α.1 : soOddCartanLie k → ℂ) :=
    fun heq => LieSubalgebra.isNonZero_coe_root α (by ext H; exact (congrFun heq H).symm)
  set U := ⨆ (χ : soOddCartanLie k → ℂ) (_ : χ ≠ (α.1 : soOddCartanLie k → ℂ)), genWeightSpace (SOOddC k) χ
  have hHmem (i : Fin k) : soOddH i ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne
    ((mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : SOOddC k), soOddH i⁆ - (0 : ℂ) • soOddH i = 0; rw [zero_smul, sub_zero]
      exact congrArg Subtype.val (trivial_lie_zero (soOddCartanLie k) (soOddCartanLie k) H (soOddCartanH i))⟩))
  have htop : U = ⊤ := eq_top_iff.mpr fun X _ => by
    rw [soOdd_decomp X]
    refine U.add_mem (U.add_mem (U.add_mem (U.add_mem (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_)
      (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_)) (Submodule.sum_mem U.toSubmodule fun p _ => U.smul_mem _ ?_))
      (Submodule.sum_mem U.toSubmodule fun i _ => U.smul_mem _ ?_)) (Submodule.sum_mem U.toSubmodule fun i _ => U.smul_mem _ ?_)
    · by_cases hij : p.1 = p.2; · rw [hij]; exact hHmem p.2
      · exact LieSubmodule.mem_iSup_of_mem (soOddRtDiff p.1 p.2 hij).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hE p.1 p.2 hij)) (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_E H p.1 p.2))
    · exact LieSubmodule.mem_iSup_of_mem (soOddRtSumPos p.1.1 p.1.2 p.2).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hB p.1.1 p.1.2 p.2)) (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_B H p.1.1 p.1.2))
    · exact LieSubmodule.mem_iSup_of_mem (soOddRtSumNeg p.1.1 p.1.2 p.2).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hC p.1.1 p.1.2 p.2)) (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_C H p.1.1 p.1.2))
    · exact LieSubmodule.mem_iSup_of_mem (soOddRtShortPos i).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hP i)) (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_P H i))
    · exact LieSubmodule.mem_iSup_of_mem (soOddRtShortNeg i).1 (LieSubmodule.mem_iSup_of_mem (hne _ (hQ i)) (soOdd_mem_rootSpace fun H => soOdd_cartan_bracket_Q H i))
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ (soOddCartanLie k) (SOOddC k) (α.1 : soOddCartanLie k → ℂ)
  change Disjoint (genWeightSpace (SOOddC k) (α.1 : soOddCartanLie k → ℂ)) U at hdisj
  rw [htop, disjoint_top] at hdisj; exact α.1.2 hdisj

/-! ### 2. Positive Simple Base `B_k` and Weyl Vector `ρ_k` -/

/-- The `k` simple roots of `B_k`: `α_i = ε_i - ε_{i+1}` (`i < k - 1`) and `α_{k-1} = ε_{k-1}`. -/
def soOddSimpleRoot (k : ℕ) (i : Fin k) : (soOddCartanLie k).root :=
  if h : i.1 + 1 < k then soOddRtDiff i ⟨i.1 + 1, h⟩ (by intro heq; have := congrArg Fin.val heq; dsimp at this; omega) else soOddRtShortPos i
lemma soOddSimpleRoot_root_H {k : ℕ} (i j : Fin k) :
    (IsKilling.rootSystem (soOddCartanLie k)).root (soOddSimpleRoot k i) (soOddCartanH j) =
      if h : i.1 + 1 < k then (if j = i then 1 else 0) - (if j = ⟨i.1 + 1, h⟩ then 1 else 0) else if j = i then 1 else 0 := by
  by_cases h : i.1 + 1 < k
  · simp only [soOddSimpleRoot, dif_pos h, soOdd_root_diff_val, soOddWtFun_H, Pi.sub_apply, Pi.single_apply]
  · simp only [soOddSimpleRoot, dif_neg h, soOdd_root_shortPos_val, soOddWtFun_H, Pi.single_apply]
lemma soOddSimpleRoot_coroot {k : ℕ} (i : Fin k) :
    (IsKilling.rootSystem (soOddCartanLie k)).coroot (soOddSimpleRoot k i) =
      if h : i.1 + 1 < k then soOddCartanH i - soOddCartanH ⟨i.1 + 1, h⟩ else (2 : ℂ) • soOddCartanH i := by
  change IsKilling.coroot (soOddSimpleRoot k i).1 = _; by_cases h : i.1 + 1 < k
  · simp only [soOddSimpleRoot, dif_pos h]; exact soOdd_coroot_diff _
  · simp only [soOddSimpleRoot, dif_neg h]; exact (soOdd_coroot_short i).1

private lemma soOddPosBase_indep_root (k : ℕ) :
    LinearIndepOn ℂ (IsKilling.rootSystem (soOddCartanLie k)).root (Finset.univ.image (soOddSimpleRoot k) : Finset (soOddCartanLie k).root) := by
  rw [linearIndepOn_iff']; intro s c hs hsum r hr; obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp (hs hr)
  have hstep (i : Fin k) (his : soOddSimpleRoot k i ∈ s)
      (hprev : ∀ j : Fin k, j.1 + 1 = i.1 → soOddSimpleRoot k j ∈ s → c (soOddSimpleRoot k j) = 0) : c (soOddSimpleRoot k i) = 0 := by
    have hev : ∑ x ∈ s, c x * (IsKilling.rootSystem (soOddCartanLie k)).root x (soOddCartanH i) = 0 := by
      have h0 := LinearMap.congr_fun hsum (soOddCartanH i); simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] using h0
    rw [Finset.sum_eq_single (soOddSimpleRoot k i)] at hev
    · rw [soOddSimpleRoot_root_H] at hev; by_cases h : i.1 + 1 < k
      · rw [dif_pos h, if_pos rfl, if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; omega), sub_zero, mul_one] at hev; exact hev
      · rw [dif_neg h, if_pos rfl, mul_one] at hev; exact hev
    · intro x hx hxi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      have hji : j ≠ i := fun h => hxi (congrArg _ h)
      by_cases hjm : j.1 + 1 = i.1; · rw [hprev j hjm hx, zero_mul]
      · rw [soOddSimpleRoot_root_H]; by_cases h : j.1 + 1 < k
        · rw [dif_pos h, if_neg hji.symm, if_neg (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]; ring
        · rw [dif_neg h, if_neg hji.symm, mul_zero]
    · intro h; exact absurd his h
  have hall : ∀ n : ℕ, ∀ i : Fin k, i.1 = n → soOddSimpleRoot k i ∈ s → c (soOddSimpleRoot k i) = 0 := fun n => by
    induction n with | zero => intro i _ his; exact hstep i his fun j hj => by omega | succ m ih => intro i _ his; exact hstep i his fun j hj => ih j (by omega)
  exact hall i₀.1 i₀ rfl hr

private lemma soOddPosBase_indep_coroot (k : ℕ) :
    LinearIndepOn ℂ (IsKilling.rootSystem (soOddCartanLie k)).coroot (Finset.univ.image (soOddSimpleRoot k) : Finset (soOddCartanLie k).root) := by
  rw [linearIndepOn_iff']; intro s c hs hsum r hr; obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp (hs hr)
  have hstep (i : Fin k) (his : soOddSimpleRoot k i ∈ s)
      (hprev : ∀ j : Fin k, j.1 + 1 = i.1 → soOddSimpleRoot k j ∈ s → c (soOddSimpleRoot k j) = 0) : c (soOddSimpleRoot k i) = 0 := by
    have hev : ∑ x ∈ s, c x * soOddWtFun (Pi.single i 1) ((IsKilling.rootSystem (soOddCartanLie k)).coroot x) = 0 := by
      have h0 := congrArg (soOddWtFun (Pi.single i 1)) hsum; simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h0
    rw [Finset.sum_eq_single (soOddSimpleRoot k i)] at hev
    · rw [soOddSimpleRoot_coroot] at hev; split_ifs at hev with h
      · rw [map_sub, soOddWtFun_H, soOddWtFun_H, Pi.single_eq_same, Pi.single_eq_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)] at hev; simpa using hev
      · rw [map_smul, soOddWtFun_H, Pi.single_eq_same, smul_eq_mul, mul_one] at hev; exact (mul_eq_zero.mp hev).resolve_right two_ne_zero
    · intro x hx hxi; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      have hji : j ≠ i := fun h => hxi (congrArg _ h)
      by_cases hjm : j.1 + 1 = i.1; · rw [hprev j hjm hx, zero_mul]
      · rw [soOddSimpleRoot_coroot]; split_ifs with h
        · rw [map_sub, soOddWtFun_H, soOddWtFun_H, Pi.single_eq_of_ne hji, Pi.single_eq_of_ne (by intro e; have := congrArg Fin.val e; dsimp at this; omega)]; ring
        · rw [map_smul, soOddWtFun_H, Pi.single_eq_of_ne hji, smul_zero, mul_zero]
    · intro h; exact absurd his h
  have hall : ∀ n : ℕ, ∀ i : Fin k, i.1 = n → soOddSimpleRoot k i ∈ s → c (soOddSimpleRoot k i) = 0 := fun n => by
    induction n with | zero => intro i _ his; exact hstep i his fun j hj => by omega | succ m ih => intro i _ his; exact hstep i his fun j hj => ih j (by omega)
  exact hall i₀.1 i₀ rfl hr

private lemma soOddPosBase_root_mem {k : ℕ} (hk : 1 ≤ k) (α : (soOddCartanLie k).root) :
    (IsKilling.rootSystem (soOddCartanLie k)).root α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (soOddCartanLie k)).root '' ↑(Finset.univ.image (soOddSimpleRoot k))) ∨
    -(IsKilling.rootSystem (soOddCartanLie k)).root α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (soOddCartanLie k)).root '' ↑(Finset.univ.image (soOddSimpleRoot k))) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem (soOddCartanLie k)).root '' ↑(Finset.univ.image (soOddSimpleRoot k)))
  have hsimp (i : Fin k) : (IsKilling.rootSystem (soOddCartanLie k)).root (soOddSimpleRoot k i) ∈ S := AddSubmonoid.subset_closure ⟨soOddSimpleRoot k i, by simp, rfl⟩
  have hdiff_le : ∀ d : ℕ, ∀ i j : Fin k, i.1 + d = j.1 → soOddWtFun (Pi.single i 1 - Pi.single j 1) ∈ S := fun d => by
    induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega), sub_self]; convert S.zero_mem; ext H; simp [soOddWtFun]
    | succ d ih =>
      intro i j hij; let i' : Fin k := ⟨i.1 + 1, by omega⟩
      have hstep : soOddWtFun (Pi.single i 1 - Pi.single i' 1) ∈ S := by
        have hm := hsimp i; unfold soOddSimpleRoot at hm; rw [dif_pos (by omega : i.1 + 1 < k)] at hm; exact hm
      convert S.add_mem hstep (ih i' j (by dsimp [i']; omega)) using 1; ext H; simp [soOddWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  let iL : Fin k := ⟨k - 1, by omega⟩
  have hshL : soOddWtFun (Pi.single iL 1) ∈ S := by have hm := hsimp iL; unfold soOddSimpleRoot at hm; rw [dif_neg (by dsimp [iL]; omega)] at hm; exact hm
  have hsh (i : Fin k) : soOddWtFun (Pi.single i 1) ∈ S := by
    convert S.add_mem (hdiff_le (k - 1 - i.1) i iL (by dsimp [iL]; omega)) hshL using 1
    ext H; simp [soOddWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have hsum (i j : Fin k) : soOddWtFun (Pi.single i 1 + Pi.single j 1) ∈ S := by
    convert S.add_mem (hsh i) (hsh j) using 1; ext H; simp [soOddWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  rcases soOddRoot_cases α with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hdiff_le (j.1 - i.1) i j (by omega))
    · refine Or.inr ?_; convert hdiff_le (i.1 - j.1) j i (by omega) using 1
      ext H; rw [LinearMap.neg_apply, soOdd_root_diff_val]; simp [soOddWtFun, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  · exact Or.inl (hsum i j)
  · refine Or.inr ?_; convert hsum i j using 1
    ext H; rw [LinearMap.neg_apply, soOdd_root_sumNeg_val]; simp [soOddWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  · exact Or.inl (hsh i)
  · refine Or.inr ?_; convert hsh i using 1; ext H; rw [LinearMap.neg_apply, soOdd_root_shortNeg_val]; simp [soOddWtFun, Pi.single_apply]

private lemma soOdd_coroot_apply {k : ℕ} (α : (soOddCartanLie k).root) :
    (IsKilling.rootSystem (soOddCartanLie k)).coroot α = IsKilling.coroot α.1 := rfl

private lemma soOddPosBase_coroot_mem {k : ℕ} (hk : 1 ≤ k) (α : (soOddCartanLie k).root) :
    (IsKilling.rootSystem (soOddCartanLie k)).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (soOddCartanLie k)).coroot '' ↑(Finset.univ.image (soOddSimpleRoot k))) ∨
    -(IsKilling.rootSystem (soOddCartanLie k)).coroot α ∈ AddSubmonoid.closure ((IsKilling.rootSystem (soOddCartanLie k)).coroot '' ↑(Finset.univ.image (soOddSimpleRoot k))) := by
  let S := AddSubmonoid.closure ((IsKilling.rootSystem (soOddCartanLie k)).coroot '' ↑(Finset.univ.image (soOddSimpleRoot k)))
  have hsimp (i : Fin k) : (IsKilling.rootSystem (soOddCartanLie k)).coroot (soOddSimpleRoot k i) ∈ S := AddSubmonoid.subset_closure ⟨soOddSimpleRoot k i, by simp, rfl⟩
  have hdiff_le : ∀ d : ℕ, ∀ i j : Fin k, i.1 + d = j.1 → soOddCartanH i - soOddCartanH j ∈ S := fun d => by
    induction d with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega), sub_self]; exact S.zero_mem
    | succ d ih =>
      intro i j hij; let i' : Fin k := ⟨i.1 + 1, by omega⟩
      have hstep : soOddCartanH i - soOddCartanH i' ∈ S := by have hm := hsimp i; rw [soOddSimpleRoot_coroot, dif_pos (by omega : i.1 + 1 < k)] at hm; exact hm
      convert S.add_mem hstep (ih i' j (by dsimp [i']; omega)) using 1; abel
  let iL : Fin k := ⟨k - 1, by omega⟩
  have h2HL : (2 : ℂ) • soOddCartanH iL ∈ S := by have hm := hsimp iL; rw [soOddSimpleRoot_coroot, dif_neg (by dsimp [iL]; omega)] at hm; exact hm
  have h2eq (x : soOddCartanLie k) : (2 : ℂ) • x = x + x := by rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  have hsum_mem (i j : Fin k) : soOddCartanH i + soOddCartanH j ∈ S := by
    convert S.add_mem (S.add_mem (hdiff_le (k - 1 - i.1) i iL (by dsimp [iL]; omega)) (hdiff_le (k - 1 - j.1) j iL (by dsimp [iL]; omega))) h2HL using 1
    rw [h2eq]; abel
  have h2H (i : Fin k) : (2 : ℂ) • soOddCartanH i ∈ S := by rw [h2eq]; exact hsum_mem i i
  change (IsKilling.rootSystem (soOddCartanLie k)).coroot α ∈ S ∨ -(IsKilling.rootSystem (soOddCartanLie k)).coroot α ∈ S
  rw [soOdd_coroot_apply]
  rcases soOddRoot_cases α with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [soOdd_coroot_diff hij]; rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl (hdiff_le (j.1 - i.1) i j (by omega))
    · exact Or.inr (by convert hdiff_le (i.1 - j.1) j i (by omega) using 1; abel)
  · rw [(soOdd_coroot_sum hij).1]; exact Or.inl (hsum_mem i j)
  · rw [(soOdd_coroot_sum hij).2, neg_neg]; exact Or.inr (hsum_mem i j)
  · rw [(soOdd_coroot_short i).1]; exact Or.inl (h2H i)
  · rw [(soOdd_coroot_short i).2, neg_neg]; exact Or.inr (h2H i)

/-- Standard positive base `{ε_i - ε_{i+1}, ε_{k-1}}` of `IsKilling.rootSystem (soOddCartanLie k)`. -/
def soOddPosBase (k : ℕ) (hk : 1 ≤ k) : (IsKilling.rootSystem (soOddCartanLie k)).Base where
  support := Finset.univ.image (soOddSimpleRoot k); linearIndepOn_root := soOddPosBase_indep_root k
  linearIndepOn_coroot := soOddPosBase_indep_coroot k; root_mem_or_neg_mem := soOddPosBase_root_mem hk
  coroot_mem_or_neg_mem := soOddPosBase_coroot_mem hk
/-- Half-sum of positive roots of `so(2k + 1, ℂ)` is `ρ_k = ∑ i, ((2 * (k - 1 - i) + 1) / 2) ε_i`. -/
theorem soOdd_weylRho_eq (k : ℕ) (hk : 1 ≤ k) :
    weylRho (soOddPosBase k hk) = soOddWtFun (fun i : Fin k => ((2 * soOddRhoWeight k i + 1 : ℕ) : ℂ) / 2) := by
  refine (soOddPosBase k hk).flip.toWeightBasis.ext fun r => ?_; rw [RootPairing.Base.toWeightBasis_apply]
  have hr : r.1 ∈ (soOddPosBase k hk).support := by simpa [RootPairing.Base.flip_support] using r.2
  change (IsKilling.rootSystem (soOddCartanLie k)).toLinearMap (weylRho (soOddPosBase k hk)) ((IsKilling.rootSystem (soOddCartanLie k)).coroot r.1) = _
  rw [weylRho_pairing_simple (b := soOddPosBase k hk) hr]; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hr
  change (1 : ℂ) = soOddWtFun (fun j : Fin k => ((2 * soOddRhoWeight k j + 1 : ℕ) : ℂ) / 2) ((IsKilling.rootSystem (soOddCartanLie k)).coroot r.1)
  rw [← hi, soOddSimpleRoot_coroot]; split_ifs with h
  · rw [map_sub, soOddWtFun_H, soOddWtFun_H, show soOddRhoWeight k i = soOddRhoWeight k ⟨i.1 + 1, h⟩ + 1 by unfold soOddRhoWeight; dsimp; omega]; push_cast; ring
  · rw [map_smul, soOddWtFun_H, show soOddRhoWeight k i = 0 by unfold soOddRhoWeight; omega]; norm_num

/-! ### 3. All-Rank Weyl Group Identification `WeylBC k ≃* weylGroup` -/

private def soOddWeylCartanLin {k : ℕ} (w : WeylBC k) : soOddCartanLie k →ₗ[ℂ] soOddCartanLie k where
  toFun H := ∑ i : Fin k, ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inr (Sum.inl (w.perm i))) (Sum.inr (Sum.inl (w.perm i)))) • soOddCartanH i
  map_add' x y := by
    change ∑ i : Fin k, ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * (x.1.val (Sum.inr (Sum.inl (w.perm i))) (Sum.inr (Sum.inl (w.perm i))) + y.1.val (Sum.inr (Sum.inl (w.perm i))) (Sum.inr (Sum.inl (w.perm i))))) • soOddCartanH i = _
    simp [mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    change ∑ i : Fin k, ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * (c * x.1.val (Sum.inr (Sum.inl (w.perm i))) (Sum.inr (Sum.inl (w.perm i))))) • soOddCartanH i = _
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [smul_smul]; congr 1; ring

private lemma soOddWeylCartanLin_wtFun {k : ℕ} (w : WeylBC k) (c : Fin k → ℂ) (H : soOddCartanLie k) :
    soOddWtFun c (soOddWeylCartanLin w H) =
      soOddWtFun (fun i => (if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i)) H := by
  have hL : soOddWtFun c (soOddWeylCartanLin w H) =
      ∑ i : Fin k, ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inr (Sum.inl (w.perm i))) (Sum.inr (Sum.inl (w.perm i)))) * c i := by
    simp only [soOddWeylCartanLin, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, soOddWtFun_H, smul_eq_mul]
  rw [hL, show soOddWtFun (fun i => (if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i)) H =
      ∑ i : Fin k, ((if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i)) * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i)) from rfl]
  exact (Equiv.sum_comp w.perm.symm (fun i => (if w.flip (w.perm i) then (-1 : ℂ) else 1) * H.1.val (Sum.inr (Sum.inl (w.perm i))) (Sum.inr (Sum.inl (w.perm i))) * c i)).symm.trans
    (Finset.sum_congr rfl fun i _ => by simp only [Equiv.apply_symm_apply]; ring)

private def soOddWeylDualHom (k : ℕ) :
    WeylBC k →* (Module.Dual ℂ (soOddCartanLie k) ≃ₗ[ℂ] Module.Dual ℂ (soOddCartanLie k)) where
  toFun w :=
    { toFun := fun μ => μ.comp (soOddWeylCartanLin w), invFun := fun μ => μ.comp (soOddWeylCartanLin w⁻¹)
      left_inv := fun μ => LinearMap.ext fun H => by
        rw [soOddWtFun_ext_dual μ]; change soOddWtFun _ (soOddWeylCartanLin w (soOddWeylCartanLin w⁻¹ H)) = _
        rw [soOddWeylCartanLin_wtFun, soOddWeylCartanLin_wtFun]
        exact congrArg (fun f => soOddWtFun f H) (funext fun i => by
          change (if w.flip (w.perm i) then (-1 : ℂ) else 1) * ((if w.flip (w.perm i) then (-1 : ℂ) else 1) * μ (soOddCartanH (w.perm.symm (w⁻¹.perm.symm i)))) = _
          have hp : w.perm.symm (w⁻¹.perm.symm i) = i := by change w.perm.symm (w.perm i) = i; simp
          rw [hp]; cases w.flip (w.perm i) <;> simp)
      right_inv := fun μ => LinearMap.ext fun H => by
        rw [soOddWtFun_ext_dual μ]; change soOddWtFun _ (soOddWeylCartanLin w⁻¹ (soOddWeylCartanLin w H)) = _
        rw [soOddWeylCartanLin_wtFun, soOddWeylCartanLin_wtFun]
        exact congrArg (fun f => soOddWtFun f H) (funext fun i => by
          change (if w.flip i then (-1 : ℂ) else 1) * ((if w.flip (w.perm (w.perm.symm i)) then (-1 : ℂ) else 1) * μ (soOddCartanH (w⁻¹.perm.symm (w.perm.symm i)))) = _
          have hp : w⁻¹.perm.symm (w.perm.symm i) = i := by change w.perm (w.perm.symm i) = i; simp
          rw [hp, Equiv.apply_symm_apply]; cases w.flip i <;> simp)
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl, map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  map_one' := LinearEquiv.ext fun μ => LinearMap.ext fun H => by
    rw [soOddWtFun_ext_dual μ]; change soOddWtFun _ (soOddWeylCartanLin 1 H) = _; rw [soOddWeylCartanLin_wtFun]
    exact congrArg (fun f => soOddWtFun f H) (funext fun i => by
      change (if false then (-1 : ℂ) else 1) * μ (soOddCartanH ((1 : Equiv.Perm (Fin k)).symm i)) = _; simp [Equiv.Perm.one_def])
  map_mul' a b := LinearEquiv.ext fun μ => LinearMap.ext fun H => by
    rw [soOddWtFun_ext_dual μ]
    change soOddWtFun _ (soOddWeylCartanLin (a * b) H) = soOddWtFun _ (soOddWeylCartanLin b (soOddWeylCartanLin a H))
    rw [soOddWeylCartanLin_wtFun, soOddWeylCartanLin_wtFun, soOddWeylCartanLin_wtFun]
    exact congrArg (fun f => soOddWtFun f H) (funext fun i => by
      change (if xor (a.flip i) (b.flip (a.perm.symm i)) then (-1 : ℂ) else 1) * _ =
        (if a.flip i then (-1 : ℂ) else 1) * ((if b.flip (a.perm.symm i) then (-1 : ℂ) else 1) * _)
      rw [show (a * b).perm.symm i = b.perm.symm (a.perm.symm i) from rfl]
      cases a.flip i <;> cases b.flip (a.perm.symm i) <;> simp)

private def soOddWeylSwap {k : ℕ} (a b : Fin k) : WeylBC k := ⟨Equiv.swap a b, fun _ => false⟩
private def soOddWeylFlip {k : ℕ} (a : Fin k) : WeylBC k := ⟨1, fun i => decide (i = a)⟩

private lemma soOddWeylDualHom_swap {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    soOddWeylDualHom k (soOddWeylSwap a b) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k))
        (weylGroup.ofIdx (IsKilling.rootSystem (soOddCartanLie k)) (soOddRtDiff a b hab)).1 := by
  ext μ H; let c : Fin k → ℂ := fun i => μ (soOddCartanH i); rw [soOddWtFun_ext_dual μ]
  change soOddWtFun c (soOddWeylCartanLin (soOddWeylSwap a b) H) =
    (soOddWtFun c - soOddWtFun c (IsKilling.coroot (soOddRtDiff a b hab).1) • (IsKilling.rootSystem (soOddCartanLie k)).root (soOddRtDiff a b hab)) H
  rw [soOddWeylCartanLin_wtFun, soOdd_coroot_diff hab, soOdd_root_diff_val, map_sub, soOddWtFun_H, soOddWtFun_H]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, soOddWtFun, LinearMap.coe_mk, AddHom.coe_mk,
    soOddWeylSwap, Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_swap, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  have h1 : (∑ i : Fin k, c (Equiv.swap a b i) * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) -
      (∑ i : Fin k, c i * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) =
      -((c a - c b) * (H.1.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a)) - H.1.val (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inl b)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin k)))
      (fun i _ hi => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]),
      Finset.sum_pair hab, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  rw [← sub_eq_zero]; linear_combination h1

private lemma soOddWeylDualHom_flip {k : ℕ} (a : Fin k) :
    soOddWeylDualHom k (soOddWeylFlip a) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k))
        (weylGroup.ofIdx (IsKilling.rootSystem (soOddCartanLie k)) (soOddRtShortPos a)).1 := by
  ext μ H; let c : Fin k → ℂ := fun i => μ (soOddCartanH i); rw [soOddWtFun_ext_dual μ]
  change soOddWtFun c (soOddWeylCartanLin (soOddWeylFlip a) H) =
    (soOddWtFun c - soOddWtFun c (IsKilling.coroot (soOddRtShortPos a).1) • (IsKilling.rootSystem (soOddCartanLie k)).root (soOddRtShortPos a)) H
  rw [soOddWeylCartanLin_wtFun, (soOdd_coroot_short a).1, soOdd_root_shortPos_val, map_smul, soOddWtFun_H]
  have hrhs : soOddWtFun (Pi.single a 1) H = H.1.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a)) := by simp [soOddWtFun, Pi.single_apply]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hrhs]
  change (∑ i : Fin k, (if (soOddWeylFlip a).flip i = true then (-1 : ℂ) else 1) * c i * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) =
    (∑ i : Fin k, c i * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) - 2 * c a * H.1.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a))
  have hsub : (∑ i : Fin k, (if (soOddWeylFlip a).flip i = true then (-1 : ℂ) else 1) * c i * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) -
      (∑ i : Fin k, c i * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) = -(2 * c a * H.1.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single a (fun i _ hi => by simp [soOddWeylFlip, hi]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [soOddWeylFlip]; ring
  rw [← sub_eq_zero]; linear_combination hsub

private lemma soOddWeylDualHom_sumRefl {k : ℕ} {a b : Fin k} (hab : a < b) :
    soOddWeylDualHom k (soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k))
        (weylGroup.ofIdx (IsKilling.rootSystem (soOddCartanLie k)) (soOddRtSumPos a b hab)).1 := by
  have hne : a ≠ b := ne_of_lt hab
  ext μ H; let c : Fin k → ℂ := fun i => μ (soOddCartanH i); rw [soOddWtFun_ext_dual μ]
  change soOddWtFun c (soOddWeylCartanLin _ H) =
    (soOddWtFun c - soOddWtFun c (IsKilling.coroot (soOddRtSumPos a b hab).1) • (IsKilling.rootSystem (soOddCartanLie k)).root (soOddRtSumPos a b hab)) H
  rw [soOddWeylCartanLin_wtFun, (soOdd_coroot_sum hab).1, soOdd_root_sumPos_val, map_add, soOddWtFun_H, soOddWtFun_H]
  have hrhs : soOddWtFun (Pi.single a 1 + Pi.single b 1) H = H.1.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a)) + H.1.val (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inl b)) := by
    simp [soOddWtFun, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hrhs]
  change (∑ i : Fin k, (if (soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)).flip i = true then (-1 : ℂ) else 1) *
        c ((soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)).perm.symm i) * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) =
      (∑ i : Fin k, c i * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) - (c a + c b) * (H.1.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a)) + H.1.val (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inl b)))
  have hp : (soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)).perm = Equiv.swap a b := by change (1 : Equiv.Perm (Fin k)) * (1 * Equiv.swap a b) = _; simp
  have h1 : (∑ i : Fin k, (if (soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)).flip i then (-1 : ℂ) else 1) *
        c ((soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)).perm.symm i) * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) -
      (∑ i : Fin k, c i * H.1.val (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i))) =
      -((c a + c b) * (H.1.val (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a)) + H.1.val (Sum.inr (Sum.inl b)) (Sum.inr (Sum.inl b)))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin k)))]
    · rw [Finset.sum_pair hne, hp]
      have hfa : (soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)).flip a = true := by change xor (decide (a = a)) (xor (decide (a = b)) false) = true; simp [hne]
      have hfb : (soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)).flip b = true := by change xor (decide (b = a)) (xor (decide (b = b)) false) = true; simp [hne.symm]
      rw [hfa, hfb, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]; simp; ring
    · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have hfi : (soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b)).flip i = false := by change xor (decide (i = a)) (xor (decide (i = b)) false) = false; simp [hi.1, hi.2]
      rw [hp, hfi, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]; simp
  rw [← sub_eq_zero]; linear_combination h1

private lemma soOddWeylDualHom_injective (k : ℕ) : Function.Injective (soOddWeylDualHom k) := by
  rw [injective_iff_map_eq_one]; intro w hw
  let c : Fin k → ℂ := fun i => ((i.1 + 1 : ℕ) : ℂ)
  have heq (i : Fin k) : (if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i) = c i := by
    have h := LinearMap.congr_fun (congrArg (fun f => f (soOddWtFun c)) hw) (soOddCartanH i)
    change soOddWtFun c (soOddWeylCartanLin w (soOddCartanH i)) = soOddWtFun c (soOddCartanH i) at h
    rw [soOddWeylCartanLin_wtFun, soOddWtFun_H, soOddWtFun_H] at h; exact h
  have hflip : w.flip = fun _ => false := funext fun i => by
    cases hf : w.flip i; · rfl
    · exfalso; have h := heq i; rw [hf, if_pos rfl] at h; dsimp only [c] at h
      have h0 : ((w.perm.symm i).1 + 1 + (i.1 + 1) : ℕ) = 0 := Nat.cast_injective (R := ℂ) (by rw [Nat.cast_add]; linear_combination -h)
      omega
  have hperm : w.perm = 1 := Equiv.Perm.ext fun i => by
    have h := heq (w.perm i); rw [hflip] at h; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Equiv.symm_apply_apply, c] at h
    exact Fin.ext (show (w.perm i).1 = i.1 by have := Nat.cast_injective (R := ℂ) h; omega)
  exact WeylBC.ext hperm hflip

private lemma soOddWeyl_mem_flip {k : ℕ} (s : Finset (Fin k)) :
    ∃ g : (IsKilling.rootSystem (soOddCartanLie k)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k)) g.1 = soOddWeylDualHom k ⟨1, fun i => decide (i ∈ s)⟩ := by
  let R := IsKilling.rootSystem (soOddCartanLie k)
  induction s using Finset.induction with
  | empty => exact ⟨1, (RootPairing.Equiv.weightHom R).map_one.trans ((map_one (soOddWeylDualHom k)).symm.trans (congrArg (soOddWeylDualHom k) (WeylBC.ext rfl (funext fun _ => by simp [show (1 : WeylBC k).flip = fun _ => false from rfl]))))⟩
  | insert a s ha ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨weylGroup.ofIdx R (soOddRtShortPos a) * g, ?_⟩
    have hmul : soOddWeylFlip a * (⟨1, fun i => decide (i ∈ s)⟩ : WeylBC k) = ⟨1, fun i => decide (i ∈ insert a s)⟩ :=
      WeylBC.ext (one_mul _) (funext fun i => by change xor (decide (i = a)) (decide (i ∈ s)) = decide (i ∈ insert a s); by_cases hia : i = a <;> [ (subst hia; simp [ha]); simp [hia] ])
    exact ((RootPairing.Equiv.weightHom R).map_mul (weylGroup.ofIdx R (soOddRtShortPos a)).1 g.1).trans
      ((congrArg₂ (· * ·) (soOddWeylDualHom_flip a).symm hg).trans (((soOddWeylDualHom k).map_mul _ _).symm.trans (congrArg (soOddWeylDualHom k) hmul)))

private lemma soOddWeyl_mem_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    ∃ g : (IsKilling.rootSystem (soOddCartanLie k)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k)) g.1 = soOddWeylDualHom k ⟨σ, fun _ => false⟩ := by
  let R := IsKilling.rootSystem (soOddCartanLie k)
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, (RootPairing.Equiv.weightHom R).map_one.trans (map_one (soOddWeylDualHom k)).symm⟩
  | swap_mul τ a b hab ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨weylGroup.ofIdx R (soOddRtDiff a b hab) * g, ?_⟩
    have hmul : soOddWeylSwap a b * (⟨τ, fun _ => false⟩ : WeylBC k) = ⟨Equiv.swap a b * τ, fun _ => false⟩ := WeylBC.ext rfl (funext fun _ => rfl)
    exact ((RootPairing.Equiv.weightHom R).map_mul (weylGroup.ofIdx R (soOddRtDiff a b hab)).1 g.1).trans
      ((congrArg₂ (· * ·) (soOddWeylDualHom_swap hab).symm hg).trans (((soOddWeylDualHom k).map_mul _ _).symm.trans (congrArg (soOddWeylDualHom k) hmul)))

private lemma soOddWeyl_mem_of_flip {k : ℕ} (f : Fin k → Bool) :
    ∃ g : (IsKilling.rootSystem (soOddCartanLie k)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k)) g.1 = soOddWeylDualHom k ⟨1, f⟩ :=
  (soOddWeyl_mem_flip (Finset.univ.filter fun i => f i = true)).elim fun g hg =>
    ⟨g, hg.trans (congrArg (soOddWeylDualHom k) (WeylBC.ext rfl (funext fun i => by simp)))⟩
private lemma soOddWeyl_mem_of_weylBC {k : ℕ} (w : WeylBC k) :
    ∃ g : (IsKilling.rootSystem (soOddCartanLie k)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k)) g.1 = soOddWeylDualHom k w :=
  (soOddWeyl_mem_of_flip w.flip).elim fun g₁ hg₁ => (soOddWeyl_mem_perm w.perm).elim fun g₂ hg₂ =>
    ⟨g₁ * g₂, ((RootPairing.Equiv.weightHom _).map_mul g₁.1 g₂.1).trans
      ((congrArg₂ (· * ·) hg₁ hg₂).trans (((soOddWeylDualHom k).map_mul _ _).symm.trans
        (congrArg (soOddWeylDualHom k) (WeylBC.ext (one_mul _) (funext fun i => by change xor (w.flip i) false = w.flip i; simp)))))⟩

private lemma soOddWeyl_neg_refl {k : ℕ} (r₁ r₂ : (soOddCartanLie k).root)
    (hr : (IsKilling.rootSystem (soOddCartanLie k)).root r₂ = -(IsKilling.rootSystem (soOddCartanLie k)).root r₁)
    (hc : IsKilling.coroot r₂.1 = -IsKilling.coroot r₁.1) :
    RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k)) (RootPairing.Equiv.reflection (IsKilling.rootSystem (soOddCartanLie k)) r₂) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k)) (RootPairing.Equiv.reflection (IsKilling.rootSystem (soOddCartanLie k)) r₁) := by
  ext μ H; change (μ - μ (IsKilling.coroot r₂.1) • (IsKilling.rootSystem (soOddCartanLie k)).root r₂) H = (μ - μ (IsKilling.coroot r₁.1) • (IsKilling.rootSystem (soOddCartanLie k)).root r₁) H
  rw [hr, hc, map_neg, neg_smul, smul_neg, neg_neg]
private lemma soOddWeyl_refl_mem {k : ℕ} (α : (soOddCartanLie k).root) :
    ∃ w : WeylBC k, soOddWeylDualHom k w = RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k)) (RootPairing.Equiv.reflection (IsKilling.rootSystem (soOddCartanLie k)) α) := by
  rcases soOddRoot_cases α with ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨soOddWeylSwap a b, soOddWeylDualHom_swap hab⟩
  · exact ⟨soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b), soOddWeylDualHom_sumRefl hab⟩
  · have hnegr := soOddWeyl_neg_refl (soOddRtSumPos a b hab) (soOddRtSumNeg a b hab)
      (LinearMap.ext fun H => by rw [soOdd_root_sumNeg_val, LinearMap.neg_apply, soOdd_root_sumPos_val]; simp only [soOddWtFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib])
      (by rw [(soOdd_coroot_sum hab).1, (soOdd_coroot_sum hab).2])
    exact ⟨soOddWeylFlip a * (soOddWeylFlip b * soOddWeylSwap a b), (soOddWeylDualHom_sumRefl hab).trans hnegr.symm⟩
  · exact ⟨soOddWeylFlip a, soOddWeylDualHom_flip a⟩
  · have hnegr := soOddWeyl_neg_refl (soOddRtShortPos a) (soOddRtShortNeg a)
      (LinearMap.ext fun H => by rw [soOdd_root_shortNeg_val, LinearMap.neg_apply, soOdd_root_shortPos_val]; simp only [soOddWtFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib])
      (by rw [(soOdd_coroot_short a).1, (soOdd_coroot_short a).2])
    exact ⟨soOddWeylFlip a, (soOddWeylDualHom_flip a).trans hnegr.symm⟩

private lemma soOddWeyl_weylBC_of_mem {k : ℕ} (g : (IsKilling.rootSystem (soOddCartanLie k)).weylGroup) :
    ∃ w : WeylBC k, soOddWeylDualHom k w = RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k)) g.1 := by
  let R := IsKilling.rootSystem (soOddCartanLie k); obtain ⟨e, he⟩ := g
  induction he using RootPairing.weylGroup.induction with
  | mem α => exact soOddWeyl_refl_mem α
  | one => exact ⟨1, (map_one (soOddWeylDualHom k)).trans (RootPairing.Equiv.weightHom R).map_one.symm⟩
  | mul e₁ e₂ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, h₁⟩ := ih₁; obtain ⟨w₂, h₂⟩ := ih₂
    exact ⟨w₁ * w₂, ((soOddWeylDualHom k).map_mul w₁ w₂).trans ((congrArg₂ (· * ·) h₁ h₂).trans ((RootPairing.Equiv.weightHom R).map_mul e₁ e₂).symm)⟩
/-- Explicit all-rank group isomorphism `WeylBC k ≃* (IsKilling.rootSystem (soOddCartanLie k)).weylGroup`. -/
def soOddWeylEquiv (k : ℕ) : WeylBC k ≃* (IsKilling.rootSystem (soOddCartanLie k)).weylGroup where
  toFun w := (soOddWeyl_mem_of_weylBC w).choose; invFun g := (soOddWeyl_weylBC_of_mem g).choose
  left_inv w := soOddWeylDualHom_injective k ((soOddWeyl_weylBC_of_mem _).choose_spec.trans (soOddWeyl_mem_of_weylBC w).choose_spec)
  right_inv g := Subtype.ext (RootPairing.Equiv.weightHom_injective _ ((soOddWeyl_mem_of_weylBC _).choose_spec.trans (soOddWeyl_weylBC_of_mem g).choose_spec))
  map_mul' w₁ w₂ := Subtype.ext (RootPairing.Equiv.weightHom_injective _ <| by
    have h1 := (soOddWeyl_mem_of_weylBC (w₁ * w₂)).choose_spec
    have h2 := (soOddWeyl_mem_of_weylBC w₁).choose_spec; have h3 := (soOddWeyl_mem_of_weylBC w₂).choose_spec
    exact h1.trans (((soOddWeylDualHom k).map_mul w₁ w₂).trans ((congrArg₂ (· * ·) h2.symm h3.symm).trans
      ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (soOddCartanLie k))).map_mul _ _).symm)))
lemma soOddWeylEquiv_smul {k : ℕ} (w : WeylBC k) (c : Fin k → ℂ) :
    (soOddWeylEquiv k w) • soOddWtFun c = soOddWtFun (fun i => (if w.flip i then (-1 : ℂ) else 1) * c (w.perm.symm i)) := by
  have h1 : (soOddWeylEquiv k w) • soOddWtFun c = soOddWeylDualHom k w (soOddWtFun c) :=
    congrArg (fun f => f (soOddWtFun c)) (soOddWeyl_mem_of_weylBC w).choose_spec
  rw [h1]; ext H; change soOddWtFun c (soOddWeylCartanLin w H) = _; rw [soOddWeylCartanLin_wtFun]

private lemma soOddWeylEquiv_sign_flip {k : ℕ} (s : Finset (Fin k)) :
    weylSign (IsKilling.rootSystem (soOddCartanLie k)) (soOddWeylEquiv k ⟨1, fun i => decide (i ∈ s)⟩) =
      ∏ i : Fin k, if decide (i ∈ s) then (-1 : ℤ) else 1 := by
  let R := IsKilling.rootSystem (soOddCartanLie k)
  induction s using Finset.induction with
  | empty =>
    have h1 : (⟨1, fun i => decide (i ∈ (∅ : Finset (Fin k)))⟩ : WeylBC k) = 1 := WeylBC.ext rfl (funext fun _ => by simp [show (1 : WeylBC k).flip = fun _ => false from rfl])
    rw [h1, map_one, WeylCharacterRing.weylSign_one]; simp
  | insert a s ha ih =>
    have hmul : soOddWeylFlip a * (⟨1, fun i => decide (i ∈ s)⟩ : WeylBC k) = ⟨1, fun i => decide (i ∈ insert a s)⟩ :=
      WeylBC.ext (one_mul _) (funext fun i => by change xor (decide (i = a)) (decide (i ∈ s)) = decide (i ∈ insert a s); by_cases hia : i = a <;> [ (subst hia; simp [ha]); simp [hia] ])
    have hflip_eq : soOddWeylEquiv k (soOddWeylFlip a) = weylGroup.ofIdx R (soOddRtShortPos a) :=
      Subtype.ext (RootPairing.Equiv.weightHom_injective R ((soOddWeyl_mem_of_weylBC (soOddWeylFlip a)).choose_spec.trans (soOddWeylDualHom_flip a)))
    have hws : weylSign R (soOddWeylEquiv k (soOddWeylFlip a)) = -1 := (congrArg (weylSign R) hflip_eq).trans (weylSign_ofIdx R (soOddRtShortPos a))
    have h1 : weylSign R (soOddWeylEquiv k ⟨1, fun i => decide (i ∈ insert a s)⟩) = (-1 : ℤ) * ∏ i : Fin k, if decide (i ∈ s) then (-1 : ℤ) else 1 :=
      ((congrArg (fun x => weylSign R (soOddWeylEquiv k x)) hmul.symm).trans ((congrArg (weylSign R) ((soOddWeylEquiv k).map_mul _ _)).trans (weylSign_mul R _ _))).trans (congrArg₂ (· * ·) hws ih)
    rw [h1, ← Finset.mul_prod_erase Finset.univ (fun i => if decide (i ∈ insert a s) then (-1 : ℤ) else 1) (Finset.mem_univ a),
      ← Finset.mul_prod_erase Finset.univ (fun i => if decide (i ∈ s) then (-1 : ℤ) else 1) (Finset.mem_univ a)]
    have hrest : ∏ i ∈ Finset.univ.erase a, (if decide (i ∈ insert a s) then (-1 : ℤ) else 1) = ∏ i ∈ Finset.univ.erase a, (if decide (i ∈ s) then (-1 : ℤ) else 1) :=
      Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hrest]; simp [ha]

private lemma soOddWeylEquiv_sign_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    weylSign (IsKilling.rootSystem (soOddCartanLie k)) (soOddWeylEquiv k ⟨σ, fun _ => false⟩) = (Equiv.Perm.sign σ : ℤ) := by
  let R := IsKilling.rootSystem (soOddCartanLie k)
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : (⟨1, fun _ => false⟩ : WeylBC k) = 1 := rfl
    rw [h1, map_one, WeylCharacterRing.weylSign_one, map_one]; rfl
  | swap_mul τ a b hab ih =>
    have hmul : soOddWeylSwap a b * (⟨τ, fun _ => false⟩ : WeylBC k) = ⟨Equiv.swap a b * τ, fun _ => false⟩ := WeylBC.ext rfl (funext fun _ => rfl)
    have hsw_eq : soOddWeylEquiv k (soOddWeylSwap a b) = weylGroup.ofIdx R (soOddRtDiff a b hab) :=
      Subtype.ext (RootPairing.Equiv.weightHom_injective R ((soOddWeyl_mem_of_weylBC (soOddWeylSwap a b)).choose_spec.trans (soOddWeylDualHom_swap hab)))
    have hws : weylSign R (soOddWeylEquiv k (soOddWeylSwap a b)) = -1 := (congrArg (weylSign R) hsw_eq).trans (weylSign_ofIdx R (soOddRtDiff a b hab))
    have h1 : weylSign R (soOddWeylEquiv k ⟨Equiv.swap a b * τ, fun _ => false⟩) = (-1 : ℤ) * (Equiv.Perm.sign τ : ℤ) :=
      ((congrArg (fun x => weylSign R (soOddWeylEquiv k x)) hmul.symm).trans ((congrArg (weylSign R) ((soOddWeylEquiv k).map_mul _ _)).trans (weylSign_mul R _ _))).trans (congrArg₂ (· * ·) hws ih)
    rw [h1, Equiv.Perm.sign.map_mul, Equiv.Perm.sign_swap hab]; simp

lemma soOddWeylEquiv_sign {k : ℕ} (w : WeylBC k) :
    weylSign (IsKilling.rootSystem (soOddCartanLie k)) (soOddWeylEquiv k w) = signedPermSign (w.perm.symm, w.flip) := by
  have hf_eq : (⟨1, w.flip⟩ : WeylBC k) = ⟨1, fun i => decide (i ∈ Finset.univ.filter fun i => w.flip i = true)⟩ := WeylBC.ext rfl (funext fun i => by simp)
  have hw : (⟨1, w.flip⟩ : WeylBC k) * ⟨w.perm, fun _ => false⟩ = w := WeylBC.ext (one_mul _) (funext fun i => by change xor (w.flip i) false = w.flip i; simp)
  have hsgn : Equiv.Perm.sign w.perm.symm = Equiv.Perm.sign w.perm := by
    change Equiv.Perm.sign w.perm⁻¹ = _; rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign w.perm) with h | h <;> simp [h]
  have h1 : weylSign (IsKilling.rootSystem (soOddCartanLie k)) (soOddWeylEquiv k ⟨1, w.flip⟩) = ∏ i : Fin k, if w.flip i then (-1 : ℤ) else 1 :=
    ((congrArg (fun x => weylSign (IsKilling.rootSystem (soOddCartanLie k)) (soOddWeylEquiv k x)) hf_eq).trans
      (soOddWeylEquiv_sign_flip _)).trans (Finset.prod_congr rfl fun i _ => by simp)
  have h2 := soOddWeylEquiv_sign_perm w.perm
  have hcomb : weylSign (IsKilling.rootSystem (soOddCartanLie k)) (soOddWeylEquiv k w) =
      weylSign (IsKilling.rootSystem (soOddCartanLie k)) (soOddWeylEquiv k ⟨1, w.flip⟩) *
      weylSign (IsKilling.rootSystem (soOddCartanLie k)) (soOddWeylEquiv k ⟨w.perm, fun _ => false⟩) :=
    (congrArg (fun x => weylSign _ (soOddWeylEquiv k x)) hw.symm).trans ((congrArg (weylSign _) ((soOddWeylEquiv k).map_mul _ _)).trans (weylSign_mul _ _ _))
  exact hcomb.trans ((congrArg₂ (· * ·) h1 h2).trans (by rw [signedPermSign, hsgn, mul_comm]))

end
end EverythingIsALie.Lie.Algebras