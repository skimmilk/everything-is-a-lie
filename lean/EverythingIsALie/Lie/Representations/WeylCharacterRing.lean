/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
import EverythingIsALie.Lie.Representations.WeylDimensionFormula

/-!
# Formal Character Ring, Dominant Chamber Fundamental Domain, and Conditional Weyl Character Reduction

Formal-character engine on `AddMonoidAlgebra ℤ M` for any finite reduced crystallographic
`RootPairing ι K M N` over an ordered field `K` with a base `b : P.Base`: Weyl action,
invariants, alternating basis theorem (`isWeylAlternating_eq_sum_weylAlt`), all-rank Weyl
denominator identity (`weylDenom_eq_weylAlt_weylRho`), strict norm maximality, the conditional
reduction from the Casimir norm condition, Weyl invariance, and highest-weight cone hypotheses to
the Weyl character identity (`weyl_character_formula_abstract`,
`weyl_character_formula_of_invariantForm`), and a rank-1 (`A₁`) check.

For actual finite-dimensional irreducible modules of split `[LieAlgebra.IsKilling K L]` Lie
algebras, `FreudenthalMultiplicity.lean` discharges these hypotheses via Freudenthal's
multiplicity formula and proves the unconditional Weyl character formula.
-/

namespace EverythingIsALie.Lie.WeylCharacterRing
open Function Set RootPairing EverythingIsALie.Lie.WeylDimension

/-! ### 1. Weyl group action, invariants, and alternating elements -/
section WeylAction
variable {ι K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)

/-- Ring-homomorphism action of a Weyl group element on the formal character ring. -/
noncomputable def weylAction (w : P.weylGroup) : AddMonoidAlgebra ℤ M →+* AddMonoidAlgebra ℤ M :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (DistribSMul.toAddMonoidHom M w)
private lemma weylAction_eq_mapDomainRingEquiv (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) :
    weylAction P w f = AddMonoidAlgebra.mapDomainRingEquiv ℤ (DistribMulAction.toAddEquiv M w) f := rfl
@[simp] lemma weylAction_one (f : AddMonoidAlgebra ℤ M) : weylAction P 1 f = f := by ext μ; simp [weylAction_eq_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
lemma weylAction_mul (w₁ w₂ : P.weylGroup) (f : AddMonoidAlgebra ℤ M) : weylAction P (w₁ * w₂) f = weylAction P w₁ (weylAction P w₂ f) := by ext μ; simp [weylAction_eq_mapDomainRingEquiv, Finsupp.equivMapDomain_apply, mul_smul]
@[simp] lemma weylAction_single (w : P.weylGroup) (μ : M) (r : ℤ) : weylAction P w (AddMonoidAlgebra.single μ r) = AddMonoidAlgebra.single (w • μ) r := by simp [weylAction_eq_mapDomainRingEquiv]
@[simp] lemma weylAction_coeff (w : P.weylGroup) (f : AddMonoidAlgebra ℤ M) (μ : M) : (weylAction P w f).coeff μ = f.coeff (w⁻¹ • μ) := by simp [weylAction_eq_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
lemma coeff_single_mul_apply (a : M) (r : ℤ) (f : AddMonoidAlgebra ℤ M) (m : M) :
    (AddMonoidAlgebra.single a r * f).coeff m = r * f.coeff (m - a) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single b s =>
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : a + b = m ↔ b = m - a := ⟨eq_sub_of_add_eq', fun h => by rw [h, add_sub_cancel]⟩
    split_ifs <;> simp_all

/-- A formal character is Weyl-invariant if fixed by every element of the Weyl group. -/
def IsWeylInvariant (f : AddMonoidAlgebra ℤ M) : Prop := ∀ w : P.weylGroup, weylAction P w f = f
/-- A formal character is Weyl-alternating if `w` acts by multiplication by `weylSign P w`. -/
def IsWeylAlternating (f : AddMonoidAlgebra ℤ M) : Prop := ∀ w : P.weylGroup, weylAction P w f = weylSign P w • f
lemma weylSign_one : weylSign P 1 = 1 := by unfold weylSign; have : LinearMap.det (Equiv.weightHom P (1 : P.weylGroup).1).toLinearMap = 1 := LinearMap.det_id; simp
lemma weylSign_eq_one_or_neg_one (w : P.weylGroup) : weylSign P w = 1 ∨ weylSign P w = -1 := by unfold weylSign; split_ifs <;> simp
/-- The product of a Weyl-alternating element and a Weyl-invariant element is Weyl-alternating. -/
theorem isWeylAlternating_mul_of_invariant {a χ : AddMonoidAlgebra ℤ M} (ha : IsWeylAlternating P a) (hχ : IsWeylInvariant P χ) : IsWeylAlternating P (a * χ) := fun w => by rw [map_mul, ha w, hχ w, smul_mul_assoc]
/-- Any Weyl-alternating character vanishes at every weight fixed by an odd Weyl element. -/
theorem isWeylAlternating_coeff_eq_zero_of_fixed {a : AddMonoidAlgebra ℤ M} (ha : IsWeylAlternating P a)
    {w : P.weylGroup} {μ : M} (hfix : w • μ = μ) (hsign : weylSign P w = -1) : a.coeff μ = 0 := by
  have h1 := congrArg (fun f : AddMonoidAlgebra ℤ M => f.coeff μ) (ha w)
  have hfix' : w⁻¹ • μ = μ := by rw [inv_smul_eq_iff, hfix]
  rw [weylAction_coeff, hfix', hsign, neg_one_smul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h1; omega
lemma weylAlt_coeff [Fintype P.weylGroup] (μ ν : M) :
    (weylAlt P μ).coeff ν = ∑ w : P.weylGroup, open Classical in if w • μ = ν then weylSign P w else 0 := by
  classical
  unfold weylAlt; rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun w _ => by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; split_ifs <;> simp
lemma coroot'_weylGroup_smul {P : RootPairing ι K M N} (w : P.weylGroup) (i : ι) (μ : M) :
    P.coroot' i (w • μ) = P.coroot' (P.weylGroupToPerm w⁻¹ i) μ := by
  have h1 : P.coroot' i (w • μ) = (w.1.toHom.weightMap.dualMap (P.flip.toPerfPair (P.coroot i))) μ := rfl
  rw [h1, Hom.weight_coweight_transpose_apply, Hom.coroot_coweightMap_apply]; rfl
lemma weylGroup_conj_ofIdx {P : RootPairing ι K M N} (w : P.weylGroup) (i : ι) :
    w * weylGroup.ofIdx P i * w⁻¹ = weylGroup.ofIdx P (P.weylGroupToPerm w i) := by
  apply Subtype.ext; apply Equiv.weightHom_injective P; ext x; change w • (P.reflection i (w⁻¹ • x)) = P.reflection (P.weylGroupToPerm w i) x
  rw [P.reflection_apply, P.reflection_apply, smul_sub, smul_inv_smul, smul_comm (w : P.weylGroup), P.weylGroup_apply_root, coroot'_weylGroup_smul, inv_inv]
/-- Every Weyl-invariant symmetric bilinear form satisfies `2 B(α_i, x) = ⟨x, α_i^∨⟩ B(α_i, α_i)`. -/
lemma invariantForm_two_mul_root_apply {P : RootPairing ι K M N} (B : P.InvariantForm) (i : ι) (x : M) :
    2 * B.form (P.root i) x = P.coroot' i x * B.form (P.root i) (P.root i) := by
  rw [two_mul, ← eq_sub_iff_add_eq]; nth_rw 1 [← B.apply_reflection_reflection i (P.root i) x]
  rw [P.reflection_apply_self, P.reflection_apply, map_neg, LinearMap.neg_apply, map_sub, map_smul, smul_eq_mul]; ring
private lemma weylGroup_ofIdx_inv {P : RootPairing ι K M N} (i : ι) : (weylGroup.ofIdx P i)⁻¹ = weylGroup.ofIdx P i := Subtype.ext (Equiv.reflection_inv P i)
private lemma root_neg_idx {P : RootPairing ι K M N} (i : ι) : letI := P.indexNeg; P.root (-i) = -P.root i := by change P.root (P.reflectionPerm i i) = _; rw [P.root_reflectionPerm, P.reflection_apply_self]
private lemma weylGroupToPerm_neg {P : RootPairing ι K M N} (w : P.weylGroup) (i : ι) : letI := P.indexNeg; P.weylGroupToPerm w (-i) = -(P.weylGroupToPerm w i) := by
  let _ := P.indexNeg; apply P.root.injective; rw [← P.weylGroup_apply_root, root_neg_idx, smul_neg, P.weylGroup_apply_root, root_neg_idx]

variable [CharZero K]
lemma weylSign_inv [Module.Finite K M] (w : P.weylGroup) : weylSign P w⁻¹ = weylSign P w := by
  have hmul : weylSign P w * weylSign P w⁻¹ = 1 := by rw [← weylSign_mul, mul_inv_cancel, weylSign_one]
  rcases weylSign_eq_one_or_neg_one P w with h | h <;> rw [h] at hmul ⊢ <;> omega
lemma weylSign_conj [Module.Finite K M] (g w : P.weylGroup) : weylSign P (g * w * g⁻¹) = weylSign P w := by
  rw [weylSign_mul, weylSign_mul, weylSign_inv]; rcases weylSign_eq_one_or_neg_one P g with h | h <;> rw [h] <;> ring
/-- Every Weyl alternator `A(μ)` is Weyl-alternating. -/
theorem isWeylAlternating_weylAlt [Module.Finite K M] [Fintype P.weylGroup] (μ : M) : IsWeylAlternating P (weylAlt P μ) := fun w => by
  unfold weylAlt; rw [map_sum, Finset.smul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft w) (fun _ => by simp) fun u _ => ?_
  change weylAction P w (weylSign P u • AddMonoidAlgebra.single (u • μ) 1) = weylSign P w • (weylSign P (w * u) • AddMonoidAlgebra.single ((w * u) • μ) 1)
  rw [map_zsmul, weylAction_single, ← mul_smul, smul_smul, weylSign_mul]; rcases weylSign_eq_one_or_neg_one P w with hw | hw <;> rw [hw] <;> ring_nf
/-- Any Weyl-alternating character vanishes on every reflection hyperplane `⟨μ, α^∨⟩ = 0`. -/
theorem isWeylAlternating_coeff_eq_zero_of_orthogonal [Module.Finite K M]
    {a : AddMonoidAlgebra ℤ M} (ha : IsWeylAlternating P a) {i : ι} {μ : M} (h : P.coroot' i μ = 0) : a.coeff μ = 0 :=
  isWeylAlternating_coeff_eq_zero_of_fixed P ha (w := weylGroup.ofIdx P i)
    (by change P.reflection i μ = μ; rw [P.reflection_apply, h, zero_smul, sub_zero]) (weylSign_ofIdx P i)
end WeylAction

/-! ### 2. Dominant chamber fundamental domain, basis theorem, and Weyl denominator identity -/
section DominantChamber
variable {ι K M N : Type*} [Field K] [LinearOrder K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}

/-- A weight `μ` is dominant if `⟨μ, α^∨⟩ ≥ 0` for every simple root `α`. -/
def IsDominant (b : P.Base) (μ : M) : Prop := ∀ i ∈ b.support, 0 ≤ P.coroot' i μ
/-- A weight `μ` is strictly dominant if `⟨μ, α^∨⟩ > 0` for every simple root `α`. -/
def IsStrictlyDominant (b : P.Base) (μ : M) : Prop := ∀ i ∈ b.support, 0 < P.coroot' i μ
lemma IsStrictlyDominant.isDominant {b : P.Base} {μ : M} (h : IsStrictlyDominant b μ) : IsDominant b μ := fun i hi => (h i hi).le
/-- Nonnegative `K`-linear combinations of simple roots relative to `b`. -/
def NonnegSimpleCone (b : P.Base) : Set M := {x : M | ∃ c : ι → K, (∀ i ∈ b.support, 0 ≤ c i) ∧ x = ∑ i ∈ b.support, c i • P.root i}
lemma zero_mem_nonnegSimpleCone (b : P.Base) : (0 : M) ∈ NonnegSimpleCone b := ⟨0, fun _ _ => le_rfl, by simp⟩
lemma nonnegSimpleCone_subset_rootSpan {b : P.Base} {x : M} (hx : x ∈ NonnegSimpleCone b) : x ∈ P.rootSpan K := by
  obtain ⟨c, -, rfl⟩ := hx; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

variable [IsStrictOrderedRing K]
lemma add_mem_nonnegSimpleCone {b : P.Base} {x y : M} (hx : x ∈ NonnegSimpleCone b) (hy : y ∈ NonnegSimpleCone b) : x + y ∈ NonnegSimpleCone b := by
  obtain ⟨cx, hcx, rfl⟩ := hx; obtain ⟨cy, hcy, rfl⟩ := hy
  exact ⟨fun i => cx i + cy i, fun i hi => add_nonneg (hcx i hi) (hcy i hi), by simp_rw [add_smul, Finset.sum_add_distrib]⟩
lemma smul_mem_nonnegSimpleCone {b : P.Base} {r : K} (hr : 0 ≤ r) {x : M} (hx : x ∈ NonnegSimpleCone b) : r • x ∈ NonnegSimpleCone b := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨fun i => r * c i, fun i hi => mul_nonneg hr (hc i hi), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]⟩
/-- The nonnegative simple-root cone is pointed: `x, y ≥ 0` and `x + y = 0` force `x = 0`. -/
lemma eq_zero_of_add_eq_zero_nonnegSimpleCone {b : P.Base} {x y : M}
    (hx : x ∈ NonnegSimpleCone b) (hy : y ∈ NonnegSimpleCone b) (hxy : x + y = 0) : x = 0 := by
  obtain ⟨cx, hcx, rfl⟩ := hx; obtain ⟨cy, hcy, rfl⟩ := hy
  have hc := linearIndepOn_iff'.mp b.linearIndepOn_root b.support (fun i => cx i + cy i) (Subset.refl _) (by simpa [add_smul, Finset.sum_add_distrib] using hxy)
  exact Finset.sum_eq_zero fun i hi => by rw [show cx i = 0 by linarith [hc i hi, hcx i hi, hcy i hi], zero_smul]

variable [Fintype ι]
private lemma posRoot_eq_sum_nat {b : P.Base} {i : ι} (hi : i ∈ posRoots b) : ∃ f : ι → ℕ, P.root i = ∑ j ∈ b.support, f j • P.root j := by
  obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg i
  · exact ⟨f, hf⟩
  · exfalso; have hpos : 0 < b.height i := mem_posRoots.mp hi
    have hroot : P.root i = ∑ j ∈ b.support, (-(f j : ℤ)) • P.root j := by
      rw [hf, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [neg_smul, natCast_zsmul]
    rw [b.height_eq_sum hroot] at hpos; have hle : ∑ j ∈ b.support, (-(f j : ℤ)) ≤ 0 := Finset.sum_nonpos fun _ _ => (by lia); lia
lemma root_mem_nonnegSimpleCone {b : P.Base} {i : ι} (hi : i ∈ posRoots b) : P.root i ∈ NonnegSimpleCone b := by
  obtain ⟨f, hf⟩ := posRoot_eq_sum_nat hi
  exact ⟨fun j => (f j : K), fun _ _ => Nat.cast_nonneg _, by rw [hf]; exact Finset.sum_congr rfl fun j _ => (Nat.cast_smul_eq_nsmul K (f j) _).symm⟩

/-- The permutation representation of the Weyl group on roots is faithful over an ordered field. -/
theorem weylGroupToPerm_injective : Function.Injective P.weylGroupToPerm := by
  rw [injective_iff_map_eq_one]; intro w hw
  have hperm (i : ι) : P.weylGroupToPerm w i = i := by rw [hw]; rfl
  have hroot (x : M) (hx : x ∈ P.rootSpan K) : w • x = x := Submodule.span_induction
    (by rintro _ ⟨i, rfl⟩; rw [P.weylGroup_apply_root, hperm]) (by simp) (fun _ _ _ _ ha hb => by rw [smul_add, ha, hb]) (fun r _ _ ha => by rw [smul_comm, ha]) hx
  have hker (y : M) (hy : y ∈ LinearMap.ker P.RootForm) : ∀ g ∈ P.weylGroup, g • y = y := by
    have h0 : ∑ i : ι, P.coroot' i y * P.coroot' i y = 0 := by
      have : P.RootForm y y = 0 := by rw [LinearMap.mem_ker.mp hy]; rfl
      rwa [P.rootForm_apply_apply] at this
    have hcor (i : ι) : P.coroot' i y = 0 := mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp h0 i (Finset.mem_univ i))
    intro g hg; induction hg using RootPairing.weylGroup.induction with
    | mem i => change P.reflection i y = y; rw [P.reflection_apply, hcor i, zero_smul, sub_zero]
    | one => exact one_smul _ _ | mul _ _ _ _ ih₁ ih₂ => rw [mul_smul, ih₂, ih₁]
  apply Subtype.ext; apply Equiv.weightHom_injective P; ext x
  obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u ∈ P.rootSpan K, ∃ v ∈ LinearMap.ker P.RootForm, u + v = x := by
    rw [← Submodule.mem_sup, P.isCompl_rootSpan_ker_rootForm.sup_eq_top]; exact Submodule.mem_top
  change w • (u + v) = u + v; rw [smul_add, hroot u hu]; exact congrArg (u + ·) (hker v hv w.1 w.2)
/-- The Weyl group of a finite root pairing over an ordered field is finite. -/
theorem finite_weylGroup : Finite P.weylGroup := Finite.of_injective P.weylGroupToPerm (weylGroupToPerm_injective (P := P))

variable [P.IsCrystallographic] [P.IsReduced]
private noncomputable def prodSimpleRefl (P : RootPairing ι K M N) (L : List ι) : P.weylGroup := (L.map (weylGroup.ofIdx P)).prod
private lemma exists_list_simple_eq (b : P.Base) (w : P.weylGroup) : ∃ L : List ι, (∀ i ∈ L, i ∈ b.support) ∧ prodSimpleRefl P L = w := by
  let S : Subgroup P.weylGroup := Subgroup.closure ((weylGroup.ofIdx P) '' (b.support : Set ι))
  have hmem_ofIdx (i : ι) : weylGroup.ofIdx P i ∈ S := by
    refine b.induction_reflect i ?_ (fun j hj => Subgroup.subset_closure (Set.mem_image_of_mem (weylGroup.ofIdx P) hj)) ?_
    · intro k hk
      have heq : weylGroup.ofIdx P (P.reflectionPerm k k) = weylGroup.ofIdx P k := by
        apply Subtype.ext; apply Equiv.weightHom_injective P; ext x; let _ := P.indexNeg; change P.reflection (-k) x = P.reflection k x; simp [P.reflection_apply, two_smul]
      rwa [heq]
    · intro k j hk hj
      have hconj := weylGroup_conj_ofIdx (weylGroup.ofIdx P j) k
      rw [show P.weylGroupToPerm (weylGroup.ofIdx P j) k = P.reflectionPerm j k from rfl] at hconj; rw [← hconj]
      have hjS : weylGroup.ofIdx P j ∈ S := Subgroup.subset_closure (Set.mem_image_of_mem (weylGroup.ofIdx P) hj)
      exact S.mul_mem (S.mul_mem hjS hk) (S.inv_mem hjS)
  have hS_top : w ∈ S := by obtain ⟨g, hg⟩ := w; induction hg using RootPairing.weylGroup.induction with
    | mem i => exact hmem_ofIdx i | one => exact S.one_mem | mul _ _ _ _ ihx ihy => exact S.mul_mem ihx ihy
  have hrev : ∀ L : List ι, prodSimpleRefl P L.reverse = (prodSimpleRefl P L)⁻¹ := fun L => by
    induction L with
    | nil => simp [prodSimpleRefl]
    | cons a t ih => simp only [List.reverse_cons, prodSimpleRefl, List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢; rw [ih, weylGroup_ofIdx_inv]
  exact Subgroup.closure_induction (p := fun u _ => ∃ L : List ι, (∀ i ∈ L, i ∈ b.support) ∧ prodSimpleRefl P L = u)
    (by rintro _ ⟨i, hi, rfl⟩; exact ⟨[i], by simpa, by simp [prodSimpleRefl]⟩) ⟨[], by simp [prodSimpleRefl]⟩
    (by rintro _ _ _ _ ⟨L₁, h₁, rfl⟩ ⟨L₂, h₂, rfl⟩; exact ⟨L₁ ++ L₂, fun i hi => (List.mem_append.mp hi).elim (h₁ i) (h₂ i), by simp [prodSimpleRefl]⟩)
    (by rintro _ _ ⟨L, hL, rfl⟩; exact ⟨L.reverse, fun i hi => hL i (List.mem_reverse.mp hi), hrev L⟩) hS_top

variable [DecidableEq ι]
/-- `weylRho b` is strictly dominant: `⟨ρ, α^∨⟩ = 1 > 0` for every simple root `α`. -/
lemma isStrictlyDominant_weylRho (b : P.Base) : IsStrictlyDominant b (weylRho b) := fun i hi => by
  change 0 < P.toLinearMap (weylRho b) (P.coroot i); rw [weylRho_pairing_simple hi]; exact zero_lt_one

/-- Every weight has a dominant conjugate in its Weyl group orbit. -/
theorem exists_weylGroup_smul_dominant (b : P.Base) (μ : M) : ∃ w : P.weylGroup, IsDominant b (w • μ) := by
  have : Finite P.weylGroup := finite_weylGroup (P := P); let _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  let H : M → K := fun x => ∑ α ∈ posRoots b, P.coroot' α x
  obtain ⟨w, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun w : P.weylGroup => H (w • μ)) Finset.univ_nonempty
  refine ⟨w, fun i hi => ?_⟩
  have hle : H ((weylGroup.ofIdx P i * w) • μ) ≤ H (w • μ) := hmax _ (Finset.mem_univ _)
  have hstep : H ((weylGroup.ofIdx P i * w) • μ) = H (w • μ) - 2 * P.coroot' i (w • μ) := by
    rw [mul_smul]; dsimp only [H]; change ∑ α ∈ posRoots b, P.coroot' α (P.reflection i (w • μ)) = _; simp_rw [P.coroot'_reflection]
    rw [← Finset.add_sum_erase (posRoots b) _ (support_subset_posRoots b hi),
      ← Finset.add_sum_erase (posRoots b) (fun α => P.coroot' α (w • μ)) (support_subset_posRoots b hi)]
    have hrest : ∑ α ∈ (posRoots b).erase i, P.coroot' (P.reflectionPerm i α) (w • μ) = ∑ α ∈ (posRoots b).erase i, P.coroot' α (w • μ) :=
      Finset.sum_equiv (P.reflectionPerm i) (fun α => ⟨fun h => (simple_reflection_permutes_posRoots hi).2.mapsTo h,
        fun h => by have h' := (simple_reflection_permutes_posRoots hi).2.mapsTo h; rwa [P.reflectionPerm_self] at h'⟩) (fun _ _ => rfl)
    have hself : P.coroot' (P.reflectionPerm i i) (w • μ) = -P.coroot' i (w • μ) := by
      let _ := P.indexNeg; change P.toLinearMap (w • μ) (P.coroot (-i)) = -P.toLinearMap (w • μ) (P.coroot i); simp
    rw [hrest, hself]; ring
  linarith

private lemma simple_word_deletion (b : P.Base) :
    ∀ (L : List ι), (∀ j ∈ L, j ∈ b.support) → ∀ {α : ι}, b.IsPos α → ¬ b.IsPos (P.weylGroupToPerm (prodSimpleRefl P L) α) →
      ∃ L' : List ι, (∀ j ∈ L', j ∈ b.support) ∧ L'.length < L.length ∧ prodSimpleRefl P L * weylGroup.ofIdx P α = prodSimpleRefl P L'
  | [], _, _, hpos, hneg => absurd hpos (by simpa [prodSimpleRefl] using hneg)
  | j :: t, hjt, α, hpos, hneg => by
    have hj : j ∈ b.support := hjt j (by simp); have ht : ∀ k ∈ t, k ∈ b.support := fun k hk => hjt k (by simp [hk])
    have hmul : prodSimpleRefl P (j :: t) = weylGroup.ofIdx P j * prodSimpleRefl P t := by simp [prodSimpleRefl]
    set β := P.weylGroupToPerm (prodSimpleRefl P t) α
    by_cases hβ : b.IsPos β
    · have hβj : β = j := by
        by_contra hne; have hmap := (simple_reflection_permutes_posRoots hj).2.mapsTo (Finset.mem_erase.mpr ⟨hne, mem_posRoots.mpr hβ⟩)
        rw [hmul, map_mul] at hneg; exact hneg (mem_posRoots.mp (Finset.mem_erase.mp hmap).2)
      refine ⟨t, ht, by simp, ?_⟩
      have hswap : prodSimpleRefl P t * weylGroup.ofIdx P α = weylGroup.ofIdx P j * prodSimpleRefl P t := by
        rw [← hβj]; exact eq_mul_of_mul_inv_eq (weylGroup_conj_ofIdx (prodSimpleRefl P t) α)
      have hsq : weylGroup.ofIdx P j * weylGroup.ofIdx P j = 1 := by nth_rw 1 [← weylGroup_ofIdx_inv (P := P) j]; exact inv_mul_cancel _
      rw [hmul, mul_assoc, hswap, ← mul_assoc, hsq, one_mul]
    · obtain ⟨t', ht', hlen, heq⟩ := simple_word_deletion b t ht hpos hβ
      exact ⟨j :: t', fun k hk => (List.mem_cons.mp hk).elim (· ▸ hj) (ht' k), by simpa using Nat.succ_lt_succ hlen, by rw [hmul, mul_assoc, heq]; simp [prodSimpleRefl]⟩

/-- A Weyl group element preserving all positive roots is the identity. -/
theorem weylGroup_eq_one_of_maps_posRoots {b : P.Base} {w : P.weylGroup}
    (hw : ∀ α ∈ posRoots b, b.IsPos (P.weylGroupToPerm w α)) : w = 1 := by
  classical
  have hex : ∃ n : ℕ, ∃ L : List ι, L.length = n ∧ (∀ j ∈ L, j ∈ b.support) ∧ prodSimpleRefl P L = w := by
    obtain ⟨L, hL, rfl⟩ := exists_list_simple_eq b w; exact ⟨L.length, L, rfl, hL, rfl⟩
  let n := Nat.find hex; obtain ⟨L, hlen, hL, hprod⟩ := Nat.find_spec hex
  cases hrev : L.reverse with
  | nil => rw [← hprod, List.reverse_eq_nil_iff.mp hrev]; simp [prodSimpleRefl]
  | cons i r =>
    exfalso; have hL_eq : L = r.reverse ++ [i] := by simpa using congrArg List.reverse hrev
    have hi : i ∈ b.support := hL i (by rw [hL_eq]; simp); have hr : ∀ j ∈ r.reverse, j ∈ b.support := fun j hj => hL j (by rw [hL_eq]; simp [hj])
    have hw_eq : w = prodSimpleRefl P r.reverse * weylGroup.ofIdx P i := by rw [← hprod, hL_eq]; simp [prodSimpleRefl]
    have hneg : ¬ b.IsPos (P.weylGroupToPerm (prodSimpleRefl P r.reverse) i) := by
      have hpos := hw i (support_subset_posRoots b hi); rw [hw_eq, map_mul] at hpos
      let _ := P.indexNeg; change b.IsPos (P.weylGroupToPerm (prodSimpleRefl P r.reverse) (-i)) at hpos
      rwa [weylGroupToPerm_neg, Base.IsPos.neg_iff_not] at hpos
    obtain ⟨L', hL', hlt, heq⟩ := simple_word_deletion b r.reverse hr (b.isPos_of_mem_support hi) hneg
    have hrlen : r.reverse.length < L.length := by rw [hL_eq]; simp
    exact Nat.find_min hex (show L'.length < n by omega) ⟨L', rfl, hL', by rw [← heq, ← hw_eq]⟩

private lemma exists_simple_neg_of_ne_one {b : P.Base} {w : P.weylGroup} (hw : w ≠ 1) : ∃ i ∈ b.support, ¬ b.IsPos (P.weylGroupToPerm w i) := by
  by_contra! hall; apply hw; apply weylGroup_eq_one_of_maps_posRoots (b := b); intro α hα; obtain ⟨f, hf⟩ := posRoot_eq_sum_nat hα
  have hwα : P.root (P.weylGroupToPerm w α) = ∑ j ∈ b.support, f j • P.root (P.weylGroupToPerm w j) := by
    rw [← P.weylGroup_apply_root, hf, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [smul_comm, P.weylGroup_apply_root]
  have hcone : P.root (P.weylGroupToPerm w α) ∈ NonnegSimpleCone b := hwα ▸ Finset.sum_induction (p := (· ∈ NonnegSimpleCone b)) _
    (fun _ _ => add_mem_nonnegSimpleCone) (zero_mem_nonnegSimpleCone b)
    fun j hj => by rw [← Nat.cast_smul_eq_nsmul K]; exact smul_mem_nonnegSimpleCone (Nat.cast_nonneg _) (root_mem_nonnegSimpleCone (mem_posRoots.mpr (hall j hj)))
  by_contra hneg; let _ := P.indexNeg
  have hneg_cone : -P.root (P.weylGroupToPerm w α) ∈ NonnegSimpleCone b := by
    rw [← root_neg_idx (P := P)]; exact root_mem_nonnegSimpleCone (mem_posRoots.mpr ((Base.IsPos.neg_iff_not b _).mpr hneg))
  exact P.ne_zero _ (eq_zero_of_add_eq_zero_nonnegSimpleCone hcone hneg_cone (add_neg_cancel _))

private noncomputable def invCount (b : P.Base) (w : P.weylGroup) : ℕ :=
  open Classical in ((posRoots b).filter (fun α => ¬ b.IsPos (P.weylGroupToPerm w α))).card
private lemma invCount_mul_ofIdx_lt {b : P.Base} {w : P.weylGroup} {i : ι}
    (hi : i ∈ b.support) (hneg : ¬ b.IsPos (P.weylGroupToPerm w i)) : invCount b (w * weylGroup.ofIdx P i) < invCount b w := by
  classical
  dsimp only [invCount]
  set S₁ := (posRoots b).filter (fun α => ¬ b.IsPos (P.weylGroupToPerm (w * weylGroup.ofIdx P i) α))
  set S₂ := (posRoots b).filter (fun α => ¬ b.IsPos (P.weylGroupToPerm w α))
  have hi_not : i ∉ S₁ := by
    simp only [S₁, Finset.mem_filter, map_mul, not_and, not_not]; intro _
    let _ := P.indexNeg; change b.IsPos (P.weylGroupToPerm w (-i)); rwa [weylGroupToPerm_neg, Base.IsPos.neg_iff_not]
  have hi_mem : i ∈ S₂ := Finset.mem_filter.mpr ⟨support_subset_posRoots b hi, hneg⟩
  have hcard : S₁.card = (S₂.erase i).card := by
    refine Finset.card_bij (fun α _ => P.reflectionPerm i α) (fun α hα => ?_) (fun _ _ _ _ heq => (P.reflectionPerm i).injective heq) (fun β hβ => ?_)
    · have hmap := (simple_reflection_permutes_posRoots hi).2.mapsTo (Finset.mem_erase.mpr ⟨fun heq => hi_not (heq ▸ hα), (Finset.mem_filter.mp hα).1⟩)
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hmap).1, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hmap).2, (Finset.mem_filter.mp hα).2⟩⟩
    · have hmap := (simple_reflection_permutes_posRoots hi).2.mapsTo (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hβ).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hβ).2).1⟩)
      refine ⟨P.reflectionPerm i β, Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hmap).2, ?_⟩, P.reflectionPerm_self i β⟩
      change ¬ b.IsPos (P.weylGroupToPerm w (P.reflectionPerm i (P.reflectionPerm i β))); rw [P.reflectionPerm_self]; exact (Finset.mem_filter.mp (Finset.mem_erase.mp hβ).2).2
  convert (show S₁.card < S₂.card by rw [hcard, Finset.card_erase_of_mem hi_mem]; exact Nat.pred_lt (Finset.card_pos.mpr ⟨i, hi_mem⟩).ne')

/-- For every dominant weight `μ` and `w ∈ W`, `μ - w • μ` lies in the nonnegative simple-root
cone; if `μ` is strictly dominant and `w ≠ 1`, then `μ - w • μ ≠ 0`. -/
theorem weylGroup_smul_le_of_dominant {b : P.Base} {μ : M} (hμ : IsDominant b μ) (w : P.weylGroup) :
    μ - w • μ ∈ NonnegSimpleCone b ∧ (IsStrictlyDominant b μ → w ≠ 1 → μ - w • μ ≠ 0) := by
  generalize hn : invCount b w = n
  induction n using Nat.strongRecOn generalizing w with
  | ind n ih =>
    by_cases hw : w = 1
    · subst hw; exact ⟨by simpa using zero_mem_nonnegSimpleCone b, fun _ h => absurd rfl h⟩
    · obtain ⟨i, hi, hneg⟩ := exists_simple_neg_of_ne_one hw; set u := w * weylGroup.ofIdx P i
      have hcone_u := (ih _ (hn ▸ invCount_mul_ofIdx_lt hi hneg) u rfl).1; let _ := P.indexNeg
      have hu_root : u • P.root i = P.root (-(P.weylGroupToPerm w i)) := by rw [P.weylGroup_apply_root]; change P.root (P.weylGroupToPerm w (-i)) = _; rw [weylGroupToPerm_neg]
      have hdecomp : μ - w • μ = (μ - u • μ) + (P.coroot' i μ) • P.root (-(P.weylGroupToPerm w i)) := by
        have hsq : u * weylGroup.ofIdx P i = w := by rw [mul_assoc]; nth_rw 1 [← weylGroup_ofIdx_inv (P := P) i]; rw [inv_mul_cancel, mul_one]
        have hwμ : w • μ = u • μ - (P.coroot' i μ) • (u • P.root i) := by rw [← hsq, mul_smul]; change u • (P.reflection i μ) = _; rw [P.reflection_apply, smul_sub, smul_comm (u : P.weylGroup)]
        rw [hwμ, hu_root]; abel
      have hterm : (P.coroot' i μ) • P.root (-(P.weylGroupToPerm w i)) ∈ NonnegSimpleCone b :=
        smul_mem_nonnegSimpleCone (hμ i hi) (root_mem_nonnegSimpleCone (mem_posRoots.mpr ((Base.IsPos.neg_iff_not b _).mpr hneg)))
      refine ⟨hdecomp ▸ add_mem_nonnegSimpleCone hcone_u hterm, fun hstrict _ heq => ?_⟩
      exact (smul_eq_zero.mp (eq_zero_of_add_eq_zero_nonnegSimpleCone hterm hcone_u (by rw [add_comm, ← hdecomp, heq]))).elim (hstrict i hi).ne' (P.ne_zero _)

/-- Strictly dominant weights are unique in their Weyl orbit and have trivial stabilizer. -/
theorem strictlyDominant_orbit_unique {b : P.Base} {μ ν : M} {w : P.weylGroup}
    (hμ : IsStrictlyDominant b μ) (hν : IsStrictlyDominant b ν) (hw : w • μ = ν) : w = 1 ∧ μ = ν := by
  have h1 : μ - ν ∈ NonnegSimpleCone b := hw ▸ (weylGroup_smul_le_of_dominant hμ.isDominant w).1
  have h2 : ν - μ ∈ NonnegSimpleCone b := (inv_smul_eq_iff.mpr hw.symm) ▸ (weylGroup_smul_le_of_dominant hν.isDominant w⁻¹).1
  have heq : μ = ν := sub_eq_zero.mp (eq_zero_of_add_eq_zero_nonnegSimpleCone h1 h2 (by abel))
  exact ⟨by by_contra hne; exact (weylGroup_smul_le_of_dominant hμ.isDominant w).2 hμ hne (by rw [hw, heq, sub_self]), heq⟩

lemma weylAlt_coeff_of_strictlyDominant [Fintype P.weylGroup] {b : P.Base} {μ : M} (hμ : IsStrictlyDominant b μ) (w₀ : P.weylGroup) :
    (weylAlt P μ).coeff (w₀ • μ) = weylSign P w₀ := by
  classical
  rw [weylAlt_coeff, Finset.sum_eq_single w₀ (fun w _ hne => by simp [show w • μ ≠ w₀ • μ from fun heq => hne <| (inv_mul_eq_one.mp (strictlyDominant_orbit_unique hμ hμ (by rw [mul_smul, inv_smul_eq_iff, heq])).1).symm]) (fun h => absurd (Finset.mem_univ w₀) h)]; simp

/-- **All-Rank Weyl-Alternating Basis Theorem**: every Weyl-alternating formal character expands
as a `ℤ`-linear combination of `weylAlt P μ` over strictly dominant weights `μ`. -/
theorem isWeylAlternating_eq_sum_weylAlt [Module.Finite K M] [Fintype P.weylGroup] (b : P.Base) {a : AddMonoidAlgebra ℤ M} (ha : IsWeylAlternating P a) :
    a = ∑ μ ∈ (letI := Classical.decPred (IsStrictlyDominant b); a.coeff.support.filter (IsStrictlyDominant b)), a.coeff μ • weylAlt P μ := by
  classical
  set S := a.coeff.support.filter (IsStrictlyDominant b); ext ν; rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  obtain ⟨u, hu⟩ := exists_weylGroup_smul_dominant b ν; set w := u⁻¹; set μ₀ := u • ν; have hν : w • μ₀ = ν := by simp [w, μ₀]
  by_cases hstrict : IsStrictlyDominant b μ₀
  · have hterm (μ : M) (hμS : μ ∈ S) (hne : μ ≠ μ₀) : (a.coeff μ • weylAlt P μ).coeff ν = 0 := by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff]
      simp [show ∀ g : P.weylGroup, g • μ ≠ ν from fun g hg => hne <| (strictlyDominant_orbit_unique (Finset.mem_filter.mp hμS).2 hstrict (show (w⁻¹ * g) • μ = μ₀ by rw [mul_smul, hg, inv_smul_eq_iff, hν])).2]
    have haν : a.coeff ν = weylSign P w * a.coeff μ₀ := by
      have h1 := congrArg (fun f : AddMonoidAlgebra ℤ M => f.coeff μ₀) (ha w⁻¹)
      rwa [weylAction_coeff, inv_inv, hν, weylSign_inv, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    by_cases hmem : μ₀ ∈ S
    · rw [Finset.sum_eq_single μ₀ hterm (fun h => absurd hmem h), AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, haν, ← hν, weylAlt_coeff_of_strictlyDominant hstrict w, smul_eq_mul, mul_comm]
    · have h0 : a.coeff μ₀ = 0 := by by_contra hne; exact hmem (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, hstrict⟩)
      rw [haν, h0, mul_zero, Finset.sum_eq_zero fun μ hμS => hterm μ hμS (fun heq => hmem (heq ▸ hμS))]
  · obtain ⟨i, hi, hcor0⟩ : ∃ i ∈ b.support, P.coroot' i μ₀ = 0 := by
      simp only [IsStrictlyDominant, not_forall, not_lt] at hstrict; obtain ⟨i, hi, hle⟩ := hstrict; exact ⟨i, hi, le_antisymm hle (hu i hi)⟩
    set g : P.weylGroup := w * weylGroup.ofIdx P i * w⁻¹
    have hg_fix : g • ν = ν := by rw [← hν]; simp only [g, mul_smul, inv_smul_smul]; change w • P.reflection i μ₀ = w • μ₀; rw [P.reflection_apply, hcor0, zero_smul, sub_zero]
    have hg_sign : weylSign P g = -1 := by rw [weylSign_conj, weylSign_ofIdx]
    have hg_ne : g ≠ 1 := fun h1 => by have := weylSign_one P; rw [h1, this] at hg_sign; omega
    rw [isWeylAlternating_coeff_eq_zero_of_fixed P ha hg_fix hg_sign]; symm
    refine Finset.sum_eq_zero fun μ hμS => ?_; rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, weylAlt_coeff]
    have hno : ∀ u' : P.weylGroup, u' • μ ≠ ν := fun u' hu' => hg_ne <| by
      have h1 := (strictlyDominant_orbit_unique (Finset.mem_filter.mp hμS).2 (Finset.mem_filter.mp hμS).2 (show (u'⁻¹ * g * u') • μ = μ by rw [mul_smul, mul_smul, hu', hg_fix, inv_smul_eq_iff, hu'])).1
      rw [show g = u' * (u'⁻¹ * g * u') * u'⁻¹ by group, h1]; group
    simp [hno]

/-- **All-Rank Weyl Denominator Identity**: `Δ = e^ρ ∏_{α ∈ Φ⁺} (1 - e^{-α}) = A(ρ)`. -/
theorem weylDenom_eq_weylAlt_weylRho [Module.Finite K M] [Fintype P.weylGroup] (b : P.Base) : weylDenom P b = weylAlt P (weylRho b) := by
  classical
  have hprod_props : ∀ s : Finset ι, s ⊆ posRoots b →
      (∏ α ∈ s, (1 - AddMonoidAlgebra.single (-P.root α) (1 : ℤ))).coeff 0 = 1 ∧
      ∀ x ∈ (∏ α ∈ s, (1 - AddMonoidAlgebra.single (-P.root α) (1 : ℤ))).coeff.support, ∃ T ⊆ s, -x = ∑ α ∈ T, P.root α := by
    intro s hs; induction s using Finset.induction_on with
    | empty => exact ⟨by simp, fun x hx => ⟨∅, Finset.empty_subset _, by simp only [Finset.prod_empty] at hx; simp [show x = 0 by simpa using AddMonoidAlgebra.support_coeff_one_subset hx]⟩⟩
    | @insert a t ha ih =>
      have ht : t ⊆ posRoots b := (Finset.subset_insert a t).trans hs; obtain ⟨h0, hsupp⟩ := ih ht; set f := ∏ α ∈ t, (1 - AddMonoidAlgebra.single (-P.root α) (1 : ℤ))
      have hmul : ∏ α ∈ insert a t, (1 - AddMonoidAlgebra.single (-P.root α) (1 : ℤ)) = f - AddMonoidAlgebra.single (-P.root a) (1 : ℤ) * f := by rw [Finset.prod_insert ha, sub_mul, one_mul]
      refine ⟨?_, fun x hx => ?_⟩
      · rw [hmul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h0, coeff_single_mul_apply, zero_sub, neg_neg, one_mul,
          show f.coeff (P.root a) = 0 from by
            by_contra hne; obtain ⟨T, hT, hTeq⟩ := hsupp (P.root a) (Finsupp.mem_support_iff.mpr hne)
            exact P.ne_zero a (eq_zero_of_add_eq_zero_nonnegSimpleCone (root_mem_nonnegSimpleCone (hs (Finset.mem_insert_self a t)))
              (hTeq ▸ Finset.sum_induction (p := (· ∈ NonnegSimpleCone b)) _ (fun _ _ => add_mem_nonnegSimpleCone) (zero_mem_nonnegSimpleCone b) fun α hα => root_mem_nonnegSimpleCone (ht (hT hα))) (add_neg_cancel _)),
          sub_zero]
      · rw [hmul, AddMonoidAlgebra.coeff_sub] at hx; rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hx1 | hx2
        · obtain ⟨T, hT, hTeq⟩ := hsupp x hx1; exact ⟨T, hT.trans (Finset.subset_insert a t), hTeq⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (AddMonoidAlgebra.support_coeff_single_mul_subset f 1 (-P.root a) hx2); obtain ⟨T, hT, hTeq⟩ := hsupp y hy
          exact ⟨insert a T, Finset.insert_subset_insert a hT, by rw [Finset.sum_insert (fun h => ha (hT h)), ← hTeq]; abel⟩
  obtain ⟨h0, hsupp⟩ := hprod_props (posRoots b) (Subset.refl _)
  have halt : IsWeylAlternating P (weylDenom P b) := fun w => by
    obtain ⟨L, hL, rfl⟩ := exists_list_simple_eq b w; induction L with
    | nil => simp [prodSimpleRefl, weylSign_one]
    | cons j t ih => rw [show prodSimpleRefl P (j :: t) = weylGroup.ofIdx P j * prodSimpleRefl P t by simp [prodSimpleRefl], weylAction_mul, ih (fun k hk => hL k (by simp [hk])), map_zsmul, weylSign_mul, weylSign_ofIdx, show weylAction P (weylGroup.ofIdx P j) (weylDenom P b) = -weylDenom P b from weylDenom_refl P (hL j (by simp)), smul_neg, neg_one_mul, neg_smul]
  have hcoeff_rho : (weylDenom P b).coeff (weylRho b) = 1 := by unfold weylDenom; rw [coeff_single_mul_apply, sub_self, one_mul, h0]
  have huniq : ∀ μ ∈ (weylDenom P b).coeff.support, IsStrictlyDominant b μ → μ = weylRho b := by
    intro μ hμ hstrict; unfold weylDenom at hμ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (AddMonoidAlgebra.support_coeff_single_mul_subset _ 1 (weylRho b) hμ); obtain ⟨T, hT, hTeq⟩ := hsupp x hx
    have hcone : -x ∈ NonnegSimpleCone b := hTeq ▸ Finset.sum_induction (p := (· ∈ NonnegSimpleCone b)) _ (fun _ _ => add_mem_nonnegSimpleCone) (zero_mem_nonnegSimpleCone b) fun α hα => root_mem_nonnegSimpleCone (hT hα)
    have hdom_x : IsDominant b x := fun i hi => by
      have hint : P.coroot' i (-x) = ((∑ α ∈ T, P.pairingIn ℤ α i : ℤ) : K) := by rw [hTeq, map_sum, Int.cast_sum]; exact Finset.sum_congr rfl fun α _ => by rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ]; rfl
      set z : ℤ := ∑ α ∈ T, P.pairingIn ℤ α i
      have hxz : P.coroot' i x = -(z : K) := by have := congrArg Neg.neg hint; rwa [← map_neg, neg_neg] at this
      have hpos : 0 < 1 + -(z : K) := by have h := hstrict i hi; rwa [map_add, show P.coroot' i (weylRho b) = 1 from weylRho_pairing_simple hi, hxz] at h
      have hz_le : (z : K) ≤ 0 := by exact_mod_cast (by have : z < 1 := Int.cast_lt.mp (by simpa using (by linarith : (z : K) < 1)); omega : z ≤ 0)
      rw [hxz]; linarith
    have hform_nonneg : 0 ≤ P.RootForm x (-x) := by
      obtain ⟨c, hc, hceq⟩ := hcone; rw [hceq, map_sum]; refine Finset.sum_nonneg fun i hi => by
        rw [map_smul, smul_eq_mul]; refine mul_nonneg (hc i hi) ?_
        have h2 : 2 * P.RootForm (P.root i) x = P.coroot' i x * P.RootForm (P.root i) (P.root i) := invariantForm_two_mul_root_apply P.toInvariantForm i x
        have hroot_pos := P.rootForm_pos_of_ne_zero (Submodule.subset_span (mem_range_self i)) (P.ne_zero i)
        rw [show P.RootForm x (P.root i) = P.RootForm (P.root i) x by simpa using P.rootForm_symmetric.eq x (P.root i)]; nlinarith [hdom_x i hi]
    have hx0 : -x = 0 := by by_contra hne; have hnegf : P.RootForm (-x) (-x) = -P.RootForm x (-x) := (by simp); linarith [P.rootForm_pos_of_ne_zero (nonnegSimpleCone_subset_rootSpan hcone) hne]
    rw [neg_eq_zero.mp hx0, add_zero]
  rw [isWeylAlternating_eq_sum_weylAlt b halt,
    show (weylDenom P b).coeff.support.filter (IsStrictlyDominant b) = {weylRho b} from by
      ext μ; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => huniq μ h1 h2, fun h => h ▸ ⟨Finsupp.mem_support_iff.mpr (by rw [hcoeff_rho]; decide), isStrictlyDominant_weylRho b⟩⟩,
    Finset.sum_singleton, hcoeff_rho, one_smul]
end DominantChamber

/-! ### 3. Conditional Weyl character reduction from the Casimir norm condition -/
section WeylCharacterFormula
variable {ι K M N : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]

/-- **Strict Norm-Maximality**: if `λ` and `μ` are dominant, `μ ≠ λ + ρ`, and `(λ + ρ) - μ` is a
nonnegative combination of simple roots, then `B μ μ < B (λ + ρ) (λ + ρ)`. -/
theorem strict_norm_lt_of_dominant_weightLT {b : P.Base} (B : LinearMap.BilinForm K M) (hB_symm : LinearMap.IsSymm B)
    (hB_root : ∀ i ∈ b.support, ∃ c : K, 0 < c ∧ ∀ x, B (P.root i) x = c * P.coroot' i x)
    {lam μ : M} (hlam : IsDominant b lam) (hμ : IsDominant b μ) (hne : μ ≠ lam + weylRho b) (hle : (lam + weylRho b) - μ ∈ NonnegSimpleCone b) :
    B μ μ < B (lam + weylRho b) (lam + weylRho b) := by
  set u := lam + weylRho b; obtain ⟨d, hd_nonneg, hdeq⟩ := hle
  have hdiff : B u u - B μ μ = B (u - μ) (u + μ) := by
    simp only [map_sub, map_add, LinearMap.sub_apply]
    have : B μ u = B u μ := by simpa using hB_symm.eq μ u
    linarith
  have hpos_term (i : ι) (hi : i ∈ b.support) : 0 < B (P.root i) (u + μ) := by
    obtain ⟨c, hc, hce⟩ := hB_root i hi; rw [hce]; have : P.coroot' i (weylRho b) = 1 := weylRho_pairing_simple hi
    exact mul_pos hc (by simp only [u, map_add]; linarith [hlam i hi, hμ i hi])
  have hex : ∃ i ∈ b.support, 0 < d i := by
    by_contra! hall; apply hne; symm; rw [← sub_eq_zero, hdeq]; exact Finset.sum_eq_zero fun i hi => by rw [le_antisymm (hall i hi) (hd_nonneg i hi), zero_smul]
  have hsum_pos : 0 < B (u - μ) (u + μ) := by
    rw [hdeq, map_sum, LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_pos' (fun i hi => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_nonneg (hd_nonneg i hi) (hpos_term i hi).le) ?_
    obtain ⟨i₀, hi₀, hdi₀⟩ := hex; exact ⟨i₀, hi₀, by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_pos hdi₀ (hpos_term i₀ hi₀)⟩
  linarith

/-- **Conditional Weyl Character Reduction (from the Casimir Norm Condition)**: reduces the Weyl
character identity `A(ρ) · χ = A(λ + ρ)` to four hypotheses on a formal character `χ`—Weyl
invariance (`hinv`), multiplicity `1` at a dominant weight `λ` (`hcoeff`), support below `λ` in the
simple-root cone (`hsupp`), and constant quadratic norm on strictly dominant weights of `A(ρ) · χ`
(`hnorm`). For actual finite-dimensional irreducible modules of split `[LieAlgebra.IsKilling K L]`
Lie algebras, `FreudenthalMultiplicity.lean` discharges these hypotheses. -/
theorem weyl_character_formula_abstract [Module.Finite K M] [Fintype P.weylGroup] {b : P.Base}
    (B : LinearMap.BilinForm K M) (hB_symm : LinearMap.IsSymm B)
    (hB_root : ∀ i ∈ b.support, ∃ c : K, 0 < c ∧ ∀ x, B (P.root i) x = c * P.coroot' i x)
    {lam : M} (hlam : IsDominant b lam) {χ : AddMonoidAlgebra ℤ M} (hinv : IsWeylInvariant P χ) (hcoeff : χ.coeff lam = 1)
    (hsupp : ∀ ν ∈ χ.coeff.support, lam - ν ∈ NonnegSimpleCone b)
    (hnorm : ∀ μ ∈ (weylAlt P (weylRho b) * χ).coeff.support, IsStrictlyDominant b μ → B μ μ = B (lam + weylRho b) (lam + weylRho b)) :
    weylAlt P (weylRho b) * χ = weylAlt P (lam + weylRho b) := by
  classical
  set a := weylAlt P (weylRho b) * χ
  have halt : IsWeylAlternating P a := isWeylAlternating_mul_of_invariant P (isWeylAlternating_weylAlt P (weylRho b)) hinv
  have hrho_strict : IsStrictlyDominant b (weylRho b) := isStrictlyDominant_weylRho b
  have hlamρ_strict : IsStrictlyDominant b (lam + weylRho b) := fun i hi => by rw [map_add]; linarith [hlam i hi, hrho_strict i hi]
  have ha_supp : ∀ μ ∈ a.coeff.support, (lam + weylRho b) - μ ∈ NonnegSimpleCone b := by
    intro μ hμ; obtain ⟨ρ', hρ', ν, hν, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset (weylAlt P (weylRho b)) χ hμ)
    obtain ⟨w, rfl⟩ : ∃ w : P.weylGroup, w • weylRho b = ρ' := by by_contra! hno; exact Finsupp.mem_support_iff.mp hρ' (by rw [weylAlt_coeff]; simp [hno])
    exact (by abel : (lam + weylRho b) - (w • weylRho b + ν) = (lam - ν) + (weylRho b - w • weylRho b)) ▸
      add_mem_nonnegSimpleCone (hsupp ν hν) (weylGroup_smul_le_of_dominant hrho_strict.isDominant w).1
  have ha_top : a.coeff (lam + weylRho b) = 1 := by
    have hsum : a.coeff (lam + weylRho b) = ∑ w : P.weylGroup, weylSign P w * χ.coeff ((lam + weylRho b) - w • weylRho b) := by
      change (weylAlt P (weylRho b) * χ).coeff (lam + weylRho b) = _; unfold weylAlt; rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun w _ => by rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_single_mul_apply, one_mul, smul_eq_mul]
    rw [hsum, Finset.sum_eq_single (1 : P.weylGroup)]
    · simp [weylSign_one, hcoeff]
    · intro w _ hw1; suffices h0 : χ.coeff ((lam + weylRho b) - w • weylRho b) = 0 by rw [h0, mul_zero]
      by_contra hne; exact (weylGroup_smul_le_of_dominant hrho_strict.isDominant w).2 hrho_strict hw1
        (eq_zero_of_add_eq_zero_nonnegSimpleCone (weylGroup_smul_le_of_dominant hrho_strict.isDominant w).1 (hsupp _ (Finsupp.mem_support_iff.mpr hne)) (by abel))
    · intro h; exact absurd (Finset.mem_univ 1) h
  rw [isWeylAlternating_eq_sum_weylAlt b halt]
  have hfilt : a.coeff.support.filter (IsStrictlyDominant b) = {lam + weylRho b} := by
    ext μ; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hμs, hμd⟩ => ?_, fun h => h ▸ ⟨Finsupp.mem_support_iff.mpr (by rw [ha_top]; decide), hlamρ_strict⟩⟩
    by_contra hne; linarith [strict_norm_lt_of_dominant_weightLT B hB_symm hB_root hlam hμd.isDominant hne (ha_supp μ hμs), hnorm μ hμs hμd]
  rw [hfilt, Finset.sum_singleton, ha_top, one_smul]

/-- **Conditional Weyl Character Reduction (Invariant-Form Version)**: specializes
`weyl_character_formula_abstract` to any Mathlib `P.InvariantForm` positive on simple roots,
reducing `A(ρ) · χ = A(λ + ρ)` and `Δ · χ = A(λ + ρ)` to Weyl invariance, multiplicity `1` at `λ`,
the highest-weight cone condition, and the Casimir norm condition (`hnorm`). Discharged for actual
finite-dimensional irreducible modules of split `[LieAlgebra.IsKilling K L]` Lie algebras in
`FreudenthalMultiplicity.lean`. -/
theorem weyl_character_formula_of_invariantForm [Module.Finite K M] [Fintype P.weylGroup]
    {b : P.Base} (B : P.InvariantForm) (hB : ∀ i ∈ b.support, 0 < B.form (P.root i) (P.root i))
    {lam : M} (hlam : IsDominant b lam) {χ : AddMonoidAlgebra ℤ M} (hinv : IsWeylInvariant P χ) (hcoeff : χ.coeff lam = 1)
    (hsupp : ∀ ν ∈ χ.coeff.support, lam - ν ∈ NonnegSimpleCone b)
    (hnorm : ∀ μ ∈ (weylAlt P (weylRho b) * χ).coeff.support, IsStrictlyDominant b μ → B.form μ μ = B.form (lam + weylRho b) (lam + weylRho b)) :
    weylAlt P (weylRho b) * χ = weylAlt P (lam + weylRho b) ∧ weylDenom P b * χ = weylAlt P (lam + weylRho b) := by
  have hB_root : ∀ i ∈ b.support, ∃ c : K, 0 < c ∧ ∀ x, B.form (P.root i) x = c * P.coroot' i x :=
    fun i hi => ⟨B.form (P.root i) (P.root i) / 2, half_pos (hB i hi), fun x => by linarith [invariantForm_two_mul_root_apply B i x]⟩
  have hchar := weyl_character_formula_abstract B.form B.symm hB_root hlam hinv hcoeff hsupp hnorm
  exact ⟨hchar, by rwa [weylDenom_eq_weylAlt_weylRho b]⟩
end WeylCharacterFormula

/-! ### 4. Rank-1 (`A₁`) non-vacuity instantiation -/
section Rank1SanityCheck
/-- Concrete `A₁` root pairing over `ℚ` with roots `±2` and coroots `±1`. -/
noncomputable def a1RootPairing : RootPairing Bool ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap :=
    ⟨⟨fun _ _ h => by simpa using congrArg (fun g : ℚ →ₗ[ℚ] ℚ => g 1) h,
      fun f => ⟨f 1, LinearMap.ext fun y => by simp [mul_comm, show f y = y * f 1 by simpa [smul_eq_mul] using map_smul f y 1]⟩⟩,
     ⟨fun _ _ h => by simpa using congrArg (fun g : ℚ →ₗ[ℚ] ℚ => g 1) h,
      fun f => ⟨f 1, LinearMap.ext fun y => by simp [show f y = y * f 1 by simpa [smul_eq_mul] using map_smul f y 1]⟩⟩⟩
  root := ⟨fun b => if b then (2 : ℚ) else -2, fun a b => by cases a <;> cases b <;> norm_num⟩
  coroot := ⟨fun b => if b then (1 : ℚ) else -1, fun a b => by cases a <;> cases b <;> norm_num⟩
  root_coroot_two := fun b => show (if b then (2 : ℚ) else -2) * (if b then 1 else -1) = 2 by cases b <;> norm_num
  reflectionPerm := fun _ => ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  reflectionPerm_root := fun i j => show (if j then (2 : ℚ) else -2) - ((if j then 2 else -2) * (if i then 1 else -1)) * (if i then 2 else -2) = (if !j then 2 else -2) by cases i <;> cases j <;> norm_num
  reflectionPerm_coroot := fun i j => show (if j then (1 : ℚ) else -1) - ((if i then 2 else -2) * (if j then 1 else -1)) * (if i then 1 else -1) = (if !j then 1 else -1) by cases i <;> cases j <;> norm_num

private lemma a1_root (b : Bool) : a1RootPairing.root b = if b then (2 : ℚ) else -2 := rfl
private lemma a1_coroot (b : Bool) : a1RootPairing.coroot b = if b then (1 : ℚ) else -1 := rfl
private lemma a1_pair (x y : ℚ) : a1RootPairing.toLinearMap x y = x * y := rfl
instance : a1RootPairing.IsCrystallographic where
  exists_value i j := by
    cases i <;> cases j
    · exact ⟨2, by change (2 : ℚ) = a1RootPairing.toLinearMap _ _; simp [a1_pair, a1_root, a1_coroot]⟩
    · exact ⟨-2, by change (-2 : ℚ) = a1RootPairing.toLinearMap _ _; simp [a1_pair, a1_root, a1_coroot]⟩
    · exact ⟨-2, by change (-2 : ℚ) = a1RootPairing.toLinearMap _ _; simp [a1_pair, a1_root, a1_coroot]⟩
    · exact ⟨2, by change (2 : ℚ) = a1RootPairing.toLinearMap _ _; simp [a1_pair, a1_root, a1_coroot]⟩
instance : a1RootPairing.IsReduced where eq_or_eq_neg i j _ := by cases i <;> cases j <;> simp [a1_root]

/-- Simple root base `{true}` (`α = 2`) for `a1RootPairing`. -/
noncomputable def a1Base : a1RootPairing.Base where
  support := {true}
  linearIndepOn_root := by rw [Finset.coe_singleton, linearIndepOn_singleton_iff, a1_root]; norm_num
  linearIndepOn_coroot := by rw [Finset.coe_singleton, linearIndepOn_singleton_iff, a1_coroot]; norm_num
  root_mem_or_neg_mem i := by cases i <;> [right; left] <;> exact AddSubmonoid.subset_closure ⟨true, by simp, by simp [a1_root]⟩
  coroot_mem_or_neg_mem i := by cases i <;> [right; left] <;> exact AddSubmonoid.subset_closure ⟨true, by simp, by simp [a1_coroot]⟩

/-- Formal character `χ_n = ∑_{k=0}^n e^{n - 2k}` of the spin-`n/2` representation of `A₁`. -/
noncomputable def a1SpinChar (n : ℕ) : AddMonoidAlgebra ℤ ℚ := ∑ k ∈ Finset.range (n + 1), AddMonoidAlgebra.single ((n : ℚ) - 2 * (k : ℚ)) (1 : ℤ)
private lemma a1_posRoots : posRoots a1Base = {true} := by
  ext i; simp only [mem_posRoots, Finset.mem_singleton]; cases i
  · exact ⟨fun h => absurd h (not_isPos_reflectionPerm_self (by simp [a1Base] : true ∈ a1Base.support)), fun h => by cases h⟩
  · simp [a1Base.isPos_of_mem_support (by simp [a1Base] : true ∈ a1Base.support)]
private lemma a1_weylRho : weylRho a1Base = (1 : ℚ) := by unfold weylRho; rw [a1_posRoots, Finset.sum_singleton, a1_root]; norm_num
private lemma a1_weylGroup_smul (w : a1RootPairing.weylGroup) : (∀ x : ℚ, w • x = x) ∨ (∀ x : ℚ, w • x = -x) := by
  suffices ∀ g ∈ a1RootPairing.weylGroup, (∀ x : ℚ, g • x = x) ∨ (∀ x : ℚ, g • x = -x) from this w.1 w.2
  intro g hg; induction hg using RootPairing.weylGroup.induction with
  | mem i => right; intro x; cases i <;> (change x - (a1RootPairing.toLinearMap x (a1RootPairing.coroot _)) • a1RootPairing.root _ = -x; simp [a1_pair, a1_root, a1_coroot]; ring)
  | one => left; exact fun x => one_smul _ x
  | mul _ _ _ _ iha ihb => rcases iha with ha' | ha' <;> rcases ihb with hb' | hb' <;> [left; right; right; left] <;> (intro x; rw [mul_smul, hb', ha']; try rw [neg_neg])
/-- Non-vacuity check: `weyl_character_formula_of_invariantForm` applies to every spin-`n/2`
character of `A₁`, yielding both `A(ρ) · χ_n = A(n + ρ)` and `Δ · χ_n = A(n + ρ)`. -/
theorem a1_weyl_character_formula (n : ℕ) :
    letI : Finite a1RootPairing.weylGroup := finite_weylGroup (P := a1RootPairing)
    letI : Fintype a1RootPairing.weylGroup := Fintype.ofFinite a1RootPairing.weylGroup
    weylAlt a1RootPairing (weylRho a1Base) * a1SpinChar n = weylAlt a1RootPairing ((n : ℚ) + weylRho a1Base) ∧
      weylDenom a1RootPairing a1Base * a1SpinChar n = weylAlt a1RootPairing ((n : ℚ) + weylRho a1Base) := by
  have : Finite a1RootPairing.weylGroup := finite_weylGroup (P := a1RootPairing); let _ : Fintype a1RootPairing.weylGroup := Fintype.ofFinite a1RootPairing.weylGroup
  have hB : ∀ i ∈ a1Base.support, 0 < a1RootPairing.toInvariantForm.form (a1RootPairing.root i) (a1RootPairing.root i) :=
    fun i _ => a1RootPairing.rootForm_pos_of_ne_zero (Submodule.subset_span (mem_range_self i)) (a1RootPairing.ne_zero i)
  have hlam : IsDominant a1Base (n : ℚ) := fun i hi => by simp only [a1Base, Finset.mem_singleton] at hi; subst hi; change 0 ≤ (n : ℚ) * 1; positivity
  have hinv : IsWeylInvariant a1RootPairing (a1SpinChar n) := fun w => by
    unfold a1SpinChar; rw [map_sum]; rcases a1_weylGroup_smul w with hw | hw
    · exact Finset.sum_congr rfl fun k _ => by rw [weylAction_single, hw]
    · refine Finset.sum_bij (fun k _ => n - k) (fun k hk => Finset.mem_range.mpr (by omega))
        (fun k₁ hk₁ k₂ hk₂ heq => by have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
        (fun k hk => ⟨n - k, Finset.mem_range.mpr (by omega), by have := Finset.mem_range.mp hk; omega⟩)
        (fun k hk => by rw [weylAction_single, hw]; congr 1; rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]; ring)
  have hcoeff : (a1SpinChar n).coeff (n : ℚ) = 1 := by
    unfold a1SpinChar; rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single 0 (fun k _ hk0 => by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]; exact fun heq => hk0 (Nat.cast_eq_zero.mp (by linarith : (k : ℚ) = 0))) (fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h)]; simp
  have hsupp : ∀ ν ∈ (a1SpinChar n).coeff.support, (n : ℚ) - ν ∈ NonnegSimpleCone a1Base := by
    intro ν hν; unfold a1SpinChar at hν; rw [AddMonoidAlgebra.coeff_sum] at hν
    obtain ⟨k, _, hkn⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hν); rw [AddMonoidAlgebra.coeff_single] at hkn
    exact ⟨fun _ => (k : ℚ), fun _ _ => Nat.cast_nonneg k, by simp [a1Base, a1_root, Finset.mem_singleton.mp (Finsupp.support_single_subset hkn)]; ring⟩
  have hnorm : ∀ μ ∈ (weylAlt a1RootPairing (weylRho a1Base) * a1SpinChar n).coeff.support, IsStrictlyDominant a1Base μ →
      a1RootPairing.toInvariantForm.form μ μ = a1RootPairing.toInvariantForm.form ((n : ℚ) + weylRho a1Base) ((n : ℚ) + weylRho a1Base) := by
    intro μ hμ hstrict
    have hΔ : weylAlt a1RootPairing (weylRho a1Base) = AddMonoidAlgebra.single (1 : ℚ) (1 : ℤ) - AddMonoidAlgebra.single (-1 : ℚ) (1 : ℤ) := by
      rw [← weylDenom_eq_weylAlt_weylRho a1Base]; unfold weylDenom; rw [a1_weylRho, a1_posRoots, Finset.prod_singleton, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, one_mul, a1_root]; norm_num
    have hprod : weylAlt a1RootPairing (weylRho a1Base) * a1SpinChar n = AddMonoidAlgebra.single ((n : ℚ) + 1) (1 : ℤ) - AddMonoidAlgebra.single (-((n : ℚ) + 1)) (1 : ℤ) := by
      rw [hΔ, sub_mul]; unfold a1SpinChar; rw [Finset.mul_sum, Finset.mul_sum]; simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]; rw [Finset.sum_range_succ', Finset.sum_range_succ]
      rw [show ∑ k ∈ Finset.range n, AddMonoidAlgebra.single (1 + ((n : ℚ) - 2 * ((k + 1 : ℕ) : ℚ))) (1 : ℤ) = ∑ k ∈ Finset.range n, AddMonoidAlgebra.single (-1 + ((n : ℚ) - 2 * (k : ℚ))) (1 : ℤ) from Finset.sum_congr rfl fun k _ => by push_cast; ring_nf]
      push_cast; ring_nf
    rw [hprod, AddMonoidAlgebra.coeff_sub] at hμ; rcases Finset.mem_union.mp (Finsupp.support_sub hμ) with h1 | h2
    · rw [AddMonoidAlgebra.coeff_single] at h1; rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h1), a1_weylRho]
    · exfalso; rw [AddMonoidAlgebra.coeff_single] at h2
      have hgt : 0 < (-((n : ℚ) + 1)) * 1 := (Finset.mem_singleton.mp (Finsupp.support_single_subset h2)) ▸ hstrict true (by simp [a1Base]); linarith [Nat.cast_nonneg (α := ℚ) n]
  exact weyl_character_formula_of_invariantForm a1RootPairing.toInvariantForm hB hlam hinv hcoeff hsupp hnorm
end Rank1SanityCheck
end EverythingIsALie.Lie.WeylCharacterRing
