/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-!
# Weyl Dimension Expression, Weyl Alternation, and Freudenthal–Casimir Invariants

Pure-Mathlib development of the Weyl vector `ρ`, the Weyl alternation operator and denominator
polynomial in `AddMonoidAlgebra ℤ M`, and the Weyl dimension *expression* on any finite reduced
crystallographic `RootPairing` — proving its positivity and strict monotonicity on dominant
integral weights and evaluating dimensions, Casimir eigenvalues, and Dynkin indices across
classical and exceptional root systems (`A₁, A₂, A₄, D₅, G₂, F₄, E₆, E₇, E₈`).

This module provides root-system groundwork for the general Weyl character and dimension formulas,
which remain open at higher rank. The concrete representation link equating this expression to
actual irreducible representation dimensions and traces is proved for all `SU(2)` / `𝔰𝔩₂(ℂ)`
spin-`j` representations in `Lie/SU2SpinRepBridge.lean`.
-/

namespace EverythingIsALie.Lie.WeylDimension

open Function Set RootPairing

/-! ### 1. Positive roots and the Weyl vector `ρ` -/
section WeylVector
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}

lemma not_isPos_reflectionPerm_self {b : P.Base} {α : ι} (hα : α ∈ b.support) :
    ¬ b.IsPos (P.reflectionPerm α α) := by
  let := P.indexNeg; change ¬ b.IsPos (-α); rw [Base.IsPos.neg_iff_not]; exact not_not.mpr (b.isPos_of_mem_support hα)

variable [Fintype ι]
/-- The finite set of positive roots with respect to a base `b`. -/
noncomputable def posRoots (b : P.Base) : Finset ι := letI := Classical.decPred b.IsPos; Finset.univ.filter b.IsPos
@[simp] lemma mem_posRoots {b : P.Base} {i : ι} : i ∈ posRoots b ↔ b.IsPos i := by simp [posRoots]
lemma support_subset_posRoots (b : P.Base) : b.support ⊆ posRoots b := fun _ h => mem_posRoots.mpr (b.isPos_of_mem_support h)
/-- The Weyl vector `ρ = (1/2) ∑_{α ∈ Φ⁺} α`. -/
noncomputable def weylRho (b : P.Base) : M := (2 : K)⁻¹ • ∑ i ∈ posRoots b, P.root i
variable [P.IsCrystallographic] [P.IsReduced]
private lemma isPos_flip_of_isPos (b : P.Base) {i : ι} (hi : b.IsPos i) : b.flip.IsPos i := by
  generalize hN : (b.height i).natAbs = N
  induction N using Nat.strongRecOn generalizing i with
  | ind n ih =>
    obtain ⟨j, hj, hj'⟩ := hi.exists_mem_support_pos_pairingIn; rw [P.zero_lt_pairingIn_iff'] at hj'
    rcases eq_or_ne i j with rfl | hij; · exact b.flip.isPos_of_mem_support hj
    have hr := hi.reflectionPerm hj hij
    have hr_ne : P.reflectionPerm j i ≠ j := fun heq => not_isPos_reflectionPerm_self hj
      ((by simpa [P.reflectionPerm_self] using congrArg (P.reflectionPerm j) heq : i = _) ▸ hi)
    have hlt : (b.height (P.reflectionPerm j i)).natAbs < n := by
      have hroot : P.root (P.reflectionPerm j i) = P.root i + (-P.pairingIn ℤ i j) • P.root j := by
        rw [P.root_reflectionPerm, P.reflection_apply_root' ℤ, sub_eq_add_neg, neg_smul]
      have hht : b.height (P.reflectionPerm j i) < b.height i := by
        rw [b.height_add_zsmul hroot, b.height_one_of_mem_support hj, zsmul_eq_mul, Int.cast_id, mul_one]; lia
      have h1 := (b.isPos_iff').mp hr; have h2 := (b.isPos_iff').mp hi; lia
    simpa [P.reflectionPerm_self] using (ih _ hlt hr rfl).reflectionPerm (j := j) hj hr_ne

/-- A root is positive with respect to `b` iff its coroot is positive with respect to `b.flip`. -/
theorem isPos_flip_iff (b : P.Base) (i : ι) : b.flip.IsPos i ↔ b.IsPos i :=
  ⟨fun h => isPos_flip_of_isPos b.flip h, fun h => isPos_flip_of_isPos b h⟩
variable [DecidableEq ι]
/-- A simple reflection `s_α` negates `α` and permutes `Φ⁺ \ {α}` bijectively. -/
theorem simple_reflection_permutes_posRoots {b : P.Base} {α : ι} (hα : α ∈ b.support) :
    ¬ b.IsPos (P.reflectionPerm α α) ∧
      Set.BijOn (P.reflectionPerm α) ((posRoots b).erase α : Set ι) ((posRoots b).erase α : Set ι) := by
  have hnot := not_isPos_reflectionPerm_self hα
  have hmaps : Set.MapsTo (P.reflectionPerm α) ((posRoots b).erase α : Set ι) ((posRoots b).erase α : Set ι) := by
    intro i hi; simp only [Finset.mem_coe, Finset.mem_erase, mem_posRoots] at hi ⊢
    exact ⟨fun h => hnot ((by simpa [P.reflectionPerm_self] using congrArg (P.reflectionPerm α) h : i = _) ▸ hi.2),
      hi.2.reflectionPerm hα hi.1⟩
  exact ⟨hnot, hmaps, (P.reflectionPerm α).injective.injOn, fun i hi => ⟨P.reflectionPerm α i, hmaps hi, P.reflectionPerm_self α i⟩⟩

private lemma mem_erase_posRoots_iff_refl {b : P.Base} {α : ι} (hα : α ∈ b.support) (i : ι) :
    i ∈ (posRoots b).erase α ↔ P.reflectionPerm α i ∈ (posRoots b).erase α :=
  ⟨fun hi => (simple_reflection_permutes_posRoots hα).2.mapsTo hi,
    fun hi => by have h := (simple_reflection_permutes_posRoots hα).2.mapsTo hi; rwa [P.reflectionPerm_self] at h⟩
/-- Simple reflections act on `ρ` by `s_α(ρ) = ρ - α`. -/
theorem reflection_weylRho_simple {b : P.Base} {α : ι} (hα : α ∈ b.support) :
    P.reflection α (weylRho b) = weylRho b - P.root α := by
  have hsum : ∑ i ∈ (posRoots b).erase α, P.reflection α (P.root i) = ∑ i ∈ (posRoots b).erase α, P.root i := by
    simp_rw [← P.root_reflectionPerm]; exact Finset.sum_equiv (P.reflectionPerm α) (mem_erase_posRoots_iff_refl hα) (fun _ _ => rfl)
  have hrefl : P.reflection α (∑ i ∈ posRoots b, P.root i) = (∑ i ∈ posRoots b, P.root i) - (2 : K) • P.root α := by
    rw [← Finset.add_sum_erase (posRoots b) (fun i => P.root i) (support_subset_posRoots b hα),
      map_add, P.reflection_apply_self, map_sum, hsum, two_smul]; abel
  unfold weylRho; rw [map_smul, hrefl, smul_sub, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Fundamental identity `⟨ρ, α^∨⟩ = 1` for every simple root `α`. -/
theorem weylRho_pairing_simple {b : P.Base} {α : ι} (hα : α ∈ b.support) :
    P.toLinearMap (weylRho b) (P.coroot α) = 1 := by
  have h1 := reflection_weylRho_simple hα; rw [P.reflection_apply] at h1
  refine smul_left_injective K (P.ne_zero α) ?_; dsimp only; rw [one_smul]; exact sub_right_inj.mp h1
/-- Pairing `ρ` with any coroot yields its coroot height relative to `b.flip`. -/
theorem weylRho_pairing_eq_corootHeight (b : P.Base) (i : ι) :
    P.toLinearMap (weylRho b) (P.coroot i) = (b.flip.height i : K) := by
  obtain ⟨f, -, -, hf⟩ := b.flip.exists_root_eq_sum_int i
  have hcor : P.coroot i = ∑ α ∈ b.support, f α • P.coroot α := hf
  rw [b.flip.height_eq_sum hf, hcor, map_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun α hα => by rw [map_zsmul, weylRho_pairing_simple (b := b) hα, zsmul_eq_mul, mul_one]
/-- For every positive root `i ∈ Φ⁺`, `⟨ρ, α_i^∨⟩` equals its positive integer coroot height `≥ 1`. -/
theorem weylRho_pairing_pos_eq_height {b : P.Base} {i : ι} (hi : i ∈ posRoots b) :
    P.toLinearMap (weylRho b) (P.coroot i) = (b.flip.height i : K) ∧ 1 ≤ b.flip.height i :=
  ⟨weylRho_pairing_eq_corootHeight b i, by have h := (isPos_flip_iff b i).mpr (mem_posRoots.mp hi); rw [Base.isPos_iff] at h; lia⟩
end WeylVector

/-! ### 2. Formal character ring, Weyl sign, alternation, and denominator -/
section WeylAlternation
variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (P : RootPairing ι K M N)

/-- Every root reflection has determinant `-1` on a finite-dimensional weight space. -/
theorem det_reflection [Module.Finite K M] (i : ι) : LinearMap.det (P.reflection i).toLinearMap = -1 := by
  let L : Submodule K M := Submodule.span K {P.root i}; let H : Submodule K M := LinearMap.ker (P.coroot' i)
  have hcompl : IsCompl L H := ⟨by
    rw [Submodule.disjoint_def]; intro x hxL hxH; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
    rw [LinearMap.mem_ker, map_smul, P.root_coroot'_eq_pairing, P.pairing_same, smul_eq_mul, mul_eq_zero] at hxH
    rcases hxH with rfl | h2 <;> simp at *, by
    rw [codisjoint_iff, eq_top_iff]; intro x _
    exact (by abel : x = ((2 : K)⁻¹ * P.coroot' i x) • P.root i + (x - ((2 : K)⁻¹ * P.coroot' i x) • P.root i)) ▸
      Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) (by
        rw [LinearMap.mem_ker, map_sub, map_smul, P.root_coroot'_eq_pairing, P.pairing_same, smul_eq_mul]; field_simp; ring)⟩
  let e : (L × H) ≃ₗ[K] M := Submodule.prodEquivOfIsCompl L H hcompl
  have hconj : (P.reflection i).toLinearMap = e.toLinearMap ∘ₗ ((-LinearMap.id).prodMap LinearMap.id) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext; intro x; obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp a.2
    have ha : P.reflection i a.1 = -a.1 := by rw [← hc, map_smul, P.reflection_apply_self, smul_neg]
    have hb : P.reflection i b.1 = b.1 := by rw [P.reflection_apply, LinearMap.mem_ker.mp b.2, zero_smul, sub_zero]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply, LinearMap.neg_apply, LinearMap.id_coe, id_eq]
    change P.reflection i (a.1 + b.1) = (-a).1 + b.1; rw [map_add, ha, hb]; rfl
  let eL : K ≃ₗ[K] L := LinearEquiv.toSpanNonzeroSingleton K M (P.root i) (P.ne_zero i)
  rw [hconj, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    show (-LinearMap.id : L →ₗ[K] L) = eL.toLinearMap ∘ₗ (-LinearMap.id : K →ₗ[K] K) ∘ₗ eL.symm.toLinearMap by ext; simp,
    LinearMap.det_conj, LinearMap.det_ring]; simp

lemma det_weylGroup_eq_one_or_neg_one [Module.Finite K M] (w : P.weylGroup) :
    LinearMap.det (Equiv.weightHom P w.1).toLinearMap = 1 ∨ LinearMap.det (Equiv.weightHom P w.1).toLinearMap = -1 := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem i => right; exact det_reflection P i
  | one => left; exact LinearMap.det_id
  | mul x y _ _ ihx ihy =>
    rw [show (Equiv.weightHom P (x * y)).toLinearMap = (Equiv.weightHom P x).toLinearMap ∘ₗ (Equiv.weightHom P y).toLinearMap by ext; rfl,
      LinearMap.det_comp]
    rcases ihx with h1 | h1 <;> rcases ihy with h2 | h2 <;> [left; right; right; left] <;> (rw [h1, h2]; ring)

/-- The Weyl group sign character `ε(w) = det(w) ∈ {1, -1}`. -/
noncomputable def weylSign (w : P.weylGroup) : ℤ :=
  open Classical in if LinearMap.det (Equiv.weightHom P w.1).toLinearMap = 1 then 1 else -1
lemma weylSign_cast [Module.Finite K M] (w : P.weylGroup) :
    (weylSign P w : K) = LinearMap.det (Equiv.weightHom P w.1).toLinearMap := by
  unfold weylSign; rcases det_weylGroup_eq_one_or_neg_one P w with h | h
  · rw [h]; simp
  · rw [h]; simp [show (-1 : K) ≠ 1 from fun heq => two_ne_zero (by linear_combination -heq : (2 : K) = 0)]
lemma weylSign_mul [Module.Finite K M] (w₁ w₂ : P.weylGroup) : weylSign P (w₁ * w₂) = weylSign P w₁ * weylSign P w₂ := by
  apply Int.cast_injective (α := K); rw [Int.cast_mul, weylSign_cast, weylSign_cast, weylSign_cast,
    show (Equiv.weightHom P (w₁ * w₂).1).toLinearMap = (Equiv.weightHom P w₁.1).toLinearMap ∘ₗ (Equiv.weightHom P w₂.1).toLinearMap by ext; rfl,
    LinearMap.det_comp]
@[simp] lemma weylSign_ofIdx [Module.Finite K M] (i : ι) : weylSign P (weylGroup.ofIdx P i) = -1 := by
  apply Int.cast_injective (α := K); rw [weylSign_cast]; simpa [weylGroup.ofIdx] using det_reflection P i

/-- The Weyl alternation operator `A(μ) = ∑_{w ∈ W} ε(w) e^{w(μ)}` in `AddMonoidAlgebra ℤ M`. -/
noncomputable def weylAlt [Fintype P.weylGroup] (μ : M) : AddMonoidAlgebra ℤ M :=
  ∑ w : P.weylGroup, weylSign P w • AddMonoidAlgebra.single (w • μ) (1 : ℤ)
/-- Skew-symmetry of the Weyl alternator under every root reflection. -/
theorem weylAlt_refl [Module.Finite K M] [Fintype P.weylGroup] (α : ι) (μ : M) :
    weylAlt P (P.reflection α μ) = - weylAlt P μ := by
  unfold weylAlt; let s : P.weylGroup := weylGroup.ofIdx P α
  simp_rw [show ∀ w : P.weylGroup, w • P.reflection α μ = (w * s) • μ from fun w => by rw [mul_smul]; rfl]
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_equiv (Equiv.mulRight s) (fun _ => by simp) fun w _ => ?_
  change weylSign P w • AddMonoidAlgebra.single ((w * s) • μ) 1 = -(weylSign P (w * s) • AddMonoidAlgebra.single ((w * s) • μ) 1)
  rw [weylSign_mul, weylSign_ofIdx, mul_neg_one, neg_smul, neg_neg]
/-- The Weyl alternator vanishes on every reflection hyperplane `⟨μ, α^∨⟩ = 0`. -/
theorem weylAlt_eq_zero_of_orthogonal [Module.Finite K M] [Fintype P.weylGroup]
    {α : ι} {μ : M} (h : P.toLinearMap μ (P.coroot α) = 0) : weylAlt P μ = 0 := by
  have hfix : P.reflection α μ = μ := by
    rw [P.reflection_apply]; change μ - (P.toLinearMap μ (P.coroot α)) • P.root α = μ; rw [h, zero_smul, sub_zero]
  have hneg : weylAlt P μ = -weylAlt P μ := by simpa [hfix] using weylAlt_refl P α μ
  ext m; have hm := congrArg (fun f : AddMonoidAlgebra ℤ M => f.coeff m) hneg
  simp only [AddMonoidAlgebra.coeff_neg, AddMonoidAlgebra.coeff_zero, Finsupp.neg_apply, Finsupp.zero_apply] at hm ⊢; omega
/-- The Weyl denominator polynomial `Δ = e^ρ ∏_{α ∈ Φ⁺} (1 - e^{-α})` in `AddMonoidAlgebra ℤ M`. -/
noncomputable def weylDenom [Fintype ι] (b : P.Base) : AddMonoidAlgebra ℤ M :=
  AddMonoidAlgebra.single (weylRho b) (1 : ℤ) * ∏ i ∈ posRoots b, (1 - AddMonoidAlgebra.single (-P.root i) (1 : ℤ))
/-- Every simple reflection negates the Weyl denominator polynomial: `s_α(Δ) = -Δ`. -/
theorem weylDenom_refl [Fintype ι] [DecidableEq ι] [P.IsCrystallographic] [P.IsReduced]
    {b : P.Base} {α : ι} (hα : α ∈ b.support) :
    AddMonoidAlgebra.domCongr ℤ ℤ (P.reflection α).toAddEquiv (weylDenom P b) = -weylDenom P b := by
  let s := AddMonoidAlgebra.domCongr ℤ ℤ (P.reflection α).toAddEquiv
  have hsingle (x : M) : s (AddMonoidAlgebra.single x (1 : ℤ)) = AddMonoidAlgebra.single (P.reflection α x) (1 : ℤ) :=
    AddMonoidAlgebra.domCongr_single _ x 1
  have hprod_rest : ∏ i ∈ (posRoots b).erase α, (1 - AddMonoidAlgebra.single (P.reflection α (-P.root i)) (1 : ℤ)) =
      ∏ i ∈ (posRoots b).erase α, (1 - AddMonoidAlgebra.single (-P.root i) (1 : ℤ)) := by
    simp_rw [map_neg, ← P.root_reflectionPerm]
    exact Finset.prod_equiv (P.reflectionPerm α) (mem_erase_posRoots_iff_refl hα) (fun _ _ => rfl)
  have hfactor : AddMonoidAlgebra.single (-P.root α) (1 : ℤ) * (1 - AddMonoidAlgebra.single (P.root α) (1 : ℤ)) =
      -(1 - AddMonoidAlgebra.single (-P.root α) (1 : ℤ)) := by
    rw [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one]
    change AddMonoidAlgebra.single (-P.root α) (1 : ℤ) - (1 : AddMonoidAlgebra ℤ M) = _; abel
  unfold weylDenom; change s (AddMonoidAlgebra.single (weylRho b) 1 * ∏ i ∈ posRoots b, (1 - AddMonoidAlgebra.single (-P.root i) 1)) = _
  rw [← Finset.mul_prod_erase _ _ (support_subset_posRoots b hα), map_mul, map_mul, map_sub, map_one, map_prod]
  simp_rw [map_sub, map_one, hsingle]
  rw [hprod_rest, reflection_weylRho_simple hα, map_neg, P.reflection_apply_self, neg_neg, sub_eq_add_neg,
    show AddMonoidAlgebra.single (weylRho b + -P.root α) (1 : ℤ) =
      AddMonoidAlgebra.single (weylRho b) 1 * AddMonoidAlgebra.single (-P.root α) 1 by rw [AddMonoidAlgebra.single_mul_single, mul_one],
    mul_assoc (AddMonoidAlgebra.single (weylRho b) 1), ← mul_assoc (AddMonoidAlgebra.single (-P.root α) 1), hfactor]; ring
end WeylAlternation

/-! ### 3. Weyl dimension expression, positivity, and strict monotonicity -/
section WeylDim
variable {ι K M N : Type*} [Fintype ι] [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {P : RootPairing ι K M N} [P.IsCrystallographic] [P.IsReduced]

/-- A weight `μ` is dominant integral if `⟨μ, α^∨⟩ ∈ ℕ` for every simple root `α`. -/
def IsDominantIntegral (b : P.Base) (μ : M) : Prop := ∀ α ∈ b.support, ∃ n : ℕ, P.toLinearMap μ (P.coroot α) = (n : K)
/-- The Weyl dimension *expression* `∏_{α ∈ Φ⁺} ⟨μ + ρ, α^∨⟩ / ⟨ρ, α^∨⟩`.
Proved positive and strictly monotone on dominant integral weights below (groundwork for the
general Weyl character and dimension formulas; proved equal to the actual irreducible dimension
for all `𝔰𝔩₂(ℂ)` spin-`j` representations in `Lie/SU2SpinRepBridge.lean`). -/
noncomputable def weylDim (b : P.Base) (μ : M) : K :=
  ∏ i ∈ posRoots b, (P.toLinearMap (μ + weylRho b) (P.coroot i)) / (P.toLinearMap (weylRho b) (P.coroot i))

lemma dominantIntegral_pairing_pos_nat {b : P.Base} {μ : M} (hμ : IsDominantIntegral b μ)
    {i : ι} (hi : i ∈ posRoots b) : ∃ m : ℕ, P.toLinearMap μ (P.coroot i) = (m : K) := by
  obtain ⟨f, -, hf | hf⟩ := b.flip.exists_root_eq_sum_nat_or_neg i
  · choose n hn using hμ; refine ⟨∑ α ∈ b.support.attach, f α.1 * n α.1 α.2, ?_⟩
    have hcor : P.coroot i = ∑ α ∈ b.support, f α • P.coroot α := hf
    rw [hcor, map_sum, ← Finset.sum_attach b.support, Nat.cast_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_nsmul, hn α.1 α.2, nsmul_eq_mul, Nat.cast_mul]
  · exfalso; have hpos : 0 < b.flip.height i := (isPos_flip_iff b i).mpr (mem_posRoots.mp hi)
    have hcor : P.flip.root i = ∑ α ∈ b.flip.support, (-(f α : ℤ)) • P.flip.root α := by
      rw [hf, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun α _ => by rw [neg_smul, natCast_zsmul]
    rw [b.flip.height_eq_sum hcor] at hpos
    have hle : ∑ α ∈ b.flip.support, (-(f α : ℤ)) ≤ 0 := Finset.sum_nonpos fun _ _ => by lia
    lia

variable [DecidableEq ι]
/-- The trivial representation (`μ = 0`) has dimension `1`. -/
theorem weylDim_zero (b : P.Base) : weylDim b 0 = 1 :=
  Finset.prod_eq_one fun _ hi => by obtain ⟨heq, hge⟩ := weylRho_pairing_pos_eq_height hi; rw [zero_add, div_self (heq ▸ Int.cast_ne_zero.mpr (by lia))]

/-- For any dominant integral weight `μ`, `weylDim b μ ≠ 0`. -/
theorem weylDim_ne_zero_of_dominantIntegral {b : P.Base} {μ : M} (hμ : IsDominantIntegral b μ) : weylDim b μ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i hi => div_ne_zero (by
    obtain ⟨m, hm⟩ := dominantIntegral_pairing_pos_nat hμ hi; obtain ⟨hρ, hge⟩ := weylRho_pairing_pos_eq_height hi
    rw [map_add, LinearMap.add_apply, hm, hρ]
    have hcast : ((m : ℤ) + b.flip.height i : K) ≠ 0 := by exact_mod_cast (by lia : (m : ℤ) + b.flip.height i ≠ 0)
    simpa using hcast) (by obtain ⟨hρ, hge⟩ := weylRho_pairing_pos_eq_height hi; exact hρ ▸ Int.cast_ne_zero.mpr (by lia))

section OrderedField
variable {F M' N' : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [AddCommGroup M'] [Module F M'] [AddCommGroup N'] [Module F N']
  {Q : RootPairing ι F M' N'} [Q.IsCrystallographic] [Q.IsReduced]

private lemma weylRho_pairing_pos_pos {b : Q.Base} {i : ι} (hi : i ∈ posRoots b) :
    (0 : F) < Q.toLinearMap (weylRho b) (Q.coroot i) := by
  obtain ⟨hρ, hge⟩ := weylRho_pairing_pos_eq_height hi; rw [hρ]; exact Int.cast_pos.mpr (by lia)

/-- Over an ordered field (`ℚ`, `ℝ`), every dominant integral weight has `1 ≤ weylDim b μ`. -/
theorem one_le_weylDim_of_dominantIntegral {b : Q.Base} {μ : M'} (hμ : IsDominantIntegral b μ) : 1 ≤ weylDim b μ :=
  Finset.one_le_prod fun _ hi => by
    obtain ⟨m, hm⟩ := dominantIntegral_pairing_pos_nat hμ hi
    rw [one_le_div (weylRho_pairing_pos_pos hi), map_add, LinearMap.add_apply, hm]; linarith [Nat.cast_nonneg (α := F) m]
/-- Over an ordered field (`ℚ`, `ℝ`), every dominant integral weight has `0 < weylDim b μ`. -/
theorem weylDim_pos_of_dominantIntegral {b : Q.Base} {μ : M'} (hμ : IsDominantIntegral b μ) : 0 < weylDim b μ :=
  lt_of_lt_of_le zero_lt_one (one_le_weylDim_of_dominantIntegral hμ)
/-- Adding a nonzero dominant integral weight strictly increases `weylDim`. -/
theorem weylDim_lt_add_of_dominantIntegral [Q.IsRootSystem] {b : Q.Base} {μ ν : M'}
    (hμ : IsDominantIntegral b μ) (hν : IsDominantIntegral b ν) (hν0 : ν ≠ 0) : weylDim b μ < weylDim b (μ + ν) := by
  have hex : ∃ α ∈ b.support, 0 < Q.toLinearMap ν (Q.coroot α) := by
    by_contra! hall; apply hν0; apply Q.toPerfPair.injective
    refine LinearMap.ext_on_range (IsRootSystem.span_coroot_eq_top (P := Q)) fun i => ?_
    obtain ⟨f, -, -, hf⟩ := b.flip.exists_root_eq_sum_int i; have hcor : Q.coroot i = ∑ α ∈ b.support, f α • Q.coroot α := hf
    simp only [map_zero, LinearMap.zero_apply]; change Q.toLinearMap ν (Q.coroot i) = 0
    rw [hcor, map_sum]; refine Finset.sum_eq_zero fun α hα => ?_
    obtain ⟨n, hn⟩ := hν α hα; rw [map_zsmul, hn, le_antisymm (hn ▸ hall α hα) (Nat.cast_nonneg n), smul_zero]
  obtain ⟨α₀, hα₀, hα₀_pos⟩ := hex
  have hadd (i : ι) : Q.toLinearMap (μ + ν + weylRho b) (Q.coroot i) =
      Q.toLinearMap (μ + weylRho b) (Q.coroot i) + Q.toLinearMap ν (Q.coroot i) := by rw [add_right_comm, map_add, LinearMap.add_apply]
  refine Finset.prod_lt_prod (fun i hi => ?_) (fun i hi => ?_) ⟨α₀, support_subset_posRoots b hα₀, ?_⟩
  · obtain ⟨m, hm⟩ := dominantIntegral_pairing_pos_nat hμ hi; rw [map_add, LinearMap.add_apply, hm]
    exact div_pos (by linarith [Nat.cast_nonneg (α := F) m, weylRho_pairing_pos_pos hi]) (weylRho_pairing_pos_pos hi)
  · obtain ⟨n, hn⟩ := dominantIntegral_pairing_pos_nat hν hi; rw [hadd, hn]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := F) n]) (weylRho_pairing_pos_pos hi).le
  · rw [hadd]; exact div_lt_div_of_pos_right (by linarith) (weylRho_pairing_pos_pos (support_subset_posRoots b hα₀))
end OrderedField
end WeylDim

/-! ### 4. Computable Euclidean Weyl dimension, Casimir, Dynkin index, and verified evaluations -/
section Computable
def vecDot {R : Type*} [CommRing R] (u v : List R) : R := (u.zipWith (· * ·) v).sum
def vecAdd {R : Type*} [Add R] (u v : List R) : List R := u.zipWith (· + ·) v
def vecSub {R : Type*} [Sub R] (u v : List R) : List R := u.zipWith (· - ·) v
def vecScale {R : Type*} [Mul R] (c : R) (u : List R) : List R := u.map (c * ·)
def vecSum {R : Type*} [Add R] [Zero R] (d : ℕ) (xs : List (List R)) : List R := xs.foldl vecAdd (List.replicate d 0)
def rhoFromPos (pos : List (List ℚ)) : List ℚ := match pos with | [] => [] | v :: _ => vecScale (2 : ℚ)⁻¹ (vecSum v.length pos)
def corootPair (v α : List ℚ) : ℚ := 2 * vecDot v α / vecDot α α
def weylDimFromPosRoots (pos : List (List ℚ)) (lam : List ℚ) : ℚ :=
  let rho := rhoFromPos pos; (pos.map fun α => corootPair (vecAdd lam rho) α / corootPair rho α).prod
def casimirVal (pos : List (List ℚ)) (lam : List ℚ) : ℚ := vecDot lam (vecAdd lam (vecScale 2 (rhoFromPos pos)))
def dynkinIndex (pos : List (List ℚ)) (dimG : ℚ) (lam : List ℚ) : ℚ := weylDimFromPosRoots pos lam * casimirVal pos lam / (2 * dimG)

private lemma zipWith_ofFn {d : ℕ} (op : ℚ → ℚ → ℚ) (u v : Fin d → ℚ) :
    List.zipWith op (List.ofFn u) (List.ofFn v) = List.ofFn (fun i => op (u i) (v i)) := List.ext_getElem (by simp) fun _ _ _ => by simp
private lemma foldl_vecAdd_ofFn {ι : Type*} {d : ℕ} (f : ι → Fin d → ℚ) :
    ∀ (l : List ι) (acc : Fin d → ℚ), (l.map fun i => List.ofFn (f i)).foldl vecAdd (List.ofFn acc) = List.ofFn (acc + (l.map f).sum)
  | [], _ => by simp
  | a :: t, acc => by
    simp only [List.map_cons, List.foldl_cons, List.sum_cons]
    rw [show vecAdd (List.ofFn acc) (List.ofFn (f a)) = List.ofFn (acc + f a) from zipWith_ofFn (· + ·) acc (f a),
      foldl_vecAdd_ofFn f t (acc + f a), add_assoc]

/-- Exact agreement between `weylDimFromPosRoots` and the abstract `RootPairing` expression `weylDim`. -/
theorem weylDimFromPosRoots_eq_weylDim {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {P : RootPairing ι ℚ (Fin d → ℚ) (Fin d → ℚ)} [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (hpair : ∀ (x : Fin d → ℚ) (i : ι),
      P.toLinearMap x (P.coroot i) = 2 * dotProduct x (P.root i) / dotProduct (P.root i) (P.root i))
    (l : List ι) (hnodup : l.Nodup) (hmem : ∀ i, i ∈ l ↔ i ∈ posRoots b) (lam : Fin d → ℚ) :
    weylDimFromPosRoots (l.map fun i => List.ofFn (P.root i)) (List.ofFn lam) = weylDim b lam := by
  have htoFinset : l.toFinset = posRoots b := by ext i; simp [hmem]
  cases l with
  | nil => simp [weylDimFromPosRoots, weylDim, (by simpa using htoFinset.symm : posRoots b = ∅)]
  | cons a t =>
    have hsum : (List.map (fun i => P.root i) (a :: t)).sum = ∑ i ∈ posRoots b, P.root i := by rw [← htoFinset, ← List.sum_toFinset _ hnodup]
    have hrho : rhoFromPos ((a :: t).map fun i => List.ofFn (P.root i)) = List.ofFn (weylRho b) := by
      rw [List.map_cons]; simp only [rhoFromPos, List.length_ofFn]
      change vecScale (2 : ℚ)⁻¹ (((a :: t).map fun i => List.ofFn (P.root i)).foldl vecAdd (List.replicate d 0)) = _
      rw [show List.replicate d (0 : ℚ) = List.ofFn (0 : Fin d → ℚ) from List.ext_getElem (by simp) fun _ _ _ => by simp,
        foldl_vecAdd_ofFn, zero_add, hsum]; unfold vecScale weylRho; rw [List.map_ofFn]; rfl
    dsimp only [weylDimFromPosRoots, weylDim]
    rw [hrho, ← htoFinset, List.prod_toFinset _ hnodup]; congr 1; rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
    have hdot (u v : Fin d → ℚ) : vecDot (List.ofFn u) (List.ofFn v) = dotProduct u v := by unfold vecDot dotProduct; rw [zipWith_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, show vecAdd (List.ofFn lam) (List.ofFn (weylRho b)) = List.ofFn (lam + weylRho b) from
      zipWith_ofFn (· + ·) lam (weylRho b), corootPair, hdot, hpair]

/-! #### Integer-scaled evaluator & root system generators (zero lookup tables) -/
def toRatVec (s : ℚ) (u : List ℤ) : List ℚ := u.map fun (z : ℤ) => (z : ℚ) / s
def twoRhoZ (posZ : List (List ℤ)) : List ℤ := vecSum (posZ.head?.map List.length |>.getD 0) posZ
def weylNumZ (posZ : List (List ℤ)) (s : ℤ) (lamZ : List ℤ) : ℤ :=
  (posZ.map fun α => vecDot (vecAdd (vecScale 4 lamZ) (vecScale s (twoRhoZ posZ))) α).prod
def weylDenZ (posZ : List (List ℤ)) (s : ℤ) : ℤ := (posZ.map fun α => vecDot (vecScale s (twoRhoZ posZ)) α).prod
def casimirNumZ (posZ : List (List ℤ)) (s : ℤ) (lamZ : List ℤ) : ℤ := vecDot lamZ (vecAdd (vecScale 2 lamZ) (vecScale s (twoRhoZ posZ)))

private lemma vecDot_toRatVec (s₁ s₂ : ℚ) :
    ∀ u v : List ℤ, vecDot (toRatVec s₁ u) (toRatVec s₂ v) = ((vecDot (R := ℤ) u v : ℤ) : ℚ) / (s₁ * s₂)
  | [], _ => by simp [vecDot, toRatVec] | _ :: _, [] => by simp [vecDot, toRatVec]
  | a :: u, b :: v => by
    simp only [toRatVec, List.map_cons, vecDot, List.zipWith_cons_cons, List.sum_cons]
    have ih := vecDot_toRatVec s₁ s₂ u v; unfold vecDot toRatVec at ih; rw [ih, Int.cast_add, Int.cast_mul, add_div, div_mul_div_comm]
private lemma vecAdd_toRatVec (s : ℚ) : ∀ u v : List ℤ, vecAdd (toRatVec s u) (toRatVec s v) = toRatVec s (vecAdd u v)
  | [], _ => rfl | _ :: _, [] => rfl | _ :: _, _ :: _ => by simp [vecAdd, toRatVec, ← add_div]
private lemma foldl_vecAdd_toRatVec (s : ℚ) :
    ∀ (xs : List (List ℤ)) (acc : List ℤ), (xs.map (toRatVec s)).foldl vecAdd (toRatVec s acc) = toRatVec s (xs.foldl vecAdd acc)
  | [], _ => rfl | _ :: t, _ => by simp [vecAdd_toRatVec, foldl_vecAdd_toRatVec s t]
private lemma toRatVec_scaleZ {s c : ℚ} (hc : c ≠ 0) (k : ℤ) (hk : (k : ℚ) = c) (u : List ℤ) :
    toRatVec s u = toRatVec (c * s) (vecScale k u) := by
  simp only [toRatVec, vecScale, List.map_map]; exact List.map_congr_left fun z _ => by simp only [Function.comp_apply, Int.cast_mul, hk]; field_simp
private lemma list_prod_div {α : Type*} (f g : α → ℤ) :
    ∀ l : List α, (l.map fun x => (f x : ℚ) / (g x : ℚ)).prod = ((l.map f).prod : ℚ) / ((l.map g).prod : ℚ)
  | [] => by simp | _ :: t => by simp [list_prod_div f g t, div_mul_div_comm]
private lemma rhoFromPos_toRatVec {posZ : List (List ℤ)} (hne : posZ ≠ []) :
    rhoFromPos (posZ.map (toRatVec 2)) = toRatVec 4 (twoRhoZ posZ) := by
  cases posZ with | nil => exact absurd rfl hne | cons v t =>
    simp only [List.map_cons, rhoFromPos, twoRhoZ, vecSum]
    change vecScale (2 : ℚ)⁻¹ (((v :: t).map (toRatVec 2)).foldl vecAdd (List.replicate (toRatVec 2 v).length 0)) = _
    rw [show (toRatVec 2 v).length = v.length from List.length_map _,
      show List.replicate v.length (0 : ℚ) = toRatVec 2 (List.replicate v.length 0) by simp [toRatVec], foldl_vecAdd_toRatVec 2 (v :: t)]
    simp only [vecScale, toRatVec, List.map_map]; exact List.map_congr_left fun z _ => by simp; ring
private theorem weylDimFromPosRoots_eq_div {posZ : List (List ℤ)} (hne : posZ ≠ [])
    {s : ℤ} (hs : s ≠ 0) (lamZ : List ℤ) (hα : ∀ α ∈ posZ, vecDot α α ≠ 0) :
    weylDimFromPosRoots (posZ.map (toRatVec 2)) (toRatVec (s : ℚ) lamZ) = (weylNumZ posZ s lamZ : ℚ) / (weylDenZ posZ s : ℚ) := by
  have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs
  have hlam := toRatVec_scaleZ (s := (s : ℚ)) (c := 4) (by norm_num) 4 (by norm_num) lamZ
  have hrho' : toRatVec 4 (twoRhoZ posZ) = toRatVec (4 * (s : ℚ)) (vecScale s (twoRhoZ posZ)) := by rw [mul_comm (4 : ℚ)]; exact toRatVec_scaleZ hsQ s rfl (twoRhoZ posZ)
  dsimp only [weylDimFromPosRoots]; rw [rhoFromPos_toRatVec hne, List.map_map]
  have hmap : (posZ.map ((fun α => corootPair (vecAdd (toRatVec (s : ℚ) lamZ) (toRatVec 4 (twoRhoZ posZ))) α /
        corootPair (toRatVec 4 (twoRhoZ posZ)) α) ∘ toRatVec 2)) =
      posZ.map (fun α => ((vecDot (R := ℤ) (vecAdd (vecScale 4 lamZ) (vecScale s (twoRhoZ posZ))) α : ℤ) : ℚ) /
        ((vecDot (R := ℤ) (vecScale s (twoRhoZ posZ)) α : ℤ) : ℚ)) :=
    List.map_congr_left fun α hαm => by
      simp only [Function.comp_apply, corootPair]; rw [hlam, hrho', vecAdd_toRatVec, vecDot_toRatVec, vecDot_toRatVec, vecDot_toRatVec]
      field_simp [Int.cast_ne_zero.mpr (hα α hαm), hsQ]
  rw [hmap, list_prod_div]; rfl
private theorem casimirVal_eq_div {posZ : List (List ℤ)} (hne : posZ ≠ []) {s : ℤ} (hs : s ≠ 0) (lamZ : List ℤ) :
    casimirVal (posZ.map (toRatVec 2)) (toRatVec (s : ℚ) lamZ) = (casimirNumZ posZ s lamZ : ℚ) / ((2 * s * s : ℤ) : ℚ) := by
  have hsQ : (s : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hs; unfold casimirVal casimirNumZ; rw [rhoFromPos_toRatVec hne]
  have h2rho : vecScale 2 (toRatVec 4 (twoRhoZ posZ)) = toRatVec 2 (twoRhoZ posZ) := by
    simp only [vecScale, toRatVec, List.map_map]; exact List.map_congr_left fun z _ => by simp; ring
  have h1 := toRatVec_scaleZ (s := (s : ℚ)) (c := 2) (by norm_num) 2 (by norm_num) lamZ
  have h2 : toRatVec 2 (twoRhoZ posZ) = toRatVec (2 * (s : ℚ)) (vecScale s (twoRhoZ posZ)) := by rw [mul_comm (2 : ℚ)]; exact toRatVec_scaleZ hsQ s rfl (twoRhoZ posZ)
  rw [h2rho]; conv_lhs => arg 2; rw [h1, h2, vecAdd_toRatVec]
  rw [vecDot_toRatVec, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]; ring
private lemma weylDim_eq_of_check {posZ : List (List ℤ)} {s : ℤ} {lamZ : List ℤ} {D : ℤ}
    (h : (!posZ.isEmpty && s != 0 && posZ.all (fun α => vecDot α α != 0) && weylDenZ posZ s != 0 && weylNumZ posZ s lamZ == D * weylDenZ posZ s) = true) :
    weylDimFromPosRoots (posZ.map (toRatVec 2)) (toRatVec (s : ℚ) lamZ) = (D : ℚ) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hne, hs⟩, hα⟩, hden⟩, hnum⟩ := h
  rw [weylDimFromPosRoots_eq_div hne hs lamZ hα, hnum, Int.cast_mul, mul_div_cancel_right₀ _ (Int.cast_ne_zero.mpr hden)]
private lemma dynkin_eq_of_check {posZ : List (List ℤ)} {dimG s : ℤ} {lamZ : List ℤ} {p q : ℤ}
    (h : (!posZ.isEmpty && s != 0 && dimG != 0 && q != 0 && posZ.all (fun α => vecDot α α != 0) && weylDenZ posZ s != 0 &&
      weylNumZ posZ s lamZ * casimirNumZ posZ s lamZ * q == p * (weylDenZ posZ s * (2 * s * s) * (2 * dimG))) = true) :
    dynkinIndex (posZ.map (toRatVec 2)) (dimG : ℚ) (toRatVec (s : ℚ) lamZ) = (p : ℚ) / (q : ℚ) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hne, hs⟩, hdim⟩, hq⟩, hα⟩, hden⟩, heq⟩ := h
  unfold dynkinIndex; rw [weylDimFromPosRoots_eq_div hne hs lamZ hα, casimirVal_eq_div hne hs lamZ]
  have heqQ : ((weylNumZ posZ s lamZ * casimirNumZ posZ s lamZ * q : ℤ) : ℚ) = ((p * (weylDenZ posZ s * (2 * s * s) * (2 * dimG)) : ℤ) : ℚ) := congrArg Int.cast heq
  push_cast at heqQ ⊢; field_simp [Int.cast_ne_zero.mpr hden, Int.cast_ne_zero.mpr hs, Int.cast_ne_zero.mpr hdim, Int.cast_ne_zero.mpr hq]; linear_combination heqQ

private def basisVecZ (d i : ℕ) : List ℤ := (List.range d).map fun j => if j = i then 2 else 0
private def signTuplesZ : ℕ → List (List ℤ) | 0 => [[]] | k + 1 => (signTuplesZ k).flatMap fun t => [1 :: t, (-1) :: t]
def posRootsAZ (n : ℕ) : List (List ℤ) :=
  (List.range (n + 1)).flatMap fun i => ((List.range (n + 1)).filter (i < ·)).map fun j => vecSub (basisVecZ (n + 1) i) (basisVecZ (n + 1) j)
def posRootsDZ (n : ℕ) : List (List ℤ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i < ·)).flatMap fun j => [vecSub (basisVecZ n i) (basisVecZ n j), vecAdd (basisVecZ n i) (basisVecZ n j)]
def posRootsG2Z : List (List ℤ) := [[2, -2, 0], [-4, 2, 2], [-2, 0, 2], [0, -2, 2], [2, -4, 2], [-2, -2, 4]]
def posRootsF4Z : List (List ℤ) := posRootsDZ 4 ++ (List.range 4).map (basisVecZ 4) ++ (signTuplesZ 3).map (1 :: ·)
def posRootsE8Z : List (List ℤ) := posRootsDZ 8 ++ ((signTuplesZ 7).filter fun s => s.prod == 1).map (1 :: ·)
def posRootsE7Z : List (List ℤ) := posRootsE8Z.filter fun α => vecDot α [1, 1, 0, 0, 0, 0, 0, 0] == 0
def posRootsE6Z : List (List ℤ) := posRootsE8Z.filter fun α => vecDot α [1, -1, 0, 0, 0, 0, 0, 0] == 0 && vecDot α [0, 1, -1, 0, 0, 0, 0, 0] == 0
abbrev posRootsA (n : ℕ) : List (List ℚ) := (posRootsAZ n).map (toRatVec 2)
abbrev posRootsD (n : ℕ) : List (List ℚ) := (posRootsDZ n).map (toRatVec 2)
abbrev posRootsG2 : List (List ℚ) := posRootsG2Z.map (toRatVec 2)
abbrev posRootsF4 : List (List ℚ) := posRootsF4Z.map (toRatVec 2)
abbrev posRootsE6 : List (List ℚ) := posRootsE6Z.map (toRatVec 2)
abbrev posRootsE7 : List (List ℚ) := posRootsE7Z.map (toRatVec 2)
abbrev posRootsE8 : List (List ℚ) := posRootsE8Z.map (toRatVec 2)

/-! #### Symbolic dimension evaluations (`A₁`, `A₂`), concrete dimensions, and Dynkin indices -/
theorem weylDim_A1 (n : ℕ) : weylDimFromPosRoots (posRootsA 1) [(n : ℚ) / 2, -(n : ℚ) / 2] = (n : ℚ) + 1 := by
  have h : posRootsAZ 1 = [[2, -2]] := by decide
  simp [posRootsA, h, toRatVec, weylDimFromPosRoots, rhoFromPos, vecSum, vecScale, vecAdd, corootPair, vecDot]; ring
theorem weylDim_A2 (p q : ℕ) :
    weylDimFromPosRoots (posRootsA 2) [(2 * (p : ℚ) + q) / 3, (-(p : ℚ) + q) / 3, (-(p : ℚ) - 2 * q) / 3] =
      ((p : ℚ) + 1) * ((q : ℚ) + 1) * ((p : ℚ) + (q : ℚ) + 2) / 2 := by
  have h : posRootsAZ 2 = [[2, -2, 0], [2, 0, -2], [0, 2, -2]] := by decide
  simp [posRootsA, h, toRatVec, weylDimFromPosRoots, rhoFromPos, vecSum, vecScale, vecAdd, corootPair, vecDot]; ring

theorem weylDim_A4_fund : weylDimFromPosRoots (posRootsA 4) (toRatVec 5 [4, -1, -1, -1, -1]) = 5 := weylDim_eq_of_check (by decide)
theorem weylDim_A4_antisym : weylDimFromPosRoots (posRootsA 4) (toRatVec 5 [3, 3, -2, -2, -2]) = 10 := weylDim_eq_of_check (by decide)
theorem weylDim_A4_adj : weylDimFromPosRoots (posRootsA 4) (toRatVec 1 [1, 0, 0, 0, -1]) = 24 := weylDim_eq_of_check (by decide)
theorem weylDim_D5_vec : weylDimFromPosRoots (posRootsD 5) (toRatVec 1 [1, 0, 0, 0, 0]) = 10 := weylDim_eq_of_check (by decide)
theorem weylDim_D5_spinor : weylDimFromPosRoots (posRootsD 5) (toRatVec 2 [1, 1, 1, 1, 1]) = 16 := weylDim_eq_of_check (by decide)
theorem weylDim_D5_adj : weylDimFromPosRoots (posRootsD 5) (toRatVec 1 [1, 1, 0, 0, 0]) = 45 := weylDim_eq_of_check (by decide)
theorem weylDim_D5_126 : weylDimFromPosRoots (posRootsD 5) (toRatVec 1 [1, 1, 1, 1, 1]) = 126 := weylDim_eq_of_check (by decide)
theorem weylDim_G2_fund : weylDimFromPosRoots posRootsG2 (toRatVec 1 [0, -1, 1]) = 7 := weylDim_eq_of_check (by decide)
theorem weylDim_G2_adj : weylDimFromPosRoots posRootsG2 (toRatVec 1 [-1, -1, 2]) = 14 := weylDim_eq_of_check (by decide)
theorem weylDim_F4_fund : weylDimFromPosRoots posRootsF4 (toRatVec 1 [1, 0, 0, 0]) = 26 := weylDim_eq_of_check (by decide)
theorem weylDim_F4_adj : weylDimFromPosRoots posRootsF4 (toRatVec 1 [1, 1, 0, 0]) = 52 := weylDim_eq_of_check (by decide)
theorem weylDim_E6_fund : weylDimFromPosRoots posRootsE6 (toRatVec 3 [2, 2, 2, 0, 0, 0, 0, 0]) = 27 := weylDim_eq_of_check (by decide)
theorem weylDim_E6_adj : weylDimFromPosRoots posRootsE6 (toRatVec 2 [1, 1, 1, 1, 1, 1, 1, 1]) = 78 := weylDim_eq_of_check (by decide)
theorem weylDim_E7_fund : weylDimFromPosRoots posRootsE7 (toRatVec 2 [1, -1, 2, 0, 0, 0, 0, 0]) = 56 := weylDim_eq_of_check (by decide +kernel)
theorem weylDim_E7_adj : weylDimFromPosRoots posRootsE7 (toRatVec 1 [1, -1, 0, 0, 0, 0, 0, 0]) = 133 := weylDim_eq_of_check (by decide +kernel)
theorem weylDim_E8_adj : weylDimFromPosRoots posRootsE8 (toRatVec 1 [1, 1, 0, 0, 0, 0, 0, 0]) = 248 := weylDim_eq_of_check (by decide +kernel)

theorem dynkin_A4_antisym_eq_three_fund :
    dynkinIndex (posRootsA 4) 24 (toRatVec 5 [3, 3, -2, -2, -2]) = 3 * dynkinIndex (posRootsA 4) 24 (toRatVec 5 [4, -1, -1, -1, -1]) := by
  rw [show dynkinIndex (posRootsA 4) 24 (toRatVec 5 [3, 3, -2, -2, -2]) = (3 : ℚ) / 2 from dynkin_eq_of_check (by decide),
      show dynkinIndex (posRootsA 4) 24 (toRatVec 5 [4, -1, -1, -1, -1]) = (1 : ℚ) / 2 from dynkin_eq_of_check (by decide)]; norm_num
theorem dynkin_D5_spinor_eq_two_vec :
    dynkinIndex (posRootsD 5) 45 (toRatVec 2 [1, 1, 1, 1, 1]) = 2 * dynkinIndex (posRootsD 5) 45 (toRatVec 1 [1, 0, 0, 0, 0]) := by
  rw [show dynkinIndex (posRootsD 5) 45 (toRatVec 2 [1, 1, 1, 1, 1]) = (2 : ℚ) / 1 from dynkin_eq_of_check (by decide),
      show dynkinIndex (posRootsD 5) 45 (toRatVec 1 [1, 0, 0, 0, 0]) = (1 : ℚ) / 1 from dynkin_eq_of_check (by decide)]; norm_num
theorem dynkin_A2_adj_and_ratio :
    dynkinIndex (posRootsA 2) 8 (toRatVec 1 [1, 0, -1]) = 3 ∧
      dynkinIndex (posRootsA 2) 8 (toRatVec 1 [1, 0, -1]) / dynkinIndex (posRootsA 2) 8 (toRatVec 3 [2, -1, -1]) = 6 := by
  rw [show dynkinIndex (posRootsA 2) 8 (toRatVec 1 [1, 0, -1]) = (3 : ℚ) / 1 from dynkin_eq_of_check (by decide),
      show dynkinIndex (posRootsA 2) 8 (toRatVec 3 [2, -1, -1]) = (1 : ℚ) / 2 from dynkin_eq_of_check (by decide)]; norm_num
theorem dynkin_A4_adj_and_ratio :
    dynkinIndex (posRootsA 4) 24 (toRatVec 1 [1, 0, 0, 0, -1]) = 5 ∧
      dynkinIndex (posRootsA 4) 24 (toRatVec 1 [1, 0, 0, 0, -1]) / dynkinIndex (posRootsA 4) 24 (toRatVec 5 [4, -1, -1, -1, -1]) = 10 := by
  rw [show dynkinIndex (posRootsA 4) 24 (toRatVec 1 [1, 0, 0, 0, -1]) = (5 : ℚ) / 1 from dynkin_eq_of_check (by decide),
      show dynkinIndex (posRootsA 4) 24 (toRatVec 5 [4, -1, -1, -1, -1]) = (1 : ℚ) / 2 from dynkin_eq_of_check (by decide)]; norm_num
theorem dynkin_D5_adj_div_vec :
    dynkinIndex (posRootsD 5) 45 (toRatVec 1 [1, 1, 0, 0, 0]) / dynkinIndex (posRootsD 5) 45 (toRatVec 1 [1, 0, 0, 0, 0]) = 8 := by
  rw [show dynkinIndex (posRootsD 5) 45 (toRatVec 1 [1, 1, 0, 0, 0]) = (8 : ℚ) / 1 from dynkin_eq_of_check (by decide),
      show dynkinIndex (posRootsD 5) 45 (toRatVec 1 [1, 0, 0, 0, 0]) = (1 : ℚ) / 1 from dynkin_eq_of_check (by decide)]; norm_num
theorem dynkin_E6_adj_div_fund :
    dynkinIndex posRootsE6 78 (toRatVec 2 [1, 1, 1, 1, 1, 1, 1, 1]) / dynkinIndex posRootsE6 78 (toRatVec 3 [2, 2, 2, 0, 0, 0, 0, 0]) = 4 := by
  rw [show dynkinIndex posRootsE6 78 (toRatVec 2 [1, 1, 1, 1, 1, 1, 1, 1]) = (12 : ℚ) / 1 from dynkin_eq_of_check (by decide),
      show dynkinIndex posRootsE6 78 (toRatVec 3 [2, 2, 2, 0, 0, 0, 0, 0]) = (3 : ℚ) / 1 from dynkin_eq_of_check (by decide)]; norm_num
end Computable
end EverythingIsALie.Lie.WeylDimension
