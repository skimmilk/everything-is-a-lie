/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Periodic Group-Ring Homology of `Bℤ_m`, Atiyah–Hirzebruch `E²` Page, and Characteristic Classes of `ℝℙⁿ` and `ℂℙⁿ`

1. **Periodic `ℤ[ℤ_m]` Free Resolution of `ℤ` & Exact Homology `H_k(Bℤ_m, A)` (`m ≥ 1`):**
   Defines shift `S`, difference `D = S - 1`, norm `N`, and augmentation `ε` on `A[ℤ_m] := (ZMod m → A)`;
   proves `D ∘ N = 0`, `N ∘ D = 0`, `ε ∘ D = 0`, `ε ∘ N = m • ε`, surjectivity of `ε`, and exactness at
   every degree (`ker D = range N`, `ker N = range D`, `ker ε = range D`). Defines `cyclicHomology m k A`
   as `ker d_k ⧸ range d_{k+1}` of the coinvariant chain complex, proves exact `AddEquiv` identifications
   for `k = 0`, `2j + 1`, and `2j + 2` (`ℤ`, `ZMod 2`, `PUnit`), and evaluates the Atiyah–Hirzebruch `E²`
   page `H_p(Bℤ_m, Ω_q^{Spin})` in total degree `p + q = 5`, proving
   `∏_{p=0}^5 |E²_{p, 5-p}| = m² · gcd(m, 2)²` (`16` for `m = 2`, `m²` for odd `m`).

2. **Stiefel–Whitney, Wu, and Chern Classes on `ℝℙⁿ` and `ℂℙⁿ`:**
   Defines the truncated Stiefel–Whitney polynomial `w(ℝℙⁿ) = (1 + X)^{n+1} + X^{n+1}` in
   `H*(ℝℙⁿ; ℤ₂) ≅ ℤ₂[X]/(X^{n+1})`, proves `w_k(ℝℙⁿ) = C(n+1, k)` (`k ≤ n`) and `0` (`k > n`),
   the orientability (`n ≥ 1`), Spin, `Pin⁺`, and `Pin⁻` (`n ≥ 2`) criteria, Wu's formula
   `Sq(v(ℝℙⁿ)) = w(ℝℙⁿ)`, non-vanishing of `w₁^{2k}[ℝℙ^{2k}] = 1`, vanishing of all Stiefel–Whitney
   numbers of `ℝℙ^{2k+1}`, and the truncated Chern class `c(ℂℙⁿ)` with Spin criterion and `ℂℙ²` numbers.
-/

namespace EverythingIsALie.Topology.BordismHomology

open Polynomial

/-! ## Part 1: Periodic Group-Ring Resolution of `ℤ` over `ℤ[ℤ_m]` -/

/-- Shift `S`, difference `D = S - 1`, norm `N`, and augmentation `ε` on `A[ℤ_m] := (ZMod m → A)`. -/
def cyclicShiftA (m : ℕ) (A : Type*) [AddCommGroup A] : (ZMod m → A) →+ (ZMod m → A) :=
  ⟨⟨fun f i => f (i - 1), rfl⟩, fun _ _ => rfl⟩
def cyclicDiffA (m : ℕ) (A : Type*) [AddCommGroup A] : (ZMod m → A) →+ (ZMod m → A) :=
  ⟨⟨fun f i => f (i - 1) - f i, by ext i; simp⟩,
    fun f g => by ext i; simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]⟩
def cyclicNormA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] : (ZMod m → A) →+ (ZMod m → A) :=
  ⟨⟨fun f _ => ∑ j : ZMod m, f j, by ext i; simp⟩, fun f g => by ext i; simp [Finset.sum_add_distrib]⟩
def cyclicAugA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] : (ZMod m → A) →+ A :=
  ⟨⟨fun f => ∑ j : ZMod m, f j, by simp⟩, fun f g => by simp [Finset.sum_add_distrib]⟩
abbrev cyclicShift (m : ℕ) : (ZMod m → ℤ) →+ (ZMod m → ℤ) := cyclicShiftA m ℤ
abbrev cyclicDiff (m : ℕ) : (ZMod m → ℤ) →+ (ZMod m → ℤ) := cyclicDiffA m ℤ
abbrev cyclicNorm (m : ℕ) [NeZero m] : (ZMod m → ℤ) →+ (ZMod m → ℤ) := cyclicNormA m ℤ
abbrev cyclicAug (m : ℕ) [NeZero m] : (ZMod m → ℤ) →+ ℤ := cyclicAugA m ℤ
lemma cyclicDiffA_eq_shift_sub_id (m : ℕ) (A : Type*) [AddCommGroup A] :
    cyclicDiffA m A = cyclicShiftA m A - AddMonoidHom.id (ZMod m → A) :=
  AddMonoidHom.ext fun _ => funext fun _ => rfl
theorem cyclicAugA_comp_cyclicDiffA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] :
    (cyclicAugA m A).comp (cyclicDiffA m A) = 0 := by
  refine AddMonoidHom.ext fun f => ?_
  change (∑ j : ZMod m, (f (j - 1) - f j)) = 0
  have hshift : (∑ j : ZMod m, f (j - 1)) = ∑ j : ZMod m, f j :=
    Fintype.sum_equiv (Equiv.subRight (1 : ZMod m)) _ _ (fun _ => rfl)
  rw [Finset.sum_sub_distrib, hshift, sub_self]
theorem cyclicAugA_comp_cyclicNormA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] :
    (cyclicAugA m A).comp (cyclicNormA m A) = (nsmulAddMonoidHom m).comp (cyclicAugA m A) := by
  refine AddMonoidHom.ext fun f => ?_
  change (∑ _ : ZMod m, ∑ j : ZMod m, f j) = m • (∑ j : ZMod m, f j)
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
theorem cyclicDiffA_comp_cyclicNormA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] :
    (cyclicDiffA m A).comp (cyclicNormA m A) = 0 :=
  AddMonoidHom.ext fun f => funext fun _ => sub_self (∑ j : ZMod m, f j)
theorem cyclicNormA_comp_cyclicDiffA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] :
    (cyclicNormA m A).comp (cyclicDiffA m A) = 0 :=
  AddMonoidHom.ext fun f => funext fun _ => DFunLike.congr_fun (cyclicAugA_comp_cyclicDiffA m A) f
theorem cyclicAugA_surjective (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] :
    Function.Surjective (cyclicAugA m A) := fun a =>
  ⟨Pi.single (0 : ZMod m) a, by change ∑ j : ZMod m, Pi.single (0 : ZMod m) a j = a; simp⟩

private lemma zmod_sum_eq_range_sum {m : ℕ} [NeZero m] {A : Type*} [AddCommGroup A]
    (f : ZMod m → A) : (∑ j : ZMod m, f j) = ∑ k ∈ Finset.range m, f (k : ZMod m) := by
  cases m with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    rw [← Fin.sum_univ_eq_sum_range (fun k => f (k : ZMod (n + 1))) (n + 1)]
    exact Finset.sum_congr rfl fun k _ => congrArg f (ZMod.natCast_zmod_val k).symm
private lemma zmod_sub_one_val {m : ℕ} [NeZero m] {i : ZMod m} (hi : i ≠ 0) :
    (i - 1).val = i.val - 1 := by
  have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (by rw [← ZMod.natCast_zmod_val i, h, Nat.cast_zero])
  have hcast : ((i.val - 1 : ℕ) : ZMod m) = i - 1 := by rw [Nat.cast_sub hpos, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt i))]
private lemma zmod_neg_one_val (m : ℕ) [NeZero m] : ((-1 : ZMod m)).val = m - 1 := by
  have hpos : 0 < m := NeZero.pos m
  have hcast : ((m - 1 : ℕ) : ZMod m) = -1 := by rw [Nat.cast_sub hpos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← hcast, ZMod.val_natCast_of_lt (Nat.sub_lt hpos Nat.one_pos)]

theorem ker_cyclicAugA_eq_range_cyclicDiffA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] :
    (cyclicAugA m A).ker = (cyclicDiffA m A).range := by
  ext f; constructor
  · intro hf
    have hsum : ∑ j : ZMod m, f j = 0 := hf
    refine ⟨fun i => - ∑ k ∈ Finset.range (i.val + 1), f (k : ZMod m), funext fun i => ?_⟩
    change (- ∑ k ∈ Finset.range ((i - 1).val + 1), f (k : ZMod m)) -
        (- ∑ k ∈ Finset.range (i.val + 1), f (k : ZMod m)) = f i
    by_cases hi : i = 0
    · subst hi
      rw [zero_sub, zmod_neg_one_val m, Nat.sub_add_cancel (NeZero.pos m),
        ← zmod_sum_eq_range_sum f, hsum, neg_zero, zero_sub, neg_neg,
        ZMod.val_zero, zero_add, Finset.sum_range_one, Nat.cast_zero]
    · have hval : (i - 1).val + 1 = i.val := by
        rw [zmod_sub_one_val hi]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero fun h =>
          hi (by rw [← ZMod.natCast_zmod_val i, h, Nat.cast_zero]))
      rw [hval, Finset.sum_range_succ, ZMod.natCast_zmod_val]; abel
  · rintro ⟨g, rfl⟩; exact DFunLike.congr_fun (cyclicAugA_comp_cyclicDiffA m A) g

theorem ker_cyclicDiffA_eq_range_cyclicNormA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] :
    (cyclicDiffA m A).ker = (cyclicNormA m A).range := by
  ext f; constructor
  · intro hf
    have hstep : ∀ i : ZMod m, f (i - 1) = f i := fun i => sub_eq_zero.mp (congr_fun hf i)
    have hnat : ∀ k : ℕ, f (k : ZMod m) = f 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have h : f ((k + 1 : ℕ) : ZMod m) = f (k : ZMod m) := by
          simpa [Nat.cast_add, Nat.cast_one] using (hstep ((k + 1 : ℕ) : ZMod m)).symm
        exact h.trans ih
    refine ⟨Pi.single (0 : ZMod m) (f 0), funext fun i => ?_⟩
    change (∑ j : ZMod m, Pi.single (0 : ZMod m) (f 0) j) = f i
    rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _), ← ZMod.natCast_zmod_val i, hnat i.val]
  · rintro ⟨g, rfl⟩; exact DFunLike.congr_fun (cyclicDiffA_comp_cyclicNormA m A) g

theorem ker_cyclicNormA_eq_range_cyclicDiffA (m : ℕ) [NeZero m] (A : Type*) [AddCommGroup A] :
    (cyclicNormA m A).ker = (cyclicDiffA m A).range := by
  rw [← ker_cyclicAugA_eq_range_cyclicDiffA m A]
  exact SetLike.ext fun f => ⟨fun hf => congr_fun hf (0 : ZMod m), fun hf => funext fun _ => hf⟩

theorem cyclicDiff_comp_cyclicNorm (m : ℕ) [NeZero m] : (cyclicDiff m).comp (cyclicNorm m) = 0 :=
  cyclicDiffA_comp_cyclicNormA m ℤ
theorem cyclicNorm_comp_cyclicDiff (m : ℕ) [NeZero m] : (cyclicNorm m).comp (cyclicDiff m) = 0 :=
  cyclicNormA_comp_cyclicDiffA m ℤ
theorem cyclicAug_comp_cyclicDiff (m : ℕ) [NeZero m] : (cyclicAug m).comp (cyclicDiff m) = 0 :=
  cyclicAugA_comp_cyclicDiffA m ℤ
theorem cyclicAug_surjective (m : ℕ) [NeZero m] : Function.Surjective (cyclicAug m) :=
  cyclicAugA_surjective m ℤ
theorem ker_cyclicDiff_eq_range_cyclicNorm (m : ℕ) [NeZero m] :
    (cyclicDiff m).ker = (cyclicNorm m).range := ker_cyclicDiffA_eq_range_cyclicNormA m ℤ
theorem ker_cyclicNorm_eq_range_cyclicDiff (m : ℕ) [NeZero m] :
    (cyclicNorm m).ker = (cyclicDiff m).range := ker_cyclicNormA_eq_range_cyclicDiffA m ℤ
theorem ker_cyclicAug_eq_range_cyclicDiff (m : ℕ) [NeZero m] :
    (cyclicAug m).ker = (cyclicDiff m).range := ker_cyclicAugA_eq_range_cyclicDiffA m ℤ

/-- Degree-`k` differential `d_k : P_k → P_{k-1}` of the 2-periodic free `ℤ[ℤ_m]` resolution of `ℤ`. -/
def cyclicResDiff (m : ℕ) [NeZero m] : ℕ → ((ZMod m → ℤ) →+ (ZMod m → ℤ))
  | 0 => 0 | k + 1 => if Odd (k + 1) then cyclicDiff m else cyclicNorm m
theorem cyclicResDiff_comp_succ (m k : ℕ) [NeZero m] :
    (cyclicResDiff m (k + 1)).comp (cyclicResDiff m (k + 2)) = 0 := by
  simp only [cyclicResDiff]
  rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [if_neg (Nat.not_odd_iff_even.mpr ⟨t, ht⟩), if_pos ⟨t, by omega⟩]; exact cyclicNorm_comp_cyclicDiff m
  · rw [if_pos ⟨t, ht⟩, if_neg (Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩)]; exact cyclicDiff_comp_cyclicNorm m
theorem cyclicResDiff_exact (m k : ℕ) [NeZero m] :
    (cyclicResDiff m (k + 1)).ker = (cyclicResDiff m (k + 2)).range := by
  simp only [cyclicResDiff]
  rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [if_neg (Nat.not_odd_iff_even.mpr ⟨t, ht⟩), if_pos ⟨t, by omega⟩]; exact ker_cyclicNorm_eq_range_cyclicDiff m
  · rw [if_pos ⟨t, ht⟩, if_neg (Nat.not_odd_iff_even.mpr ⟨t + 1, by omega⟩)]; exact ker_cyclicDiff_eq_range_cyclicNorm m

/-! ## Part 2: Induced Chain Complex and Exact Homology `H_k(Bℤ_m, A)` -/

/-- Image `m • A` and `m`-torsion `A[m] = {a : A // m • a = 0}` inside an abelian group `A`. -/
abbrev nsmulRange (m : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom m : A →+ A).range
abbrev nsmulKer (m : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom m : A →+ A).ker
lemma mem_nsmulRange_iff {m : ℕ} {A : Type*} [AddCommGroup A] {x : A} : x ∈ nsmulRange m A ↔ ∃ a : A, m • a = x := Iff.rfl
lemma mem_nsmulKer_iff {m : ℕ} {A : Type*} [AddCommGroup A] {a : A} : a ∈ nsmulKer m A ↔ m • a = 0 := Iff.rfl

/-- Coinvariant boundary map `d_k : A →+ A` (`d_0 = 0`, `d_{2j+1} = 0`, `d_{2j+2} = m • ·`). -/
def cyclicChainDiff (m : ℕ) (A : Type*) [AddCommGroup A] : ℕ → (A →+ A)
  | 0 => 0
  | k + 1 => if Even (k + 1) then nsmulAddMonoidHom m else 0

theorem cyclicChainDiff_comp_succ (m k : ℕ) (A : Type*) [AddCommGroup A] :
    (cyclicChainDiff m A k).comp (cyclicChainDiff m A (k + 1)) = 0 := by
  cases k with
  | zero => simp [cyclicChainDiff]
  | succ k =>
    simp only [cyclicChainDiff]
    rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ho
    · rw [if_pos ⟨t, ht⟩, if_neg (Nat.not_even_iff_odd.mpr ⟨t, by omega⟩), AddMonoidHom.comp_zero]
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho), AddMonoidHom.zero_comp]

abbrev cyclicCycles (m k : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup A := (cyclicChainDiff m A k).ker
abbrev cyclicBoundaries (m k : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup (cyclicCycles m k A) :=
  (cyclicChainDiff m A (k + 1)).range.comap (cyclicCycles m k A).subtype
/-- Exact group homology `H_k(Bℤ_m, A) = Z_k / B_k`. -/
abbrev cyclicHomology (m k : ℕ) (A : Type*) [AddCommGroup A] : Type _ :=
  (cyclicCycles m k A) ⧸ (cyclicBoundaries m k A)

theorem cyclicRange_le_cycles (m k : ℕ) (A : Type*) [AddCommGroup A] :
    (cyclicChainDiff m A (k + 1)).range ≤ cyclicCycles m k A := by
  rintro _ ⟨a, rfl⟩; exact DFunLike.congr_fun (cyclicChainDiff_comp_succ m k A) a

private lemma cyclicChainDiff_odd (m j : ℕ) (A : Type*) [AddCommGroup A] :
    cyclicChainDiff m A (2 * j + 1) = 0 := by
  simp only [cyclicChainDiff]; rw [if_neg (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩)]

private lemma cyclicChainDiff_even_succ (m j : ℕ) (A : Type*) [AddCommGroup A] :
    cyclicChainDiff m A (2 * j + 2) = nsmulAddMonoidHom m := by
  simp only [cyclicChainDiff]; rw [if_pos ⟨j + 1, by omega⟩]

/-- `H_0(Bℤ_m, A) ≃+ A`. -/
noncomputable def cyclicHomology_zero_equiv (m : ℕ) (A : Type*) [AddCommGroup A] :
    cyclicHomology m 0 A ≃+ A := by
  have hker : cyclicCycles m 0 A = ⊤ := by simp [cyclicCycles, cyclicChainDiff]
  have hbd : cyclicBoundaries m 0 A = ⊥ := by ext x; simp [cyclicBoundaries, cyclicChainDiff]
  exact (QuotientAddGroup.quotientAddEquivOfEq hbd).trans
    (QuotientAddGroup.quotientBot.trans ((AddEquiv.addSubgroupCongr hker).trans AddSubgroup.topEquiv))

/-- `H_{2j+1}(Bℤ_m, A) ≃+ A / mA`. -/
noncomputable def cyclicHomology_odd_equiv (m j : ℕ) (A : Type*) [AddCommGroup A] :
    cyclicHomology m (2 * j + 1) A ≃+ (A ⧸ nsmulRange m A) := by
  have hker : cyclicCycles m (2 * j + 1) A = ⊤ := by simp [cyclicCycles, cyclicChainDiff_odd]
  have hmem : ∀ a : A, a ∈ cyclicCycles m (2 * j + 1) A := fun a => by rw [hker]; trivial
  let toF : cyclicHomology m (2 * j + 1) A →+ (A ⧸ nsmulRange m A) :=
    QuotientAddGroup.lift (cyclicBoundaries m (2 * j + 1) A)
      ((QuotientAddGroup.mk' (nsmulRange m A)).comp (cyclicCycles m (2 * j + 1) A).subtype)
      (fun x hx => (QuotientAddGroup.eq_zero_iff (x : A)).mpr <| by
        change (x : A) ∈ (cyclicChainDiff m A (2 * j + 2)).range at hx
        rwa [cyclicChainDiff_even_succ] at hx)
  let invF : (A ⧸ nsmulRange m A) →+ cyclicHomology m (2 * j + 1) A :=
    QuotientAddGroup.lift (nsmulRange m A)
      ((QuotientAddGroup.mk' (cyclicBoundaries m (2 * j + 1) A)).comp
        ⟨⟨fun a => ⟨a, hmem a⟩, rfl⟩, fun _ _ => rfl⟩)
      (fun a ha => (QuotientAddGroup.eq_zero_iff (⟨a, hmem a⟩ : cyclicCycles m (2 * j + 1) A)).mpr <| by
        change a ∈ (cyclicChainDiff m A (2 * j + 2)).range; rwa [cyclicChainDiff_even_succ])
  exact ⟨⟨toF, invF, fun q => QuotientAddGroup.induction_on q fun _ => rfl,
    fun q => QuotientAddGroup.induction_on q fun _ => rfl⟩, toF.map_add⟩

/-- `H_{2j+2}(Bℤ_m, A) ≃+ A[m] = {a : A // m • a = 0}`. -/
noncomputable def cyclicHomology_even_succ_equiv (m j : ℕ) (A : Type*) [AddCommGroup A] :
    cyclicHomology m (2 * j + 2) A ≃+ nsmulKer m A := by
  have hbd : cyclicBoundaries m (2 * j + 2) A = ⊥ := by
    ext x; have hdiff : cyclicChainDiff m A (2 * j + 3) = 0 := by
      rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, cyclicChainDiff_odd]
    simp [cyclicBoundaries, hdiff]
  have hker : cyclicCycles m (2 * j + 2) A = nsmulKer m A := by
    simp [cyclicCycles, nsmulKer, cyclicChainDiff_even_succ]
  exact (QuotientAddGroup.quotientAddEquivOfEq hbd).trans
    (QuotientAddGroup.quotientBot.trans (AddEquiv.addSubgroupCongr hker))

/-- `H_{2j+1}(Bℤ_m, ℤ) ≃+ ZMod m` for all `m ≥ 1`. -/
noncomputable def cyclicHomology_odd_int (m j : ℕ) [NeZero m] :
    cyclicHomology m (2 * j + 1) ℤ ≃+ ZMod m := by
  refine (cyclicHomology_odd_equiv m j ℤ).trans ?_
  let φ : ℤ →+ ZMod m := Int.castAddHom (ZMod m)
  have hker : nsmulRange m ℤ = φ.ker := by
    ext z; change (∃ a : ℤ, m • a = z) ↔ (z : ZMod m) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨a, h⟩ => ⟨a, by simp [← h]⟩, fun ⟨a, h⟩ => ⟨a, by simp [h]⟩⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ ZMod.intCast_surjective)

/-- `H_{2j+2}(Bℤ_m, ℤ) = 0` (`Subsingleton`) for all `m ≥ 1`. -/
theorem cyclicHomology_even_succ_int_subsingleton (m j : ℕ) (hm : 1 ≤ m) :
    Subsingleton (cyclicHomology m (2 * j + 2) ℤ) := by
  have : Subsingleton (nsmulKer m ℤ) := ⟨fun x y => Subtype.ext <| by
    have hx : (m : ℤ) * x.1 = 0 := by rw [← nsmul_eq_mul]; exact x.2
    have hy : (m : ℤ) * y.1 = 0 := by rw [← nsmul_eq_mul]; exact y.2
    have hm0 : (m : ℤ) ≠ 0 := by omega
    rw [(mul_eq_zero.mp hx).resolve_left hm0, (mul_eq_zero.mp hy).resolve_left hm0]⟩
  exact (cyclicHomology_even_succ_equiv m j ℤ).toEquiv.subsingleton

private lemma zmod2_nsmul_even {m : ℕ} (hm : Even m) (x : ZMod 2) : m • x = 0 := by
  rcases hm with ⟨k, rfl⟩; rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr ⟨k, by omega⟩, zero_mul]
private lemma zmod2_nsmul_odd {m : ℕ} (hm : Odd m) (x : ZMod 2) : m • x = x := by
  rcases hm with ⟨k, rfl⟩
  rw [nsmul_eq_mul, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr ⟨k, rfl⟩, zero_add, Nat.cast_one, one_mul]
private lemma nat_gcd_two_of_even {m : ℕ} (hm : Even m) : Nat.gcd m 2 = 2 := by
  rcases hm with ⟨k, rfl⟩; exact Nat.gcd_eq_right ⟨k, by omega⟩
private lemma nat_gcd_two_of_odd {m : ℕ} (hm : Odd m) : Nat.gcd m 2 = 1 := by
  rcases hm with ⟨k, rfl⟩
  have hle : Nat.gcd (2 * k + 1) 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hpos : 0 < Nat.gcd (2 * k + 1) 2 := Nat.gcd_pos_of_pos_right _ (by decide)
  have hne2 : Nat.gcd (2 * k + 1) 2 ≠ 2 := fun h => by have hd := Nat.gcd_dvd_left (2 * k + 1) 2; rw [h] at hd; omega
  omega
private def zmodAddEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃+ ZMod b := h ▸ AddEquiv.refl (ZMod a)
private def addEquivOfSubsingleton {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Subsingleton G] [Subsingleton H] : G ≃+ H :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩, fun _ _ => (add_zero 0).symm⟩

/-- `H_{2j+1}(Bℤ_m, ℤ₂) ≃+ ZMod (gcd m 2)` for all `m`. -/
noncomputable def cyclicHomology_odd_zmod2 (m j : ℕ) :
    cyclicHomology m (2 * j + 1) (ZMod 2) ≃+ ZMod (Nat.gcd m 2) := by
  refine (cyclicHomology_odd_equiv m j (ZMod 2)).trans ?_
  by_cases hm : m % 2 = 0
  · have he : Even m := Nat.even_iff.mpr hm
    have hbot : nsmulRange m (ZMod 2) = ⊥ := by ext x; simp [nsmulRange, zmod2_nsmul_even he, eq_comm]
    exact (QuotientAddGroup.quotientAddEquivOfEq hbot).trans
      (QuotientAddGroup.quotientBot.trans (zmodAddEquivOfEq (nat_gcd_two_of_even he).symm))
  · have ho : Odd m := Nat.odd_iff.mpr (by omega)
    have htop : nsmulRange m (ZMod 2) = ⊤ := by
      ext x; simp only [nsmulRange, AddMonoidHom.mem_range, nsmulAddMonoidHom_apply,
        zmod2_nsmul_odd ho, exists_eq, AddSubgroup.mem_top]
    haveI : Subsingleton (ZMod 2 ⧸ (⊤ : AddSubgroup (ZMod 2))) :=
      ⟨fun x y => QuotientAddGroup.induction_on x fun _ => QuotientAddGroup.induction_on y fun _ =>
        (QuotientAddGroup.eq).mpr trivial⟩
    haveI : Subsingleton (ZMod (Nat.gcd m 2)) := by rw [nat_gcd_two_of_odd ho]; infer_instance
    exact (QuotientAddGroup.quotientAddEquivOfEq htop).trans addEquivOfSubsingleton

/-- `H_{2j+2}(Bℤ_m, ℤ₂) ≃+ ZMod (gcd m 2)` for all `m`. -/
noncomputable def cyclicHomology_even_succ_zmod2 (m j : ℕ) :
    cyclicHomology m (2 * j + 2) (ZMod 2) ≃+ ZMod (Nat.gcd m 2) := by
  refine (cyclicHomology_even_succ_equiv m j (ZMod 2)).trans ?_
  by_cases hm : m % 2 = 0
  · have he : Even m := Nat.even_iff.mpr hm
    have htop : nsmulKer m (ZMod 2) = ⊤ := by ext x; simp [nsmulKer, zmod2_nsmul_even he]
    exact ((AddEquiv.addSubgroupCongr htop).trans AddSubgroup.topEquiv).trans
      (zmodAddEquivOfEq (nat_gcd_two_of_even he).symm)
  · have ho : Odd m := Nat.odd_iff.mpr (by omega)
    haveI : Subsingleton (nsmulKer m (ZMod 2)) := ⟨fun x y => Subtype.ext <| by
      have hx : x.1 = 0 := by rw [← zmod2_nsmul_odd ho x.1]; exact x.2
      have hy : y.1 = 0 := by rw [← zmod2_nsmul_odd ho y.1]; exact y.2
      rw [hx, hy]⟩
    haveI : Subsingleton (ZMod (Nat.gcd m 2)) := by rw [nat_gcd_two_of_odd ho]; infer_instance
    exact addEquivOfSubsingleton

theorem cyclicHomology_punit_subsingleton (m k : ℕ) : Subsingleton (cyclicHomology m k PUnit) :=
  ⟨fun x y => QuotientAddGroup.induction_on x fun a => QuotientAddGroup.induction_on y fun b =>
    congrArg QuotientAddGroup.mk (Subtype.ext (Subsingleton.elim a.1 b.1))⟩

/-! ## Part 3: Atiyah–Hirzebruch `E²` Page for `H_p(Bℤ_m, Ω_q^{Spin})` in Total Degree `5` -/

/-- Spin bordism coefficients `Ω_q^{Spin}(pt)` (`Ω₀ = ℤ, Ω₁ = ℤ₂, Ω₂ = ℤ₂, Ω₃ = 0, Ω₄ = ℤ, Ω₅ = 0`). -/
def spinBordismCoeff : ℕ → Type
  | 0 => ℤ | 1 => ZMod 2 | 2 => ZMod 2 | 3 => PUnit | 4 => ℤ | _ => PUnit
instance instAddCommGroupSpinBordismCoeff : ∀ q : ℕ, AddCommGroup (spinBordismCoeff q)
  | 0 => inferInstanceAs (AddCommGroup ℤ) | 1 => inferInstanceAs (AddCommGroup (ZMod 2))
  | 2 => inferInstanceAs (AddCommGroup (ZMod 2)) | 3 => inferInstanceAs (AddCommGroup PUnit)
  | 4 => inferInstanceAs (AddCommGroup ℤ) | _ + 5 => inferInstanceAs (AddCommGroup PUnit)
/-- `E²_{p,q} = H_p(Bℤ_m, Ω_q^{Spin}(pt))`. -/
abbrev ahssE2Spin (m p q : ℕ) : Type := cyclicHomology m p (spinBordismCoeff q)
noncomputable def ahssE2Spin_5_0 (m : ℕ) [NeZero m] : ahssE2Spin m 5 0 ≃+ ZMod m := cyclicHomology_odd_int m 2
noncomputable def ahssE2Spin_4_1 (m : ℕ) : ahssE2Spin m 4 1 ≃+ ZMod (Nat.gcd m 2) := cyclicHomology_even_succ_zmod2 m 1
noncomputable def ahssE2Spin_3_2 (m : ℕ) : ahssE2Spin m 3 2 ≃+ ZMod (Nat.gcd m 2) := cyclicHomology_odd_zmod2 m 1
theorem ahssE2Spin_2_3_subsingleton (m : ℕ) : Subsingleton (ahssE2Spin m 2 3) := cyclicHomology_punit_subsingleton m 2
noncomputable def ahssE2Spin_1_4 (m : ℕ) [NeZero m] : ahssE2Spin m 1 4 ≃+ ZMod m := cyclicHomology_odd_int m 0
theorem ahssE2Spin_0_5_subsingleton (m : ℕ) : Subsingleton (ahssE2Spin m 0 5) := cyclicHomology_punit_subsingleton m 0
/-- Total-degree-5 filtration order bound `∏_{p=0}^5 |E²_{p, 5-p}|`. -/
noncomputable def ahssE2SpinTotal5Card (m : ℕ) : ℕ := ∏ p ∈ Finset.range 6, Nat.card (ahssE2Spin m p (5 - p))
private lemma natCard_zmod (n : ℕ) (hn : 1 ≤ n) : Nat.card (ZMod n) = n := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩; rw [Nat.card_eq_fintype_card, ZMod.card]
theorem ahssE2SpinTotal5Card_eq (m : ℕ) (hm : 1 ≤ m) :
    ahssE2SpinTotal5Card m = m ^ 2 * (Nat.gcd m 2) ^ 2 := by
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hgcd : 1 ≤ Nat.gcd m 2 := Nat.gcd_pos_of_pos_right m (by decide)
  have h0 : Nat.card (ahssE2Spin m 0 5) = 1 := have := ahssE2Spin_0_5_subsingleton m; Nat.card_unique
  have h1 : Nat.card (ahssE2Spin m 1 4) = m := by rw [Nat.card_congr (ahssE2Spin_1_4 m).toEquiv, natCard_zmod m hm]
  have h2 : Nat.card (ahssE2Spin m 2 3) = 1 := have := ahssE2Spin_2_3_subsingleton m; Nat.card_unique
  have h3 : Nat.card (ahssE2Spin m 3 2) = Nat.gcd m 2 := by rw [Nat.card_congr (ahssE2Spin_3_2 m).toEquiv, natCard_zmod _ hgcd]
  have h4 : Nat.card (ahssE2Spin m 4 1) = Nat.gcd m 2 := by rw [Nat.card_congr (ahssE2Spin_4_1 m).toEquiv, natCard_zmod _ hgcd]
  have h5 : Nat.card (ahssE2Spin m 5 0) = m := by rw [Nat.card_congr (ahssE2Spin_5_0 m).toEquiv, natCard_zmod m hm]
  simp only [ahssE2SpinTotal5Card, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty]
  norm_num [h0, h1, h2, h3, h4, h5]; ring
theorem ahssE2SpinTotal5Card_two : ahssE2SpinTotal5Card 2 = 16 := by rw [ahssE2SpinTotal5Card_eq 2 (by decide)]; decide
theorem ahssE2SpinTotal5Card_odd (m : ℕ) (hm : Odd m) : ahssE2SpinTotal5Card m = m ^ 2 := by
  have hpos : 1 ≤ m := by rcases hm with ⟨k, rfl⟩; omega
  rw [ahssE2SpinTotal5Card_eq m hpos, nat_gcd_two_of_odd hm]; ring
theorem ahssE2Spin_odd_torsion_vanish (m : ℕ) (hm : Odd m) :
    Subsingleton (ahssE2Spin m 4 1) ∧ Subsingleton (ahssE2Spin m 3 2) := by
  have : Subsingleton (ZMod (Nat.gcd m 2)) := by rw [nat_gcd_two_of_odd hm]; infer_instance
  exact ⟨(ahssE2Spin_4_1 m).toEquiv.subsingleton, (ahssE2Spin_3_2 m).toEquiv.subsingleton⟩
theorem ahssE2SpinTotal5Card_three : ahssE2SpinTotal5Card 3 = 9 := by rw [ahssE2SpinTotal5Card_odd 3 ⟨1, rfl⟩]; norm_num
theorem ahssE2SpinTotal5Card_five : ahssE2SpinTotal5Card 5 = 25 := by rw [ahssE2SpinTotal5Card_odd 5 ⟨2, rfl⟩]; norm_num

/-! ## Part 4: Stiefel–Whitney, Wu, and Chern Classes on `ℝℙⁿ` and `ℂℙⁿ` -/

/-- Truncated total Stiefel–Whitney polynomial `w(ℝℙⁿ) = (1 + X)^{n+1} + X^{n+1}` in `ℤ₂[X]`. -/
noncomputable def rpTotalSW (n : ℕ) : Polynomial (ZMod 2) := (1 + X) ^ (n + 1) + X ^ (n + 1)
noncomputable def rpSW (n k : ℕ) : ZMod 2 := (rpTotalSW n).coeff k

private lemma one_add_X_pow_coeff {R : Type*} [CommSemiring R] (m k : ℕ) :
    ((1 + X : Polynomial R) ^ m).coeff k = (m.choose k : R) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have hterm : ∀ b : ℕ, (X ^ b * 1 ^ (m - b) * (m.choose b : Polynomial R)).coeff k =
      if k = b then (m.choose b : R) else 0 := fun b => by
    rw [one_pow, mul_one, mul_comm, ← C_eq_natCast, coeff_C_mul_X_pow]
  simp_rw [hterm]; rw [Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hk; omega), Nat.cast_zero]

theorem rpSW_eq_choose (n k : ℕ) (hk : k ≤ n) : rpSW n k = ((n + 1).choose k : ZMod 2) := by
  have hne : k ≠ n + 1 := by omega
  simp [rpSW, rpTotalSW, one_add_X_pow_coeff, coeff_X_pow, hne]

theorem rpSW_eq_zero_of_gt (n k : ℕ) (hk : n < k) : rpSW n k = 0 := by
  simp only [rpSW, rpTotalSW, coeff_add, one_add_X_pow_coeff, coeff_X_pow]
  by_cases h : k = n + 1
  · subst h; simp only [Nat.choose_self, Nat.cast_one, ↓reduceIte]; decide
  · simp [Nat.choose_eq_zero_of_lt (show n + 1 < k by omega), h]

theorem rpSW_zero (n : ℕ) : rpSW n 0 = 1 := by rw [rpSW_eq_choose n 0 (Nat.zero_le n), Nat.choose_zero_right, Nat.cast_one]
theorem rpSW_one (n : ℕ) (hn : 1 ≤ n) : rpSW n 1 = ((n + 1 : ℕ) : ZMod 2) := by rw [rpSW_eq_choose n 1 hn, Nat.choose_one_right]
theorem rpSW_two (n : ℕ) (hn : 2 ≤ n) : rpSW n 2 = (((n + 1) * n / 2 : ℕ) : ZMod 2) := by rw [rpSW_eq_choose n 2 hn, Nat.choose_two_right, Nat.add_sub_cancel]
theorem rpSW_top (n : ℕ) : rpSW n n = ((n + 1 : ℕ) : ZMod 2) := by rw [rpSW_eq_choose n n le_rfl, Nat.choose_succ_self_right]

private lemma zmod2_natCast_eq_zero_iff (a : ℕ) : (a : ZMod 2) = 0 ↔ a % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private lemma tri_mod_two (n : ℕ) :
    (n + 1) * n / 2 % 2 = if n % 4 = 0 ∨ n % 4 = 3 then 0 else 1 := by
  have hdiv : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hmod : n % 4 < 4 := Nat.mod_lt n (by decide)
  generalize n / 4 = q at hdiv; generalize n % 4 = r at hdiv hmod; subst hdiv
  interval_cases r
  · rw [Nat.div_eq_of_eq_mul_left (by decide) (show (4 * q + 0 + 1) * (4 * q + 0) = 2 * ((4 * q + 1) * q) * 2 by ring)]; simp
  · rw [Nat.div_eq_of_eq_mul_left (by decide) (show (4 * q + 1 + 1) * (4 * q + 1) = (2 * (4 * q * q + 3 * q) + 1) * 2 by ring)]; simp
  · rw [Nat.div_eq_of_eq_mul_left (by decide) (show (4 * q + 2 + 1) * (4 * q + 2) = (2 * (4 * q * q + 5 * q + 1) + 1) * 2 by ring)]; simp
  · rw [Nat.div_eq_of_eq_mul_left (by decide) (show (4 * q + 3 + 1) * (4 * q + 3) = 2 * ((q + 1) * (4 * q + 3)) * 2 by ring)]; simp

/-- Orientability (`n ≥ 1`), `Pin⁺`, Spin, and `Pin⁻` (`n ≥ 2`) criteria on `ℝℙⁿ`. -/
theorem rp_orientable_iff (n : ℕ) (hn : 1 ≤ n) : rpSW n 1 = 0 ↔ Odd n := by
  rw [rpSW_one n hn, zmod2_natCast_eq_zero_iff, Nat.odd_iff]; omega
theorem rp_pinPlus_iff (n : ℕ) (hn : 2 ≤ n) : rpSW n 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 3 := by
  rw [rpSW_two n hn, zmod2_natCast_eq_zero_iff, tri_mod_two]; split_ifs with h <;> simp [h]
theorem rp_spin_iff (n : ℕ) (hn : 2 ≤ n) : rpSW n 1 = 0 ∧ rpSW n 2 = 0 ↔ n % 4 = 3 := by
  rw [rp_orientable_iff n (by omega), rp_pinPlus_iff n hn, Nat.odd_iff]; omega
theorem rp_pinMinus_iff (n : ℕ) (hn : 2 ≤ n) :
    rpSW n 2 + (rpSW n 1) ^ 2 = 0 ↔ n % 4 = 2 ∨ n % 4 = 3 := by
  rw [rpSW_two n hn, rpSW_one n (by omega)]
  have hcast : (((n + 1) * n / 2 : ℕ) : ZMod 2) + ((n + 1 : ℕ) : ZMod 2) ^ 2 =
      ((((n + 1) * n / 2 + (n + 1) ^ 2 : ℕ)) : ZMod 2) := by push_cast; rfl
  have hsq : (n + 1) ^ 2 % 2 = (n + 1) % 2 := by
    rw [sq, Nat.mul_mod]; have := Nat.mod_lt (n + 1) (by decide : 0 < 2)
    interval_cases (n + 1) % 2 <;> decide
  rw [hcast, zmod2_natCast_eq_zero_iff, Nat.add_mod, tri_mod_two, hsq]
  split_ifs with h <;> omega

/-! ### Wu Classes, Exact Wu Formula `Sq(v(ℝℙⁿ)) = w(ℝℙⁿ)`, and Cobordism Numbers -/

def rpWu (n j : ℕ) : ZMod 2 := ((n - j).choose j : ZMod 2)
noncomputable def rpTotalSqWu (n : ℕ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range (n + 1), C (rpWu n j) * (X * (1 + X)) ^ j

private lemma poly_zmod2_two_mul (p : Polynomial (ZMod 2)) : (2 : Polynomial (ZMod 2)) * p = 0 := by
  have h2 : (2 : Polynomial (ZMod 2)) = 0 := by change C (2 : ZMod 2) = 0; rw [show (2 : ZMod 2) = 0 by decide, map_zero]
  rw [h2, zero_mul]

private lemma poly_zmod2_one_add_X_sq : (1 + X : Polynomial (ZMod 2)) ^ 2 = 1 + X ^ 2 := by
  rw [show (1 + X : Polynomial (ZMod 2)) ^ 2 = 1 + X ^ 2 + 2 * X by ring, poly_zmod2_two_mul, add_zero]

private lemma rpTotalSqWu_recurrence (n : ℕ) :
    rpTotalSqWu (n + 2) = rpTotalSqWu (n + 1) + (X * (1 + X)) * rpTotalSqWu n := by
  unfold rpTotalSqWu
  rw [Finset.sum_range_succ' (fun j => C (rpWu (n + 2) j) * (X * (1 + X)) ^ j) (n + 2),
    Finset.sum_range_succ (fun k => C (rpWu (n + 2) (k + 1)) * (X * (1 + X)) ^ (k + 1)) (n + 1),
    Finset.sum_range_succ' (fun j => C (rpWu (n + 1) j) * (X * (1 + X)) ^ j) (n + 1)]
  have hlast : C (rpWu (n + 2) (n + 1 + 1)) * (X * (1 + X)) ^ (n + 1 + 1) = 0 := by simp [rpWu]
  have h0 : C (rpWu (n + 2) 0) * (X * (1 + X)) ^ 0 = C (rpWu (n + 1) 0) * (X * (1 + X)) ^ 0 := by simp [rpWu]
  rw [hlast, add_zero, Finset.mul_sum, h0, add_right_comm, ← Finset.sum_add_distrib]
  refine congrArg (· + _) (Finset.sum_congr rfl fun k hk => ?_)
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hwu : rpWu (n + 2) (k + 1) = rpWu (n + 1) (k + 1) + rpWu n k := by
    simp only [rpWu, show n + 2 - (k + 1) = (n - k) + 1 by omega,
      show n + 1 - (k + 1) = n - k by omega, Nat.choose_succ_succ, Nat.cast_add, add_comm]
  rw [hwu, map_add, add_mul, pow_succ']; ring

/-- **Wu's Theorem on `ℝℙⁿ`:** `Sq(v(ℝℙⁿ)) = w(ℝℙⁿ)` in `Polynomial (ZMod 2)` for all `n`. -/
theorem rp_wu_formula_poly (n : ℕ) : rpTotalSqWu n = rpTotalSW n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp only [rpTotalSqWu, rpTotalSW, rpWu, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, mul_one, pow_one]
      rw [show (1 + X + X : Polynomial (ZMod 2)) = 1 + 2 * X by ring, poly_zmod2_two_mul, add_zero]
    | 1 =>
      simp only [rpTotalSqWu, rpTotalSW, rpWu, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, map_one,
        pow_zero, mul_one, Nat.sub_self, Nat.choose_zero_succ, Nat.cast_zero, map_zero, zero_mul, add_zero]
      rw [poly_zmod2_one_add_X_sq, show (1 + X ^ 2 + X ^ 2 : Polynomial (ZMod 2)) = 1 + 2 * X ^ 2 by ring,
        poly_zmod2_two_mul, add_zero]
    | n + 2 =>
      rw [rpTotalSqWu_recurrence n, ih (n + 1) (by omega), ih n (by omega)]
      simp only [rpTotalSW]
      rw [show ((1 + X) ^ (n + 2) + X ^ (n + 2)) + X * (1 + X) * ((1 + X) ^ (n + 1) + X ^ (n + 1)) =
          ((1 + X) ^ (n + 3) + X ^ (n + 3)) + (2 : Polynomial (ZMod 2)) * X ^ (n + 2) by ring,
        poly_zmod2_two_mul, add_zero]

theorem rp_wu_formula_coeff (n m : ℕ) : (rpTotalSqWu n).coeff m = rpSW n m := by
  rw [rp_wu_formula_poly n]; rfl

/-- Stiefel–Whitney number `w_{i₁} ⋯ w_{i_r}[ℝℙⁿ]` for degree list `I`. -/
noncomputable def rpSWNumber (n : ℕ) (I : List ℕ) : ZMod 2 := (I.map (rpSW n)).prod
theorem rpSW_one_pow_even (k : ℕ) (hk : 1 ≤ k) : (rpSW (2 * k) 1) ^ (2 * k) = 1 := by
  rw [rpSW_one (2 * k) (by omega), Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr ⟨k, rfl⟩,
    zero_add, Nat.cast_one, one_pow]
theorem rpSWNumber_even_nonvanishing (k : ℕ) : rpSWNumber (2 * k) (List.replicate (2 * k) 1) = 1 := by
  cases k with
  | zero => simp [rpSWNumber]
  | succ k => simp only [rpSWNumber, List.map_replicate, List.prod_replicate]; exact rpSW_one_pow_even (k + 1) (Nat.succ_pos k)
theorem rpSW_top_even (k : ℕ) : rpSW (2 * k) (2 * k) = 1 := by
  rw [rpSW_top, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr ⟨k, rfl⟩, zero_add, Nat.cast_one]
theorem rpTotalSW_odd_dim (k : ℕ) :
    rpTotalSW (2 * k + 1) = (1 + X ^ 2) ^ (k + 1) + (X ^ 2) ^ (k + 1) := by
  simp only [rpTotalSW, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, poly_zmod2_one_add_X_sq]

/-- Every odd-degree Stiefel–Whitney class of `ℝℙ^{2k+1}` vanishes identically. -/
theorem rpSW_odd_dim_odd_deg (k j : ℕ) : rpSW (2 * k + 1) (2 * j + 1) = 0 := by
  rw [rpSW, rpTotalSW_odd_dim k, coeff_add]
  have h1 : ((1 + X ^ 2 : Polynomial (ZMod 2)) ^ (k + 1)).coeff (2 * j + 1) = 0 := by
    rw [add_comm, add_pow, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm, ← C_eq_natCast, coeff_C_mul_X_pow, if_neg (by omega)]
  have h2 : (((X ^ 2 : Polynomial (ZMod 2)) ^ (k + 1))).coeff (2 * j + 1) = 0 := by
    rw [← pow_mul, coeff_X_pow, if_neg (by omega)]
  rw [h1, h2, add_zero]

private lemma exists_odd_mem_of_odd_sum : ∀ {I : List ℕ}, Odd I.sum → ∃ i ∈ I, Odd i
  | [], h => by simp at h
  | a :: t, h => by
    simp only [List.sum_cons] at h
    rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ha
    · rcases h with ⟨s, hs⟩
      have ht : Odd t.sum := ⟨s - r, by omega⟩
      rcases exists_odd_mem_of_odd_sum ht with ⟨i, hi, hodd⟩
      exact ⟨i, List.mem_cons_of_mem _ hi, hodd⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

/-- Every Stiefel–Whitney number of odd-dimensional `ℝℙ^{2k+1}` vanishes identically. -/
theorem rpSWNumber_odd_dim_eq_zero (k : ℕ) (I : List ℕ) (hI : I.sum = 2 * k + 1) :
    rpSWNumber (2 * k + 1) I = 0 := by
  rcases exists_odd_mem_of_odd_sum ⟨k, hI⟩ with ⟨i, hi, ⟨j, rfl⟩⟩
  exact List.prod_eq_zero (List.mem_map.mpr ⟨2 * j + 1, hi, rpSW_odd_dim_odd_deg k j⟩)

/-! ### Total Chern Class and Characteristic Numbers of `ℂℙⁿ` -/

noncomputable def cpTotalChern (n : ℕ) : Polynomial ℤ := (1 + X) ^ (n + 1) - X ^ (n + 1)
noncomputable def cpChern (n k : ℕ) : ℤ := (cpTotalChern n).coeff k
theorem cpChern_eq_choose (n k : ℕ) (hk : k ≤ n) : cpChern n k = ((n + 1).choose k : ℤ) := by
  have hne : k ≠ n + 1 := by omega
  simp [cpChern, cpTotalChern, one_add_X_pow_coeff, coeff_X_pow, hne]
theorem cpChern_one (n : ℕ) (hn : 1 ≤ n) : cpChern n 1 = n + 1 := by
  rw [cpChern_eq_choose n 1 hn, Nat.choose_one_right]; push_cast; rfl
theorem cpChern_top (n : ℕ) : cpChern n n = n + 1 := by
  rw [cpChern_eq_choose n n le_rfl, Nat.choose_succ_self_right]; push_cast; rfl
theorem cp_spin_iff (n : ℕ) (hn : 1 ≤ n) : ((cpChern n 1 : ℤ) : ZMod 2) = 0 ↔ Odd n := by
  rw [cpChern_one n hn, show (((n : ℤ) + 1 : ℤ) : ZMod 2) = ((n + 1 : ℕ) : ZMod 2) by push_cast; rfl,
    zmod2_natCast_eq_zero_iff, Nat.odd_iff]; omega
theorem cp2_characteristic_numbers :
    cpChern 2 1 = 3 ∧ cpChern 2 2 = 3 ∧ (cpChern 2 1) ^ 2 - 2 * cpChern 2 2 = 3 ∧
      (cpChern 2 1) ^ 2 + cpChern 2 2 = 12 ∧ ((cpChern 2 1 : ℤ) : ZMod 2) = 1 := by
  have h1 : cpChern 2 1 = 3 := by rw [cpChern_one 2 (by decide)]; norm_num
  have h2 : cpChern 2 2 = 3 := by rw [cpChern_top 2]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num, by rw [h1, h2]; norm_num, by rw [h1]; decide⟩

/-! ## Part 5: Low-Dimensional Sanity Checks (`n = 1..8`) & Master Summary -/

private lemma rpSW_triple {n : ℕ} {a b c : ZMod 2}
    (h1 : rpSW n 1 = a) (h2 : rpSW n 2 = b) (hc : b + a ^ 2 = c) :
    rpSW n 1 = a ∧ rpSW n 2 = b ∧ rpSW n 2 + (rpSW n 1) ^ 2 = c := ⟨h1, h2, by rw [h1, h2, hc]⟩

/-- Exact `(w₁, w₂, w₂ + w₁²)` values on `ℝℙⁿ` for `n = 1, …, 8`. -/
theorem rp_low_dim_sanity :
    (rpSW 1 1 = 0 ∧ rpSW 1 2 = 0 ∧ rpSW 1 2 + (rpSW 1 1) ^ 2 = 0) ∧
    (rpSW 2 1 = 1 ∧ rpSW 2 2 = 1 ∧ rpSW 2 2 + (rpSW 2 1) ^ 2 = 0) ∧
    (rpSW 3 1 = 0 ∧ rpSW 3 2 = 0 ∧ rpSW 3 2 + (rpSW 3 1) ^ 2 = 0) ∧
    (rpSW 4 1 = 1 ∧ rpSW 4 2 = 0 ∧ rpSW 4 2 + (rpSW 4 1) ^ 2 = 1) ∧
    (rpSW 5 1 = 0 ∧ rpSW 5 2 = 1 ∧ rpSW 5 2 + (rpSW 5 1) ^ 2 = 1) ∧
    (rpSW 6 1 = 1 ∧ rpSW 6 2 = 1 ∧ rpSW 6 2 + (rpSW 6 1) ^ 2 = 0) ∧
    (rpSW 7 1 = 0 ∧ rpSW 7 2 = 0 ∧ rpSW 7 2 + (rpSW 7 1) ^ 2 = 0) ∧
    (rpSW 8 1 = 1 ∧ rpSW 8 2 = 0 ∧ rpSW 8 2 + (rpSW 8 1) ^ 2 = 1) :=
  ⟨rpSW_triple (by rw [rpSW_one 1 (by decide)]; decide) (rpSW_eq_zero_of_gt 1 2 (by decide)) (by decide),
   rpSW_triple (by rw [rpSW_one 2 (by decide)]; decide) (by rw [rpSW_two 2 (by decide)]; decide) (by decide),
   rpSW_triple (by rw [rpSW_one 3 (by decide)]; decide) (by rw [rpSW_two 3 (by decide)]; decide) (by decide),
   rpSW_triple (by rw [rpSW_one 4 (by decide)]; decide) (by rw [rpSW_two 4 (by decide)]; decide) (by decide),
   rpSW_triple (by rw [rpSW_one 5 (by decide)]; decide) (by rw [rpSW_two 5 (by decide)]; decide) (by decide),
   rpSW_triple (by rw [rpSW_one 6 (by decide)]; decide) (by rw [rpSW_two 6 (by decide)]; decide) (by decide),
   rpSW_triple (by rw [rpSW_one 7 (by decide)]; decide) (by rw [rpSW_two 7 (by decide)]; decide) (by decide),
   rpSW_triple (by rw [rpSW_one 8 (by decide)]; decide) (by rw [rpSW_two 8 (by decide)]; decide) (by decide)⟩

/-- Master summary combining the `Bℤ_m` periodic resolution, Atiyah–Hirzebruch `E²` order bounds
(`16` for `m = 2`, `m²` for odd `m`), Wu's formula, tangential-structure criteria on `ℝℙⁿ` and `ℂℙⁿ`,
and Stiefel–Whitney cobordism numbers. -/
theorem cyclic_classifying_homology_and_wu_master :
    (∀ m : ℕ, 1 ≤ m → ahssE2SpinTotal5Card m = m ^ 2 * (Nat.gcd m 2) ^ 2) ∧
    ahssE2SpinTotal5Card 2 = 16 ∧ ahssE2SpinTotal5Card 3 = 9 ∧ ahssE2SpinTotal5Card 5 = 25 ∧
    (∀ m : ℕ, Odd m → ahssE2SpinTotal5Card m = m ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n → (rpSW n 1 = 0 ↔ Odd n)) ∧
    (∀ n : ℕ, 2 ≤ n → (rpSW n 1 = 0 ∧ rpSW n 2 = 0 ↔ n % 4 = 3)) ∧
    (∀ n : ℕ, 2 ≤ n → (rpSW n 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 3)) ∧
    (∀ n : ℕ, 2 ≤ n → (rpSW n 2 + (rpSW n 1) ^ 2 = 0 ↔ n % 4 = 2 ∨ n % 4 = 3)) ∧
    (∀ n : ℕ, rpTotalSqWu n = rpTotalSW n) ∧
    (∀ k : ℕ, rpSWNumber (2 * k) (List.replicate (2 * k) 1) = 1) ∧
    (∀ k : ℕ, ∀ I : List ℕ, I.sum = 2 * k + 1 → rpSWNumber (2 * k + 1) I = 0) ∧
    (∀ n : ℕ, 1 ≤ n → (((cpChern n 1 : ℤ) : ZMod 2) = 0 ↔ Odd n)) :=
  ⟨ahssE2SpinTotal5Card_eq, ahssE2SpinTotal5Card_two, ahssE2SpinTotal5Card_three,
   ahssE2SpinTotal5Card_five, ahssE2SpinTotal5Card_odd, rp_orientable_iff, rp_spin_iff,
   rp_pinPlus_iff, rp_pinMinus_iff, rp_wu_formula_poly, rpSWNumber_even_nonvanishing,
   rpSWNumber_odd_dim_eq_zero, cp_spin_iff⟩

end EverythingIsALie.Topology.BordismHomology
