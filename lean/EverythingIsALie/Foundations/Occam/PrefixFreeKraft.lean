/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EverythingIsALie.Foundations.Parameters.Parameter

/-!
# Self-Delimiting Prefix-Free Codes, Exact Kraft Inequality, and Infinite-Menu Union Bounds

Provides the information-theoretic foundation for bounded and unbounded Occam model menus:
1. Bitstrings (`BitString`), the prefix relation (`IsPrefix`), pairwise prefix-free lists
   (`IsPrefixFree`), and injective prefix-free encoders (`PrefixFreeEncoder α`).
2. Exact finite and infinite-menu Kraft inequalities (`kraft_inequality_finset`,
   `kraft_inequality_list`, `kraft_inequality_real`, `kraft_sum_le_one`) proved via
   pairwise-disjoint dyadic intervals in `[0, 2^N)`.
3. Self-delimiting `PrefixFreeEncoder` combinators: `unit`, `bool`, Elias-gamma `ℕ` (length
   `2 * Nat.log2 (n + 1) + 1`), signed `ℤ`, rational `ℚ`, products `α × β`, dependent pairs
   `Σ a, β a`, tagged sums `α ⊕ β`, fixed-length tuples `Fin n → α`, variable-length lists
   `List α`, and injective pullback `comap`, with exact bit-length composition formulas.
4. Remaining-`α` budget accounting (`alphaShare`, `remainingAlphaOf`), monotone `+1`-bit
   Occam halving (`extra_bit_halves_alphaShare`), infinite-tail union bounds, and an
   `ENNReal` Lebesgue probability-mass union bound over prefix-free winning sets.
-/

open MeasureTheory Set

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Parameters
/-! ## 1. Bitstrings, Prefix Relation, and Prefix-Free Codes -/

/-- Finite binary string used for self-delimiting model descriptions. -/
abbrev BitString := List Bool

/-- `u` is a prefix of `v` when `v` extends `u` by some suffix `w`. -/
def IsPrefix (u v : BitString) : Prop := ∃ w, u ++ w = v

/-- A list of bitstrings is prefix-free when no entry at a distinct index is a prefix of another. -/
def IsPrefixFree (codes : List BitString) : Prop :=
  ∀ (i j : Fin codes.length), i ≠ j → ¬ IsPrefix codes[i] codes[j]

/-- A finite set of bitstrings is prefix-free when no distinct element is a prefix of another. -/
def IsPrefixFreeSet (S : Finset BitString) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ IsPrefix u v

/-- A self-delimiting prefix-free binary encoder for values of type `α`. -/
structure PrefixFreeEncoder (α : Type*) where
  encode : α → BitString
  prefixFree : ∀ a b, IsPrefix (encode a) (encode b) → a = b

/-- Description length `L(a)` in bits under encoder `E`. -/
def PrefixFreeEncoder.descLen {α : Type*} (E : PrefixFreeEncoder α) (a : α) : ℕ :=
  (E.encode a).length

theorem IsPrefix.refl (u : BitString) : IsPrefix u u := ⟨[], List.append_nil u⟩

theorem IsPrefix.trans {u v w : BitString} (h1 : IsPrefix u v) (h2 : IsPrefix v w) :
    IsPrefix u w := by
  rcases h1 with ⟨s, rfl⟩; rcases h2 with ⟨t, rfl⟩; exact ⟨s ++ t, by simp [List.append_assoc]⟩

theorem IsPrefix.length_le {u v : BitString} (h : IsPrefix u v) : u.length ≤ v.length := by
  rcases h with ⟨w, rfl⟩; simp

theorem IsPrefix.eq_of_length_eq {u v : BitString} (h : IsPrefix u v) (hlen : u.length = v.length) :
    u = v := by
  rcases h with ⟨w, rfl⟩
  have hw : w = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_append] at hlen; omega)
  simp [hw]

theorem isPrefix_or_of_append_prefix {u₁ v₁ u₂ v₂ : BitString}
    (h : IsPrefix (u₁ ++ v₁) (u₂ ++ v₂)) : IsPrefix u₁ u₂ ∨ IsPrefix u₂ u₁ := by
  rcases h with ⟨w, hw⟩; rw [List.append_assoc] at hw
  rcases List.append_eq_append_iff.mp hw with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
  · exact Or.inl ⟨s, hs.symm⟩
  · exact Or.inr ⟨s, hs.symm⟩

theorem PrefixFreeEncoder.injective {α : Type*} (E : PrefixFreeEncoder α) :
    Function.Injective E.encode := fun _ _ h => E.prefixFree _ _ (h ▸ IsPrefix.refl _)

theorem IsPrefixFree.nodup {codes : List BitString} (h : IsPrefixFree codes) : codes.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij; by_contra hne
  dsimp only at hij
  exact h i j hne (by change IsPrefix codes[i.1] codes[j.1]; rw [hij]; exact IsPrefix.refl _)

theorem PrefixFreeEncoder.isPrefixFree_map {α : Type*} (E : PrefixFreeEncoder α)
    {xs : List α} (hnd : xs.Nodup) : IsPrefixFree (xs.map E.encode) := by
  intro i j hij hpre
  change IsPrefix (xs.map E.encode)[i.1] (xs.map E.encode)[j.1] at hpre
  rw [List.getElem_map, List.getElem_map] at hpre
  have heq : xs[i.1]'(by simpa using i.isLt) = xs[j.1]'(by simpa using j.isLt) := E.prefixFree _ _ hpre
  have hfin : (⟨i.1, by simpa using i.isLt⟩ : Fin xs.length) = ⟨j.1, by simpa using j.isLt⟩ :=
    (List.nodup_iff_injective_getElem.mp hnd) heq
  have hval : i.1 = j.1 := Fin.mk.inj hfin
  exact hij (Fin.ext hval)

theorem PrefixFreeEncoder.isPrefixFreeSet_image {α : Type*} [DecidableEq α]
    (E : PrefixFreeEncoder α) (S : Finset α) : IsPrefixFreeSet (S.image E.encode) := by
  intro u hu v hv huv hpre
  rcases Finset.mem_image.mp hu with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨b, _, rfl⟩
  exact huv (congrArg E.encode (E.prefixFree a b hpre))

/-! ## 2. Dyadic Intervals and the Exact Kraft Inequality -/

/-- Big-endian integer value of a bitstring in `[0, 2^u.length)`. -/
def bitsToNat : BitString → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + bitsToNat bs

theorem bitsToNat_lt (u : BitString) : bitsToNat u < 2 ^ u.length := by
  induction u with
  | nil => simp [bitsToNat]
  | cons b bs ih => cases b <;> simp [bitsToNat, pow_succ, mul_two] <;> omega

theorem bitsToNat_append (u w : BitString) :
    bitsToNat (u ++ w) = bitsToNat u * 2 ^ w.length + bitsToNat w := by
  induction u with
  | nil => simp [bitsToNat]
  | cons b bs ih => simp only [List.cons_append, bitsToNat, List.length_append, pow_add, ih]; ring

theorem bitsToNat_inj_of_length_eq {u v : BitString} (hlen : u.length = v.length)
    (hval : bitsToNat u = bitsToNat v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hlen
  | cons b₁ bs₁ ih =>
    cases v with
    | nil => simp at hlen
    | cons b₂ bs₂ =>
      have hblen : bs₁.length = bs₂.length := by simpa using hlen
      have h1 : bitsToNat bs₁ < 2 ^ bs₂.length := hblen ▸ bitsToNat_lt bs₁
      have h2 := bitsToNat_lt bs₂
      simp only [bitsToNat, hblen] at hval
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hval ⊢ <;> omega
      subst hb
      exact congrArg (b₁ :: ·) (ih hblen (by omega))

/-- Dyadic interval of all length-`N` completions of bitstring `u` inside `[0, 2^N)`. -/
def dyadicInterval (N : ℕ) (u : BitString) : Finset ℕ :=
  Finset.Ico (bitsToNat u * 2 ^ (N - u.length)) ((bitsToNat u + 1) * 2 ^ (N - u.length))

theorem card_dyadicInterval (N : ℕ) (u : BitString) :
    (dyadicInterval N u).card = 2 ^ (N - u.length) := by
  rw [dyadicInterval, Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]

theorem dyadicInterval_subset_range {N : ℕ} {u : BitString} (hu : u.length ≤ N) :
    dyadicInterval N u ⊆ Finset.range (2 ^ N) := by
  intro k hk; simp only [dyadicInterval, Finset.mem_Ico, Finset.mem_range] at hk ⊢
  have h2 : (bitsToNat u + 1) * 2 ^ (N - u.length) ≤ 2 ^ u.length * 2 ^ (N - u.length) :=
    Nat.mul_le_mul_right _ (bitsToNat_lt u)
  rw [← pow_add, Nat.add_sub_cancel' hu] at h2; omega

private lemma dyadicInterval_subset_of_take {N : ℕ} {v : BitString} {m : ℕ}
    (hm : m ≤ v.length) (hv : v.length ≤ N) :
    dyadicInterval N v ⊆ dyadicInterval N (v.take m) := by
  intro k hk
  have htlen : (v.take m).length = m := List.length_take_of_le hm
  have hdlen : (v.drop m).length = v.length - m := List.length_drop
  have hval : bitsToNat v = bitsToNat (v.take m) * 2 ^ (v.length - m) + bitsToNat (v.drop m) := by
    conv_lhs => rw [← List.take_append_drop m v]; rw [bitsToNat_append, hdlen]
  have hdrop_lt : bitsToNat (v.drop m) < 2 ^ (v.length - m) := hdlen ▸ bitsToNat_lt (v.drop m)
  have hpow : 2 ^ (N - m) = 2 ^ (v.length - m) * 2 ^ (N - v.length) := by rw [← pow_add]; congr 1; omega
  simp only [dyadicInterval, Finset.mem_Ico, htlen] at hk ⊢
  have hlo : bitsToNat (v.take m) * 2 ^ (N - m) ≤ bitsToNat v * 2 ^ (N - v.length) := by
    rw [hval, hpow, ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hhi : (bitsToNat v + 1) * 2 ^ (N - v.length) ≤ (bitsToNat (v.take m) + 1) * 2 ^ (N - m) := by
    rw [hpow, ← mul_assoc]; refine Nat.mul_le_mul_right _ ?_; rw [hval, Nat.add_mul, one_mul]; omega
  omega

private lemma eq_of_not_disjoint_dyadicInterval_same_len {N : ℕ} {u w : BitString}
    (hlen : u.length = w.length) (hk : ∃ k, k ∈ dyadicInterval N u ∧ k ∈ dyadicInterval N w) :
    u = w := by
  rcases hk with ⟨k, hku, hkw⟩; simp only [dyadicInterval, Finset.mem_Ico, hlen] at hku hkw
  set D := 2 ^ (N - w.length)
  have hval : bitsToNat u = bitsToNat w := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (bitsToNat u + 1) * D ≤ bitsToNat w * D := Nat.mul_le_mul_right D hlt
      omega
    · have : (bitsToNat w + 1) * D ≤ bitsToNat u * D := Nat.mul_le_mul_right D hgt
      omega
  exact bitsToNat_inj_of_length_eq hlen hval

theorem disjoint_dyadicInterval_of_not_prefix {N : ℕ} {u v : BitString}
    (hu : u.length ≤ N) (hv : v.length ≤ N) (huv : ¬ IsPrefix u v) (hvu : ¬ IsPrefix v u) :
    Disjoint (dyadicInterval N u) (dyadicInterval N v) := by
  rw [Finset.disjoint_left]; intro k hku hkv
  rcases le_total u.length v.length with hle | hle
  · have heq : u = v.take u.length :=
      eq_of_not_disjoint_dyadicInterval_same_len (List.length_take_of_le hle).symm
        ⟨k, hku, dyadicInterval_subset_of_take hle hv hkv⟩
    exact huv ⟨v.drop u.length, (congrArg (· ++ v.drop u.length) heq).trans (List.take_append_drop _ _)⟩
  · have heq : v = u.take v.length :=
      eq_of_not_disjoint_dyadicInterval_same_len (List.length_take_of_le hle).symm
        ⟨k, hkv, dyadicInterval_subset_of_take hle hu hku⟩
    exact hvu ⟨u.drop v.length, (congrArg (· ++ u.drop v.length) heq).trans (List.take_append_drop _ _)⟩

/-- **Integer Kraft Bound:** for any prefix-free finite set `S` of bitstrings with max length `≤ N`,
`∑ u ∈ S, 2^(N - u.length) ≤ 2^N`. -/
theorem kraft_nat_sum_le_pow {S : Finset BitString} (hpf : IsPrefixFreeSet S) {N : ℕ}
    (hN : ∀ u ∈ S, u.length ≤ N) : ∑ u ∈ S, 2 ^ (N - u.length) ≤ 2 ^ N := by
  have hdisj : (S : Set BitString).PairwiseDisjoint (dyadicInterval N) := fun u hu v hv huv =>
    disjoint_dyadicInterval_of_not_prefix (hN u hu) (hN v hv) (hpf u hu v hv huv) (hpf v hv u hu huv.symm)
  calc ∑ u ∈ S, 2 ^ (N - u.length)
      = ∑ u ∈ S, (dyadicInterval N u).card := Finset.sum_congr rfl fun u _ => (card_dyadicInterval N u).symm
    _ = (S.biUnion (dyadicInterval N)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.range (2 ^ N)).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun u hu => dyadicInterval_subset_range (hN u hu))
    _ = 2 ^ N := Finset.card_range (2 ^ N)

/-- **Exact Rational Kraft Inequality (`Finset`):** `∑ c ∈ S, 2^(-c.length) ≤ 1`. -/
theorem kraft_inequality_finset {S : Finset BitString} (hpf : IsPrefixFreeSet S) :
    ∑ c ∈ S, (2 : ℚ)⁻¹ ^ c.length ≤ 1 := by
  let N := S.sup List.length
  have hN : ∀ u ∈ S, u.length ≤ N := fun u hu => Finset.le_sup (f := List.length) hu
  have hnat : (∑ u ∈ S, (2 ^ (N - u.length) : ℚ)) ≤ (2 : ℚ) ^ N := by
    exact_mod_cast kraft_nat_sum_le_pow hpf hN
  rw [← div_le_one (by positivity : (0 : ℚ) < (2 : ℚ) ^ N), Finset.sum_div] at hnat
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun u hu => ?_)) hnat
  have hmul : (2 : ℚ) ^ (N - u.length) * (2 : ℚ) ^ u.length = (2 : ℚ) ^ N := by
    rw [← pow_add, Nat.sub_add_cancel (hN u hu)]
  rw [inv_pow, ← hmul]; field_simp

/-- **Exact Rational Kraft Inequality (`List`):** `(codes.map (fun c => 2^(-c.length))).sum ≤ 1`. -/
theorem kraft_inequality_list {codes : List BitString} (hpf : IsPrefixFree codes) :
    (codes.map fun c => (2 : ℚ)⁻¹ ^ c.length).sum ≤ 1 := by
  have hnd : codes.Nodup := hpf.nodup
  have hset : IsPrefixFreeSet codes.toFinset := by
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
    exact hpf ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => huv (by cases heq; rfl))
  rw [← List.sum_toFinset _ hnd]; exact kraft_inequality_finset hset

/-- **Exact Real Kraft Inequality (`Finset`):** `∑ c ∈ S, (2 : ℝ)⁻¹ ^ c.length ≤ 1`. -/
theorem kraft_inequality_real {S : Finset BitString} (hpf : IsPrefixFreeSet S) :
    ∑ c ∈ S, (2 : ℝ)⁻¹ ^ c.length ≤ 1 := by
  simpa using Rat.cast_le (K := ℝ).mpr (kraft_inequality_finset hpf)

/-- **Encoder Kraft Inequality (`Finset`):** valid for any finite subset of an infinite type `α`. -/
theorem kraft_sum_le_one {α : Type*} [DecidableEq α] (E : PrefixFreeEncoder α) (S : Finset α) :
    ∑ m ∈ S, (2 : ℚ)⁻¹ ^ (E.encode m).length ≤ 1 := by
  rw [← Finset.sum_image (f := fun c : BitString => (2 : ℚ)⁻¹ ^ c.length) (g := E.encode)
    (fun a _ b _ h => E.injective h)]
  exact kraft_inequality_finset (E.isPrefixFreeSet_image S)

/-- **Encoder Kraft Inequality (`List`):** valid for any duplicate-free list over an infinite type `α`. -/
theorem kraft_sum_list_le_one {α : Type*} (E : PrefixFreeEncoder α) {menu : List α}
    (hnd : menu.Nodup) : (menu.map fun m => (2 : ℚ)⁻¹ ^ E.descLen m).sum ≤ 1 := by
  have hmap : (menu.map fun m => (2 : ℚ)⁻¹ ^ E.descLen m) =
      ((menu.map E.encode).map fun c => (2 : ℚ)⁻¹ ^ c.length) := by rw [List.map_map]; rfl
  rw [hmap]; exact kraft_inequality_list (E.isPrefixFree_map hnd)

/-! ## 3. Self-Delimiting Prefix-Free Encoder Combinators -/

/-- Pull back a prefix-free encoder along any injective map. -/
def PrefixFreeEncoder.comap {α β : Type*} (E : PrefixFreeEncoder α) (f : β → α)
    (hf : Function.Injective f) : PrefixFreeEncoder β where
  encode b := E.encode (f b)
  prefixFree _ _ h := hf (E.prefixFree _ _ h)

/-- Pulling back a prefix-free code along an injective map preserves prefix-freeness. -/
theorem prefixFree_of_inj {α β : Type*} (E : PrefixFreeEncoder α) {f : β → α}
    (hf : Function.Injective f) (a b : β) (h : IsPrefix (E.encode (f a)) (E.encode (f b))) :
    a = b :=
  (E.comap f hf).prefixFree a b h

/-- Concatenating two prefix-free codes preserves prefix-freeness. -/
theorem prefixFree_append {α β : Type*} (E₁ : PrefixFreeEncoder α) (E₂ : PrefixFreeEncoder β)
    {a₁ a₂ : α} {b₁ b₂ : β} (h : IsPrefix (E₁.encode a₁ ++ E₂.encode b₁) (E₁.encode a₂ ++ E₂.encode b₂)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : a₁ = a₂ := (isPrefix_or_of_append_prefix h).elim (E₁.prefixFree _ _)
    fun hp => (E₁.prefixFree _ _ hp).symm
  subst h1; rcases h with ⟨w, hw⟩; rw [List.append_assoc] at hw
  exact ⟨rfl, E₂.prefixFree _ _ ⟨w, List.append_cancel_left hw⟩⟩

/-- Prefix-free encoder for `Unit` (0 bits). -/
def unitEncoder : PrefixFreeEncoder Unit where
  encode _ := []
  prefixFree _ _ _ := rfl

/-- Prefix-free encoder for `Bool` (1 bit). -/
def boolEncoder : PrefixFreeEncoder Bool where
  encode b := [b]
  prefixFree _ _ h := by rcases h with ⟨w, hw⟩; exact (List.cons.inj hw).1

/-- Prefix-free product combinator `a, b ↦ E₁(a) ++ E₂(b)`. -/
def PrefixFreeEncoder.prod {α β : Type*} (E₁ : PrefixFreeEncoder α) (E₂ : PrefixFreeEncoder β) :
    PrefixFreeEncoder (α × β) where
  encode p := E₁.encode p.1 ++ E₂.encode p.2
  prefixFree _ _ h := Prod.ext (prefixFree_append E₁ E₂ h).1 (prefixFree_append E₁ E₂ h).2

theorem PrefixFreeEncoder.prod_descLen {α β : Type*} (E₁ : PrefixFreeEncoder α)
    (E₂ : PrefixFreeEncoder β) (p : α × β) :
    (E₁.prod E₂).descLen p = E₁.descLen p.1 + E₂.descLen p.2 := by
  simp [PrefixFreeEncoder.descLen, PrefixFreeEncoder.prod]

/-- Prefix-free dependent pair combinator `⟨a, b⟩ ↦ E₁(a) ++ E₂(a)(b)`. -/
def PrefixFreeEncoder.sigma {α : Type*} {β : α → Type*}
    (E₁ : PrefixFreeEncoder α) (E₂ : ∀ a, PrefixFreeEncoder (β a)) :
    PrefixFreeEncoder (Σ a, β a) where
  encode p := E₁.encode p.1 ++ (E₂ p.1).encode p.2
  prefixFree p q h := by
    have h1 : p.1 = q.1 := (isPrefix_or_of_append_prefix h).elim (E₁.prefixFree _ _)
      fun hp => (E₁.prefixFree _ _ hp).symm
    rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩; dsimp at h1; subst h1
    rcases h with ⟨w, hw⟩; rw [List.append_assoc] at hw
    have h2 : b₁ = b₂ := (E₂ a₁).prefixFree _ _ ⟨w, List.append_cancel_left hw⟩
    subst h2; rfl

/-- Prefix-free tagged sum combinator `inl a ↦ false :: E₁(a)`, `inr b ↦ true :: E₂(b)`. -/
def PrefixFreeEncoder.sum {α β : Type*} (E₁ : PrefixFreeEncoder α) (E₂ : PrefixFreeEncoder β) :
    PrefixFreeEncoder (α ⊕ β) where
  encode | .inl a => false :: E₁.encode a | .inr b => true :: E₂.encode b
  prefixFree x y h := by
    rcases h with ⟨w, hw⟩
    cases x <;> cases y <;> try cases hw
    · exact congrArg Sum.inl (E₁.prefixFree _ _ ⟨w, (List.cons.inj hw).2⟩)
    · exact congrArg Sum.inr (E₂.prefixFree _ _ ⟨w, (List.cons.inj hw).2⟩)

theorem PrefixFreeEncoder.sum_descLen_inl {α β : Type*} (E₁ : PrefixFreeEncoder α)
    (E₂ : PrefixFreeEncoder β) (a : α) :
    (E₁.sum E₂).descLen (.inl a) = E₁.descLen a + 1 := by
  simp [PrefixFreeEncoder.descLen, PrefixFreeEncoder.sum]

theorem PrefixFreeEncoder.sum_descLen_inr {α β : Type*} (E₁ : PrefixFreeEncoder α)
    (E₂ : PrefixFreeEncoder β) (b : β) :
    (E₁.sum E₂).descLen (.inr b) = E₂.descLen b + 1 := by
  simp [PrefixFreeEncoder.descLen, PrefixFreeEncoder.sum]

/-- Fixed-width `k`-bit LSB-first binary representation of `m mod 2^k`. -/
def natToBitsFixed : ℕ → ℕ → BitString
  | 0, _ => []
  | k + 1, m => (m % 2 == 1) :: natToBitsFixed k (m / 2)

/-- LSB-first decoder inverse to `natToBitsFixed`. -/
def bitsToNatLSB : BitString → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNatLSB bs

theorem natToBitsFixed_length (k m : ℕ) : (natToBitsFixed k m).length = k := by
  induction k generalizing m with | zero => rfl | succ k ih => simp [natToBitsFixed, ih]

theorem bitsToNatLSB_natToBitsFixed (k m : ℕ) :
    bitsToNatLSB (natToBitsFixed k m) = m % 2 ^ k := by
  induction k generalizing m with
  | zero => simp [natToBitsFixed, bitsToNatLSB, Nat.mod_one]
  | succ k ih =>
    simp only [natToBitsFixed, bitsToNatLSB, ih]
    have hlt : m % 2 + 2 * ((m / 2) % 2 ^ k) < 2 ^ (k + 1) := by
      have h1 : m % 2 < 2 := Nat.mod_lt m (by decide)
      have h2 : (m / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
      rw [pow_succ']; omega
    have hdecomp : m = 2 ^ (k + 1) * ((m / 2) / 2 ^ k) + (m % 2 + 2 * ((m / 2) % 2 ^ k)) := by
      have hd1 := Nat.div_add_mod m 2
      have hd2 := Nat.div_add_mod (m / 2) (2 ^ k)
      rw [pow_succ']; linarith
    have hmod : m % 2 ^ (k + 1) = m % 2 + 2 * ((m / 2) % 2 ^ k) := by
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod]; rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

private lemma unary_prefixFree {k₁ k₂ : ℕ} {r₁ r₂ : BitString}
    (h : IsPrefix (List.replicate k₁ true ++ [false] ++ r₁)
      (List.replicate k₂ true ++ [false] ++ r₂)) : k₁ = k₂ := by
  induction k₁ generalizing k₂ with
  | zero =>
    cases k₂ with | zero => rfl | succ k₂ => rcases h with ⟨w, hw⟩; simp [List.replicate_succ] at hw
  | succ k₁ ih =>
    cases k₂ with
    | zero => rcases h with ⟨w, hw⟩; simp [List.replicate_succ] at hw
    | succ k₂ =>
      rcases h with ⟨w, hw⟩
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hw
      exact congrArg Nat.succ (ih ⟨w, hw⟩)

/-- Elias-gamma self-delimiting binary encoding of `n : ℕ` (length `2 * Nat.log2 (n + 1) + 1`). -/
def eliasGamma (n : ℕ) : BitString :=
  let k := Nat.log2 (n + 1)
  List.replicate k true ++ [false] ++ natToBitsFixed k (n + 1 - 2 ^ k)

theorem eliasGamma_length (n : ℕ) : (eliasGamma n).length = 2 * Nat.log2 (n + 1) + 1 := by
  simp only [eliasGamma, List.length_append, List.length_replicate, List.length_singleton,
    natToBitsFixed_length]; omega

/-- Prefix-free Elias-gamma encoder for `ℕ`. -/
def eliasGammaEncoder : PrefixFreeEncoder ℕ where
  encode := eliasGamma
  prefixFree a b h := by
    have hk : Nat.log2 (a + 1) = Nat.log2 (b + 1) := unary_prefixFree h
    set k := Nat.log2 (a + 1)
    rcases h with ⟨w, hw⟩; simp only [eliasGamma, ← hk] at hw; rw [List.append_assoc] at hw
    have hbits : natToBitsFixed k (a + 1 - 2 ^ k) = natToBitsFixed k (b + 1 - 2 ^ k) :=
      IsPrefix.eq_of_length_eq ⟨w, List.append_cancel_left hw⟩ (by simp [natToBitsFixed_length])
    have ha_lo : 2 ^ k ≤ a + 1 := by
      have : Nat.log 2 (a + 1) = k := by rw [← Nat.log2_eq_log_two]
      rw [← this]; exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero a)
    have ha_hi : a + 1 < 2 ^ (k + 1) := by
      have : Nat.log 2 (a + 1) = k := by rw [← Nat.log2_eq_log_two]
      rw [← this]; exact Nat.lt_pow_succ_log_self (by decide) (a + 1)
    have hb_lo : 2 ^ k ≤ b + 1 := by
      have : Nat.log 2 (b + 1) = k := by rw [← Nat.log2_eq_log_two, ← hk]
      rw [← this]; exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero b)
    have hb_hi : b + 1 < 2 ^ (k + 1) := by
      have : Nat.log 2 (b + 1) = k := by rw [← Nat.log2_eq_log_two, ← hk]
      rw [← this]; exact Nat.lt_pow_succ_log_self (by decide) (b + 1)
    have hrem : a + 1 - 2 ^ k = b + 1 - 2 ^ k := by
      have hdec := congrArg bitsToNatLSB hbits
      rw [bitsToNatLSB_natToBitsFixed, bitsToNatLSB_natToBitsFixed,
        Nat.mod_eq_of_lt (by rw [pow_succ, mul_two] at ha_hi; omega),
        Nat.mod_eq_of_lt (by rw [pow_succ, mul_two] at hb_hi; omega)] at hdec
      exact hdec
    omega

/-- Prefix-free signed integer encoder (`1 + γ(|z|)` for `z ≥ 0`, `1 + γ(|z| - 1)` for `z < 0`). -/
def intEncoder : PrefixFreeEncoder ℤ :=
  (boolEncoder.prod eliasGammaEncoder).comap
    (fun z => if z < 0 then (true, z.natAbs - 1) else (false, z.natAbs))
    (fun a b h => by by_cases ha : a < 0 <;> by_cases hb : b < 0 <;> simp [ha, hb] at h <;> omega)

/-- Prefix-free rational encoder using reduced `(num, den - 1)`. -/
def ratEncoder : PrefixFreeEncoder ℚ :=
  (intEncoder.prod eliasGammaEncoder).comap (fun q => (q.num, q.den - 1)) fun a b h => by
    rcases Prod.mk.inj h with ⟨hnum, hden⟩
    exact Rat.ext hnum (by have := a.den_pos; have := b.den_pos; omega)

private lemma flatMap_prefixFree_of_length_eq {α : Type*} (E : PrefixFreeEncoder α)
    {xs ys : List α} (hlen : xs.length = ys.length)
    (h : IsPrefix (xs.flatMap E.encode) (ys.flatMap E.encode)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      have hxy : x = y := (isPrefix_or_of_append_prefix h).elim (E.prefixFree _ _)
        fun hp => (E.prefixFree _ _ hp).symm
      subst hxy; rcases h with ⟨w, hw⟩; rw [List.append_assoc] at hw
      exact congrArg (x :: ·) (ih (by simpa using hlen) ⟨w, List.append_cancel_left hw⟩)

/-- Prefix-free encoder for variable-length lists `List α` (Elias-gamma length + element codes). -/
def listEncoder {α : Type*} (E : PrefixFreeEncoder α) : PrefixFreeEncoder (List α) where
  encode xs := eliasGamma xs.length ++ xs.flatMap E.encode
  prefixFree xs ys h := by
    have hlen : xs.length = ys.length := (isPrefix_or_of_append_prefix h).elim
      (eliasGammaEncoder.prefixFree _ _) fun hp => (eliasGammaEncoder.prefixFree _ _ hp).symm
    rcases h with ⟨w, hw⟩; rw [hlen, List.append_assoc] at hw
    exact flatMap_prefixFree_of_length_eq E hlen ⟨w, List.append_cancel_left hw⟩

theorem listEncoder_descLen {α : Type*} (E : PrefixFreeEncoder α) (xs : List α) :
    (listEncoder E).descLen xs = eliasGammaEncoder.descLen xs.length + (xs.map E.descLen).sum := by
  simp only [PrefixFreeEncoder.descLen, listEncoder, List.length_append, List.length_flatMap,
    eliasGammaEncoder]
  rfl

/-- Prefix-free encoder for fixed-length tuples `Fin n → α` (no length prefix needed). -/
def finFunEncoder {α : Type*} {n : ℕ} (E : PrefixFreeEncoder α) :
    PrefixFreeEncoder (Fin n → α) where
  encode f := (List.ofFn f).flatMap E.encode
  prefixFree f g h := by
    have hlist : List.ofFn f = List.ofFn g := flatMap_prefixFree_of_length_eq E (by simp) h
    ext i; simpa [List.getElem?_ofFn] using congrArg (fun l => l[i.1]?) hlist

/-! ## 4. Alpha Shares, Remaining Budget, and Infinite-Menu Union Bounds -/

/-- Description-length probability budget `α · 2^(-L(m))` allocated to model `m`. -/
def alphaShare {α : Type*} (E : PrefixFreeEncoder α) (α₀ : ℚ) (m : α) : ℚ :=
  α₀ * (2 : ℚ)⁻¹ ^ E.descLen m

/-- Unspent probability budget `α · (1 - ∑_{m ∈ menu} 2^(-L(m)))` reserved for the infinite tail. -/
def remainingAlphaOf {α : Type*} (E : PrefixFreeEncoder α) (α₀ : ℚ) (menu : List α) : ℚ :=
  α₀ * (1 - (menu.map fun m => (2 : ℚ)⁻¹ ^ E.descLen m).sum)

theorem alphaShare_pos {α : Type*} (E : PrefixFreeEncoder α) {α₀ : ℚ} (hα : 0 < α₀) (m : α) :
    0 < alphaShare E α₀ m := by unfold alphaShare; positivity

/-- **Monotone Occam Penalty:** adding `+1` bit halves `α · 2^(-L(m))`. -/
theorem extra_bit_halves_alphaShare {α : Type*} (E : PrefixFreeEncoder α) (α₀ : ℚ)
    {m₁ m₂ : α} (h : E.descLen m₂ = E.descLen m₁ + 1) :
    alphaShare E α₀ m₂ = alphaShare E α₀ m₁ / 2 := by
  simp only [alphaShare, h, pow_succ]; ring

theorem alphaShare_anti_descLen {α : Type*} (E : PrefixFreeEncoder α) {α₀ : ℚ} (hα : 0 ≤ α₀)
    {m₁ m₂ : α} (h : E.descLen m₁ ≤ E.descLen m₂) :
    alphaShare E α₀ m₂ ≤ alphaShare E α₀ m₁ :=
  mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by norm_num) h) hα

theorem remainingAlphaOf_nonneg {α : Type*} (E : PrefixFreeEncoder α) {α₀ : ℚ} (hα : 0 ≤ α₀)
    {menu : List α} (hnd : menu.Nodup) : 0 ≤ remainingAlphaOf E α₀ menu :=
  mul_nonneg hα (sub_nonneg.mpr (kraft_sum_list_le_one E hnd))

theorem alphaShare_sum_add_remainingAlphaOf {α : Type*} (E : PrefixFreeEncoder α)
    (α₀ : ℚ) (menu : List α) :
    (menu.map (alphaShare E α₀)).sum + remainingAlphaOf E α₀ menu = α₀ := by
  have hmap : (menu.map (alphaShare E α₀)).sum =
      α₀ * (menu.map fun m => (2 : ℚ)⁻¹ ^ E.descLen m).sum := by
    induction menu with | nil => simp | cons m ms ih => simp [alphaShare, ih, mul_add]
  rw [hmap, remainingAlphaOf]; ring

/-- **Infinite-Tail Union Bound:** for any duplicate-free menu and any disjoint finite list `ext`
of unseen models beyond the size bound, the total `α`-share of `ext` is at most
`remainingAlphaOf E α₀ menu`, and the combined total stays `≤ α₀`. -/
theorem infinite_tail_alphaShare_le_remainingAlphaOf {α : Type*} (E : PrefixFreeEncoder α)
    {α₀ : ℚ} (hα : 0 ≤ α₀) {menu ext : List α} (hndM : menu.Nodup) (hndE : ext.Nodup)
    (hdisj : menu.Disjoint ext) :
    (ext.map (alphaShare E α₀)).sum ≤ remainingAlphaOf E α₀ menu ∧
    ((menu ++ ext).map (alphaShare E α₀)).sum ≤ α₀ := by
  have hndAll : (menu ++ ext).Nodup :=
    List.nodup_append.mpr ⟨hndM, hndE, fun a ha b hb hab => hdisj ha (hab ▸ hb)⟩
  have hkraft := kraft_sum_list_le_one E hndAll
  rw [List.map_append, List.sum_append] at hkraft
  have hsumMul : ∀ l : List α,
      (l.map (alphaShare E α₀)).sum = α₀ * (l.map fun m => (2 : ℚ)⁻¹ ^ E.descLen m).sum := fun l => by
    induction l with | nil => simp | cons m ms ih => simp [alphaShare, ih, mul_add]
  constructor
  · rw [hsumMul, remainingAlphaOf]; exact mul_le_mul_of_nonneg_left (by linarith) hα
  · rw [hsumMul, List.map_append, List.sum_append]
    exact (mul_le_mul_of_nonneg_left hkraft hα).trans_eq (mul_one α₀)

/-- **Measure-Theoretic Prefix-Free Family-Wise Union Bound:** if every winning model `m ∈ winners`
(a subset of a duplicate-free `menu`) has chance-fit volume fraction bounded by `p m < α · 2^(-L(m))`,
then the combined union volume fraction is bounded by `α - remainingAlphaOf E α menu` and strictly
less than `α`. -/
theorem measure_iUnion_le_alpha_of_prefixFree {α : Type*} [DecidableEq α] {n : ℕ}
    (E : PrefixFreeEncoder α) {α₀ : ℚ} (hα : 0 < α₀) {menu winners : List α}
    (hndM : menu.Nodup) (hsub : ∀ m ∈ winners, m ∈ menu)
    (B : Set (Obs n)) (T : α → Set (Obs n)) (p : α → ℚ)
    (hp_nn : ∀ m ∈ winners, 0 ≤ p m)
    (hp_lt : ∀ m ∈ winners, p m < alphaShare E α₀ m)
    (hvol : ∀ m ∈ winners, volume (B ∩ T m) / volume B ≤ ENNReal.ofReal ((p m : ℚ) : ℝ)) :
    volume (B ∩ ⋃ m ∈ winners, T m) / volume B ≤
      ENNReal.ofReal ((α₀ - remainingAlphaOf E α₀ menu : ℚ) : ℝ) ∧
    volume (B ∩ ⋃ m ∈ winners, T m) / volume B < ENNReal.ofReal (α₀ : ℝ) := by
  have hcov : B ∩ ⋃ m ∈ winners, T m ⊆ ⋃ m ∈ winners.toFinset, (B ∩ T m) := fun y ⟨hyB, hyU⟩ => by
    rcases Set.mem_iUnion₂.mp hyU with ⟨m, hm, hyT⟩
    exact Set.mem_iUnion₂.mpr ⟨m, List.mem_toFinset.mpr hm, hyB, hyT⟩
  have hstep1 : volume (B ∩ ⋃ m ∈ winners, T m) / volume B ≤
      ∑ m ∈ winners.toFinset, (volume (B ∩ T m) / volume B) := by
    calc volume (B ∩ ⋃ m ∈ winners, T m) / volume B
        ≤ volume (⋃ m ∈ winners.toFinset, (B ∩ T m)) / volume B :=
            ENNReal.div_le_div_right (measure_mono hcov) _
      _ ≤ (∑ m ∈ winners.toFinset, volume (B ∩ T m)) / volume B :=
            ENNReal.div_le_div_right (measure_biUnion_finset_le _ _) _
      _ = ∑ m ∈ winners.toFinset, (volume (B ∩ T m) / volume B) := by
            simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
  have hstep2 : ∑ m ∈ winners.toFinset, (volume (B ∩ T m) / volume B) ≤
      ENNReal.ofReal ((∑ m ∈ winners.toFinset, p m : ℚ) : ℝ) := by
    calc ∑ m ∈ winners.toFinset, (volume (B ∩ T m) / volume B)
        ≤ ∑ m ∈ winners.toFinset, ENNReal.ofReal ((p m : ℚ) : ℝ) :=
            Finset.sum_le_sum fun m hm => hvol m (List.mem_toFinset.mp hm)
      _ = ENNReal.ofReal (∑ m ∈ winners.toFinset, ((p m : ℚ) : ℝ)) :=
            (ENNReal.ofReal_sum_of_nonneg fun m hm =>
              Rat.cast_nonneg.mpr (hp_nn m (List.mem_toFinset.mp hm))).symm
      _ = ENNReal.ofReal ((∑ m ∈ winners.toFinset, p m : ℚ) : ℝ) := by push_cast; rfl
  have hsum_menu : ∑ m ∈ menu.toFinset, alphaShare E α₀ m = α₀ - remainingAlphaOf E α₀ menu := by
    have h1 := alphaShare_sum_add_remainingAlphaOf E α₀ menu; rw [List.sum_toFinset _ hndM]; linarith
  have hshare_le : ∑ m ∈ winners.toFinset, alphaShare E α₀ m ≤ α₀ - remainingAlphaOf E α₀ menu := by
    rw [← hsum_menu]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm => List.mem_toFinset.mpr (hsub m (List.mem_toFinset.mp hm)))
      fun m _ _ => (alphaShare_pos E hα m).le
  have hp_le_share : ∑ m ∈ winners.toFinset, p m ≤ ∑ m ∈ winners.toFinset, alphaShare E α₀ m :=
    Finset.sum_le_sum fun m hm => (hp_lt m (List.mem_toFinset.mp hm)).le
  have hp_lt_alpha : ∑ m ∈ winners.toFinset, p m < α₀ := by
    by_cases hne : winners.toFinset.Nonempty
    · have hstrict := Finset.sum_lt_sum_of_nonempty hne fun m hm => hp_lt m (List.mem_toFinset.mp hm)
      linarith [remainingAlphaOf_nonneg E hα.le hndM]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hα
  have hbound := hstep1.trans hstep2
  exact ⟨hbound.trans (ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (hp_le_share.trans hshare_le))),
    lt_of_le_of_lt hbound ((ENNReal.ofReal_lt_ofReal_iff (Rat.cast_pos.mpr hα)).mpr (Rat.cast_lt.mpr hp_lt_alpha))⟩

end EverythingIsALie.Foundations.Occam