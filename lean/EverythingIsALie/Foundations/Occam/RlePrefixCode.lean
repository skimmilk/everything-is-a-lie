/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Occam.PrefixFreeKraft

/-!
# Universal Prefix-Free Code Combinator and Order-Preserving Run-Length Encoding

Implements the universal two-code prefix-free combinator `PrefixFreeEncoder.chooseShortest`
(`1 + min(L₁, L₂)`) and globally injective, order-preserving run-length list encoding
(`rleEncode` / `rleDecode` / `rleListEncoder`), providing the shared building blocks for the
single project-wide `LieModelSpec` prior in `OccamMenuContract`.
-/

namespace EverythingIsALie.Foundations.Occam
open EverythingIsALie.Foundations.Parameters
/-- Universal 1-bit prefix-free combinator selecting the shorter codeword of `E₁` or `E₂`. -/
def PrefixFreeEncoder.chooseShortest {α : Type*} (E₁ E₂ : PrefixFreeEncoder α) :
    PrefixFreeEncoder α where
  encode a := if E₁.descLen a ≤ E₂.descLen a then false :: E₁.encode a else true :: E₂.encode a
  prefixFree a b h := by
    rcases h with ⟨w, hw⟩
    by_cases ha : E₁.descLen a ≤ E₂.descLen a <;> by_cases hb : E₁.descLen b ≤ E₂.descLen b <;>
      simp only [ha, hb, ↓reduceIte, List.cons_append] at hw
    · exact E₁.prefixFree a b ⟨w, (List.cons.inj hw).2⟩
    · cases hw
    · cases hw
    · exact E₂.prefixFree a b ⟨w, (List.cons.inj hw).2⟩

/-- Exact bit length of `chooseShortest`: `1 + min (E₁.descLen a) (E₂.descLen a)`. -/
theorem chooseShortest_descLen {α : Type*} (E₁ E₂ : PrefixFreeEncoder α) (a : α) :
    (E₁.chooseShortest E₂).descLen a = 1 + min (E₁.descLen a) (E₂.descLen a) := by
  change (if E₁.descLen a ≤ E₂.descLen a then false :: E₁.encode a else true :: E₂.encode a).length = _
  by_cases h : E₁.descLen a ≤ E₂.descLen a
  · rw [if_pos h, List.length_cons]; change E₁.descLen a + 1 = _; omega
  · rw [if_neg h, List.length_cons]; change E₂.descLen a + 1 = _; omega

/-- Lossless, order-preserving run-length encoding collapsing consecutive equal entries into
`(count - 1, x)` (`k = 0` for multiplicity `1`, `k = 1` for `2`, `k = 2` for `3`, etc.). -/
def rleEncode {α : Type*} [DecidableEq α] : List α → List (ℕ × α)
  | [] => []
  | x :: xs =>
      match rleEncode xs with
      | (k, y) :: rest => if x = y then (k + 1, y) :: rest else (0, x) :: (k, y) :: rest
      | [] => [(0, x)]

/-- Exact left inverse of `rleEncode`, expanding `(k, x)` into `k + 1` consecutive copies of `x`. -/
def rleDecode {α : Type*} : List (ℕ × α) → List α
  | [] => []
  | (k, x) :: rest => List.replicate (k + 1) x ++ rleDecode rest

/-- `rleDecode` recovers every list losslessly without discarding order. -/
theorem rleDecode_rleEncode {α : Type*} [DecidableEq α] (xs : List α) :
    rleDecode (rleEncode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [rleEncode]
      cases h : rleEncode xs with
      | nil => rw [h] at ih; simp [rleDecode] at ih ⊢; exact ih
      | cons p rest =>
          rcases p with ⟨k, y⟩; rw [h] at ih
          by_cases hxy : x = y
          · subst hxy; simp [rleDecode, List.replicate_succ] at ih ⊢; exact ih
          · simp [hxy, rleDecode] at ih ⊢; exact ih

/-- Global injectivity of `rleEncode` on all lists `List α` (order-preserving, lossless). -/
theorem rleEncode_injective {α : Type*} [DecidableEq α] :
    Function.Injective (rleEncode (α := α)) := fun a b h => by
  have := congrArg rleDecode h
  rwa [rleDecode_rleEncode, rleDecode_rleEncode] at this

/-- Mapping by a function injective on elements of `xs` commutes with `rleEncode`. -/
theorem rleEncode_map_on {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (xs : List α) (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    rleEncode (xs.map f) = (rleEncode xs).map fun p => (p.1, f p.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have ih' := ih fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      simp only [List.map_cons, rleEncode, ih']
      cases h : rleEncode xs with
      | nil => rfl
      | cons p rest =>
          rcases p with ⟨k, y⟩
          have hy : y ∈ xs := by
            have hdec := rleDecode_rleEncode xs
            rw [h] at hdec
            rw [← hdec]; simp [rleDecode, List.replicate_succ]
          have hiff : f x = f y ↔ x = y :=
            ⟨hinj x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy), congrArg f⟩
          by_cases hxy : x = y
          · simp [hxy]
          · have hfne : f x ≠ f y := fun hf => hxy (hiff.mp hf)
            simp [hxy, hfne]

/-- Prefix-free run-length list encoder over any type with decidable equality. -/
def rleListEncoder {α : Type*} [DecidableEq α] (E : PrefixFreeEncoder α) :
    PrefixFreeEncoder (List α) :=
  (listEncoder (eliasGammaEncoder.prod E)).comap rleEncode rleEncode_injective

/-- Exact bit-length decomposition of `rleListEncoder E`. -/
theorem rleListEncoder_descLen {α : Type*} [DecidableEq α] (E : PrefixFreeEncoder α) (xs : List α) :
    (rleListEncoder E).descLen xs =
      eliasGammaEncoder.descLen (rleEncode xs).length +
      ((rleEncode xs).map fun p => eliasGammaEncoder.descLen p.1 + E.descLen p.2).sum := by
  change (listEncoder (eliasGammaEncoder.prod E)).descLen (rleEncode xs) = _
  rw [listEncoder_descLen]
  congr 1; apply congrArg List.sum; apply List.map_congr_left
  intro p _; rcases p with ⟨k, x⟩
  change (eliasGammaEncoder.encode k ++ E.encode x).length = _
  simp [PrefixFreeEncoder.descLen]

/-- Order-preservation sanity check: `[a, b]` and `[b, a]` (`a ≠ b`) receive distinct RLE lists. -/
theorem rleEncode_order_sensitive_list {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    rleEncode [a, b] ≠ rleEncode [b, a] :=
  fun h => hab (List.cons.inj (rleEncode_injective h)).1

end EverythingIsALie.Foundations.Occam