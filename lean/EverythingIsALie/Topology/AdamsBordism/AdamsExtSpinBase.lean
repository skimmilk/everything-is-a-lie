/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.SteenrodA1Algebra

/-!
# Exact Minimal Free `𝒜(1)`-Resolution of `𝔽₂` (`S = 8, T = 15`)

Builds the sparse free `𝒜(1)`-morphism infrastructure, decidable bitmask exactness and
square-commutativity verifiers, and the exact minimal free `𝒜(1)`-resolution
`spinMinimalRes : MinimalA1Resolution trivialA1Module 8 15` of the trivial `𝒜(1)`-module `𝔽₂`.
-/

namespace EverythingIsALie.Topology.AdamsExtSpin

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra

/-! ### Part 1: Sparse Free `𝒜(1)`-Morphisms & Decidable Exactness Certification -/

/-- Homogeneous basis index `(i, b)` of `freeA1Sum L` in degree `t`. -/
abbrev BasisIdx (L : List ℕ) (t : ℕ) :=
  Σ i : Fin L.length, { b : Fin 8 // L.get i + basisDeg b = t }

/-- Explicit list of all homogeneous basis indices of `freeA1Sum L` in degree `t`. -/
def activeList (L : List ℕ) (t : ℕ) : List (BasisIdx L t) :=
  (List.finRange L.length).flatMap fun i =>
    (List.finRange 8).filterMap fun b =>
      if h : L.get i + basisDeg b = t then some ⟨i, ⟨b, h⟩⟩ else none

private lemma mem_activeList (L : List ℕ) (t : ℕ) (x : BasisIdx L t) :
    x ∈ activeList L t := by
  rcases x with ⟨i, ⟨b, hb⟩⟩
  simp only [activeList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  exact ⟨i, b, by rw [dif_pos hb]⟩

private lemma nodup_activeList (L : List ℕ) (t : ℕ) : (activeList L t).Nodup := by
  unfold activeList
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine (List.nodup_finRange 8).filterMap fun b₁ b₂ x h₁ h₂ => ?_
    split_ifs at h₁ h₂ with eq₁ eq₂ <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at h₁ h₂
    exact congrArg (fun p : BasisIdx L t => p.2.1) (h₁.trans h₂.symm)
  · refine (List.nodup_finRange L.length).imp_of_mem fun {i₁ i₂} _ _ hne => ?_
    intro x hx₁ hx₂
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨b₁, hb₁⟩; rcases hx₂ with ⟨b₂, hb₂⟩
    split_ifs at hb₁ hb₂
    exact hne (congrArg Sigma.fst ((Option.some.inj hb₁).trans (Option.some.inj hb₂).symm))

private def basisEquiv (L : List ℕ) (t : ℕ) : Fin (activeList L t).length ≃ BasisIdx L t where
  toFun k := (activeList L t)[k]
  invFun x := ⟨(activeList L t).idxOf x, List.idxOf_lt_length_of_mem (mem_activeList L t x)⟩
  left_inv k := Fin.ext (List.Nodup.idxOf_getElem (nodup_activeList L t) k.1 k.2)
  right_inv x := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_activeList L t x))

/-- Sparse specification of generator images for a free `𝒜(1)`-module homomorphism. -/
def specImgs (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool) :
    ∀ i : Fin L₁.length, (freeA1Sum L₂).carrier (L₁.get i) :=
  fun i j c => if spec i.1 j.1 c.1 then 1 else 0

/-- Construct an `A1Hom (freeA1Sum L₁) (freeA1Sum L₂)` from a Boolean sparse table `spec`. -/
def mkFreeHom (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool) :
    A1Hom (freeA1Sum L₁) (freeA1Sum L₂) :=
  (freeA1SumHomEquiv L₁ (freeA1Sum L₂)).symm (specImgs L₁ L₂ spec)

lemma isMinimalDiff_mkFreeHom (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool)
    (h0 : ∀ i j, spec i j 0 = false) :
    IsMinimalDiff (mkFreeHom L₁ L₂ spec) := by
  intro i j hdeg
  have hval : (mkFreeHom L₁ L₂ spec).toFun (L₁.get i) (freeA1SumGen L₁ i) =
      specImgs L₁ L₂ spec i :=
    congrFun ((freeA1SumHomEquiv L₁ (freeA1Sum L₂)).right_inv (specImgs L₁ L₂ spec)) i
  rw [hval]
  simp [specImgs, h0 i.1 j.1]

private lemma freeA1Sum_castDeg_apply (L : List ℕ) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (x : (freeA1Sum L).carrier t₁) (j : Fin L.length)
    (b' : { b : Fin 8 // L.get j + basisDeg b = t₂ }) :
    (freeA1Sum L).castDeg h x j b' = x j ⟨b'.1, b'.2.trans h.symm⟩ := by
  subst h; rfl

private lemma sum_carrier_apply {ι : Type*} (L : List ℕ) (t : ℕ)
    (s : Finset ι) (F : ι → (freeA1Sum L).carrier t)
    (j : Fin L.length) (b' : { b : Fin 8 // L.get j + basisDeg b = t }) :
    (∑ i ∈ s, F i) j b' = ∑ i ∈ s, F i j b' := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact congrArg (F a j b' + ·) ih

private lemma foldl_xor_zmod2 {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    (if l.foldl (fun acc a => if f a then !acc else acc) init then (1 : ZMod 2) else 0) =
    (if init then 1 else 0) + (l.map fun a => if f a then (1 : ZMod 2) else 0).sum := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
           rfl
  | cons a xs ih =>
    rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    set S := (xs.map fun a => if f a then (1 : ZMod 2) else 0).sum
    cases init <;> cases f a <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add, ← add_assoc]
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_add]

private lemma finRange_map_sum {α : Type*} [AddCommMonoid α] {n : ℕ} (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ k : Fin n, f k := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1; ext k; simp

/-- Boolean matrix entry of `mkFreeHom L₁ L₂ spec` from basis element `(i, b)` to `(j, b')`. -/
def entryBool (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool)
    (i : Fin L₁.length) (b : Fin 8) (j : Fin L₂.length) (b' : Fin 8) : Bool :=
  (List.finRange 8).foldl (fun acc c =>
    if decide (L₂.get j + basisDeg c = L₁.get i) &&
       (basisMul b c == some b') && spec i.1 j.1 c
    then !acc else acc) false

private lemma entryBool_to_zmod2 (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool)
    (i : Fin L₁.length) (b : Fin 8) (j : Fin L₂.length) (b' : Fin 8) :
    (if entryBool L₁ L₂ spec i b j b' then (1 : ZMod 2) else 0) =
    ∑ c : { c : Fin 8 // L₂.get j + basisDeg c = L₁.get i },
      if basisMul b c.1 = some b' then (if spec i.1 j.1 c.1 then 1 else 0) else 0 := by
  unfold entryBool
  rw [foldl_xor_zmod2, if_neg Bool.false_ne_true, zero_add, finRange_map_sum]
  have hsub : ∀ (p : Fin 8 → Prop) [DecidablePred p] (g : Fin 8 → ZMod 2),
      (∑ c : { c : Fin 8 // p c }, g c.1) = ∑ c : Fin 8, if p c then g c else 0 := by
    intro p _ g
    rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter p)]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun c => by simp) _ _ fun _ => rfl
  rw [hsub (fun c => L₂.get j + basisDeg c = L₁.get i)
    (fun c => if basisMul b c = some b' then if spec i.1 j.1 c = true then 1 else 0 else 0)]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hdeg : L₂.get j + basisDeg c = L₁.get i <;>
    by_cases hmul : basisMul b c = some b' <;>
    cases hs : spec i.1 j.1 c <;> simp [List.get_eq_getElem] at hdeg ⊢ <;> simp_all

/-- Exact coordinate formula for `mkFreeHom L₁ L₂ spec` in degree `t` via `entryBool`. -/
lemma mkFreeHom_apply_entryBool (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool)
    (t : ℕ) (v : (freeA1Sum L₁).carrier t) (y : BasisIdx L₂ t) :
    (mkFreeHom L₁ L₂ spec).toFun t v y.1 y.2 =
    ∑ k : Fin (activeList L₁ t).length,
      (if entryBool L₁ L₂ spec (activeList L₁ t)[k].1 (activeList L₁ t)[k].2.1 y.1 y.2.1
       then (1 : ZMod 2) else 0) *
      v (activeList L₁ t)[k].1 (activeList L₁ t)[k].2 := by
  rcases y with ⟨j, ⟨b', hb'⟩⟩
  change (∑ i : Fin L₁.length, ∑ b : { b : Fin 8 // L₁.get i + basisDeg b = t },
    v i b • (freeA1Sum L₂).castDeg b.2
      ((freeA1Sum L₂).actBasis b.1 (L₁.get i) (specImgs L₁ L₂ spec i))) j ⟨b', hb'⟩ = _
  rw [sum_carrier_apply]
  simp_rw [sum_carrier_apply]
  rw [← Fintype.sum_sigma (f := fun x : BasisIdx L₁ t =>
    (v x.1 x.2 • (freeA1Sum L₂).castDeg x.2.2
      ((freeA1Sum L₂).actBasis x.2.1 (L₁.get x.1) (specImgs L₁ L₂ spec x.1))) j ⟨b', hb'⟩)]
  rw [← Fintype.sum_equiv (basisEquiv L₁ t) _ _ fun _ => rfl]
  refine Finset.sum_congr rfl fun k _ => ?_
  set x := (activeList L₁ t)[k]
  change v x.1 x.2 *
    ((freeA1Sum L₂).castDeg x.2.2
      ((freeA1Sum L₂).actBasis x.2.1 (L₁.get x.1) (specImgs L₁ L₂ spec x.1)) j ⟨b', hb'⟩) = _
  rw [freeA1Sum_castDeg_apply, freeA1Sum_actBasis, freeA1Gen_actBasis]
  simp only [freeA1ActFun, specImgs]
  rw [← entryBool_to_zmod2 L₁ L₂ spec x.1 x.2.1 j b', mul_comm]

/-- Bitmask-to-vector decoding on `Fin n → ZMod 2`. -/
def bitVec (n : ℕ) (m : ℕ) : Fin n → ZMod 2 :=
  fun k => if m.testBit k.1 then 1 else 0

/-- Vector-to-bitmask encoding on `Fin n → ZMod 2`. -/
def encodeFin : ∀ {n : ℕ}, (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | n + 1, w => (if w 0 = 1 then 1 else 0) + 2 * encodeFin (fun k : Fin n => w k.succ)

private lemma encodeFin_lt : ∀ {n : ℕ} (w : Fin n → ZMod 2), encodeFin w < 2 ^ n
  | 0, _ => by simp [encodeFin]
  | n + 1, w => by
    have ih := encodeFin_lt (fun k : Fin n => w k.succ)
    simp only [encodeFin, pow_succ]
    split_ifs <;> omega

private lemma bitVec_encodeFin : ∀ {n : ℕ} (w : Fin n → ZMod 2), bitVec n (encodeFin w) = w
  | 0, w => funext fun k => Fin.elim0 k
  | n + 1, w => by
    funext k
    refine Fin.cases ?_ (fun k' => ?_) k
    · change (if ((if w 0 = 1 then 1 else 0) + 2 * encodeFin _).testBit 0
        then (1 : ZMod 2) else 0) = w 0
      rw [Nat.testBit_zero]
      by_cases h0 : w 0 = 1
      · rw [if_pos h0, h0, Nat.add_mul_mod_self_left]; decide
      · have h0' : w 0 = 0 := by revert h0; generalize w 0 = z; revert z; decide
        rw [if_neg h0, h0', Nat.add_mul_mod_self_left]; decide
    · change (if ((if w 0 = 1 then 1 else 0) + 2 * encodeFin (fun j : Fin n => w j.succ)).testBit
          (k'.1 + 1) then (1 : ZMod 2) else 0) = w k'.succ
      have hdiv : ((if w 0 = 1 then 1 else 0) + 2 * encodeFin (fun j : Fin n => w j.succ)) / 2 =
          encodeFin (fun j : Fin n => w j.succ) := by split_ifs <;> omega
      rw [Nat.testBit_succ, hdiv]
      exact congrFun (bitVec_encodeFin (fun j : Fin n => w j.succ)) k'

/-- Dot product of a Boolean row with a bitmask `m` over `𝔽₂`. -/
def dotBool {c : ℕ} (row : Fin c → Bool) (m : ℕ) : Bool :=
  (List.finRange c).foldl (fun acc j => if row j && m.testBit j.1 then !acc else acc) false

private lemma dotBool_zmod2 {c : ℕ} (row : Fin c → Bool) (m : ℕ) :
    (if dotBool row m then (1 : ZMod 2) else 0) =
    ∑ j : Fin c, (if row j then (1 : ZMod 2) else 0) * (if m.testBit j.1 then 1 else 0) := by
  unfold dotBool
  rw [foldl_xor_zmod2, if_neg Bool.false_ne_true, zero_add, finRange_map_sum]
  refine Finset.sum_congr rfl fun j _ => by cases row j <;> cases m.testBit j.1 <;> decide

/-- Boolean matrix of `mkFreeHom L₁ L₂ spec` in homogeneous degree `t`. -/
def matBool (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool) (t : ℕ) :
    Fin (activeList L₂ t).length → Fin (activeList L₁ t).length → Bool :=
  fun i j =>
    entryBool L₁ L₂ spec (activeList L₁ t)[j].1 (activeList L₁ t)[j].2.1
      (activeList L₂ t)[i].1 (activeList L₂ t)[i].2.1

/-- Boolean exactness test for `F(L₁) → F(L₂) → F(L₃)` at degree `t`. -/
def checkExactAt (L₁ L₂ L₃ : List ℕ) (spec₁ spec₂ : ℕ → ℕ → Fin 8 → Bool) (t : ℕ) : Bool :=
  let M₁ := matBool L₁ L₂ spec₁ t
  let M₂ := matBool L₂ L₃ spec₂ t
  (List.range (2 ^ (activeList L₂ t).length)).all fun m₂ =>
    let inKer := (List.finRange (activeList L₃ t).length).all fun r => !dotBool (M₂ r) m₂
    let inImg := (List.range (2 ^ (activeList L₁ t).length)).any fun m₁ =>
      (List.finRange (activeList L₂ t).length).all fun r => dotBool (M₁ r) m₁ == m₂.testBit r.1
    inKer == inImg

/-- Boolean exactness test for `F(L₁) → F(L₂) → F(L₃)` across all degrees `t ≤ T`. -/
def checkExactUpTo (L₁ L₂ L₃ : List ℕ) (spec₁ spec₂ : ℕ → ℕ → Fin 8 → Bool) (T : ℕ) : Bool :=
  (List.range (T + 1)).all fun t => checkExactAt L₁ L₂ L₃ spec₁ spec₂ t

private def decodeCarrier (L : List ℕ) (t : ℕ) (m : ℕ) : (freeA1Sum L).carrier t :=
  fun i b => bitVec (activeList L t).length m ((basisEquiv L t).symm ⟨i, b⟩)

private def encodeCarrier (L : List ℕ) (t : ℕ) (v : (freeA1Sum L).carrier t) : ℕ :=
  encodeFin fun k => v (activeList L t)[k].1 (activeList L t)[k].2

private lemma encodeCarrier_lt (L : List ℕ) (t : ℕ) (v : (freeA1Sum L).carrier t) :
    encodeCarrier L t v < 2 ^ (activeList L t).length :=
  encodeFin_lt _

private lemma decode_encodeCarrier (L : List ℕ) (t : ℕ) (v : (freeA1Sum L).carrier t) :
    decodeCarrier L t (encodeCarrier L t v) = v := by
  funext i b
  unfold decodeCarrier encodeCarrier
  rw [bitVec_encodeFin]
  have h := (basisEquiv L t).apply_symm_apply ⟨i, b⟩
  change v ((basisEquiv L t) ((basisEquiv L t).symm ⟨i, b⟩)).1
    ((basisEquiv L t) ((basisEquiv L t).symm ⟨i, b⟩)).2 = v i b
  rw [h]

private lemma mkFreeHom_decode_coord (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool)
    (t : ℕ) (m : ℕ) (r : Fin (activeList L₂ t).length) :
    (mkFreeHom L₁ L₂ spec).toFun t (decodeCarrier L₁ t m)
      (activeList L₂ t)[r].1 (activeList L₂ t)[r].2 =
    if dotBool (matBool L₁ L₂ spec t r) m then 1 else 0 := by
  rw [mkFreeHom_apply_entryBool, dotBool_zmod2]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ * bitVec (activeList L₁ t).length m ((basisEquiv L₁ t).symm ((basisEquiv L₁ t) k)) = _
  rw [(basisEquiv L₁ t).symm_apply_apply]; rfl

private lemma eq_zero_iff_all_not_dotBool (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool)
    (t : ℕ) (m : ℕ) :
    (mkFreeHom L₁ L₂ spec).toFun t (decodeCarrier L₁ t m) = 0 ↔
    ((List.finRange (activeList L₂ t).length).all fun r => !dotBool (matBool L₁ L₂ spec t r) m) = true := by
  rw [List.all_eq_true]; constructor
  · intro h r _
    have hr : (mkFreeHom L₁ L₂ spec).toFun t (decodeCarrier L₁ t m)
        (activeList L₂ t)[r].1 (activeList L₂ t)[r].2 = 0 :=
      congrFun (congrFun h (activeList L₂ t)[r].1) (activeList L₂ t)[r].2
    rw [mkFreeHom_decode_coord] at hr
    cases hd : dotBool (matBool L₁ L₂ spec t r) m <;> simp_all
  · intro h; funext i b
    set r := (basisEquiv L₂ t).symm ⟨i, b⟩
    have hidx := h r (List.mem_finRange _)
    have hr : (activeList L₂ t)[r] = ⟨i, b⟩ := (basisEquiv L₂ t).apply_symm_apply ⟨i, b⟩
    have hcoord := mkFreeHom_decode_coord L₁ L₂ spec t m r
    change (mkFreeHom L₁ L₂ spec).toFun t (decodeCarrier L₁ t m) (⟨i, b⟩ : BasisIdx L₂ t).1
      (⟨i, b⟩ : BasisIdx L₂ t).2 = 0
    rw [← hr, hcoord]
    cases hd : dotBool (matBool L₁ L₂ spec t r) m <;> simp_all

private lemma map_eq_decode_iff (L₁ L₂ : List ℕ) (spec : ℕ → ℕ → Fin 8 → Bool)
    (t : ℕ) (m₁ m₂ : ℕ) :
    (mkFreeHom L₁ L₂ spec).toFun t (decodeCarrier L₁ t m₁) = decodeCarrier L₂ t m₂ ↔
    ((List.finRange (activeList L₂ t).length).all fun r =>
      dotBool (matBool L₁ L₂ spec t r) m₁ == m₂.testBit r.1) = true := by
  rw [List.all_eq_true]; constructor
  · intro h r _
    have hr := congrFun (congrFun h (activeList L₂ t)[r].1) (activeList L₂ t)[r].2
    rw [mkFreeHom_decode_coord] at hr
    have hdec : decodeCarrier L₂ t m₂ (activeList L₂ t)[r].1 (activeList L₂ t)[r].2 =
        if m₂.testBit r.1 then 1 else 0 := by
      change bitVec (activeList L₂ t).length m₂ ((basisEquiv L₂ t).symm ((basisEquiv L₂ t) r)) = _
      rw [(basisEquiv L₂ t).symm_apply_apply]; rfl
    rw [hdec] at hr
    cases hd : dotBool (matBool L₁ L₂ spec t r) m₁ <;> cases hb : m₂.testBit r.1 <;> simp_all
  · intro h; funext i b
    set r := (basisEquiv L₂ t).symm ⟨i, b⟩
    have hidx := h r (List.mem_finRange _)
    have hr : (activeList L₂ t)[r] = ⟨i, b⟩ := (basisEquiv L₂ t).apply_symm_apply ⟨i, b⟩
    have hcoord := mkFreeHom_decode_coord L₁ L₂ spec t m₁ r
    change (mkFreeHom L₁ L₂ spec).toFun t (decodeCarrier L₁ t m₁) (⟨i, b⟩ : BasisIdx L₂ t).1
      (⟨i, b⟩ : BasisIdx L₂ t).2 = bitVec (activeList L₂ t).length m₂ r
    rw [← hr, hcoord]; simp only [beq_iff_eq] at hidx; rw [hidx]; rfl

/-- Soundness of `checkExactUpTo`: a single `decide` certificate proves `ExactA1Step`. -/
theorem exactA1Step_of_checkExactUpTo (L₁ L₂ L₃ : List ℕ)
    (spec₁ spec₂ : ℕ → ℕ → Fin 8 → Bool) (T : ℕ)
    (h : checkExactUpTo L₁ L₂ L₃ spec₁ spec₂ T = true) :
    ExactA1Step (mkFreeHom L₁ L₂ spec₁) (mkFreeHom L₂ L₃ spec₂) T := by
  intro t ht
  have ht' : checkExactAt L₁ L₂ L₃ spec₁ spec₂ t = true :=
    (List.all_eq_true.mp h) t (List.mem_range.mpr (by omega))
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  set m₂ := encodeCarrier L₂ t v
  have hm₂ : m₂ < 2 ^ (activeList L₂ t).length := encodeCarrier_lt L₂ t v
  have hv : decodeCarrier L₂ t m₂ = v := decode_encodeCarrier L₂ t v
  have hcheck := (List.all_eq_true.mp ht') m₂ (List.mem_range.mpr hm₂)
  simp only [beq_iff_eq] at hcheck
  rw [← hv, eq_zero_iff_all_not_dotBool, hcheck, List.any_eq_true]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨encodeCarrier L₁ t u, List.mem_range.mpr (encodeCarrier_lt L₁ t u), ?_⟩
    rw [← map_eq_decode_iff, decode_encodeCarrier, hu]
  · rintro ⟨m₁, _, hm₁⟩
    exact ⟨decodeCarrier L₁ t m₁, (map_eq_decode_iff L₁ L₂ spec₁ t m₁ m₂).mpr hm₁⟩

/-- Boolean square-commutativity check `(g₁ ∘ f₁) = (g₂ ∘ f₂)` on free generators. -/
def checkSquareComm (L₁ L₂ L₃ L₄ : List ℕ)
    (sf₁ sg₁ sf₂ sg₂ : ℕ → ℕ → Fin 8 → Bool) : Bool :=
  (List.finRange L₁.length).all fun i =>
    let t := L₁.get i
    let bs₁ := activeList L₁ t
    let bs₂ := activeList L₂ t
    let bs₃ := activeList L₃ t
    let bs₄ := activeList L₄ t
    let m1 := matBool L₁ L₂ sf₁ t
    let m2 := matBool L₂ L₄ sg₁ t
    let m3 := matBool L₁ L₃ sf₂ t
    let m4 := matBool L₃ L₄ sg₂ t
    (List.finRange bs₁.length).all fun col =>
      (List.finRange bs₄.length).all fun row =>
        let lhs := (List.finRange bs₂.length).foldl
          (fun acc k => if m2 row k && m1 k col then !acc else acc) false
        let rhs := (List.finRange bs₃.length).foldl
          (fun acc k => if m4 row k && m3 k col then !acc else acc) false
        lhs == rhs

/-- Soundness of `checkSquareComm`: a `decide` certificate proves commutativity of a square
of sparse free `𝒜(1)`-morphisms. -/
theorem freeHom_comp_eq_of_checkSquareComm (L₁ L₂ L₃ L₄ : List ℕ)
    (sf₁ sg₁ sf₂ sg₂ : ℕ → ℕ → Fin 8 → Bool)
    (h : checkSquareComm L₁ L₂ L₃ L₄ sf₁ sg₁ sf₂ sg₂ = true) :
    (mkFreeHom L₂ L₄ sg₁).comp (mkFreeHom L₁ L₂ sf₁) =
    (mkFreeHom L₃ L₄ sg₂).comp (mkFreeHom L₁ L₃ sf₂) := by
  apply (freeA1SumHomEquiv L₁ (freeA1Sum L₄)).injective
  funext i
  set t := L₁.get i
  have hdeg0 : L₁.get i + basisDeg 0 = t := by simp [t]
  let g0 : BasisIdx L₁ t := ⟨i, ⟨0, hdeg0⟩⟩
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hcol := (List.all_eq_true.mp hi) ((basisEquiv L₁ t).symm g0) (List.mem_finRange _)
  funext j b'
  have hrow := (List.all_eq_true.mp hcol) ((basisEquiv L₄ t).symm ⟨j, b'⟩) (List.mem_finRange _)
  simp only [beq_iff_eq] at hrow
  have hgen : ∀ (a : Fin L₁.length) (b : { b : Fin 8 // L₁.get a + basisDeg b = t }),
      freeA1SumGen L₁ i a b = if (⟨a, b⟩ : BasisIdx L₁ t) = g0 then 1 else 0 := by
    intro a b
    by_cases ha : a = i
    · subst ha
      by_cases hb : b.1 = 0
      · have hbe : b = ⟨0, hdeg0⟩ := Subtype.ext hb
        subst hbe; simp [freeA1SumGen, g0]
      · have hne : (⟨a, b⟩ : BasisIdx L₁ t) ≠ g0 := fun he =>
          hb (congrArg (fun p : BasisIdx L₁ t => p.2.1) he)
        rw [if_neg hne]; simp [freeA1SumGen, hb]
    · have hne : (⟨a, b⟩ : BasisIdx L₁ t) ≠ g0 := fun he => ha (congrArg Sigma.fst he)
      rw [if_neg hne]; simp [freeA1SumGen, ha]
  have heval : ∀ (Lm : List ℕ) (sf sg : ℕ → ℕ → Fin 8 → Bool),
      ((mkFreeHom Lm L₄ sg).comp (mkFreeHom L₁ Lm sf)).toFun t (freeA1SumGen L₁ i) j b' =
      if (List.finRange (activeList Lm t).length).foldl
          (fun acc k => if matBool Lm L₄ sg t ((basisEquiv L₄ t).symm ⟨j, b'⟩) k &&
              matBool L₁ Lm sf t k ((basisEquiv L₁ t).symm g0) then !acc else acc)
          false
      then 1 else 0 := by
    intro Lm sf sg
    rw [foldl_xor_zmod2, if_neg Bool.false_ne_true, zero_add, finRange_map_sum]
    change (mkFreeHom Lm L₄ sg).toFun t ((mkFreeHom L₁ Lm sf).toFun t (freeA1SumGen L₁ i)) j b' = _
    rw [mkFreeHom_apply_entryBool Lm L₄ sg t _ ⟨j, b'⟩]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mkFreeHom_apply_entryBool L₁ Lm sf t _ (activeList Lm t)[k]]
    have hsum1 : (∑ c : Fin (activeList L₁ t).length,
        (if entryBool L₁ Lm sf (activeList L₁ t)[c].1 (activeList L₁ t)[c].2.1
            (activeList Lm t)[k].1 (activeList Lm t)[k].2.1 then (1 : ZMod 2) else 0) *
          freeA1SumGen L₁ i (activeList L₁ t)[c].1 (activeList L₁ t)[c].2) =
        if matBool L₁ Lm sf t k ((basisEquiv L₁ t).symm g0) then 1 else 0 := by
      rw [Finset.sum_eq_single ((basisEquiv L₁ t).symm g0)]
      · rw [hgen]
        change _ * (if (basisEquiv L₁ t) ((basisEquiv L₁ t).symm g0) = g0 then 1 else 0) = _
        rw [(basisEquiv L₁ t).apply_symm_apply, if_pos rfl, mul_one]; rfl
      · intro c _ hc
        rw [hgen]
        have hne : (basisEquiv L₁ t) c ≠ g0 := fun h' =>
          hc ((basisEquiv L₁ t).injective (h'.trans ((basisEquiv L₁ t).apply_symm_apply g0).symm))
        change _ * (if (basisEquiv L₁ t) c = g0 then 1 else 0) = 0
        rw [if_neg hne, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [hsum1]
    have hm2 : matBool Lm L₄ sg t ((basisEquiv L₄ t).symm ⟨j, b'⟩) k =
        entryBool Lm L₄ sg (activeList Lm t)[k].1 (activeList Lm t)[k].2.1 j b'.1 := by
      unfold matBool
      change entryBool Lm L₄ sg _ _ ((basisEquiv L₄ t) ((basisEquiv L₄ t).symm ⟨j, b'⟩)).1
        ((basisEquiv L₄ t) ((basisEquiv L₄ t).symm ⟨j, b'⟩)).2.1 = _
      rw [(basisEquiv L₄ t).apply_symm_apply]
    rw [hm2]
    cases entryBool Lm L₄ sg (activeList Lm t)[k].1 (activeList Lm t)[k].2.1 j b'.1 <;>
      cases matBool L₁ Lm sf t k ((basisEquiv L₁ t).symm g0) <;> decide
  change ((mkFreeHom L₂ L₄ sg₁).comp (mkFreeHom L₁ L₂ sf₁)).toFun t (freeA1SumGen L₁ i) j b' =
    ((mkFreeHom L₃ L₄ sg₂).comp (mkFreeHom L₁ L₃ sf₂)).toFun t (freeA1SumGen L₁ i) j b'
  rw [heval L₂ sf₁ sg₁, heval L₃ sf₂ sg₂, hrow]

/-! ### Part 2: Exact Minimal Free `𝒜(1)`-Resolution of `𝔽₂` (`S = 8, T = 15`) -/

/-- Minimal generator degrees `gens s` for the free `𝒜(1)`-resolution of `𝔽₂` through `S = 8, T = 15`. -/
def spinGens : ℕ → List ℕ
  | 0 => [0]
  | 1 => [1, 2]
  | 2 => [2, 4]
  | 3 => [3, 7]
  | 4 => [4, 8, 12]
  | 5 => [5, 9, 13, 14]
  | 6 => [6, 10, 14]
  | 7 => [7, 11, 15]
  | 8 => [8, 12]
  | _ => []

/-- Sparse minimal differential tables `d s : F(spinGens (s + 1)) → F(spinGens s)` (`s = 0..7`). -/
def spinDiffSpec : ℕ → ℕ → ℕ → Fin 8 → Bool
  | 0, 0, 0, 1 | 0, 1, 0, 2 => true
  | 1, 0, 0, 1 | 1, 1, 0, 3 | 1, 1, 1, 2 => true
  | 2, 0, 0, 1 | 2, 1, 0, 6 | 2, 1, 1, 3 => true
  | 3, 0, 0, 1 | 3, 1, 0, 6 | 3, 1, 1, 1 | 3, 2, 1, 6 => true
  | 4, 0, 0, 1 | 4, 1, 0, 6 | 4, 1, 1, 1 | 4, 2, 1, 6 | 4, 2, 2, 1 | 4, 3, 2, 2 => true
  | 5, 0, 0, 1 | 5, 1, 0, 6 | 5, 1, 1, 1 | 5, 2, 1, 6 | 5, 2, 2, 1 => true
  | 6, 0, 0, 1 | 6, 1, 0, 6 | 6, 1, 1, 1 | 6, 2, 1, 6 | 6, 2, 2, 1 => true
  | 7, 0, 0, 1 | 7, 1, 0, 6 | 7, 1, 1, 1 => true
  | _, _, _, _ => false

/-- Augmentation `d₀ : F([0]) → 𝔽₂` sending the degree-`0` generator to `1 ∈ 𝔽₂`. -/
def spinD0 : A1Hom (freeA1Sum (spinGens 0)) trivialA1Module :=
  (freeA1SumHomEquiv (spinGens 0) trivialA1Module).symm fun _ _ => 1

/-- Differential `d_s : F(spinGens (s + 1)) → F(spinGens s)`. -/
def spinDiff (s : ℕ) : A1Hom (freeA1Sum (spinGens (s + 1))) (freeA1Sum (spinGens s)) :=
  mkFreeHom (spinGens (s + 1)) (spinGens s) (spinDiffSpec s)

private lemma spinDiffSpec_zero_false (s i j : ℕ) : spinDiffSpec s i j 0 = false := by
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | s <;>
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> rfl

private lemma spinD0_surj (t : ℕ) (_ : t ≤ 15) : Function.Surjective (spinD0.toFun t) := by
  intro y
  by_cases ht : t = 0
  · subst ht
    let g0 : (freeA1Sum (spinGens 0)).carrier 0 := freeA1SumGen (spinGens 0) ⟨0, by decide⟩
    refine ⟨y ⟨rfl⟩ • g0, ?_⟩
    rw [LinearMap.map_smul]
    have hgen : spinD0.toFun 0 g0 = fun _ => 1 :=
      congrFun ((freeA1SumHomEquiv (spinGens 0) trivialA1Module).right_inv fun _ _ => 1)
        ⟨0, by decide⟩
    rw [hgen]; funext ⟨_⟩; exact mul_one _
  · refine ⟨0, ?_⟩
    funext ⟨h⟩; exact absurd h ht

private lemma spinD0_ker_eq_zero_at_zero : LinearMap.ker (spinD0.toFun 0) = ⊥ := by
  ext v; simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hv
    let g0 : (freeA1Sum (spinGens 0)).carrier 0 := freeA1SumGen (spinGens 0) ⟨0, by decide⟩
    have hv_eq : v = v ⟨0, by decide⟩ ⟨0, rfl⟩ • g0 := by
      funext i b; fin_cases i; rcases b with ⟨b, hdeg⟩
      have hb : b = 0 := by fin_cases b <;> simp_all [spinGens]
      subst hb; change v ⟨0, _⟩ ⟨0, _⟩ = v ⟨0, _⟩ ⟨0, _⟩ * 1; exact (mul_one _).symm
    have hgen : spinD0.toFun 0 g0 = fun _ => 1 :=
      congrFun ((freeA1SumHomEquiv (spinGens 0) trivialA1Module).right_inv fun _ _ => 1)
        ⟨0, by decide⟩
    have hv0 : v ⟨0, by decide⟩ ⟨0, rfl⟩ = 0 := by
      have h1 := congrFun hv ⟨rfl⟩
      rw [hv_eq, LinearMap.map_smul, hgen] at h1
      change v ⟨0, by decide⟩ ⟨0, rfl⟩ * 1 = 0 at h1
      rwa [mul_one] at h1
    rw [hv_eq, hv0, zero_smul]
  · intro hv; subst hv; exact map_zero _

private lemma spinExact_zero : ExactA1Step (spinDiff 0) spinD0 15 := by
  have hchk : (List.range 15).all (fun k =>
      checkExactAt (spinGens 1) (spinGens 0) [] (spinDiffSpec 0) (fun _ _ _ => false) (k + 1)) = true := by
    decide
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0
    rw [spinD0_ker_eq_zero_at_zero]
    ext v; simp only [LinearMap.mem_range, Submodule.mem_bot]
    refine ⟨fun ⟨u, hu⟩ => ?_, fun h => ⟨0, by rw [map_zero, h]⟩⟩
    have hu0 : u = 0 := by
      funext i b; fin_cases i <;> rcases b with ⟨b, hb⟩ <;> fin_cases b <;> simp [spinGens] at hb
    rw [hu0, map_zero] at hu; exact hu.symm
  · have ht' : checkExactAt (spinGens 1) (spinGens 0) [] (spinDiffSpec 0) (fun _ _ _ => false) t = true := by
      have := (List.all_eq_true.mp hchk) (t - 1) (List.mem_range.mpr (by omega))
      rwa [show t - 1 + 1 = t by omega] at this
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    have hvker : spinD0.toFun t v = 0 := by funext ⟨h0⟩; omega
    rw [iff_true_intro hvker, iff_true]
    set m₂ := encodeCarrier (spinGens 0) t v
    have hm₂ : m₂ < 2 ^ (activeList (spinGens 0) t).length := encodeCarrier_lt _ t v
    have hstep := (List.all_eq_true.mp ht') m₂ (List.mem_range.mpr hm₂)
    simp only [beq_iff_eq] at hstep
    have hker_true : ((List.finRange (activeList [] t).length).all fun r =>
        !dotBool (matBool (spinGens 0) [] (fun _ _ _ => false) t r) m₂) = true := rfl
    rw [hker_true] at hstep
    rcases List.any_eq_true.mp hstep.symm with ⟨m₁, _, hm₁⟩
    exact ⟨decodeCarrier (spinGens 1) t m₁,
      ((map_eq_decode_iff (spinGens 1) (spinGens 0) (spinDiffSpec 0) t m₁ m₂).mpr hm₁).trans
        (decode_encodeCarrier (spinGens 0) t v)⟩

private lemma spinExact_step (s : ℕ) (hs : s + 1 < 8) :
    ExactA1Step (spinDiff (s + 1)) (spinDiff s) 15 := by
  refine exactA1Step_of_checkExactUpTo (spinGens (s + 2)) (spinGens (s + 1)) (spinGens s)
    (spinDiffSpec (s + 1)) (spinDiffSpec s) 15 ?_
  have hs7 : s < 7 := by omega
  interval_cases s <;> decide

/-- **Exact Minimal Free `𝒜(1)`-Resolution of `𝔽₂` through `S = 8, T = 15`.** -/
def spinMinimalRes : MinimalA1Resolution trivialA1Module 8 15 where
  gens := spinGens
  d0 := spinD0
  d := spinDiff
  d0_surj := spinD0_surj
  exact_zero := fun _ => spinExact_zero
  exact_succ := spinExact_step
  minimal := fun s _ => isMinimalDiff_mkFreeHom _ _ _ (spinDiffSpec_zero_false s)

end EverythingIsALie.Topology.AdamsExtSpin
