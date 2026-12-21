/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.AdamsExtResCombinators

/-!
# Finite Boolean Exactness Checker and Atomic `𝒜(1)`-Resolutions (`𝔽₂` and `C_η`)

Provides a finite boolean exactness checker (`tableDiff`, `exact_tableDiff`) for homogeneous
pieces of free `𝒜(1)`-resolutions over `𝔽₂`, and constructs the two atomic minimal resolutions:
1. `trivRes S : MinimalA1Resolution trivialA1Module S 6` (for `𝔽₂`, arbitrary `S`),
2. `cEtaMod` and `cEtaRes : MinimalA1Resolution cEtaMod 5 8` (for the 2-cell module `C_η`).
-/

namespace EverythingIsALie.Topology.AdamsExtGaugeGroups

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0
private def z2b (z : ZMod 2) : Bool := decide (z = 1)
private lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by revert a b; decide
private lemma b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by revert a b; decide
private lemma b2z_z2b (z : ZMod 2) : b2z (z2b z) = z := by revert z; decide

private lemma b2z_foldl_xor {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    b2z (l.foldl (fun acc x => xor acc (f x)) init) =
    b2z init + (l.map (fun x => b2z (f x))).sum := by
  induction l generalizing init with
  | nil => simp | cons a tl ih => simp [List.foldl_cons, ih, b2z_xor, add_assoc]

private lemma list_finRange_map_sum {n : ℕ} (g : Fin n → ZMod 2) :
    ((List.finRange n).map g).sum = ∑ i : Fin n, g i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl); ext x; simp

private def allBoolVecs : (n : ℕ) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allBoolVecs n).flatMap fun v => [Fin.cons false v, Fin.cons true v]

private lemma mem_allBoolVecs : ∀ (n : ℕ) (v : Fin n → Bool), v ∈ allBoolVecs n
  | 0, v => by simp only [allBoolVecs, List.mem_singleton]; funext i; exact Fin.elim0 i
  | n + 1, v => by
    simp only [allBoolVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.tail v, mem_allBoolVecs n (Fin.tail v), ?_⟩
    cases h0 : v 0 <;> [left; right] <;> (rw [← h0]; exact (Fin.cons_self_tail v).symm)

private def mulBMatVec {m n : ℕ} (M : Fin m → Fin n → Bool) (v : Fin n → Bool) : Fin m → Bool :=
  fun r => (List.finRange n).foldl (fun acc c => xor acc (M r c && v c)) false

private def isZeroBVec {m : ℕ} (v : Fin m → Bool) : Bool := (List.finRange m).all fun r => !v r
private def eqBVec {m : ℕ} (u v : Fin m → Bool) : Bool := (List.finRange m).all fun r => u r == v r

private def checkExactBool {n₁ n₂ n₃ : ℕ}
    (Mf : Fin n₂ → Fin n₁ → Bool) (Mg : Fin n₃ → Fin n₂ → Bool) : Bool :=
  (List.finRange n₁).all (fun c => isZeroBVec (mulBMatVec Mg (fun r => Mf r c))) &&
  (allBoolVecs n₂).all (fun v =>
    !isZeroBVec (mulBMatVec Mg v) ||
    (allBoolVecs n₁).any (fun u => eqBVec (mulBMatVec Mf u) v))

private lemma b2z_mulBMatVec {m n : ℕ} (M : Fin m → Fin n → Bool) (v : Fin n → Bool) (r : Fin m) :
    b2z (mulBMatVec M v r) = ∑ c : Fin n, b2z (M r c) * b2z (v c) := by
  rw [mulBMatVec, b2z_foldl_xor, show b2z false = 0 from rfl, zero_add, list_finRange_map_sum]
  exact Finset.sum_congr rfl fun c _ => b2z_and (M r c) (v c)

private lemma exact_of_checkExactBool {V₁ V₂ V₃ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂]
    [AddCommGroup V₃] [Module (ZMod 2) V₃]
    {n₁ n₂ n₃ : ℕ} (e₁ : V₁ ≃ₗ[ZMod 2] (Fin n₁ → ZMod 2))
    (e₂ : V₂ ≃ₗ[ZMod 2] (Fin n₂ → ZMod 2)) (e₃ : V₃ ≃ₗ[ZMod 2] (Fin n₃ → ZMod 2))
    (f : V₁ →ₗ[ZMod 2] V₂) (g : V₂ →ₗ[ZMod 2] V₃)
    (Mf : Fin n₂ → Fin n₁ → Bool) (Mg : Fin n₃ → Fin n₂ → Bool)
    (hf : ∀ u r, e₂ (f u) r = ∑ c : Fin n₁, b2z (Mf r c) * e₁ u c)
    (hg : ∀ v r, e₃ (g v) r = ∑ c : Fin n₂, b2z (Mg r c) * e₂ v c)
    (hchk : checkExactBool Mf Mg = true) : LinearMap.range f = LinearMap.ker g := by
  simp only [checkExactBool, Bool.and_eq_true, List.all_eq_true] at hchk
  rcases hchk with ⟨hcomp, hexact⟩
  ext v; constructor
  · rintro ⟨u, rfl⟩
    change g (f u) = 0; apply e₃.injective; rw [map_zero]; funext r
    rw [hg]; simp_rw [hf, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc := hcomp c (List.mem_finRange c)
    simp only [isZeroBVec, List.all_eq_true, Bool.not_eq_true'] at hc
    have h0 := congrArg b2z (hc r (List.mem_finRange r)); rw [b2z_mulBMatVec] at h0
    rw [← Finset.sum_mul, h0, show b2z false = 0 from rfl, zero_mul]
  · intro hv
    have hgv0 : g v = 0 := hv
    set vb : Fin n₂ → Bool := fun r => z2b (e₂ v r)
    have hgv : isZeroBVec (mulBMatVec Mg vb) = true := by
      simp only [isZeroBVec, List.all_eq_true, Bool.not_eq_true']
      intro r _
      have hr : b2z (mulBMatVec Mg vb r) = 0 := by
        rw [b2z_mulBMatVec]; simp_rw [vb, b2z_z2b]
        rw [← hg v r, hgv0, map_zero, Pi.zero_apply]
      revert hr; generalize mulBMatVec Mg vb r = b; cases b <;> decide
    have hex := hexact vb (mem_allBoolVecs n₂ vb)
    simp only [hgv, Bool.not_true, Bool.false_or, List.any_eq_true] at hex
    rcases hex with ⟨ub, _, heq⟩
    refine ⟨e₁.symm (fun c => b2z (ub c)), e₂.injective (funext fun r => ?_)⟩
    rw [hf]; simp only [LinearEquiv.apply_symm_apply]
    simp only [eqBVec, List.all_eq_true, beq_iff_eq] at heq
    have hr := congrArg b2z (heq r (List.mem_finRange r)); rw [b2z_mulBMatVec] at hr
    rw [hr, b2z_z2b]

private def freeCoords (L : List ℕ) (t : ℕ) :
    List { p : Fin L.length × Fin 8 // L.get p.1 + basisDeg p.2 = t } :=
  (List.finRange L.length).flatMap fun i =>
    (List.finRange 8).filterMap fun b =>
      if h : L.get i + basisDeg b = t then some ⟨(i, b), h⟩ else none

private lemma mem_freeCoords (L : List ℕ) (t : ℕ)
    (p : { p : Fin L.length × Fin 8 // L.get p.1 + basisDeg p.2 = t }) : p ∈ freeCoords L t := by
  rcases p with ⟨⟨i, b⟩, h⟩
  simp only [freeCoords, List.mem_flatMap, List.mem_filterMap]
  exact ⟨i, List.mem_finRange i, b, List.mem_finRange b, dif_pos h⟩

private lemma nodup_freeCoords (L : List ℕ) (t : ℕ) : (freeCoords L t).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · refine List.Nodup.filterMap ?_ (List.nodup_finRange 8)
    intro b₁ b₂ x h₁ h₂
    by_cases e₁ : L.get i + basisDeg b₁ = t <;> by_cases e₂ : L.get i + basisDeg b₂ = t <;>
      simp only [e₁, e₂, ↓reduceDIte, Option.mem_def, Option.some.injEq, reduceCtorEq] at h₁ h₂
    exact congrArg (fun y : { p : Fin L.length × Fin 8 // _ } => y.1.2) (h₁.trans h₂.symm)
  · refine (List.nodup_finRange L.length).pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp₁ hp₂ => ?_
    simp only [List.mem_filterMap] at hp₁ hp₂
    rcases hp₁ with ⟨b₁, _, h₁⟩; rcases hp₂ with ⟨b₂, _, h₂⟩
    by_cases e₁ : L.get i₁ + basisDeg b₁ = t <;> by_cases e₂ : L.get i₂ + basisDeg b₂ = t <;>
      simp only [e₁, e₂, ↓reduceDIte, reduceCtorEq, Option.some.injEq] at h₁ h₂
    exact hne (congrArg (fun y : { p : Fin L.length × Fin 8 // _ } => y.1.1) (h₁.trans h₂.symm))

private noncomputable def freeCoordsEquiv (L : List ℕ) (t : ℕ) :
    (freeA1Sum L).carrier t ≃ₗ[ZMod 2] (Fin (freeCoords L t).length → ZMod 2) :=
  let e : { p : Fin L.length × Fin 8 // L.get p.1 + basisDeg p.2 = t } ≃ Fin (freeCoords L t).length :=
    (Equiv.ofBijective (fun idx : Fin (freeCoords L t).length => (freeCoords L t).get idx)
      ⟨fun a b h => (List.Nodup.get_inj_iff (nodup_freeCoords L t)).mp h,
       fun p => let ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (mem_freeCoords L t p); ⟨⟨k, hk⟩, heq⟩⟩).symm
  { toFun := fun v idx => let p := (freeCoords L t).get idx; v p.1.1 ⟨p.1.2, p.2⟩
    invFun := fun f i ⟨b, hb⟩ => f (e ⟨(i, b), hb⟩)
    left_inv := fun v => funext fun i => funext fun ⟨b, hb⟩ => by
      have hc : ∀ x y : { p : Fin L.length × Fin 8 // L.get p.1 + basisDeg p.2 = t },
          x = y → v x.1.1 ⟨x.1.2, x.2⟩ = v y.1.1 ⟨y.1.2, y.2⟩ := by rintro _ _ rfl; rfl
      exact hc _ _ (e.symm_apply_apply ⟨(i, b), hb⟩)
    right_inv := fun f => funext fun idx => congrArg f (e.apply_symm_apply idx)
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private def tableDiff (L₁ L₂ : List ℕ) (c : Fin L₁.length → Fin L₂.length → Fin 8 → Bool) :
    A1Hom (freeA1Sum L₁) (freeA1Sum L₂) :=
  (freeA1SumHomEquiv L₁ (freeA1Sum L₂)).symm fun j i k => b2z (c j i k.1)

private lemma tableDiff_minimal {L₁ L₂ : List ℕ}
    (c : Fin L₁.length → Fin L₂.length → Fin 8 → Bool)
    (hc : ∀ j i, c j i 0 = false) : IsMinimalDiff (tableDiff L₁ L₂ c) := fun j i h => by
  have h1 := congrFun (congrFun (congrFun ((freeA1SumHomEquiv L₁ (freeA1Sum L₂)).apply_symm_apply
    (fun j i k => b2z (c j i k.1))) j) i) ⟨0, h⟩
  simpa [tableDiff, freeA1SumHomEquiv, hc, b2z] using h1

private def tableMat (L₁ L₂ : List ℕ) (c : Fin L₁.length → Fin L₂.length → Fin 8 → Bool) (t : ℕ)
    (r : Fin (freeCoords L₂ t).length) (q : Fin (freeCoords L₁ t).length) : Bool :=
  let p := (freeCoords L₂ t).get r; let s := (freeCoords L₁ t).get q
  (List.finRange 8).foldl (fun acc k =>
    xor acc (decide (L₂.get p.1.1 + basisDeg k = L₁.get s.1.1) &&
      decide (basisMul s.1.2 k = some p.1.2) && c s.1.1 p.1.1 k)) false

private lemma freeCoordsEquiv_tableDiff {L₁ L₂ : List ℕ}
    (c : Fin L₁.length → Fin L₂.length → Fin 8 → Bool) (t : ℕ)
    (v : (freeA1Sum L₁).carrier t) (r : Fin (freeCoords L₂ t).length) :
    freeCoordsEquiv L₂ t ((tableDiff L₁ L₂ c).toFun t v) r =
    ∑ q : Fin (freeCoords L₁ t).length, b2z (tableMat L₁ L₂ c t r q) * freeCoordsEquiv L₁ t v q := by
  set p := (freeCoords L₂ t).get r
  have hsum_eval : ∀ {ι : Type} (s : Finset ι) (F : ι → (freeA1Sum L₂).carrier t),
      (∑ x ∈ s, F x) p.1.1 ⟨p.1.2, p.2⟩ = ∑ x ∈ s, F x p.1.1 ⟨p.1.2, p.2⟩ := by
    intro ι s F; classical
    induction s using Finset.induction_on with
    | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (F a _ _ + ·) ih
  have heval1 : ((tableDiff L₁ L₂ c).toFun t v) p.1.1 ⟨p.1.2, p.2⟩ =
      ∑ j : Fin L₁.length, ∑ b : { b : Fin 8 // L₁.get j + basisDeg b = t },
        (v j b • (freeA1Sum L₂).castDeg b.2 ((freeA1Sum L₂).actBasis b.1 (L₁.get j)
          (fun i k => b2z (c j i k.1)))) p.1.1 ⟨p.1.2, p.2⟩ := by
    change (∑ j : Fin L₁.length, ∑ b : { b : Fin 8 // L₁.get j + basisDeg b = t },
      v j b • (freeA1Sum L₂).castDeg b.2 ((freeA1Sum L₂).actBasis b.1 (L₁.get j)
        (fun i k => b2z (c j i k.1)))) p.1.1 ⟨p.1.2, p.2⟩ = _
    exact (hsum_eval (Finset.univ : Finset (Fin L₁.length))
      (fun j => ∑ b : { b : Fin 8 // L₁.get j + basisDeg b = t },
        v j b • (freeA1Sum L₂).castDeg b.2 ((freeA1Sum L₂).actBasis b.1 (L₁.get j)
          (fun i k => b2z (c j i k.1))))).trans
      (Finset.sum_congr rfl fun j _ =>
        hsum_eval (Finset.univ : Finset { b : Fin 8 // L₁.get j + basisDeg b = t })
          (fun b => v j b • (freeA1Sum L₂).castDeg b.2 ((freeA1Sum L₂).actBasis b.1 (L₁.get j)
            (fun i k => b2z (c j i k.1)))))
  change ((tableDiff L₁ L₂ c).toFun t v) p.1.1 ⟨p.1.2, p.2⟩ = _
  rw [heval1]
  have hterm : ∀ (j : Fin L₁.length) (b : { b : Fin 8 // L₁.get j + basisDeg b = t }),
      (v j b • (freeA1Sum L₂).castDeg b.2 ((freeA1Sum L₂).actBasis b.1 (L₁.get j)
        (fun i k => b2z (c j i k.1)))) p.1.1 ⟨p.1.2, p.2⟩ =
      (∑ k : Fin 8, if L₂.get p.1.1 + basisDeg k = L₁.get j ∧ basisMul b.1 k = some p.1.2 then
        b2z (c j p.1.1 k) else 0) * v j b := by
    intro j ⟨b, hb⟩; change v j ⟨b, hb⟩ * _ = _
    rw [freeA1Sum_castDeg_apply]
    let w : (freeA1Sum L₂).carrier (L₁.get j) := fun i k => b2z (c j i k.1)
    have hact : ((freeA1Sum L₂).actBasis b (L₁.get j) w) p.1.1 =
        freeA1ActFun (L₂.get p.1.1) b (L₁.get j) (w p.1.1) :=
      (freeA1Sum_actBasis L₂ b (L₁.get j) w p.1.1).trans (freeA1Gen_actBasis _ b _ _)
    change v j ⟨b, hb⟩ * (((freeA1Sum L₂).actBasis b (L₁.get j) w) p.1.1 ⟨p.1.2, _⟩) = _
    rw [hact, mul_comm]; congr 1
    simp only [freeA1ActFun, w]
    trans (∑ k ∈ Finset.univ.filter (fun k : Fin 8 => L₂.get p.1.1 + basisDeg k = L₁.get j),
      if basisMul b k = some p.1.2 then b2z (c j p.1.1 k) else 0)
    · exact (Finset.sum_subtype (Finset.univ.filter fun k : Fin 8 => L₂.get p.1.1 + basisDeg k = L₁.get j)
        (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (fun k => if basisMul b k = some p.1.2 then b2z (c j p.1.1 k) else 0)).symm
    · rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp_all
  simp_rw [hterm]
  have hsigma : (∑ j : Fin L₁.length, ∑ b : { b : Fin 8 // L₁.get j + basisDeg b = t },
      (∑ k : Fin 8, if L₂.get p.1.1 + basisDeg k = L₁.get j ∧ basisMul b.1 k = some p.1.2 then
        b2z (c j p.1.1 k) else 0) * v j b) =
      ∑ x : (j : Fin L₁.length) × { b : Fin 8 // L₁.get j + basisDeg b = t },
        (∑ k : Fin 8, if L₂.get p.1.1 + basisDeg k = L₁.get x.1 ∧ basisMul x.2.1 k = some p.1.2 then
          b2z (c x.1 p.1.1 k) else 0) * v x.1 x.2 :=
    (Fintype.sum_sigma (fun x : (j : Fin L₁.length) × { b : Fin 8 // L₁.get j + basisDeg b = t } =>
      (∑ k : Fin 8, if L₂.get p.1.1 + basisDeg k = L₁.get x.1 ∧ basisMul x.2.1 k = some p.1.2 then
        b2z (c x.1 p.1.1 k) else 0) * v x.1 x.2)).symm
  rw [hsigma]
  have hpair : (∑ x : (j : Fin L₁.length) × { b : Fin 8 // L₁.get j + basisDeg b = t },
      (∑ k : Fin 8, if L₂.get p.1.1 + basisDeg k = L₁.get x.1 ∧ basisMul x.2.1 k = some p.1.2 then
        b2z (c x.1 p.1.1 k) else 0) * v x.1 x.2) =
      ∑ q : Fin (freeCoords L₁ t).length,
        (∑ k : Fin 8, if L₂.get p.1.1 + basisDeg k = L₁.get ((freeCoords L₁ t).get q).1.1 ∧
            basisMul ((freeCoords L₁ t).get q).1.2 k = some p.1.2 then
          b2z (c ((freeCoords L₁ t).get q).1.1 p.1.1 k) else 0) * freeCoordsEquiv L₁ t v q := by
    symm
    let eL₁ : Fin (freeCoords L₁ t).length ≃
        ((j : Fin L₁.length) × { b : Fin 8 // L₁.get j + basisDeg b = t }) :=
      (Equiv.ofBijective (fun idx => (freeCoords L₁ t).get idx)
        ⟨fun a b h => (List.Nodup.get_inj_iff (nodup_freeCoords L₁ t)).mp h,
         fun s => let ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (mem_freeCoords L₁ t s); ⟨⟨k, hk⟩, heq⟩⟩).trans
        { toFun := fun s => ⟨s.1.1, ⟨s.1.2, s.2⟩⟩, invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Finset.sum_equiv eL₁ (fun _ => by simp only [Finset.mem_univ]) fun _ _ => rfl
  rw [hpair]; refine Finset.sum_congr rfl fun q _ => congrArg (· * _) ?_
  symm; rw [tableMat, b2z_foldl_xor, show b2z false = 0 from rfl, zero_add, list_finRange_map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    change b2z (decide (L₂.get p.1.1 + basisDeg k = L₁.get ((freeCoords L₁ t).get q).1.1) &&
      decide (basisMul ((freeCoords L₁ t).get q).1.2 k = some p.1.2) &&
      c ((freeCoords L₁ t).get q).1.1 p.1.1 k) = _
    by_cases h1 : L₂.get p.1.1 + basisDeg k = L₁.get ((freeCoords L₁ t).get q).1.1 <;>
    by_cases h2 : basisMul ((freeCoords L₁ t).get q).1.2 k = some p.1.2 <;>
    cases c ((freeCoords L₁ t).get q).1.1 p.1.1 k <;>
    simp only [h1, h2, decide_true, decide_false, Bool.and_true, Bool.and_false,
      true_and, false_and, and_false, ↓reduceIte, b2z, Bool.false_eq_true]

private lemma exact_tableDiff {L₁ L₂ L₃ : List ℕ}
    (c₁ : Fin L₁.length → Fin L₂.length → Fin 8 → Bool)
    (c₂ : Fin L₂.length → Fin L₃.length → Fin 8 → Bool) (T : ℕ)
    (hchk : (List.range (T + 1)).all (fun t =>
      checkExactBool (tableMat L₁ L₂ c₁ t) (tableMat L₂ L₃ c₂ t)) = true) :
    ExactA1Step (tableDiff L₁ L₂ c₁) (tableDiff L₂ L₃ c₂) T := fun t ht =>
  exact_of_checkExactBool (freeCoordsEquiv L₁ t) (freeCoordsEquiv L₂ t) (freeCoordsEquiv L₃ t)
    ((tableDiff L₁ L₂ c₁).toFun t) ((tableDiff L₂ L₃ c₂).toFun t)
    (tableMat L₁ L₂ c₁ t) (tableMat L₂ L₃ c₂ t)
    (freeCoordsEquiv_tableDiff c₁ t) (freeCoordsEquiv_tableDiff c₂ t)
    ((List.all_eq_true.mp hchk) t (List.mem_range.mpr (by omega)))

private def pliftVecEquiv (P : Prop) [Decidable P] :
    (PLift P → ZMod 2) ≃ₗ[ZMod 2] (Fin (if P then 1 else 0) → ZMod 2) :=
  if h : P then
    { toFun := fun f _ => f ⟨h⟩, invFun := fun g _ => g ⟨0, by simp [h]⟩,
      left_inv := fun _ => rfl,
      right_inv := fun g => funext fun r => by
        rw [show r = ⟨0, by simp [h]⟩ from Fin.ext (by have := r.isLt; simp [h] at this; omega)],
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  else
    { toFun := fun _ r => False.elim (by have := r.isLt; simp [h] at this),
      invFun := fun _ ⟨hp⟩ => False.elim (h hp),
      left_inv := fun _ => funext fun ⟨hp⟩ => False.elim (h hp),
      right_inv := fun _ => funext fun r => False.elim (by have := r.isLt; simp [h] at this),
      map_add' := fun _ _ => funext fun r => False.elim (by have := r.isLt; simp [h] at this),
      map_smul' := fun _ _ => funext fun r => False.elim (by have := r.isLt; simp [h] at this) }

/-- The 2-cell `𝒜(1)`-module `C_η` with basis `x₀ (deg 0), x₂ (deg 2)`, `Sq¹ = 0`, `Sq²(x₀) = x₂`. -/
def cEtaMod : GradedA1Module where
  carrier t := PLift (t = 0 ∨ t = 2) → ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 _ := 0
  actSq2 t :=
    { toFun := fun f _ => if h : t = 0 then f ⟨Or.inl h⟩ else 0
      map_add' := fun _ _ => funext fun _ => by split_ifs <;> simp
      map_smul' := fun _ _ => funext fun _ => by split_ifs <;> simp }
  sq1_sq1 _ _ := rfl
  sq2_sq2 _ _ := funext fun _ => by simp

/-- Generator degrees for the minimal `𝒜(1)`-resolution of `𝔽₂` through `T = 6`. -/
def trivGens : ℕ → List ℕ
  | 0 => [0] | 1 => [1, 2] | 2 => [2, 4] | s => [s]

private lemma trivGens_len_pos (s : ℕ) : 0 < (trivGens s).length := by
  match s with | 0 | 1 | 2 | _ + 3 => simp [trivGens]

private lemma trivGens_get0 (s : ℕ) : (trivGens s).get ⟨0, trivGens_len_pos s⟩ = s := by
  match s with | 0 | 1 | 2 | _ + 3 => simp [trivGens]

private def trivD0 : A1Hom (freeA1Sum (trivGens 0)) trivialA1Module :=
  (freeA1SumHomEquiv (trivGens 0) trivialA1Module).symm fun _ _ => 1

private def trivDiffTbl : ∀ s, Fin (trivGens (s + 1)).length → Fin (trivGens s).length → Fin 8 → Bool
  | 0, j, _, k => (j.1 == 0 && k == 1) || (j.1 == 1 && k == 2)
  | 1, j, i, k => (j.1 == 0 && i.1 == 0 && k == 1) ||
                  (j.1 == 1 && ((i.1 == 0 && k == 3) || (i.1 == 1 && k == 2)))
  | _ + 2, _, i, k => i.1 == 0 && k == 1

private def trivDiff (s : ℕ) :
    A1Hom (freeA1Sum (trivGens (s + 1))) (freeA1Sum (trivGens s)) :=
  tableDiff (trivGens (s + 1)) (trivGens s) (trivDiffTbl s)

/-- Exact minimal `𝒜(1)`-resolution of `𝔽₂` through `T = 6` for ANY homological bound `S`. -/
def trivRes (S : ℕ) : MinimalA1Resolution trivialA1Module S 6 where
  gens := trivGens; d0 := trivD0; d := trivDiff
  d0_surj t _ y := by
    by_cases ht0 : t = 0
    · subst ht0
      let g0 : (freeA1Sum (trivGens 0)).carrier 0 := freeA1SumGen (trivGens 0) ⟨0, by decide⟩
      refine ⟨(y ⟨rfl⟩) • g0, funext fun ⟨_⟩ => ?_⟩
      have h1 : trivD0.toFun 0 g0 = fun _ => 1 :=
        congrFun ((freeA1SumHomEquiv (trivGens 0) trivialA1Module).apply_symm_apply fun _ _ => 1)
          ⟨0, by decide⟩
      rw [(trivD0.toFun 0).map_smul, h1]; exact mul_one _
    · exact ⟨0, funext fun ⟨h⟩ => absurd h ht0⟩
  exact_zero _ t ht := by
    have hchk : (List.range 7).all (fun u =>
        checkExactBool (tableMat [1, 2] [0] (trivDiffTbl 0) u)
          (fun (_ : Fin (if u = 0 then 1 else 0)) q => ((freeCoords [0] u).get q).1.2 == 0)) = true := by
      decide
    refine exact_of_checkExactBool (freeCoordsEquiv [1, 2] t) (freeCoordsEquiv [0] t)
      (pliftVecEquiv (t = 0)) ((trivDiff 0).toFun t) (trivD0.toFun t)
      (tableMat [1, 2] [0] (trivDiffTbl 0) t) (fun _ q => ((freeCoords [0] t).get q).1.2 == 0)
      (freeCoordsEquiv_tableDiff (trivDiffTbl 0) t) ?_
      ((List.all_eq_true.mp hchk) t (List.mem_range.mpr (by omega)))
    intro v r
    by_cases ht0 : t = 0
    · subst ht0
      have hsum : trivD0.toFun 0 v = v ⟨0, by decide⟩ ⟨0, by decide⟩ • (fun _ => 1) := by
        change ∑ i : Fin [0].length, ∑ b : { b : Fin 8 // [0].get i + basisDeg b = 0 },
          v i b • trivialA1Module.castDeg b.2 (trivialA1Module.actBasis b.1 ([0].get i) (fun _ => 1)) = _
        rw [Finset.sum_eq_single ⟨0, by decide⟩]
        · rw [Finset.sum_eq_single ⟨0, by decide⟩]
          · rfl
          · rintro ⟨b, hb⟩ _ hne; exfalso; apply hne; ext; fin_cases b <;> simp [basisDeg] at hb ⊢
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro i _ hi; exfalso; apply hi; revert i; decide
        · intro h; exact absurd (Finset.mem_univ _) h
      change (trivD0.toFun 0 v) ⟨rfl⟩ = _
      rw [hsum]; change v ⟨0, by decide⟩ ⟨0, by decide⟩ * 1 = _
      rw [mul_one, Finset.sum_eq_single ⟨0, by decide⟩]
      · rw [show b2z (((freeCoords [0] 0).get ⟨0, by decide⟩).1.2 == 0) = 1 by decide, one_mul]; rfl
      · intro c _ hc; exfalso; apply hc; revert c; decide
      · intro h; exact absurd (Finset.mem_univ _) h
    · exfalso; have := r.isLt; simp [ht0] at this
  exact_succ s _ := by
    match s with
    | 0 => exact exact_tableDiff _ _ 6 (by decide)
    | 1 => exact exact_tableDiff _ _ 6 (by decide)
    | 2 => exact exact_tableDiff _ _ 6 (by decide)
    | 3 => exact exact_tableDiff _ _ 6 (by decide)
    | 4 => exact exact_tableDiff _ _ 6 (by decide)
    | 5 => exact exact_tableDiff _ _ 6 (by decide)
    | s' + 6 =>
      intro t ht
      have hsub : Subsingleton ((freeA1Sum (trivGens (s' + 6 + 1))).carrier t) :=
        ⟨fun _ _ => funext fun i => funext fun ⟨b, hb⟩ => by
          have hget : (trivGens (s' + 6 + 1)).get i = s' + 7 := by
            have h0 : i = ⟨0, by simp [trivGens]⟩ := Fin.ext (by
              have := i.isLt; simp [trivGens] at this; omega)
            subst h0; rfl
          omega⟩
      ext v; rw [hsub.elim v 0]; simp
  minimal s _ := tableDiff_minimal (trivDiffTbl s) (by
    match s with | 0 | 1 => intro j i; revert j i; decide | _ + 2 => intro _ _; simp [trivDiffTbl])

/-- The `(0, 0)` `Sq¹`-entry of `(trivRes S).d s` equals `1` for every `s`. -/
lemma trivRes_d_gen0_sq1 (S s : ℕ) :
    ((trivRes S).d s).toFun (((trivRes S).gens (s + 1)).get ⟨0, trivGens_len_pos (s + 1)⟩)
      (freeA1SumGen ((trivRes S).gens (s + 1)) ⟨0, trivGens_len_pos (s + 1)⟩)
      ⟨0, trivGens_len_pos s⟩
      ⟨1, by show (trivGens s).get ⟨0, trivGens_len_pos s⟩ + basisDeg 1 =
               (trivGens (s + 1)).get ⟨0, trivGens_len_pos (s + 1)⟩
             rw [trivGens_get0, trivGens_get0]; rfl⟩ = 1 := by
  have h1 := congrFun (congrFun (congrFun
    ((freeA1SumHomEquiv (trivGens (s + 1)) (freeA1Sum (trivGens s))).apply_symm_apply
      (fun j i k => b2z (trivDiffTbl s j i k.1)))
    ⟨0, trivGens_len_pos (s + 1)⟩)
    ⟨0, trivGens_len_pos s⟩)
    ⟨1, by rw [trivGens_get0, trivGens_get0]; rfl⟩
  have htbl : trivDiffTbl s ⟨0, trivGens_len_pos (s + 1)⟩ ⟨0, trivGens_len_pos s⟩ 1 = true := by
    match s with | 0 | 1 | _ + 2 => rfl
  exact h1.trans (by rw [htbl]; rfl)

private def cEtaGens : ℕ → List ℕ
  | 0 => [0] | 1 => [1, 3] | 2 => [2, 4, 6] | 3 => [3, 5, 7] | 4 => [4, 6, 8] | 5 => [5, 7] | _ => []

private def cEtaD0 : A1Hom (freeA1Sum (cEtaGens 0)) cEtaMod :=
  (freeA1SumHomEquiv (cEtaGens 0) cEtaMod).symm fun _ _ => 1

private def cEtaDiffTbl : ∀ s, Fin (cEtaGens (s + 1)).length → Fin (cEtaGens s).length → Fin 8 → Bool
  | 0, j, _, k => (j.1 == 0 && k == 1) || (j.1 == 1 && k == 3)
  | 1, j, i, k => (j.1 == 0 && i.1 == 0 && k == 1) || (j.1 == 1 && i.1 == 1 && k == 1) ||
                  (j.1 == 2 && ((i.1 == 0 && k == 6) || (i.1 == 1 && k == 3)))
  | 2, j, i, k => (j.1 == 0 && i.1 == 0 && k == 1) || (j.1 == 1 && i.1 == 1 && k == 1) ||
                  (j.1 == 2 && ((i.1 == 0 && k == 6) || (i.1 == 2 && k == 1)))
  | 3, j, i, k => (j.1 == 0 && i.1 == 0 && k == 1) || (j.1 == 1 && i.1 == 1 && k == 1) ||
                  (j.1 == 2 && ((i.1 == 0 && k == 6) || (i.1 == 2 && k == 1)))
  | 4, j, i, k => (j.1 == 0 && i.1 == 0 && k == 1) || (j.1 == 1 && i.1 == 1 && k == 1)
  | _ + 5, _, _, _ => false

private def cEtaDiff (s : ℕ) :
    A1Hom (freeA1Sum (cEtaGens (s + 1))) (freeA1Sum (cEtaGens s)) :=
  tableDiff (cEtaGens (s + 1)) (cEtaGens s) (cEtaDiffTbl s)

/-- Exact minimal `𝒜(1)`-resolution of `C_η` through `S = 5, T = 8`. -/
def cEtaRes : MinimalA1Resolution cEtaMod 5 8 where
  gens := cEtaGens; d0 := cEtaD0; d := cEtaDiff
  d0_surj t _ y := by
    by_cases h0 : t = 0
    · subst h0
      let g0 : (freeA1Sum (cEtaGens 0)).carrier 0 := freeA1SumGen (cEtaGens 0) ⟨0, by decide⟩
      refine ⟨(y ⟨Or.inl rfl⟩) • g0, funext fun ⟨_⟩ => ?_⟩
      have h1 : cEtaD0.toFun 0 g0 = fun _ => 1 :=
        congrFun ((freeA1SumHomEquiv (cEtaGens 0) cEtaMod).apply_symm_apply fun _ _ => 1) ⟨0, by decide⟩
      rw [(cEtaD0.toFun 0).map_smul, h1]; exact mul_one _
    · by_cases h2 : t = 2
      · subst h2
        let g0 : (freeA1Sum (cEtaGens 0)).carrier 0 := freeA1SumGen (cEtaGens 0) ⟨0, by decide⟩
        refine ⟨(y ⟨Or.inr rfl⟩) • (freeA1Sum (cEtaGens 0)).actSq2 0 g0, funext fun ⟨_⟩ => ?_⟩
        have h1 : cEtaD0.toFun 0 g0 = fun _ => 1 :=
          congrFun ((freeA1SumHomEquiv (cEtaGens 0) cEtaMod).apply_symm_apply fun _ _ => 1) ⟨0, by decide⟩
        rw [(cEtaD0.toFun 2).map_smul, cEtaD0.map_sq2 0 g0, h1]
        exact mul_one _
      · exact ⟨0, funext fun ⟨h⟩ => False.elim (h.elim h0 h2)⟩
  exact_zero _ t ht := by
    have hchk : (List.range 9).all (fun u =>
        checkExactBool (tableMat [1, 3] [0] (cEtaDiffTbl 0) u)
          (fun (_ : Fin (if u = 0 ∨ u = 2 then 1 else 0)) q =>
            (u == 0 && ((freeCoords [0] u).get q).1.2 == 0) ||
            (u == 2 && ((freeCoords [0] u).get q).1.2 == 2))) = true := by decide
    refine exact_of_checkExactBool (freeCoordsEquiv [1, 3] t) (freeCoordsEquiv [0] t)
      (pliftVecEquiv (t = 0 ∨ t = 2)) ((cEtaDiff 0).toFun t) (cEtaD0.toFun t)
      (tableMat [1, 3] [0] (cEtaDiffTbl 0) t)
      (fun _ q => (t == 0 && ((freeCoords [0] t).get q).1.2 == 0) ||
                  (t == 2 && ((freeCoords [0] t).get q).1.2 == 2))
      (freeCoordsEquiv_tableDiff (cEtaDiffTbl 0) t) ?_
      ((List.all_eq_true.mp hchk) t (List.mem_range.mpr (by omega)))
    intro v r
    by_cases h02 : t = 0 ∨ t = 2
    · rcases h02 with rfl | rfl
      · have hsum : cEtaD0.toFun 0 v = v ⟨0, by decide⟩ ⟨0, by decide⟩ • (fun _ => 1) := by
          change ∑ i : Fin [0].length, ∑ b : { b : Fin 8 // [0].get i + basisDeg b = 0 },
            v i b • cEtaMod.castDeg b.2 (cEtaMod.actBasis b.1 ([0].get i) (fun _ => 1)) = _
          rw [Finset.sum_eq_single ⟨0, by decide⟩]
          · rw [Finset.sum_eq_single ⟨0, by decide⟩]
            · rfl
            · rintro ⟨b, hb⟩ _ hne; exfalso; apply hne; ext; fin_cases b <;> simp [basisDeg] at hb ⊢
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi; exfalso; apply hi; revert i; decide
          · intro h; exact absurd (Finset.mem_univ _) h
        change (cEtaD0.toFun 0 v) ⟨Or.inl rfl⟩ = _
        rw [hsum]; change v ⟨0, by decide⟩ ⟨0, by decide⟩ * 1 = _
        rw [mul_one, Finset.sum_eq_single ⟨0, by decide⟩]
        · rw [show b2z ((0 == 0 && ((freeCoords [0] 0).get ⟨0, by decide⟩).1.2 == 0) ||
            (0 == 2 && ((freeCoords [0] 0).get ⟨0, by decide⟩).1.2 == 2)) = 1 by decide, one_mul]; rfl
        · intro c _ hc; exfalso; apply hc; revert c; decide
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hsum : cEtaD0.toFun 2 v = v ⟨0, by decide⟩ ⟨2, by decide⟩ • cEtaMod.actSq2 0 (fun _ => 1) := by
          change ∑ i : Fin [0].length, ∑ b : { b : Fin 8 // [0].get i + basisDeg b = 2 },
            v i b • cEtaMod.castDeg b.2 (cEtaMod.actBasis b.1 ([0].get i) (fun _ => 1)) = _
          rw [Finset.sum_eq_single ⟨0, by decide⟩]
          · rw [Finset.sum_eq_single ⟨2, by decide⟩]
            · rfl
            · rintro ⟨b, hb⟩ _ hne; exfalso; apply hne; ext; fin_cases b <;> simp [basisDeg] at hb ⊢
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hi; exfalso; apply hi; revert i; decide
          · intro h; exact absurd (Finset.mem_univ _) h
        change (cEtaD0.toFun 2 v) ⟨Or.inr rfl⟩ = _
        rw [hsum]; change v ⟨0, by decide⟩ ⟨2, by decide⟩ * 1 = _
        rw [mul_one, Finset.sum_eq_single ⟨0, by decide⟩]
        · rw [show b2z ((2 == 0 && ((freeCoords [0] 2).get ⟨0, by decide⟩).1.2 == 0) ||
            (2 == 2 && ((freeCoords [0] 2).get ⟨0, by decide⟩).1.2 == 2)) = 1 by decide, one_mul]; rfl
        · intro c _ hc; exfalso; apply hc; revert c; decide
        · intro h; exact absurd (Finset.mem_univ _) h
    · exfalso; have := r.isLt; simp [h02] at this
  exact_succ s hs := by
    match s with
    | 0 => exact exact_tableDiff _ _ 8 (by decide)
    | 1 => exact exact_tableDiff _ _ 8 (by decide)
    | 2 => exact exact_tableDiff _ _ 8 (by decide)
    | 3 => exact exact_tableDiff _ _ 8 (by decide)
    | _ + 4 => omega
  minimal s hs := tableDiff_minimal (cEtaDiffTbl s) (by
    match s with | 0 | 1 | 2 | 3 | 4 => intro j i; revert j i; decide | _ + 5 => omega)

/-! ### Part 4: Finite-Dimensionality of `Ext` and Canonical Yoneda `h₀`-Action -/

instance instFinite_ext {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (s t : ℕ) : Module.Finite (ZMod 2) (R.ext s t) := by
  have : ∀ i : Fin (R.gens s).length,
      Module.Finite (ZMod 2) ((suspend t trivialA1Module).carrier ((R.gens s).get i)) := by
    intro i
    by_cases h : (R.gens s).get i = t
    · let e : (suspend t trivialA1Module).carrier ((R.gens s).get i) ≃ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun f => f ⟨by omega⟩ ⟨by omega⟩, invFun := fun c _ _ => c,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      exact Module.Finite.equiv e.symm
    · have : Subsingleton ((suspend t trivialA1Module).carrier ((R.gens s).get i)) :=
        ⟨fun _ _ => funext fun ⟨_⟩ => funext fun ⟨_⟩ => False.elim (h (by omega))⟩
      infer_instance
  have : Module.Finite (ZMod 2) (A1Hom (freeA1Sum (R.gens s)) (suspend t trivialA1Module)) :=
    Module.Finite.equiv (freeA1SumHomEquiv (R.gens s) (suspend t trivialA1Module)).symm
  infer_instance

/-- Canonical identification `R.ext s t ≃ₗ A1Hom (freeA1Sum (R.gens s)) (Σ^t 𝔽₂)` for `s < S`. -/
noncomputable def extHomEquiv {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (s : ℕ) (hs : s < S) (t : ℕ) :
    R.ext s t ≃ₗ[ZMod 2] A1Hom (freeA1Sum (R.gens s)) (suspend t trivialA1Module) :=
  have hker : R.extKer s t = ⊤ := by
    rw [MinimalA1Resolution.extKer, homPullback_eq_zero_of_isMinimalDiff (R.d s) (R.minimal s hs) t]
    exact LinearMap.ker_zero
  have hbdry : R.extBdry s t = ⊥ := by
    cases s with
    | zero => rfl
    | succ s' =>
      rw [MinimalA1Resolution.extBdry,
        homPullback_eq_zero_of_isMinimalDiff (R.d s') (R.minimal s' (by omega)) t]
      exact LinearMap.range_zero
  have hcomap : (R.extBdry s t).comap (R.extKer s t).subtype = ⊥ := by
    rw [hbdry, Submodule.comap_bot, Submodule.ker_subtype]
  ((Submodule.quotEquivOfEqBot _ hcomap).trans (LinearEquiv.ofEq _ _ hker)).trans Submodule.topEquiv

/-- Coordinate formula for `h₀`-multiplication induced by the `Sq¹`-coefficients of `R.d s`. -/
def h0CoordFun {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) (s t : ℕ)
    (φ : A1Hom (freeA1Sum (R.gens s)) (suspend t trivialA1Module))
    (j : Fin (R.gens (s + 1)).length) :
    (suspend (t + 1) trivialA1Module).carrier ((R.gens (s + 1)).get j) :=
  fun ⟨h1⟩ ⟨h2⟩ =>
    ∑ i : Fin (R.gens s).length,
      if hi : (R.gens s).get i + basisDeg 1 = (R.gens (s + 1)).get j then
        ((R.d s).toFun ((R.gens (s + 1)).get j) (freeA1SumGen (R.gens (s + 1)) j) i ⟨1, hi⟩) *
          (φ.toFun ((R.gens s).get i) (freeA1SumGen (R.gens s) i)
            ⟨by have : basisDeg 1 = 1 := rfl; omega⟩ ⟨by have : basisDeg 1 = 1 := rfl; omega⟩)
      else 0

/-- Canonical Yoneda `h₀`-multiplication `Ext^{s,t} →ₗ Ext^{s+1,t+1}` induced by the
`Sq¹`-coefficients of the minimal differential `R.d s`. -/
noncomputable def h0Act {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T)
    (s : ℕ) (hs : s + 1 < S) (t : ℕ) : R.ext s t →ₗ[ZMod 2] R.ext (s + 1) (t + 1) :=
  let e := freeA1SumHomEquiv (R.gens (s + 1)) (suspend (t + 1) trivialA1Module)
  let h0Hom : A1Hom (freeA1Sum (R.gens s)) (suspend t trivialA1Module) →ₗ[ZMod 2]
      A1Hom (freeA1Sum (R.gens (s + 1))) (suspend (t + 1) trivialA1Module) :=
    { toFun := fun φ => e.symm (h0CoordFun R s t φ)
      map_add' := fun φ ψ => by
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
        funext j ⟨h1⟩ ⟨h2⟩
        show h0CoordFun R s t (φ + ψ) j ⟨h1⟩ ⟨h2⟩ =
          h0CoordFun R s t φ j ⟨h1⟩ ⟨h2⟩ + h0CoordFun R s t ψ j ⟨h1⟩ ⟨h2⟩
        simp only [h0CoordFun]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          by_cases hi : (R.gens s).get i + basisDeg 1 = (R.gens (s + 1)).get j
          · simp only [dif_pos hi]; exact mul_add _ _ _
          · simp only [dif_neg hi, add_zero]
      map_smul' := fun c φ => by
        apply e.injective
        rw [map_smul, e.apply_symm_apply, e.apply_symm_apply]
        funext j ⟨h1⟩ ⟨h2⟩
        show h0CoordFun R s t (c • φ) j ⟨h1⟩ ⟨h2⟩ = c * h0CoordFun R s t φ j ⟨h1⟩ ⟨h2⟩
        simp only [h0CoordFun]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          by_cases hi : (R.gens s).get i + basisDeg 1 = (R.gens (s + 1)).get j
          · simp only [dif_pos hi]; change _ * (c * _) = c * (_ * _); ring
          · simp only [dif_neg hi, mul_zero] }
  ((extHomEquiv R (s + 1) hs (t + 1)).symm.toLinearMap.comp h0Hom).comp
    (extHomEquiv R s (by omega) t).toLinearMap

end EverythingIsALie.Topology.AdamsExtGaugeGroups
