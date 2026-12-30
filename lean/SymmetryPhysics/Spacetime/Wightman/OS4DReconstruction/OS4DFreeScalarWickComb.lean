/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarCluster
import SymmetryPhysics.Spacetime.Wightman.FreeScalarNPointReehSchliederBase4D

/-!
# 4D Free Massive Scalar: All-`n` Bosonic Fock Wick Expansion and Minkowski Wick Formula

Proves the exact all-`n` Wick formula for the 4D free massive Klein–Gordon `StandardWightmanField4D`:

1. **Exact All-`n` Bosonic Fock Wick Expansion over Involutions (`freeScalar_foldr_eq_sum_partialPairing`):**
   Expands `φ(f₀) ⋯ φ(f_{n-1}) Ω` in `BosonicFockDom m` directly as the sum over all involutions
   `σ : PartialPairing n` of the product of 2-point contractions `freeScalarW2 hm (conjFn (f i)) (f (σ i))`
   acting on the normal-ordered creation product over the fixed points of `σ`.
2. **Exact All-`n` Minkowski Wick Formula (`wightmanDist_freeScalar_wick`):**
   Projects onto the vacuum sector (`invFixedList σ = []`), killing all non-fixed-point-free
   involutions and yielding
   `wightmanDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0) (prodSchwartz f)
     = ∑ P : Pairing n, ∏ e : pairsOf P, freeScalarW2 hm (conjFn (f e.1)) (f (P.1 e.1))`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Involutions, Fixed-Point Lists, and Bosonic CCR Annihilation Formula -/

/-- All involutions of `Fin n` (partial pairings with possible fixed points). -/
private abbrev PartialPairing (n : ℕ) := { σ : Equiv.Perm (Fin n) // ∀ i : Fin n, σ (σ i) = i }

private def invPairs {n : ℕ} (σ : PartialPairing n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i < σ.1 i

private def invFixed {n : ℕ} (σ : PartialPairing n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => σ.1 i = i

private def invFixedList {n : ℕ} (σ : PartialPairing n) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (σ.1 i = i)

private lemma invFixedList_nodup {n : ℕ} (σ : PartialPairing n) : (invFixedList σ).Nodup :=
  (List.nodup_finRange n).filter _

private lemma invFixedList_toFinset {n : ℕ} (σ : PartialPairing n) :
    (invFixedList σ).toFinset = invFixed σ := by
  ext i; simp [invFixedList, invFixed]

private lemma list_erase_eq_filter_ne {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ k : α, l.erase k = l.filter (fun i => decide (i ≠ k))
  | [], _, _ => rfl
  | a :: as, hnd, k => by
    rw [List.nodup_cons] at hnd
    by_cases hak : a = k
    · subst hak
      simp only [List.erase_cons_head, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      symm
      exact List.filter_eq_self.mpr fun x hx => by
        simp only [decide_eq_true_eq]
        exact fun h => hnd.1 (h ▸ hx)
    · have hbeq : (a == k) = false := beq_false_of_ne hak
      simp only [List.erase_cons, hbeq, List.filter_cons, ne_eq, hak, not_false_eq_true,
        decide_true, ↓reduceIte]
      exact congr_arg (a :: ·) (list_erase_eq_filter_ne hnd.2 k)

private def liftFixZero {n : ℕ} (τ : PartialPairing n) : PartialPairing (n + 1) :=
  let σ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.cases 0 (fun i => (τ.1 i).succ)
      invFun := Fin.cases 0 (fun i => (τ.1 i).succ)
      left_inv := Fin.cases rfl fun i => by simp [τ.2]
      right_inv := Fin.cases rfl fun i => by simp [τ.2] }
  ⟨σ, fun i => σ.left_inv i⟩

private def liftPairZero {n : ℕ} (τ : PartialPairing n) (k : Fin n) (hk : τ.1 k = k) :
    PartialPairing (n + 1) :=
  let f : Fin (n + 1) → Fin (n + 1) := Fin.cases k.succ fun i => if i = k then 0 else (τ.1 i).succ
  have hinv : ∀ x : Fin (n + 1), f (f x) = x := Fin.cases (by simp [f]) fun i => by
    by_cases hik : i = k
    · subst hik; simp [f]
    · have hτne : τ.1 i ≠ k := fun h => hik (by rw [← hk, ← h, τ.2])
      simp [f, hik, hτne, τ.2]
  ⟨⟨f, f, hinv, hinv⟩, hinv⟩

private lemma sigma_subtype_ext {α β : Type*} {P : α → β → Prop} {a₁ a₂ : α}
    {b₁ : {x // P a₁ x}} {b₂ : {x // P a₂ x}} (ha : a₁ = a₂) (hb : b₁.1 = b₂.1) :
    (⟨a₁, b₁⟩ : Σ a, {x // P a x}) = ⟨a₂, b₂⟩ := by
  subst ha; exact congr_arg (Sigma.mk a₁) (Subtype.ext hb)

private def partialPairingSuccEquiv (n : ℕ) :
    PartialPairing n ⊕ (Σ τ : PartialPairing n, { k : Fin n // τ.1 k = k }) ≃
      PartialPairing (n + 1) where
  toFun
    | Sum.inl τ => liftFixZero τ
    | Sum.inr ⟨τ, ⟨k, hk⟩⟩ => liftPairZero τ k hk
  invFun σ :=
    if h0 : σ.1 0 = 0 then
      let f : Fin n → Fin n := fun i =>
        (σ.1 i.succ).pred (fun h => by
          have := congr_arg σ.1 h; rw [σ.2, h0] at this; exact Fin.succ_ne_zero i this)
      have hinv : ∀ i : Fin n, f (f i) = i := fun i => by
        apply Fin.succ_injective
        simp only [f, Fin.succ_pred, σ.2]
      Sum.inl ⟨⟨f, f, hinv, hinv⟩, hinv⟩
    else
      let k : Fin n := (σ.1 0).pred h0
      have hk0 : σ.1 0 = k.succ := (Fin.succ_pred _ h0).symm
      have h0k : σ.1 k.succ = 0 := by rw [← hk0, σ.2]
      let f : Fin n → Fin n := fun i =>
        if hi : i = k then k
        else (σ.1 i.succ).pred (fun h => hi (Fin.succ_injective n (by
          have := congr_arg σ.1 h; rw [σ.2, hk0] at this; exact this)))
      have hinv : ∀ i : Fin n, f (f i) = i := fun i => by
        by_cases hi : i = k
        · subst hi; simp [f]
        · have hne : f i ≠ k := fun h => by
            have hs : (f i).succ = k.succ := congr_arg Fin.succ h
            simp only [f, dif_neg hi, Fin.succ_pred] at hs
            have := congr_arg σ.1 hs; rw [σ.2, h0k] at this
            exact Fin.succ_ne_zero i this
          have hfi : f i = (σ.1 i.succ).pred (fun h => hi (Fin.succ_injective n (by
            have := congr_arg σ.1 h; rw [σ.2, hk0] at this; exact this))) := by
            simp only [f, dif_neg hi]
          have hne' : (σ.1 i.succ).pred (fun h => hi (Fin.succ_injective n (by
            have := congr_arg σ.1 h; rw [σ.2, hk0] at this; exact this))) ≠ k := by
            rwa [← hfi]
          change f (f i) = i
          rw [hfi]; dsimp only [f]; rw [dif_neg hne']
          apply Fin.succ_injective; simp only [Fin.succ_pred, σ.2]
      Sum.inr ⟨⟨⟨f, f, hinv, hinv⟩, hinv⟩, ⟨k, by simp [f]⟩⟩
  left_inv u := by
    rcases u with τ | ⟨τ, ⟨k, hk⟩⟩
    · dsimp only
      have h0 : (liftFixZero τ).1 0 = 0 := rfl
      rw [dif_pos h0]
      congr 1; apply Subtype.ext; apply Equiv.ext; intro i
      apply Fin.succ_injective; simp [liftFixZero]
    · dsimp only
      have h0 : (liftPairZero τ k hk).1 0 ≠ 0 := by simp [liftPairZero]
      rw [dif_neg h0]
      congr 1
      have hk_eq : ((liftPairZero τ k hk).1 0).pred h0 = k := by simp [liftPairZero]
      refine sigma_subtype_ext (P := fun (τ : PartialPairing n) (k : Fin n) => τ.1 k = k) ?_ hk_eq
      apply Subtype.ext; apply Equiv.ext; intro i
      change (if hi : i = ((liftPairZero τ k hk).1 0).pred h0 then
        ((liftPairZero τ k hk).1 0).pred h0 else ((liftPairZero τ k hk).1 i.succ).pred _) = τ.1 i
      by_cases hi : i = k
      · subst hi; rw [dif_pos hk_eq.symm, hk_eq, hk]
      · rw [dif_neg (by rwa [hk_eq])]
        apply Fin.succ_injective; simp [liftPairZero, hi]
  right_inv σ := by
    by_cases h0 : σ.1 0 = 0
    · dsimp only; rw [dif_pos h0]
      apply Subtype.ext; apply Equiv.ext
      refine Fin.cases (by simp [liftFixZero, h0]) fun i => by simp [liftFixZero]
    · dsimp only; rw [dif_neg h0]
      apply Subtype.ext; apply Equiv.ext
      refine Fin.cases (by simp [liftPairZero]) fun i => by
        by_cases hi : i = (σ.1 0).pred h0
        · subst hi; simp only [liftPairZero, Equiv.coe_fn_mk, Fin.cases_succ, ↓reduceIte]
          have := congr_arg σ.1 (Fin.succ_pred (σ.1 0) h0); rw [σ.2] at this; exact this.symm
        · simp [liftPairZero, hi]

private lemma invPairs_liftFixZero {n : ℕ} (τ : PartialPairing n) :
    invPairs (liftFixZero τ) = (invPairs τ).image Fin.succ := by
  ext x; refine Fin.cases ?_ (fun i => ?_) x
  · have h0 : (liftFixZero τ).1 0 = 0 := rfl
    simp [invPairs, h0]
  · have hi : (liftFixZero τ).1 i.succ = (τ.1 i).succ := rfl
    simp [invPairs, hi]

private lemma invPairs_liftPairZero {n : ℕ} (τ : PartialPairing n) (k : Fin n) (hk : τ.1 k = k) :
    invPairs (liftPairZero τ k hk) = insert 0 ((invPairs τ).image Fin.succ) := by
  ext x; refine Fin.cases ?_ (fun i => ?_) x
  · have h0 : (liftPairZero τ k hk).1 0 = k.succ := rfl
    simp [invPairs, h0]
  · by_cases hi : i = k
    · subst hi
      have hval : (liftPairZero τ i hk).1 i.succ = 0 := by simp [liftPairZero]
      simp [invPairs, hval, hk]
    · have hval : (liftPairZero τ k hk).1 i.succ = (τ.1 i).succ := by simp [liftPairZero, hi]
      simp [invPairs, hval]

private lemma invFixedList_liftFixZero {n : ℕ} (τ : PartialPairing n) :
    invFixedList (liftFixZero τ) = 0 :: (invFixedList τ).map Fin.succ := by
  unfold invFixedList
  rw [List.finRange_succ, List.filter_cons]
  have h0 : (liftFixZero τ).1 0 = 0 := rfl
  simp only [h0, decide_true, ↓reduceIte, List.filter_map]
  congr 2
  refine List.filter_congr fun i _ => ?_
  have hi : (liftFixZero τ).1 i.succ = (τ.1 i).succ := rfl
  simp [hi]

private lemma invFixedList_liftPairZero {n : ℕ} (τ : PartialPairing n) (k : Fin n) (hk : τ.1 k = k) :
    invFixedList (liftPairZero τ k hk) = ((invFixedList τ).erase k).map Fin.succ := by
  unfold invFixedList
  rw [List.finRange_succ, List.filter_cons]
  have h0 : (liftPairZero τ k hk).1 0 ≠ 0 := by simp [liftPairZero]
  simp only [decide_eq_false h0, Bool.false_eq_true, ↓reduceIte, List.filter_map]
  rw [list_erase_eq_filter_ne ((List.nodup_finRange n).filter _) k, List.filter_filter]
  congr 1
  refine List.filter_congr fun i _ => ?_
  by_cases hi : i = k
  · subst hi
    have hval : (liftPairZero τ i hk).1 i.succ = 0 := by simp [liftPairZero]
    simp [hval, (Fin.succ_ne_zero i).symm]
  · have hval : (liftPairZero τ k hk).1 i.succ = (τ.1 i).succ := by simp [liftPairZero, hi]
    simp [hval, hi]

private lemma bosonAnnihil_createList_map {m : ℝ} {α : Type*} [DecidableEq α]
    (ψ : Lp ℂ 2 (onShellMeasure m)) (g : α → Lp ℂ 2 (onShellMeasure m)) :
    ∀ {l : List α}, l.Nodup →
      bosonAnnihil m ψ (createList m (l.map g)) =
        ∑ k ∈ l.toFinset, ⟪ψ, g k⟫_ℂ • createList m ((l.erase k).map g)
  | [], _ => by simp [createList, annihilOp_vac]
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, createList, List.toFinset_cons]
    have ha_not : a ∉ as.toFinset := by simpa using hnd.1
    rw [Finset.sum_insert ha_not, List.erase_cons_head]
    have hccr := boson_ccr m ψ (g a) (createList m (as.map g))
    have hstep : bosonAnnihil m ψ (bosonCreate m (g a) (createList m (as.map g))) =
        ⟪ψ, g a⟫_ℂ • createList m (as.map g) +
        bosonCreate m (g a) (bosonAnnihil m ψ (createList m (as.map g))) := by
      rw [add_comm]; exact eq_add_of_sub_eq' hccr
    rw [hstep, bosonAnnihil_createList_map ψ g hnd.2, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hka : a ≠ k := fun h => ha_not (h ▸ hk)
    have hbeq : (a == k) = false := beq_false_of_ne hka
    rw [map_smul, List.erase_cons, hbeq]; rfl

/-! ### Section 2: All-`n` Bosonic Fock Wick Expansion and Minkowski Wick Formula -/

private def partialPairingFockTerm {m : ℝ} (hm : 0 < m) {n : ℕ} (f : Fin n → TestFn4D)
    (σ : PartialPairing n) : BosonicFockDom m :=
  (∏ i ∈ invPairs σ, freeScalarW2 hm (conjFn (⇑(f i))) (⇑(f (σ.1 i)))) •
    createList m ((invFixedList σ).map fun i => posShellLp hm (schwartzToFreeTestFn hm (f i)))

/-- **Exact All-`n` Bosonic Fock Wick Expansion over Involutions:**
`φ(f₀) ⋯ φ(f_{n-1}) Ω = ∑ σ : PartialPairing n, (∏_{i < σ i} W₂(f_i*, f_{σ i})) a†(f_{fixed}) Ω`. -/
private theorem freeScalar_foldr_eq_sum_partialPairing {m : ℝ} (hm : 0 < m) :
    ∀ (n : ℕ) (f : Fin n → TestFn4D),
      (List.ofFn f).foldr (fun g Φ => freeScalarField hm (schwartzToFreeTestFn hm g) Φ) (bosonVac m) =
        ∑ σ : PartialPairing n, partialPairingFockTerm hm f σ
  | 0, f => by
    have huniq : ∀ σ : PartialPairing 0, σ = ⟨1, fun i => Fin.elim0 i⟩ :=
      fun σ => Subtype.ext (Equiv.ext fun i => Fin.elim0 i)
    rw [Finset.sum_eq_single ⟨1, fun i => Fin.elim0 i⟩
      (fun σ _ hne => absurd (huniq σ) hne) (fun h => absurd (Finset.mem_univ _) h)]
    simp [partialPairingFockTerm, invPairs, invFixedList, createList]
  | n + 1, f => by
    rw [List.ofFn_succ, List.foldr_cons,
      freeScalar_foldr_eq_sum_partialPairing hm n (fun i => f i.succ), map_sum]
    rw [← Equiv.sum_comp (partialPairingSuccEquiv n), Fintype.sum_sum_type, Fintype.sum_sigma,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [freeScalarField, LinearMap.add_apply, partialPairingFockTerm, map_smul, map_smul, add_comm]
    congr 1
    · change (∏ i ∈ invPairs τ, freeScalarW2 hm (conjFn (⇑(f i.succ))) (⇑(f (τ.1 i).succ))) •
          bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm (f 0)))
            (createList m ((invFixedList τ).map fun i => posShellLp hm (schwartzToFreeTestFn hm (f i.succ)))) =
        partialPairingFockTerm hm f (liftFixZero τ)
      unfold partialPairingFockTerm
      rw [invPairs_liftFixZero, invFixedList_liftFixZero,
        Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective n h)]
      have hprod : (∏ i ∈ invPairs τ, freeScalarW2 hm (conjFn (⇑(f i.succ))) (⇑(f ((liftFixZero τ).1 i.succ)))) =
          ∏ i ∈ invPairs τ, freeScalarW2 hm (conjFn (⇑(f i.succ))) (⇑(f (τ.1 i).succ)) :=
        Finset.prod_congr rfl fun _ _ => rfl
      rw [hprod, List.map_cons, List.map_map]; rfl
    · rw [bosonAnnihil_createList_map _ _ (invFixedList_nodup τ), invFixedList_toFinset,
        Finset.smul_sum, ← Finset.sum_coe_sort (invFixed τ)]
      refine Fintype.sum_equiv
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ fun x => ?_
      change _ = partialPairingFockTerm hm f (liftPairZero τ x.1 (Finset.mem_filter.mp x.2).2)
      have hk : τ.1 x.1 = x.1 := (Finset.mem_filter.mp x.2).2
      unfold partialPairingFockTerm
      rw [invPairs_liftPairZero τ x.1 hk, invFixedList_liftPairZero τ x.1 hk]
      have h0n : (0 : Fin (n + 1)) ∉ (invPairs τ).image Fin.succ := by simp
      rw [Finset.prod_insert h0n, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective n h),
        smul_smul, List.map_map]
      have h0val : (liftPairZero τ x.1 hk).1 0 = x.1.succ := rfl
      have hinner : ⟪negShellLp hm (schwartzToFreeTestFn hm (f 0)),
          posShellLp hm (schwartzToFreeTestFn hm (f x.1.succ))⟫_ℂ =
          freeScalarW2 hm (conjFn (⇑(f 0))) (⇑(f x.1.succ)) :=
        inner_shellLp_eq_freeScalarW2 hm _ _
      have hprod : (∏ i ∈ invPairs τ,
            freeScalarW2 hm (conjFn (⇑(f i.succ))) (⇑(f ((liftPairZero τ x.1 hk).1 i.succ)))) =
          ∏ i ∈ invPairs τ, freeScalarW2 hm (conjFn (⇑(f i.succ))) (⇑(f (τ.1 i).succ)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ x.1 := fun h => by
          subst h; have := (Finset.mem_filter.mp hi).2; rw [hk] at this; exact lt_irrefl _ this
        have hval : (liftPairZero τ x.1 hk).1 i.succ = (τ.1 i).succ := by simp [liftPairZero, hne]
        rw [hval]
      rw [h0val, hprod, hinner, mul_comm]; rfl

private lemma fockInner_vac_createList {m : ℝ} (hm : 0 < m) (l : List (Lp ℂ 2 (onShellMeasure m))) :
    fockInner (onShellMeasure m) (bosonVac m) (createList m l) = if l = [] then 1 else 0 := by
  cases l with
  | nil =>
    simp only [↓reduceIte, createList]
    have h1 : fockInner (onShellMeasure m) (bosonVac m) (bosonVac m) =
        ⟪bosonicFockVac m, bosonicFockVac m⟫_ℂ := (fockDomEmbed_inner m (bosonVac m) (bosonVac m)).symm
    have hΩ : ‖bosonicFockVac m‖ = 1 := (freeScalarStandardWightmanField hm).Ω_norm
    rw [h1, inner_self_eq_norm_sq_to_K, hΩ]; norm_num
  | cons w ws =>
    simp only [reduceCtorEq, ↓reduceIte, createList]
    rw [← fockInner_annihilOp_left, annihilOp_vac, fockInner_zero_left]

private lemma evalPureStarWord_freeScalar_eq_foldr {m : ℝ} (hm : 0 < m) (l : List TestFn4D) :
    ((evalPureStarWord (freeScalarPureWightmanField hm) (l.map fun g => (false, (0 : Fin 1), g)) :
      bosonicFockDomain m) : BosonicFockHilbert m) =
    ((l.foldr (fun g (u : bosonicFockDomain m) => freeScalarDomainOp hm g u)
      (⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m) : bosonicFockDomain m) :
      BosonicFockHilbert m) := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.foldr_cons, evalPureStarWord, pureFieldOrAdj,
      Bool.false_eq_true, ↓reduceIte]
    exact congr_arg (fun u : bosonicFockDomain m => (freeScalarDomainOp hm g u : BosonicFockHilbert m))
      (Subtype.ext ih)

/-- **Exact All-`n` Minkowski Wick Formula for `freeScalarStandardWightmanField hm`:**
`wightmanDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0) (prodSchwartz f)
  = ∑ P : Pairing n, ∏ e : pairsOf P, freeScalarW2 hm (conjFn (f e.1)) (f (P.1 e.1))`. -/
theorem wightmanDist_freeScalar_wick {m : ℝ} (hm : 0 < m) (n : ℕ) (f : Fin n → TestFn4D) :
    wightmanDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0) (prodSchwartz f) =
      ∑ P : Pairing n, ∏ e : pairsOf P, freeScalarW2 hm (conjFn (⇑(f e.1))) (⇑(f (P.1 e.1))) := by
  rw [wightmanDist_prodSchwartz]
  have hlist : (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) =
      (List.ofFn f).map fun g => (false, (0 : Fin 1), g) := by
    rw [List.map_ofFn]; rfl
  let u : bosonicFockDomain m :=
    (List.ofFn f).foldr (fun g (u : bosonicFockDomain m) => freeScalarDomainOp hm g u)
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩
  have heval : (evalPureStarWord (freeScalarPureWightmanField hm)
      (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) : BosonicFockHilbert m) =
      (u : BosonicFockHilbert m) := by
    rw [hlist]; exact evalPureStarWord_freeScalar_eq_foldr hm (List.ofFn f)
  change ⟪bosonicFockVac m, (evalPureStarWord (freeScalarPureWightmanField hm)
    (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) : BosonicFockHilbert m)⟫_ℂ = _
  rw [heval]
  have hvac_emb : bosonicFockVac m = fockDomEmbed m (bosonVac m) := rfl
  have hdom_emb : (u : BosonicFockHilbert m) = fockDomEmbed m ((fockDomEquiv m).symm u) :=
    (congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply u)).symm
  rw [hvac_emb, hdom_emb, fockDomEmbed_inner]
  have hfold := fockDomEquiv_symm_foldr hm (List.ofFn f)
  change fockInner (onShellMeasure m) (bosonVac m) ((fockDomEquiv m).symm u) = _
  rw [hfold, freeScalar_foldr_eq_sum_partialPairing hm n f]
  have hsum_inner : ∀ s : Finset (PartialPairing n),
      fockInner (onShellMeasure m) (bosonVac m) (∑ σ ∈ s, partialPairingFockTerm hm f σ) =
        ∑ σ ∈ s, fockInner (onShellMeasure m) (bosonVac m) (partialPairingFockTerm hm f σ) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp [fockInner_zero_right]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, fockInner_add_right, ih, Finset.sum_insert ha]
  rw [hsum_inner]
  let S : Finset (PartialPairing n) := Finset.univ.filter fun σ => ∀ i : Fin n, σ.1 i ≠ i
  have hterm (σ : PartialPairing n) :
      fockInner (onShellMeasure m) (bosonVac m) (partialPairingFockTerm hm f σ) =
        if invFixedList σ = [] then
          ∏ i ∈ invPairs σ, freeScalarW2 hm (conjFn (⇑(f i))) (⇑(f (σ.1 i)))
        else 0 := by
    unfold partialPairingFockTerm
    rw [fockInner_smul_right, fockInner_vac_createList hm]
    by_cases hl : invFixedList σ = []
    · simp [hl]
    · have hne : ((invFixedList σ).map fun i => posShellLp hm (schwartzToFreeTestFn hm (f i))) ≠ [] :=
        by simpa using hl
      simp [hl, hne]
  simp_rw [hterm]
  have hzero : ∀ σ ∈ (Finset.univ : Finset (PartialPairing n)), σ ∉ S →
      (if invFixedList σ = [] then
        ∏ i ∈ invPairs σ, freeScalarW2 hm (conjFn (⇑(f i))) (⇑(f (σ.1 i))) else 0) = 0 := by
    intro σ _ hσ
    have hex : ∃ i : Fin n, σ.1 i = i := by
      by_contra hall; push Not at hall
      exact hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
    obtain ⟨i, hi⟩ := hex
    have hne : invFixedList σ ≠ [] := by
      intro hnil
      have hmem : i ∈ invFixedList σ := by simp [invFixedList, hi]
      rw [hnil] at hmem; simp at hmem
    simp [hne]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  symm
  refine Finset.sum_bij (fun (P : Pairing n) _ => (⟨P.1, P.2.1⟩ : PartialPairing n))
    (fun P _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2.2⟩)
    (fun P₁ _ P₂ _ hEq => Subtype.ext (congr_arg (Subtype.val : PartialPairing n → Equiv.Perm (Fin n)) hEq))
    (fun σ hσ => ⟨⟨σ.1, σ.2, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
    fun P _ => ?_
  have hnil : invFixedList (⟨P.1, P.2.1⟩ : PartialPairing n) = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi; exact P.2.2 i (by simpa [invFixedList] using hi)
  rw [if_pos hnil, ← Finset.prod_coe_sort (invPairs ⟨P.1, P.2.1⟩)]
  rfl

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
