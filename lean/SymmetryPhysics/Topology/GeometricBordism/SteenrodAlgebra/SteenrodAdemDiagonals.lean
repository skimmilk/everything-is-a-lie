/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodCartan

/-!
# `D_8`/`V_4` Chain Actions, Asymmetric Iterated Diagonals, and Pascal Identities

This module provides the chain-level building blocks for the `V_4`-equivariant Bullett–Macdonald
proof of the Adem relations:
1. The `D_8`/`V_4` involutions `tau1`, `tau2`, `g1` on `Chain (Quad m)` and their compatibility
   with `bdry4`, `push4`, `pushBdry`, `swap4`, `shuffle23`, `IsNonempty4`, and `aug4Sum`.
2. The asymmetric iterated Steenrod diagonal `iterDiag k a b m` (`(Δ_a ⊗ Δ_b) ∘ Δ_k`) and its
   exact `D_8`-equivariant boundary equation `bdry4_iterDiag`.
3. Mod-2 Pascal binomial coefficient identities `ademC0`, `ademC1` governing the higher `W(ℤ/2)`
   diagonals `Δ_j`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SimplexChainHomotopy
open SymmetryPhysics.Topology.GeometricBordism.CartanDiagonals
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan

/-! ## `D_8` and `V_4` Actions on `Chain (Quad m)` -/

/-- Swap inside the first pair of a 4-tuple: `((A, B), (C, D)) ↦ ((B, A), (C, D))`. -/
def tau1 {m : ℕ} (c : Chain (Quad m)) : Chain (Quad m) := fun q => c ((q.1.2, q.1.1), q.2)

/-- Swap inside the second pair of a 4-tuple: `((A, B), (C, D)) ↦ ((A, B), (D, C))`. -/
def tau2 {m : ℕ} (c : Chain (Quad m)) : Chain (Quad m) := fun q => c (q.1, (q.2.2, q.2.1))

/-- Simultaneous swap inside both pairs: `g1 = tau1 ∘ tau2`. -/
def g1 {m : ℕ} (c : Chain (Quad m)) : Chain (Quad m) := fun q => c ((q.1.2, q.1.1), (q.2.2, q.2.1))

lemma tau1_add {m : ℕ} (c₁ c₂ : Chain (Quad m)) : tau1 (c₁ + c₂) = tau1 c₁ + tau1 c₂ := rfl
lemma tau2_add {m : ℕ} (c₁ c₂ : Chain (Quad m)) : tau2 (c₁ + c₂) = tau2 c₁ + tau2 c₂ := rfl
lemma g1_add {m : ℕ} (c₁ c₂ : Chain (Quad m)) : g1 (c₁ + c₂) = g1 c₁ + g1 c₂ := rfl
lemma swap4_add {m : ℕ} (c₁ c₂ : Chain (Quad m)) : swap4 (c₁ + c₂) = swap4 c₁ + swap4 c₂ := rfl
lemma shuffle23_add {m : ℕ} (c₁ c₂ : Chain (Quad m)) : shuffle23 (c₁ + c₂) = shuffle23 c₁ + shuffle23 c₂ := rfl

lemma tau1_smul {m : ℕ} (r : ZMod 2) (c : Chain (Quad m)) : tau1 (r • c) = r • tau1 c := rfl
lemma tau2_smul {m : ℕ} (r : ZMod 2) (c : Chain (Quad m)) : tau2 (r • c) = r • tau2 c := rfl
lemma g1_smul {m : ℕ} (r : ZMod 2) (c : Chain (Quad m)) : g1 (r • c) = r • g1 c := rfl
lemma swap4_smul {m : ℕ} (r : ZMod 2) (c : Chain (Quad m)) : swap4 (r • c) = r • swap4 c := rfl

lemma tau1_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Chain (Quad m)) :
    tau1 (∑ i ∈ s, f i) = ∑ i ∈ s, tau1 (f i) := by funext q; simp [tau1]
lemma tau2_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Chain (Quad m)) :
    tau2 (∑ i ∈ s, f i) = ∑ i ∈ s, tau2 (f i) := by funext q; simp [tau2]
lemma g1_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Chain (Quad m)) :
    g1 (∑ i ∈ s, f i) = ∑ i ∈ s, g1 (f i) := by funext q; simp [g1]
lemma swap4_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Chain (Quad m)) :
    swap4 (∑ i ∈ s, f i) = ∑ i ∈ s, swap4 (f i) := by funext q; simp [swap4]
lemma shuffle23_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Chain (Quad m)) :
    shuffle23 (∑ i ∈ s, f i) = ∑ i ∈ s, shuffle23 (f i) := by funext q; simp [shuffle23]

lemma tau1_tau1 {m : ℕ} (c : Chain (Quad m)) : tau1 (tau1 c) = c := rfl
lemma tau2_tau2 {m : ℕ} (c : Chain (Quad m)) : tau2 (tau2 c) = c := rfl
lemma g1_g1 {m : ℕ} (c : Chain (Quad m)) : g1 (g1 c) = c := rfl
lemma swap4_swap4 {m : ℕ} (c : Chain (Quad m)) : swap4 (swap4 c) = c := rfl
lemma tau1_tau2 {m : ℕ} (c : Chain (Quad m)) : tau1 (tau2 c) = g1 c := rfl
lemma tau2_tau1 {m : ℕ} (c : Chain (Quad m)) : tau2 (tau1 c) = g1 c := rfl
lemma swap4_tau1 {m : ℕ} (c : Chain (Quad m)) : swap4 (tau1 c) = tau2 (swap4 c) := rfl
lemma swap4_tau2 {m : ℕ} (c : Chain (Quad m)) : swap4 (tau2 c) = tau1 (swap4 c) := rfl
lemma swap4_g1 {m : ℕ} (c : Chain (Quad m)) : swap4 (g1 c) = g1 (swap4 c) := rfl
lemma shuffle23_g1 {m : ℕ} (c : Chain (Quad m)) : shuffle23 (g1 c) = swap4 (shuffle23 c) := rfl
lemma shuffle23_swap4 {m : ℕ} (c : Chain (Quad m)) : shuffle23 (swap4 c) = g1 (shuffle23 c) := rfl

private def tau1Equiv (m : ℕ) : Quad m ≃ Quad m :=
  ⟨fun q => ((q.1.2, q.1.1), q.2), fun q => ((q.1.2, q.1.1), q.2), fun _ => rfl, fun _ => rfl⟩

private def tau2Equiv (m : ℕ) : Quad m ≃ Quad m :=
  ⟨fun q => (q.1, (q.2.2, q.2.1)), fun q => (q.1, (q.2.2, q.2.1)), fun _ => rfl, fun _ => rfl⟩

private def g1Equiv (m : ℕ) : Quad m ≃ Quad m :=
  ⟨fun q => ((q.1.2, q.1.1), (q.2.2, q.2.1)), fun q => ((q.1.2, q.1.1), (q.2.2, q.2.1)),
    fun _ => rfl, fun _ => rfl⟩

private def shufEquiv (m : ℕ) : Quad m ≃ Quad m :=
  ⟨fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)), fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)),
    fun _ => rfl, fun _ => rfl⟩

lemma bdry4_swap4 {m : ℕ} (c : Chain (Quad m)) : bdry4 (swap4 c) = swap4 (bdry4 c) := by
  funext ⟨p₁, p₂⟩; simp only [bdry4, bdryProd, swap4, liftC, tensorC, Pi.add_apply, single]
  refine Fintype.sum_equiv (Equiv.prodComm (Pair m) (Pair m)) _ _ fun ⟨a, b⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, mul_comm, add_comm]; rfl

lemma bdry4_tau1 {m : ℕ} (c : Chain (Quad m)) : bdry4 (tau1 c) = tau1 (bdry4 c) := by
  funext ⟨⟨A₁, B₁⟩, p₂⟩; simp only [bdry4, bdryProd, tau1, liftC, tensorC, Pi.add_apply, single]
  refine Fintype.sum_equiv (tau1Equiv m) _ _ fun ⟨⟨X₁, Y₁⟩, q₂⟩ => ?_
  dsimp only [tau1Equiv, Equiv.coe_fn_mk]
  have h1 : bdry2 (single (X₁, Y₁)) (A₁, B₁) = bdry2 (single (Y₁, X₁)) (B₁, A₁) := by
    have := congrFun (bdry2_swap2 (single (Y₁, X₁))) (A₁, B₁)
    have hs : swap2 (single (Y₁, X₁)) = single (X₁, Y₁) := by
      funext ⟨U, V⟩; simp only [swap2, single, Prod.mk.injEq, and_comm]
    rw [hs] at this; exact this
  rw [h1]; congr 1; congr 1
  · congr 1; simp only [Prod.mk.injEq, and_comm]

lemma bdry4_tau2 {m : ℕ} (c : Chain (Quad m)) : bdry4 (tau2 c) = tau2 (bdry4 c) := by
  have h : tau2 c = swap4 (tau1 (swap4 c)) := rfl
  rw [h, bdry4_swap4, bdry4_tau1, bdry4_swap4]; rfl

lemma bdry4_g1 {m : ℕ} (c : Chain (Quad m)) : bdry4 (g1 c) = g1 (bdry4 c) := by
  rw [← tau1_tau2, bdry4_tau1, bdry4_tau2]; rfl

lemma push4_tau1 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c : Chain (Quad n)) :
    push4 f (tau1 c) = tau1 (push4 f c) := by
  funext ⟨⟨A₁, B₁⟩, p₂⟩; simp only [push4, tau1, liftC]
  refine Fintype.sum_equiv (tau1Equiv n) _ _ fun ⟨⟨X₁, Y₁⟩, q₂⟩ => ?_
  simp only [tau1Equiv, Equiv.coe_fn_mk, single, mapQuad, mapPair, Prod.mk.injEq, and_comm]

lemma push4_tau2 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c : Chain (Quad n)) :
    push4 f (tau2 c) = tau2 (push4 f c) := by
  have h : tau2 c = swap4 (tau1 (swap4 c)) := rfl
  rw [h, push4_swap4, push4_tau1, push4_swap4]; rfl

lemma push4_g1 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c : Chain (Quad n)) :
    push4 f (g1 c) = g1 (push4 f c) := by
  rw [← tau1_tau2, push4_tau1, push4_tau2]; rfl

lemma push4_shuffle23 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c : Chain (Quad n)) :
    push4 f (shuffle23 c) = shuffle23 (push4 f c) := by
  funext ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩; simp only [push4, shuffle23, liftC]
  refine Fintype.sum_equiv (shufEquiv n) _ _ fun ⟨⟨X₁, X₂⟩, ⟨Y₁, Y₂⟩⟩ => ?_
  simp only [shufEquiv, Equiv.coe_fn_mk, single, mapQuad, mapPair, Prod.mk.injEq]
  by_cases h1 : A₁ = X₁.map f.toEmbedding <;> by_cases h2 : B₁ = X₂.map f.toEmbedding <;>
    by_cases h3 : A₂ = Y₁.map f.toEmbedding <;> by_cases h4 : B₂ = Y₂.map f.toEmbedding <;>
    simp [h1, h2, h3, h4]

lemma pushBdry_tau1 (F : ∀ m, Chain (Quad m)) (m : ℕ) :
    pushBdry (fun k => tau1 (F k)) m = tau1 (pushBdry F m) := by
  cases m with
  | zero => rfl
  | succ m =>
    funext q; simp only [pushBdry, tau1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrFun (push4_tau1 k.succAboveOrderEmb (F m)) q

lemma pushBdry_tau2 (F : ∀ m, Chain (Quad m)) (m : ℕ) :
    pushBdry (fun k => tau2 (F k)) m = tau2 (pushBdry F m) := by
  cases m with
  | zero => rfl
  | succ m =>
    funext q; simp only [pushBdry, tau2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrFun (push4_tau2 k.succAboveOrderEmb (F m)) q

lemma pushBdry_g1 (F : ∀ m, Chain (Quad m)) (m : ℕ) :
    pushBdry (fun k => g1 (F k)) m = g1 (pushBdry F m) := by
  cases m with
  | zero => rfl
  | succ m =>
    funext q; simp only [pushBdry, g1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrFun (push4_g1 k.succAboveOrderEmb (F m)) q

lemma pushBdry_shuffle23 (F : ∀ m, Chain (Quad m)) (m : ℕ) :
    pushBdry (fun k => shuffle23 (F k)) m = shuffle23 (pushBdry F m) := by
  cases m with
  | zero => rfl
  | succ m =>
    funext q; simp only [pushBdry, shuffle23, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ => congrFun (push4_shuffle23 k.succAboveOrderEmb (F m)) q

lemma pushBdry_add (F G : ∀ m, Chain (Quad m)) (m : ℕ) :
    pushBdry (fun k => F k + G k) m = pushBdry F m + pushBdry G m := by
  cases m with
  | zero => funext q; simp [pushBdry]
  | succ m => simp only [pushBdry, push4, liftC_add, Finset.sum_add_distrib]

lemma pushBdry_smul (r : ZMod 2) (F : ∀ m, Chain (Quad m)) (m : ℕ) :
    pushBdry (fun k => r • F k) m = r • pushBdry F m := by
  cases m with
  | zero => funext q; simp [pushBdry]
  | succ m => simp only [pushBdry, push4, liftC_smul, ← Finset.smul_sum]

lemma pushBdry_sum {ι : Type} (s : Finset ι) (F : ι → ∀ m, Chain (Quad m)) (m : ℕ) :
    pushBdry (fun k => ∑ i ∈ s, F i k) m = ∑ i ∈ s, pushBdry (F i) m := by
  cases m with
  | zero => funext q; simp [pushBdry]
  | succ m =>
    simp only [pushBdry]
    have h1 : ∀ k : Fin (m + 2),
        push4 k.succAboveOrderEmb (∑ i ∈ s, F i m) = ∑ i ∈ s, push4 k.succAboveOrderEmb (F i m) :=
      fun k => liftC_sum _ s (fun i => F i m)
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]

lemma isNonempty4_smul {m : ℕ} (r : ZMod 2) {c : Chain (Quad m)} (hc : IsNonempty4 c) :
    IsNonempty4 (r • c) := fun q hq => hc q (fun h => hq (by simp [h]))
lemma isNonempty4_tau1 {m : ℕ} {c : Chain (Quad m)} (hc : IsNonempty4 c) : IsNonempty4 (tau1 c) :=
  fun q hq => by have h := hc ((q.1.2, q.1.1), q.2) hq; exact ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩
lemma isNonempty4_tau2 {m : ℕ} {c : Chain (Quad m)} (hc : IsNonempty4 c) : IsNonempty4 (tau2 c) :=
  fun q hq => by have h := hc (q.1, (q.2.2, q.2.1)) hq; exact ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩
lemma isNonempty4_g1 {m : ℕ} {c : Chain (Quad m)} (hc : IsNonempty4 c) : IsNonempty4 (g1 c) :=
  isNonempty4_tau1 (isNonempty4_tau2 hc)
lemma isNonempty4_shuffle23 {m : ℕ} {c : Chain (Quad m)} (hc : IsNonempty4 c) :
    IsNonempty4 (shuffle23 c) :=
  fun q hq => by have h := hc ((q.1.1, q.2.1), (q.1.2, q.2.2)) hq; exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

lemma aug4Sum_smul {m : ℕ} (r : ZMod 2) (c : Chain (Quad m)) :
    aug4Sum (r • c) = r * aug4Sum c := by
  simp only [aug4Sum, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
lemma aug4Sum_tau1 {m : ℕ} (c : Chain (Quad m)) : aug4Sum (tau1 c) = aug4Sum c := by
  unfold aug4Sum tau1
  refine Fintype.sum_equiv (tau1Equiv m) _ _ fun ⟨⟨A, B⟩, p₂⟩ => ?_
  simp only [tau1Equiv, Equiv.coe_fn_mk, aug4, aug2, mul_comm (aug1 A)]
lemma aug4Sum_tau2 {m : ℕ} (c : Chain (Quad m)) : aug4Sum (tau2 c) = aug4Sum c := by
  unfold aug4Sum tau2
  refine Fintype.sum_equiv (tau2Equiv m) _ _ fun ⟨p₁, ⟨A, B⟩⟩ => ?_
  simp only [tau2Equiv, Equiv.coe_fn_mk, aug4, aug2, mul_comm (aug1 A)]
lemma aug4Sum_g1 {m : ℕ} (c : Chain (Quad m)) : aug4Sum (g1 c) = aug4Sum c := by
  unfold aug4Sum g1
  refine Fintype.sum_equiv (g1Equiv m) _ _ fun ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩ => ?_
  simp only [g1Equiv, Equiv.coe_fn_mk, aug4, aug2, mul_comm (aug1 A₁), mul_comm (aug1 A₂)]
lemma aug4Sum_shuffle23 {m : ℕ} (c : Chain (Quad m)) : aug4Sum (shuffle23 c) = aug4Sum c := by
  unfold aug4Sum shuffle23
  refine Fintype.sum_equiv (shufEquiv m) _ _ fun ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩ => ?_
  simp only [shufEquiv, Equiv.coe_fn_mk, aug4, aug2, mul_assoc, mul_left_comm]

/-! ## Asymmetric Iterated Steenrod Diagonals `iterDiag` -/

/-- Asymmetric iterated Steenrod diagonal `(Δ_a ⊗ Δ_b) ∘ Δ_k` on a vertex subset `X ⊆ Fin (m + 1)`. -/
def iterDiagOn {m : ℕ} (k a b : ℕ) (X : VSet m) : Chain (Quad m) :=
  liftC (fun p => tensorC (diag2 a p.1) (diag2 b p.2)) (diag2 k X)

/-- Asymmetric iterated Steenrod diagonal on the top simplex `Δ^m`. -/
def iterDiag (k a b m : ℕ) : Chain (Quad m) := iterDiagOn k a b Finset.univ

lemma push4_iterDiagOn {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (k a b : ℕ) (X : VSet n) :
    push4 f (iterDiagOn k a b X) = iterDiagOn k a b (X.map f.toEmbedding) := by
  rw [iterDiagOn, iterDiagOn, ← push2_diag2]; unfold push4 push2; rw [liftC_comp, liftC_comp]
  exact liftC_congr (fun p => by
    rw [liftC_single]; exact (push4_tensorC f _ _).trans (by rw [push2_diag2, push2_diag2]; rfl)) _

lemma isNonempty4_iterDiagOn {m : ℕ} (k a b : ℕ) (X : VSet m) :
    IsNonempty4 (iterDiagOn k a b X) := by
  intro q hq; by_contra hnot; apply hq; simp only [iterDiagOn, liftC, tensorC]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h1 : diag2 k X p = 0; · simp [h1]
  by_cases h2 : diag2 a p.1 q.1 = 0; · simp [h2]
  by_cases h3 : diag2 b p.2 q.2 = 0; · simp [h3]
  have ha := diag2_nonempty a p.1 q.1 h2; have hb := diag2_nonempty b p.2 q.2 h3
  exact absurd ⟨ha.1, ha.2, hb.1, hb.2⟩ hnot

lemma isNonempty4_iterDiag (k a b m : ℕ) : IsNonempty4 (iterDiag k a b m) :=
  isNonempty4_iterDiagOn k a b Finset.univ

private lemma aug2Sum_diag2 {m : ℕ} (i : ℕ) (X : VSet m) :
    (∑ p : Pair m, diag2 i X p * aug2 p) = if i = 0 ∧ X.card = 1 then 1 else 0 := by
  simp only [diag2, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have ht : ∀ U ∈ X.powersetCard (i + 1),
      (∑ p : Pair m, single (cupASetIn X U, cupBSetIn X U) p * aug2 p) =
        aug1 (cupASetIn X U) * aug1 (cupBSetIn X U) := fun U _ => by
    simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, aug2]
  rw [Finset.sum_congr rfl ht]
  by_cases h : i = 0 ∧ X.card = 1
  · rcases h with ⟨rfl, hcard⟩; rw [if_pos ⟨rfl, hcard⟩]
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    have hpc : ({v} : VSet m).powersetCard 1 = {{v}} := by
      ext U; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨hsub, hc⟩ => Finset.eq_of_subset_of_card_le hsub (by simp [hc]), fun he => by subst he; simp⟩
    rw [hpc, Finset.sum_singleton,
      show cupASetIn ({v} : VSet m) {v} = {v} from by ext x; simp [cupASetIn]; exact Or.inl,
      show cupBSetIn ({v} : VSet m) {v} = {v} from by ext x; simp [cupBSetIn]; exact Or.inl]
    simp [aug1]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [Finset.mem_powersetCard] at hU
    by_cases hA : (cupASetIn X U).card = 1
    · have hUsubA : U ⊆ cupASetIn X U := fun x hx => Finset.mem_filter.mpr ⟨hU.1 hx, Or.inl hx⟩
      have hi0 : i = 0 := by have := Finset.card_le_card hUsubA; omega
      have hX1 : X.card ≠ 1 := fun h1 => h ⟨hi0, h1⟩
      have hXge2 : 2 ≤ X.card := by have := Finset.card_le_card hU.1; omega
      have hunion : cupASetIn X U ∪ cupBSetIn X U = X := by
        ext x; simp only [Finset.mem_union, cupASetIn, cupBSetIn, Finset.mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx; rcases Nat.mod_two_eq_zero_or_one (blockIdx U x) with hp | hp
          · exact Or.inl ⟨hx, Or.inr hp⟩
          · exact Or.inr ⟨hx, Or.inr hp⟩
      have hUsubB : U ⊆ cupBSetIn X U := fun x hx => Finset.mem_filter.mpr ⟨hU.1 hx, Or.inl hx⟩
      have hcardB : (cupBSetIn X U).card ≠ 1 := by
        intro hB1
        have hle := Finset.card_union_add_card_inter (cupASetIn X U) (cupBSetIn X U)
        have hinter : 1 ≤ (cupASetIn X U ∩ cupBSetIn X U).card := by
          have := Finset.card_le_card (Finset.subset_inter hUsubA hUsubB); omega
        rw [hunion, hA, hB1] at hle; omega
      rw [show aug1 (cupBSetIn X U) = 0 from by unfold aug1; exact if_neg hcardB, mul_zero]
    · rw [aug1, if_neg hA, zero_mul]

lemma aug4Sum_iterDiag (k a b m : ℕ) :
    aug4Sum (iterDiag k a b m) = if k = 0 ∧ a = 0 ∧ b = 0 ∧ m = 0 then 1 else 0 := by
  simp only [aug4Sum, iterDiag, iterDiagOn, liftC, Finset.sum_mul]; rw [Finset.sum_comm]
  have hP : ∀ p : Pair m, (∑ q : Quad m, diag2 k Finset.univ p * tensorC (diag2 a p.1) (diag2 b p.2) q * aug4 q) =
      diag2 k Finset.univ p * ((∑ x : Pair m, diag2 a p.1 x * aug2 x) *
        (∑ y : Pair m, diag2 b p.2 y * aug2 y)) := fun p => by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by
        simp only [tensorC, aug4, mul_assoc, mul_left_comm]
  rw [Finset.sum_congr rfl fun p _ => hP p]
  by_cases h0 : a = 0 ∧ b = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hsimp : ∀ p : Pair m,
        diag2 k Finset.univ p * ((∑ x : Pair m, diag2 0 p.1 x * aug2 x) *
          (∑ y : Pair m, diag2 0 p.2 y * aug2 y)) = diag2 k Finset.univ p * aug2 p := fun p => by
      rw [aug2Sum_diag2, aug2Sum_diag2]; simp only [true_and, aug2, aug1]
    rw [Finset.sum_congr rfl fun p _ => hsimp p, aug2Sum_diag2]
    simp only [Finset.card_univ, Fintype.card_fin]
    by_cases hkm : k = 0 ∧ m = 0
    · rcases hkm with ⟨rfl, rfl⟩; simp
    · rw [if_neg (by omega), if_neg (by tauto)]
  · rw [if_neg (by tauto)]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [aug2Sum_diag2, aug2Sum_diag2]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun h => h0 ⟨ha, h⟩
      simp [hb]
    · simp [ha]

lemma iterDiag_zero_zero_zero_zero :
    iterDiag 0 0 0 0 = single ((({0}, {0}), ({0}, {0})) : Quad 0) := by
  have hu : (Finset.univ : VSet 0) = {0} := by ext x; fin_cases x; simp
  simp only [iterDiag, iterDiagOn, hu, diag2_zero_singleton, liftC_single, tensorC_single]

private lemma bdry4_tensorC_diag2 {m : ℕ} (a b : ℕ) (p : Pair m) :
    bdry4 (tensorC (diag2 a p.1) (diag2 b p.2)) =
      liftC (fun q => tensorC (diag2 a q.1) (diag2 b q.2)) (bdry2 (single p)) +
        (match a with
          | 0 => 0
          | a' + 1 => tensorC (diag2 a' p.1) (diag2 b p.2) + tau1 (tensorC (diag2 a' p.1) (diag2 b p.2))) +
        (match b with
          | 0 => 0
          | b' + 1 => tensorC (diag2 a p.1) (diag2 b' p.2) + tau2 (tensorC (diag2 a p.1) (diag2 b' p.2))) := by
  have hA : bdry2 (diag2 a p.1) = liftC (diag2 a) (bdry1 p.1) +
      match a with | 0 => 0 | a' + 1 => diag2 a' p.1 + swap2 (diag2 a' p.1) := by
    cases a with
    | zero => rw [bdry2_diag2_zero, add_zero]
    | succ a' =>
      have h := bdry2_diag2_succ a' p.1
      funext x; have hx := congrFun h x; simp only [Pi.add_apply] at hx ⊢
      calc bdry2 (diag2 (a' + 1) p.1) x =
            (bdry2 (diag2 (a' + 1) p.1) x + liftC (diag2 (a' + 1)) (bdry1 p.1) x) +
              liftC (diag2 (a' + 1)) (bdry1 p.1) x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [hx, add_comm]
  have hB : bdry2 (diag2 b p.2) = liftC (diag2 b) (bdry1 p.2) +
      match b with | 0 => 0 | b' + 1 => diag2 b' p.2 + swap2 (diag2 b' p.2) := by
    cases b with
    | zero => rw [bdry2_diag2_zero, add_zero]
    | succ b' =>
      have h := bdry2_diag2_succ b' p.2
      funext x; have hx := congrFun h x; simp only [Pi.add_apply] at hx ⊢
      calc bdry2 (diag2 (b' + 1) p.2) x =
            (bdry2 (diag2 (b' + 1) p.2) x + liftC (diag2 (b' + 1)) (bdry1 p.2) x) +
              liftC (diag2 (b' + 1)) (bdry1 p.2) x := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = _ := by rw [hx, add_comm]
  rw [bdry4, bdryProd_tensorC,
    show liftC (fun q => bdry2 (single q)) (diag2 a p.1) = bdry2 (diag2 a p.1) from liftC_liftC_single _ _,
    show liftC (fun q => bdry2 (single q)) (diag2 b p.2) = bdry2 (diag2 b p.2) from liftC_liftC_single _ _,
    hA, hB, bdry2, bdryProd, liftC_single, liftC_add, liftC_tensorC, liftC_tensorC, liftC_single, liftC_single,
    tensorC_add_left, tensorC_add_right]
  have ht1 : ∀ c d : Chain (Pair m), tensorC (swap2 c) d = tau1 (tensorC c d) := fun _ _ => rfl
  have ht2 : ∀ c d : Chain (Pair m), tensorC c (swap2 d) = tau2 (tensorC c d) := fun _ _ => rfl
  cases a with
  | zero =>
    cases b with
    | zero => simp only [tensorC_zero_left, tensorC_zero_right, add_zero]
    | succ b' =>
      simp only [tensorC_zero_left, tensorC_add_right, ht2, add_zero, add_assoc]
  | succ a' =>
    cases b with
    | zero =>
      simp only [tensorC_zero_right, tensorC_add_left, ht1, add_zero]
      exact add_right_comm _ _ _
    | succ b' =>
      simp only [tensorC_add_left, tensorC_add_right, ht1, ht2]
      rw [← add_assoc, add_right_comm _ (tensorC (diag2 a' p.1) (diag2 (b' + 1) p.2) + _)]

private lemma liftC_fun_add {m : ℕ} (u v : Pair m → Chain (Quad m)) (c : Chain (Pair m)) :
    liftC (fun p => u p + v p) c = liftC u c + liftC v c := by
  funext q; simp only [liftC, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma bdry4_iterDiag_expand (k a b m : ℕ) :
    bdry4 (iterDiag k a b m) =
      liftC (fun p => tensorC (diag2 a p.1) (diag2 b p.2)) (bdry2 (diag2 k Finset.univ)) +
      (match a with | 0 => 0 | a' + 1 => iterDiag k a' b m + tau1 (iterDiag k a' b m)) +
      (match b with | 0 => 0 | b' + 1 => iterDiag k a b' m + tau2 (iterDiag k a b' m)) := by
  let F : Pair m → Chain (Quad m) := fun p => tensorC (diag2 a p.1) (diag2 b p.2)
  have hcomp : bdry4 (iterDiag k a b m) = liftC (fun p => bdry4 (F p)) (diag2 k Finset.univ) := by
    unfold iterDiag iterDiagOn bdry4 bdryProd; exact liftC_comp _ _ _
  have hlift_bdry2 : liftC (fun p => liftC F (bdry2 (single p))) (diag2 k Finset.univ) =
      liftC F (bdry2 (diag2 k Finset.univ)) := by
    rw [← liftC_comp]
    exact congrArg (liftC F) (by unfold bdry2 bdryProd; exact liftC_liftC_single _ _)
  rw [hcomp, liftC_congr (fun p => bdry4_tensorC_diag2 a b p), liftC_fun_add, liftC_fun_add, hlift_bdry2]
  congr 1
  · congr 1
    clear hcomp hlift_bdry2 F
    cases a with
    | zero => funext q; simp [liftC]
    | succ a' =>
      funext ⟨⟨A, B⟩, p₂⟩
      simp only [iterDiag, iterDiagOn, liftC, tau1, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · clear hcomp hlift_bdry2 F
    cases b with
    | zero => funext q; simp [liftC]
    | succ b' =>
      funext ⟨p₁, ⟨A, B⟩⟩
      simp only [iterDiag, iterDiagOn, liftC, tau2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma liftC_bdry2_add_push (k a b m : ℕ) :
    liftC (fun p => tensorC (diag2 a p.1) (diag2 b p.2)) (bdry2 (diag2 k Finset.univ)) +
      liftC (fun p => tensorC (diag2 a p.1) (diag2 b p.2)) (liftC (diag2 k) (bdry1 Finset.univ)) =
      match k with | 0 => 0 | k' + 1 => iterDiag k' a b m + swap4 (iterDiag k' b a m) := by
  rw [← liftC_add]
  cases k with
  | zero =>
    rw [bdry2_diag2_zero]
    have h0 : liftC (diag2 0) (bdry1 (Finset.univ : VSet m)) + liftC (diag2 0) (bdry1 Finset.univ) = 0 :=
      funext fun p => zmod2_add_self _
    rw [h0, liftC_zero]
  | succ k' =>
    rw [bdry2_diag2_succ, liftC_add]
    have hsw : liftC (fun p => tensorC (diag2 a p.1) (diag2 b p.2)) (swap2 (diag2 k' Finset.univ)) =
        swap4 (iterDiag k' b a m) := by
      funext ⟨p₁, p₂⟩
      simp only [iterDiag, iterDiagOn, swap4, swap2, liftC, tensorC]
      refine (Fintype.sum_equiv (Equiv.prodComm (VSet m) (VSet m)) _ _ fun ⟨A, B⟩ => ?_).symm
      simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, mul_comm (diag2 b A p₂)]
    rw [hsw]; rfl

/-- Fundamental `D_8`-equivariant boundary equation for `iterDiag k a b m`. -/
theorem bdry4_iterDiag (k a b m : ℕ) :
    bdry4 (iterDiag k a b m) + pushBdry (iterDiag k a b) m =
      (match k with | 0 => 0 | k' + 1 => iterDiag k' a b m + swap4 (iterDiag k' b a m)) +
      (match a with | 0 => 0 | a' + 1 => iterDiag k a' b m + tau1 (iterDiag k a' b m)) +
      (match b with | 0 => 0 | b' + 1 => iterDiag k a b' m + tau2 (iterDiag k a b' m)) := by
  have hpu1 : pushBdry (iterDiag k a b) m =
      liftC (fun X => iterDiagOn k a b X) (bdry1 (Finset.univ : VSet m)) := by
    have hfun : iterDiag k a b = fun d => iterDiagOn k a b (Finset.univ : VSet d) := rfl
    rw [hfun]
    exact pushBdry_of_on (F := fun {d} X => iterDiagOn k a b X) (fun f X => push4_iterDiagOn f k a b X) m
  have hpu2 : liftC (fun X => iterDiagOn k a b X) (bdry1 (Finset.univ : VSet m)) =
      liftC (fun p : Pair m => tensorC (diag2 a p.1) (diag2 b p.2)) (liftC (diag2 k) (bdry1 (Finset.univ : VSet m))) :=
    (liftC_congr
      (f₁ := fun X => iterDiagOn k a b X)
      (f₂ := fun X => liftC (fun p : Pair m => tensorC (diag2 a p.1) (diag2 b p.2)) (diag2 k X))
      (fun _ => rfl) _).trans
      (liftC_comp (fun p : Pair m => tensorC (diag2 a p.1) (diag2 b p.2)) (diag2 k) (bdry1 (Finset.univ : VSet m))).symm
  rw [bdry4_iterDiag_expand k a b m, hpu1, hpu2]
  have hK := liftC_bdry2_add_push k a b m
  funext q; have hKq := congrFun hK q; simp only [Pi.add_apply] at hKq ⊢
  rw [← hKq]; ac_rfl

/-! ## Mod-2 Pascal Binomial Coefficient Identities -/

/-- Mod-2 binomial coefficient `C(a + 1, j + 1) * C(b, j)` for the `1`-component of `Δ_j`. -/
def ademC0 (j a b : ℕ) : ZMod 2 := ((Nat.choose (a + 1) (j + 1) * Nat.choose b j : ℕ) : ZMod 2)

/-- Mod-2 binomial coefficient `C(a, j + 1) * C(b, j)` for the `τ₂`-component of `Δ_j`. -/
def ademC1 (j a b : ℕ) : ZMod 2 := ((Nat.choose a (j + 1) * Nat.choose b j : ℕ) : ZMod 2)

lemma ademC0_add_ademC1 (j a b : ℕ) :
    ademC0 j a b + ademC1 j a b = ((Nat.choose a j * Nat.choose b j : ℕ) : ZMod 2) := by
  simp only [ademC0, ademC1, Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.add_mul, Nat.cast_add]
  rw [add_assoc, zmod2_add_self, add_zero]

private lemma choose_succ_succ_zmod2 (a j : ℕ) :
    ((Nat.choose (a + 2) (j + 2) : ℕ) : ZMod 2) + ((Nat.choose a (j + 2) : ℕ) : ZMod 2) =
      ((Nat.choose a j : ℕ) : ZMod 2) := by
  have h1 : Nat.choose (a + 2) (j + 2) =
      Nat.choose a j + 2 * Nat.choose a (j + 1) + Nat.choose a (j + 2) := by
    have p1 := Nat.choose_succ_succ (a + 1) (j + 1)
    have p2 := Nat.choose_succ_succ a j
    have p3 := Nat.choose_succ_succ a (j + 1)
    simp only [Nat.succ_eq_add_one] at p1 p2 p3
    have hjj : j + 1 + 1 = j + 2 := rfl
    have haa : a + 1 + 1 = a + 2 := rfl
    rw [hjj, haa] at p1; rw [hjj] at p3; omega
  rw [h1]; push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, add_zero, add_assoc, zmod2_add_self, add_zero]

lemma ademC_step_tau1 (j' a b : ℕ) :
    ademC0 (j' + 1) (a + 1) b + ademC1 (j' + 1) a b =
      ((Nat.choose a j' * Nat.choose b (j' + 1) : ℕ) : ZMod 2) := by
  simp only [ademC0, ademC1, Nat.cast_mul, ← add_mul, choose_succ_succ_zmod2]

lemma ademC_step_tau2 (j' a b : ℕ) :
    (ademC0 (j' + 1) a b + ademC1 (j' + 1) a b) +
      (ademC0 (j' + 1) a (b + 1) + ademC1 (j' + 1) a (b + 1)) =
      ((Nat.choose a (j' + 1) * Nat.choose b j' : ℕ) : ZMod 2) := by
  rw [ademC0_add_ademC1, ademC0_add_ademC1]
  simp only [Nat.choose_succ_succ b j', Nat.succ_eq_add_one, Nat.mul_add, Nat.cast_add]
  rw [add_left_comm, zmod2_add_self, add_zero]

lemma ademC_step_one (j' a b : ℕ) :
    ademC0 (j' + 1) (a + 1) b + ademC0 (j' + 1) a b +
      (ademC0 (j' + 1) a (b + 1) + ademC1 (j' + 1) a (b + 1)) =
      ademC0 j' a b + ademC0 j' b a := by
  rw [ademC0_add_ademC1]
  have hL : ademC0 (j' + 1) (a + 1) b + ademC0 (j' + 1) a b =
      ((Nat.choose (a + 1) (j' + 1) * Nat.choose b (j' + 1) : ℕ) : ZMod 2) := by
    simp only [ademC0, Nat.choose_succ_succ (a + 1) (j' + 1), Nat.succ_eq_add_one, Nat.add_mul, Nat.cast_add]
    rw [add_assoc, zmod2_add_self, add_zero]
  rw [hL]
  simp only [ademC0, Nat.choose_succ_succ a j', Nat.choose_succ_succ b j', Nat.succ_eq_add_one,
    Nat.add_mul, Nat.mul_add, Nat.cast_add]
  set A := ((Nat.choose a j' * Nat.choose b j' : ℕ) : ZMod 2)
  set B := ((Nat.choose a (j' + 1) * Nat.choose b j' : ℕ) : ZMod 2)
  set C := ((Nat.choose a j' * Nat.choose b (j' + 1) : ℕ) : ZMod 2)
  set D := ((Nat.choose a (j' + 1) * Nat.choose b (j' + 1) : ℕ) : ZMod 2)
  rw [show ((Nat.choose b (j' + 1) * Nat.choose a j' : ℕ) : ZMod 2) = C by rw [Nat.mul_comm],
      show ((Nat.choose b j' * Nat.choose a j' : ℕ) : ZMod 2) = A by rw [Nat.mul_comm]]
  have hfin : ∀ x y z w : ZMod 2, (z + w) + (y + w) = (x + y) + (x + z) := by decide
  exact hfin A B C D

end SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
