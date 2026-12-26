/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAdemDiagonals

/-!
# `V_4`-Equivariant Higher Diagonals `ademL`, `ademR` and Contracting Homotopy `ademH`

This module constructs the higher `W(ℤ/2)` diagonal layers `phiLayer`, the two `V_4`-equivariant
4-fold diagonals `ademL r s m` and `ademR r s m := shuffle23 (ademL s r m)`, proves that both
satisfy the exact `V_4`-equivariant boundary equations `bdry4_ademL` and `bdry4_ademR`, and
constructs explicit `V_4`-equivariant chain homotopies `ademH r s m` between `ademL` and `ademR`
via `cone4_homotopy_eq`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SimplexChainHomotopy
open SymmetryPhysics.Topology.GeometricBordism.CartanDiagonals
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan

/-! ## Unified `Bool`-Parameterized Diagonal Layers `phiVec` and `phiLayer` -/

/-- Oriented iterated diagonal: `iterDiag k a b m` (`sw = false`) or `iterDiag k b a m` (`sw = true`). -/
def phiElem (sw : Bool) (k a b m : ℕ) : Chain (Quad m) :=
  if sw then iterDiag k b a m else iterDiag k a b m

/-- First-slot involution matching `phiElem sw`: `tau1` (`false`) or `tau2` (`true`). -/
def phiTauA (sw : Bool) {m : ℕ} (c : Chain (Quad m)) : Chain (Quad m) :=
  if sw then tau2 c else tau1 c

/-- Second-slot involution matching `phiElem sw`: `tau2` (`false`) or `tau1` (`true`). -/
def phiTauB (sw : Bool) {m : ℕ} (c : Chain (Quad m)) : Chain (Quad m) :=
  if sw then tau1 c else tau2 c

private lemma push4_add {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c₁ c₂ : Chain (Quad n)) :
    push4 f (c₁ + c₂) = push4 f c₁ + push4 f c₂ := liftC_add _ c₁ c₂
private lemma bdry4_zero {m : ℕ} : bdry4 (0 : Chain (Quad m)) = 0 := liftC_zero _
private lemma bdry4_add {m : ℕ} (c₁ c₂ : Chain (Quad m)) : bdry4 (c₁ + c₂) = bdry4 c₁ + bdry4 c₂ := bdryProd_add _ _ c₁ c₂
private lemma bdry4_smul {m : ℕ} (r : ZMod 2) (c : Chain (Quad m)) : bdry4 (r • c) = r • bdry4 c := liftC_smul _ r c
private lemma bdry4_sum {m : ℕ} {ι : Type} (s : Finset ι) (f : ι → Chain (Quad m)) :
    bdry4 (∑ i ∈ s, f i) = ∑ i ∈ s, bdry4 (f i) := bdryProd_sum _ _ s f
private lemma phiTauB_add (sw : Bool) {m : ℕ} (c₁ c₂ : Chain (Quad m)) : phiTauB sw (c₁ + c₂) = phiTauB sw c₁ + phiTauB sw c₂ := by cases sw <;> rfl
private lemma phiTauB_zero (sw : Bool) {m : ℕ} : phiTauB sw (0 : Chain (Quad m)) = 0 := by cases sw <;> rfl
private lemma phiTauB_phiTauA (sw : Bool) {m : ℕ} (c : Chain (Quad m)) : phiTauB sw (phiTauA sw c) = g1 c := by cases sw <;> rfl
private lemma phiTauB_phiTauB (sw : Bool) {m : ℕ} (c : Chain (Quad m)) : phiTauB sw (phiTauB sw c) = c := by cases sw <;> rfl
private lemma swap4_phiTauB (sw : Bool) {m : ℕ} (c : Chain (Quad m)) : swap4 (phiTauB sw c) = phiTauB (!sw) (swap4 c) := by cases sw <;> rfl
private lemma g1_phiTauB (sw : Bool) {m : ℕ} (c : Chain (Quad m)) : g1 (phiTauB sw c) = phiTauA sw c := by cases sw <;> rfl
private lemma bdry4_phiTauB (sw : Bool) {m : ℕ} (c : Chain (Quad m)) : bdry4 (phiTauB sw c) = phiTauB sw (bdry4 c) := by
  cases sw <;> [exact bdry4_tau2 c; exact bdry4_tau1 c]
private lemma pushBdry_phiTauB (sw : Bool) (F : ∀ m, Chain (Quad m)) (m : ℕ) :
    pushBdry (fun k => phiTauB sw (F k)) m = phiTauB sw (pushBdry F m) := by
  cases sw <;> [exact pushBdry_tau2 F m; exact pushBdry_tau1 F m]

private lemma bdry4_phiElem (sw : Bool) (k a b m : ℕ) :
    bdry4 (phiElem sw k a b m) + pushBdry (phiElem sw k a b) m =
      (match k with | 0 => 0 | k' + 1 => phiElem sw k' a b m + swap4 (phiElem (!sw) k' a b m)) +
      (match a with | 0 => 0 | a' + 1 => phiElem sw k a' b m + phiTauA sw (phiElem sw k a' b m)) +
      (match b with | 0 => 0 | b' + 1 => phiElem sw k a b' m + phiTauB sw (phiElem sw k a b' m)) := by
  cases sw
  · exact bdry4_iterDiag k a b m
  · have h := bdry4_iterDiag k b a m
    have hp : phiElem true k a b = iterDiag k b a := funext fun _ => rfl
    rw [hp]
    simp only [phiElem, phiTauA, phiTauB, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    rw [h]; exact add_right_comm _ _ _

/-- Oriented layer `j` of the higher `W(ℤ/2)` diagonal `Δ_j(e_r)` tensored with `f_k`. -/
def phiVec (sw : Bool) (j r k m : ℕ) : Chain (Quad m) :=
  ∑ a ∈ Finset.range (r + j + 1),
    let b := r + j - a
    ademC0 j a b • phiElem sw k a b m + ademC1 j a b • phiTauB sw (phiElem sw k a b m)

/-- Layer `j` of `ademL r s m`: `σ^j (f_k ⊗ S^j(Δ_j(e_r)))`. -/
def phiLayer (j r k m : ℕ) : Chain (Quad m) :=
  if j % 2 = 0 then phiVec false j r k m else swap4 (phiVec true j r k m)

/-- First `V_4`-equivariant 4-fold diagonal `ademL r s m`. -/
def ademL (r s m : ℕ) : Chain (Quad m) :=
  ∑ j ∈ Finset.range (s + 1), phiLayer j r (s - j) m

/-- Second `V_4`-equivariant 4-fold diagonal `ademR r s m := shuffle23 (ademL s r m)`. -/
def ademR (r s m : ℕ) : Chain (Quad m) := shuffle23 (ademL s r m)

lemma isNonempty4_phiVec (sw : Bool) (j r k m : ℕ) : IsNonempty4 (phiVec sw j r k m) := by
  refine isNonempty4_sum _ _ fun a _ => ?_
  have he : IsNonempty4 (phiElem sw k a (r + j - a) m) := by cases sw <;> exact isNonempty4_iterDiag _ _ _ _
  have ht : IsNonempty4 (phiTauB sw (phiElem sw k a (r + j - a) m)) := by
    cases sw <;> [exact isNonempty4_tau2 he; exact isNonempty4_tau1 he]
  exact isNonempty4_add (isNonempty4_smul _ he) (isNonempty4_smul _ ht)

lemma isNonempty4_ademL (r s m : ℕ) : IsNonempty4 (ademL r s m) :=
  isNonempty4_sum _ _ fun j _ => by
    unfold phiLayer; split_ifs
    · exact isNonempty4_phiVec false j r (s - j) m
    · exact isNonempty4_swap4 (isNonempty4_phiVec true j r (s - j) m)

lemma isNonempty4_ademR (r s m : ℕ) : IsNonempty4 (ademR r s m) :=
  isNonempty4_shuffle23 (isNonempty4_ademL s r m)

lemma aug4Sum_ademL (r s m : ℕ) (h : 0 < r + s + m) : aug4Sum (ademL r s m) = 0 := by
  rw [ademL, aug4Sum_sum]; refine Finset.sum_eq_zero fun j hj => ?_; rw [Finset.mem_range] at hj
  have hv : ∀ sw : Bool, aug4Sum (phiVec sw j r (s - j) m) = 0 := fun sw => by
    rw [phiVec, aug4Sum_sum]; refine Finset.sum_eq_zero fun a ha => ?_; rw [Finset.mem_range] at ha
    have hne : ¬ (s - j = 0 ∧ a = 0 ∧ r + j - a = 0 ∧ m = 0) := by omega
    have hne' : ¬ (s - j = 0 ∧ r + j - a = 0 ∧ a = 0 ∧ m = 0) := by omega
    cases sw <;>
      simp only [phiElem, phiTauB, Bool.false_eq_true, ↓reduceIte, aug4Sum_add, aug4Sum_smul,
        aug4Sum_tau1, aug4Sum_tau2, aug4Sum_iterDiag, if_neg hne, if_neg hne', mul_zero, add_zero]
  unfold phiLayer; split_ifs
  · exact hv false
  · rw [aug4Sum_swap4]; exact hv true

lemma aug4Sum_ademR (r s m : ℕ) (h : 0 < r + s + m) : aug4Sum (ademR r s m) = 0 := by
  rw [ademR, aug4Sum_shuffle23, aug4Sum_ademL s r m (by omega)]

lemma ademL_zero_zero_zero : ademL 0 0 0 = ademR 0 0 0 := by
  have hc0 : ademC0 0 0 0 = 1 := by decide
  have hc1 : ademC1 0 0 0 = 0 := by decide
  have hL : ademL 0 0 0 = single ((({0}, {0}), ({0}, {0})) : Quad 0) := by
    rw [ademL, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero,
      phiLayer, if_pos (by decide), phiVec, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.sub_zero]
    dsimp only; rw [Nat.add_zero, hc0, hc1, one_smul, zero_smul, add_zero]
    simp only [phiElem, Bool.false_eq_true, ↓reduceIte]
    exact iterDiag_zero_zero_zero_zero
  rw [ademR, hL]; funext ⟨⟨A, B⟩, ⟨C, D⟩⟩; simp only [shuffle23, single, Prod.mk.injEq]
  exact if_congr
    ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, h2, h4⟩, fun ⟨⟨h1, h3⟩, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
    rfl rfl

/-! ## Boundary Identity for `phiVec`, `phiLayer`, `ademL`, and `ademR` -/

private lemma sum_ab_bdry_shift (N m : ℕ)
    (F G : ℕ → ℕ → ℕ → Chain (Quad m)) :
    (∑ a ∈ Finset.range (N + 2),
      ((match a with | 0 => (0 : Chain (Quad m)) | a' + 1 => F a a' (N + 1 - a)) +
       (match N + 1 - a with | 0 => (0 : Chain (Quad m)) | b' + 1 => G a (N + 1 - a) b'))) =
    ∑ a ∈ Finset.range (N + 1), (F (a + 1) a (N - a) + G a (N - a + 1) (N - a)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_range_succ']; simp only [add_zero]
    exact Finset.sum_congr rfl fun a ha => by rw [Finset.mem_range] at ha; rw [show N + 1 - (a + 1) = N - a by omega]
  · rw [Finset.sum_range_succ]; simp only [Nat.sub_self, add_zero]
    exact Finset.sum_congr rfl fun a ha => by rw [Finset.mem_range] at ha; rw [show N + 1 - a = (N - a) + 1 by omega]

private lemma phiTerm_K (sw : Bool) (c0 c1 : ZMod 2) (k a b m : ℕ) :
    c0 • (match k with | 0 => (0 : Chain (Quad m)) | k' + 1 => phiElem sw k' a b m + swap4 (phiElem (!sw) k' a b m)) +
      c1 • phiTauB sw (match k with | 0 => (0 : Chain (Quad m)) | k' + 1 => phiElem sw k' a b m + swap4 (phiElem (!sw) k' a b m)) =
      match k with
      | 0 => 0
      | k' + 1 => (c0 • phiElem sw k' a b m + c1 • phiTauB sw (phiElem sw k' a b m)) +
          swap4 (c0 • phiElem (!sw) k' a b m + c1 • phiTauB (!sw) (phiElem (!sw) k' a b m)) := by
  cases k with
  | zero => rw [phiTauB_zero, smul_zero, smul_zero, add_zero]
  | succ k' =>
    dsimp only; rw [smul_add, phiTauB_add, smul_add, swap4_add, swap4_smul, swap4_smul, swap4_phiTauB, Bool.not_not]
    funext q; simp only [Pi.add_apply]; ac_rfl

private lemma phiTerm_A (sw : Bool) (c0 c1 : ZMod 2) (k a b m : ℕ) :
    c0 • (match a with | 0 => (0 : Chain (Quad m)) | a' + 1 => phiElem sw k a' b m + phiTauA sw (phiElem sw k a' b m)) +
      c1 • phiTauB sw (match a with | 0 => (0 : Chain (Quad m)) | a' + 1 => phiElem sw k a' b m + phiTauA sw (phiElem sw k a' b m)) =
      match a with
      | 0 => 0
      | a' + 1 => c0 • (phiElem sw k a' b m + phiTauA sw (phiElem sw k a' b m)) +
          c1 • (phiTauB sw (phiElem sw k a' b m) + g1 (phiElem sw k a' b m)) := by
  cases a with
  | zero => rw [phiTauB_zero, smul_zero, smul_zero, add_zero]
  | succ a' => dsimp only; rw [phiTauB_add, phiTauB_phiTauA]

private lemma phiTerm_B (sw : Bool) (c0 c1 : ZMod 2) (k a b m : ℕ) :
    c0 • (match b with | 0 => (0 : Chain (Quad m)) | b' + 1 => phiElem sw k a b' m + phiTauB sw (phiElem sw k a b' m)) +
      c1 • phiTauB sw (match b with | 0 => (0 : Chain (Quad m)) | b' + 1 => phiElem sw k a b' m + phiTauB sw (phiElem sw k a b' m)) =
      match b with
      | 0 => 0
      | b' + 1 => (c0 + c1) • (phiElem sw k a b' m + phiTauB sw (phiElem sw k a b' m)) := by
  cases b with
  | zero => rw [phiTauB_zero, smul_zero, smul_zero, add_zero]
  | succ b' => dsimp only; rw [phiTauB_add, phiTauB_phiTauB, add_comm (phiTauB sw _), ← add_smul]

private lemma bdry4_phiVec_term (sw : Bool) (c0 c1 : ZMod 2) (k a b m : ℕ) :
    bdry4 (c0 • phiElem sw k a b m + c1 • phiTauB sw (phiElem sw k a b m)) +
      pushBdry (fun d => c0 • phiElem sw k a b d + c1 • phiTauB sw (phiElem sw k a b d)) m =
    (match k with
      | 0 => 0
      | k' + 1 => (c0 • phiElem sw k' a b m + c1 • phiTauB sw (phiElem sw k' a b m)) +
          swap4 (c0 • phiElem (!sw) k' a b m + c1 • phiTauB (!sw) (phiElem (!sw) k' a b m))) +
    (match a with
      | 0 => 0
      | a' + 1 => c0 • (phiElem sw k a' b m + phiTauA sw (phiElem sw k a' b m)) +
          c1 • (phiTauB sw (phiElem sw k a' b m) + g1 (phiElem sw k a' b m))) +
    (match b with
      | 0 => 0
      | b' + 1 => (c0 + c1) • (phiElem sw k a b' m + phiTauB sw (phiElem sw k a b' m))) := by
  rw [bdry4_add, bdry4_smul, bdry4_smul, bdry4_phiTauB, pushBdry_add, pushBdry_smul, pushBdry_smul, pushBdry_phiTauB]
  have h1 : c0 • bdry4 (phiElem sw k a b m) + c1 • phiTauB sw (bdry4 (phiElem sw k a b m)) +
      (c0 • pushBdry (phiElem sw k a b) m + c1 • phiTauB sw (pushBdry (phiElem sw k a b) m)) =
      c0 • (bdry4 (phiElem sw k a b m) + pushBdry (phiElem sw k a b) m) +
      c1 • phiTauB sw (bdry4 (phiElem sw k a b m) + pushBdry (phiElem sw k a b) m) := by
    rw [smul_add, phiTauB_add, smul_add]; funext q; simp only [Pi.add_apply]; ac_rfl
  rw [h1, bdry4_phiElem sw k a b m, smul_add, smul_add, phiTauB_add, phiTauB_add, smul_add, smul_add,
    ← phiTerm_K sw c0 c1 k a b m, ← phiTerm_A sw c0 c1 k a b m, ← phiTerm_B sw c0 c1 k a b m]
  funext q; simp only [Pi.add_apply]; ac_rfl

private lemma bdry4_phiVec_zero (sw : Bool) (r k m : ℕ) :
    bdry4 (phiVec sw 0 r k m) + pushBdry (phiVec sw 0 r k) m =
      (match k with | 0 => 0 | k' + 1 => phiVec sw 0 r k' m + swap4 (phiVec (!sw) 0 r k' m)) +
      (match r with | 0 => 0 | r' + 1 => phiVec sw 0 r' k m + g1 (phiVec sw 0 r' k m)) := by
  conv_lhs => rw [phiVec, show phiVec sw 0 r k = fun d => ∑ a ∈ Finset.range (r + 0 + 1),
    (ademC0 0 a (r + 0 - a) • phiElem sw k a (r + 0 - a) d + ademC1 0 a (r + 0 - a) • phiTauB sw (phiElem sw k a (r + 0 - a) d)) from rfl]
  rw [bdry4_sum, pushBdry_sum, ← Finset.sum_add_distrib]
  dsimp only
  rw [Finset.sum_congr rfl fun a _ => bdry4_phiVec_term sw (ademC0 0 a (r + 0 - a)) (ademC1 0 a (r + 0 - a)) k a (r + 0 - a) m,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hKsum : (∑ a ∈ Finset.range (r + 0 + 1),
      match k with
      | 0 => (0 : Chain (Quad m))
      | k' + 1 =>
          (ademC0 0 a (r + 0 - a) • phiElem sw k' a (r + 0 - a) m +
            ademC1 0 a (r + 0 - a) • phiTauB sw (phiElem sw k' a (r + 0 - a) m)) +
          swap4 (ademC0 0 a (r + 0 - a) • phiElem (!sw) k' a (r + 0 - a) m +
            ademC1 0 a (r + 0 - a) • phiTauB (!sw) (phiElem (!sw) k' a (r + 0 - a) m))) =
      match k with | 0 => 0 | k' + 1 => phiVec sw 0 r k' m + swap4 (phiVec (!sw) 0 r k' m) := by
    cases k with | zero => simp | succ k' => rw [Finset.sum_add_distrib, ← swap4_sum]; rfl
  rw [hKsum, add_assoc]; congr 1
  cases r with
  | zero => simp
  | succ r' =>
    rw [← Finset.sum_add_distrib]; simp only [Nat.add_zero]
    rw [sum_ab_bdry_shift r' m
      (fun a a' b => ademC0 0 a b • (phiElem sw k a' b m + phiTauA sw (phiElem sw k a' b m)) +
        ademC1 0 a b • (phiTauB sw (phiElem sw k a' b m) + g1 (phiElem sw k a' b m)))
      (fun a b b' => (ademC0 0 a b + ademC1 0 a b) • (phiElem sw k a b' m + phiTauB sw (phiElem sw k a b' m)))]
    unfold phiVec; simp only [Nat.add_zero, g1_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc01 : ∀ b, ademC0 0 a b + ademC1 0 a b = 1 := fun b => by rw [ademC0_add_ademC1]; simp
    have hc1 : ademC1 0 (a + 1) (r' - a) = ademC0 0 a (r' - a) := rfl
    have hc0 : ademC0 0 (a + 1) (r' - a) = ademC1 0 a (r' - a) := by
      simp only [ademC0, ademC1, Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right, mul_one]
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [show (a + 1 + 1 : ℕ) = a + 2 by omega]; push_cast; rw [h2, add_zero]
    rw [hc01 (r' - a + 1), one_smul, hc0, hc1, g1_add, g1_smul, g1_smul, g1_phiTauB]
    have huv := hc01 (r' - a); funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set u := ademC0 0 a (r' - a); set v := ademC1 0 a (r' - a)
    set x := phiElem sw k a (r' - a) m q; set t1 := phiTauA sw (phiElem sw k a (r' - a) m) q
    set t2 := phiTauB sw (phiElem sw k a (r' - a) m) q; set g := g1 (phiElem sw k a (r' - a) m) q
    calc v * (x + t1) + u * (t2 + g) + (x + t2)
        = v * (x + t1) + u * (t2 + g) + (u + v) * x + (u + v) * t2 := by rw [huv, one_mul, one_mul]; ac_rfl
      _ = (u * x + v * t2) + (u * g + v * t1) + (v * x + v * x) + (u * t2 + u * t2) := by simp only [mul_add, add_mul]; ac_rfl
      _ = (u * x + v * t2) + (u * g + v * t1) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

private lemma bdry4_phiVec_succ (sw : Bool) (j' r k m : ℕ) :
    bdry4 (phiVec sw (j' + 1) r k m) + pushBdry (phiVec sw (j' + 1) r k) m =
      (match k with | 0 => 0 | k' + 1 => phiVec sw (j' + 1) r k' m + swap4 (phiVec (!sw) (j' + 1) r k' m)) +
      (match r with | 0 => 0 | r' + 1 => phiVec sw (j' + 1) r' k m + g1 (phiVec sw (j' + 1) r' k m)) +
      (phiVec sw j' r k m + phiVec (!sw) j' r k m) := by
  conv_lhs => rw [phiVec, show phiVec sw (j' + 1) r k = fun d => ∑ a ∈ Finset.range (r + (j' + 1) + 1),
    (ademC0 (j' + 1) a (r + (j' + 1) - a) • phiElem sw k a (r + (j' + 1) - a) d +
      ademC1 (j' + 1) a (r + (j' + 1) - a) • phiTauB sw (phiElem sw k a (r + (j' + 1) - a) d)) from rfl]
  rw [bdry4_sum, pushBdry_sum, ← Finset.sum_add_distrib]
  dsimp only
  rw [Finset.sum_congr rfl fun a _ =>
      bdry4_phiVec_term sw (ademC0 (j' + 1) a (r + (j' + 1) - a)) (ademC1 (j' + 1) a (r + (j' + 1) - a)) k a (r + (j' + 1) - a) m,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hKsum : (∑ a ∈ Finset.range (r + (j' + 1) + 1),
      match k with
      | 0 => (0 : Chain (Quad m))
      | k' + 1 =>
          (ademC0 (j' + 1) a (r + (j' + 1) - a) • phiElem sw k' a (r + (j' + 1) - a) m +
            ademC1 (j' + 1) a (r + (j' + 1) - a) • phiTauB sw (phiElem sw k' a (r + (j' + 1) - a) m)) +
          swap4 (ademC0 (j' + 1) a (r + (j' + 1) - a) • phiElem (!sw) k' a (r + (j' + 1) - a) m +
            ademC1 (j' + 1) a (r + (j' + 1) - a) • phiTauB (!sw) (phiElem (!sw) k' a (r + (j' + 1) - a) m))) =
      match k with | 0 => 0 | k' + 1 => phiVec sw (j' + 1) r k' m + swap4 (phiVec (!sw) (j' + 1) r k' m) := by
    cases k with | zero => simp | succ k' => rw [Finset.sum_add_distrib, ← swap4_sum]; rfl
  rw [hKsum, add_assoc]; conv_rhs => rw [add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]
  simp only [show r + (j' + 1) + 1 = (r + j') + 2 by omega,
    show ∀ a, r + (j' + 1) - a = (r + j') + 1 - a from fun _ => by omega]
  rw [sum_ab_bdry_shift (r + j') m
    (fun a a' b => ademC0 (j' + 1) a b • (phiElem sw k a' b m + phiTauA sw (phiElem sw k a' b m)) +
      ademC1 (j' + 1) a b • (phiTauB sw (phiElem sw k a' b m) + g1 (phiElem sw k a' b m)))
    (fun a b b' => (ademC0 (j' + 1) a b + ademC1 (j' + 1) a b) • (phiElem sw k a b' m + phiTauB sw (phiElem sw k a b' m)))]
  clear hKsum
  have hr_term : (match r with | 0 => (0 : Chain (Quad m)) | r' + 1 => phiVec sw (j' + 1) r' k m + g1 (phiVec sw (j' + 1) r' k m)) =
      ∑ a ∈ Finset.range (r + j' + 1),
        let b := r + j' - a
        (ademC0 (j' + 1) a b • phiElem sw k a b m + ademC1 (j' + 1) a b • phiTauB sw (phiElem sw k a b m)) +
        (ademC0 (j' + 1) a b • g1 (phiElem sw k a b m) + ademC1 (j' + 1) a b • phiTauA sw (phiElem sw k a b m)) := by
    cases r with
    | zero =>
      symm; refine Finset.sum_eq_zero fun a ha => ?_; rw [Finset.mem_range] at ha
      have h0 : ademC0 (j' + 1) a (j' - a) = 0 := by
        unfold ademC0; rw [Nat.choose_eq_zero_of_lt (by omega : j' - a < j' + 1)]; simp
      have h1 : ademC1 (j' + 1) a (j' - a) = 0 := by
        unfold ademC1; rw [Nat.choose_eq_zero_of_lt (by omega : a < j' + 2)]; simp
      simp [h0, h1]
    | succ r' =>
      dsimp only; rw [show r' + 1 + j' = r' + (j' + 1) by omega]; unfold phiVec; rw [g1_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [g1_add, g1_smul, g1_smul, g1_phiTauB]
  have hsw_reindex : phiVec (!sw) j' r k m =
      ∑ a ∈ Finset.range (r + j' + 1),
        let b := r + j' - a
        ademC0 j' b a • phiElem sw k a b m + ademC1 j' b a • phiTauA sw (phiElem sw k a b m) := by
    unfold phiVec
    refine Finset.sum_bij (fun a _ => r + j' - a)
      (fun a ha => Finset.mem_range.mpr (by rw [Finset.mem_range] at ha; omega))
      (fun a₁ ha₁ a₂ ha₂ h => by rw [Finset.mem_range] at ha₁ ha₂; omega)
      (fun a ha => ⟨r + j' - a, Finset.mem_range.mpr (by rw [Finset.mem_range] at ha; omega),
        by rw [Finset.mem_range] at ha; omega⟩)
      (fun a ha => by
        rw [Finset.mem_range] at ha
        have hsub : r + j' - (r + j' - a) = a := by omega
        have heq : phiElem (!sw) k a (r + j' - a) m = phiElem sw k (r + j' - a) a m := by cases sw <;> rfl
        have ht : phiTauB (!sw) (phiElem (!sw) k a (r + j' - a) m) =
            phiTauA sw (phiElem sw k (r + j' - a) a m) := by cases sw <;> rfl
        dsimp only; rw [ht, heq, hsub])
  rw [hr_term, hsw_reindex, phiVec, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  set b := r + j' - a
  have hc1eq : ademC1 (j' + 1) (a + 1) b = ademC0 (j' + 1) a b := rfl
  have h1 := ademC_step_one j' a b
  have hT1 : ademC0 (j' + 1) (a + 1) b + ademC1 (j' + 1) a b = ademC1 j' b a := by
    rw [ademC_step_tau1, ademC1, Nat.mul_comm]
  have hT2 : (ademC0 (j' + 1) a b + ademC1 (j' + 1) a b) +
      (ademC0 (j' + 1) a (b + 1) + ademC1 (j' + 1) a (b + 1)) = ademC1 j' a b := ademC_step_tau2 j' a b
  rw [hc1eq]; funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set p0 := ademC0 (j' + 1) a b; set p1 := ademC1 (j' + 1) a b; set p2 := ademC0 (j' + 1) (a + 1) b
  set p3 := ademC0 (j' + 1) a (b + 1) + ademC1 (j' + 1) a (b + 1)
  set q0 := ademC0 j' a b; set q1 := ademC1 j' a b; set r0 := ademC0 j' b a; set r1 := ademC1 j' b a
  set X := phiElem sw k a b m q; set T1 := phiTauA sw (phiElem sw k a b m) q
  set T2 := phiTauB sw (phiElem sw k a b m) q; set G := g1 (phiElem sw k a b m) q
  have hcX : p2 + p3 = p0 + q0 + r0 := by
    calc p2 + p3 = (p2 + p0 + p3) + p0 := by rw [add_right_comm p2 p0 p3, add_assoc, zmod2_add_self, add_zero]
      _ = p0 + q0 + r0 := by rw [h1]; ac_rfl
  have hcT1 : p2 = p1 + r1 := by rw [← hT1, add_left_comm, zmod2_add_self, add_zero]
  have hcT2 : p0 + p3 = p1 + q1 := by
    calc p0 + p3 = ((p0 + p1) + p3) + p1 := by rw [add_right_comm p0 p1 p3, add_assoc, zmod2_add_self, add_zero]
      _ = p1 + q1 := by rw [hT2, add_comm]
  calc p2 * (X + T1) + p0 * (T2 + G) + p3 * (X + T2)
      = (p2 + p3) * X + p2 * T1 + (p0 + p3) * T2 + p0 * G := by simp only [mul_add, add_mul]; ac_rfl
    _ = (p0 + q0 + r0) * X + (p1 + r1) * T1 + (p1 + q1) * T2 + p0 * G := by rw [hcX, hcT1, hcT2]
    _ = _ := by simp only [add_mul]; ac_rfl

private def phiOpp (j r k m : ℕ) : Chain (Quad m) :=
  if j % 2 = 0 then swap4 (phiVec true j r k m) else phiVec false j r k m

private lemma bdry4_phiLayer (j r k m : ℕ) :
    bdry4 (phiLayer j r k m) + pushBdry (phiLayer j r k) m =
      (match k with | 0 => 0 | k' + 1 => phiLayer j r k' m + phiOpp j r k' m) +
      (match r with | 0 => 0 | r' + 1 => phiLayer j r' k m + g1 (phiLayer j r' k m)) +
      (match j with | 0 => 0 | j' + 1 => phiOpp j' r k m + swap4 (phiLayer j' r k m)) := by
  cases j with
  | zero =>
    have hpf0 : phiLayer 0 r k = phiVec false 0 r k := funext fun d => by simp [phiLayer]
    rw [hpf0]; simp only [phiLayer, phiOpp, Nat.zero_mod, ↓reduceIte, add_zero]
    exact bdry4_phiVec_zero false r k m
  | succ j' =>
    by_cases hp : j' % 2 = 0
    · have hp1 : (j' + 1) % 2 ≠ 0 := by omega
      have hl : ∀ r' k' d, phiLayer (j' + 1) r' k' d = swap4 (phiVec true (j' + 1) r' k' d) := fun _ _ _ => by unfold phiLayer; rw [if_neg hp1]
      have hpf : phiLayer (j' + 1) r k = fun d => swap4 (phiVec true (j' + 1) r k d) := funext (hl r k)
      have hl' : phiLayer j' r k m = phiVec false j' r k m := by unfold phiLayer; rw [if_pos hp]
      have ho' : phiOpp j' r k m = swap4 (phiVec true j' r k m) := by simp only [phiOpp, hp, ↓reduceIte]
      have ho1 : ∀ k', phiOpp (j' + 1) r k' m = phiVec false (j' + 1) r k' m := fun _ => by simp only [phiOpp, hp1, ↓reduceIte]
      rw [hl, hpf, bdry4_swap4, pushBdry_swap4, ← swap4_add, bdry4_phiVec_succ true j' r k m,
        swap4_add, swap4_add, swap4_add, Bool.not_true]
      congr 1
      · congr 1
        · cases k with | zero => rfl | succ k' => dsimp only; rw [hl, ho1, swap4_add, swap4_swap4]
        · cases r with | zero => rfl | succ r' => dsimp only; rw [hl, swap4_add, swap4_g1]
      · dsimp only; rw [hl', ho']
    · have hp1 : (j' + 1) % 2 = 0 := by omega
      have hl : ∀ r' k' d, phiLayer (j' + 1) r' k' d = phiVec false (j' + 1) r' k' d := fun _ _ _ => by unfold phiLayer; rw [if_pos hp1]
      have hpf : phiLayer (j' + 1) r k = phiVec false (j' + 1) r k := funext (hl r k)
      have hl' : phiLayer j' r k m = swap4 (phiVec true j' r k m) := by unfold phiLayer; rw [if_neg hp]
      have ho' : phiOpp j' r k m = phiVec false j' r k m := by simp only [phiOpp, hp, ↓reduceIte]
      have ho1 : ∀ k', phiOpp (j' + 1) r k' m = swap4 (phiVec true (j' + 1) r k' m) := fun _ => by simp only [phiOpp, hp1, ↓reduceIte]
      rw [hpf]; simp only [hl, bdry4_phiVec_succ false j' r k m, hl', ho', ho1, swap4_swap4, Bool.not_false]

/-- Exact `V_4`-equivariant boundary equation for `ademL r s m`. -/
theorem bdry4_ademL (r s m : ℕ) :
    bdry4 (ademL r s m) + pushBdry (ademL r s) m =
      (match r with | 0 => 0 | r' + 1 => ademL r' s m + g1 (ademL r' s m)) +
      (match s with | 0 => 0 | s' + 1 => ademL r s' m + swap4 (ademL r s' m)) := by
  have hRsum : (∑ j ∈ Finset.range (s + 1),
      (match r with | 0 => (0 : Chain (Quad m)) | r' + 1 => phiLayer j r' (s - j) m + g1 (phiLayer j r' (s - j) m))) =
      (match r with | 0 => 0 | r' + 1 => ademL r' s m + g1 (ademL r' s m)) := by
    cases r with | zero => simp | succ r' => dsimp only; rw [Finset.sum_add_distrib, ← g1_sum]; rfl
  have hSsum : (∑ j ∈ Finset.range (s + 1),
        (match s - j with | 0 => (0 : Chain (Quad m)) | k' + 1 => phiLayer j r k' m + phiOpp j r k' m)) +
      (∑ j ∈ Finset.range (s + 1),
        (match j with | 0 => (0 : Chain (Quad m)) | j' + 1 => phiOpp j' r (s - j) m + swap4 (phiLayer j' r (s - j) m))) =
      (match s with | 0 => 0 | s' + 1 => ademL r s' m + swap4 (ademL r s' m)) := by
    clear hRsum; cases s with
    | zero => simp
    | succ s' =>
      let f1 (j : ℕ) : Chain (Quad m) := (match s' + 1 - j with | 0 => 0 | k' + 1 => phiLayer j r k' m + phiOpp j r k' m)
      let f2 (j : ℕ) : Chain (Quad m) := (match j with | 0 => 0 | j' + 1 => phiOpp j' r (s' + 1 - j) m + swap4 (phiLayer j' r (s' + 1 - j) m))
      change (∑ j ∈ Finset.range (s' + 2), f1 j) + (∑ j ∈ Finset.range (s' + 2), f2 j) =
        (∑ j ∈ Finset.range (s' + 1), phiLayer j r (s' - j) m) + swap4 (∑ j ∈ Finset.range (s' + 1), phiLayer j r (s' - j) m)
      rw [Finset.sum_range_succ f1, show f1 (s' + 1) = 0 from by simp [f1], add_zero,
        Finset.sum_range_succ' f2, show f2 0 = 0 from rfl, add_zero,
        ← Finset.sum_add_distrib, swap4_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_; rw [Finset.mem_range] at hj
      dsimp only [f1, f2]; rw [show s' + 1 - j = (s' - j) + 1 by omega, show s' + 1 - (j + 1) = s' - j by omega]
      funext q; simp only [Pi.add_apply]; rw [add_assoc, ← add_assoc (phiOpp j r (s' - j) m q), zmod2_add_self, zero_add]
  have hfun : ademL r s = fun d => ∑ j ∈ Finset.range (s + 1), phiLayer j r (s - j) d := rfl
  rw [hfun, bdry4_sum, pushBdry_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => bdry4_phiLayer j r (s - j) m, Finset.sum_add_distrib, Finset.sum_add_distrib, hRsum, ← hSsum]
  funext q; simp only [Pi.add_apply]; ac_rfl

/-- Exact `V_4`-equivariant boundary equation for `ademR r s m := shuffle23 (ademL s r m)`. -/
theorem bdry4_ademR (r s m : ℕ) :
    bdry4 (ademR r s m) + pushBdry (ademR r s) m =
      (match r with | 0 => 0 | r' + 1 => ademR r' s m + g1 (ademR r' s m)) +
      (match s with | 0 => 0 | s' + 1 => ademR r s' m + swap4 (ademR r s' m)) := by
  unfold ademR
  rw [bdry4_shuffle23, pushBdry_shuffle23, ← shuffle23_add, bdry4_ademL s r m, shuffle23_add, add_comm]
  congr 1
  · cases r with | zero => rfl | succ r' => rw [shuffle23_add, shuffle23_swap4]
  · cases s with | zero => rfl | succ s' => rw [shuffle23_add, shuffle23_g1]

/-! ## Explicit `V_4`-Equivariant Chain Homotopy `ademH` via `cone4` -/

private def ademHAux : ℕ → ℕ → ℕ → (m : ℕ) → Chain (Quad m)
  | 0, _, _, _ => 0
  | N + 1, r, s, m =>
      cone4 (ademL r s m + ademR r s m +
        (match r with | 0 => 0 | r' + 1 => ademHAux N r' s m + g1 (ademHAux N r' s m)) +
        (match s with | 0 => 0 | s' + 1 => ademHAux N r s' m + swap4 (ademHAux N r s' m)) +
        (match m with | 0 => 0 | m' + 1 => ∑ k : Fin (m' + 2), push4 k.succAboveOrderEmb (ademHAux N r s m')))

/-- Explicit `V_4`-equivariant chain homotopies `ademH r s m` between `ademL` and `ademR`. -/
def ademH (r s m : ℕ) : Chain (Quad m) := ademHAux (r + s + m) r s m

private def ademLR (r s m : ℕ) : Chain (Quad m) := ademL r s m + ademR r s m
private def ademDR (r s m : ℕ) : Chain (Quad m) :=
  match r with | 0 => 0 | r' + 1 => ademH r' s m + g1 (ademH r' s m)
private def ademDS (r s m : ℕ) : Chain (Quad m) :=
  match s with | 0 => 0 | s' + 1 => ademH r s' m + swap4 (ademH r s' m)
private def ademCross (r s m : ℕ) : Chain (Quad m) :=
  match r, s with
  | r' + 1, s' + 1 => (ademH r' s' m + g1 (ademH r' s' m)) + swap4 (ademH r' s' m + g1 (ademH r' s' m))
  | _, _ => 0
private def ademPR (r s m : ℕ) : Chain (Quad m) :=
  match r with | 0 => 0 | r' + 1 => pushBdry (ademH r' s) m + g1 (pushBdry (ademH r' s) m)
private def ademPS (r s m : ℕ) : Chain (Quad m) :=
  match s with | 0 => 0 | s' + 1 => pushBdry (ademH r s') m + swap4 (pushBdry (ademH r s') m)

private def ademDLR (r s m : ℕ) : Chain (Quad m) :=
  match r with | 0 => 0 | r' + 1 => ademLR r' s m + g1 (ademLR r' s m)
private def ademDLS (r s m : ℕ) : Chain (Quad m) :=
  match s with | 0 => 0 | s' + 1 => ademLR r s' m + swap4 (ademLR r s' m)

private lemma ademH_eq_cone4 (r s m : ℕ) (h : 0 < r + s + m) :
    ademH r s m = cone4 (ademLR r s m + ademDR r s m + ademDS r s m + pushBdry (ademH r s) m) := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r + s + m ≠ 0)
  conv_lhs => unfold ademH; rw [hN]; unfold ademHAux
  congr 1; congr 1
  · congr 1
    · congr 1
      cases r with | zero => rfl | succ r' => dsimp only [ademDR, ademH]; rw [show N = r' + s + m by omega]
    · cases s with | zero => rfl | succ s' => dsimp only [ademDS, ademH]; rw [show N = r + s' + m by omega]
  · cases m with | zero => rfl | succ m' => dsimp only [pushBdry, ademH]; rw [show N = r + s + m' by omega]

private lemma inv_cancel_g1 {m : ℕ} (c : Chain (Quad m)) : (c + g1 c) + g1 (c + g1 c) = 0 := by
  rw [g1_add, g1_g1]; funext q; simp only [Pi.add_apply, Pi.zero_apply]
  rw [add_comm (g1 c q), zmod2_add_self]

private lemma inv_cancel_swap4 {m : ℕ} (c : Chain (Quad m)) : (c + swap4 c) + swap4 (c + swap4 c) = 0 := by
  rw [swap4_add, swap4_swap4]; funext q; simp only [Pi.add_apply, Pi.zero_apply]
  rw [add_comm (swap4 c q), zmod2_add_self]

/-- Acyclic-models contracting homotopy identity for `ademH r s m`. -/
theorem ademH_props (r s m : ℕ) :
    IsNonempty4 (ademH r s m) ∧ aug4Sum (ademH r s m) = 0 ∧
      bdry4 (ademH r s m) + pushBdry (ademH r s) m =
        ademL r s m + ademR r s m +
        (match r with | 0 => 0 | r' + 1 => ademH r' s m + g1 (ademH r' s m)) +
        (match s with | 0 => 0 | s' + 1 => ademH r s' m + swap4 (ademH r s' m)) := by
  induction hN : r + s + m using Nat.strong_induction_on generalizing r s m with
  | _ N ihN =>
    by_cases h0 : N = 0
    · have ⟨hr, hs, hm⟩ : r = 0 ∧ s = 0 ∧ m = 0 := by omega
      subst hr; subst hs; subst hm
      refine ⟨isNonempty4_zero, by simp [ademH, ademHAux, aug4Sum], ?_⟩
      change bdry4 (0 : Chain (Quad 0)) + 0 = ademL 0 0 0 + ademR 0 0 0 + 0 + 0
      rw [bdry4_zero, add_zero, add_zero, add_zero, ademL_zero_zero_zero]
      funext q; exact (zmod2_add_self _).symm
    · have hpos : 0 < r + s + m := by omega
      let D : Chain (Quad m) := ademLR r s m + ademDR r s m + ademDS r s m + pushBdry (ademH r s) m
      have hH : ademH r s m = cone4 D := ademH_eq_cone4 r s m hpos
      have hneR : IsNonempty4 (ademDR r s m) := by
        cases r with | zero => exact isNonempty4_zero | succ r' => exact isNonempty4_add (ihN (r' + s + m) (by omega) r' s m rfl).1 (isNonempty4_g1 (ihN (r' + s + m) (by omega) r' s m rfl).1)
      have hneS : IsNonempty4 (ademDS r s m) := by
        cases s with | zero => exact isNonempty4_zero | succ s' => exact isNonempty4_add (ihN (r + s' + m) (by omega) r s' m rfl).1 (isNonempty4_swap4 (ihN (r + s' + m) (by omega) r s' m rfl).1)
      have hneP : IsNonempty4 (pushBdry (ademH r s) m) := by
        cases m with | zero => exact isNonempty4_zero | succ m' => exact isNonempty4_sum _ _ fun k _ => isNonempty4_push4 _ (ihN (r + s + m') (by omega) r s m' rfl).1
      have hneD : IsNonempty4 D :=
        isNonempty4_add (isNonempty4_add (isNonempty4_add (isNonempty4_add (isNonempty4_ademL r s m) (isNonempty4_ademR r s m)) hneR) hneS) hneP
      have haugR : aug4Sum (ademDR r s m) = 0 := by
        cases r with | zero => simp [ademDR, aug4Sum] | succ r' => rw [ademDR, aug4Sum_add, aug4Sum_g1, zmod2_add_self]
      have haugS : aug4Sum (ademDS r s m) = 0 := by
        cases s with | zero => simp [ademDS, aug4Sum] | succ s' => rw [ademDS, aug4Sum_add, aug4Sum_swap4, zmod2_add_self]
      have haugP : aug4Sum (pushBdry (ademH r s) m) = 0 := by
        cases m with | zero => simp [pushBdry, aug4Sum] | succ m' =>
          rw [pushBdry, aug4Sum_sum]; exact Finset.sum_eq_zero fun k _ => by rw [aug4Sum_push4, (ihN (r + s + m') (by omega) r s m' rfl).2.1]
      have haugD : aug4Sum D = 0 := by
        simp only [D, ademLR, aug4Sum_add, aug4Sum_ademL r s m hpos, aug4Sum_ademR r s m hpos, haugR, haugS, haugP, add_zero]
      have hsub : ∀ {d : ℕ} {a b c : Chain (Quad d)}, a + b = c → a = c + b := fun h => by
        rw [← h]; funext q; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
      have hbdR : bdry4 (ademDR r s m) = ademDLR r s m + ademCross r s m + ademPR r s m := by
        cases r with
        | zero => simp only [ademDR, ademDLR, ademCross, ademPR, bdry4_zero, add_zero]
        | succ r' =>
          have ih := hsub (ihN (r' + s + m) (by omega) r' s m rfl).2.2
          rw [ademDR, bdry4_add, bdry4_g1, ih]
          have hkillR : ademDR r' s m + g1 (ademDR r' s m) = 0 := by cases r' with | zero => rfl | succ r'' => exact inv_cancel_g1 _
          have hcrossR : ademDS r' s m + g1 (ademDS r' s m) = ademCross (r' + 1) s m := by
            cases s with | zero => rfl | succ s' => simp only [ademDS, ademCross, g1_add, swap4_add, swap4_g1]; funext q; simp only [Pi.add_apply]; ac_rfl
          simp only [g1_add]; funext q; have hk := congrFun hkillR q; have hc := congrFun hcrossR q
          simp only [Pi.add_apply, Pi.zero_apply, ademDLR, ademLR, ademDR, ademDS, ademPR, g1_add] at hk hc ⊢
          calc _ = ((ademL r' s m q + ademR r' s m q) + (g1 (ademL r' s m) q + g1 (ademR r' s m) q)) +
                ((match r' with | 0 => (0 : Chain (Quad m)) | r'' + 1 => ademH r'' s m + g1 (ademH r'' s m)) q +
                  g1 (match r' with | 0 => (0 : Chain (Quad m)) | r'' + 1 => ademH r'' s m + g1 (ademH r'' s m)) q) +
                ((match s with | 0 => (0 : Chain (Quad m)) | s' + 1 => ademH r' s' m + swap4 (ademH r' s' m)) q +
                  g1 (match s with | 0 => (0 : Chain (Quad m)) | s' + 1 => ademH r' s' m + swap4 (ademH r' s' m)) q) +
                (pushBdry (ademH r' s) m q + g1 (pushBdry (ademH r' s) m) q) := by ac_rfl
            _ = _ := by rw [hk, hc, add_zero]
      have hbdS : bdry4 (ademDS r s m) = ademDLS r s m + ademCross r s m + ademPS r s m := by
        cases s with
        | zero => simp only [ademDS, ademDLS, ademCross, ademPS, bdry4_zero, add_zero]
        | succ s' =>
          have ih := hsub (ihN (r + s' + m) (by omega) r s' m rfl).2.2
          rw [ademDS, bdry4_add, bdry4_swap4, ih]
          have hkillS : ademDS r s' m + swap4 (ademDS r s' m) = 0 := by cases s' with | zero => rfl | succ s'' => exact inv_cancel_swap4 _
          have hcrossS : ademDR r s' m + swap4 (ademDR r s' m) = ademCross r (s' + 1) m := by cases r with | zero => rfl | succ r' => rfl
          simp only [swap4_add]; funext q; have hk := congrFun hkillS q; have hc := congrFun hcrossS q
          simp only [Pi.add_apply, Pi.zero_apply, ademDLS, ademLR, ademDR, ademDS, ademPS, swap4_add] at hk hc ⊢
          calc _ = ((ademL r s' m q + ademR r s' m q) + (swap4 (ademL r s' m) q + swap4 (ademR r s' m) q)) +
                ((match r with | 0 => (0 : Chain (Quad m)) | r' + 1 => ademH r' s' m + g1 (ademH r' s' m)) q +
                  swap4 (match r with | 0 => (0 : Chain (Quad m)) | r' + 1 => ademH r' s' m + g1 (ademH r' s' m)) q) +
                ((match s' with | 0 => (0 : Chain (Quad m)) | s'' + 1 => ademH r s'' m + swap4 (ademH r s'' m)) q +
                  swap4 (match s' with | 0 => (0 : Chain (Quad m)) | s'' + 1 => ademH r s'' m + swap4 (ademH r s'' m)) q) +
                (pushBdry (ademH r s') m q + swap4 (pushBdry (ademH r s') m) q) := by ac_rfl
            _ = _ := by rw [hk, hc, add_zero]
      have hbdP : bdry4 (pushBdry (ademH r s) m) = pushBdry (ademLR r s) m + ademPR r s m + ademPS r s m := by
        cases m with
        | zero =>
          rw [pushBdry, bdry4_zero]; cases r <;> cases s <;>
            (funext q; simp only [ademPR, ademPS, pushBdry, Pi.add_apply, Pi.zero_apply, g1, swap4, add_zero])
        | succ m' =>
          have ih := hsub (ihN (r + s + m') (by omega) r s m' rfl).2.2
          rw [bdry4_pushBdry]
          have hstep : pushBdry (fun k => bdry4 (ademH r s k)) (m' + 1) =
              pushBdry (ademLR r s) (m' + 1) + ademPR r s (m' + 1) + ademPS r s (m' + 1) + pushBdry (pushBdry (ademH r s)) (m' + 1) := by
            have hpR : ademPR r s (m' + 1) = pushBdry (ademDR r s) (m' + 1) := by
              cases r with
              | zero => simp [ademPR, ademDR, pushBdry, push4]
              | succ r' => rw [show ademDR (r' + 1) s = fun d => ademH r' s d + g1 (ademH r' s d) from rfl, pushBdry_add, pushBdry_g1]; rfl
            have hpS : ademPS r s (m' + 1) = pushBdry (ademDS r s) (m' + 1) := by
              cases s with
              | zero => simp [ademPS, ademDS, pushBdry, push4]
              | succ s' => rw [show ademDS r (s' + 1) = fun d => ademH r s' d + swap4 (ademH r s' d) from rfl, pushBdry_add, pushBdry_swap4]; rfl
            rw [hpR, hpS]; simp only [pushBdry, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [ih, push4_add, push4_add, push4_add, push4_add]; congr 1; congr 1; congr 1
            rw [← push4_add]; exact congrArg (push4 _) rfl
          rw [hstep, pushBdry_pushBdry, add_zero]
      have hbdLR : bdry4 (ademLR r s m) + pushBdry (ademLR r s) m = ademDLR r s m + ademDLS r s m := by
        rw [show ademLR r s = fun d => ademL r s d + ademR r s d from rfl, pushBdry_add]
        simp only [ademLR, ademDLR, ademDLS, bdry4_add]
        have hL := bdry4_ademL r s m; have hR := bdry4_ademR r s m
        funext q; have hLq := congrFun hL q; have hRq := congrFun hR q
        simp only [Pi.add_apply] at hLq hRq ⊢
        calc bdry4 (ademL r s m) q + bdry4 (ademR r s m) q + (pushBdry (ademL r s) m q + pushBdry (ademR r s) m q)
            = (bdry4 (ademL r s m) q + pushBdry (ademL r s) m q) + (bdry4 (ademR r s m) q + pushBdry (ademR r s) m q) := by ac_rfl
          _ = _ := by
              rw [hLq, hRq]; cases r <;> cases s <;>
                simp only [g1_add, swap4_add, Pi.add_apply, Pi.zero_apply, zero_add, add_zero] <;> ac_rfl
      have hbdD : bdry4 D = 0 := by
        change bdry4 (ademLR r s m + ademDR r s m + ademDS r s m + pushBdry (ademH r s) m) = 0
        rw [bdry4_add, bdry4_add, bdry4_add, hbdR, hbdS, hbdP]
        funext q; have hLRq := congrFun hbdLR q; simp only [Pi.add_apply, Pi.zero_apply] at hLRq ⊢
        calc _ = (bdry4 (ademLR r s m) q + pushBdry (ademLR r s) m q) + (ademDLR r s m q + ademDLS r s m q) +
              (ademCross r s m q + ademCross r s m q) + (ademPR r s m q + ademPR r s m q) +
              (ademPS r s m q + ademPS r s m q) := by ac_rfl
          _ = 0 := by rw [hLRq]; simp only [zmod2_add_self, add_zero]
      refine ⟨hH ▸ isNonempty4_cone4 D hneD, hH ▸ aug4Sum_cone4 D, ?_⟩
      have hhom := cone4_homotopy_eq D hneD haugD
      rw [hbdD, show cone4 (0 : Chain (Quad m)) = 0 from liftC_zero _, add_zero] at hhom
      rw [hH, hhom]; funext q; simp only [D, ademLR, ademDR, ademDS, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

end SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
