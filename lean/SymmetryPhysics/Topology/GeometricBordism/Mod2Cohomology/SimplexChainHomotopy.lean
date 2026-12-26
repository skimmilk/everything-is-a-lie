/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodSquares

/-!
# Finite Mod-2 Simplex Chains, Cone Homotopies, and Chain-Level Steenrod Diagonals

This module provides the acyclic-models chain infrastructure over `ZMod 2` used to prove
the Cartan formula for simplicial Steenrod squares:
1. Mod-2 chains on finite types (`Chain α := α → ZMod 2`), linear extension `liftC`,
   tensor product `tensorC`, product boundary `bdryProd`, and product cone homotopy `coneProd`.
2. Simplex subset chains (`VSet m`, `Pair m`, `Quad m`), the cone contracting homotopies
   `cone1`, `cone2`, `cone4`, and `cone4_homotopy_eq`.
3. The chain-level Steenrod diagonal `diag2 i X` on vertex subsets `X ⊆ Fin (m + 1)` and
   its equivariant boundary identities `bdry2_diag2_zero` and `bdry2_diag2_succ`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SimplexChainHomotopy

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI

/-! ## Finite Mod-2 Chains, Tensor Products, and Cone Homotopies -/

/-- Mod-2 chains supported on a finite basis `α`. -/
abbrev Chain (α : Type) := α → ZMod 2

/-- Basis chain supported at `a : α`. -/
def single {α : Type} [DecidableEq α] (a : α) : Chain α := fun x => if x = a then 1 else 0
/-- Linear extension of a map on basis elements `f : α → Chain β` to `Chain α → Chain β`. -/
def liftC {α β : Type} [Fintype α] (f : α → Chain β) (c : Chain α) : Chain β := fun b => ∑ a : α, c a * f a b
/-- Tensor product of mod-2 chains. -/
def tensorC {α β : Type} (c : Chain α) (d : Chain β) : Chain (α × β) := fun p => c p.1 * d p.2

@[simp] lemma liftC_zero {α β : Type} [Fintype α] (f : α → Chain β) : liftC f 0 = 0 := by
  funext b; simp [liftC]
lemma liftC_add {α β : Type} [Fintype α] (f : α → Chain β) (c₁ c₂ : Chain α) :
    liftC f (c₁ + c₂) = liftC f c₁ + liftC f c₂ := by
  funext b; simp only [liftC, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma liftC_smul {α β : Type} [Fintype α] (f : α → Chain β) (r : ZMod 2) (c : Chain α) :
    liftC f (r • c) = r • liftC f c := by
  funext b; simp only [liftC, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
@[simp] lemma liftC_single {α β : Type} [Fintype α] [DecidableEq α] (f : α → Chain β) (a : α) :
    liftC f (single a) = f a := by
  funext b; simp only [liftC, single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
lemma liftC_sum {α β γ : Type} [Fintype α] (f : α → Chain β) (s : Finset γ) (g : γ → Chain α) :
    liftC f (∑ i ∈ s, g i) = ∑ i ∈ s, liftC f (g i) := by
  funext b; simp only [liftC, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
lemma liftC_comp {α β γ : Type} [Fintype α] [Fintype β] (g : β → Chain γ) (f : α → Chain β) (c : Chain α) :
    liftC g (liftC f c) = liftC (fun a => liftC g (f a)) c := by
  funext z; simp only [liftC, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
lemma liftC_congr {α β : Type} [Fintype α] {f₁ f₂ : α → Chain β} (h : ∀ a, f₁ a = f₂ a) (c : Chain α) :
    liftC f₁ c = liftC f₂ c := by funext b; exact Finset.sum_congr rfl fun a _ => by rw [h a]
lemma liftC_liftC_single {α β : Type} [Fintype α] [DecidableEq α] (f : α → Chain β) (c : Chain α) :
    liftC (fun a => liftC f (single a)) c = liftC f c := liftC_congr (liftC_single f) c

lemma tensorC_add_left {α β : Type} (c₁ c₂ : Chain α) (d : Chain β) :
    tensorC (c₁ + c₂) d = tensorC c₁ d + tensorC c₂ d := funext fun _ => add_mul _ _ _
lemma tensorC_add_right {α β : Type} (c : Chain α) (d₁ d₂ : Chain β) :
    tensorC c (d₁ + d₂) = tensorC c d₁ + tensorC c d₂ := funext fun _ => mul_add _ _ _
lemma tensorC_zero_left {α β : Type} (d : Chain β) : tensorC (0 : Chain α) d = 0 := funext fun _ => zero_mul _
lemma tensorC_zero_right {α β : Type} (c : Chain α) : tensorC c (0 : Chain β) = 0 := funext fun _ => mul_zero _
lemma tensorC_smul_left {α β : Type} (r : ZMod 2) (c : Chain α) (d : Chain β) :
    tensorC (r • c) d = r • tensorC c d := funext fun _ => mul_assoc _ _ _
lemma tensorC_smul_right {α β : Type} (r : ZMod 2) (c : Chain α) (d : Chain β) :
    tensorC c (r • d) = r • tensorC c d := funext fun _ => mul_left_comm _ _ _
lemma tensorC_single {α β : Type} [DecidableEq α] [DecidableEq β] (a : α) (b : β) :
    tensorC (single a) (single b) = single (a, b) := by
  funext ⟨x, y⟩; simp only [tensorC, single, Prod.mk.injEq]
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]

lemma liftC_tensorC {α β γ δ : Type} [Fintype α] [Fintype β]
    (f : α → Chain γ) (g : β → Chain δ) (c : Chain α) (d : Chain β) :
    liftC (fun p : α × β => tensorC (f p.1) (g p.2)) (tensorC c d) =
      tensorC (liftC f c) (liftC g d) := by
  funext ⟨x, y⟩
  simp only [liftC, tensorC, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_assoc, mul_left_comm]

/-- Product boundary operator on `Chain (α × β)`. -/
def bdryProd {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (dA : α → Chain α) (dB : β → Chain β) : Chain (α × β) → Chain (α × β) :=
  liftC fun p => tensorC (dA p.1) (single p.2) + tensorC (single p.1) (dB p.2)

lemma bdryProd_add {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (dA : α → Chain α) (dB : β → Chain β) (c₁ c₂ : Chain (α × β)) :
    bdryProd dA dB (c₁ + c₂) = bdryProd dA dB c₁ + bdryProd dA dB c₂ := liftC_add _ c₁ c₂
lemma bdryProd_sum {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (dA : α → Chain α) (dB : β → Chain β) (s : Finset γ) (g : γ → Chain (α × β)) :
    bdryProd dA dB (∑ i ∈ s, g i) = ∑ i ∈ s, bdryProd dA dB (g i) := liftC_sum _ s g

lemma bdryProd_tensorC {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (dA : α → Chain α) (dB : β → Chain β) (c : Chain α) (d : Chain β) :
    bdryProd dA dB (tensorC c d) = tensorC (liftC dA c) d + tensorC c (liftC dB d) := by
  funext ⟨x, y⟩
  simp only [bdryProd, liftC, tensorC, Pi.add_apply, mul_add, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      simp only [single, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, mul_comm (d y)]
  · rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      simp only [single, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]

lemma bdryProd_bdryProd {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (dA : α → Chain α) (dB : β → Chain β)
    (hA : ∀ a, liftC dA (dA a) = 0) (hB : ∀ b, liftC dB (dB b) = 0) (c : Chain (α × β)) :
    bdryProd dA dB (bdryProd dA dB c) = 0 := by
  have h1 : ∀ p : α × β, bdryProd dA dB (bdryProd dA dB (single p)) = 0 := fun ⟨a, b⟩ => by
    simp only [bdryProd, liftC_single, liftC_add]
    change bdryProd dA dB (tensorC (dA a) (single b)) + bdryProd dA dB (tensorC (single a) (dB b)) = 0
    rw [bdryProd_tensorC, bdryProd_tensorC, hA, hB, liftC_single, liftC_single,
      tensorC_zero_left, tensorC_zero_right, zero_add, add_zero]; funext q; exact zmod2_add_self _
  rw [bdryProd, liftC_comp, liftC_congr (fun p : α × β => by simpa only [bdryProd, liftC_single] using h1 p)]
  funext q; simp [liftC]

/-- Product cone contracting homotopy on `Chain (α × β)`. -/
def coneProd {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (sA : α → Chain α) (εA : α → ZMod 2) (zA : α) (sB : β → Chain β) :
    Chain (α × β) → Chain (α × β) :=
  liftC fun p => tensorC (sA p.1) (single p.2) + εA p.1 • tensorC (single zA) (sB p.2)

lemma coneProd_tensorC {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (sA : α → Chain α) (εA : α → ZMod 2) (zA : α) (sB : β → Chain β) (c : Chain α) (d : Chain β) :
    coneProd sA εA zA sB (tensorC c d) =
      tensorC (liftC sA c) d + (∑ a : α, c a * εA a) • tensorC (single zA) (liftC sB d) := by
  funext ⟨x, y⟩
  simp only [coneProd, liftC, tensorC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      simp only [single, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc, mul_comm (d y)]
  · simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by simp only [mul_assoc, mul_left_comm]

lemma coneProd_homotopy {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (dA : α → Chain α) (dB : β → Chain β) (sA : α → Chain α) (sB : β → Chain β)
    (εA : α → ZMod 2) (εB : β → ZMod 2) (zA : α) (zB : β) (PA : α → Prop) (PB : β → Prop)
    (hzA : dA zA = 0) (hεA : ∀ a, (∑ x : α, dA a x * εA x) = 0)
    (hA : ∀ a, PA a → liftC dA (sA a) + liftC sA (dA a) = single a + εA a • single zA)
    (hB : ∀ b, PB b → liftC dB (sB b) + liftC sB (dB b) = single b + εB b • single zB)
    (a : α) (b : β) (ha : PA a) (hb : PB b) :
    bdryProd dA dB (coneProd sA εA zA sB (single (a, b))) +
      coneProd sA εA zA sB (bdryProd dA dB (single (a, b))) =
    single (a, b) + (εA a * εB b) • single (zA, zB) := by
  have hc : coneProd sA εA zA sB (single (a, b)) =
      tensorC (sA a) (single b) + εA a • tensorC (single zA) (sB b) := liftC_single _ (a, b)
  have hd : bdryProd dA dB (single (a, b)) =
      tensorC (dA a) (single b) + tensorC (single a) (dB b) := liftC_single _ (a, b)
  rw [hc, hd, bdryProd_add, show coneProd sA εA zA sB (tensorC (dA a) (single b) + tensorC (single a) (dB b)) =
      coneProd sA εA zA sB (tensorC (dA a) (single b)) + coneProd sA εA zA sB (tensorC (single a) (dB b))
      from liftC_add _ _ _,
    show bdryProd dA dB (εA a • tensorC (single zA) (sB b)) =
      εA a • bdryProd dA dB (tensorC (single zA) (sB b)) from liftC_smul _ _ _,
    bdryProd_tensorC, bdryProd_tensorC, coneProd_tensorC, coneProd_tensorC,
    liftC_single, liftC_single, liftC_single, liftC_single, hzA, tensorC_zero_left, zero_add,
    hεA a, zero_smul, add_zero, show (∑ x : α, single a x * εA x) = εA a from by simp [single]]
  have h1 : tensorC (liftC dA (sA a)) (single b) + tensorC (liftC sA (dA a)) (single b) =
      single (a, b) + εA a • single (zA, b) := by
    rw [← tensorC_add_left, hA a ha, tensorC_add_left, tensorC_smul_left, tensorC_single, tensorC_single]
  have h2 : εA a • tensorC (single zA) (liftC dB (sB b)) + εA a • tensorC (single zA) (liftC sB (dB b)) =
      εA a • single (zA, b) + (εA a * εB b) • single (zA, zB) := by
    rw [← smul_add, ← tensorC_add_right, hB b hb, tensorC_add_right, tensorC_smul_right, smul_add, smul_smul, tensorC_single, tensorC_single]
  funext q; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1q := congrFun h1 q; have h2q := congrFun h2 q
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1q h2q
  set A1 := tensorC (liftC dA (sA a)) (single b) q; set X := tensorC (sA a) (dB b) q
  set B1 := εA a * tensorC (single zA) (liftC dB (sB b)) q
  set A2 := tensorC (liftC sA (dA a)) (single b) q; set B2 := εA a * tensorC (single zA) (liftC sB (dB b)) q
  calc A1 + X + B1 + (A2 + (X + B2)) = (A1 + A2) + (B1 + B2) + (X + X) := by simp only [add_assoc, add_left_comm, add_comm]
    _ = (single (a, b) q + εA a * single (zA, b) q) + (εA a * single (zA, b) q + εA a * εB b * single (zA, zB) q) := by
        rw [zmod2_add_self, add_zero, h1q, h2q]
    _ = single (a, b) q + (εA a * single (zA, b) q + εA a * single (zA, b) q) + εA a * εB b * single (zA, zB) q := by
        simp only [add_assoc, add_left_comm, add_comm]
    _ = single (a, b) q + εA a * εB b * single (zA, zB) q := by rw [zmod2_add_self, add_zero]

/-! ## Simplex Chains (`VSet`, `Pair`, `Quad`) and 4-Fold Cone Homotopy -/

abbrev VSet (m : ℕ) := Finset (Fin (m + 1))
abbrev Pair (m : ℕ) := VSet m × VSet m
abbrev Quad (m : ℕ) := Pair m × Pair m

def bdry1 {m : ℕ} (A : VSet m) : Chain (VSet m) := if 2 ≤ A.card then ∑ x ∈ A, single (A.erase x) else 0
def aug1 {m : ℕ} (A : VSet m) : ZMod 2 := if A.card = 1 then 1 else 0
def cone1 {m : ℕ} (A : VSet m) : Chain (VSet m) :=
  if A.Nonempty ∧ (0 : Fin (m + 1)) ∉ A then single (insert 0 A) else 0

lemma bdry1_singleton {m : ℕ} (v : Fin (m + 1)) : bdry1 ({v} : VSet m) = 0 := by simp [bdry1]

lemma bdry1_bdry1 {m : ℕ} (A : VSet m) : liftC bdry1 (bdry1 A) = 0 := by
  by_cases h2 : 2 ≤ A.card
  · rw [show bdry1 A = ∑ x ∈ A, single (A.erase x) from if_pos h2, liftC_sum]
    funext B; simp only [Finset.sum_apply, Pi.zero_apply]
    by_cases h3 : 3 ≤ A.card
    · rw [Finset.sum_congr rfl fun x hx => show liftC bdry1 (single (A.erase x)) B =
            ∑ y ∈ A.erase x, single ((A.erase x).erase y) B from by
            rw [liftC_single, bdry1, if_pos (by rw [Finset.card_erase_of_mem hx]; omega)]; simp only [Finset.sum_apply],
        Finset.sum_sigma' (s := A) (t := fun x => A.erase x) (f := fun x y => single ((A.erase x).erase y) B)]
      let S := A.sigma fun x => A.erase x
      rw [(Finset.sum_filter_add_sum_filter_not S (fun p => p.1 < p.2) _).symm]
      have heq : (∑ p ∈ S.filter (fun p => p.1 < p.2), single ((A.erase p.1).erase p.2) B) =
          ∑ p ∈ S.filter (fun p => ¬ (p.1 < p.2)), single ((A.erase p.1).erase p.2) B :=
        Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩)
          (fun p hp => by simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_erase] at hp ⊢
                          exact ⟨⟨hp.1.2.2, hp.1.2.1.symm, hp.1.1⟩, not_lt.mpr (le_of_lt hp.2)⟩)
          (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h => by
            have h1 : b = d := congrArg Sigma.fst h; have h2 : a = c := congrArg Sigma.snd h
            subst h1; subst h2; rfl)
          (fun q hq => by
            simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_erase] at hq
            refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
            simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_erase]
            exact ⟨⟨hq.1.2.2, hq.1.2.1.symm, hq.1.1⟩, lt_of_le_of_ne (le_of_not_gt hq.2) hq.1.2.1⟩)
          (fun _ _ => by rw [Finset.erase_right_comm])
      rw [heq, zmod2_add_self]
    · exact Finset.sum_eq_zero fun x hx => by
        rw [liftC_single, bdry1, if_neg (by rw [Finset.card_erase_of_mem hx]; omega)]; rfl
  · rw [show bdry1 A = 0 from if_neg h2, liftC_zero]

lemma aug1_bdry1 {m : ℕ} (A : VSet m) : (∑ x : VSet m, bdry1 A x * aug1 x) = 0 := by
  by_cases h2 : 2 ≤ A.card
  · rw [show bdry1 A = ∑ x ∈ A, single (A.erase x) from if_pos h2]
    simp only [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have hinner : ∀ y ∈ A, (∑ x : VSet m, single (A.erase y) x * aug1 x) = aug1 (A.erase y) := fun y _ => by
      simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    by_cases hcard : A.card = 2
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rw [Finset.sum_pair hab, aug1, aug1,
        if_pos (by rw [Finset.card_erase_of_mem (Finset.mem_insert_self a {b}), Finset.card_pair hab]),
        if_pos (by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)), Finset.card_pair hab]),
        zmod2_add_self]
    · exact Finset.sum_eq_zero fun y hy => by
        rw [aug1, if_neg (by rw [Finset.card_erase_of_mem hy]; omega)]
  · rw [show bdry1 A = 0 from if_neg h2]; simp

lemma cone1_homotopy {m : ℕ} (A : VSet m) (hA : A.Nonempty) :
    liftC bdry1 (cone1 A) + liftC cone1 (bdry1 A) = single A + aug1 A • single ({0} : VSet m) := by
  by_cases h0 : (0 : Fin (m + 1)) ∈ A
  · rw [cone1, if_neg (fun h => h.2 h0), liftC_zero, zero_add]
    by_cases hcard : A.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      have hv : v = 0 := (Finset.mem_singleton.mp h0).symm; subst hv
      rw [bdry1_singleton, liftC_zero, aug1, if_pos (Finset.card_singleton _), one_smul]
      funext B; exact (zmod2_add_self _).symm
    · have h2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hA; omega
      rw [aug1, if_neg hcard, zero_smul, add_zero, show bdry1 A = ∑ x ∈ A, single (A.erase x) from if_pos h2,
        liftC_sum, Finset.sum_eq_single (0 : Fin (m + 1))]
      · rw [liftC_single, cone1, if_pos ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h0]; omega),
          Finset.notMem_erase 0 A⟩, Finset.insert_erase h0]
      · intro x _ hne; rw [liftC_single, cone1, if_neg (fun h => h.2 (Finset.mem_erase.mpr ⟨hne.symm, h0⟩))]
      · intro h; exact absurd h0 h
  · rw [cone1, if_pos ⟨hA, h0⟩, liftC_single]
    have h2ins : 2 ≤ (insert (0 : Fin (m + 1)) A).card := by
      rw [Finset.card_insert_of_notMem h0]; have := Finset.card_pos.mpr hA; omega
    rw [show bdry1 (insert (0 : Fin (m + 1)) A) = ∑ x ∈ insert 0 A, single ((insert 0 A).erase x)
      from if_pos h2ins, Finset.sum_insert h0, Finset.erase_insert h0]
    by_cases hcard : A.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      have hv : v ≠ 0 := fun h => h0 (Finset.mem_singleton.mpr h.symm)
      rw [bdry1_singleton, liftC_zero, add_zero, aug1, if_pos (Finset.card_singleton _), one_smul,
        Finset.sum_singleton, Finset.erase_insert_of_ne hv.symm, Finset.erase_singleton]; rfl
    · have h2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hA; omega
      rw [aug1, if_neg hcard, zero_smul, add_zero, show bdry1 A = ∑ x ∈ A, single (A.erase x) from if_pos h2,
        liftC_sum, Finset.sum_congr rfl fun x hx => show liftC cone1 (single (A.erase x)) = single (insert 0 (A.erase x)) from by
          rw [liftC_single, cone1, if_pos ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega),
            fun h => h0 (Finset.mem_of_mem_erase h)⟩],
        Finset.sum_congr rfl fun x hx => show single ((insert (0 : Fin (m + 1)) A).erase x) = single (insert 0 (A.erase x)) from by
          rw [Finset.erase_insert_of_ne (show (0 : Fin (m + 1)) ≠ x from fun h => h0 (h ▸ hx))],
        add_assoc]
      funext B; simp only [Pi.add_apply, zmod2_add_self, add_zero]

def bdry2 {m : ℕ} : Chain (Pair m) → Chain (Pair m) := bdryProd bdry1 bdry1
def aug2 {m : ℕ} (p : Pair m) : ZMod 2 := aug1 p.1 * aug1 p.2
def cone2 {m : ℕ} : Chain (Pair m) → Chain (Pair m) := coneProd cone1 aug1 {0} cone1
def swap2 {m : ℕ} (c : Chain (Pair m)) : Chain (Pair m) := fun p => c (p.2, p.1)

def bdry4 {m : ℕ} : Chain (Quad m) → Chain (Quad m) :=
  bdryProd (fun p => bdry2 (single p)) (fun p => bdry2 (single p))
def aug4 {m : ℕ} (q : Quad m) : ZMod 2 := aug2 q.1 * aug2 q.2
def cone4 {m : ℕ} : Chain (Quad m) → Chain (Quad m) :=
  coneProd (fun p => cone2 (single p)) aug2 ({0}, {0}) (fun p => cone2 (single p))
def swap4 {m : ℕ} (c : Chain (Quad m)) : Chain (Quad m) := fun q => c (q.2, q.1)
def shuffle23 {m : ℕ} (c : Chain (Quad m)) : Chain (Quad m) := fun q => c ((q.1.1, q.2.1), (q.1.2, q.2.2))

def IsNonempty4 {m : ℕ} (c : Chain (Quad m)) : Prop :=
  ∀ q, c q ≠ 0 → q.1.1.Nonempty ∧ q.1.2.Nonempty ∧ q.2.1.Nonempty ∧ q.2.2.Nonempty
def aug4Sum {m : ℕ} (c : Chain (Quad m)) : ZMod 2 := ∑ q : Quad m, c q * aug4 q

lemma bdry2_bdry2 {m : ℕ} (c : Chain (Pair m)) : bdry2 (bdry2 c) = 0 :=
  bdryProd_bdryProd bdry1 bdry1 bdry1_bdry1 bdry1_bdry1 c

lemma bdry4_bdry4 {m : ℕ} (c : Chain (Quad m)) : bdry4 (bdry4 c) = 0 :=
  bdryProd_bdryProd _ _
    (fun p => by rw [bdry2, bdryProd, liftC_liftC_single]; exact bdry2_bdry2 (single p))
    (fun p => by rw [bdry2, bdryProd, liftC_liftC_single]; exact bdry2_bdry2 (single p)) c

lemma aug2_bdry2 {m : ℕ} (p : Pair m) : (∑ x : Pair m, bdry2 (single p) x * aug2 x) = 0 := by
  simp only [bdry2, bdryProd, liftC_single, Pi.add_apply, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type, tensorC, aug2]
  have h1 : (∑ a : VSet m, ∑ b : VSet m, bdry1 p.1 a * single p.2 b * (aug1 a * aug1 b)) = 0 := by
    rw [Finset.sum_congr rfl fun a _ => show (∑ b : VSet m, bdry1 p.1 a * single p.2 b * (aug1 a * aug1 b)) =
        (bdry1 p.1 a * aug1 a) * aug1 p.2 from by
      simp only [single, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc],
      ← Finset.sum_mul, aug1_bdry1, zero_mul]
  have h2 : (∑ a : VSet m, ∑ b : VSet m, single p.1 a * bdry1 p.2 b * (aug1 a * aug1 b)) = 0 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => show (∑ a : VSet m, single p.1 a * bdry1 p.2 b * (aug1 a * aug1 b)) =
        aug1 p.1 * (bdry1 p.2 b * aug1 b) from by
      simp only [single, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_left_comm],
      ← Finset.mul_sum, aug1_bdry1, mul_zero]
  rw [h1, h2, add_zero]

lemma cone4_homotopy_eq {m : ℕ} (c : Chain (Quad m)) (hne : IsNonempty4 c) (haug : aug4Sum c = 0) :
    bdry4 (cone4 c) + cone4 (bdry4 c) = c := by
  have h2hom : ∀ p : Pair m, p.1.Nonempty ∧ p.2.Nonempty →
      liftC (fun x => bdry2 (single x)) (cone2 (single p)) + liftC (fun x => cone2 (single x)) (bdry2 (single p)) =
      single p + aug2 p • single ({0}, {0}) := fun p hp => by
    rw [bdry2, cone2, bdryProd, coneProd, liftC_liftC_single, liftC_liftC_single]
    exact coneProd_homotopy bdry1 bdry1 cone1 cone1 aug1 aug1 {0} {0} Finset.Nonempty
      Finset.Nonempty (bdry1_singleton 0) aug1_bdry1 cone1_homotopy cone1_homotopy p.1 p.2 hp.1 hp.2
  have hbasis : ∀ q : Quad m, q.1.1.Nonempty ∧ q.1.2.Nonempty ∧ q.2.1.Nonempty ∧ q.2.2.Nonempty →
      bdry4 (cone4 (single q)) + cone4 (bdry4 (single q)) = single q + aug4 q • single (({0}, {0}), ({0}, {0})) :=
    fun ⟨p₁, p₂⟩ hq => coneProd_homotopy _ _ _ _ aug2 aug2 ({0}, {0}) ({0}, {0})
      (fun p => p.1.Nonempty ∧ p.2.Nonempty) (fun p => p.1.Nonempty ∧ p.2.Nonempty)
      (by simp only [bdry2, bdryProd, liftC_single, bdry1_singleton, tensorC_zero_left, tensorC_zero_right, add_zero])
      aug2_bdry2 h2hom h2hom p₁ p₂ ⟨hq.1, hq.2.1⟩ ⟨hq.2.2.1, hq.2.2.2⟩
  have hexp : c = ∑ q : Quad m, c q • single q := by funext q'; simp [single]
  conv_lhs => rw [hexp]
  rw [show bdry4 (cone4 (∑ q : Quad m, c q • single q)) = ∑ q : Quad m, bdry4 (cone4 (c q • single q)) from by
        unfold bdry4 cone4 bdryProd coneProd; rw [liftC_sum, liftC_sum],
    show cone4 (bdry4 (∑ q : Quad m, c q • single q)) = ∑ q : Quad m, cone4 (bdry4 (c q • single q)) from by
        unfold bdry4 cone4 bdryProd coneProd; rw [liftC_sum, liftC_sum], ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun q _ => show bdry4 (cone4 (c q • single q)) + cone4 (bdry4 (c q • single q)) =
        c q • single q + (c q * aug4 q) • single (({0}, {0}), ({0}, {0})) from by
      by_cases hcq : c q = 0
      · simp only [hcq, zero_smul, zero_mul, zero_add]; unfold bdry4 cone4 bdryProd coneProd; simp
      · rw [show bdry4 (cone4 (c q • single q)) = c q • bdry4 (cone4 (single q)) from by
              unfold bdry4 cone4 bdryProd coneProd; rw [liftC_smul, liftC_smul],
          show cone4 (bdry4 (c q • single q)) = c q • cone4 (bdry4 (single q)) from by
              unfold bdry4 cone4 bdryProd coneProd; rw [liftC_smul, liftC_smul],
          ← smul_add, hbasis q (hne q hcq), smul_add, smul_smul],
    Finset.sum_add_distrib, ← hexp]
  let z4 : Quad m := (({0}, {0}), ({0}, {0}))
  have haug0 : (∑ q : Quad m, (c q * aug4 q) • single z4) = 0 := by
    funext q'; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← Finset.sum_mul]
    rw [show (∑ q : Quad m, c q * aug4 q) = aug4Sum c from rfl, haug, zero_mul]
  rw [haug0, add_zero]

/-! ## Chain-Level Steenrod Diagonal `diag2` and Boundary Identities -/

def cupASetIn {m : ℕ} (X U : VSet m) : VSet m := X.filter fun x => x ∈ U ∨ blockIdx U x % 2 = 0
def cupBSetIn {m : ℕ} (X U : VSet m) : VSet m := X.filter fun x => x ∈ U ∨ blockIdx U x % 2 = 1

/-- Chain-level Steenrod cup-`i` diagonal `Δ_i(X)` on a subset `X ⊆ Fin (m + 1)`. -/
def diag2 {m : ℕ} (i : ℕ) (X : VSet m) : Chain (Pair m) :=
  ∑ U ∈ X.powersetCard (i + 1), single (cupASetIn X U, cupBSetIn X U)

private def stdOrderEmb {m k : ℕ} (X : VSet m) (hX : X.card = k + 1) : (stdSimplexComplex m).simplex k :=
  X.orderEmbOfFin hX

private def indCochain {m p : ℕ} (A₀ : VSet m) : Cochain (stdSimplexComplex m) p :=
  fun (f : Fin (p + 1) ↪o Fin (m + 1)) => if Finset.univ.image f = A₀ then 1 else 0

private lemma evalFace_indCochain {m p k : ℕ} (A₀ : VSet m) (hA₀ : A₀.card = p + 1)
    (A : Finset (Fin (k + 1))) (e : (stdSimplexComplex m).simplex k) :
    evalFace (stdSimplexComplex m) (indCochain (p := p) A₀) A e = if A.map e.toEmbedding = A₀ then 1 else 0 := by
  unfold evalFace indCochain
  by_cases hA : A.card = p + 1
  · rw [dif_pos hA, stdSimplexComplex_restrictFace]
    rw [show Finset.univ.image ((A.orderEmbOfFin hA).trans e) = A.map e.toEmbedding from by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun ⟨j, hj⟩ => ⟨A.orderEmbOfFin hA j, Finset.orderEmbOfFin_mem A hA j, hj⟩,
        fun ⟨x, hx, hxy⟩ => by rcases (Finset.range_orderEmbOfFin A hA ▸ hx : x ∈ Set.range (A.orderEmbOfFin hA)) with ⟨j, rfl⟩; exact ⟨j, hxy⟩⟩]
  · rw [dif_neg hA, if_neg (fun heq => hA (by rw [← Finset.card_map e.toEmbedding, heq, hA₀]))]

private lemma evalFace_coboundary_indCochain {m p k : ℕ} (A₀ : VSet m) (hA₀ : A₀.card = p + 1)
    (A : Finset (Fin (k + 1))) (e : (stdSimplexComplex m).simplex k) :
    evalFace (stdSimplexComplex m) (coboundary (stdSimplexComplex m) p (indCochain A₀)) A e =
      bdry1 (A.map e.toEmbedding) A₀ := by
  rw [evalFace_coboundary]; simp only [evalFace_indCochain A₀ hA₀]; unfold bdry1
  let e' : Fin (k + 1) ↪o Fin (m + 1) := e
  by_cases h2 : 2 ≤ (A.map e'.toEmbedding).card
  · rw [if_pos h2]; simp only [Finset.sum_apply, single]; rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun x _ => ?_
    have her : (A.erase x).map e'.toEmbedding = (A.map e'.toEmbedding).erase (e'.toEmbedding x) := by
      ext y; simp only [Finset.mem_map, Finset.mem_erase]
      exact ⟨fun ⟨a, ⟨hne, ha⟩, hay⟩ => ⟨fun heq => hne (e'.toEmbedding.injective (hay.trans heq)), ⟨a, ha, hay⟩⟩,
        fun ⟨hne, ⟨a, ha, hay⟩⟩ => ⟨a, ⟨fun heq => hne (hay.symm.trans (congrArg e'.toEmbedding heq)), ha⟩, hay⟩⟩
    change (if (A.erase x).map e'.toEmbedding = A₀ then (1 : ZMod 2) else 0) =
      if A₀ = (A.map e'.toEmbedding).erase (e' x) then 1 else 0
    rw [her]; exact if_congr eq_comm rfl rfl
  · rw [if_neg h2, Pi.zero_apply]
    refine Finset.sum_eq_zero fun x hx => if_neg fun heq => ?_
    have hcard : ((A.erase x).map e'.toEmbedding).card = 0 := by
      rw [Finset.card_map, Finset.card_erase_of_mem hx]; rw [Finset.card_map] at h2; omega
    change (A.erase x).map e'.toEmbedding = A₀ at heq; rw [heq, hA₀] at hcard; omega

lemma blockIdx_map_emb {k m : ℕ} (e : Fin (k + 1) ↪o Fin (m + 1)) (U' : Finset (Fin (k + 1))) (x' : Fin (k + 1)) :
    blockIdx (U'.map e.toEmbedding) (e x') = blockIdx U' x' := by
  unfold blockIdx
  rw [show (U'.map e.toEmbedding).filter (· < e x') = (U'.filter (· < x')).map e.toEmbedding from by
    ext z; simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨⟨a, ha, haz⟩, hlt⟩ => ⟨a, ⟨ha, e.lt_iff_lt.mp (haz.symm ▸ hlt)⟩, haz⟩,
      fun ⟨a, ⟨ha, hlt⟩, haz⟩ => ⟨⟨a, ha, haz⟩, haz ▸ e.lt_iff_lt.mpr hlt⟩⟩, Finset.card_map]

lemma cupASet_map_emb {k m : ℕ} (e : Fin (k + 1) ↪o Fin (m + 1)) (U' : Finset (Fin (k + 1))) :
    (cupASet U').map e.toEmbedding = cupASetIn (Finset.univ.map e.toEmbedding) (U'.map e.toEmbedding) := by
  ext y; simp only [Finset.mem_map, cupASet, cupASetIn, Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨x', hx', hxy⟩ => ⟨⟨x', hxy⟩, by rw [← hxy, blockIdx_map_emb]; exact hx'.elim (fun h => Or.inl ⟨x', h, rfl⟩) Or.inr⟩,
    fun ⟨⟨x', hxy⟩, hy⟩ => ⟨x', by rw [← hxy, blockIdx_map_emb] at hy; exact hy.elim (fun ⟨a, ha, heq⟩ => Or.inl (e.injective heq ▸ ha)) Or.inr, hxy⟩⟩

lemma cupBSet_map_emb {k m : ℕ} (e : Fin (k + 1) ↪o Fin (m + 1)) (U' : Finset (Fin (k + 1))) :
    (cupBSet U').map e.toEmbedding = cupBSetIn (Finset.univ.map e.toEmbedding) (U'.map e.toEmbedding) := by
  ext y; simp only [Finset.mem_map, cupBSet, cupBSetIn, Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨x', hx', hxy⟩ => ⟨⟨x', hxy⟩, by rw [← hxy, blockIdx_map_emb]; exact hx'.elim (fun h => Or.inl ⟨x', h, rfl⟩) Or.inr⟩,
    fun ⟨⟨x', hxy⟩, hy⟩ => ⟨x', by rw [← hxy, blockIdx_map_emb] at hy; exact hy.elim (fun ⟨a, ha, heq⟩ => Or.inl (e.injective heq ▸ ha)) Or.inr, hxy⟩⟩

private lemma sum_powersetCard_orderEmb {m k i : ℕ} (X : VSet m) (hX : X.card = k + 1) (g : VSet m → ZMod 2) :
    (∑ U' ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter (fun U' => U'.card = i + 1),
        g (U'.map (X.orderEmbOfFin hX).toEmbedding)) = ∑ U ∈ X.powersetCard (i + 1), g U := by
  set e := X.orderEmbOfFin hX
  refine Finset.sum_bij (fun U' _ => U'.map e.toEmbedding)
    (fun U' hU' => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hU' ⊢
      exact ⟨fun y hy => by rcases Finset.mem_map.mp hy with ⟨x, _, rfl⟩; exact Finset.orderEmbOfFin_mem X hX x,
        by rw [Finset.card_map]; exact hU'⟩)
    (fun _ _ _ _ h => Finset.map_inj.mp h)
    (fun U hU => by
      rw [Finset.mem_powersetCard] at hU; let U' := Finset.univ.filter fun j => e j ∈ U
      have hmap : U'.map e.toEmbedding = U := by
        ext y; simp only [U', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
        exact ⟨fun ⟨j, hj, hje⟩ => hje ▸ hj, fun hy => by
          rcases (Finset.range_orderEmbOfFin X hX ▸ hU.1 hy : y ∈ Set.range e) with ⟨j, rfl⟩; exact ⟨j, hy, rfl⟩⟩
      refine ⟨U', ?_, hmap⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Finset.card_map e.toEmbedding, hmap]; exact hU.2)
    (fun _ _ => rfl)

private lemma cupIAt_indCochain_eq_diag2 {m p q i k : ℕ} (A₀ B₀ : VSet m)
    (hA₀ : A₀.card = p + 1) (hB₀ : B₀.card = q + 1) (X : VSet m) (hX : X.card = k + 1) :
    cupIAt (stdSimplexComplex m) p q i k (indCochain A₀) (indCochain B₀) (stdOrderEmb X hX) = diag2 i X (A₀, B₀) := by
  have hXmap : Finset.univ.map (X.orderEmbOfFin hX).toEmbedding = X := Finset.map_orderEmbOfFin_univ X hX
  simp only [cupIAt, evalFace_indCochain A₀ hA₀, evalFace_indCochain B₀ hB₀, diag2, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun U' _ => show _ = single (cupASetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding),
      cupBSetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding)) (A₀, B₀) from by
    change (if (cupASet U').map (X.orderEmbOfFin hX).toEmbedding = A₀ then (1 : ZMod 2) else 0) *
      (if (cupBSet U').map (X.orderEmbOfFin hX).toEmbedding = B₀ then 1 else 0) = _
    rw [cupASet_map_emb, cupBSet_map_emb, hXmap]; simp only [single, Prod.mk.injEq]
    by_cases h1 : A₀ = cupASetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding) <;>
      by_cases h2 : B₀ = cupBSetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding) <;> simp [h1, h2, Ne.symm]]
  exact sum_powersetCard_orderEmb X hX (fun U => single (cupASetIn X U, cupBSetIn X U) (A₀, B₀))

private lemma coboundary_cupIAt_indCochain {m p q i k : ℕ} (A₀ B₀ : VSet m)
    (hA₀ : A₀.card = p + 1) (hB₀ : B₀.card = q + 1) (X : VSet m) (hX : X.card = k + 2) :
    coboundary (stdSimplexComplex m) k (cupIAt (stdSimplexComplex m) p q i k (indCochain A₀) (indCochain B₀))
      (stdOrderEmb X hX) = liftC (diag2 i) (bdry1 X) (A₀, B₀) := by
  rw [coboundary_apply, bdry1, if_pos (by omega : 2 ≤ X.card), liftC_sum]; simp only [Finset.sum_apply]
  refine Finset.sum_bij (fun j _ => X.orderEmbOfFin hX j) (fun j _ => Finset.orderEmbOfFin_mem X hX j)
    (fun _ _ _ _ h => (X.orderEmbOfFin hX).injective h)
    (fun x hx => by
      rcases (Finset.range_orderEmbOfFin X hX ▸ hx : x ∈ Set.range (X.orderEmbOfFin hX)) with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_univ _, rfl⟩)
    (fun j _ => by
      rw [liftC_single]
      have hcard : (X.erase (X.orderEmbOfFin hX j)).card = k + 1 := by
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem X hX j), hX]; rfl
      have hemb : (stdSimplexComplex m).face j (stdOrderEmb X hX) =
          stdOrderEmb (X.erase (X.orderEmbOfFin hX j)) hcard :=
        Finset.orderEmbOfFin_unique' hcard fun y => Finset.mem_erase.mpr
          ⟨fun heq => Fin.succAbove_ne j y ((X.orderEmbOfFin hX).injective heq), Finset.orderEmbOfFin_mem X hX _⟩
      rw [hemb, cupIAt_indCochain_eq_diag2 A₀ B₀ hA₀ hB₀ _ hcard])

private lemma bdry2_diag2_eq_cupIAt_indCochain {m p q i k : ℕ} (A₀ B₀ : VSet m)
    (hA₀ : A₀.card = p + 1) (hB₀ : B₀.card = q + 1) (X : VSet m) (hX : X.card = k + 2) :
    cupIAt (stdSimplexComplex m) (p + 1) q i (k + 1)
        (coboundary (stdSimplexComplex m) p (indCochain A₀)) (indCochain B₀) (stdOrderEmb X hX) +
      cupIAt (stdSimplexComplex m) p (q + 1) i (k + 1)
        (indCochain A₀) (coboundary (stdSimplexComplex m) q (indCochain B₀)) (stdOrderEmb X hX) =
      bdry2 (diag2 i X) (A₀, B₀) := by
  have hXmap : Finset.univ.map (X.orderEmbOfFin hX).toEmbedding = X := Finset.map_orderEmbOfFin_univ X hX
  simp only [cupIAt, evalFace_coboundary_indCochain A₀ hA₀, evalFace_coboundary_indCochain B₀ hB₀,
    evalFace_indCochain A₀ hA₀, evalFace_indCochain B₀ hB₀, bdry2, diag2, bdryProd, liftC_sum,
    Finset.sum_apply, liftC_single, tensorC, Pi.add_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun U' _ => show _ =
      bdry1 (cupASetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding)) A₀ *
          single (cupBSetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding)) B₀ +
        single (cupASetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding)) A₀ *
          bdry1 (cupBSetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding)) B₀ from by
    change bdry1 ((cupASet U').map (X.orderEmbOfFin hX).toEmbedding) A₀ *
        (if (cupBSet U').map (X.orderEmbOfFin hX).toEmbedding = B₀ then 1 else 0) +
      (if (cupASet U').map (X.orderEmbOfFin hX).toEmbedding = A₀ then 1 else 0) *
        bdry1 ((cupBSet U').map (X.orderEmbOfFin hX).toEmbedding) B₀ = _
    rw [cupASet_map_emb, cupBSet_map_emb, hXmap]; simp only [single]
    by_cases h1 : A₀ = cupASetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding) <;>
      by_cases h2 : B₀ = cupBSetIn X (U'.map (X.orderEmbOfFin hX).toEmbedding) <;> simp [h1, h2, Ne.symm]]
  exact sum_powersetCard_orderEmb X hX (fun U =>
    bdry1 (cupASetIn X U) A₀ * single (cupBSetIn X U) B₀ + single (cupASetIn X U) A₀ * bdry1 (cupBSetIn X U) B₀)

lemma diag2_nonempty {m : ℕ} (i : ℕ) (X : VSet m) (p : Pair m) (hp : diag2 i X p ≠ 0) :
    p.1.Nonempty ∧ p.2.Nonempty := by
  by_contra hnot; apply hp; simp only [diag2, Finset.sum_apply, single]
  refine Finset.sum_eq_zero fun U hU => if_neg fun heq => hnot ?_
  rw [Finset.mem_powersetCard] at hU; obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  rw [heq]; exact ⟨⟨u, Finset.mem_filter.mpr ⟨hU.1 hu, Or.inl hu⟩⟩, ⟨u, Finset.mem_filter.mpr ⟨hU.1 hu, Or.inl hu⟩⟩⟩

lemma bdry1_nonempty {m : ℕ} (A B : VSet m) (h : bdry1 A B ≠ 0) : B.Nonempty := by
  by_contra hnot; apply h; unfold bdry1; split_ifs with h2
  · simp only [Finset.sum_apply, single]
    refine Finset.sum_eq_zero fun x hx => if_neg fun heq => hnot ?_
    rw [heq]; exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
  · rfl

private lemma bdry2_diag2_eq_zero_of_not_nonempty {m : ℕ} (i : ℕ) (X A₀ B₀ : VSet m)
    (hAB : ¬ (A₀.Nonempty ∧ B₀.Nonempty)) : bdry2 (diag2 i X) (A₀, B₀) = 0 := by
  simp only [bdry2, bdryProd, liftC, tensorC, Pi.add_apply, single, mul_add]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : diag2 i X p = 0
  · simp [hp]
  · have hne := diag2_nonempty i X p hp
    have h1 : bdry1 p.1 A₀ * (if B₀ = p.2 then 1 else 0) = 0 := by
      by_cases hA : bdry1 p.1 A₀ = 0 <;> [simp [hA];
        (by_cases hB : B₀ = p.2 <;> [exact absurd ⟨bdry1_nonempty _ _ hA, hB ▸ hne.2⟩ hAB; simp [hB]])]
    have h2 : (if A₀ = p.1 then 1 else 0) * bdry1 p.2 B₀ = 0 := by
      by_cases hB : bdry1 p.2 B₀ = 0 <;> [simp [hB];
        (by_cases hA : A₀ = p.1 <;> [exact absurd ⟨hA ▸ hne.1, bdry1_nonempty _ _ hB⟩ hAB; simp [hA]])]
    rw [h1, h2, mul_zero, add_zero]

lemma diag2_empty {m : ℕ} (i : ℕ) : diag2 i (∅ : VSet m) = 0 := by
  unfold diag2; rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp

lemma diag2_zero_singleton {m : ℕ} (v : Fin (m + 1)) :
    diag2 0 ({v} : VSet m) = single ({v}, {v}) := by
  have hpc : ({v} : VSet m).powersetCard 1 = {{v}} := by
    ext U; simp only [Finset.mem_powersetCard, Finset.mem_singleton]
    exact ⟨fun ⟨hsub, hc⟩ => Finset.eq_of_subset_of_card_le hsub (by simp [hc]), fun h => by subst h; simp⟩
  simp only [diag2, hpc, Finset.sum_singleton]
  have hA : cupASetIn ({v} : VSet m) {v} = {v} := by ext x; simp [cupASetIn]; exact Or.inl
  have hB : cupBSetIn ({v} : VSet m) {v} = {v} := by ext x; simp [cupBSetIn]; exact Or.inl
  rw [hA, hB]

/-- Chain-level boundary identity for `diag2 0`: `∂(Δ_0 X) = Δ_0(∂ X)`. -/
theorem bdry2_diag2_zero {m : ℕ} (X : VSet m) : bdry2 (diag2 0 X) = liftC (diag2 0) (bdry1 X) := by
  funext ⟨A₀, B₀⟩
  by_cases hAB : A₀.Nonempty ∧ B₀.Nonempty
  · obtain ⟨p, hA₀⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hAB.1).ne'
    obtain ⟨q, hB₀⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hAB.2).ne'
    by_cases hX2 : 2 ≤ X.card
    · obtain ⟨k, hX⟩ : ∃ k, X.card = k + 2 := ⟨X.card - 2, by omega⟩
      have hcb := congrFun (coboundary_cupIAt_zero (stdSimplexComplex m) p q k (indCochain A₀) (indCochain B₀)) (stdOrderEmb X hX)
      rw [coboundary_cupIAt_indCochain A₀ B₀ hA₀ hB₀ X hX, Pi.add_apply, bdry2_diag2_eq_cupIAt_indCochain A₀ B₀ hA₀ hB₀ X hX] at hcb
      exact hcb.symm
    · rw [show bdry1 X = 0 from if_neg hX2, liftC_zero, Pi.zero_apply]
      by_cases hX0 : X.card = 0
      · obtain rfl := Finset.card_eq_zero.mp hX0; rw [diag2_empty, bdry2, bdryProd, liftC_zero]; rfl
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : X.card = 1)
        rw [diag2_zero_singleton, bdry2, bdryProd, liftC_single, bdry1_singleton, tensorC_zero_left, tensorC_zero_right, add_zero]; rfl
  · rw [bdry2_diag2_eq_zero_of_not_nonempty 0 X A₀ B₀ hAB]
    symm; exact Finset.sum_eq_zero fun Y _ => by
      by_cases hY : diag2 0 Y (A₀, B₀) = 0 <;> [simp [hY]; exact absurd (diag2_nonempty 0 Y (A₀, B₀) hY) hAB]

/-- Chain-level Steenrod equivariant boundary identity for `diag2 (i + 1)`:
`∂(Δ_{i+1} X) + Δ_{i+1}(∂ X) = Δ_i X + swap2 (Δ_i X)`. -/
theorem bdry2_diag2_succ {m : ℕ} (i : ℕ) (X : VSet m) :
    bdry2 (diag2 (i + 1) X) + liftC (diag2 (i + 1)) (bdry1 X) = diag2 i X + swap2 (diag2 i X) := by
  funext ⟨A₀, B₀⟩; simp only [Pi.add_apply, swap2]
  by_cases hAB : A₀.Nonempty ∧ B₀.Nonempty
  · obtain ⟨p, hA₀⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hAB.1).ne'
    obtain ⟨q, hB₀⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hAB.2).ne'
    by_cases hX2 : 2 ≤ X.card
    · obtain ⟨k, hX⟩ : ∃ k, X.card = k + 2 := ⟨X.card - 2, by omega⟩
      have hcb := congrFun (coboundary_cupIAt_succ (stdSimplexComplex m) p q i k (indCochain A₀) (indCochain B₀)) (stdOrderEmb X hX)
      simp only [Pi.add_apply] at hcb
      rw [coboundary_cupIAt_indCochain A₀ B₀ hA₀ hB₀ X hX, bdry2_diag2_eq_cupIAt_indCochain A₀ B₀ hA₀ hB₀ X hX,
        cupIAt_indCochain_eq_diag2 A₀ B₀ hA₀ hB₀ X hX, cupIAt_indCochain_eq_diag2 B₀ A₀ hB₀ hA₀ X hX] at hcb
      rw [hcb, ← add_assoc, ← add_assoc, zmod2_add_self, zero_add]
    · have hdi1 : diag2 (i + 1) X = 0 := by unfold diag2; rw [Finset.powersetCard_eq_empty.mpr (by omega)]; simp
      rw [show bdry1 X = 0 from if_neg hX2, liftC_zero, hdi1, bdry2, bdryProd, liftC_zero]; simp only [Pi.zero_apply, add_zero]
      cases i with
      | zero =>
        by_cases hX0 : X.card = 0
        · obtain rfl := Finset.card_eq_zero.mp hX0; rw [diag2_empty]; simp
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : X.card = 1)
          rw [diag2_zero_singleton]; simp only [single, Prod.mk.injEq]
          by_cases h1 : A₀ = {v} <;> by_cases h2 : B₀ = {v} <;> simp [h1, h2, zmod2_add_self]
      | succ i' =>
        have hdi : diag2 (i' + 1) X = 0 := by unfold diag2; rw [Finset.powersetCard_eq_empty.mpr (by omega)]; simp
        simp [hdi]
  · rw [bdry2_diag2_eq_zero_of_not_nonempty (i + 1) X A₀ B₀ hAB]
    have h2 : liftC (diag2 (i + 1)) (bdry1 X) (A₀, B₀) = 0 := Finset.sum_eq_zero fun Y _ => by
      by_cases hY : diag2 (i + 1) Y (A₀, B₀) = 0 <;> [simp [hY]; exact absurd (diag2_nonempty (i + 1) Y (A₀, B₀) hY) hAB]
    have h3 : diag2 i X (A₀, B₀) = 0 := by by_contra hc; exact hAB (diag2_nonempty i X (A₀, B₀) hc)
    have h4 : diag2 i X (B₀, A₀) = 0 := by by_contra hc; have := diag2_nonempty i X (B₀, A₀) hc; exact hAB ⟨this.2, this.1⟩
    rw [h2, h3, h4, add_zero]

end SymmetryPhysics.Topology.GeometricBordism.SimplexChainHomotopy
