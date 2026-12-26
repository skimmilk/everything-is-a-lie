/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SimplexChainHomotopy

/-!
# Pushforwards and Equivariant 4-Fold Diagonals for the Cartan Formula

This module constructs the two `ℤ/2`-equivariant 4-fold simplex diagonals `cartanL i m`
and `cartanR i m` on `Chain (Quad m)` together with the simplicial face boundary `pushBdry`:
1. Order-preserving pushforwards `push1`, `push2`, `push4` commuting with `bdry4` and `swap4`,
   and the simplicial face boundary `pushBdry` satisfying `pushBdry² = 0`.
2. Nonemptiness (`IsNonempty4`) and augmentation (`aug4Sum`) preservation lemmas, including
   `aug4Sum_cone4 : aug4Sum (cone4 c) = 0`.
3. Equivariant boundary equations for `cartanL` and `cartanR`:
   - `cartanL 0 0 = cartanR 0 0`,
   - `bdry4 (cartanL 0 m) = pushBdry (cartanL 0) m` and
     `bdry4 (cartanR 0 m) = pushBdry (cartanR 0) m`,
   - `bdry4 (cartanL (i + 1) m) + pushBdry (cartanL (i + 1)) m = cartanL i m + swap4 (cartanL i m)`,
   - `bdry4 (cartanR (i + 1) m) + pushBdry (cartanR (i + 1)) m = cartanR i m + swap4 (cartanR i m)`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.CartanDiagonals

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SimplexChainHomotopy

/-! ## Pushforwards and Simplicial Face Boundary `pushBdry` -/

def mapPair {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (p : Pair n) : Pair m :=
  (p.1.map f.toEmbedding, p.2.map f.toEmbedding)
def mapQuad {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (q : Quad n) : Quad m :=
  (mapPair f q.1, mapPair f q.2)
def push1 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) : Chain (VSet n) → Chain (VSet m) :=
  liftC fun A => single (A.map f.toEmbedding)
def push2 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) : Chain (Pair n) → Chain (Pair m) :=
  liftC fun p => single (mapPair f p)
def push4 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) : Chain (Quad n) → Chain (Quad m) :=
  liftC fun q => single (mapQuad f q)

/-- Simplicial face boundary on a family of 4-fold chains `F : ∀ m, Chain (Quad m)`. -/
def pushBdry (F : ∀ m, Chain (Quad m)) : ∀ m, Chain (Quad m)
  | 0 => 0
  | m + 1 => ∑ k : Fin (m + 2), push4 k.succAboveOrderEmb (F m)

private lemma liftC_fun_add {α β : Type} [Fintype α] (f g : α → Chain β) (c : Chain α) :
    liftC (fun a => f a + g a) c = liftC f c + liftC g c := by
  funext b; simp only [liftC, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma map_erase_emb {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (A : VSet n) (x : Fin (n + 1)) :
    (A.erase x).map f.toEmbedding = (A.map f.toEmbedding).erase (f x) := by
  ext y; simp only [Finset.mem_map, Finset.mem_erase, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨a, ⟨hne, ha⟩, hay⟩ => ⟨fun heq => hne (f.injective (hay.trans heq)), ⟨a, ha, hay⟩⟩,
    fun ⟨hne, ⟨a, ha, hay⟩⟩ => ⟨a, ⟨fun heq => hne (hay.symm.trans (congrArg f heq)), ha⟩, hay⟩⟩
lemma push1_bdry1 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (A : VSet n) :
    push1 f (bdry1 A) = bdry1 (A.map f.toEmbedding) := by
  unfold bdry1; rw [Finset.card_map]
  by_cases h2 : 2 ≤ A.card
  · rw [if_pos h2, if_pos h2, push1, liftC_sum, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => by rw [liftC_single, map_erase_emb]; rfl
  · rw [if_neg h2, if_neg h2, push1, liftC_zero]
lemma push2_tensorC {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c d : Chain (VSet n)) :
    push2 f (tensorC c d) = tensorC (push1 f c) (push1 f d) := by
  funext ⟨X, Y⟩; simp only [push2, push1, liftC, tensorC]
  rw [Fintype.sum_prod_type]; simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [single, mapPair, Prod.mk.injEq]
  by_cases h1 : X = a.map f.toEmbedding <;> by_cases h2 : Y = b.map f.toEmbedding <;> simp [h1, h2, mul_comm]
lemma push4_tensorC {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c d : Chain (Pair n)) :
    push4 f (tensorC c d) = tensorC (push2 f c) (push2 f d) := by
  funext ⟨P₁, P₂⟩; simp only [push4, push2, liftC, tensorC]
  rw [Fintype.sum_prod_type]; simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [single, mapQuad, Prod.mk.injEq]
  by_cases h1 : P₁ = mapPair f a <;> by_cases h2 : P₂ = mapPair f b <;> simp [h1, h2, mul_comm]
lemma push2_bdry2 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c : Chain (Pair n)) :
    push2 f (bdry2 c) = bdry2 (push2 f c) := by
  have h1 : ∀ p : Pair n, push2 f (bdry2 (single p)) = bdry2 (push2 f (single p)) := fun ⟨A, B⟩ => by
    rw [show bdry2 (single (A, B)) = tensorC (bdry1 A) (single B) + tensorC (single A) (bdry1 B) from liftC_single _ _,
      show push2 f (single (A, B)) = single (mapPair f (A, B)) from liftC_single _ _,
      show bdry2 (single (mapPair f (A, B))) =
        tensorC (bdry1 (A.map f.toEmbedding)) (single (B.map f.toEmbedding)) +
        tensorC (single (A.map f.toEmbedding)) (bdry1 (B.map f.toEmbedding)) from liftC_single _ _, push2, liftC_add]
    change push2 f (tensorC (bdry1 A) (single B)) + push2 f (tensorC (single A) (bdry1 B)) = _
    rw [push2_tensorC, push2_tensorC, push1_bdry1, push1_bdry1, push1, liftC_single, liftC_single]
  unfold push2 bdry2 bdryProd; rw [liftC_comp, liftC_comp]
  exact liftC_congr (fun p => by simpa only [push2, bdry2, bdryProd, liftC_single] using h1 p) c
lemma bdry4_push4 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c : Chain (Quad n)) :
    bdry4 (push4 f c) = push4 f (bdry4 c) := by
  have h1 : ∀ q : Quad n, bdry4 (push4 f (single q)) = push4 f (bdry4 (single q)) := fun ⟨p₁, p₂⟩ => by
    rw [show push4 f (single (p₁, p₂)) = single (mapQuad f (p₁, p₂)) from liftC_single _ _,
      show bdry4 (single (mapQuad f (p₁, p₂))) =
        tensorC (bdry2 (single (mapPair f p₁))) (single (mapPair f p₂)) +
        tensorC (single (mapPair f p₁)) (bdry2 (single (mapPair f p₂))) from liftC_single _ _,
      show bdry4 (single (p₁, p₂)) =
        tensorC (bdry2 (single p₁)) (single p₂) + tensorC (single p₁) (bdry2 (single p₂)) from liftC_single _ _,
      push4, liftC_add]
    change _ = push4 f (tensorC (bdry2 (single p₁)) (single p₂)) + push4 f (tensorC (single p₁) (bdry2 (single p₂)))
    rw [push4_tensorC, push4_tensorC, push2_bdry2, push2_bdry2, push2, liftC_single, liftC_single]
  unfold push4 bdry4 bdryProd; rw [liftC_comp, liftC_comp]
  exact liftC_congr (fun q => by simpa only [push4, bdry4, bdryProd, liftC_single] using h1 q) c
lemma push4_trans {k n m : ℕ} (g : Fin (k + 1) ↪o Fin (n + 1)) (f : Fin (n + 1) ↪o Fin (m + 1))
    (c : Chain (Quad k)) : push4 f (push4 g c) = push4 (g.trans f) c := by
  unfold push4; rw [liftC_comp]
  exact liftC_congr (fun q => by rw [liftC_single]; congr 1; simp only [mapQuad, mapPair, Finset.map_map]; rfl) c
lemma push4_swap4 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c : Chain (Quad n)) :
    push4 f (swap4 c) = swap4 (push4 f c) := by
  funext ⟨p₁, p₂⟩; simp only [push4, swap4, liftC]
  refine Fintype.sum_equiv (Equiv.prodComm (Pair n) (Pair n)) _ _ fun ⟨a, b⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, single, mapQuad, Prod.mk.injEq, and_comm]
lemma pushBdry_swap4 (F : ∀ m, Chain (Quad m)) : ∀ m, pushBdry (fun k => swap4 (F k)) m = swap4 (pushBdry F m)
  | 0 => rfl
  | m + 1 => funext fun q => by
      simp only [pushBdry, swap4, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => congrFun (push4_swap4 k.succAboveOrderEmb (F m)) q
lemma bdry4_pushBdry (F : ∀ m, Chain (Quad m)) : ∀ m, bdry4 (pushBdry F m) = pushBdry (fun k => bdry4 (F k)) m
  | 0 => by unfold pushBdry bdry4 bdryProd; exact liftC_zero _
  | m + 1 => by
      simp only [pushBdry, bdry4, bdryProd_sum]
      exact Finset.sum_congr rfl fun k _ => bdry4_push4 k.succAboveOrderEmb (F m)

/-- `pushBdry² = 0` on any family of 4-fold chains `F : ∀ m, Chain (Quad m)`. -/
lemma pushBdry_pushBdry (F : ∀ m, Chain (Quad m)) : ∀ m, pushBdry (pushBdry F) m = 0
  | 0 => rfl
  | 1 => by simp only [pushBdry, push4, liftC_zero, Finset.sum_const_zero]
  | m + 2 => by
    simp only [pushBdry, show ∀ j : Fin (m + 3),
        push4 j.succAboveOrderEmb (∑ i : Fin (m + 2), push4 i.succAboveOrderEmb (F m)) =
          ∑ i : Fin (m + 2), push4 (i.succAboveOrderEmb.trans j.succAboveOrderEmb) (F m) from
      fun j => by unfold push4; rw [liftC_sum]; exact Finset.sum_congr rfl fun i _ => push4_trans _ _ _]
    funext q; simp only [Finset.sum_apply, Pi.zero_apply]
    let G : Fin (m + 3) × Fin (m + 2) → ZMod 2 :=
      fun p => push4 (p.2.succAboveOrderEmb.trans p.1.succAboveOrderEmb) (F m) q
    rw [(Fintype.sum_prod_type G).symm,
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => p.2.castSucc < p.1) G).symm]
    have heq : (∑ p ∈ Finset.univ.filter (fun p => p.2.castSucc < p.1), G p) =
        ∑ p ∈ Finset.univ.filter (fun p => ¬ (p.2.castSucc < p.1)), G p := by
      refine Finset.sum_bij
        (fun p hp => (p.2.castSucc, ⟨p.1.val - 1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; have := p.1.isLt; omega⟩))
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; have : p.2.val < p.1.val := hp; show ¬ (p.1.val - 1 < p.2.val); omega)
        (fun p hp q hq h => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
          have h1 : p.2.val = q.2.val := congrArg (fun r => r.1.val) h
          have h2 : p.1.val - 1 = q.1.val - 1 := congrArg (fun r => r.2.val) h
          have : p.2.val < p.1.val := hp; have : q.2.val < q.1.val := hq; ext <;> omega)
        (fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; have : ¬ (r.2.val < r.1.val) := hr
          refine ⟨(r.2.succ, ⟨r.1.val, by have := r.2.isLt; omega⟩), ?_, by ext <;> simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; show r.1.val < r.2.val + 1; omega)
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; have : p.2.val < p.1.val := hp
          let j' : Fin (m + 2) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
          have hp1 : p.1 = j'.succ := Fin.ext (by simp only [Fin.val_succ, j']; omega)
          have hij : p.2 ≤ j' := by show p.2.val ≤ j'.val; simp only [j']; omega
          show push4 (p.2.succAboveOrderEmb.trans p.1.succAboveOrderEmb) (F m) q =
            push4 (j'.succAboveOrderEmb.trans p.2.castSucc.succAboveOrderEmb) (F m) q
          rw [hp1, succAboveOrderEmb_trans_of_le p.2 j' hij])
    rw [heq, zmod2_add_self]

/-! ## Nonemptiness and Augmentation Preservation -/

lemma isNonempty4_zero {m : ℕ} : IsNonempty4 (0 : Chain (Quad m)) := fun _ h => absurd rfl h
lemma isNonempty4_add {m : ℕ} {c₁ c₂ : Chain (Quad m)} (h₁ : IsNonempty4 c₁) (h₂ : IsNonempty4 c₂) :
    IsNonempty4 (c₁ + c₂) := fun q hq => by
  by_cases h : c₁ q = 0 <;> [exact h₂ q (by simpa [h] using hq); exact h₁ q h]
lemma isNonempty4_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Chain (Quad m))
    (hf : ∀ i ∈ s, IsNonempty4 (f i)) : IsNonempty4 (∑ i ∈ s, f i) := fun q hq => by
  by_contra hnot; apply hq; rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => by by_contra h; exact hnot (hf i hi q h)
lemma isNonempty4_swap4 {m : ℕ} {c : Chain (Quad m)} (hc : IsNonempty4 c) : IsNonempty4 (swap4 c) :=
  fun q hq => by have h := hc (q.2, q.1) hq; exact ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩
lemma isNonempty4_push4 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) {c : Chain (Quad n)}
    (hc : IsNonempty4 c) : IsNonempty4 (push4 f c) := fun q hq => by
  by_contra hnot; apply hq; simp only [push4, liftC]
  refine Finset.sum_eq_zero fun q' _ => ?_
  by_cases h1 : c q' = 0; · simp [h1]
  simp only [single, mul_ite, mul_one, mul_zero]; refine if_neg fun heq => hnot ?_
  have h := hc q' h1; rw [heq]; exact ⟨h.1.map, h.2.1.map, h.2.2.1.map, h.2.2.2.map⟩

private lemma cone1_nonempty {m : ℕ} (A B : VSet m) (h : cone1 A B ≠ 0) : B.Nonempty := by
  unfold cone1 at h; split_ifs at h with hA
  · rw [single] at h; split_ifs at h with heq <;> [exact heq ▸ Finset.insert_nonempty 0 A; exact absurd rfl h]
  · exact absurd rfl h
private lemma cone2_nonempty {m : ℕ} (p x : Pair m) (hp : p.1.Nonempty ∧ p.2.Nonempty)
    (h : cone2 (single p) x ≠ 0) : x.1.Nonempty ∧ x.2.Nonempty := by
  rw [show cone2 (single p) x =
      cone1 p.1 x.1 * single p.2 x.2 + aug1 p.1 * (single {0} x.1 * cone1 p.2 x.2) from by
    simp only [cone2, coneProd, liftC_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorC]] at h
  by_contra hnot; apply h
  have h1 : cone1 p.1 x.1 * single p.2 x.2 = 0 := by
    by_cases h1 : cone1 p.1 x.1 = 0; · rw [h1, zero_mul]
    by_cases h2 : x.2 = p.2; · exact absurd ⟨cone1_nonempty _ _ h1, h2 ▸ hp.2⟩ hnot
    rw [single, if_neg h2, mul_zero]
  have h2 : single ({0} : VSet m) x.1 * cone1 p.2 x.2 = 0 := by
    by_cases h2 : cone1 p.2 x.2 = 0; · rw [h2, mul_zero]
    by_cases h1 : x.1 = {0}; · exact absurd ⟨h1 ▸ Finset.singleton_nonempty 0, cone1_nonempty _ _ h2⟩ hnot
    rw [single, if_neg h1, zero_mul]
  rw [h1, h2, mul_zero, add_zero]
lemma isNonempty4_cone4 {m : ℕ} (c : Chain (Quad m)) (hc : IsNonempty4 c) : IsNonempty4 (cone4 c) := by
  intro q hq; by_contra hnot; apply hq; simp only [cone4, coneProd, liftC]
  refine Finset.sum_eq_zero fun q' _ => ?_
  by_cases hcq' : c q' = 0; · rw [hcq', zero_mul]
  have h := hc q' hcq'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorC]
  have h1 : cone2 (single q'.1) q.1 * single q'.2 q.2 = 0 := by
    by_cases hL : cone2 (single q'.1) q.1 = 0; · rw [hL, zero_mul]
    by_cases hR : q.2 = q'.2
    · have hx := cone2_nonempty q'.1 q.1 ⟨h.1, h.2.1⟩ hL; rw [hR] at hnot; exact absurd ⟨hx.1, hx.2, h.2.2.1, h.2.2.2⟩ hnot
    rw [single, if_neg hR, mul_zero]
  have h2 : single (({0}, {0}) : Pair m) q.1 * cone2 (single q'.2) q.2 = 0 := by
    by_cases hR : cone2 (single q'.2) q.2 = 0; · rw [hR, mul_zero]
    by_cases hL : q.1 = ({0}, {0})
    · have hx := cone2_nonempty q'.2 q.2 ⟨h.2.2.1, h.2.2.2⟩ hR; rw [hL] at hnot
      exact absurd ⟨Finset.singleton_nonempty 0, Finset.singleton_nonempty 0, hx.1, hx.2⟩ hnot
    rw [single, if_neg hL, zero_mul]
  rw [h1, h2, mul_zero, add_zero, mul_zero]
lemma aug4Sum_add {m : ℕ} (c₁ c₂ : Chain (Quad m)) : aug4Sum (c₁ + c₂) = aug4Sum c₁ + aug4Sum c₂ := by
  simp only [aug4Sum, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma aug4Sum_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Chain (Quad m)) :
    aug4Sum (∑ i ∈ s, f i) = ∑ i ∈ s, aug4Sum (f i) := by
  simp only [aug4Sum, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
lemma aug4Sum_swap4 {m : ℕ} (c : Chain (Quad m)) : aug4Sum (swap4 c) = aug4Sum c := by
  unfold aug4Sum swap4
  refine Fintype.sum_equiv (Equiv.prodComm (Pair m) (Pair m)) _ _ fun ⟨a, b⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, aug4, mul_comm (aug2 a)]
lemma aug4Sum_push4 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (c : Chain (Quad n)) :
    aug4Sum (push4 f c) = aug4Sum c := by
  simp only [aug4Sum, push4, liftC, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [show (∑ x : Quad m, c q * single (mapQuad f q) x * aug4 x) = c q * aug4 (mapQuad f q) from by
    simp only [single, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
  simp only [aug4, aug2, aug1, mapQuad, mapPair, Finset.card_map]
lemma aug4Sum_cone4 {m : ℕ} (c : Chain (Quad m)) : aug4Sum (cone4 c) = 0 := by
  have ha1 : ∀ A B : VSet m, cone1 A B * aug1 B = 0 := fun A B => by
    unfold cone1; split_ifs with hA
    · simp only [single, ite_mul, one_mul, zero_mul]; split_ifs with heq
      · rw [heq, aug1, if_neg (by rw [Finset.card_insert_of_notMem hA.2]; have := Finset.card_pos.mpr hA.1; omega)]
      · rfl
    · exact zero_mul _
  have ha2 : ∀ p x : Pair m, cone2 (single p) x * aug2 x = 0 := fun ⟨A, B⟩ ⟨X, Y⟩ => by
    simp only [cone2, coneProd, liftC_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorC, add_mul, aug2]
    rw [show cone1 A X * single B Y * (aug1 X * aug1 Y) = (cone1 A X * aug1 X) * (single B Y * aug1 Y) by
          simp only [mul_assoc, mul_left_comm], ha1, zero_mul, zero_add,
      show aug1 A * (single {0} X * cone1 B Y) * (aug1 X * aug1 Y) =
          (cone1 B Y * aug1 Y) * (aug1 A * single {0} X * aug1 X) by
          simp only [mul_assoc, mul_left_comm, mul_comm], ha1, zero_mul]
  simp only [aug4Sum, cone4, coneProd, liftC, Finset.sum_mul]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, tensorC, mul_add, add_mul, aug4]
  rw [show c q' * (cone2 (single q'.1) q.1 * single q'.2 q.2) * (aug2 q.1 * aug2 q.2) =
        (cone2 (single q'.1) q.1 * aug2 q.1) * (c q' * single q'.2 q.2 * aug2 q.2) by
        simp only [mul_assoc, mul_left_comm, mul_comm], ha2, zero_mul, zero_add,
    show c q' * (aug2 q'.1 * (single ({0}, {0}) q.1 * cone2 (single q'.2) q.2)) * (aug2 q.1 * aug2 q.2) =
        (cone2 (single q'.2) q.2 * aug2 q.2) * (c q' * aug2 q'.1 * single ({0}, {0}) q.1 * aug2 q.1) by
        simp only [mul_assoc, mul_left_comm, mul_comm], ha2, zero_mul]

/-! ## The Two Equivariant Diagonals `cartanL` and `cartanR` -/

def swap2Pow {m : ℕ} (r : ℕ) (c : Chain (Pair m)) : Chain (Pair m) := if r % 2 = 0 then c else swap2 c
def cartanLOn {m : ℕ} (i : ℕ) (X : VSet m) : Chain (Quad m) :=
  liftC (fun p => tensorC (diag2 0 p.1) (diag2 0 p.2)) (diag2 i X)
def cartanROn {m : ℕ} (i : ℕ) (X : VSet m) : Chain (Quad m) :=
  shuffle23 (liftC (fun p => ∑ r ∈ Finset.range (i + 1),
    tensorC (diag2 r p.1) (swap2Pow r (diag2 (i - r) p.2))) (diag2 0 X))
def cartanL (i m : ℕ) : Chain (Quad m) := cartanLOn i Finset.univ
def cartanR (i m : ℕ) : Chain (Quad m) := cartanROn i Finset.univ

lemma bdry2_swap2 {m : ℕ} (c : Chain (Pair m)) : bdry2 (swap2 c) = swap2 (bdry2 c) := by
  funext ⟨A, B⟩; simp only [bdry2, bdryProd, swap2, liftC, tensorC, Pi.add_apply, single]
  refine Fintype.sum_equiv (Equiv.prodComm (VSet m) (VSet m)) _ _ fun ⟨X, Y⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, mul_comm, add_comm]; rfl
lemma bdry2_swap2Pow {m : ℕ} (r : ℕ) (c : Chain (Pair m)) : bdry2 (swap2Pow r c) = swap2Pow r (bdry2 c) := by
  unfold swap2Pow; split_ifs <;> [rfl; exact bdry2_swap2 c]
lemma swap2_swap2Pow {m : ℕ} (r : ℕ) (c : Chain (Pair m)) : swap2 (swap2Pow r c) = swap2Pow (r + 1) c := by
  unfold swap2Pow; by_cases h : r % 2 = 0
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]; rfl

private def quadShuffleEquiv (m : ℕ) : Quad m ≃ Quad m :=
  ⟨fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)), fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)),
    fun _ => rfl, fun _ => rfl⟩

lemma bdry4_shuffle23 {m : ℕ} (c : Chain (Quad m)) : bdry4 (shuffle23 c) = shuffle23 (bdry4 c) := by
  funext ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩
  simp only [bdry4, bdry2, bdryProd, shuffle23, liftC_single, liftC, tensorC, Pi.add_apply, single]
  refine Fintype.sum_equiv (quadShuffleEquiv m) _ _ fun ⟨⟨X₁, X₂⟩, ⟨Y₁, Y₂⟩⟩ => ?_
  simp only [quadShuffleEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
  by_cases h1 : A₁ = X₁ <;> by_cases h2 : B₁ = X₂ <;> by_cases h3 : A₂ = Y₁ <;> by_cases h4 : B₂ = Y₂ <;>
    simp [h1, h2, h3, h4, add_assoc, add_left_comm, add_comm]

private lemma map_cupSetIn {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (X U : VSet n) (r : ℕ) :
    (X.filter fun x => x ∈ U ∨ blockIdx U x % 2 = r).map f.toEmbedding =
      (X.map f.toEmbedding).filter fun y => y ∈ U.map f.toEmbedding ∨ blockIdx (U.map f.toEmbedding) y % 2 = r := by
  ext y; simp only [Finset.mem_map, Finset.mem_filter, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨x, ⟨hxX, hx⟩, hxy⟩ => ⟨⟨x, hxX, hxy⟩, by
      rw [← hxy, blockIdx_map_emb]; exact hx.elim (fun h => Or.inl ⟨x, h, rfl⟩) Or.inr⟩,
    fun ⟨⟨x, hxX, hxy⟩, hy⟩ => ⟨x, ⟨hxX, by
      rw [← hxy, blockIdx_map_emb] at hy
      exact hy.elim (fun ⟨a, ha, heq⟩ => Or.inl (f.injective heq ▸ ha)) Or.inr⟩, hxy⟩⟩

lemma push2_diag2 {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (i : ℕ) (X : VSet n) :
    push2 f (diag2 i X) = diag2 i (X.map f.toEmbedding) := by
  simp only [push2, diag2, liftC_sum, liftC_single]
  refine Finset.sum_bij (fun U _ => U.map f.toEmbedding)
    (fun U hU => by
      rw [Finset.mem_powersetCard] at hU ⊢
      exact ⟨Finset.map_subset_map.mpr hU.1, by rw [Finset.card_map]; exact hU.2⟩)
    (fun _ _ _ _ h => Finset.map_inj.mp h)
    (fun U' hU' => by
      rw [Finset.mem_powersetCard] at hU'; let U := X.filter fun x => f x ∈ U'
      have hmap : U.map f.toEmbedding = U' := by
        ext y; simp only [U, Finset.mem_map, Finset.mem_filter, RelEmbedding.coe_toEmbedding]
        exact ⟨fun ⟨x, ⟨_, hfx⟩, hxy⟩ => hxy ▸ hfx, fun hy => by
          rcases Finset.mem_map.mp (hU'.1 hy) with ⟨x, hx, rfl⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩⟩
      refine ⟨U, Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
        by rw [← Finset.card_map f.toEmbedding, hmap]; exact hU'.2⟩, hmap⟩)
    (fun U _ => by congr 1; exact Prod.ext (map_cupSetIn f X U 0) (map_cupSetIn f X U 1))

lemma pushBdry_of_on {F : ∀ {m}, VSet m → Chain (Quad m)}
    (hnat : ∀ {n m} (f : Fin (n + 1) ↪o Fin (m + 1)) (X : VSet n),
      push4 f (F X) = F (X.map f.toEmbedding)) (m : ℕ) :
    pushBdry (fun _ => F Finset.univ) m = liftC F (bdry1 (Finset.univ : VSet m)) := by
  cases m with
  | zero => simp [pushBdry, bdry1]
  | succ m =>
    rw [pushBdry, bdry1, if_pos (by simp), liftC_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hnat, liftC_single]; congr 1
    ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase,
      RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply]
    exact ⟨fun ⟨x, hxy⟩ => ⟨hxy ▸ Fin.succAbove_ne k x, trivial⟩, fun ⟨hne, _⟩ => Fin.exists_succAbove_eq hne⟩
lemma push4_cartanLOn {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (i : ℕ) (X : VSet n) :
    push4 f (cartanLOn i X) = cartanLOn i (X.map f.toEmbedding) := by
  rw [cartanLOn, cartanLOn, ← push2_diag2]; unfold push4 push2; rw [liftC_comp, liftC_comp]
  exact liftC_congr (fun p => by
    rw [liftC_single]; exact (push4_tensorC f _ _).trans (by rw [push2_diag2, push2_diag2]; rfl)) _
lemma push4_cartanROn {n m : ℕ} (f : Fin (n + 1) ↪o Fin (m + 1)) (i : ℕ) (X : VSet n) :
    push4 f (cartanROn i X) = cartanROn i (X.map f.toEmbedding) := by
  have hsh : ∀ c : Chain (Quad n), push4 f (shuffle23 c) = shuffle23 (push4 f c) := fun c => by
    funext ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩; simp only [push4, shuffle23, liftC]
    refine Fintype.sum_equiv (quadShuffleEquiv n) _ _ fun ⟨⟨X₁, X₂⟩, ⟨Y₁, Y₂⟩⟩ => ?_
    simp only [quadShuffleEquiv, Equiv.coe_fn_mk, single, mapQuad, mapPair, Prod.mk.injEq]
    by_cases h1 : A₁ = X₁.map f.toEmbedding <;> by_cases h2 : B₁ = X₂.map f.toEmbedding <;>
      by_cases h3 : A₂ = Y₁.map f.toEmbedding <;> by_cases h4 : B₂ = Y₂.map f.toEmbedding <;>
      simp [h1, h2, h3, h4]
  have hsw : ∀ (r : ℕ) (c : Chain (Pair n)), push2 f (swap2Pow r c) = swap2Pow r (push2 f c) := fun r c => by
    unfold swap2Pow; split_ifs; · rfl
    funext ⟨A, B⟩; simp only [push2, swap2, liftC]
    refine Fintype.sum_equiv (Equiv.prodComm (VSet n) (VSet n)) _ _ fun ⟨X, Y⟩ => ?_
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, single, mapPair, Prod.mk.injEq, and_comm]
  rw [cartanROn, cartanROn, hsh, ← push2_diag2]; congr 1
  unfold push4 push2; rw [liftC_comp, liftC_comp]
  exact liftC_congr (fun p => by
    rw [liftC_single, liftC_sum]
    exact Finset.sum_congr rfl fun r _ => (push4_tensorC f _ _).trans (by rw [push2_diag2, hsw, push2_diag2]; rfl)) _
private lemma bdry4_liftC_diag2_zero {m : ℕ} (c : Chain (Pair m)) :
    bdry4 (liftC (fun p => tensorC (diag2 0 p.1) (diag2 0 p.2)) c) =
      liftC (fun p => tensorC (diag2 0 p.1) (diag2 0 p.2)) (bdry2 c) := by
  have h1 : ∀ p : Pair m, bdry4 (tensorC (diag2 0 p.1) (diag2 0 p.2)) =
      liftC (fun q => tensorC (diag2 0 q.1) (diag2 0 q.2)) (bdry2 (single p)) := fun p => by
    rw [bdry4, bdryProd_tensorC,
      show liftC (fun q => bdry2 (single q)) (diag2 0 p.1) = bdry2 (diag2 0 p.1) from liftC_liftC_single _ _,
      show liftC (fun q => bdry2 (single q)) (diag2 0 p.2) = bdry2 (diag2 0 p.2) from liftC_liftC_single _ _,
      bdry2_diag2_zero, bdry2_diag2_zero, bdry2, bdryProd, liftC_single, liftC_add,
      liftC_tensorC, liftC_tensorC, liftC_single, liftC_single]
  rw [show bdry4 (liftC (fun p => tensorC (diag2 0 p.1) (diag2 0 p.2)) c) =
        liftC (fun p => bdry4 (tensorC (diag2 0 p.1) (diag2 0 p.2))) c from
          by unfold bdry4 bdryProd; exact liftC_comp _ _ _,
    liftC_congr h1, ← liftC_comp,
    show liftC (fun p => bdry2 (single p)) c = bdry2 c from liftC_liftC_single _ _]
lemma bdry4_cartanL_zero (m : ℕ) : bdry4 (cartanL 0 m) = pushBdry (cartanL 0) m := by
  change bdry4 (cartanLOn 0 Finset.univ) = pushBdry (fun _ => cartanLOn 0 Finset.univ) m
  rw [pushBdry_of_on (fun f X => push4_cartanLOn f 0 X), cartanLOn, bdry4_liftC_diag2_zero,
    bdry2_diag2_zero, liftC_comp]; rfl
lemma bdry4_cartanL_succ (i m : ℕ) :
    bdry4 (cartanL (i + 1) m) + pushBdry (cartanL (i + 1)) m = cartanL i m + swap4 (cartanL i m) := by
  let F : Pair m → Chain (Quad m) := fun p => tensorC (diag2 0 p.1) (diag2 0 p.2)
  change bdry4 (cartanLOn (i + 1) Finset.univ) + pushBdry (fun _ => cartanLOn (i + 1) Finset.univ) m =
    cartanLOn i Finset.univ + swap4 (cartanLOn i Finset.univ)
  rw [pushBdry_of_on (fun f X => push4_cartanLOn f (i + 1) X)]
  have hpu : liftC (fun X => cartanLOn (i + 1) X) (bdry1 (Finset.univ : VSet m)) =
      liftC F (liftC (diag2 (i + 1)) (bdry1 Finset.univ)) := (liftC_comp F (diag2 (i + 1)) _).symm
  have hsw : swap4 (cartanLOn i (Finset.univ : VSet m)) = liftC F (swap2 (diag2 i Finset.univ)) := by
    funext ⟨p₁, p₂⟩; simp only [cartanLOn, F, swap4, swap2, liftC, tensorC]
    refine Fintype.sum_equiv (Equiv.prodComm (VSet m) (VSet m)) _ _ fun ⟨A, B⟩ => ?_
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, mul_comm (diag2 0 B p₁)]
  rw [cartanLOn, bdry4_liftC_diag2_zero, hpu, hsw, ← liftC_add F, bdry2_diag2_succ, liftC_add F]; rfl
lemma bdry4_cartanR_zero (m : ℕ) : bdry4 (cartanR 0 m) = pushBdry (cartanR 0) m := by
  let F : Pair m → Chain (Quad m) := fun p => tensorC (diag2 0 p.1) (diag2 0 p.2)
  have hR0 : ∀ X : VSet m, cartanROn 0 X = shuffle23 (liftC F (diag2 0 X)) := fun X => by
    simp only [cartanROn, F, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      swap2Pow, Nat.zero_mod, ↓reduceIte]
  change bdry4 (cartanROn 0 Finset.univ) = pushBdry (fun _ => cartanROn 0 Finset.univ) m
  rw [pushBdry_of_on (fun f X => push4_cartanROn f 0 X), hR0, bdry4_shuffle23]
  have hsh : liftC (fun X => cartanROn 0 X) (bdry1 (Finset.univ : VSet m)) =
      shuffle23 (liftC F (liftC (diag2 0) (bdry1 Finset.univ))) := by
    funext q; simp only [liftC, hR0, shuffle23, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [hsh]; congr 1; rw [bdry4_liftC_diag2_zero, bdry2_diag2_zero]

lemma bdry4_cartanR_succ (i m : ℕ) :
    bdry4 (cartanR (i + 1) m) + pushBdry (cartanR (i + 1)) m = cartanR i m + swap4 (cartanR i m) := by
  change bdry4 (cartanROn (i + 1) Finset.univ) + pushBdry (fun _ => cartanROn (i + 1) Finset.univ) m =
    cartanROn i Finset.univ + swap4 (cartanROn i Finset.univ)
  rw [pushBdry_of_on (fun f X => push4_cartanROn f (i + 1) X), cartanROn, cartanROn, bdry4_shuffle23]
  let M (j : ℕ) (p : Pair m) : Chain (Quad m) :=
    ∑ r ∈ Finset.range (j + 1), tensorC (diag2 r p.1) (swap2Pow r (diag2 (j - r) p.2))
  have hpush : liftC (fun X => cartanROn (i + 1) X) (bdry1 (Finset.univ : VSet m)) =
      shuffle23 (liftC (M (i + 1)) (liftC (diag2 0) (bdry1 Finset.univ))) := by
    funext q; simp only [cartanROn, M, shuffle23, liftC, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hsw : swap4 (shuffle23 (liftC (M i) (diag2 0 (Finset.univ : VSet m)))) =
      shuffle23 (liftC (fun p => ∑ r ∈ Finset.range (i + 1),
        tensorC (swap2 (diag2 r p.1)) (swap2Pow (r + 1) (diag2 (i - r) p.2))) (diag2 0 Finset.univ)) := by
    funext ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩
    simp only [swap4, shuffle23, liftC, M, Finset.sum_apply, tensorC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by rw [← swap2_swap2Pow]; rfl
  rw [hpush, hsw, show ∀ c₁ c₂ : Chain (Quad m), shuffle23 c₁ + shuffle23 c₂ = shuffle23 (c₁ + c₂) from fun _ _ => rfl,
    show ∀ c₁ c₂ : Chain (Quad m), shuffle23 c₁ + shuffle23 c₂ = shuffle23 (c₁ + c₂) from fun _ _ => rfl]
  congr 1
  have hL2 : liftC (M (i + 1)) (bdry2 (diag2 0 (Finset.univ : VSet m))) =
      liftC (fun p => liftC (M (i + 1)) (bdry2 (single p))) (diag2 0 Finset.univ) := by
    have hb : bdry2 (diag2 0 (Finset.univ : VSet m)) =
        liftC (fun p => bdry2 (single p)) (diag2 0 Finset.univ) := (liftC_liftC_single _ _).symm
    rw [hb, liftC_comp]
  rw [← bdry2_diag2_zero,
    show bdry4 (liftC (M (i + 1)) (diag2 0 Finset.univ)) = liftC (fun p => bdry4 (M (i + 1) p)) (diag2 0 Finset.univ) from
      by unfold bdry4 bdryProd; exact liftC_comp _ _ _,
    hL2, ← liftC_fun_add, ← liftC_fun_add]
  refine liftC_congr (fun ⟨A, B⟩ => ?_) _
  rw [show bdry4 (M (i + 1) (A, B)) = ∑ r ∈ Finset.range (i + 2),
        bdryProd (fun p => bdry2 (single p)) (fun p => bdry2 (single p))
          (tensorC (diag2 r A) (swap2Pow r (diag2 (i + 1 - r) B))) from bdryProd_sum _ _ _ _,
    show liftC (M (i + 1)) (bdry2 (single (A, B))) =
        liftC (M (i + 1)) (tensorC (bdry1 A) (single B)) +
        liftC (M (i + 1)) (tensorC (single A) (bdry1 B)) from by
      rw [bdry2, bdryProd, liftC_single, liftC_add]]
  have hlinL : liftC (M (i + 1)) (tensorC (bdry1 A) (single B)) =
      ∑ r ∈ Finset.range (i + 2), tensorC (liftC (diag2 r) (bdry1 A)) (swap2Pow r (diag2 (i + 1 - r) B)) := by
    funext q; simp only [M, liftC, tensorC, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun X _ => by
      simp only [single, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
  have hlinR : liftC (M (i + 1)) (tensorC (single A) (bdry1 B)) =
      ∑ r ∈ Finset.range (i + 2), tensorC (diag2 r A) (swap2Pow r (liftC (diag2 (i + 1 - r)) (bdry1 B))) := by
    funext ⟨p₁, p₂⟩; simp only [M, liftC, tensorC, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ Y : VSet m, (∑ X : VSet m, single A X * bdry1 B Y * (diag2 r X p₁ * swap2Pow r (diag2 (i + 1 - r) Y) p₂)) =
        diag2 r A p₁ * (bdry1 B Y * swap2Pow r (diag2 (i + 1 - r) Y) p₂) := fun Y => by
      simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_left_comm]
    rw [Finset.sum_congr rfl fun Y _ => hinner Y, ← Finset.mul_sum]
    unfold swap2Pow; split_ifs <;> simp only [swap2, liftC]
  rw [hlinL, hlinR, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ r ∈ Finset.range (i + 2),
      bdryProd (fun p => bdry2 (single p)) (fun p => bdry2 (single p))
          (tensorC (diag2 r A) (swap2Pow r (diag2 (i + 1 - r) B))) +
        (tensorC (liftC (diag2 r) (bdry1 A)) (swap2Pow r (diag2 (i + 1 - r) B)) +
          tensorC (diag2 r A) (swap2Pow r (liftC (diag2 (i + 1 - r)) (bdry1 B)))) =
      (if r = 0 then 0 else tensorC (diag2 (r - 1) A + swap2 (diag2 (r - 1) A)) (swap2Pow r (diag2 (i + 1 - r) B))) +
      (if r = i + 1 then 0 else tensorC (diag2 r A) (swap2Pow r (diag2 (i - r) B + swap2 (diag2 (i - r) B)))) := by
    intro r hr
    rw [bdryProd_tensorC, show liftC (fun p => bdry2 (single p)) (diag2 r A) = bdry2 (diag2 r A) from liftC_liftC_single _ _,
      show liftC (fun p => bdry2 (single p)) (swap2Pow r (diag2 (i + 1 - r) B)) = bdry2 (swap2Pow r (diag2 (i + 1 - r) B)) from liftC_liftC_single _ _,
      bdry2_swap2Pow]
    have hL : tensorC (bdry2 (diag2 r A)) (swap2Pow r (diag2 (i + 1 - r) B)) +
        tensorC (liftC (diag2 r) (bdry1 A)) (swap2Pow r (diag2 (i + 1 - r) B)) =
        if r = 0 then 0 else tensorC (diag2 (r - 1) A + swap2 (diag2 (r - 1) A)) (swap2Pow r (diag2 (i + 1 - r) B)) := by
      rw [← tensorC_add_left]; cases r with
      | zero =>
        rw [if_pos rfl, bdry2_diag2_zero,
          show liftC (diag2 0) (bdry1 A) + liftC (diag2 0) (bdry1 A) = 0 from funext fun _ => zmod2_add_self _,
          tensorC_zero_left]
      | succ r' => rw [if_neg (Nat.succ_ne_zero r'), bdry2_diag2_succ]; rfl
    have hR : tensorC (diag2 r A) (swap2Pow r (bdry2 (diag2 (i + 1 - r) B))) +
        tensorC (diag2 r A) (swap2Pow r (liftC (diag2 (i + 1 - r)) (bdry1 B))) =
        if r = i + 1 then 0 else tensorC (diag2 r A) (swap2Pow r (diag2 (i - r) B + swap2 (diag2 (i - r) B))) := by
      rw [← tensorC_add_right, show ∀ c₁ c₂ : Chain (Pair m), swap2Pow r c₁ + swap2Pow r c₂ = swap2Pow r (c₁ + c₂) from
        fun _ _ => by unfold swap2Pow; split_ifs <;> rfl]
      by_cases htop : r = i + 1
      · subst htop; rw [if_pos rfl, Nat.sub_self, bdry2_diag2_zero,
          show liftC (diag2 0) (bdry1 B) + liftC (diag2 0) (bdry1 B) = 0 from funext fun _ => zmod2_add_self _,
          show swap2Pow (i + 1) (0 : Chain (Pair m)) = 0 from by unfold swap2Pow; split_ifs <;> rfl, tensorC_zero_right]
      · rw [if_neg htop, show i + 1 - r = (i - r) + 1 from by rw [Finset.mem_range] at hr; omega, bdry2_diag2_succ]
    funext q; simp only [Pi.add_apply]
    have hLq := congrFun hL q; have hRq := congrFun hR q; simp only [Pi.add_apply] at hLq hRq
    rw [← hLq, ← hRq]; simp only [add_assoc, add_left_comm, add_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    show (∑ r ∈ Finset.range (i + 2),
        if r = 0 then (0 : Chain (Quad m)) else tensorC (diag2 (r - 1) A + swap2 (diag2 (r - 1) A)) (swap2Pow r (diag2 (i + 1 - r) B))) =
      ∑ r ∈ Finset.range (i + 1), tensorC (diag2 r A + swap2 (diag2 r A)) (swap2Pow (r + 1) (diag2 (i - r) B)) from by
        rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
        exact Finset.sum_congr rfl fun r _ => by rw [Nat.succ_sub_succ],
    show (∑ r ∈ Finset.range (i + 2),
        if r = i + 1 then (0 : Chain (Quad m)) else tensorC (diag2 r A) (swap2Pow r (diag2 (i - r) B + swap2 (diag2 (i - r) B)))) =
      ∑ r ∈ Finset.range (i + 1), tensorC (diag2 r A) (swap2Pow r (diag2 (i - r) B + swap2 (diag2 (i - r) B))) from by
        rw [Finset.sum_range_succ, if_pos rfl, add_zero]
        exact Finset.sum_congr rfl fun r hr => if_neg (by rw [Finset.mem_range] at hr; omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tensorC_add_left, show swap2Pow r (diag2 (i - r) B + swap2 (diag2 (i - r) B)) =
      swap2Pow r (diag2 (i - r) B) + swap2Pow (r + 1) (diag2 (i - r) B) from by
        rw [← swap2_swap2Pow]; unfold swap2Pow; split_ifs <;> rfl, tensorC_add_right]
  funext q; simp only [Pi.add_apply]
  set U := tensorC (diag2 r A) (swap2Pow (r + 1) (diag2 (i - r) B)) q
  set V := tensorC (swap2 (diag2 r A)) (swap2Pow (r + 1) (diag2 (i - r) B)) q
  set W := tensorC (diag2 r A) (swap2Pow r (diag2 (i - r) B)) q
  calc U + V + (W + U) = (U + U) + (W + V) := by simp only [add_assoc, add_left_comm, add_comm]
    _ = W + V := by rw [zmod2_add_self, zero_add]
lemma cartanL_zero_zero : cartanL 0 0 = cartanR 0 0 := by
  have hu : (Finset.univ : VSet 0) = {0} := by ext x; fin_cases x; simp
  rw [cartanL, cartanR, cartanLOn, cartanROn, hu, diag2_zero_singleton, liftC_single, liftC_single,
    Finset.range_one, Finset.sum_singleton, Nat.sub_zero, swap2Pow, if_pos rfl, diag2_zero_singleton, tensorC_single]
  funext ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩; simp only [shuffle23, single, Prod.mk.injEq]
  by_cases h1 : A₁ = {0} <;> by_cases h2 : B₁ = {0} <;> by_cases h3 : A₂ = {0} <;> by_cases h4 : B₂ = {0} <;> simp [h1, h2, h3, h4]

/-! ## Cardinality Support of `cartanL` and `cartanR` -/
lemma card_cupASetIn_add_cupBSetIn {m : ℕ} (X U : VSet m) (hU : U ⊆ X) :
    (cupASetIn X U).card + (cupBSetIn X U).card = X.card + U.card := by
  rw [← Finset.card_union_add_card_inter]
  have hun : cupASetIn X U ∪ cupBSetIn X U = X := by
    ext x; simp only [Finset.mem_union, cupASetIn, cupBSetIn, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hx => by
      by_cases h : x ∈ U <;> [exact Or.inl ⟨hx, Or.inl h⟩;
        (rcases Nat.mod_two_eq_zero_or_one (blockIdx U x) with h0 | h1 <;>
          [exact Or.inl ⟨hx, Or.inr h0⟩; exact Or.inr ⟨hx, Or.inr h1⟩])]⟩
  have hin : cupASetIn X U ∩ cupBSetIn X U = U := by
    ext x; simp only [Finset.mem_inter, cupASetIn, cupBSetIn, Finset.mem_filter]
    exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ => by by_cases h : x ∈ U; exact h; have := h1.resolve_left h; have := h2.resolve_left h; omega,
      fun hx => ⟨⟨hU hx, Or.inl hx⟩, ⟨hU hx, Or.inl hx⟩⟩⟩
  rw [hun, hin]
lemma diag2_card_sum {m : ℕ} (i : ℕ) (X : VSet m) (p : Pair m) (hp : diag2 i X p ≠ 0) :
    p.1.card + p.2.card = X.card + (i + 1) := by
  by_contra hne; apply hp; simp only [diag2, Finset.sum_apply, single]
  refine Finset.sum_eq_zero fun U hU => if_neg fun heq => hne ?_
  rw [Finset.mem_powersetCard] at hU; rw [heq, card_cupASetIn_add_cupBSetIn X U hU.1, hU.2]
lemma isNonempty4_cartanL (i m : ℕ) : IsNonempty4 (cartanL i m) := fun ⟨p₁, p₂⟩ hq => by
  by_contra hnot; apply hq; simp only [cartanL, cartanLOn, liftC, tensorC]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h1 : diag2 i Finset.univ p = 0; · simp [h1]
  by_cases h2 : diag2 0 p.1 p₁ = 0; · simp [h2]
  by_cases h3 : diag2 0 p.2 p₂ = 0; · simp [h3]
  have hp1 := diag2_nonempty 0 p.1 p₁ h2; have hp2 := diag2_nonempty 0 p.2 p₂ h3
  exact absurd ⟨hp1.1, hp1.2, hp2.1, hp2.2⟩ hnot
lemma isNonempty4_cartanR (i m : ℕ) : IsNonempty4 (cartanR i m) := fun ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩ hq => by
  by_contra hnot; apply hq; simp only [cartanR, cartanROn, shuffle23, liftC, Finset.sum_apply, tensorC]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases h0 : diag2 0 Finset.univ p = 0; · simp [h0]
  rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h1 : diag2 r p.1 (A₁, A₂) = 0; · simp [h1]
  by_cases h2 : swap2Pow r (diag2 (i - r) p.2) (B₁, B₂) = 0; · simp [h2]
  have hp1 := diag2_nonempty r p.1 (A₁, A₂) h1
  have hp2 : B₁.Nonempty ∧ B₂.Nonempty := by
    unfold swap2Pow at h2; split_ifs at h2
    · exact diag2_nonempty (i - r) p.2 (B₁, B₂) h2
    · have := diag2_nonempty (i - r) p.2 (B₂, B₁) h2; exact ⟨this.2, this.1⟩
  exact absurd ⟨hp1.1, hp2.1, hp1.2, hp2.2⟩ hnot
private lemma aug4_cards_one {m : ℕ} {A₁ B₁ A₂ B₂ : VSet m} (h : aug4 ((A₁, B₁), (A₂, B₂)) ≠ 0) :
    A₁.card = 1 ∧ B₁.card = 1 ∧ A₂.card = 1 ∧ B₂.card = 1 := by
  unfold aug4 aug2 aug1 at h; split_ifs at h <;> simp_all
lemma aug4Sum_cartanL {i m : ℕ} (h : 0 < m + i) : aug4Sum (cartanL i m) = 0 := by
  refine Finset.sum_eq_zero fun ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩ _ => ?_
  by_cases haug : aug4 ((A₁, B₁), (A₂, B₂)) = 0; · rw [haug, mul_zero]
  have hcards := aug4_cards_one haug
  rw [show cartanL i m ((A₁, B₁), (A₂, B₂)) = 0 from by
    simp only [cartanL, cartanLOn, liftC, tensorC]; refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h1 : diag2 i Finset.univ p = 0; · simp [h1]
    by_cases h2 : diag2 0 p.1 (A₁, B₁) = 0; · simp [h2]
    by_cases h3 : diag2 0 p.2 (A₂, B₂) = 0; · simp [h3]
    have c1 := diag2_card_sum i Finset.univ p h1
    have c2 : A₁.card + B₁.card = p.1.card + 1 := diag2_card_sum 0 p.1 (A₁, B₁) h2
    have c3 : A₂.card + B₂.card = p.2.card + 1 := diag2_card_sum 0 p.2 (A₂, B₂) h3
    simp only [Finset.card_univ, Fintype.card_fin] at c1; omega, zero_mul]
lemma aug4Sum_cartanR {i m : ℕ} (h : 0 < m + i) : aug4Sum (cartanR i m) = 0 := by
  refine Finset.sum_eq_zero fun ⟨⟨A₁, B₁⟩, ⟨A₂, B₂⟩⟩ _ => ?_
  by_cases haug : aug4 ((A₁, B₁), (A₂, B₂)) = 0; · rw [haug, mul_zero]
  have hcards := aug4_cards_one haug
  rw [show cartanR i m ((A₁, B₁), (A₂, B₂)) = 0 from by
    simp only [cartanR, cartanROn, shuffle23, liftC, Finset.sum_apply, tensorC]
    refine Finset.sum_eq_zero fun p _ => ?_
    by_cases h0 : diag2 0 Finset.univ p = 0; · simp [h0]
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun r hr => ?_; rw [Finset.mem_range] at hr
    by_cases h1 : diag2 r p.1 (A₁, A₂) = 0; · simp [h1]
    by_cases h2 : swap2Pow r (diag2 (i - r) p.2) (B₁, B₂) = 0; · simp [h2]
    have c0 := diag2_card_sum 0 Finset.univ p h0
    have c1 : A₁.card + A₂.card = p.1.card + (r + 1) := diag2_card_sum r p.1 (A₁, A₂) h1
    have c2 : B₁.card + B₂.card = p.2.card + (i - r + 1) := by
      unfold swap2Pow at h2; split_ifs at h2
      · exact diag2_card_sum (i - r) p.2 (B₁, B₂) h2
      · have htmp : B₂.card + B₁.card = p.2.card + (i - r + 1) := diag2_card_sum (i - r) p.2 (B₂, B₁) h2; omega
    simp only [Finset.card_univ, Fintype.card_fin] at c0; omega, zero_mul]

end SymmetryPhysics.Topology.GeometricBordism.CartanDiagonals
