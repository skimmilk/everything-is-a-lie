/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.CartanDiagonals

/-!
# The Cartan Formula for Simplicial Steenrod Squares

This module proves the Cartan formula
`Sq^k (x ⌣ y) = ∑_{r = 0}^k Sq^r x ⌣ Sq^{k - r} y`
for simplicial Steenrod squares on mod-2 cohomology of any `SimplicialFaceComplex`.

The proof constructs explicit `ℤ/2`-equivariant chain homotopies `cartanH i m` between
the two equivariant 4-fold diagonals `cartanL i m` and `cartanR i m` of
`CartanDiagonals.lean` by double induction on `(i, m)` using the contracting homotopy
`cone4` of `SimplexChainHomotopy.lean`, then evaluates the homotopy on cocycles `a, b`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SimplexChainHomotopy
open SymmetryPhysics.Topology.GeometricBordism.CartanDiagonals

universe u

/-! ## Equivariant Chain Homotopy `cartanH` Between `cartanL` and `cartanR` -/

def cartanH0 : ∀ m, Chain (Quad m)
  | 0 => 0
  | m + 1 => cone4 (cartanL 0 (m + 1) + cartanR 0 (m + 1) +
      ∑ k : Fin (m + 2), push4 k.succAboveOrderEmb (cartanH0 m))
def cartanHStep (i' : ℕ) (prev : ∀ m, Chain (Quad m)) : ∀ m, Chain (Quad m)
  | 0 => cone4 (cartanL (i' + 1) 0 + cartanR (i' + 1) 0 + (prev 0 + swap4 (prev 0)))
  | m + 1 => cone4 (cartanL (i' + 1) (m + 1) + cartanR (i' + 1) (m + 1) +
      (prev (m + 1) + swap4 (prev (m + 1))) +
      ∑ k : Fin (m + 2), push4 k.succAboveOrderEmb (cartanHStep i' prev m))
/-- Explicit acyclic-models `ℤ/2`-equivariant chain homotopies `H_i(m)` between
`cartanL i m` and `cartanR i m`. -/
def cartanH : (i m : ℕ) → Chain (Quad m)
  | 0 => cartanH0
  | i' + 1 => cartanHStep i' (cartanH i')
private lemma zmod2_reassoc8 (a1 b1 c1 a2 b2 c2 p1 p2 : ZMod 2) :
    (a1 + b1 + c1) + (a2 + b2 + c2) + (p1 + p2) =
      (a1 + a2) + (b1 + b2) + (p1 + p2) + (c1 + c2) := by
  simp only [add_left_comm, add_comm]
lemma cartanH_props : ∀ i m : ℕ,
    IsNonempty4 (cartanH i m) ∧ aug4Sum (cartanH i m) = 0 ∧
      match i with
      | 0 => bdry4 (cartanH 0 m) + pushBdry (cartanH 0) m = cartanL 0 m + cartanR 0 m
      | i' + 1 => bdry4 (cartanH (i' + 1) m) + pushBdry (cartanH (i' + 1)) m =
          cartanL (i' + 1) m + cartanR (i' + 1) m + (cartanH i' m + swap4 (cartanH i' m))
  | 0, 0 => ⟨isNonempty4_zero, by simp [cartanH, cartanH0, aug4Sum], by
      simp only [cartanH, cartanH0, pushBdry, bdry4, bdryProd, liftC_zero, add_zero, cartanL_zero_zero]
      funext q; exact (zmod2_add_self _).symm⟩
  | 0, m + 1 => by
      have ihm := cartanH_props 0 m
      set D := cartanL 0 (m + 1) + cartanR 0 (m + 1) + pushBdry (cartanH 0) (m + 1)
      have hneD : IsNonempty4 D :=
        isNonempty4_add (isNonempty4_add (isNonempty4_cartanL 0 (m + 1)) (isNonempty4_cartanR 0 (m + 1)))
          (isNonempty4_sum _ _ fun k _ => isNonempty4_push4 _ ihm.1)
      have haugD : aug4Sum D = 0 := by
        rw [aug4Sum_add, aug4Sum_add, aug4Sum_cartanL (by omega), aug4Sum_cartanR (by omega),
          pushBdry, aug4Sum_sum, Finset.sum_eq_zero fun k _ => by rw [aug4Sum_push4, ihm.2.1],
          add_zero, add_zero]
      have hbdD : bdry4 D = 0 := by
        simp only [D, bdry4, bdryProd_add]
        change bdry4 (cartanL 0 (m + 1)) + bdry4 (cartanR 0 (m + 1)) + bdry4 (pushBdry (cartanH 0) (m + 1)) = 0
        rw [bdry4_cartanL_zero, bdry4_cartanR_zero, bdry4_pushBdry]
        have hstep : pushBdry (fun k => bdry4 (cartanH 0 k)) (m + 1) =
            pushBdry (cartanL 0) (m + 1) + pushBdry (cartanR 0) (m + 1) +
              pushBdry (pushBdry (cartanH 0)) (m + 1) := by
          rw [pushBdry, pushBdry, pushBdry, pushBdry, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : bdry4 (cartanH 0 m) = cartanL 0 m + cartanR 0 m + pushBdry (cartanH 0) m := by
            funext q; exact zmod2_eq_of_add3_eq_zero (by
              have := congrFun ihm.2.2 q; simp only [Pi.add_apply] at this
              calc bdry4 (cartanH 0 m) q + (cartanL 0 m q + cartanR 0 m q) + pushBdry (cartanH 0) m q
                  = (bdry4 (cartanH 0 m) q + pushBdry (cartanH 0) m q) + (cartanL 0 m q + cartanR 0 m q) := by
                    simp only [add_assoc, add_left_comm, add_comm]
                _ = 0 := by rw [this, zmod2_add_self])
          rw [h1]; simp only [push4, liftC_add]
        rw [hstep, pushBdry_pushBdry, add_zero]
        funext q; simp only [Pi.add_apply, Pi.zero_apply]
        exact zmod2_add_self (pushBdry (cartanL 0) (m + 1) q + pushBdry (cartanR 0) (m + 1) q)
      have hH : cartanH 0 (m + 1) = cone4 D := rfl
      refine ⟨hH ▸ isNonempty4_cone4 D hneD, hH ▸ aug4Sum_cone4 D, ?_⟩
      have hhom := cone4_homotopy_eq D hneD haugD
      rw [hbdD, show cone4 (0 : Chain (Quad (m + 1))) = 0 from liftC_zero _, add_zero] at hhom
      rw [hH, hhom]
      funext q; simp only [D, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
  | i' + 1, m => by
      have ihi := cartanH_props i' m
      have hsw_bd : ∀ c : Chain (Quad m), bdry4 (swap4 c) = swap4 (bdry4 c) := fun c => by
        funext ⟨p₁, p₂⟩; simp only [bdry4, bdryProd, swap4, liftC, tensorC, Pi.add_apply, single]
        refine Fintype.sum_equiv (Equiv.prodComm (Pair m) (Pair m)) _ _ fun ⟨a, b⟩ => ?_
        simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, mul_comm, add_comm]; rfl
      set D := cartanL (i' + 1) m + cartanR (i' + 1) m + (cartanH i' m + swap4 (cartanH i' m)) +
        pushBdry (cartanH (i' + 1)) m
      have hH : cartanH (i' + 1) m = cone4 D := by
        cases m with
        | zero => simp [cartanH, cartanHStep, D, pushBdry]
        | succ m' => rfl
      have hneP : IsNonempty4 (pushBdry (cartanH (i' + 1)) m) := by
        cases m with
        | zero => exact isNonempty4_zero
        | succ m' => exact isNonempty4_sum _ _ fun k _ => isNonempty4_push4 _ (cartanH_props (i' + 1) m').1
      have haugP : aug4Sum (pushBdry (cartanH (i' + 1)) m) = 0 := by
        cases m with
        | zero => simp [pushBdry, aug4Sum]
        | succ m' =>
          rw [pushBdry, aug4Sum_sum]
          exact Finset.sum_eq_zero fun k _ => by rw [aug4Sum_push4, (cartanH_props (i' + 1) m').2.1]
      have hneD : IsNonempty4 D :=
        isNonempty4_add (isNonempty4_add (isNonempty4_add (isNonempty4_cartanL _ _) (isNonempty4_cartanR _ _))
          (isNonempty4_add ihi.1 (isNonempty4_swap4 ihi.1))) hneP
      have haugD : aug4Sum D = 0 := by
        rw [aug4Sum_add, aug4Sum_add, aug4Sum_add, aug4Sum_add, aug4Sum_cartanL (by omega),
          aug4Sum_cartanR (by omega), aug4Sum_swap4, haugP, add_zero, add_zero, zero_add, zmod2_add_self]
      have hbd_hi : bdry4 (cartanH i' m) + swap4 (bdry4 (cartanH i' m)) =
          (cartanL i' m + swap4 (cartanL i' m)) + (cartanR i' m + swap4 (cartanR i' m)) +
            (pushBdry (cartanH i') m + swap4 (pushBdry (cartanH i') m)) := by
        have h1 : ∀ (x : Chain (Quad m)), (x + swap4 x) + swap4 (x + swap4 x) = 0 := fun x => by
          funext q; simp only [Pi.add_apply, swap4, Pi.zero_apply]
          calc x q + x (q.2, q.1) + (x (q.2, q.1) + x q) = (x q + x q) + (x (q.2, q.1) + x (q.2, q.1)) := by
                simp only [add_assoc, add_left_comm, add_comm]
            _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
        have heq := ihi.2.2
        cases i' with
        | zero =>
          funext q; have hq := congrFun heq q; have hq' := congrFun heq (q.2, q.1)
          simp only [Pi.add_apply, swap4] at hq hq' ⊢
          have hA : bdry4 (cartanH 0 m) q = cartanL 0 m q + cartanR 0 m q + pushBdry (cartanH 0) m q :=
            zmod2_eq_of_add3_eq_zero (by rw [← hq]; simp only [add_left_comm, add_comm, zmod2_add_self, add_zero])
          have hB : bdry4 (cartanH 0 m) (q.2, q.1) = cartanL 0 m (q.2, q.1) + cartanR 0 m (q.2, q.1) + pushBdry (cartanH 0) m (q.2, q.1) :=
            zmod2_eq_of_add3_eq_zero (by rw [← hq']; simp only [add_left_comm, add_comm, zmod2_add_self, add_zero])
          rw [hA, hB]; simp only [add_assoc, add_left_comm]
        | succ i'' =>
          have h0 := h1 (cartanH i'' m)
          funext q; have hq := congrFun heq q; have hq' := congrFun heq (q.2, q.1); have h0q := congrFun h0 q
          simp only [Pi.add_apply, swap4, Pi.zero_apply] at hq hq' h0q ⊢
          set L1 := bdry4 (cartanH (i'' + 1) m) q; set L2 := bdry4 (cartanH (i'' + 1) m) (q.2, q.1)
          set P1 := pushBdry (cartanH (i'' + 1)) m q; set P2 := pushBdry (cartanH (i'' + 1)) m (q.2, q.1)
          set A1 := cartanL (i'' + 1) m q; set A2 := cartanL (i'' + 1) m (q.2, q.1)
          set B1 := cartanR (i'' + 1) m q; set B2 := cartanR (i'' + 1) m (q.2, q.1)
          set C1 := cartanH i'' m q + cartanH i'' m (q.2, q.1)
          set C2 := cartanH i'' m (q.2, q.1) + cartanH i'' m (q.1, q.2)
          have hsum := congrArg₂ (· + ·) hq hq'
          calc L1 + L2 = (L1 + L2) + (P1 + P1) + (P2 + P2) := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
            _ = (L1 + P1) + (L2 + P2) + (P1 + P2) := by simp only [add_assoc, add_left_comm, add_comm]
            _ = (A1 + B1 + C1) + (A2 + B2 + C2) + (P1 + P2) := by rw [hsum]
            _ = (A1 + A2) + (B1 + B2) + (P1 + P2) + (C1 + C2) := zmod2_reassoc8 A1 B1 C1 A2 B2 C2 P1 P2
            _ = (A1 + A2) + (B1 + B2) + (P1 + P2) := by rw [h0q, add_zero]
      have hbd_push : bdry4 (pushBdry (cartanH (i' + 1)) m) =
          pushBdry (cartanL (i' + 1)) m + pushBdry (cartanR (i' + 1)) m +
            (pushBdry (cartanH i') m + swap4 (pushBdry (cartanH i') m)) := by
        cases m with
        | zero => simp only [pushBdry, bdry4, bdryProd, liftC_zero, add_zero, zero_add]; rfl
        | succ m' =>
          have ihprev := (cartanH_props (i' + 1) m').2.2
          rw [bdry4_pushBdry, ← pushBdry_swap4]
          have hpp := pushBdry_pushBdry (cartanH (i' + 1)) (m' + 1)
          rw [← add_zero (pushBdry (cartanL (i' + 1)) (m' + 1) + pushBdry (cartanR (i' + 1)) (m' + 1) +
            (pushBdry (cartanH i') (m' + 1) + pushBdry (fun k => swap4 (cartanH i' k)) (m' + 1))), ← hpp]
          rw [pushBdry, pushBdry, pushBdry, pushBdry, pushBdry, pushBdry,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hb : bdry4 (cartanH (i' + 1) m') = cartanL (i' + 1) m' + cartanR (i' + 1) m' +
              (cartanH i' m' + swap4 (cartanH i' m')) + pushBdry (cartanH (i' + 1)) m' := by
            funext q; have hq := congrFun ihprev q; simp only [Pi.add_apply] at hq ⊢
            calc bdry4 (cartanH (i' + 1) m') q =
                  (bdry4 (cartanH (i' + 1) m') q + pushBdry (cartanH (i' + 1)) m' q) + pushBdry (cartanH (i' + 1)) m' q := by
                    rw [add_assoc, zmod2_add_self, add_zero]
              _ = _ := by rw [hq]
          rw [hb]; simp only [push4, liftC_add]
      have hbdD : bdry4 D = 0 := by
        simp only [D, bdry4, bdryProd_add]
        change bdry4 (cartanL (i' + 1) m) + bdry4 (cartanR (i' + 1) m) +
            (bdry4 (cartanH i' m) + bdry4 (swap4 (cartanH i' m))) +
            bdry4 (pushBdry (cartanH (i' + 1)) m) = 0
        rw [hsw_bd, hbd_hi, hbd_push]
        funext q
        have hL := congrFun (bdry4_cartanL_succ i' m) q
        have hR := congrFun (bdry4_cartanR_succ i' m) q
        simp only [Pi.add_apply, Pi.zero_apply] at hL hR ⊢
        set dL := bdry4 (cartanL (i' + 1) m) q; set dR := bdry4 (cartanR (i' + 1) m) q
        set pL := pushBdry (cartanL (i' + 1)) m q; set pR := pushBdry (cartanR (i' + 1)) m q
        set cL := cartanL i' m q + swap4 (cartanL i' m) q
        set cR := cartanR i' m q + swap4 (cartanR i' m) q
        set pH := pushBdry (cartanH i') m q + swap4 (pushBdry (cartanH i') m) q
        calc dL + dR + (cL + cR + pH) + (pL + pR + pH)
            = ((dL + pL) + cL) + ((dR + pR) + cR) + (pH + pH) := by simp only [add_assoc, add_left_comm, add_comm]
          _ = (cL + cL) + (cR + cR) + (pH + pH) := by rw [hL, hR]
          _ = 0 := by rw [zmod2_add_self, zmod2_add_self, zero_add, zero_add, zmod2_add_self]
      refine ⟨hH ▸ isNonempty4_cone4 D hneD, hH ▸ aug4Sum_cone4 D, ?_⟩
      dsimp only
      have hhom := cone4_homotopy_eq D hneD haugD
      rw [hbdD, show cone4 (0 : Chain (Quad m)) = 0 from liftC_zero _, add_zero] at hhom
      rw [hH, hhom]
      funext q; simp only [D, Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

/-! ## Evaluation on `SimplicialFaceComplex` and the Full Cartan Formula -/

def evalQ (S : SimplicialFaceComplex.{u}) {p q m : ℕ} (a : Cochain S p) (b : Cochain S q)
    (σ : S.simplex m) (Q : Quad m) : ZMod 2 :=
  evalFace S a Q.1.1 σ * evalFace S b Q.1.2 σ * evalFace S a Q.2.1 σ * evalFace S b Q.2.2 σ
def evalChain4 (S : SimplicialFaceComplex.{u}) {p q m : ℕ} (a : Cochain S p) (b : Cochain S q)
    (c : Chain (Quad m)) (σ : S.simplex m) : ZMod 2 :=
  ∑ Q : Quad m, c Q * evalQ S a b σ Q
lemma evalFace_restrictFace (S : SimplicialFaceComplex.{u}) {p k m : ℕ} (a : Cochain S p)
    (A : Finset (Fin (k + 1))) (e : Fin (k + 1) ↪o Fin (m + 1)) (σ : S.simplex m) :
    evalFace S a A (S.restrictFace e σ) = evalFace S a (A.map e.toEmbedding) σ := by
  unfold evalFace
  have hcard : (A.map e.toEmbedding).card = A.card := Finset.card_map _
  by_cases h : A.card = p + 1
  · have h' : (A.map e.toEmbedding).card = p + 1 := hcard.trans h
    rw [dif_pos h, dif_pos h', ← S.restrictFace_trans]
    have hemb : (A.orderEmbOfFin h).trans e = (A.map e.toEmbedding).orderEmbOfFin h' :=
      Finset.orderEmbOfFin_unique' h' fun x =>
        Finset.mem_map.mpr ⟨A.orderEmbOfFin h x, Finset.orderEmbOfFin_mem A h x, rfl⟩
    rw [hemb]
  · rw [dif_neg h, dif_neg (by rw [hcard]; exact h)]

lemma evalPair_diag2 (S : SimplicialFaceComplex.{u}) {p q i d m : ℕ} (hd : d + i = p + q)
    (a : Cochain S p) (b : Cochain S q) (X : VSet m) (σ : S.simplex m) :
    (∑ P : Pair m, diag2 i X P * (evalFace S a P.1 σ * evalFace S b P.2 σ)) =
      evalFace S (cupIAt S p q i d a b) X σ := by
  simp only [diag2, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm : ∀ U ∈ X.powersetCard (i + 1),
      (∑ P : Pair m, single (cupASetIn X U, cupBSetIn X U) P * (evalFace S a P.1 σ * evalFace S b P.2 σ)) =
        evalFace S a (cupASetIn X U) σ * evalFace S b (cupBSetIn X U) σ := fun U _ => by
    simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  by_cases hX : X.card = d + 1
  · unfold evalFace; rw [dif_pos hX]; unfold cupIAt
    set e := X.orderEmbOfFin hX
    have hXmap : Finset.univ.map e.toEmbedding = X := Finset.map_orderEmbOfFin_univ X hX
    have h1 : (∑ U' ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun U' => U'.card = i + 1),
          evalFace S a (cupASet U') (S.restrictFace e σ) * evalFace S b (cupBSet U') (S.restrictFace e σ)) =
        ∑ U' ∈ (Finset.univ : Finset (Finset (Fin (d + 1)))).filter (fun U' => U'.card = i + 1),
          evalFace S a (cupASetIn X (U'.map e.toEmbedding)) σ * evalFace S b (cupBSetIn X (U'.map e.toEmbedding)) σ :=
      Finset.sum_congr rfl fun U' _ => by
        rw [evalFace_restrictFace, evalFace_restrictFace, cupASet_map_emb, cupBSet_map_emb, hXmap]
    rw [h1]; symm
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
  · rw [show evalFace S (cupIAt S p q i d a b) X σ = 0 from dif_neg hX]
    refine Finset.sum_eq_zero fun U hU => ?_
    rw [Finset.mem_powersetCard] at hU
    by_cases hA : (cupASetIn X U).card = p + 1
    · have hB : (cupBSetIn X U).card ≠ q + 1 := by
        have := card_cupASetIn_add_cupBSetIn X U hU.1; omega
      rw [show evalFace S b (cupBSetIn X U) σ = 0 from dif_neg hB, mul_zero]
    · rw [show evalFace S a (cupASetIn X U) σ = 0 from dif_neg hA, zero_mul]

lemma evalChain4_add (S : SimplicialFaceComplex.{u}) {p q m : ℕ} (a : Cochain S p) (b : Cochain S q)
    (c₁ c₂ : Chain (Quad m)) (σ : S.simplex m) :
    evalChain4 S a b (c₁ + c₂) σ = evalChain4 S a b c₁ σ + evalChain4 S a b c₂ σ := by
  simp only [evalChain4, Pi.add_apply, add_mul, Finset.sum_add_distrib]
lemma evalChain4_swap4 (S : SimplicialFaceComplex.{u}) {p q m : ℕ} (a : Cochain S p) (b : Cochain S q)
    (c : Chain (Quad m)) (σ : S.simplex m) :
    evalChain4 S a b (swap4 c) σ = evalChain4 S a b c σ := by
  unfold evalChain4 swap4
  refine Fintype.sum_equiv (Equiv.prodComm (Pair m) (Pair m)) _ _ fun ⟨p₁, p₂⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, evalQ, mul_assoc, mul_left_comm, mul_comm]
lemma evalChain4_pushBdry (S : SimplicialFaceComplex.{u}) {p q m : ℕ} (a : Cochain S p) (b : Cochain S q)
    (F : ∀ k, Chain (Quad k)) (σ : S.simplex (m + 1)) :
    evalChain4 S a b (pushBdry F (m + 1)) σ =
      coboundary S m (fun τ => evalChain4 S a b (F m) τ) σ := by
  simp only [evalChain4, pushBdry, coboundary_apply, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [push4, liftC, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [show (∑ x : Quad (m + 1), F m Q * single (mapQuad k.succAboveOrderEmb Q) x * evalQ S a b σ x) =
      F m Q * evalQ S a b σ (mapQuad k.succAboveOrderEmb Q) from by
    simp only [single, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
  simp only [evalQ, mapQuad, mapPair, evalFace_face]

lemma evalChain4_bdry4_eq_zero (S : SimplicialFaceComplex.{u}) {p q m : ℕ}
    (a : Cochain S p) (b : Cochain S q) (ha : coboundary S p a = 0) (hb : coboundary S q b = 0)
    (c : Chain (Quad m)) (σ : S.simplex m) :
    evalChain4 S a b (bdry4 c) σ = 0 := by
  have he1 : ∀ (r : ℕ) (x : Cochain S r) (hx : coboundary S r x = 0) (A : VSet m),
      (∑ B : VSet m, bdry1 A B * evalFace S x B σ) = 0 := fun r x hx A => by
    have hcb : evalFace S (coboundary S r x) A σ = 0 := by rw [hx, evalFace_zero]
    rw [evalFace_coboundary] at hcb
    unfold bdry1; split_ifs with h2
    · simp only [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      have ht : ∀ y ∈ A, (∑ B : VSet m, single (A.erase y) B * evalFace S x B σ) = evalFace S x (A.erase y) σ :=
        fun y _ => by simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_congr rfl ht]; exact hcb
    · simp
  have he2 : ∀ P : Pair m, (∑ R : Pair m, bdry2 (single P) R * (evalFace S a R.1 σ * evalFace S b R.2 σ)) = 0 :=
    fun ⟨A, B⟩ => by
      simp only [bdry2, bdryProd, liftC_single, Pi.add_apply, add_mul, Finset.sum_add_distrib,
        Fintype.sum_prod_type, tensorC]
      have h1 : (∑ X : VSet m, ∑ Y : VSet m, bdry1 A X * single B Y * (evalFace S a X σ * evalFace S b Y σ)) = 0 := by
        rw [Finset.sum_congr rfl fun X _ => show _ = (bdry1 A X * evalFace S a X σ) * evalFace S b B σ from by
          simp only [single, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, mul_assoc], ← Finset.sum_mul, he1 p a ha A, zero_mul]
      have h2 : (∑ X : VSet m, ∑ Y : VSet m, single A X * bdry1 B Y * (evalFace S a X σ * evalFace S b Y σ)) = 0 := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun Y _ => show _ = evalFace S a A σ * (bdry1 B Y * evalFace S b Y σ) from by
          simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, mul_left_comm], ← Finset.mul_sum, he1 q b hb B, mul_zero]
      rw [h1, h2, add_zero]
  simp only [evalChain4, bdry4, bdryProd, liftC, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ⟨p₁, p₂⟩ _ => ?_
  simp only [Pi.add_apply, tensorC, mul_add, add_mul, Finset.sum_add_distrib, evalQ]
  conv_lhs => arg 1; rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type]
  have h1 : (∑ R₁ : Pair m, ∑ R₂ : Pair m, c (p₁, p₂) * (bdry2 (single p₁) R₁ * single p₂ R₂) *
      (evalFace S a R₁.1 σ * evalFace S b R₁.2 σ * evalFace S a R₂.1 σ * evalFace S b R₂.2 σ)) = 0 := by
    rw [Finset.sum_congr rfl fun R₁ _ => show _ =
        c (p₁, p₂) * (bdry2 (single p₁) R₁ * (evalFace S a R₁.1 σ * evalFace S b R₁.2 σ)) *
          (evalFace S a p₂.1 σ * evalFace S b p₂.2 σ) from by
      simp only [single, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_assoc, mul_left_comm], ← Finset.sum_mul, ← Finset.mul_sum, he2 p₁, mul_zero, zero_mul]
  have h2 : (∑ R₁ : Pair m, ∑ R₂ : Pair m, c (p₁, p₂) * (single p₁ R₁ * bdry2 (single p₂) R₂) *
      (evalFace S a R₁.1 σ * evalFace S b R₁.2 σ * evalFace S a R₂.1 σ * evalFace S b R₂.2 σ)) = 0 := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun R₂ _ => show _ =
        c (p₁, p₂) * (evalFace S a p₁.1 σ * evalFace S b p₁.2 σ) *
          (bdry2 (single p₂) R₂ * (evalFace S a R₂.1 σ * evalFace S b R₂.2 σ)) from by
      simp only [single, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_assoc, mul_left_comm], ← Finset.mul_sum, he2 p₂, mul_zero]
  rw [h1, h2, add_zero]

lemma evalChain4_cartanL (S : SimplicialFaceComplex.{u}) {p q i m : ℕ}
    (a : Cochain S p) (b : Cochain S q) (σ : S.simplex m) :
    evalChain4 S a b (cartanL i m) σ =
      cupIAt S (p + q) (p + q) i m (cupIAt S p q 0 (p + q) a b) (cupIAt S p q 0 (p + q) a b) σ := by
  simp only [evalChain4, cartanL, cartanLOn, liftC, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner : ∀ P : Pair m,
      (∑ Q : Quad m, diag2 i Finset.univ P * tensorC (diag2 0 P.1) (diag2 0 P.2) Q * evalQ S a b σ Q) =
        diag2 i Finset.univ P * (evalFace S (cupIAt S p q 0 (p + q) a b) P.1 σ *
          evalFace S (cupIAt S p q 0 (p + q) a b) P.2 σ) := fun P => by
    rw [Fintype.sum_prod_type]; simp only [tensorC, evalQ]
    rw [← evalPair_diag2 S (add_zero (p + q)) a b P.1 σ, ← evalPair_diag2 S (add_zero (p + q)) a b P.2 σ,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R₁ _ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun R₂ _ => by simp only [mul_assoc, mul_left_comm]
  rw [Finset.sum_congr rfl fun P _ => hinner P]
  simp only [diag2, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hterm : ∀ U ∈ (Finset.univ : VSet m).powersetCard (i + 1),
      (∑ P : Pair m, single (cupASetIn Finset.univ U, cupBSetIn Finset.univ U) P *
        (evalFace S (cupIAt S p q 0 (p + q) a b) P.1 σ * evalFace S (cupIAt S p q 0 (p + q) a b) P.2 σ)) =
        evalFace S (cupIAt S p q 0 (p + q) a b) (cupASet U) σ *
          evalFace S (cupIAt S p q 0 (p + q) a b) (cupBSet U) σ := fun U _ => by
    simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
  rw [Finset.sum_congr rfl hterm]; unfold cupIAt
  exact Finset.sum_congr (by ext U; simp [Finset.mem_powersetCard]) fun _ _ => rfl

lemma evalChain4_cartanR (S : SimplicialFaceComplex.{u}) {p q k : ℕ} (hk : k ≤ p + q)
    (a : Cochain S p) (b : Cochain S q) (σ : S.simplex (p + q + k)) :
    evalChain4 S a b (cartanR (p + q - k) (p + q + k)) σ =
      ∑ r : Fin (k + 1),
        if r.val ≤ p ∧ k - r.val ≤ q then
          cupIAt S (p + r.val) (q + (k - r.val)) 0 (p + q + k)
            (cupIAt S p p (p - r.val) (p + r.val) a a)
            (cupIAt S q q (q - (k - r.val)) (q + (k - r.val)) b b) σ
        else 0 := by
  let i := p + q - k
  let m := p + q + k
  have hsw : ∀ (r : ℕ) (Y : VSet m) (s : ℕ),
      (∑ B : Pair m, swap2Pow r (diag2 s Y) B * (evalFace S b B.1 σ * evalFace S b B.2 σ)) =
        ∑ B : Pair m, diag2 s Y B * (evalFace S b B.1 σ * evalFace S b B.2 σ) := fun r Y s => by
    unfold swap2Pow; split_ifs; · rfl
    refine Fintype.sum_equiv (Equiv.prodComm (VSet m) (VSet m)) _ _ fun ⟨B₁, B₂⟩ => ?_
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, swap2, mul_comm (evalFace S b B₁ σ)]
  have hexp : evalChain4 S a b (cartanR i m) σ =
      ∑ r ∈ Finset.range (i + 1),
        ∑ P : Pair m, diag2 0 Finset.univ P *
          ((∑ A : Pair m, diag2 r P.1 A * (evalFace S a A.1 σ * evalFace S a A.2 σ)) *
           (∑ B : Pair m, diag2 (i - r) P.2 B * (evalFace S b B.1 σ * evalFace S b B.2 σ))) := by
    unfold evalChain4 cartanR cartanROn
    let e : Quad m ≃ Quad m :=
      ⟨fun Q => ((Q.1.1, Q.2.1), (Q.1.2, Q.2.2)), fun Q => ((Q.1.1, Q.2.1), (Q.1.2, Q.2.2)),
        fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.sum_equiv e _
      (fun Q => liftC (fun p => ∑ r ∈ Finset.range (i + 1), tensorC (diag2 r p.1) (swap2Pow r (diag2 (i - r) p.2)))
        (diag2 0 Finset.univ) Q * (evalFace S a Q.1.1 σ * evalFace S b Q.2.1 σ * evalFace S a Q.1.2 σ * evalFace S b Q.2.2 σ))
      (fun Q => by simp only [e, Equiv.coe_fn_mk, shuffle23, evalQ, mul_assoc, mul_left_comm, mul_comm])]
    conv_lhs => simp only [liftC, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have hP : ∀ P : Pair m,
        (∑ Q : Quad m, diag2 0 Finset.univ P *
            (∑ r ∈ Finset.range (i + 1), tensorC (diag2 r P.1) (swap2Pow r (diag2 (i - r) P.2)) Q) *
            (evalFace S a Q.1.1 σ * evalFace S b Q.2.1 σ * evalFace S a Q.1.2 σ * evalFace S b Q.2.2 σ)) =
          ∑ r ∈ Finset.range (i + 1), diag2 0 Finset.univ P *
            ((∑ A : Pair m, diag2 r P.1 A * (evalFace S a A.1 σ * evalFace S a A.2 σ)) *
             (∑ B : Pair m, diag2 (i - r) P.2 B * (evalFace S b B.1 σ * evalFace S b B.2 σ))) := fun P => by
      conv_lhs => simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hsw r P.2 (i - r), Finset.sum_mul_sum, Finset.mul_sum]
      conv_lhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => by
          simp only [tensorC, mul_assoc, mul_left_comm, mul_comm]
    rw [Finset.sum_congr rfl fun P _ => hP P, Finset.sum_comm]
  rw [hexp, Fin.sum_univ_eq_sum_range (fun r =>
    if r ≤ p ∧ k - r ≤ q then
      cupIAt S (p + r) (q + (k - r)) 0 (p + q + k)
        (cupIAt S p p (p - r) (p + r) a a) (cupIAt S q q (q - (k - r)) (q + (k - r)) b b) σ
    else 0)]
  have hvanish : ∀ r ∈ Finset.range (i + 1), ¬ (r ≤ p ∧ i - r ≤ q) →
      (∑ P : Pair m, diag2 0 Finset.univ P *
        ((∑ A : Pair m, diag2 r P.1 A * (evalFace S a A.1 σ * evalFace S a A.2 σ)) *
         (∑ B : Pair m, diag2 (i - r) P.2 B * (evalFace S b B.1 σ * evalFace S b B.2 σ)))) = 0 := by
    intro r _ hnot; refine Finset.sum_eq_zero fun P _ => ?_
    by_cases hrp : r ≤ p
    · have hsq : q < i - r := by omega
      have hB0 : (∑ B : Pair m, diag2 (i - r) P.2 B * (evalFace S b B.1 σ * evalFace S b B.2 σ)) = 0 := by
        refine Finset.sum_eq_zero fun B _ => ?_
        by_cases h1 : diag2 (i - r) P.2 B = 0; · simp [h1]
        have hgt : q + 1 < B.1.card := by
          by_contra hle; apply h1; simp only [diag2, Finset.sum_apply, single]
          refine Finset.sum_eq_zero fun U hU => if_neg fun heq => ?_
          rw [Finset.mem_powersetCard] at hU; rw [heq] at hle; dsimp only at hle
          have hc := Finset.card_le_card (show U ⊆ cupASetIn P.2 U from
            fun x hx => Finset.mem_filter.mpr ⟨hU.1 hx, Or.inl hx⟩)
          rw [hU.2] at hc; omega
        rw [show evalFace S b B.1 σ = 0 from dif_neg (by omega), zero_mul, mul_zero]
      rw [hB0, mul_zero, mul_zero]
    · have hA0 : (∑ A : Pair m, diag2 r P.1 A * (evalFace S a A.1 σ * evalFace S a A.2 σ)) = 0 := by
        refine Finset.sum_eq_zero fun A _ => ?_
        by_cases h1 : diag2 r P.1 A = 0; · simp [h1]
        have hgt : p + 1 < A.1.card := by
          by_contra hle; apply h1; simp only [diag2, Finset.sum_apply, single]
          refine Finset.sum_eq_zero fun U hU => if_neg fun heq => ?_
          rw [Finset.mem_powersetCard] at hU; rw [heq] at hle; dsimp only at hle
          have hc := Finset.card_le_card (show U ⊆ cupASetIn P.1 U from
            fun x hx => Finset.mem_filter.mpr ⟨hU.1 hx, Or.inl hx⟩)
          rw [hU.2] at hc; omega
        rw [show evalFace S a A.1 σ = 0 from dif_neg (by omega), zero_mul, mul_zero]
      rw [hA0, zero_mul, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun r => r ≤ p ∧ i - r ≤ q) (fun r hr hne => by
        by_contra h; exact hne (hvanish r hr h)),
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ => p - r)
    (fun r hr => by simp only [Finset.mem_filter, Finset.mem_range, i] at hr ⊢; omega)
    (fun r₁ hr₁ r₂ hr₂ h => by simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega)
    (fun r' hr' => by
      simp only [Finset.mem_filter, Finset.mem_range, i] at hr' ⊢
      exact ⟨p - r', ⟨by omega, by omega, by omega⟩, by omega⟩)
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have h1 : (p + (p - r)) + r = p + p := by omega
      have h2 : (q + (k - (p - r))) + (i - r) = q + q := by omega
      have hsub1 : p - (p - r) = r := by omega
      have hsub2 : q - (k - (p - r)) = i - r := by omega
      rw [hsub1, hsub2]
      have hP : ∀ P : Pair m,
          diag2 0 Finset.univ P *
            ((∑ A : Pair m, diag2 r P.1 A * (evalFace S a A.1 σ * evalFace S a A.2 σ)) *
             (∑ B : Pair m, diag2 (i - r) P.2 B * (evalFace S b B.1 σ * evalFace S b B.2 σ))) =
          diag2 0 Finset.univ P *
            (evalFace S (cupIAt S p p r (p + (p - r)) a a) P.1 σ *
             evalFace S (cupIAt S q q (i - r) (q + (k - (p - r))) b b) P.2 σ) := fun P => by
        rw [evalPair_diag2 S h1, evalPair_diag2 S h2]
      rw [Finset.sum_congr rfl fun P _ => hP P]
      simp only [diag2, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      have ht : ∀ U ∈ (Finset.univ : VSet m).powersetCard 1,
          (∑ P : Pair m, single (cupASetIn Finset.univ U, cupBSetIn Finset.univ U) P *
            (evalFace S (cupIAt S p p r (p + (p - r)) a a) P.1 σ *
             evalFace S (cupIAt S q q (i - r) (q + (k - (p - r))) b b) P.2 σ)) =
          evalFace S (cupIAt S p p r (p + (p - r)) a a) (cupASet U) σ *
            evalFace S (cupIAt S q q (i - r) (q + (k - (p - r))) b b) (cupBSet U) σ := fun U _ => by
        simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
      rw [Finset.sum_congr rfl ht]; unfold cupIAt
      exact Finset.sum_congr (by ext U; simp [Finset.mem_powersetCard]) fun _ _ => rfl)

/-- **The Cartan Formula** for simplicial Steenrod squares on mod-2 cohomology of any
`SimplicialFaceComplex`:
`Sq^k (x ⌣ y) = ∑_{r = 0}^k Sq^r x ⌣ Sq^{k - r} y`. -/
theorem sq_cup_cartan (S : SimplicialFaceComplex.{u}) (p q k : ℕ)
    (x : Cohomology S p) (y : Cohomology S q) :
    sq S (p + q) k (cohomologyCup S p q x y) =
      ∑ r : Fin (k + 1),
        cohomologyCast (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (cohomologyCup S (p + r.val) (q + (k - r.val)) (sq S p r.val x) (sq S q (k - r.val) y)) := by
  by_cases hk : k ≤ p + q
  · refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
    refine Submodule.Quotient.induction_on _ y fun ⟨b, hb⟩ => ?_
    have ha0 : coboundary S p a = 0 := ha; have hb0 : coboundary S q b = 0 := hb
    change sq S (p + q) k (cohomologyCup S p q (cohomologyClass a ha0) (cohomologyClass b hb0)) =
      ∑ r : Fin (k + 1), cohomologyCast (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
        (cohomologyCup S (p + r.val) (q + (k - r.val))
          (sq S p r.val (cohomologyClass a ha0)) (sq S q (k - r.val) (cohomologyClass b hb0)))
    rw [cohomologyCup_class, sq_class_of_le S hk]
    have hterm : ∀ r : Fin (k + 1),
        cohomologyCast (by have := r.isLt; omega : (p + r.val) + (q + (k - r.val)) = (p + q) + k)
          (cohomologyCup S (p + r.val) (q + (k - r.val))
            (sq S p r.val (cohomologyClass a ha0)) (sq S q (k - r.val) (cohomologyClass b hb0))) =
        cohomologyClass
          (if r.val ≤ p ∧ k - r.val ≤ q then
            cupIAt S (p + r.val) (q + (k - r.val)) 0 (p + q + k)
              (cupIAt S p p (p - r.val) (p + r.val) a a)
              (cupIAt S q q (q - (k - r.val)) (q + (k - r.val)) b b)
          else 0)
          (by split_ifs
              · rw [coboundary_cupIAt_zero, cupIAt_self_cocycle S p _ _ a ha0,
                  cupIAt_self_cocycle S q _ _ b hb0, cupIAt_zero_left, cupIAt_zero_right, add_zero]
              · exact map_zero _) := fun r => by
      by_cases hcond : r.val ≤ p ∧ k - r.val ≤ q
      · rw [sq_class_of_le S hcond.1 a ha0, sq_class_of_le S hcond.2 b hb0, cohomologyCup_class]
        have hcoc : ∀ m : ℕ, coboundary S m (cupIAt S (p + r.val) (q + (k - r.val)) 0 m
            (cupIAt S p p (p - r.val) (p + r.val) a a)
            (cupIAt S q q (q - (k - r.val)) (q + (k - r.val)) b b)) = 0 := fun m => by
          rw [coboundary_cupIAt_zero, cupIAt_self_cocycle S p _ _ a ha0,
            cupIAt_self_cocycle S q _ _ b hb0, cupIAt_zero_left, cupIAt_zero_right, add_zero]
        have hcast : ∀ (m : ℕ) (hm : (p + r.val) + (q + (k - r.val)) = m),
            cohomologyCast hm (cohomologyClass
                (cupIAt S (p + r.val) (q + (k - r.val)) 0 ((p + r.val) + (q + (k - r.val)))
                  (cupIAt S p p (p - r.val) (p + r.val) a a)
                  (cupIAt S q q (q - (k - r.val)) (q + (k - r.val)) b b)) (hcoc _)) =
              cohomologyClass (cupIAt S (p + r.val) (q + (k - r.val)) 0 m
                (cupIAt S p p (p - r.val) (p + r.val) a a)
                (cupIAt S q q (q - (k - r.val)) (q + (k - r.val)) b b)) (hcoc m) := by
          rintro _ rfl; rfl
        rw [hcast (p + q + k) (by have := r.isLt; omega)]
        congr 1; exact (if_pos hcond).symm
      · have hzero : cohomologyCup S (p + r.val) (q + (k - r.val))
            (sq S p r.val (cohomologyClass a ha0)) (sq S q (k - r.val) (cohomologyClass b hb0)) = 0 := by
          by_cases hrp : r.val ≤ p
          · rw [sq_of_gt S (by omega : q < k - r.val), map_zero]
          · rw [sq_of_gt S (by omega : p < r.val), map_zero, LinearMap.zero_apply]
        rw [hzero, map_zero]
        change cohomologyClass (0 : Cochain S (p + q + k)) (map_zero _) = _
        congr 1; exact (if_neg hcond).symm
    rw [Finset.sum_congr rfl fun r _ => hterm r]
    have hsumClass : ∀ (s : Finset (Fin (k + 1))) (f : Fin (k + 1) → Cochain S (p + q + k))
        (hf : ∀ r, coboundary S (p + q + k) (f r) = 0),
        (∑ r ∈ s, cohomologyClass (f r) (hf r)) =
          cohomologyClass (∑ r ∈ s, f r) (by rw [map_sum]; exact Finset.sum_eq_zero fun r _ => hf r) := by
      intro s f hf; induction s using Finset.cons_induction with
      | empty => rfl
      | cons a s has ih => rw [Finset.sum_cons, ih, ← cohomologyClass_add]; simp only [Finset.sum_cons]
    rw [hsumClass Finset.univ _ (fun r => by
      split_ifs
      · rw [coboundary_cupIAt_zero, cupIAt_self_cocycle S p _ _ a ha0,
          cupIAt_self_cocycle S q _ _ b hb0, cupIAt_zero_left, cupIAt_zero_right, add_zero]
      · exact map_zero _), cohomologyClass_eq_iff]
    have hdiff : cupIAt S (p + q) (p + q) (p + q - k) (p + q + k)
          (cupIAt S p q 0 (p + q) a b) (cupIAt S p q 0 (p + q) a b) +
        (∑ r : Fin (k + 1), if r.val ≤ p ∧ k - r.val ≤ q then
          cupIAt S (p + r.val) (q + (k - r.val)) 0 (p + q + k)
            (cupIAt S p p (p - r.val) (p + r.val) a a)
            (cupIAt S q q (q - (k - r.val)) (q + (k - r.val)) b b) else 0) =
        fun σ => evalChain4 S a b (cartanL (p + q - k) (p + q + k) + cartanR (p + q - k) (p + q + k)) σ := by
      funext σ
      rw [Pi.add_apply, evalChain4_add, evalChain4_cartanL, evalChain4_cartanR S hk, Finset.sum_apply]
      congr 1; exact Finset.sum_congr rfl fun r _ => by split_ifs <;> rfl
    rw [hdiff]
    cases hm : p + q + k with
    | zero =>
      have hp0 : p = 0 := by omega
      have hq0 : q = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hp0; subst hq0; subst hk0
      change (fun σ => evalChain4 S a b (cartanL 0 0 + cartanR 0 0) σ) = 0
      funext σ; rw [cartanL_zero_zero, show cartanR 0 0 + cartanR 0 0 = 0 from funext fun _ => zmod2_add_self _]
      simp [evalChain4]
    | succ m' =>
      refine ⟨fun τ => evalChain4 S a b (cartanH (p + q - k) m') τ, ?_⟩
      funext σ; rw [← evalChain4_pushBdry S a b (cartanH (p + q - k)) σ]
      cases hi : p + q - k with
      | zero =>
        have h1 := congrArg (fun c => evalChain4 S a b c σ) (cartanH_props 0 (m' + 1)).2.2
        rw [evalChain4_add, evalChain4_bdry4_eq_zero S a b ha0 hb0, zero_add] at h1; exact h1
      | succ i' =>
        have h1 := congrArg (fun c => evalChain4 S a b c σ) (cartanH_props (i' + 1) (m' + 1)).2.2
        rw [evalChain4_add, evalChain4_bdry4_eq_zero S a b ha0 hb0, zero_add,
          evalChain4_add (c₁ := cartanL (i' + 1) (m' + 1) + cartanR (i' + 1) (m' + 1)),
          evalChain4_add (c₁ := cartanH i' (m' + 1)), evalChain4_swap4, zmod2_add_self, add_zero] at h1; exact h1
  · rw [sq_of_gt S (lt_of_not_ge hk)]
    symm; refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hrp : r.val ≤ p
    · rw [sq_of_gt S (by have := r.isLt; omega : q < k - r.val), map_zero, map_zero]
    · rw [sq_of_gt S (by omega : p < r.val), map_zero, LinearMap.zero_apply, map_zero]

end SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan
