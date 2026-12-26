/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.Fin.Basic

/-!
# Simplicial Face Complexes, Order-Preserving Face Restriction, and Mod-2 Cohomology

This module defines an abstract semi-simplicial (Δ-set) structure `SimplicialFaceComplex`,
constructs the functorial restriction of a simplex along any strictly monotone map
`Fin (p + 1) ↪o Fin (m + 1)`, and develops mod-2 cochains, coboundaries (`δ² = 0`),
cohomology as a `ZMod 2`-module, contravariant pullback along simplicial maps, and the
finset-indexed face evaluation map `evalFace`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces

universe u v w

/-! ## Abstract Simplicial Face Complexes and Simplicial Maps -/

/-- An abstract semi-simplicial complex (Δ-set) consisting of a graded family of simplices
and face maps satisfying the standard simplicial face identity. -/
structure SimplicialFaceComplex where
  /-- The type of `n`-simplices for each dimension `n : ℕ`. -/
  simplex : ℕ → Type u
  /-- The `i`-th face map deleting vertex `i` from an `(n + 1)`-simplex. -/
  face : ∀ {n : ℕ}, Fin (n + 2) → simplex (n + 1) → simplex n
  /-- Simplicial face identity: for `i ≤ j`, deleting `j + 1` then `i` agrees with
  deleting `i` then `j`. -/
  face_face : ∀ {n : ℕ} (i j : Fin (n + 2)) (σ : simplex (n + 2)),
    i ≤ j → face i (face j.succ σ) = face j (face i.castSucc σ)

/-- A morphism of simplicial face complexes commuting with all face maps. -/
structure SimplicialMap (S : SimplicialFaceComplex.{u}) (T : SimplicialFaceComplex.{v}) where
  /-- Action on `n`-simplices. -/
  toFun : ∀ {n : ℕ}, S.simplex n → T.simplex n
  /-- Compatibility with all face maps. -/
  map_face : ∀ {n : ℕ} (i : Fin (n + 2)) (σ : S.simplex (n + 1)),
    toFun (S.face i σ) = T.face i (toFun σ)

/-- The identity simplicial map. -/
def SimplicialMap.id (S : SimplicialFaceComplex.{u}) : SimplicialMap S S where
  toFun σ := σ
  map_face _ _ := rfl

/-- Composition of simplicial maps. -/
def SimplicialMap.comp {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    {U : SimplicialFaceComplex.{w}} (g : SimplicialMap T U) (f : SimplicialMap S T) :
    SimplicialMap S U where
  toFun σ := g.toFun (f.toFun σ)
  map_face i σ := by rw [f.map_face, g.map_face]

/-! ## Order-Preserving Face Restriction -/

lemma succAbove_succAbove_of_le {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) (x : Fin n) :
    j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  have hle : i.val ≤ j.val := hij
  split_ifs <;> simp_all <;> omega

lemma succAboveOrderEmb_trans_of_le {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    i.succAboveOrderEmb.trans j.succ.succAboveOrderEmb =
      j.succAboveOrderEmb.trans i.castSucc.succAboveOrderEmb :=
  RelEmbedding.ext fun x => succAbove_succAbove_of_le i j hij x

lemma orderEmb_fin_self_eq_refl {n : ℕ} (f : Fin n ↪o Fin n) :
    f = RelEmbedding.refl (· ≤ ·) :=
  (Finset.orderEmbOfFin_unique' (s := Finset.univ) (by simp) fun _ => Finset.mem_univ _).trans
    (Finset.orderEmbOfFin_unique' (s := Finset.univ) (by simp) fun _ => Finset.mem_univ _).symm

/-- Given an order embedding `f : Fin (p + 1) ↪o Fin (m + 2)` omitting vertex `k`,
produce the unique order embedding `f' : Fin (p + 1) ↪o Fin (m + 1)` satisfying
`f'.trans k.succAboveOrderEmb = f`. -/
def factorThroughSuccAbove {p m : ℕ} (f : Fin (p + 1) ↪o Fin (m + 2))
    (k : Fin (m + 2)) (hk : ∀ x, f x ≠ k) : Fin (p + 1) ↪o Fin (m + 1) :=
  OrderEmbedding.ofStrictMono
    (fun x =>
      if h : f x < k then
        ⟨(f x).val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ k.isLt)⟩
      else
        ⟨(f x).val - 1, by
          have hne : (f x).val ≠ k.val := fun heq => hk x (Fin.ext heq)
          have hlt := (f x).isLt
          have hge : k.val < (f x).val := by omega
          omega⟩)
    (by
      intro x y hxy
      have hlt : (f x).val < (f y).val := f.strictMono hxy
      have hnx : (f x).val ≠ k.val := fun heq => hk x (Fin.ext heq)
      have hny : (f y).val ≠ k.val := fun heq => hk y (Fin.ext heq)
      simp only [Fin.lt_def]
      split_ifs with hx hy hy <;> simp only at hx hy ⊢ <;> omega)

lemma factorThroughSuccAbove_trans {p m : ℕ} (f : Fin (p + 1) ↪o Fin (m + 2))
    (k : Fin (m + 2)) (hk : ∀ x, f x ≠ k) :
    (factorThroughSuccAbove f k hk).trans k.succAboveOrderEmb = f := by
  refine RelEmbedding.ext fun x => ?_
  have hne : (f x).val ≠ k.val := fun heq => hk x (Fin.ext heq)
  show k.succAbove (if h : f x < k then
      ⟨(f x).val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ k.isLt)⟩
    else ⟨(f x).val - 1, _⟩) = f x
  split_ifs with h1
  · ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> [rfl; (exfalso; exact ‹¬ _› h1)]
  · ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    have hge : k.val < (f x).val := by have : ¬ (f x).val < k.val := h1; omega
    split_ifs <;> [omega; (simp only [Fin.val_succ]; omega)]

lemma le_of_orderEmb {p m : ℕ} (f : Fin (p + 1) ↪o Fin (m + 1)) : p ≤ m := by
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at h
  omega

/-- The set of vertices in `Fin (p + d + 2)` omitted by `f : Fin (p + 1) ↪o Fin (p + d + 2)`. -/
def missingVertices {p d : ℕ} (f : Fin (p + 1) ↪o Fin (p + d + 2)) : Finset (Fin (p + d + 2)) :=
  Finset.univ \ Finset.univ.image f

lemma missingVertices_nonempty {p d : ℕ} (f : Fin (p + 1) ↪o Fin (p + d + 2)) :
    (missingVertices f).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
  rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- The largest omitted vertex of `f : Fin (p + 1) ↪o Fin (p + d + 2)`. -/
def maxMissing {p d : ℕ} (f : Fin (p + 1) ↪o Fin (p + d + 2)) : Fin (p + d + 2) :=
  (missingVertices f).max' (missingVertices_nonempty f)

lemma maxMissing_not_mem {p d : ℕ} (f : Fin (p + 1) ↪o Fin (p + d + 2)) (x : Fin (p + 1)) :
    f x ≠ maxMissing f := by
  intro heq
  have hmem := (Finset.mem_sdiff.mp (Finset.max'_mem _ (missingVertices_nonempty f))).2
  exact hmem (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, heq⟩)

lemma le_maxMissing {p d : ℕ} (f : Fin (p + 1) ↪o Fin (p + d + 2))
    (k : Fin (p + d + 2)) (hk : ∀ x, f x ≠ k) : k ≤ maxMissing f := by
  refine Finset.le_max' _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩)
  rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
  exact hk x hx

/-- Inductive face restriction along `f : Fin (p + 1) ↪o Fin (p + d + 1)` by peeling off
the largest omitted vertex at each step. -/
def SimplicialFaceComplex.restrictFaceAux (S : SimplicialFaceComplex.{u}) :
    ∀ {p d : ℕ}, (Fin (p + 1) ↪o Fin (p + d + 1)) → S.simplex (p + d) → S.simplex p
  | _, 0, _, σ => σ
  | _, _ + 1, f, σ =>
      S.restrictFaceAux
        (factorThroughSuccAbove f (maxMissing f) (maxMissing_not_mem f))
        (S.face (maxMissing f) σ)

lemma SimplicialFaceComplex.restrictFaceAux_factor (S : SimplicialFaceComplex.{u}) :
    ∀ {p d : ℕ} (f' : Fin (p + 1) ↪o Fin (p + d + 1)) (k : Fin (p + d + 2))
      (σ : S.simplex (p + (d + 1))),
      S.restrictFaceAux (d := d + 1) (f'.trans k.succAboveOrderEmb) σ =
        S.restrictFaceAux (d := d) f' (S.face k σ)
  | p, d, f', k, σ => by
      set f := f'.trans k.succAboveOrderEmb
      have hk : ∀ x, f x ≠ k := fun x => Fin.succAbove_ne k (f' x)
      set k₀ := maxMissing f
      have hk₀ : ∀ x, f x ≠ k₀ := maxMissing_not_mem f
      have hle : k ≤ k₀ := le_maxMissing f k hk
      change S.restrictFaceAux (d := d) (factorThroughSuccAbove f k₀ hk₀) (S.face k₀ σ) =
        S.restrictFaceAux (d := d) f' (S.face k σ)
      by_cases heq : k = k₀
      · have hfeq : factorThroughSuccAbove f k₀ hk₀ = f' :=
          RelEmbedding.ext fun x => k₀.succAboveOrderEmb.injective <| by
            have hx := congrArg (fun e => e x) (factorThroughSuccAbove_trans f k₀ hk₀)
            simpa only [f, heq, RelEmbedding.coe_trans, Function.comp_apply] using hx
        rw [hfeq, ← heq]
      · have hlt : k < k₀ := lt_of_le_of_ne hle heq
        cases d with
        | zero =>
          exfalso
          have hsub : Finset.univ.image f ⊆ (Finset.univ : Finset (Fin (p + 2))) \ {k, k₀} := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
              Finset.mem_singleton, true_and, not_or]
            exact ⟨hk x, hk₀ x⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_sdiff_of_subset
            (Finset.subset_univ _), Finset.card_pair heq, Finset.card_univ, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin] at hcard
          omega
        | succ d' =>
          let i : Fin (p + d' + 2) :=
            ⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ k₀.isLt)⟩
          let j : Fin (p + d' + 2) := ⟨k₀.val - 1, by have := k₀.isLt; omega⟩
          have hi_eq : i.castSucc = k := Fin.ext rfl
          have hj_eq : j.succ = k₀ := by
            ext; simp only [Fin.val_succ, j]
            have : 0 < k₀.val := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
            omega
          have hij : i ≤ j := by
            show i.val ≤ j.val; simp only [i, j]
            have : k.val < k₀.val := hlt; omega
          set f₀ := factorThroughSuccAbove f k₀ hk₀
          have hf₀_trans : f₀.trans j.succ.succAboveOrderEmb = f := by
            rw [hj_eq]; exact factorThroughSuccAbove_trans f k₀ hk₀
          have hi_not_f₀ : ∀ x, f₀ x ≠ i := by
            intro x hx
            have h1 : j.succ.succAbove (f₀ x) = f x := congrArg (fun e => e x) hf₀_trans
            rw [hx, Fin.succAbove_of_castSucc_lt j.succ i (Nat.lt_succ_of_le hij), hi_eq] at h1
            exact hk x h1.symm
          have hj_not_f' : ∀ x, f' x ≠ j := by
            intro x hx
            have h1 : i.castSucc.succAbove (f' x) = f x := by rw [hi_eq]; rfl
            rw [hx, Fin.succAbove_castSucc_of_le i j hij, hj_eq] at h1
            exact hk₀ x h1.symm
          set g₀ := factorThroughSuccAbove f₀ i hi_not_f₀
          set g' := factorThroughSuccAbove f' j hj_not_f'
          have hg_eq : g₀ = g' := by
            refine RelEmbedding.ext fun x =>
              i.succAboveOrderEmb.injective (j.succ.succAboveOrderEmb.injective ?_)
            have h1 : (g₀.trans i.succAboveOrderEmb).trans j.succ.succAboveOrderEmb = f := by
              rw [factorThroughSuccAbove_trans, hf₀_trans]
            have h2 : (g'.trans j.succAboveOrderEmb).trans i.castSucc.succAboveOrderEmb = f := by
              rw [factorThroughSuccAbove_trans, hi_eq]
            have h1x := congrArg (fun e => e x) h1
            have h2x := congrArg (fun e => e x) h2
            simp only [RelEmbedding.coe_trans, Function.comp_apply,
              Fin.succAboveOrderEmb_apply] at h1x h2x ⊢
            rw [succAbove_succAbove_of_le i j hij (g' x)]
            exact h1x.trans h2x.symm
          have hL : S.restrictFaceAux (d := d' + 1) f₀ (S.face k₀ σ) =
              S.restrictFaceAux (d := d') g₀ (S.face i (S.face j.succ σ)) := by
            rw [← hj_eq, ← factorThroughSuccAbove_trans f₀ i hi_not_f₀]
            exact S.restrictFaceAux_factor g₀ i (S.face j.succ σ)
          have hR : S.restrictFaceAux (d := d' + 1) f' (S.face k σ) =
              S.restrictFaceAux (d := d') g' (S.face j (S.face i.castSucc σ)) := by
            rw [← hi_eq, ← factorThroughSuccAbove_trans f' j hj_not_f']
            exact S.restrictFaceAux_factor g' j (S.face i.castSucc σ)
          rw [hL, hR, hg_eq, S.face_face i j σ hij]

private def SimplicialFaceComplex.restrictFaceCast (S : SimplicialFaceComplex.{u}) {p m d : ℕ}
    (h : p + d = m) (f : Fin (p + 1) ↪o Fin (m + 1)) (σ : S.simplex m) : S.simplex p :=
  S.restrictFaceAux
    (f.trans (Fin.castOrderIso (congrArg (· + 1) h.symm)).toOrderEmbedding)
    (h.symm ▸ σ)

private lemma SimplicialFaceComplex.restrictFaceCast_eq_aux (S : SimplicialFaceComplex.{u})
    {p d d' : ℕ} (h : p + d' = p + d) (f : Fin (p + 1) ↪o Fin (p + d + 1))
    (σ : S.simplex (p + d)) :
    S.restrictFaceCast h f σ = S.restrictFaceAux f σ := by
  have hd : d' = d := Nat.add_left_cancel h
  subst hd
  rfl

/-- Functorial restriction of an `m`-simplex along any order-preserving injection
`f : Fin (p + 1) ↪o Fin (m + 1)`. -/
def SimplicialFaceComplex.restrictFace (S : SimplicialFaceComplex.{u}) {p m : ℕ}
    (f : Fin (p + 1) ↪o Fin (m + 1)) (σ : S.simplex m) : S.simplex p :=
  S.restrictFaceCast (Nat.add_sub_of_le (le_of_orderEmb f)) f σ

lemma SimplicialFaceComplex.restrictFace_eq_aux (S : SimplicialFaceComplex.{u}) {p d : ℕ}
    (f : Fin (p + 1) ↪o Fin (p + d + 1)) (σ : S.simplex (p + d)) :
    S.restrictFace f σ = S.restrictFaceAux f σ :=
  S.restrictFaceCast_eq_aux _ f σ

@[simp]
lemma SimplicialFaceComplex.restrictFace_refl (S : SimplicialFaceComplex.{u}) {p : ℕ}
    (σ : S.simplex p) :
    S.restrictFace (RelEmbedding.refl (· ≤ ·) : Fin (p + 1) ↪o Fin (p + 1)) σ = σ :=
  S.restrictFace_eq_aux (d := 0) (RelEmbedding.refl (· ≤ ·)) σ

lemma SimplicialFaceComplex.restrictFace_factor (S : SimplicialFaceComplex.{u}) {p m : ℕ}
    (f' : Fin (p + 1) ↪o Fin (m + 1)) (k : Fin (m + 2)) (σ : S.simplex (m + 1)) :
    S.restrictFace (f'.trans k.succAboveOrderEmb) σ = S.restrictFace f' (S.face k σ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_orderEmb f')
  rw [S.restrictFace_eq_aux (d := d + 1), S.restrictFace_eq_aux (d := d)]
  exact S.restrictFaceAux_factor f' k σ

@[simp]
lemma SimplicialFaceComplex.restrictFace_succAbove (S : SimplicialFaceComplex.{u}) {m : ℕ}
    (k : Fin (m + 2)) (σ : S.simplex (m + 1)) :
    S.restrictFace k.succAboveOrderEmb σ = S.face k σ := by
  have h : k.succAboveOrderEmb =
      (RelEmbedding.refl (· ≤ ·) : Fin (m + 1) ↪o Fin (m + 1)).trans k.succAboveOrderEmb := rfl
  rw [h, S.restrictFace_factor, S.restrictFace_refl]

lemma SimplicialFaceComplex.restrictFace_trans (S : SimplicialFaceComplex.{u}) {p q m : ℕ}
    (g : Fin (p + 1) ↪o Fin (q + 1)) (f : Fin (q + 1) ↪o Fin (m + 1)) (σ : S.simplex m) :
    S.restrictFace (g.trans f) σ = S.restrictFace g (S.restrictFace f σ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_orderEmb f)
  induction d with
  | zero =>
    have hf : f = RelEmbedding.refl (· ≤ ·) := orderEmb_fin_self_eq_refl f
    subst hf; rw [S.restrictFace_refl]; rfl
  | succ d ih =>
    let k := maxMissing f
    let f' := factorThroughSuccAbove f k (maxMissing_not_mem f)
    have hf : f'.trans k.succAboveOrderEmb = f :=
      factorThroughSuccAbove_trans f k (maxMissing_not_mem f)
    rw [← hf, ← RelEmbedding.trans_assoc, S.restrictFace_factor, S.restrictFace_factor, ih f']

lemma SimplicialMap.map_restrictFaceAux {S : SimplicialFaceComplex.{u}}
    {T : SimplicialFaceComplex.{v}} (φ : SimplicialMap S T) :
    ∀ {p d : ℕ} (f : Fin (p + 1) ↪o Fin (p + d + 1)) (σ : S.simplex (p + d)),
      φ.toFun (S.restrictFaceAux f σ) = T.restrictFaceAux f (φ.toFun σ)
  | _, 0, _, _ => rfl
  | _, _ + 1, f, σ => by
      simp only [SimplicialFaceComplex.restrictFaceAux]
      rw [φ.map_restrictFaceAux, φ.map_face]

lemma SimplicialMap.map_restrictFace {S : SimplicialFaceComplex.{u}}
    {T : SimplicialFaceComplex.{v}} (φ : SimplicialMap S T) {p m : ℕ}
    (f : Fin (p + 1) ↪o Fin (m + 1)) (σ : S.simplex m) :
    φ.toFun (S.restrictFace f σ) = T.restrictFace f (φ.toFun σ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_orderEmb f)
  rw [S.restrictFace_eq_aux, T.restrictFace_eq_aux]
  exact φ.map_restrictFaceAux f σ

/-! ## Mod-2 Cochains, Coboundary, and Cohomology -/

/-- Mod-2 `n`-cochains on a simplicial face complex `S`. -/
abbrev Cochain (S : SimplicialFaceComplex.{u}) (n : ℕ) : Type u :=
  S.simplex n → ZMod 2

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
lemma zmod2_neg (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
lemma zmod2_sub (x y : ZMod 2) : x - y = x + y := by rw [sub_eq_add_neg, zmod2_neg]
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by fin_cases x <;> rfl

/-- The simplicial coboundary map `δ : C^n(S; ZMod 2) →ₗ[ZMod 2] C^{n+1}(S; ZMod 2)`. -/
def coboundary (S : SimplicialFaceComplex.{u}) (n : ℕ) :
    Cochain S n →ₗ[ZMod 2] Cochain S (n + 1) where
  toFun a σ := ∑ i : Fin (n + 2), a (S.face i σ)
  map_add' a b := by funext σ; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r a := by funext σ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

@[simp]
lemma coboundary_apply (S : SimplicialFaceComplex.{u}) (n : ℕ)
    (a : Cochain S n) (σ : S.simplex (n + 1)) :
    coboundary S n a σ = ∑ i : Fin (n + 2), a (S.face i σ) := rfl

/-- `δ ∘ δ = 0` on mod-2 cochains. -/
theorem coboundary_coboundary (S : SimplicialFaceComplex.{u}) (n : ℕ) (a : Cochain S n) :
    coboundary S (n + 1) (coboundary S n a) = 0 := by
  funext σ
  simp only [coboundary_apply, Pi.zero_apply]
  let F : Fin (n + 3) × Fin (n + 2) → ZMod 2 := fun p => a (S.face p.2 (S.face p.1 σ))
  rw [(Fintype.sum_prod_type F).symm]
  let P : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
  rw [(Finset.sum_filter_add_sum_filter_not P (fun p => p.2.castSucc < p.1) F).symm]
  have heq : (∑ p ∈ P.filter (fun p => p.2.castSucc < p.1), F p) =
      ∑ p ∈ P.filter (fun p => ¬ (p.2.castSucc < p.1)), F p := by
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, ⟨p.1.val - 1, by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have := p.1.isLt; omega⟩))
      (fun p hp => by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have : p.2.val < p.1.val := hp; show ¬ (p.1.val - 1 < p.2.val); omega)
      (fun p hp q hq h => by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
        have h1 : p.2.val = q.2.val := congrArg (fun r => r.1.val) h
        have h2 : p.1.val - 1 = q.1.val - 1 := congrArg (fun r => r.2.val) h
        have : p.2.val < p.1.val := hp; have : q.2.val < q.1.val := hq
        ext <;> omega)
      (fun q hq => by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have : ¬ (q.2.val < q.1.val) := hq
        refine ⟨(q.2.succ, ⟨q.1.val, by have := q.2.isLt; omega⟩), ?_, by ext <;> simp⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        show q.1.val < q.2.val + 1; omega)
      (fun p hp => by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have : p.2.val < p.1.val := hp
        let j' : Fin (n + 2) := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
        have hp1 : p.1 = j'.succ := Fin.ext (by simp only [Fin.val_succ, j']; omega)
        have hij : p.2 ≤ j' := by show p.2.val ≤ j'.val; simp only [j']; omega
        show a (S.face p.2 (S.face p.1 σ)) = a (S.face j' (S.face p.2.castSucc σ))
        rw [hp1, S.face_face p.2 j' σ hij])
  rw [heq, zmod2_add_self]

/-- The `ZMod 2`-submodule of `n`-cocycles `Z^n(S; ZMod 2) = ker(δ^n)`. -/
def Cocycle (S : SimplicialFaceComplex.{u}) (n : ℕ) : Submodule (ZMod 2) (Cochain S n) :=
  LinearMap.ker (coboundary S n)

/-- The `ZMod 2`-submodule of `n`-coboundaries `B^n(S; ZMod 2)`. -/
def Coboundary (S : SimplicialFaceComplex.{u}) : (n : ℕ) → Submodule (ZMod 2) (Cochain S n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (coboundary S n)

lemma coboundary_le_cocycle (S : SimplicialFaceComplex.{u}) :
    ∀ n : ℕ, Coboundary S n ≤ Cocycle S n
  | 0 => bot_le
  | n + 1 => by rintro _ ⟨a, rfl⟩; exact coboundary_coboundary S n a

/-- `B^n(S)` viewed as a submodule of `Z^n(S)`. -/
def CoboundaryInCocycle (S : SimplicialFaceComplex.{u}) (n : ℕ) :
    Submodule (ZMod 2) (Cocycle S n) :=
  (Coboundary S n).comap (Cocycle S n).subtype

/-- The `n`-th mod-2 cohomology `H^n(S; ZMod 2) = Z^n(S) / B^n(S)` as a `ZMod 2`-module. -/
abbrev Cohomology (S : SimplicialFaceComplex.{u}) (n : ℕ) : Type u :=
  Cocycle S n ⧸ CoboundaryInCocycle S n

/-- The cohomology class `[a] ∈ H^n(S; ZMod 2)` of a cocycle `a`. -/
def cohomologyClass {S : SimplicialFaceComplex.{u}} {n : ℕ}
    (a : Cochain S n) (ha : coboundary S n a = 0) : Cohomology S n :=
  Submodule.Quotient.mk ⟨a, ha⟩

lemma cohomologyClass_add {S : SimplicialFaceComplex.{u}} {n : ℕ}
    (a b : Cochain S n) (ha : coboundary S n a = 0) (hb : coboundary S n b = 0) :
    cohomologyClass (a + b) (by rw [map_add, ha, hb, add_zero]) =
      cohomologyClass a ha + cohomologyClass b hb := rfl

lemma cohomologyClass_smul {S : SimplicialFaceComplex.{u}} {n : ℕ}
    (r : ZMod 2) (a : Cochain S n) (ha : coboundary S n a = 0) :
    cohomologyClass (r • a) (by rw [map_smul, ha, smul_zero]) =
      r • cohomologyClass a ha := rfl

lemma cohomologyClass_eq_iff {S : SimplicialFaceComplex.{u}} {n : ℕ}
    (a b : Cochain S n) (ha : coboundary S n a = 0) (hb : coboundary S n b = 0) :
    cohomologyClass a ha = cohomologyClass b hb ↔ a + b ∈ Coboundary S n := by
  rw [cohomologyClass, cohomologyClass, Submodule.Quotient.eq]
  change (⟨a, ha⟩ - ⟨b, hb⟩ : Cocycle S n).1 ∈ Coboundary S n ↔ a + b ∈ Coboundary S n
  rw [show ((⟨a, ha⟩ - ⟨b, hb⟩ : Cocycle S n) : Cochain S n) = a + b from
    funext fun σ => zmod2_sub (a σ) (b σ)]

lemma cohomologyClass_eq_zero_iff {S : SimplicialFaceComplex.{u}} {n : ℕ}
    (a : Cochain S n) (ha : coboundary S n a = 0) :
    cohomologyClass a ha = 0 ↔ a ∈ Coboundary S n := by
  rw [show (0 : Cohomology S n) = cohomologyClass 0 (map_zero _) from rfl,
    cohomologyClass_eq_iff, add_zero]

/-- Contravariant cochain pullback along a simplicial map. -/
def pullback {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) (n : ℕ) : Cochain T n →ₗ[ZMod 2] Cochain S n where
  toFun a σ := a (φ.toFun σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pullback_coboundary {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) (n : ℕ) (a : Cochain T n) :
    pullback φ (n + 1) (coboundary T n a) = coboundary S n (pullback φ n a) := by
  funext σ
  simp only [pullback, LinearMap.coe_mk, AddHom.coe_mk, coboundary_apply, φ.map_face]

/-- Induced contravariant linear map on mod-2 cohomology `φ^* : H^n(T) →ₗ[ZMod 2] H^n(S)`. -/
def cohomologyMap {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) (n : ℕ) : Cohomology T n →ₗ[ZMod 2] Cohomology S n :=
  Submodule.mapQ (CoboundaryInCocycle T n) (CoboundaryInCocycle S n)
    { toFun := fun a =>
        ⟨pullback φ n a.1, by
          show coboundary S n (pullback φ n a.1) = 0
          rw [← pullback_coboundary, a.2, map_zero]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      intro a ha
      cases n with
      | zero =>
        change a.1 = 0 at ha
        change pullback φ 0 a.1 = 0
        rw [ha, map_zero]
      | succ n =>
        rcases ha with ⟨c, hc⟩
        exact ⟨pullback φ n c, by rw [← pullback_coboundary, hc]; rfl⟩)

@[simp]
lemma cohomologyMap_class {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) {n : ℕ} (a : Cochain T n) (ha : coboundary T n a = 0) :
    cohomologyMap φ n (cohomologyClass a ha) =
      cohomologyClass (pullback φ n a) (by rw [← pullback_coboundary, ha, map_zero]) :=
  rfl

lemma cohomologyMap_id (S : SimplicialFaceComplex.{u}) (n : ℕ) :
    cohomologyMap (SimplicialMap.id S) n = LinearMap.id := by
  ext ⟨a, ha⟩; rfl

lemma cohomologyMap_comp {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    {U : SimplicialFaceComplex.{w}} (g : SimplicialMap T U) (f : SimplicialMap S T) (n : ℕ) :
    cohomologyMap (g.comp f) n = (cohomologyMap f n).comp (cohomologyMap g n) := by
  ext ⟨a, ha⟩; rfl

/-! ## Finset-Indexed Face Evaluation (`evalFace`) -/

/-- Evaluate a `p`-cochain `a` on the face of an `n`-simplex `σ` spanned by `A ⊆ Fin (n + 1)`
if `A.card = p + 1`, and `0` otherwise. -/
def evalFace (S : SimplicialFaceComplex.{u}) {p n : ℕ} (a : Cochain S p)
    (A : Finset (Fin (n + 1))) (σ : S.simplex n) : ZMod 2 :=
  if h : A.card = p + 1 then a (S.restrictFace (A.orderEmbOfFin h) σ) else 0

lemma evalFace_add (S : SimplicialFaceComplex.{u}) {p n : ℕ} (a b : Cochain S p)
    (A : Finset (Fin (n + 1))) (σ : S.simplex n) :
    evalFace S (a + b) A σ = evalFace S a A σ + evalFace S b A σ := by
  unfold evalFace; split_ifs <;> simp

lemma evalFace_smul (S : SimplicialFaceComplex.{u}) {p n : ℕ} (r : ZMod 2) (a : Cochain S p)
    (A : Finset (Fin (n + 1))) (σ : S.simplex n) :
    evalFace S (r • a) A σ = r * evalFace S a A σ := by
  unfold evalFace; split_ifs <;> simp

lemma evalFace_zero (S : SimplicialFaceComplex.{u}) {p n : ℕ}
    (A : Finset (Fin (n + 1))) (σ : S.simplex n) :
    evalFace S (0 : Cochain S p) A σ = 0 := by
  unfold evalFace; split_ifs <;> simp

lemma evalFace_pullback {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) {p n : ℕ} (a : Cochain T p)
    (A : Finset (Fin (n + 1))) (σ : S.simplex n) :
    evalFace S (pullback φ p a) A σ = evalFace T a A (φ.toFun σ) := by
  unfold evalFace; split_ifs with h
  · exact congrArg a (φ.map_restrictFace (A.orderEmbOfFin h) σ)
  · rfl

lemma evalFace_face (S : SimplicialFaceComplex.{u}) {p n : ℕ} (a : Cochain S p)
    (A : Finset (Fin (n + 1))) (k : Fin (n + 2)) (σ : S.simplex (n + 1)) :
    evalFace S a A (S.face k σ) =
      evalFace S a (A.map k.succAboveOrderEmb.toEmbedding) σ := by
  unfold evalFace
  have hcard : (A.map k.succAboveOrderEmb.toEmbedding).card = A.card := Finset.card_map _
  by_cases h : A.card = p + 1
  · have h' : (A.map k.succAboveOrderEmb.toEmbedding).card = p + 1 := hcard.trans h
    rw [dif_pos h, dif_pos h', ← S.restrictFace_factor]
    have hemb :
        (A.orderEmbOfFin h).trans k.succAboveOrderEmb =
          (A.map k.succAboveOrderEmb.toEmbedding).orderEmbOfFin h' :=
      Finset.orderEmbOfFin_unique' h' fun x =>
        Finset.mem_map.mpr ⟨A.orderEmbOfFin h x, Finset.orderEmbOfFin_mem A h x, rfl⟩
    rw [hemb]
  · rw [dif_neg h, dif_neg (by rw [hcard]; exact h)]

/-- Coboundary expansion of `evalFace` for arbitrary vertex subset `A ⊆ Fin (n + 1)`. -/
lemma evalFace_coboundary (S : SimplicialFaceComplex.{u}) {p n : ℕ} (a : Cochain S p)
    (A : Finset (Fin (n + 1))) (σ : S.simplex n) :
    evalFace S (coboundary S p a) A σ = ∑ x ∈ A, evalFace S a (A.erase x) σ := by
  by_cases h : A.card = p + 2
  · unfold evalFace
    rw [dif_pos h, coboundary_apply]
    refine Finset.sum_bij (fun j _ => A.orderEmbOfFin h j) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.orderEmbOfFin_mem A h j
    · intro j₁ _ j₂ _ heq; exact (A.orderEmbOfFin h).injective heq
    · intro x hx
      have hmem : x ∈ Set.range (A.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_univ _, rfl⟩
    · intro j _
      have hxmem : A.orderEmbOfFin h j ∈ A := Finset.orderEmbOfFin_mem A h j
      have hcard : (A.erase (A.orderEmbOfFin h j)).card = p + 1 := by
        rw [Finset.card_erase_of_mem hxmem, h]; rfl
      rw [dif_pos hcard, ← S.restrictFace_succAbove j, ← S.restrictFace_trans]
      have hemb :
          j.succAboveOrderEmb.trans (A.orderEmbOfFin h) =
            (A.erase (A.orderEmbOfFin h j)).orderEmbOfFin hcard := by
        refine Finset.orderEmbOfFin_unique' hcard (fun y => ?_)
        rw [Finset.mem_erase]
        refine ⟨fun heq => Fin.succAbove_ne j y ((A.orderEmbOfFin h).injective heq),
          Finset.orderEmbOfFin_mem A h _⟩
      rw [hemb]
  · rw [show evalFace S (coboundary S p a) A σ = 0 from dif_neg h]
    symm
    refine Finset.sum_eq_zero fun x hx => dif_neg ?_
    rw [Finset.card_erase_of_mem hx]
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega

/-! ## Concrete Sanity Check: The Standard `N`-Simplex Complex -/

/-- The finite simplicial face complex of non-degenerate simplices of the standard `N`-simplex
`Δ^N`, whose `k`-simplices are strictly monotone maps `Fin (k + 1) ↪o Fin (N + 1)`. -/
def stdSimplexComplex (N : ℕ) : SimplicialFaceComplex.{0} where
  simplex k := Fin (k + 1) ↪o Fin (N + 1)
  face i σ := i.succAboveOrderEmb.trans σ
  face_face i j σ hij := by
    rw [← RelEmbedding.trans_assoc, ← RelEmbedding.trans_assoc,
      succAboveOrderEmb_trans_of_le i j hij]

lemma stdSimplexComplex_restrictFace (N : ℕ) {p m : ℕ}
    (f : Fin (p + 1) ↪o Fin (m + 1)) (σ : (stdSimplexComplex N).simplex m) :
    (stdSimplexComplex N).restrictFace f σ = f.trans σ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_orderEmb f)
  induction d with
  | zero =>
    have hf : f = RelEmbedding.refl (· ≤ ·) := orderEmb_fin_self_eq_refl f
    subst hf; rw [(stdSimplexComplex N).restrictFace_refl]; rfl
  | succ d ih =>
    let k := maxMissing f
    let f' := factorThroughSuccAbove f k (maxMissing_not_mem f)
    have hf : f'.trans k.succAboveOrderEmb = f :=
      factorThroughSuccAbove_trans f k (maxMissing_not_mem f)
    rw [← hf, (stdSimplexComplex N).restrictFace_factor, ih f']
    rfl

end SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
