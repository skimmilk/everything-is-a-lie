/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.SteenrodA1Algebra

/-!
# Combinators for Minimal Free `𝒜(1)`-Resolutions

Provides general structural combinators on `GradedA1Module` and `MinimalA1Resolution`:
- `directSumA1`, `prodHom`, and `directSumRes` (finite direct sums of modules and resolutions),
- `suspendHom` and `suspendRes` (degree suspension `Σ^k`),
- `transportRes` (transport along an `𝒜(1)`-homomorphism bijective through degree `T`),
- `weakenResT` (internal-degree restriction `T₁ ≤ T₂`),
- generator-level differential evaluation lemmas `suspendRes_d_gen` and `directSumRes_d_gen_left`.
-/

namespace EverythingIsALie.Topology.AdamsExtGaugeGroups

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra

/-- Direct sum `M ⊕ N` of two graded `𝒜(1)`-modules. -/
def directSumA1 (M N : GradedA1Module) : GradedA1Module where
  carrier t := M.carrier t × N.carrier t
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t := LinearMap.prodMap (M.actSq1 t) (N.actSq1 t)
  actSq2 t := LinearMap.prodMap (M.actSq2 t) (N.actSq2 t)
  sq1_sq1 t x := Prod.ext (M.sq1_sq1 t x.1) (N.sq1_sq1 t x.2)
  sq2_sq2 t x := Prod.ext (M.sq2_sq2 t x.1) (N.sq2_sq2 t x.2)

/-- Transport a minimal resolution along an `𝒜(1)`-homomorphism bijective through degree `T`. -/
def transportRes {M N : GradedA1Module} {S T : ℕ} (e : A1Hom M N)
    (hbij : ∀ t ≤ T, Function.Bijective (e.toFun t))
    (R : MinimalA1Resolution M S T) : MinimalA1Resolution N S T where
  gens := R.gens
  d0 := e.comp R.d0
  d := R.d
  d0_surj t ht := (hbij t ht).2.comp (R.d0_surj t ht)
  exact_zero hS t ht := by
    rw [R.exact_zero hS t ht]
    change _ = LinearMap.ker ((e.toFun t).comp (R.d0.toFun t))
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr (hbij t ht).1)]
  exact_succ := R.exact_succ
  minimal := R.minimal

/-- Restrict a minimal resolution to a smaller internal-degree bound `T₁ ≤ T₂`. -/
def weakenResT {M : GradedA1Module} {S T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (R : MinimalA1Resolution M S T₂) : MinimalA1Resolution M S T₁ where
  gens := R.gens; d0 := R.d0; d := R.d
  d0_surj t ht := R.d0_surj t (le_trans ht hT)
  exact_zero hS t ht := R.exact_zero hS t (le_trans ht hT)
  exact_succ s hs t ht := R.exact_succ s hs t (le_trans ht hT)
  minimal := R.minimal

/-- Suspension functor `Σ^k f : Σ^k M → Σ^k N` on `𝒜(1)`-homomorphisms. -/
def suspendHom (k : ℕ) {M N : GradedA1Module} (f : A1Hom M N) :
    A1Hom (suspend k M) (suspend k N) where
  toFun t :=
    { toFun := fun v h => f.toFun (t - k) (v h)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  map_sq1 t v := funext fun _ => by
    change f.toFun (t + 1 - k) (if h : k ≤ t then M.castDeg _ (M.actSq1 (t - k) (v ⟨h⟩)) else 0) =
      if h : k ≤ t then N.castDeg _ (N.actSq1 (t - k) (f.toFun (t - k) (v ⟨h⟩))) else 0
    split_ifs <;> [rw [f.map_castDeg, f.map_sq1]; exact map_zero _]
  map_sq2 t v := funext fun _ => by
    change f.toFun (t + 2 - k) (if h : k ≤ t then M.castDeg _ (M.actSq2 (t - k) (v ⟨h⟩)) else 0) =
      if h : k ≤ t then N.castDeg _ (N.actSq2 (t - k) (f.toFun (t - k) (v ⟨h⟩))) else 0
    split_ifs <;> [rw [f.map_castDeg, f.map_sq2]; exact map_zero _]

lemma freeA1Sum_castDeg_apply (L : List ℕ) {u₁ u₂ : ℕ} (e : u₁ = u₂)
    (f : (freeA1Sum L).carrier u₁) (i : Fin L.length) (b : Fin 8)
    (hb : L.get i + basisDeg b = u₂) :
    ((freeA1Sum L).castDeg e f) i ⟨b, hb⟩ = f i ⟨b, e ▸ hb⟩ := by subst e; rfl

private lemma list_map_add_get (k : ℕ) (L : List ℕ) (i : Fin L.length) :
    (L.map (· + k)).get ⟨i.1, by simp only [List.length_map]; exact i.isLt⟩ = L.get i + k := by
  simp only [List.get_eq_getElem, List.getElem_map]

private lemma list_map_add_get' (k : ℕ) (L : List ℕ) (i : Fin (L.map (· + k)).length) :
    (L.map (· + k)).get i = L.get ⟨i.1, by simpa using i.isLt⟩ + k := by
  simp only [List.get_eq_getElem, List.getElem_map]

private def suspendFreeToFun (k : ℕ) (L : List ℕ) (t : ℕ)
    (v : (freeA1Sum (L.map (· + k))).carrier t) : (suspend k (freeA1Sum L)).carrier t :=
  fun ⟨hk⟩ i ⟨b, hb⟩ =>
    v ⟨i.1, by simp only [List.length_map]; exact i.isLt⟩ ⟨b, by rw [list_map_add_get]; omega⟩

private def suspendFreeFromFun (k : ℕ) (L : List ℕ) (t : ℕ)
    (v : (suspend k (freeA1Sum L)).carrier t) : (freeA1Sum (L.map (· + k))).carrier t :=
  fun i ⟨b, hb⟩ =>
    have hi := list_map_add_get' k L i
    v ⟨by omega⟩ ⟨i.1, by simpa using i.isLt⟩ ⟨b, by omega⟩

private lemma suspendFree_act_comm (k : ℕ) (L : List ℕ) (g : Fin 8) (t : ℕ)
    (v : (freeA1Sum (L.map (· + k))).carrier t)
    (hkg : k ≤ t + basisDeg g) (i : Fin L.length) (b' : Fin 8)
    (hb' : L.get i + basisDeg b' = t + basisDeg g - k) :
    freeA1ActFun ((L.map (· + k)).get ⟨i.1, by simp only [List.length_map]; exact i.isLt⟩) g t
      (v ⟨i.1, by simp only [List.length_map]; exact i.isLt⟩)
      ⟨b', by rw [list_map_add_get]; omega⟩ =
      (if hk : k ≤ t then
        (freeA1Sum L).castDeg (by omega : t - k + basisDeg g = t + basisDeg g - k)
          (fun j => freeA1ActFun (L.get j) g (t - k) (suspendFreeToFun k L t v ⟨hk⟩ j))
      else 0) i ⟨b', hb'⟩ := by
  split_ifs with hk
  · have hcast := freeA1Sum_castDeg_apply L (by omega : t - k + basisDeg g = t + basisDeg g - k)
      (fun j => freeA1ActFun (L.get j) g (t - k) (suspendFreeToFun k L t v ⟨hk⟩ j)) i b' hb'
    rw [hcast]
    simp only [freeA1ActFun, suspendFreeToFun]
    refine Finset.sum_equiv
      { toFun := fun b => ⟨b.1, by have h1 := list_map_add_get k L i; have h2 := b.2; omega⟩
        invFun := fun b => ⟨b.1, by have h1 := list_map_add_get k L i; have h2 := b.2; omega⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun _ => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
  · refine Finset.sum_eq_zero fun b _ => ?_
    have h1 := list_map_add_get k L i; have h2 := b.2; omega

/-- Canonical `𝒜(1)`-isomorphism `F(L.map (· + k)) → Σ^k F(L)`. -/
def suspendFreeTo (k : ℕ) (L : List ℕ) :
    A1Hom (freeA1Sum (L.map (· + k))) (suspend k (freeA1Sum L)) where
  toFun t :=
    { toFun := suspendFreeToFun k L t
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_sq1 t v := funext fun ⟨h1⟩ => funext fun i => funext fun ⟨b', hb'⟩ =>
    suspendFree_act_comm k L 1 t v h1 i b' hb'
  map_sq2 t v := funext fun ⟨h2⟩ => funext fun i => funext fun ⟨b', hb'⟩ =>
    suspendFree_act_comm k L 2 t v h2 i b' hb'

/-- Inverse `𝒜(1)`-isomorphism `Σ^k F(L) → F(L.map (· + k))`. -/
def suspendFreeFrom (k : ℕ) (L : List ℕ) :
    A1Hom (suspend k (freeA1Sum L)) (freeA1Sum (L.map (· + k))) where
  toFun t :=
    { toFun := suspendFreeFromFun k L t
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_sq1 t v := funext fun i => funext fun ⟨b', hb'⟩ => by
    have hi := list_map_add_get' k L i
    exact (suspendFree_act_comm k L 1 t (suspendFreeFromFun k L t v)
      (by simp only [basisDeg] at hb' ⊢; omega) ⟨i.1, by simpa using i.isLt⟩ b'
      (by simp only [basisDeg] at hb' ⊢; omega)).symm
  map_sq2 t v := funext fun i => funext fun ⟨b', hb'⟩ => by
    have hi := list_map_add_get' k L i
    exact (suspendFree_act_comm k L 2 t (suspendFreeFromFun k L t v)
      (by simp only [basisDeg] at hb' ⊢; omega) ⟨i.1, by simpa using i.isLt⟩ b'
      (by simp only [basisDeg] at hb' ⊢; omega)).symm

private lemma suspendFreeTo_gen (k : ℕ) (L : List ℕ) (j : Fin (L.map (· + k)).length) :
    have hj : j.1 < L.length := by simpa using j.isLt
    have hgj := list_map_add_get' k L j
    (suspendFreeTo k L).toFun ((L.map (· + k)).get j) (freeA1SumGen (L.map (· + k)) j) ⟨by omega⟩ =
      (freeA1Sum L).castDeg (by omega) (freeA1SumGen L ⟨j.1, hj⟩) := by
  intro hj hgj; funext j' ⟨b', hb'⟩
  rw [freeA1Sum_castDeg_apply]
  change (if (⟨j'.1, _⟩ : Fin (L.map (· + k)).length) = j ∧ b' = 0 then 1 else 0) =
         (if j' = ⟨j.1, hj⟩ ∧ b' = 0 then 1 else 0)
  simp only [Fin.ext_iff]

/-- Suspension of a minimal `𝒜(1)`-resolution: shifts generator degrees by `+k` and raises
the internal-degree bound from `T` to `T + k`. -/
def suspendRes (k : ℕ) {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) :
    MinimalA1Resolution (suspend k M) S (T + k) where
  gens s := (R.gens s).map (· + k)
  d0 := (suspendHom k R.d0).comp (suspendFreeTo k (R.gens 0))
  d s := ((suspendFreeFrom k (R.gens s)).comp (suspendHom k (R.d s))).comp
    (suspendFreeTo k (R.gens (s + 1)))
  d0_surj t ht y := by
    by_cases hk : k ≤ t
    · obtain ⟨x, hx⟩ := R.d0_surj (t - k) (by omega) (y ⟨hk⟩)
      exact ⟨(suspendFreeFrom k (R.gens 0)).toFun t (fun _ => x), funext fun _ => hx⟩
    · exact ⟨0, funext fun ⟨h⟩ => absurd h hk⟩
  exact_zero hS t ht := by
    ext v; constructor
    · rintro ⟨u, rfl⟩; funext ⟨hk⟩
      have hm : (R.d 0).toFun (t - k) ((suspendFreeTo k (R.gens 1)).toFun t u ⟨hk⟩) ∈
          LinearMap.range ((R.d 0).toFun (t - k)) := ⟨_, rfl⟩
      rw [R.exact_zero hS (t - k) (by omega)] at hm; exact hm
    · intro hv
      by_cases hk : k ≤ t
      · have hker : (suspendFreeTo k (R.gens 0)).toFun t v ⟨hk⟩ ∈
            LinearMap.ker (R.d0.toFun (t - k)) := congrFun hv ⟨hk⟩
        rw [← R.exact_zero hS (t - k) (by omega)] at hker
        rcases hker with ⟨u, hu⟩
        refine ⟨(suspendFreeFrom k (R.gens 1)).toFun t (fun _ => u),
          funext fun i => funext fun ⟨b, hb⟩ => ?_⟩
        have hi := list_map_add_get' k (R.gens 0) i
        exact congrFun (congrFun hu ⟨i.1, by simpa using i.isLt⟩) ⟨b, by omega⟩
      · refine ⟨0, funext fun i => funext fun ⟨b, hb⟩ => ?_⟩
        have hi := list_map_add_get' k (R.gens 0) i; omega
  exact_succ s hs t ht := by
    ext v; constructor
    · rintro ⟨u, rfl⟩; funext i ⟨b, hb⟩
      have hi := list_map_add_get' k (R.gens s) i
      have hm : (R.d (s + 1)).toFun (t - k) ((suspendFreeTo k (R.gens (s + 2))).toFun t u ⟨by omega⟩) ∈
          LinearMap.range ((R.d (s + 1)).toFun (t - k)) := ⟨_, rfl⟩
      rw [R.exact_succ s hs (t - k) (by omega)] at hm
      exact congrFun (congrFun hm ⟨i.1, by simpa using i.isLt⟩) ⟨b, by omega⟩
    · intro hv
      by_cases hk : k ≤ t
      · have hker : (suspendFreeTo k (R.gens (s + 1))).toFun t v ⟨hk⟩ ∈
            LinearMap.ker ((R.d s).toFun (t - k)) := funext fun i => funext fun ⟨b, hb⟩ =>
          congrFun (congrFun hv ⟨i.1, by simp only [List.length_map]; exact i.isLt⟩)
            ⟨b, by rw [list_map_add_get]; omega⟩
        rw [← R.exact_succ s hs (t - k) (by omega)] at hker
        rcases hker with ⟨u, hu⟩
        refine ⟨(suspendFreeFrom k (R.gens (s + 2))).toFun t (fun _ => u),
          funext fun i => funext fun ⟨b, hb⟩ => ?_⟩
        have hi := list_map_add_get' k (R.gens (s + 1)) i
        exact congrFun (congrFun hu ⟨i.1, by simpa using i.isLt⟩) ⟨b, by omega⟩
      · refine ⟨0, funext fun i => funext fun ⟨b, hb⟩ => ?_⟩
        have hi := list_map_add_get' k (R.gens (s + 1)) i; omega
  minimal s hs j i h := by
    have hj : j.1 < (R.gens (s + 1)).length := by simpa using j.isLt
    have hi : i.1 < (R.gens s).length := by simpa using i.isLt
    have hgj := list_map_add_get' k (R.gens (s + 1)) j
    have hgi := list_map_add_get' k (R.gens s) i
    change ((R.d s).toFun _ ((suspendFreeTo k (R.gens (s + 1))).toFun _ _ ⟨by omega⟩))
      ⟨i.1, hi⟩ ⟨0, by omega⟩ = 0
    rw [suspendFreeTo_gen k (R.gens (s + 1)) j, (R.d s).map_castDeg, freeA1Sum_castDeg_apply]
    exact R.minimal s hs ⟨j.1, hj⟩ ⟨i.1, hi⟩ (by omega)

/-- Evaluation of `(suspendRes k R).d s` on generator `j` at `(i, b)`. -/
lemma suspendRes_d_gen (k : ℕ) {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T)
    (s : ℕ) (j : Fin ((R.gens (s + 1)).map (· + k)).length)
    (i : Fin ((R.gens s).map (· + k)).length) (b : Fin 8)
    (hb : ((R.gens s).map (· + k)).get i + basisDeg b = ((R.gens (s + 1)).map (· + k)).get j) :
    ((suspendRes k R).d s).toFun (((R.gens (s + 1)).map (· + k)).get j)
      (freeA1SumGen ((R.gens (s + 1)).map (· + k)) j) i ⟨b, hb⟩ =
    (R.d s).toFun ((R.gens (s + 1)).get ⟨j.1, by simpa using j.isLt⟩)
      (freeA1SumGen (R.gens (s + 1)) ⟨j.1, by simpa using j.isLt⟩)
      ⟨i.1, by simpa using i.isLt⟩
      ⟨b, by have := list_map_add_get' k (R.gens (s + 1)) j
             have := list_map_add_get' k (R.gens s) i; omega⟩ := by
  have hgj := list_map_add_get' k (R.gens (s + 1)) j
  change ((R.d s).toFun _ ((suspendFreeTo k (R.gens (s + 1))).toFun _ _ ⟨by omega⟩))
    ⟨i.1, by simpa using i.isLt⟩ ⟨b, _⟩ = _
  rw [suspendFreeTo_gen k (R.gens (s + 1)) j, (R.d s).map_castDeg, freeA1Sum_castDeg_apply]

private lemma list_append_get_left {L₁ L₂ : List ℕ} (i : Fin L₁.length) :
    (L₁ ++ L₂).get ⟨i.1, by simp only [List.length_append]; omega⟩ = L₁.get i := by
  simp only [List.get_eq_getElem, List.getElem_append_left i.isLt]

private lemma list_append_get_right {L₁ L₂ : List ℕ} (j : Fin L₂.length) :
    (L₁ ++ L₂).get ⟨L₁.length + j.1, by simp only [List.length_append]; omega⟩ = L₂.get j := by
  simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right L₁.length j.1),
    Nat.add_sub_cancel_left]

private lemma list_append_get_lt {L₁ L₂ : List ℕ} (i : Fin (L₁ ++ L₂).length) (h : i.1 < L₁.length) :
    (L₁ ++ L₂).get i = L₁.get ⟨i.1, h⟩ := by
  simp only [List.get_eq_getElem, List.getElem_append_left h]

private lemma list_append_get_ge {L₁ L₂ : List ℕ} (i : Fin (L₁ ++ L₂).length) (h : ¬ i.1 < L₁.length) :
    (L₁ ++ L₂).get i = L₂.get ⟨i.1 - L₁.length, by
      have := i.isLt; simp only [List.length_append] at this; omega⟩ := by
  simp only [List.get_eq_getElem, List.getElem_append_right (Nat.le_of_not_lt h)]

private lemma freeA1ActFun_congr_deg {d₁ d₂ : ℕ} (hd : d₁ = d₂) (g : Fin 8) (t : ℕ)
    (f₁ : FreeA1Carrier d₁ t) (f₂ : FreeA1Carrier d₂ t)
    (hf : ∀ b (h₁ : d₁ + basisDeg b = t), f₁ ⟨b, h₁⟩ = f₂ ⟨b, hd ▸ h₁⟩)
    (b' : Fin 8) (h₁ : d₁ + basisDeg b' = t + basisDeg g) :
    freeA1ActFun d₁ g t f₁ ⟨b', h₁⟩ = freeA1ActFun d₂ g t f₂ ⟨b', hd ▸ h₁⟩ := by
  subst hd; exact Finset.sum_congr rfl fun b _ => by rw [hf b.1 b.2]

private lemma freeA1Sum_congr_idx {L : List ℕ} {t : ℕ} (v : (freeA1Sum L).carrier t)
    {i₁ i₂ : Fin L.length} (hi : i₁ = i₂) (b : Fin 8) (h₁ : L.get i₁ + basisDeg b = t) :
    v i₁ ⟨b, h₁⟩ = v i₂ ⟨b, hi ▸ h₁⟩ := by subst hi; rfl

private def appendFreeToFun (L₁ L₂ : List ℕ) (t : ℕ) (v : (freeA1Sum (L₁ ++ L₂)).carrier t) :
    (directSumA1 (freeA1Sum L₁) (freeA1Sum L₂)).carrier t :=
  (fun i ⟨b, hb⟩ => v ⟨i.1, by simp only [List.length_append]; omega⟩
     ⟨b, by rw [list_append_get_left]; exact hb⟩,
   fun j ⟨b, hb⟩ => v ⟨L₁.length + j.1, by simp only [List.length_append]; omega⟩
     ⟨b, by rw [list_append_get_right]; exact hb⟩)

private def appendFreeFromFun (L₁ L₂ : List ℕ) (t : ℕ)
    (p : (directSumA1 (freeA1Sum L₁) (freeA1Sum L₂)).carrier t) :
    (freeA1Sum (L₁ ++ L₂)).carrier t :=
  fun i ⟨b, hb⟩ =>
    if h : i.1 < L₁.length then
      p.1 ⟨i.1, h⟩ ⟨b, by have := list_append_get_left (L₂ := L₂) ⟨i.1, h⟩; rw [← this]; exact hb⟩
    else
      p.2 ⟨i.1 - L₁.length, by have := i.isLt; simp only [List.length_append] at this; omega⟩
        ⟨b, by rw [← list_append_get_ge i h]; exact hb⟩

/-- Canonical `𝒜(1)`-isomorphism `F(L₁ ++ L₂) → F(L₁) ⊕ F(L₂)`. -/
def appendFreeTo (L₁ L₂ : List ℕ) :
    A1Hom (freeA1Sum (L₁ ++ L₂)) (directSumA1 (freeA1Sum L₁) (freeA1Sum L₂)) where
  toFun t :=
    { toFun := appendFreeToFun L₁ L₂ t
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_sq1 t v := Prod.ext
    (funext fun i => funext fun ⟨b', hb'⟩ =>
      freeA1ActFun_congr_deg (list_append_get_left i) 1 t
        (v ⟨i.1, by simp only [List.length_append]; omega⟩) ((appendFreeToFun L₁ L₂ t v).1 i)
        (fun _ _ => rfl) b' (by rw [list_append_get_left]; exact hb'))
    (funext fun j => funext fun ⟨b', hb'⟩ =>
      freeA1ActFun_congr_deg (list_append_get_right j) 1 t
        (v ⟨L₁.length + j.1, by simp only [List.length_append]; omega⟩) ((appendFreeToFun L₁ L₂ t v).2 j)
        (fun _ _ => rfl) b' (by rw [list_append_get_right]; exact hb'))
  map_sq2 t v := Prod.ext
    (funext fun i => funext fun ⟨b', hb'⟩ =>
      freeA1ActFun_congr_deg (list_append_get_left i) 2 t
        (v ⟨i.1, by simp only [List.length_append]; omega⟩) ((appendFreeToFun L₁ L₂ t v).1 i)
        (fun _ _ => rfl) b' (by rw [list_append_get_left]; exact hb'))
    (funext fun j => funext fun ⟨b', hb'⟩ =>
      freeA1ActFun_congr_deg (list_append_get_right j) 2 t
        (v ⟨L₁.length + j.1, by simp only [List.length_append]; omega⟩) ((appendFreeToFun L₁ L₂ t v).2 j)
        (fun _ _ => rfl) b' (by rw [list_append_get_right]; exact hb'))

/-- Inverse `𝒜(1)`-isomorphism `F(L₁) ⊕ F(L₂) → F(L₁ ++ L₂)`. -/
def appendFreeFrom (L₁ L₂ : List ℕ) :
    A1Hom (directSumA1 (freeA1Sum L₁) (freeA1Sum L₂)) (freeA1Sum (L₁ ++ L₂)) where
  toFun t :=
    { toFun := appendFreeFromFun L₁ L₂ t
      map_add' := fun x y => funext fun i => funext fun ⟨b, hb⟩ => by
        show appendFreeFromFun L₁ L₂ t (x + y) i ⟨b, hb⟩ =
          appendFreeFromFun L₁ L₂ t x i ⟨b, hb⟩ + appendFreeFromFun L₁ L₂ t y i ⟨b, hb⟩
        simp only [appendFreeFromFun]; split_ifs <;> rfl
      map_smul' := fun c x => funext fun i => funext fun ⟨b, hb⟩ => by
        show appendFreeFromFun L₁ L₂ t (c • x) i ⟨b, hb⟩ =
          c • appendFreeFromFun L₁ L₂ t x i ⟨b, hb⟩
        simp only [appendFreeFromFun]; split_ifs <;> rfl }
  map_sq1 t p := funext fun i => funext fun ⟨b', hb'⟩ => by
    show appendFreeFromFun L₁ L₂ (t + 1)
      (fun j => freeA1ActFun (L₁.get j) 1 t (p.1 j),
       fun j => freeA1ActFun (L₂.get j) 1 t (p.2 j)) i ⟨b', hb'⟩ =
      freeA1ActFun ((L₁ ++ L₂).get i) 1 t (appendFreeFromFun L₁ L₂ t p i) ⟨b', hb'⟩
    simp only [appendFreeFromFun]; split_ifs with h
    · exact (freeA1ActFun_congr_deg (list_append_get_left (L₂ := L₂) ⟨i.1, h⟩) 1 t _ _
        (fun b hb => by simp only [appendFreeFromFun, dif_pos h]) b' _).symm
    · exact (freeA1ActFun_congr_deg (list_append_get_ge i h) 1 t _ _
        (fun b hb => by simp only [appendFreeFromFun, dif_neg h]) b' _).symm
  map_sq2 t p := funext fun i => funext fun ⟨b', hb'⟩ => by
    show appendFreeFromFun L₁ L₂ (t + 2)
      (fun j => freeA1ActFun (L₁.get j) 2 t (p.1 j),
       fun j => freeA1ActFun (L₂.get j) 2 t (p.2 j)) i ⟨b', hb'⟩ =
      freeA1ActFun ((L₁ ++ L₂).get i) 2 t (appendFreeFromFun L₁ L₂ t p i) ⟨b', hb'⟩
    simp only [appendFreeFromFun]; split_ifs with h
    · exact (freeA1ActFun_congr_deg (list_append_get_left (L₂ := L₂) ⟨i.1, h⟩) 2 t _ _
        (fun b hb => by simp only [appendFreeFromFun, dif_pos h]) b' _).symm
    · exact (freeA1ActFun_congr_deg (list_append_get_ge i h) 2 t _ _
        (fun b hb => by simp only [appendFreeFromFun, dif_neg h]) b' _).symm

private lemma appendFreeTo_from (L₁ L₂ : List ℕ) (t : ℕ)
    (p : (directSumA1 (freeA1Sum L₁) (freeA1Sum L₂)).carrier t) :
    (appendFreeTo L₁ L₂).toFun t ((appendFreeFrom L₁ L₂).toFun t p) = p :=
  Prod.ext
    (funext fun i => funext fun ⟨b, hb⟩ => by
      show appendFreeFromFun L₁ L₂ t p ⟨i.1, by simp only [List.length_append]; omega⟩
        ⟨b, by rw [list_append_get_left]; exact hb⟩ = p.1 i ⟨b, hb⟩
      simp only [appendFreeFromFun, dif_pos i.isLt])
    (funext fun j => funext fun ⟨b, hb⟩ => by
      show appendFreeFromFun L₁ L₂ t p ⟨L₁.length + j.1, by simp only [List.length_append]; omega⟩
        ⟨b, by rw [list_append_get_right]; exact hb⟩ = p.2 j ⟨b, hb⟩
      simp only [appendFreeFromFun, dif_neg (show ¬ L₁.length + j.1 < L₁.length by omega)]
      exact freeA1Sum_congr_idx p.2 (Fin.ext (by simp)) b _)

private lemma appendFreeFrom_to (L₁ L₂ : List ℕ) (t : ℕ)
    (v : (freeA1Sum (L₁ ++ L₂)).carrier t) :
    (appendFreeFrom L₁ L₂).toFun t ((appendFreeTo L₁ L₂).toFun t v) = v :=
  funext fun i => funext fun ⟨b, hb⟩ => by
    show appendFreeFromFun L₁ L₂ t (appendFreeToFun L₁ L₂ t v) i ⟨b, hb⟩ = v i ⟨b, hb⟩
    simp only [appendFreeFromFun, appendFreeToFun]
    split_ifs with h
    · rfl
    · exact freeA1Sum_congr_idx v (Fin.ext (by dsimp only; omega)) b _

/-- Product of two `𝒜(1)`-homomorphisms on `directSumA1`. -/
def prodHom {M₁ M₂ N₁ N₂ : GradedA1Module} (f : A1Hom M₁ N₁) (g : A1Hom M₂ N₂) :
    A1Hom (directSumA1 M₁ M₂) (directSumA1 N₁ N₂) where
  toFun t := LinearMap.prodMap (f.toFun t) (g.toFun t)
  map_sq1 t x := Prod.ext (f.map_sq1 t x.1) (g.map_sq1 t x.2)
  map_sq2 t x := Prod.ext (f.map_sq2 t x.1) (g.map_sq2 t x.2)

private lemma appendFreeTo_gen_left (L₁ L₂ : List ℕ) (j : Fin (L₁ ++ L₂).length)
    (hj : j.1 < L₁.length) :
    ((appendFreeTo L₁ L₂).toFun ((L₁ ++ L₂).get j) (freeA1SumGen (L₁ ++ L₂) j)).1 =
      (freeA1Sum L₁).castDeg (list_append_get_left (L₂ := L₂) ⟨j.1, hj⟩).symm
        (freeA1SumGen L₁ ⟨j.1, hj⟩) := by
  funext i' ⟨b', hb'⟩; rw [freeA1Sum_castDeg_apply]
  change (if (⟨i'.1, _⟩ : Fin (L₁ ++ L₂).length) = j ∧ b' = 0 then 1 else 0) =
         (if i' = ⟨j.1, hj⟩ ∧ b' = 0 then 1 else 0)
  simp only [Fin.ext_iff]

private lemma appendFreeTo_gen_right (L₁ L₂ : List ℕ) (j : Fin (L₁ ++ L₂).length)
    (hj : ¬ j.1 < L₁.length) :
    have hj2 : j.1 - L₁.length < L₂.length := by
      have := j.isLt; simp only [List.length_append] at this; omega
    ((appendFreeTo L₁ L₂).toFun ((L₁ ++ L₂).get j) (freeA1SumGen (L₁ ++ L₂) j)).2 =
      (freeA1Sum L₂).castDeg (list_append_get_ge j hj).symm
        (freeA1SumGen L₂ ⟨j.1 - L₁.length, hj2⟩) := by
  intro hj2; funext j' ⟨b', hb'⟩; rw [freeA1Sum_castDeg_apply]
  change (if (⟨L₁.length + j'.1, _⟩ : Fin (L₁ ++ L₂).length) = j ∧ b' = 0 then 1 else 0) =
         (if j' = ⟨j.1 - L₁.length, hj2⟩ ∧ b' = 0 then 1 else 0)
  simp only [Fin.ext_iff]
  have hiff : L₁.length + j'.1 = j.1 ↔ j'.1 = j.1 - L₁.length := by omega
  simp only [hiff]

/-- Direct sum of two minimal `𝒜(1)`-resolutions. -/
def directSumRes {M₁ M₂ : GradedA1Module} {S T : ℕ}
    (R₁ : MinimalA1Resolution M₁ S T) (R₂ : MinimalA1Resolution M₂ S T) :
    MinimalA1Resolution (directSumA1 M₁ M₂) S T where
  gens s := R₁.gens s ++ R₂.gens s
  d0 := (prodHom R₁.d0 R₂.d0).comp (appendFreeTo (R₁.gens 0) (R₂.gens 0))
  d s := ((appendFreeFrom (R₁.gens s) (R₂.gens s)).comp (prodHom (R₁.d s) (R₂.d s))).comp
    (appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1)))
  d0_surj t ht y := by
    obtain ⟨x₁, hx₁⟩ := R₁.d0_surj t ht y.1; obtain ⟨x₂, hx₂⟩ := R₂.d0_surj t ht y.2
    refine ⟨(appendFreeFrom (R₁.gens 0) (R₂.gens 0)).toFun t (x₁, x₂), ?_⟩
    have htf := appendFreeTo_from (R₁.gens 0) (R₂.gens 0) t (x₁, x₂)
    change (prodHom R₁.d0 R₂.d0).toFun t ((appendFreeTo (R₁.gens 0) (R₂.gens 0)).toFun t
      ((appendFreeFrom (R₁.gens 0) (R₂.gens 0)).toFun t (x₁, x₂))) = y
    rw [htf]; exact Prod.ext hx₁ hx₂
  exact_zero hS t ht := by
    ext v; constructor
    · rintro ⟨u, rfl⟩
      have htf := appendFreeTo_from (R₁.gens 0) (R₂.gens 0) t
        ((prodHom (R₁.d 0) (R₂.d 0)).toFun t ((appendFreeTo (R₁.gens 1) (R₂.gens 1)).toFun t u))
      change (prodHom R₁.d0 R₂.d0).toFun t ((appendFreeTo (R₁.gens 0) (R₂.gens 0)).toFun t
        ((appendFreeFrom (R₁.gens 0) (R₂.gens 0)).toFun t _)) = 0
      rw [htf]
      have h1 : (R₁.d 0).toFun t ((appendFreeTo (R₁.gens 1) (R₂.gens 1)).toFun t u).1 ∈
          LinearMap.ker (R₁.d0.toFun t) := by rw [← R₁.exact_zero hS t ht]; exact ⟨_, rfl⟩
      have h2 : (R₂.d 0).toFun t ((appendFreeTo (R₁.gens 1) (R₂.gens 1)).toFun t u).2 ∈
          LinearMap.ker (R₂.d0.toFun t) := by rw [← R₂.exact_zero hS t ht]; exact ⟨_, rfl⟩
      exact Prod.ext h1 h2
    · intro hv
      have h1 : ((appendFreeTo (R₁.gens 0) (R₂.gens 0)).toFun t v).1 ∈
          LinearMap.ker (R₁.d0.toFun t) := congrArg Prod.fst hv
      have h2 : ((appendFreeTo (R₁.gens 0) (R₂.gens 0)).toFun t v).2 ∈
          LinearMap.ker (R₂.d0.toFun t) := congrArg Prod.snd hv
      rw [← R₁.exact_zero hS t ht] at h1; rw [← R₂.exact_zero hS t ht] at h2
      rcases h1 with ⟨u₁, hu₁⟩; rcases h2 with ⟨u₂, hu₂⟩
      refine ⟨(appendFreeFrom (R₁.gens 1) (R₂.gens 1)).toFun t (u₁, u₂), ?_⟩
      have htf := appendFreeTo_from (R₁.gens 1) (R₂.gens 1) t (u₁, u₂)
      change (appendFreeFrom (R₁.gens 0) (R₂.gens 0)).toFun t ((prodHom (R₁.d 0) (R₂.d 0)).toFun t
        ((appendFreeTo (R₁.gens 1) (R₂.gens 1)).toFun t
          ((appendFreeFrom (R₁.gens 1) (R₂.gens 1)).toFun t (u₁, u₂)))) = v
      rw [htf]
      have hpair : (prodHom (R₁.d 0) (R₂.d 0)).toFun t (u₁, u₂) =
          (appendFreeTo (R₁.gens 0) (R₂.gens 0)).toFun t v := Prod.ext hu₁ hu₂
      rw [hpair, appendFreeFrom_to]
  exact_succ s hs t ht := by
    ext v; constructor
    · rintro ⟨u, rfl⟩
      have htf := appendFreeTo_from (R₁.gens (s + 1)) (R₂.gens (s + 1)) t
        ((prodHom (R₁.d (s + 1)) (R₂.d (s + 1))).toFun t
          ((appendFreeTo (R₁.gens (s + 2)) (R₂.gens (s + 2))).toFun t u))
      change (appendFreeFrom (R₁.gens s) (R₂.gens s)).toFun t ((prodHom (R₁.d s) (R₂.d s)).toFun t
        ((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun t
          ((appendFreeFrom (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun t _))) = 0
      rw [htf]
      have h1 : (R₁.d (s + 1)).toFun t
          ((appendFreeTo (R₁.gens (s + 2)) (R₂.gens (s + 2))).toFun t u).1 ∈
          LinearMap.ker ((R₁.d s).toFun t) := by rw [← R₁.exact_succ s hs t ht]; exact ⟨_, rfl⟩
      have h2 : (R₂.d (s + 1)).toFun t
          ((appendFreeTo (R₁.gens (s + 2)) (R₂.gens (s + 2))).toFun t u).2 ∈
          LinearMap.ker ((R₂.d s).toFun t) := by rw [← R₂.exact_succ s hs t ht]; exact ⟨_, rfl⟩
      have hzero : (prodHom (R₁.d s) (R₂.d s)).toFun t
          ((prodHom (R₁.d (s + 1)) (R₂.d (s + 1))).toFun t
            ((appendFreeTo (R₁.gens (s + 2)) (R₂.gens (s + 2))).toFun t u)) = 0 :=
        Prod.ext h1 h2
      rw [hzero, map_zero]
    · intro hv
      have hv' := congrArg ((appendFreeTo (R₁.gens s) (R₂.gens s)).toFun t) hv
      have htf0 := appendFreeTo_from (R₁.gens s) (R₂.gens s) t
        ((prodHom (R₁.d s) (R₂.d s)).toFun t
          ((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun t v))
      change (appendFreeTo (R₁.gens s) (R₂.gens s)).toFun t
        ((appendFreeFrom (R₁.gens s) (R₂.gens s)).toFun t _) = 0 at hv'
      rw [htf0] at hv'
      have h1 : ((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun t v).1 ∈
          LinearMap.ker ((R₁.d s).toFun t) := congrArg Prod.fst hv'
      have h2 : ((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun t v).2 ∈
          LinearMap.ker ((R₂.d s).toFun t) := congrArg Prod.snd hv'
      rw [← R₁.exact_succ s hs t ht] at h1; rw [← R₂.exact_succ s hs t ht] at h2
      rcases h1 with ⟨u₁, hu₁⟩; rcases h2 with ⟨u₂, hu₂⟩
      refine ⟨(appendFreeFrom (R₁.gens (s + 2)) (R₂.gens (s + 2))).toFun t (u₁, u₂), ?_⟩
      have htf := appendFreeTo_from (R₁.gens (s + 2)) (R₂.gens (s + 2)) t (u₁, u₂)
      change (appendFreeFrom (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun t
        ((prodHom (R₁.d (s + 1)) (R₂.d (s + 1))).toFun t
          ((appendFreeTo (R₁.gens (s + 2)) (R₂.gens (s + 2))).toFun t
            ((appendFreeFrom (R₁.gens (s + 2)) (R₂.gens (s + 2))).toFun t (u₁, u₂)))) = v
      rw [htf]
      have hpair : (prodHom (R₁.d (s + 1)) (R₂.d (s + 1))).toFun t (u₁, u₂) =
          (appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun t v := Prod.ext hu₁ hu₂
      rw [hpair, appendFreeFrom_to]
  minimal s hs j i h := by
    change (if hi : i.1 < (R₁.gens s).length then
      (R₁.d s).toFun _ (((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun _
        (freeA1SumGen _ j)).1) ⟨i.1, hi⟩ _
      else
      (R₂.d s).toFun _ (((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun _
        (freeA1SumGen _ j)).2) ⟨i.1 - (R₁.gens s).length, _⟩ _) = 0
    split_ifs with hi
    · by_cases hj : j.1 < (R₁.gens (s + 1)).length
      · rw [appendFreeTo_gen_left (R₁.gens (s + 1)) (R₂.gens (s + 1)) j hj,
          (R₁.d s).map_castDeg, freeA1Sum_castDeg_apply]
        have := list_append_get_lt i hi; have := list_append_get_lt j hj
        exact R₁.minimal s hs ⟨j.1, hj⟩ ⟨i.1, hi⟩ (by omega)
      · have h0 : ((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun _
            (freeA1SumGen _ j)).1 = 0 :=
          funext fun i' => funext fun ⟨b', _⟩ => by
            change (if (⟨i'.1, _⟩ : Fin _) = j ∧ b' = 0 then 1 else 0) = 0
            simp only [Fin.ext_iff]; have := i'.isLt; rw [if_neg (by omega)]
        rw [h0, map_zero]; rfl
    · by_cases hj : j.1 < (R₁.gens (s + 1)).length
      · have h0 : ((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun _
            (freeA1SumGen _ j)).2 = 0 :=
          funext fun j' => funext fun ⟨b', _⟩ => by
            change (if (⟨(R₁.gens (s + 1)).length + j'.1, _⟩ : Fin _) = j ∧ b' = 0 then 1 else 0) = 0
            simp only [Fin.ext_iff]; rw [if_neg (by omega)]
        rw [h0, map_zero]; rfl
      · rw [appendFreeTo_gen_right (R₁.gens (s + 1)) (R₂.gens (s + 1)) j hj,
          (R₂.d s).map_castDeg, freeA1Sum_castDeg_apply]
        have := list_append_get_ge i hi; have := list_append_get_ge j hj
        exact R₂.minimal s hs ⟨j.1 - (R₁.gens (s + 1)).length, by
          have := j.isLt; simp only [List.length_append] at this; omega⟩
          ⟨i.1 - (R₁.gens s).length, by
          have := i.isLt; simp only [List.length_append] at this; omega⟩ (by omega)

/-- Evaluation of `(directSumRes R₁ R₂).d s` on a left-summand generator `j` at a left index `i`. -/
lemma directSumRes_d_gen_left {M₁ M₂ : GradedA1Module} {S T : ℕ}
    (R₁ : MinimalA1Resolution M₁ S T) (R₂ : MinimalA1Resolution M₂ S T) (s : ℕ)
    (j : Fin (R₁.gens (s + 1) ++ R₂.gens (s + 1)).length) (hj : j.1 < (R₁.gens (s + 1)).length)
    (i : Fin (R₁.gens s ++ R₂.gens s).length) (hi : i.1 < (R₁.gens s).length) (b : Fin 8)
    (hb : (R₁.gens s ++ R₂.gens s).get i + basisDeg b =
      (R₁.gens (s + 1) ++ R₂.gens (s + 1)).get j) :
    ((directSumRes R₁ R₂).d s).toFun ((R₁.gens (s + 1) ++ R₂.gens (s + 1)).get j)
      (freeA1SumGen (R₁.gens (s + 1) ++ R₂.gens (s + 1)) j) i ⟨b, hb⟩ =
    (R₁.d s).toFun ((R₁.gens (s + 1)).get ⟨j.1, hj⟩)
      (freeA1SumGen (R₁.gens (s + 1)) ⟨j.1, hj⟩) ⟨i.1, hi⟩
      ⟨b, by have := list_append_get_lt i hi; have := list_append_get_lt j hj; omega⟩ := by
  change (if h : i.1 < (R₁.gens s).length then
    (R₁.d s).toFun _ (((appendFreeTo (R₁.gens (s + 1)) (R₂.gens (s + 1))).toFun _
      (freeA1SumGen _ j)).1) ⟨i.1, h⟩ _ else _) = _
  rw [dif_pos hi, appendFreeTo_gen_left (R₁.gens (s + 1)) (R₂.gens (s + 1)) j hj,
    (R₁.d s).map_castDeg, freeA1Sum_castDeg_apply]

end EverythingIsALie.Topology.AdamsExtGaugeGroups
