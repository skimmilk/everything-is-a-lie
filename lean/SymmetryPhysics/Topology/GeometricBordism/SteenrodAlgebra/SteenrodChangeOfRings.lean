/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodInduction

/-!
# Exact Change-of-Rings Adjunction and `Ext` Isomorphism

Establishes the change-of-rings adjunction between `induceA1ToA` (`𝒜 ⊗_{𝒜(1)} -`) and
`restrictAToA1` (`Res^{𝒜}_{𝒜(1)}`) and applies it to minimal `𝒜(1)`-resolutions:

1. `induceUnit M : A1Hom M (restrictAToA1 (induceA1ToA M))` sending `m ↦ 1 ⊗ m`.
2. `changeOfRingsHomEquiv : AHom (induceA1ToA M) N ≃ₗ[ZMod 2] A1Hom M (restrictAToA1 N)`
   with naturality `changeOfRingsHomEquiv_natural`.
3. `freeASum`, `freeASumHomEquiv`, and `inducedResolution_exact` (exactness of the induced
   free `𝒜`-resolution `𝒜 ⊗_{𝒜(1)} R` of `𝒜 ⊗_{𝒜(1)} M`).
4. `ext_changeOfRings_equiv`: for a chosen truncated minimal `𝒜(1)`-resolution `R`, the
   cohomology `inducedExt R s t` computed from the induced free `𝒜`-resolution is linearly
   isomorphic to `R.ext s t` (`finrank_inducedExt`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct
open SymmetryPhysics.Topology.SteenrodA1Algebra

private lemma induceUnit_sq_aux (M : GradedA1Module) (b : Fin 8) (q : ℕ) (m : M.carrier q) :
    induceSingleVec M 0 (Nat.zero_le (q + basisDeg b))
      (⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ ⊗ₜ[ZMod 2]
        M.castDeg (Nat.sub_zero (q + basisDeg b)).symm (M.actBasis b q m)) =
    induceActA M (basisDeg b) q ⟨a1BasisImg b, a1BasisImg_mem_deg b⟩
      (induceSingleVec M 0 (Nat.zero_le q)
        (⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ ⊗ₜ[ZMod 2]
          M.castDeg (Nat.sub_zero q).symm m)) := by
  rw [induceActA_singleVec]
  simp only [induceActBlock, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
  have hsymm : (steenrodFreeOverA1Equiv (basisDeg b + 0)).symm
      ⟨a1BasisImg b * 1, mul_mem_steenrodDeg (a1BasisImg_mem_deg b) one_mem_steenrodDeg⟩ =
      fun i => if h : i.1 = b then
        (show 0 = basisDeg b + 0 - basisDeg i.1 by rw [h]; omega) ▸
          ⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ else 0 := by
    apply (steenrodFreeOverA1Equiv (basisDeg b + 0)).injective
    rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
    simp only [steenrodFreeOverA1Equiv, LinearEquiv.ofBijective_apply, a1RightMulMap,
      LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single (⟨b, by omega⟩ : { i : Fin 8 // basisDeg i ≤ basisDeg b + 0 })]
    · simp only [↓reduceDIte, mul_one]
      have hval : ∀ {a c : ℕ} (h : a = c) (w : a1Compl a),
          ((h ▸ w : a1Compl c) : steenrodDeg c).1 = w.1.1 := by rintro a _ rfl _; rfl
      rw [hval, one_mul]
    · intro i _ hne
      simp only [dif_neg (show i.1 ≠ b from fun h => hne (Subtype.ext h))]
      exact zero_mul (a1BasisImg i.1)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsymm, Finset.sum_eq_single (⟨b, by omega⟩ : { i : Fin 8 // basisDeg i ≤ basisDeg b + 0 })]
  · funext s
    dsimp only [induceSingleVec, LinearMap.coe_mk, AddHom.coe_mk]
    rw [dif_pos rfl]
    by_cases hs : s.1 = 0
    · rw [dif_pos hs, dif_pos (show s.1 = basisDeg b + 0 - basisDeg b by omega)]
      have hmerge : ∀ {k d : ℕ} (h1 : 0 = d) (hs1 : k = 0) (hs2 : k = d)
          (w : a1Compl 0) (hsub1 : q + basisDeg b = q + basisDeg b - 0)
          (hsub2 : q - 0 + basisDeg b = q + basisDeg b - d),
          (hs1.symm ▸ (w ⊗ₜ[ZMod 2] M.castDeg hsub1 (M.actBasis b q m)) :
            a1Compl k ⊗[ZMod 2] M.carrier (q + basisDeg b - k)) =
          hs2.symm ▸ ((h1 ▸ w) ⊗ₜ[ZMod 2] M.castDeg hsub2 (M.actBasis b (q - 0) (M.castDeg (Nat.sub_zero q).symm m))) := by
        rintro _ _ rfl rfl _ _ _ _; rfl
      exact hmerge (show 0 = basisDeg b + 0 - basisDeg b by omega) hs
        (show s.1 = basisDeg b + 0 - basisDeg b by omega) _ _ _
    · rw [dif_neg hs, dif_neg (show s.1 ≠ basisDeg b + 0 - basisDeg b by omega)]
  · intro i _ hne
    dsimp only
    rw [dif_neg (show i.1 ≠ b from fun h => hne (Subtype.ext h)), TensorProduct.zero_tmul, map_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Canonical unit `η_M : M →ₗ (𝒜 ⊗_{𝒜(1)} M)` sending `m ↦ 1 ⊗ m` in complement degree `0`. -/
noncomputable def induceUnit (M : GradedA1Module) : A1Hom M (restrictAToA1 (induceA1ToA M)) where
  toFun q :=
    { toFun := fun m => induceSingleVec M 0 (Nat.zero_le q)
        (⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ ⊗ₜ[ZMod 2] M.castDeg (Nat.sub_zero q).symm m)
      map_add' := fun _ _ => by simp only [map_add, TensorProduct.tmul_add]; rfl
      map_smul' := fun _ _ => by simp only [map_smul, TensorProduct.tmul_smul]; rfl }
  map_sq1 q m := induceUnit_sq_aux M 1 q m
  map_sq2 q m := induceUnit_sq_aux M 2 q m

private noncomputable def changeOfRingsBlock {M : GradedA1Module} {N : GradedAModule}
    (ψ : A1Hom M (restrictAToA1 N)) (t : ℕ) (r : Fin (t + 1)) :
    (a1Compl r.1 ⊗[ZMod 2] M.carrier (t - r.1)) →ₗ[ZMod 2] N.carrier t :=
  (N.castDeg (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2))).toLinearMap.comp
    (TensorProduct.lift
      { toFun := fun v => (N.actA r.1 (t - r.1) v.1).comp (ψ.toFun (t - r.1))
        map_add' := fun v₁ v₂ => by
          apply LinearMap.ext; intro m
          let y : N.carrier (t - r.1) := ψ.toFun (t - r.1) m
          change N.actA r.1 (t - r.1) (v₁ + v₂).1 y =
            N.actA r.1 (t - r.1) v₁.1 y + N.actA r.1 (t - r.1) v₂.1 y
          rw [Submodule.coe_add, map_add, LinearMap.add_apply]
        map_smul' := fun c v => by
          apply LinearMap.ext; intro m
          let y : N.carrier (t - r.1) := ψ.toFun (t - r.1) m
          change N.actA r.1 (t - r.1) (c • v).1 y = c • N.actA r.1 (t - r.1) v.1 y
          rw [SetLike.val_smul, map_smul, LinearMap.smul_apply] })

private noncomputable def changeOfRingsInvFun {M : GradedA1Module} {N : GradedAModule}
    (ψ : A1Hom M (restrictAToA1 N)) (t : ℕ) :
    (induceA1ToA M).carrier t →ₗ[ZMod 2] N.carrier t where
  toFun x := ∑ r : Fin (t + 1), changeOfRingsBlock ψ t r (x r)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => (changeOfRingsBlock ψ t r).map_add (x r) (y r)
  map_smul' c x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ => (changeOfRingsBlock ψ t r).map_smul c (x r)

private lemma changeOfRingsInvFun_single {M : GradedA1Module} {N : GradedAModule}
    (ψ : A1Hom M (restrictAToA1 N)) (t s : ℕ) (hs : s ≤ t) (w : a1Compl s) (n : M.carrier (t - s)) :
    changeOfRingsInvFun ψ t (induceSingleVec M s hs (w ⊗ₜ[ZMod 2] n)) =
      N.castDeg (Nat.sub_add_cancel hs) (N.actA s (t - s) w.1 (ψ.toFun (t - s) n)) := by
  simp only [changeOfRingsInvFun, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ⟨s, Nat.lt_succ_of_le hs⟩]
  · simp [changeOfRingsBlock, induceSingleVec]; rfl
  · intro j _ hne
    rw [induceSingleVec_apply_ne M hs _ j (fun h => hne (Fin.ext h)), map_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma changeOfRingsInvFun_map_actA {M : GradedA1Module} {N : GradedAModule}
    (ψ : A1Hom M (restrictAToA1 N)) (p q : ℕ) (a : steenrodDeg p) (x : (induceA1ToA M).carrier q) :
    changeOfRingsInvFun ψ (q + p) ((induceA1ToA M).actA p q a x) =
      N.actA p q a (changeOfRingsInvFun ψ q x) := by
  have hblock : ∀ r : Fin (q + 1),
      (changeOfRingsInvFun ψ (q + p)).comp
          (((induceA1ToA M).actA p q a).comp (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2))) =
        (N.actA p q a).comp
          ((changeOfRingsInvFun ψ q).comp (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2))) := by
    intro r; apply TensorProduct.ext'; intro v m
    change changeOfRingsInvFun ψ (q + p)
        (induceActA M p q a (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] m))) =
      N.actA p q a (changeOfRingsInvFun ψ q (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] m)))
    rw [changeOfRingsInvFun_single, induceActA_singleVec]
    simp only [induceActBlock, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
    set u := (steenrodFreeOverA1Equiv (p + r.1)).symm ⟨a.1 * v.1.1, mul_mem_steenrodDeg a.2 v.1.2⟩
    let y : N.carrier (q - r.1) := ψ.toFun (q - r.1) m
    have hsum1 : changeOfRingsInvFun ψ (q + p)
        (∑ i : { i : Fin 8 // basisDeg i ≤ p + r.1 },
          induceSingleVec M (p + r.1 - basisDeg i.1) (by omega)
            (u i ⊗ₜ[ZMod 2] M.castDeg (by omega) (M.actBasis i.1 (q - r.1) m))) =
        ∑ i : { i : Fin 8 // basisDeg i ≤ p + r.1 },
          changeOfRingsInvFun ψ (q + p)
            (induceSingleVec M (p + r.1 - basisDeg i.1) (by omega)
              (u i ⊗ₜ[ZMod 2] M.castDeg (by omega) (M.actBasis i.1 (q - r.1) m))) :=
      map_sum (changeOfRingsInvFun ψ (q + p)) _ _
    have hterm : ∀ i : { i : Fin 8 // basisDeg i ≤ p + r.1 },
        changeOfRingsInvFun ψ (q + p)
          (induceSingleVec M (p + r.1 - basisDeg i.1) (by omega)
            (u i ⊗ₜ[ZMod 2] M.castDeg (by omega) (M.actBasis i.1 (q - r.1) m))) =
        N.castDeg (show q - r.1 + (p + r.1) = q + p by omega)
          (N.actA (p + r.1) (q - r.1)
            ⟨(u i).1.1 * a1BasisImg i.1, by
              have hm := mul_mem_steenrodDeg (u i).1.2 (a1BasisImg_mem_deg i.1)
              rwa [Nat.sub_add_cancel i.2] at hm⟩ y) := by
      intro i
      rw [changeOfRingsInvFun_single]
      have hψ : ψ.toFun (q + p - (p + r.1 - basisDeg i.1))
            (M.castDeg (by omega) (M.actBasis i.1 (q - r.1) m)) =
          N.castDeg (show q - r.1 + basisDeg i.1 = q + p - (p + r.1 - basisDeg i.1) by omega)
            (N.actA (basisDeg i.1) (q - r.1) ⟨a1BasisImg i.1, a1BasisImg_mem_deg i.1⟩ y) := by
        rw [ψ.map_castDeg, ψ.map_basis]
        exact congrArg (N.castDeg (show q - r.1 + basisDeg i.1 = q + p - (p + r.1 - basisDeg i.1) by omega))
          (restrictAToA1_actBasis N i.1 (q - r.1) y)
      rw [hψ, N.actA_castDeg, N.castDeg_trans]
      have hmul := N.actA_mul_cast (p + r.1 - basisDeg i.1) (basisDeg i.1) (q - r.1)
        (u i).1 ⟨a1BasisImg i.1, a1BasisImg_mem_deg i.1⟩ y
      have hsub : p + r.1 - basisDeg i.1 + basisDeg i.1 = p + r.1 := Nat.sub_add_cancel i.2
      have hcastA : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (h1 : q - r.1 + d₁ = q + p) (h2 : q - r.1 + d₂ = q + p)
          (c₁ : steenrodDeg d₁) (c₂ : steenrodDeg d₂) (hc : c₁.1 = c₂.1) (z : N.carrier (q - r.1)),
          N.castDeg h1 (N.actA d₁ (q - r.1) c₁ z) = N.castDeg h2 (N.actA d₂ (q - r.1) c₂ z) := by
        rintro d₁ _ rfl _ _ c₁ c₂ hc z; congr 1; exact N.actA_eq_of_val_eq hc z
      rw [← N.castDeg_trans (show q - r.1 + basisDeg i.1 + (p + r.1 - basisDeg i.1) =
          q - r.1 + (p + r.1 - basisDeg i.1 + basisDeg i.1) by omega)
        (show q - r.1 + (p + r.1 - basisDeg i.1 + basisDeg i.1) = q + p by omega), ← hmul]
      exact hcastA _ _ hsub _ _ _ _ rfl _
    refine hsum1.trans ?_
    rw [Finset.sum_congr rfl fun i _ => hterm i,
      ← map_sum (N.castDeg (show q - r.1 + (p + r.1) = q + p by omega)),
      ← LinearMap.sum_apply, ← map_sum (N.actA (p + r.1) (q - r.1))]
    have hval : (∑ i : { i : Fin 8 // basisDeg i ≤ p + r.1 },
        (⟨(u i).1.1 * a1BasisImg i.1, by
          have hm := mul_mem_steenrodDeg (u i).1.2 (a1BasisImg_mem_deg i.1)
          rwa [Nat.sub_add_cancel i.2] at hm⟩ : steenrodDeg (p + r.1))).1 = a.1 * v.1.1 := by
      rw [AddSubmonoidClass.coe_finsetSum]
      exact steenrodFreeOverA1Equiv_symm_sum (p + r.1) ⟨a.1 * v.1.1, mul_mem_steenrodDeg a.2 v.1.2⟩
    rw [N.actA_eq_of_val_eq (b := ⟨a.1 * v.1.1, mul_mem_steenrodDeg a.2 v.1.2⟩) hval,
      N.actA_mul_cast, N.castDeg_trans, N.actA_castDeg]
  let x0 : InduceCarrier M q := x
  let term : Fin (q + 1) → (induceA1ToA M).carrier q :=
    fun r => induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (x0 r)
  have hx : x = ∑ r : Fin (q + 1), term r := induceCarrier_decomp M x0
  calc changeOfRingsInvFun ψ (q + p) ((induceA1ToA M).actA p q a x)
      = changeOfRingsInvFun ψ (q + p) ((induceA1ToA M).actA p q a (∑ r : Fin (q + 1), term r)) :=
        congrArg _ (congrArg _ hx)
    _ = ∑ r : Fin (q + 1), changeOfRingsInvFun ψ (q + p) ((induceA1ToA M).actA p q a (term r)) :=
        (congrArg (changeOfRingsInvFun ψ (q + p)) (map_sum ((induceA1ToA M).actA p q a) term Finset.univ)).trans
          (map_sum (changeOfRingsInvFun ψ (q + p)) (fun r => (induceA1ToA M).actA p q a (term r)) Finset.univ)
    _ = ∑ r : Fin (q + 1), N.actA p q a (changeOfRingsInvFun ψ q (term r)) :=
        Finset.sum_congr rfl fun r _ => LinearMap.congr_fun (hblock r) (x0 r)
    _ = N.actA p q a (changeOfRingsInvFun ψ q (∑ r : Fin (q + 1), term r)) :=
        ((map_sum (N.actA p q a) (fun r => changeOfRingsInvFun ψ q (term r)) Finset.univ).symm).trans
          (congrArg (N.actA p q a) (map_sum (changeOfRingsInvFun ψ q) term Finset.univ).symm)
    _ = N.actA p q a (changeOfRingsInvFun ψ q x) := congrArg _ (congrArg _ hx.symm)

/-- **Exact Change-of-Rings Adjunction:**
`Hom_𝒜(𝒜 ⊗_{𝒜(1)} M, N) ≃ₗ[ZMod 2] Hom_{𝒜(1)}(M, restrictAToA1 N)`. -/
noncomputable def changeOfRingsHomEquiv (M : GradedA1Module) (N : GradedAModule) :
    AHom (induceA1ToA M) N ≃ₗ[ZMod 2] A1Hom M (restrictAToA1 N) where
  toFun Φ :=
    { toFun := fun t => (Φ.toFun t).comp ((induceUnit M).toFun t)
      map_sq1 := fun t m => by
        change Φ.toFun (t + 1) ((induceUnit M).toFun (t + 1) (M.actSq1 t m)) =
          N.actSq 1 t (Φ.toFun t ((induceUnit M).toFun t m))
        rw [(induceUnit M).map_sq1]
        exact Φ.map_actA 1 t ⟨sqGen 1, sqGen_mem_steenrodDeg 1⟩ _
      map_sq2 := fun t m => by
        change Φ.toFun (t + 2) ((induceUnit M).toFun (t + 2) (M.actSq2 t m)) =
          N.actSq 2 t (Φ.toFun t ((induceUnit M).toFun t m))
        rw [(induceUnit M).map_sq2]
        exact Φ.map_actA 2 t ⟨sqGen 2, sqGen_mem_steenrodDeg 2⟩ _ }
  invFun ψ :=
    { toFun := changeOfRingsInvFun ψ
      map_actA := changeOfRingsInvFun_map_actA ψ }
  left_inv Φ := by
    ext t x
    have hblock : ∀ r : Fin (t + 1), ∀ z : a1Compl r.1 ⊗[ZMod 2] M.carrier (t - r.1),
        N.castDeg (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2))
          (TensorProduct.lift
            { toFun := fun v => (N.actA r.1 (t - r.1) v.1).comp ((Φ.toFun (t - r.1)).comp ((induceUnit M).toFun (t - r.1)))
              map_add' := fun v₁ v₂ => by
                apply LinearMap.ext; intro m
                change N.actA r.1 (t - r.1) (v₁ + v₂).1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m)) =
                  N.actA r.1 (t - r.1) v₁.1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m)) +
                    N.actA r.1 (t - r.1) v₂.1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m))
                rw [Submodule.coe_add, map_add, LinearMap.add_apply]
              map_smul' := fun c v => by
                apply LinearMap.ext; intro m
                change N.actA r.1 (t - r.1) (c • v).1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m)) =
                  c • N.actA r.1 (t - r.1) v.1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m))
                rw [SetLike.val_smul, map_smul, LinearMap.smul_apply] } z) =
        Φ.toFun t (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) z) := by
      intro r z
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]; exact (map_zero (Φ.toFun t)).symm
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add, map_add, ih₁, ih₂, map_add (induceSingleVec M r.1 _)]
        exact (map_add (Φ.toFun t) _ _).symm
      | tmul v m =>
        have hv_act : induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] m) =
            (induceA1ToA M).castDeg (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2))
              ((induceA1ToA M).actA r.1 (t - r.1) v.1 ((induceUnit M).toFun (t - r.1) m)) := by
          have hsymm : (steenrodFreeOverA1Equiv (r.1 + 0)).symm
              ⟨v.1.1 * 1, mul_mem_steenrodDeg v.1.2 one_mem_steenrodDeg⟩ =
              fun i => if h : i.1 = 0 then
                (show r.1 = r.1 + 0 - basisDeg i.1 by rw [h]; simp [basisDeg]) ▸ v else 0 := by
            apply (steenrodFreeOverA1Equiv (r.1 + 0)).injective
            rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
            simp only [steenrodFreeOverA1Equiv, LinearEquiv.ofBijective_apply, a1RightMulMap,
              LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
            rw [Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ r.1 + 0 })]
            · simp only [↓reduceDIte, a1BasisImg, mul_one]
            · intro i _ hne
              simp only [dif_neg (show i.1 ≠ 0 from fun h => hne (Subtype.ext h))]
              exact zero_mul (a1BasisImg i.1)
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          have hact : (induceA1ToA M).actA r.1 (t - r.1) v.1 ((induceUnit M).toFun (t - r.1) m) =
              induceSingleVec M (r.1 + 0 - basisDeg 0) (by simp [basisDeg])
                (((show r.1 = r.1 + 0 - basisDeg 0 by simp [basisDeg]) ▸ v) ⊗ₜ[ZMod 2]
                  M.castDeg (by simp [basisDeg])
                    (M.actBasis 0 (t - r.1 - 0) (M.castDeg (Nat.sub_zero (t - r.1)).symm m))) := by
            change induceActA M r.1 (t - r.1) v.1 (induceSingleVec M 0 (Nat.zero_le _) _) = _
            rw [induceActA_singleVec]
            simp only [induceActBlock, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
            rw [hsymm, Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ r.1 + 0 })]
            · simp only [↓reduceDIte]
            · intro i _ hne
              dsimp only
              rw [dif_neg (show i.1 ≠ 0 from fun h => hne (Subtype.ext h)), TensorProduct.zero_tmul, map_zero]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          let w0 : (induceA1ToA M).carrier (t - r.1 + r.1) :=
            induceSingleVec M (r.1 + 0 - basisDeg 0) (by simp [basisDeg])
              (((show r.1 = r.1 + 0 - basisDeg 0 by simp [basisDeg]) ▸ v) ⊗ₜ[ZMod 2]
                M.castDeg (by simp [basisDeg])
                  (M.actBasis 0 (t - r.1 - 0) (M.castDeg (Nat.sub_zero (t - r.1)).symm m)))
          rw [hact]
          change induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] m) =
            (induceA1ToA M).castDeg (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)) w0
          rw [(induceA1ToA M).castDeg_eq_rec]
          change induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] m) =
            (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2) ▸ (w0 : InduceCarrier M (t - r.1 + r.1)) :
              InduceCarrier M t)
          funext s
          conv_rhs => rw [induceCarrier_eq_rec]
          dsimp only [w0, induceSingleVec, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hs : s.1 = r.1
          · rw [dif_pos hs, dif_pos (show s.1 = r.1 + 0 - basisDeg 0 by simp [basisDeg]; omega)]
            have hmerge : ∀ {k d t₁ t₂ : ℕ} (hd : r.1 = d) (ht : t₁ = t₂) (hs1 : k = r.1)
                (hs2 : k = d) (y : M.carrier (t₂ - r.1)) (hsub : t₂ - r.1 - 0 + basisDeg 0 = t₁ - d),
                (hs1.symm ▸ (v ⊗ₜ[ZMod 2] y) : a1Compl k ⊗[ZMod 2] M.carrier (t₂ - k)) =
                (congrArg (· - k) ht) ▸ (hs2.symm ▸ ((hd ▸ v) ⊗ₜ[ZMod 2]
                  M.castDeg hsub (M.actBasis 0 (t₂ - r.1 - 0) (M.castDeg (Nat.sub_zero (t₂ - r.1)).symm y)))) := by
              rintro _ _ _ _ rfl rfl rfl _ _ _; rfl
            exact hmerge (show r.1 = r.1 + 0 - basisDeg 0 by simp [basisDeg])
              (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2)) hs
              (show s.1 = r.1 + 0 - basisDeg 0 by simp [basisDeg]; omega) m _
          · rw [dif_neg hs, dif_neg (show s.1 ≠ r.1 + 0 - basisDeg 0 by simp [basisDeg]; omega)]
            have hrec0 : ∀ {d₁ d₂ : ℕ} (e : d₁ = d₂),
                (e ▸ (0 : a1Compl s.1 ⊗[ZMod 2] M.carrier d₁) : a1Compl s.1 ⊗[ZMod 2] M.carrier d₂) = 0 := by
              rintro _ _ rfl; rfl
            exact (hrec0 _).symm
        let u0 : (induceA1ToA M).carrier (t - r.1) := (induceUnit M).toFun (t - r.1) m
        rw [hv_act, Φ.map_castDeg]
        change _ = N.castDeg (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2))
          (Φ.toFun (t - r.1 + r.1) ((induceA1ToA M).actA r.1 (t - r.1) v.1 u0))
        rw [Φ.map_actA]
        simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
        rfl
    let x0 : InduceCarrier M t := x
    have hx : x0 = ∑ r : Fin (t + 1), induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (x0 r) :=
      induceCarrier_decomp M x0
    calc ∑ r : Fin (t + 1), N.castDeg (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2))
            (TensorProduct.lift
              { toFun := fun v => (N.actA r.1 (t - r.1) v.1).comp ((Φ.toFun (t - r.1)).comp ((induceUnit M).toFun (t - r.1)))
                map_add' := fun v₁ v₂ => by
                  apply LinearMap.ext; intro m
                  change N.actA r.1 (t - r.1) (v₁ + v₂).1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m)) =
                    N.actA r.1 (t - r.1) v₁.1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m)) +
                      N.actA r.1 (t - r.1) v₂.1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m))
                  rw [Submodule.coe_add, map_add, LinearMap.add_apply]
                map_smul' := fun c v => by
                  apply LinearMap.ext; intro m
                  change N.actA r.1 (t - r.1) (c • v).1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m)) =
                    c • N.actA r.1 (t - r.1) v.1 (Φ.toFun (t - r.1) ((induceUnit M).toFun (t - r.1) m))
                  rw [SetLike.val_smul, map_smul, LinearMap.smul_apply] } (x0 r))
        = ∑ r : Fin (t + 1), Φ.toFun t (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (x0 r)) :=
          Finset.sum_congr rfl fun r _ => hblock r (x0 r)
      _ = Φ.toFun t (∑ r : Fin (t + 1), induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (x0 r)) :=
          (map_sum (Φ.toFun t) _ _).symm
      _ = Φ.toFun t x := congrArg (Φ.toFun t) hx.symm
  right_inv ψ := by
    ext t m
    change changeOfRingsInvFun ψ t
      (induceSingleVec M 0 (Nat.zero_le t)
        (⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ ⊗ₜ[ZMod 2] M.castDeg (Nat.sub_zero t).symm m)) =
      ψ.toFun t m
    rw [changeOfRingsInvFun_single]
    let y0 : N.carrier (t - 0) := ψ.toFun (t - 0) (M.castDeg (Nat.sub_zero t).symm m)
    change N.castDeg (Nat.sub_add_cancel (Nat.zero_le t))
      (N.actA 0 (t - 0) ⟨1, one_mem_steenrodDeg⟩ y0) = ψ.toFun t m
    rw [N.actA_one]
    change N.castDeg (Nat.sub_add_cancel (Nat.zero_le t))
      (ψ.toFun (t - 0) (M.castDeg (Nat.sub_zero t).symm m)) = ψ.toFun t m
    rw [ψ.map_castDeg]
    exact N.castDeg_refl t (ψ.toFun t m)
  map_add' _ _ := by ext _ _; rfl
  map_smul' _ _ := by ext _ _; rfl

/-- Naturality of `changeOfRingsHomEquiv` with respect to `𝒜(1)`-module homomorphisms. -/
theorem changeOfRingsHomEquiv_natural {M₁ M₂ : GradedA1Module} (N : GradedAModule)
    (f : A1Hom M₁ M₂) (Φ : AHom (induceA1ToA M₂) N) :
    changeOfRingsHomEquiv M₁ N (Φ.comp (induceA1ToA_map f)) =
      (changeOfRingsHomEquiv M₂ N Φ).comp f := by
  apply A1Hom.ext; funext t; apply LinearMap.ext; intro m
  change Φ.toFun t ((induceA1ToA_map f).toFun t ((induceUnit M₁).toFun t m)) =
    Φ.toFun t ((induceUnit M₂).toFun t (f.toFun t m))
  congr 1; funext s
  change LinearMap.lTensor (a1Compl s.1) (f.toFun (t - s.1))
      (if h : s.1 = 0 then h.symm ▸
        (⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ ⊗ₜ[ZMod 2] M₁.castDeg (Nat.sub_zero t).symm m)
      else 0) =
    if h : s.1 = 0 then h.symm ▸
      (⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ ⊗ₜ[ZMod 2] M₂.castDeg (Nat.sub_zero t).symm (f.toFun t m))
    else 0
  split_ifs with h
  · have hstep : ∀ {k : ℕ} (hk : k = 0),
        LinearMap.lTensor (a1Compl k) (f.toFun (t - k))
          (hk.symm ▸ (⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ ⊗ₜ[ZMod 2] M₁.castDeg (Nat.sub_zero t).symm m)) =
        hk.symm ▸ (⟨⟨1, one_mem_steenrodDeg⟩, a1Compl_zero_one_mem⟩ ⊗ₜ[ZMod 2] M₂.castDeg (Nat.sub_zero t).symm (f.toFun t m)) := by
      rintro _ rfl; simp
    exact hstep h
  · exact map_zero _

/-- Free `𝒜`-module direct sum `F_𝒜(degs) = 𝒜 ⊗_{𝒜(1)} F_{𝒜(1)}(degs)`. -/
noncomputable abbrev freeASum (degs : List ℕ) : GradedAModule := induceA1ToA (freeA1Sum degs)

/-- Universal property of `freeASum degs`: `Hom_𝒜(F_𝒜(degs), N) ≃ₗ[ZMod 2] ∀ i, N_{degs.get i}`. -/
noncomputable def freeASumHomEquiv (degs : List ℕ) (N : GradedAModule) :
    AHom (freeASum degs) N ≃ₗ[ZMod 2] (∀ i : Fin degs.length, N.carrier (degs.get i)) :=
  (changeOfRingsHomEquiv (freeA1Sum degs) N).trans (freeA1SumHomEquiv degs (restrictAToA1 N))

/-! ### Induced Free `𝒜`-Resolutions and `Ext` Change-of-Rings Isomorphism -/

/-- Exactness of the induced free `𝒜`-resolution `𝒜 ⊗_{𝒜(1)} R` of `𝒜 ⊗_{𝒜(1)} M` through `(S, T)`. -/
theorem inducedResolution_exact {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) :
    (∀ t ≤ T, Function.Surjective ((induceA1ToA_map R.d0).toFun t)) ∧
    (0 < S → ExactAStep (induceA1ToA_map (R.d 0)) (induceA1ToA_map R.d0) T) ∧
    (∀ s, s + 1 < S → ExactAStep (induceA1ToA_map (R.d (s + 1))) (induceA1ToA_map (R.d s)) T) :=
  ⟨induceA1ToA_surjective R.d0 T R.d0_surj,
   fun h => induceA1ToA_exact (R.d 0) R.d0 T (R.exact_zero h),
   fun s hs => induceA1ToA_exact (R.d (s + 1)) (R.d s) T (R.exact_succ s hs)⟩

/-- Coboundaries in the `Hom_𝒜(𝒜 ⊗_{𝒜(1)} F_•, Σ^t 𝔽₂)` cochain complex for a chosen `R`. -/
noncomputable def inducedExtBdry {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (s t : ℕ) :
    Submodule (ZMod 2) (AHom (freeASum (R.gens s)) (suspendA t trivialAModule)) :=
  match s with
  | 0 => ⊥
  | s' + 1 => LinearMap.range (homPullbackA (K := suspendA t trivialAModule) (induceA1ToA_map (R.d s')))

/-- Cocycles in the `Hom_𝒜(𝒜 ⊗_{𝒜(1)} F_•, Σ^t 𝔽₂)` cochain complex for a chosen `R`. -/
noncomputable def inducedExtKer {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (s t : ℕ) :
    Submodule (ZMod 2) (AHom (freeASum (R.gens s)) (suspendA t trivialAModule)) :=
  LinearMap.ker (homPullbackA (K := suspendA t trivialAModule) (induceA1ToA_map (R.d s)))

/-- The `(s, t)`-th cohomology computed from the induced free `𝒜`-resolution `𝒜 ⊗_{𝒜(1)} R`
of a chosen truncated minimal `𝒜(1)`-resolution `R` (exact in the range `s < S, t ≤ T` by
`inducedResolution_exact`). This definition is relative to `R` and does not assert
resolution-independence or identify with `Abelian.Ext`. -/
abbrev inducedExt {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) (s t : ℕ) :=
  inducedExtKer R s t ⧸ (inducedExtBdry R s t).comap (inducedExtKer R s t).subtype

/-- **Change-of-Rings Cohomology Isomorphism for an Induced Resolution:**
for any truncated minimal `𝒜(1)`-resolution `R : MinimalA1Resolution M S T`, the cohomology
`inducedExt R s t` of `Hom_𝒜(𝒜 ⊗_{𝒜(1)} R, Σ^t 𝔽₂)` (exact in `s < S, t ≤ T`) is linearly
isomorphic to `R.ext s t`. -/
noncomputable def ext_changeOfRings_equiv {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (s t : ℕ) :
    inducedExt R s t ≃ₗ[ZMod 2] R.ext s t := by
  let hres := restrictAToA1_suspendA_trivial t
  let e : ∀ n, AHom (freeASum (R.gens n)) (suspendA t trivialAModule) ≃ₗ[ZMod 2]
      A1Hom (freeA1Sum (R.gens n)) (suspend t trivialA1Module) := fun n =>
    (changeOfRingsHomEquiv (freeA1Sum (R.gens n)) (suspendA t trivialAModule)).trans
      (hres ▸ LinearEquiv.refl (ZMod 2)
        (A1Hom (freeA1Sum (R.gens n)) (restrictAToA1 (suspendA t trivialAModule))))
  have hnat : ∀ n (Φ : AHom (freeASum (R.gens n)) (suspendA t trivialAModule)),
      e (n + 1) (homPullbackA (induceA1ToA_map (R.d n)) Φ) =
        homPullback (R.d n) (e n Φ) := fun n Φ => by
    have hn := changeOfRingsHomEquiv_natural (suspendA t trivialAModule) (R.d n) Φ
    dsimp only [e, LinearEquiv.trans_apply]
    generalize hres = heq
    cases heq
    exact hn
  have hker_map : (inducedExtKer R s t).map (e s).toLinearMap = R.extKer s t := by
    ext ψ; constructor
    · rintro ⟨Φ, hΦ, rfl⟩
      rw [MinimalA1Resolution.extKer, LinearMap.mem_ker, LinearEquiv.coe_coe, ← hnat s Φ,
        show homPullbackA (induceA1ToA_map (R.d s)) Φ = 0 from hΦ, map_zero]
    · intro hψ
      refine ⟨(e s).symm ψ, ?_, (e s).apply_symm_apply ψ⟩
      change homPullbackA (induceA1ToA_map (R.d s)) ((e s).symm ψ) = 0
      apply (e (s + 1)).injective
      rw [hnat s, (e s).apply_symm_apply, map_zero]
      exact hψ
  have hbdry_map : (inducedExtBdry R s t).map (e s).toLinearMap = R.extBdry s t := by
    cases s with
    | zero => simp [inducedExtBdry, MinimalA1Resolution.extBdry]
    | succ s' =>
      ext ψ; constructor
      · rintro ⟨_, ⟨Φ, rfl⟩, rfl⟩
        exact ⟨e s' Φ, by rw [LinearEquiv.coe_coe, hnat s' Φ]⟩
      · rintro ⟨φ, rfl⟩
        exact ⟨homPullbackA (induceA1ToA_map (R.d s')) ((e s').symm φ), ⟨_, rfl⟩, by
          rw [LinearEquiv.coe_coe, hnat s', (e s').apply_symm_apply]⟩
  let eKer : inducedExtKer R s t ≃ₗ[ZMod 2] R.extKer s t :=
    (LinearEquiv.submoduleMap (e s) (inducedExtKer R s t)).trans (LinearEquiv.ofEq _ _ hker_map)
  have hsub_map : ((inducedExtBdry R s t).comap (inducedExtKer R s t).subtype).map eKer.toLinearMap =
      (R.extBdry s t).comap (R.extKer s t).subtype := by
    ext ⟨ψ, hψ⟩; constructor
    · rintro ⟨⟨Φ, hΦ⟩, hmem, heq⟩
      have hval : e s Φ = ψ := congrArg Subtype.val heq
      change ψ ∈ R.extBdry s t
      rw [← hval, ← hbdry_map]
      exact ⟨Φ, hmem, rfl⟩
    · intro hmem
      change ψ ∈ R.extBdry s t at hmem
      rw [← hbdry_map] at hmem
      rcases hmem with ⟨Φ, hΦb, hΦe⟩
      have hΦk : Φ ∈ inducedExtKer R s t := by
        have h1 : e s Φ ∈ R.extKer s t := hΦe.symm ▸ hψ
        rw [← hker_map] at h1
        rcases h1 with ⟨Φ', hΦ'k, hΦ'e⟩
        exact ((e s).injective hΦ'e) ▸ hΦ'k
      exact ⟨⟨Φ, hΦk⟩, hΦb, Subtype.ext hΦe⟩
  exact Submodule.Quotient.equiv _ _ eKer hsub_map

/-- Dimension formula for the induced-resolution cohomology `inducedExt R s t` (`s < S`). -/
theorem finrank_inducedExt {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) (s : ℕ) (hs : s < S) (t : ℕ) :
    Module.finrank (ZMod 2) (inducedExt R s t) = (R.gens s).count t := by
  rw [(ext_changeOfRings_equiv R s t).finrank_eq, R.ext_finrank s hs t]

/-- Sanity check: `Hom_𝒜(𝒜 ⊗_{𝒜(1)} 𝔽₂, Σ^0 𝔽₂) ≃ₗ 𝔽₂` is 1-dimensional. -/
theorem sanity_changeOfRings_trivial :
    Module.finrank (ZMod 2) (AHom (induceA1ToA trivialA1Module) (suspendA 0 trivialAModule)) = 1 := by
  rw [(changeOfRingsHomEquiv trivialA1Module (suspendA 0 trivialAModule)).finrank_eq,
    restrictAToA1_suspendA_trivial]
  let e : A1Hom trivialA1Module (suspend 0 trivialA1Module) ≃ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun f => f.toFun 0 (fun _ => 1) ⟨le_rfl⟩ ⟨rfl⟩
      invFun := fun c =>
        { toFun := fun t =>
            { toFun := fun x _ h0 => c * x ⟨by have := h0.down; omega⟩
              map_add' := fun _ _ => funext fun _ => funext fun _ => mul_add _ _ _
              map_smul' := fun r x => funext fun _ => funext fun _ => by
                change c * (r * x _) = r * (c * x _); ring }
          map_sq1 := fun _ _ => funext fun _ => funext fun h => by
            have := h.down; omega
          map_sq2 := fun _ _ => funext fun _ => funext fun h => by
            have := h.down; omega }
      left_inv := fun f => by
        apply A1Hom.ext; funext t; apply LinearMap.ext; intro x; funext _ h0
        have ht : t = 0 := by have := h0.down; omega
        subst ht
        let u1 : trivialA1Module.carrier 0 := fun _ => 1
        have hx : x = x ⟨rfl⟩ • u1 := funext fun a => by
          cases a; change x ⟨rfl⟩ = x ⟨rfl⟩ * 1; simp
        have hf : f.toFun 0 x = x ⟨rfl⟩ • f.toFun 0 u1 := by
          conv_lhs => rw [hx]
          exact map_smul (f.toFun 0) (x ⟨rfl⟩) u1
        rw [hf]
        change f.toFun 0 u1 ⟨le_rfl⟩ ⟨rfl⟩ * x ⟨rfl⟩ =
          x ⟨rfl⟩ * f.toFun 0 u1 ⟨le_rfl⟩ ⟨rfl⟩
        exact mul_comm _ _
      right_inv := fun c => by change c * 1 = c; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_self]

end SymmetryPhysics.Topology.GeometricBordism
