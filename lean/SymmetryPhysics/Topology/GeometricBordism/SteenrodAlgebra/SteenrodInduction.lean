/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAModules
import SymmetryPhysics.Topology.AdamsBordism.SteenrodA1Algebra
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Induction Functor `𝒜 ⊗_{𝒜(1)} -` and Exactness

Constructs the induction functor `induceA1ToA : GradedA1Module → GradedAModule` realizing
`𝒜 ⊗_{𝒜(1)} M` via the graded right `𝒜(1)`-freeness decomposition `steenrodFreeOverA1Equiv`
(`𝒜_t ≃ₗ ⨁_{deg i ≤ t} a1Compl (t - deg i)`):

1. `InduceCarrier M t := ∀ r : Fin (t + 1), a1Compl r.1 ⊗[ZMod 2] M.carrier (t - r.1)` with
   left `𝒜`-action `induceActA`, unit and associativity laws, and functoriality `induceA1ToA_map`.
2. **Exactness (`induceA1ToA_surjective`, `induceA1ToA_exact`):** since every graded piece of
   `induceA1ToA M` is a finite direct sum of tensor products over the field `ZMod 2` with
   `a1Compl r`, `induceA1ToA` is an exact functor preserving surjections and exact sequences.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct
open SymmetryPhysics.Topology.SteenrodA1Algebra

/-- Carrier of `𝒜 ⊗_{𝒜(1)} M` in degree `t`: `⨁_{r ≤ t} a1Compl r ⊗_{𝔽₂} M_{t - r}`. -/
abbrev InduceCarrier (M : GradedA1Module) (t : ℕ) :=
  ∀ r : Fin (t + 1), a1Compl r.1 ⊗[ZMod 2] M.carrier (t - r.1)

/-- Elementary summand in `InduceCarrier M t` supported at complement degree `r ≤ t`. -/
noncomputable def induceSingleVec (M : GradedA1Module) {t : ℕ} (r : ℕ) (hr : r ≤ t) :
    (a1Compl r ⊗[ZMod 2] M.carrier (t - r)) →ₗ[ZMod 2] InduceCarrier M t where
  toFun z s := if h : s.1 = r then h.symm ▸ z else 0
  map_add' z₁ z₂ := funext fun s => by
    simp only [Pi.add_apply]; split_ifs with h
    · subst h; rfl
    · simp
  map_smul' c z := funext fun s => by
    simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs with h
    · subst h; rfl
    · simp

lemma induceSingleVec_apply_same (M : GradedA1Module) {t r : ℕ} (hr : r ≤ t)
    (z : a1Compl r ⊗[ZMod 2] M.carrier (t - r)) :
    induceSingleVec M r hr z ⟨r, Nat.lt_succ_of_le hr⟩ = z := by
  simp [induceSingleVec]

lemma induceSingleVec_apply_ne (M : GradedA1Module) {t r : ℕ} (hr : r ≤ t)
    (z : a1Compl r ⊗[ZMod 2] M.carrier (t - r)) (s : Fin (t + 1)) (hs : s.1 ≠ r) :
    induceSingleVec M r hr z s = 0 := by
  simp [induceSingleVec, hs]

lemma induceCarrier_decomp (M : GradedA1Module) {t : ℕ} (x : InduceCarrier M t) :
    x = ∑ r : Fin (t + 1), induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (x r) := by
  funext s
  rw [Finset.sum_apply, Finset.sum_eq_single s]
  · simp [induceSingleVec]
  · intro r _ hne; exact induceSingleVec_apply_ne M _ _ _ (fun h => hne (Fin.ext h.symm))
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

lemma induceCarrier_eq_rec (M : GradedA1Module) {m₁ m₂ : ℕ} (e : m₁ = m₂)
    (y : InduceCarrier M m₁) (s : Fin (m₂ + 1)) :
    (e ▸ y : InduceCarrier M m₂) s =
      (congrArg (· - s.1) e) ▸ y ⟨s.1, e ▸ s.2⟩ := by
  subst e; rfl

/-- Left action of `a ∈ 𝒜_p` on the `r`-th summand `a1Compl r ⊗ M_{q - r}` via
`steenrodFreeOverA1Equiv`. -/
noncomputable def induceActBlock (M : GradedA1Module) (p q : ℕ) (r : Fin (q + 1)) :
    steenrodDeg p →ₗ[ZMod 2]
      ((a1Compl r.1 ⊗[ZMod 2] M.carrier (q - r.1)) →ₗ[ZMod 2] InduceCarrier M (q + p)) where
  toFun a :=
    TensorProduct.lift
      { toFun := fun v =>
          { toFun := fun m =>
              let u := (steenrodFreeOverA1Equiv (p + r.1)).symm
                ⟨a.1 * v.1.1, mul_mem_steenrodDeg a.2 v.1.2⟩
              ∑ i : { i : Fin 8 // basisDeg i ≤ p + r.1 },
                induceSingleVec M (p + r.1 - basisDeg i.1) (by omega)
                  (u i ⊗ₜ[ZMod 2] M.castDeg (by omega) (M.actBasis i.1 (q - r.1) m))
            map_add' := fun m₁ m₂ => by
              simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
            map_smul' := fun c m => by
              simp only [RingHom.id_apply, map_smul, TensorProduct.tmul_smul, Finset.smul_sum] }
        map_add' := fun v₁ v₂ => by
          apply LinearMap.ext; intro m
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hadd : (⟨a.1 * (v₁ + v₂).1.1, mul_mem_steenrodDeg a.2 (v₁ + v₂).1.2⟩ :
                steenrodDeg (p + r.1)) =
              ⟨a.1 * v₁.1.1, mul_mem_steenrodDeg a.2 v₁.1.2⟩ +
                ⟨a.1 * v₂.1.1, mul_mem_steenrodDeg a.2 v₂.1.2⟩ := Subtype.ext (mul_add _ _ _)
          rw [hadd, map_add, Pi.add_apply, TensorProduct.add_tmul, map_add]
        map_smul' := fun c v => by
          apply LinearMap.ext; intro m
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsmul : (⟨a.1 * (c • v).1.1, mul_mem_steenrodDeg a.2 (c • v).1.2⟩ :
                steenrodDeg (p + r.1)) =
              c • ⟨a.1 * v.1.1, mul_mem_steenrodDeg a.2 v.1.2⟩ :=
            Subtype.ext (Algebra.mul_smul_comm _ _ _)
          rw [hsmul, map_smul, Pi.smul_apply, ← TensorProduct.smul_tmul', map_smul] }
  map_add' a₁ a₂ := by
    apply TensorProduct.ext'; intro v m
    simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hadd : (⟨(a₁ + a₂).1 * v.1.1, mul_mem_steenrodDeg (a₁ + a₂).2 v.1.2⟩ :
          steenrodDeg (p + r.1)) =
        ⟨a₁.1 * v.1.1, mul_mem_steenrodDeg a₁.2 v.1.2⟩ +
          ⟨a₂.1 * v.1.1, mul_mem_steenrodDeg a₂.2 v.1.2⟩ := Subtype.ext (add_mul _ _ _)
    rw [hadd, map_add, Pi.add_apply, TensorProduct.add_tmul, map_add]
  map_smul' c a := by
    apply TensorProduct.ext'; intro v m
    simp only [LinearMap.smul_apply, RingHom.id_apply, TensorProduct.lift.tmul, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsmul : (⟨(c • a).1 * v.1.1, mul_mem_steenrodDeg (c • a).2 v.1.2⟩ :
          steenrodDeg (p + r.1)) =
        c • ⟨a.1 * v.1.1, mul_mem_steenrodDeg a.2 v.1.2⟩ :=
      Subtype.ext (Algebra.smul_mul_assoc _ _ _)
    rw [hsmul, map_smul, Pi.smul_apply, ← TensorProduct.smul_tmul', map_smul]

/-- Left `𝒜`-action on `InduceCarrier M`. -/
noncomputable def induceActA (M : GradedA1Module) (p q : ℕ) :
    steenrodDeg p →ₗ[ZMod 2] (InduceCarrier M q →ₗ[ZMod 2] InduceCarrier M (q + p)) where
  toFun a :=
    { toFun := fun x => ∑ r : Fin (q + 1), induceActBlock M p q r a (x r)
      map_add' := fun x y => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  map_add' a₁ a₂ := by ext x r; simp [map_add, Finset.sum_add_distrib]
  map_smul' c a := by ext x r; simp [map_smul, Finset.smul_sum]

lemma induceActA_singleVec (M : GradedA1Module) (p q r : ℕ) (hr : r ≤ q) (a : steenrodDeg p)
    (z : a1Compl r ⊗[ZMod 2] M.carrier (q - r)) :
    induceActA M p q a (induceSingleVec M r hr z) =
      induceActBlock M p q ⟨r, Nat.lt_succ_of_le hr⟩ a z := by
  simp only [induceActA, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single ⟨r, Nat.lt_succ_of_le hr⟩]
  · rw [induceSingleVec_apply_same]
  · intro s _ hne
    rw [induceSingleVec_apply_ne M hr z s (fun h => hne (Fin.ext h)), map_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma induceActA_one_aux (M : GradedA1Module) (q : ℕ) (x : InduceCarrier M q) :
    induceActA M 0 q ⟨1, one_mem_steenrodDeg⟩ x = x := by
  conv_lhs => rw [induceCarrier_decomp M x]
  conv_rhs => rw [induceCarrier_decomp M x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [induceActA_singleVec]
  induction x r using TensorProduct.induction_on with
  | zero => simp
  | add z₁ z₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | tmul v m =>
    simp only [induceActBlock, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
    have hsymm : (steenrodFreeOverA1Equiv (0 + r.1)).symm
          ⟨1 * v.1.1, mul_mem_steenrodDeg one_mem_steenrodDeg v.1.2⟩ =
        fun i => if h : i.1 = 0 then
          (show r.1 = 0 + r.1 - basisDeg i.1 by rw [h]; simp [basisDeg]) ▸ v else 0 := by
      apply (steenrodFreeOverA1Equiv (0 + r.1)).injective
      rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
      simp only [steenrodFreeOverA1Equiv, LinearEquiv.ofBijective_apply, a1RightMulMap,
        LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
      rw [Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ 0 + r.1 })]
      · simp only [↓reduceDIte, a1BasisImg, mul_one, one_mul]
        have hval : ∀ {a b : ℕ} (h : a = b) (w : a1Compl a),
            ((h ▸ w : a1Compl b) : steenrodDeg b).1 = w.1.1 := by rintro a _ rfl _; rfl
        exact (hval _ v).symm
      · intro i _ hne; simp [show i.1 ≠ 0 from fun h => hne (Subtype.ext h)]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hsymm, Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ 0 + r.1 })]
    · funext s
      dsimp only [induceSingleVec, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_pos rfl]
      by_cases hs : s.1 = r.1
      · rw [dif_pos (show s.1 = 0 + r.1 - basisDeg 0 by simp [basisDeg]; omega), dif_pos hs]
        have hmerge : ∀ {a b : ℕ} (h1 : a = b) (h2 : s.1 = b) (h3 : s.1 = a)
            (w : a1Compl a) (y : M.carrier (q - a)) (hsub : q - a + basisDeg 0 = q - b),
            (h2.symm ▸ ((h1 ▸ w) ⊗ₜ[ZMod 2] M.castDeg hsub (M.actBasis 0 (q - a) y)) :
              a1Compl s.1 ⊗[ZMod 2] M.carrier (q - s.1)) =
            h3.symm ▸ (w ⊗ₜ[ZMod 2] y) := by rintro _ _ rfl rfl _ _ _ _; rfl
        exact hmerge (show r.1 = 0 + r.1 - basisDeg 0 by simp [basisDeg])
          (show s.1 = 0 + r.1 - basisDeg 0 by simp [basisDeg]; omega) hs v m _
      · rw [dif_neg (show s.1 ≠ 0 + r.1 - basisDeg 0 by simp [basisDeg]; omega), dif_neg hs]
    · intro i _ hne
      dsimp only
      rw [dif_neg (show i.1 ≠ 0 from fun h => hne (Subtype.ext h)), TensorProduct.zero_tmul, map_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private noncomputable def induceCast (M : GradedA1Module) {t₁ t₂ : ℕ} (h : t₁ = t₂) :
    InduceCarrier M t₁ →ₗ[ZMod 2] InduceCarrier M t₂ where
  toFun y s := LinearMap.lTensor (a1Compl s.1)
    (M.castDeg (congrArg (· - s.1) h)).toLinearMap (y ⟨s.1, h ▸ s.2⟩)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => by simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

private lemma induceCast_eq_rec (M : GradedA1Module) {t₁ t₂ : ℕ} (h : t₁ = t₂)
    (y : InduceCarrier M t₁) : induceCast M h y = h ▸ y := by
  subst h; funext s
  change LinearMap.lTensor (a1Compl s.1) LinearMap.id (y s) = y s
  rw [LinearMap.lTensor_id, LinearMap.id_apply]

private lemma induceActA_mul_term (M : GradedA1Module) (p₁ p₂ q r : ℕ) (hr : r ≤ q)
    (s : Fin (q + (p₁ + p₂) + 1)) (m : M.carrier (q - r))
    (j : { j : Fin 8 // basisDeg j ≤ p₂ + r })
    (i : { i : Fin 8 // basisDeg i ≤ p₁ + (p₂ + r - basisDeg j.1) })
    (w : a1Compl (p₁ + (p₂ + r - basisDeg j.1) - basisDeg i.1)) :
    (∑ k : { k : Fin 8 // basisDeg k ≤ p₁ + p₂ + r },
      induceSingleVec M (t := q + (p₁ + p₂)) (p₁ + p₂ + r - basisDeg k.1) (by omega)
        ((if h : basisMul i.1 j.1 = some k.1 then
          (show p₁ + (p₂ + r - basisDeg j.1) - basisDeg i.1 = p₁ + p₂ + r - basisDeg k.1 by
            have := basisMul_deg i.1 j.1 k.1 h; omega) ▸ w else 0) ⊗ₜ[ZMod 2]
          M.castDeg (by omega) (M.actBasis k.1 (q - r) m)) s) =
      (congrArg (· - s.1) (show q + p₂ + p₁ = q + (p₁ + p₂) by omega)) ▸
        induceSingleVec M (t := q + p₂ + p₁) (p₁ + (p₂ + r - basisDeg j.1) - basisDeg i.1) (by omega)
          (w ⊗ₜ[ZMod 2] M.castDeg (by omega)
            (M.actBasis i.1 (q + p₂ - (p₂ + r - basisDeg j.1))
              (M.castDeg (by omega) (M.actBasis j.1 (q - r) m)))) ⟨s.1, by omega⟩ := by
  have hrec0 : ∀ {d₁ d₂ : ℕ} (e : d₁ = d₂),
      (e ▸ (0 : a1Compl s.1 ⊗[ZMod 2] M.carrier d₁) : a1Compl s.1 ⊗[ZMod 2] M.carrier d₂) = 0 := by
    rintro _ _ rfl; rfl
  have hact_cast : ∀ {a₁ a₂ : ℕ} (e : a₁ = a₂) (y : M.carrier a₁),
      M.actBasis i.1 a₂ (M.castDeg e y) =
        M.castDeg (by omega) (M.actBasis i.1 a₁ y) := by rintro a₁ _ rfl _; rfl
  rw [hact_cast, GradedA1Module.castDeg_trans]
  rcases Option.eq_none_or_eq_some (basisMul i.1 j.1) with hmul | ⟨k, hmul⟩
  · rw [M.actBasis_comp_none i.1 j.1 hmul, map_zero, TensorProduct.tmul_zero, map_zero,
      Pi.zero_apply, hrec0]
    exact Finset.sum_eq_zero fun k _ => by
      rw [dif_neg (by rw [hmul]; simp), TensorProduct.zero_tmul, map_zero]; rfl
  · have hk : basisDeg k ≤ p₁ + p₂ + r := by have := basisMul_deg i.1 j.1 k hmul; omega
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · rw [dif_pos hmul]
      have hcomp := M.actBasis_comp_some i.1 j.1 k hmul (q - r) m
      have hdeg_s : p₁ + (p₂ + r - basisDeg j.1) - basisDeg i.1 =
          p₁ + p₂ + r - basisDeg k := by have := basisMul_deg i.1 j.1 k hmul; omega
      dsimp only [induceSingleVec, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hs : s.1 = p₁ + p₂ + r - basisDeg k
      · rw [dif_pos hs, dif_pos (by omega)]
        have hstep : M.castDeg (show q - r + basisDeg j.1 + basisDeg i.1 =
            q + p₂ + p₁ - (p₁ + (p₂ + r - basisDeg j.1) - basisDeg i.1) by omega)
            (M.actBasis i.1 (q - r + basisDeg j.1) (M.actBasis j.1 (q - r) m)) =
          M.castDeg (show q - r + basisDeg k =
            q + p₂ + p₁ - (p₁ + (p₂ + r - basisDeg j.1) - basisDeg i.1) by omega)
            (M.actBasis k (q - r) m) := by
          rw [← hcomp, GradedA1Module.castDeg_trans]
        rw [hstep]
        have hmerge : ∀ {d₁ d₂ t₁ t₂ : ℕ} (hd : d₂ = d₁) (hs1 : s.1 = d₁) (ht : t₁ = t₂)
            (w' : a1Compl d₂) (y : M.carrier (q - r + basisDeg k))
            (h1 : q - r + basisDeg k = t₂ - d₁) (h2 : q - r + basisDeg k = t₁ - d₂),
            (hs1.symm ▸ ((hd ▸ w') ⊗ₜ[ZMod 2] M.castDeg h1 y) : a1Compl s.1 ⊗[ZMod 2] M.carrier (t₂ - s.1)) =
            (congrArg (· - s.1) ht) ▸ ((hs1.trans hd.symm).symm ▸ (w' ⊗ₜ[ZMod 2] M.castDeg h2 y)) := by
          rintro _ _ _ _ rfl rfl rfl _ _ _ _; rfl
        exact hmerge hdeg_s hs (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) w
          (M.actBasis k (q - r) m) _ _
      · rw [dif_neg hs, dif_neg (by omega)]; exact (hrec0 _).symm
    · intro k' _ hne
      rw [dif_neg (by rw [hmul]; simp [show k ≠ k'.1 from fun h => hne (Subtype.ext h.symm)]),
        TensorProduct.zero_tmul, map_zero]; rfl
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

private lemma induceActA_mul_aux (M : GradedA1Module) (p₁ p₂ q : ℕ)
    (a : steenrodDeg p₁) (b : steenrodDeg p₂) (x : InduceCarrier M q) :
    induceActA M (p₁ + p₂) q ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩ x =
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) ▸
        induceActA M p₁ (q + p₂) a (induceActA M p₂ q b x) := by
  let L : InduceCarrier M q →ₗ[ZMod 2] InduceCarrier M (q + (p₁ + p₂)) :=
    induceActA M (p₁ + p₂) q ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩
  let R : InduceCarrier M q →ₗ[ZMod 2] InduceCarrier M (q + (p₁ + p₂)) :=
    (induceCast M (show q + p₂ + p₁ = q + (p₁ + p₂) by omega)).comp
      ((induceActA M p₁ (q + p₂) a).comp (induceActA M p₂ q b))
  suffices hLR : L x = R x by simpa only [L, R, LinearMap.comp_apply, induceCast_eq_rec] using hLR
  have hblock : ∀ r : Fin (q + 1),
      L.comp (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2)) =
        R.comp (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2)) := by
    intro r; apply TensorProduct.ext'; intro v m
    change induceActA M (p₁ + p₂) q ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩
        (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] m)) =
      induceCast M (show q + p₂ + p₁ = q + (p₁ + p₂) by omega)
        (induceActA M p₁ (q + p₂) a (induceActA M p₂ q b
          (induceSingleVec M r.1 (Nat.le_of_lt_succ r.2) (v ⊗ₜ[ZMod 2] m))))
    rw [induceActA_singleVec, induceActA_singleVec]
    simp only [induceActBlock, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, map_sum]
    set u₂ := (steenrodFreeOverA1Equiv (p₂ + r.1)).symm ⟨b.1 * v.1.1, mul_mem_steenrodDeg b.2 v.1.2⟩
    set u₁ : ∀ j : { j : Fin 8 // basisDeg j ≤ p₂ + r.1 },
        ∀ i : { i : Fin 8 // basisDeg i ≤ p₁ + (p₂ + r.1 - basisDeg j.1) },
          a1Compl (p₁ + (p₂ + r.1 - basisDeg j.1) - basisDeg i.1) :=
      fun j => (steenrodFreeOverA1Equiv (p₁ + (p₂ + r.1 - basisDeg j.1))).symm
        ⟨a.1 * (u₂ j).1.1, mul_mem_steenrodDeg a.2 (u₂ j).1.2⟩
    have hsymm_eq : (steenrodFreeOverA1Equiv (p₁ + p₂ + r.1)).symm
        ⟨a.1 * b.1 * v.1.1, mul_mem_steenrodDeg (mul_mem_steenrodDeg a.2 b.2) v.1.2⟩ =
        fun k => ∑ j : { j : Fin 8 // basisDeg j ≤ p₂ + r.1 },
          ∑ i : { i : Fin 8 // basisDeg i ≤ p₁ + (p₂ + r.1 - basisDeg j.1) },
            if h : basisMul i.1 j.1 = some k.1 then
              (show p₁ + (p₂ + r.1 - basisDeg j.1) - basisDeg i.1 = p₁ + p₂ + r.1 - basisDeg k.1 by
                have := basisMul_deg i.1 j.1 k.1 h; omega) ▸ u₁ j i
            else 0 := by
      apply (steenrodFreeOverA1Equiv (p₁ + p₂ + r.1)).injective
      rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
      simp only [steenrodFreeOverA1Equiv, LinearEquiv.ofBijective_apply, a1RightMulMap,
        LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
      have hval_rec : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (w : a1Compl d₁),
          ((h ▸ w : a1Compl d₂) : steenrodDeg d₂).1 = w.1.1 := by rintro d _ rfl _; rfl
      have hRHS_val :
          ∑ k : { k : Fin 8 // basisDeg k ≤ p₁ + p₂ + r.1 },
            ∑ j : { j : Fin 8 // basisDeg j ≤ p₂ + r.1 },
              ∑ i : { i : Fin 8 // basisDeg i ≤ p₁ + (p₂ + r.1 - basisDeg j.1) },
                (if h : basisMul i.1 j.1 = some k.1 then
                  (u₁ j i).1.1 * a1BasisImg k.1 else 0) =
          a.1 * b.1 * v.1.1 := by
        rw [Finset.sum_comm]
        trans (∑ j : { j : Fin 8 // basisDeg j ≤ p₂ + r.1 },
          ∑ i : { i : Fin 8 // basisDeg i ≤ p₁ + (p₂ + r.1 - basisDeg j.1) },
            (u₁ j i).1.1 * (a1BasisImg i.1 * a1BasisImg j.1))
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [a1BasisImg_mul]
          cases hmul : basisMul i.1 j.1 with
          | none => simp
          | some k =>
            have hk : basisDeg k ≤ p₁ + p₂ + r.1 := by
              have := basisMul_deg i.1 j.1 k hmul; omega
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro k' _ hne; simp [show k ≠ k'.1 from fun h => hne (Subtype.ext h.symm)]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · calc ∑ j, ∑ i, (u₁ j i).1.1 * (a1BasisImg i.1 * a1BasisImg j.1)
              = ∑ j, (∑ i, (u₁ j i).1.1 * a1BasisImg i.1) * a1BasisImg j.1 :=
                Finset.sum_congr rfl fun j _ => by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
            _ = ∑ j, (a.1 * (u₂ j).1.1) * a1BasisImg j.1 :=
                Finset.sum_congr rfl fun j _ => by rw [steenrodFreeOverA1Equiv_symm_sum]
            _ = a.1 * ∑ j, (u₂ j).1.1 * a1BasisImg j.1 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
            _ = a.1 * (b.1 * v.1.1) := by rw [steenrodFreeOverA1Equiv_symm_sum]
            _ = a.1 * b.1 * v.1.1 := (mul_assoc _ _ _).symm
      rw [← hRHS_val]
      refine Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [hval_rec]
      · exact (zero_mul (a1BasisImg k.1)).symm
    rw [hsymm_eq]; funext s
    rw [Finset.sum_apply, Finset.sum_apply]
    simp only [induceCast_eq_rec, induceCarrier_eq_rec, induceActA_singleVec, induceActBlock,
      LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul, Finset.sum_apply,
      TensorProduct.sum_tmul, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      induceActA_mul_term M p₁ p₂ q r.1 (Nat.le_of_lt_succ r.2) s m j i (u₁ j i)
  rw [induceCarrier_decomp M x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun r _ => LinearMap.congr_fun (hblock r) (x r)

/-- **Induction functor `𝒜 ⊗_{𝒜(1)} M`** from graded `𝒜(1)`-modules to graded `𝒜`-modules. -/
noncomputable def induceA1ToA (M : GradedA1Module) : GradedAModule where
  carrier := InduceCarrier M
  addCommGroup _ := @Pi.addCommGroup _ _ (fun _ => Module.addCommMonoidToAddCommGroup (ZMod 2))
  module _ := Pi.module _ _ _
  actA := induceActA M
  actA_one := induceActA_one_aux M
  actA_mul := induceActA_mul_aux M

/-- Functorial action of `induceA1ToA` on `𝒜(1)`-module homomorphisms. -/
noncomputable def induceA1ToA_map {M₁ M₂ : GradedA1Module} (f : A1Hom M₁ M₂) :
    AHom (induceA1ToA M₁) (induceA1ToA M₂) where
  toFun t :=
    { toFun := fun x r => LinearMap.lTensor (a1Compl r.1) (f.toFun (t - r.1)) (x r)
      map_add' := fun x y => funext fun r =>
        map_add (LinearMap.lTensor (a1Compl r.1) (f.toFun (t - r.1))) (x r) (y r)
      map_smul' := fun c x => funext fun r =>
        map_smul (LinearMap.lTensor (a1Compl r.1) (f.toFun (t - r.1))) c (x r) }
  map_actA p q a x := by
    have hsingle : ∀ (t r : ℕ) (hr : r ≤ t) (z : a1Compl r ⊗[ZMod 2] M₁.carrier (t - r)) (s : Fin (t + 1)),
        LinearMap.lTensor (a1Compl s.1) (f.toFun (t - s.1)) (induceSingleVec M₁ r hr z s) =
          induceSingleVec M₂ r hr (LinearMap.lTensor (a1Compl r) (f.toFun (t - r)) z) s := by
      intro t r hr z s
      simp only [induceSingleVec, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · subst h; rfl
      · simp
    funext s
    change LinearMap.lTensor (a1Compl s.1) (f.toFun (q + p - s.1)) (induceActA M₁ p q a x s) =
      induceActA M₂ p q a (fun r => LinearMap.lTensor (a1Compl r.1) (f.toFun (q - r.1)) (x r)) s
    simp only [induceActA, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    induction x r using TensorProduct.induction_on with
    | zero => simp
    | add z₁ z₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, ih₁, ih₂]
    | tmul v m =>
      simp only [induceActBlock, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul,
        LinearMap.lTensor_tmul, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsingle, LinearMap.lTensor_tmul, f.map_castDeg, f.map_basis]

/-! ### Exactness of `induceA1ToA` (Flatness over `𝔽₂`) -/

private lemma lTensor_surjective_field (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    {M N : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup N] [Module (ZMod 2) N]
    (f : M →ₗ[ZMod 2] N) (hf : Function.Surjective f) :
    Function.Surjective (LinearMap.lTensor V f) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul v n => obtain ⟨m, rfl⟩ := hf n; exact ⟨v ⊗ₜ[ZMod 2] m, rfl⟩
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨x₁, rfl⟩; rcases ih₂ with ⟨x₂, rfl⟩; exact ⟨x₁ + x₂, map_add _ _ _⟩

private lemma lTensor_exact_field (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    {A B C : Type*} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup C] [Module (ZMod 2) C]
    (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (hex : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range (LinearMap.lTensor V f) = LinearMap.ker (LinearMap.lTensor V g) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have hgf : g.comp f = 0 := by ext a; exact (hex ▸ ⟨a, rfl⟩ : f a ∈ LinearMap.ker g)
    rw [hgf, LinearMap.lTensor_zero, LinearMap.zero_apply]
  · intro z hz
    classical
    rw [LinearMap.mem_ker] at hz
    let Bv := Module.Basis.ofVectorSpace (ZMod 2) V
    let eB := ((TensorProduct.congr Bv.repr (LinearEquiv.refl (ZMod 2) B)).trans
      (TensorProduct.finsuppLeft (ZMod 2) (ZMod 2) (ZMod 2) B _)).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.lid (ZMod 2) B))
    let eC := ((TensorProduct.congr Bv.repr (LinearEquiv.refl (ZMod 2) C)).trans
      (TensorProduct.finsuppLeft (ZMod 2) (ZMod 2) (ZMod 2) C _)).trans
      (Finsupp.mapRange.linearEquiv (TensorProduct.lid (ZMod 2) C))
    let Fz := eB z
    have hcomm : ∀ y : V ⊗[ZMod 2] B, ∀ ι, eC (LinearMap.lTensor V g y) ι = g (eB y ι) := by
      intro y ι
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v b =>
        simp only [eB, eC, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          LinearMap.lTensor_tmul, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
          TensorProduct.finsuppLeft_apply_tmul_apply, TensorProduct.lid_tmul, map_smul]
      | add y₁ y₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    have hker : ∀ ι, Fz ι ∈ LinearMap.ker g := fun ι => by
      rw [LinearMap.mem_ker, ← hcomm z ι, hz, map_zero, Finsupp.zero_apply]
    have hlift : ∀ ι ∈ Fz.support, ∃ a : A, f a = Fz ι := fun ι _ => by
      have hmem : Fz ι ∈ LinearMap.range f := hex.symm ▸ hker ι
      exact hmem
    choose lift hlift_eq using hlift
    refine ⟨∑ ι ∈ Fz.support.attach, Bv ι.1 ⊗ₜ[ZMod 2] lift ι.1 ι.2, ?_⟩
    apply eB.injective; ext ι
    rw [map_sum, map_sum, Finsupp.finsetSum_apply]
    have heB_basis : ∀ (i : Module.Basis.ofVectorSpaceIndex (ZMod 2) V) (b : B),
        eB (Bv i ⊗ₜ[ZMod 2] b) ι = if i = ι then b else 0 := fun i b => by
      simp only [eB, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        Module.Basis.repr_self, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
        TensorProduct.finsuppLeft_apply_tmul_apply, TensorProduct.lid_tmul, Finsupp.single_apply]
      split_ifs <;> simp
    simp_rw [LinearMap.lTensor_tmul, heB_basis]
    by_cases hmem : ι ∈ Fz.support
    · rw [Finset.sum_eq_single ⟨ι, hmem⟩]
      · rw [if_pos rfl, hlift_eq ι hmem]
      · intro j _ hne; rw [if_neg (fun h => hne (Subtype.ext h))]
      · intro hnot; exact absurd (Finset.mem_attach _ ⟨ι, hmem⟩) hnot
    · rw [Finsupp.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun j _ => by rw [if_neg (fun (h : j.1 = ι) => hmem (h ▸ j.2))]

/-- Exactness of a composable pair of `𝒜`-module homomorphisms through internal degree `T`. -/
def ExactAStep {A B C : GradedAModule} (f : AHom A B) (g : AHom B C) (T : ℕ) : Prop :=
  ∀ t ≤ T, LinearMap.range (f.toFun t) = LinearMap.ker (g.toFun t)

/-- `𝒜 ⊗_{𝒜(1)} -` preserves surjectivity through degree `T`. -/
theorem induceA1ToA_surjective {M₁ M₂ : GradedA1Module} (f : A1Hom M₁ M₂) (T : ℕ)
    (hf : ∀ t ≤ T, Function.Surjective (f.toFun t)) :
    ∀ t ≤ T, Function.Surjective ((induceA1ToA_map f).toFun t) := by
  intro t ht y
  have hcoord : ∀ r : Fin (t + 1),
      ∃ z, LinearMap.lTensor (a1Compl r.1) (f.toFun (t - r.1)) z = y r :=
    fun r => lTensor_surjective_field (a1Compl r.1) (f.toFun (t - r.1)) (hf (t - r.1) (by omega)) (y r)
  choose x hx using hcoord; exact ⟨x, funext hx⟩

/-- **Exactness of `𝒜 ⊗_{𝒜(1)} -`:** because `𝒜` is free as a graded right `𝒜(1)`-module,
`induceA1ToA` sends every exact `𝒜(1)`-sequence to an exact `𝒜`-sequence. -/
theorem induceA1ToA_exact {A B C : GradedA1Module} (f : A1Hom A B) (g : A1Hom B C) (T : ℕ)
    (hex : ExactA1Step f g T) : ExactAStep (induceA1ToA_map f) (induceA1ToA_map g) T := by
  intro t ht; ext y; constructor
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker]; funext r
    have he := lTensor_exact_field (a1Compl r.1) (f.toFun (t - r.1)) (g.toFun (t - r.1))
      (hex (t - r.1) (by omega))
    exact (he ▸ ⟨x r, rfl⟩ : (induceA1ToA_map f).toFun t x r ∈
      LinearMap.ker (LinearMap.lTensor (a1Compl r.1) (g.toFun (t - r.1))))
  · intro hy
    rw [LinearMap.mem_ker] at hy
    have hcoord : ∀ r : Fin (t + 1),
        ∃ z, LinearMap.lTensor (a1Compl r.1) (f.toFun (t - r.1)) z = y r := fun r => by
      have he := lTensor_exact_field (a1Compl r.1) (f.toFun (t - r.1)) (g.toFun (t - r.1))
        (hex (t - r.1) (by omega))
      have hmem : y r ∈ LinearMap.range (LinearMap.lTensor (a1Compl r.1) (f.toFun (t - r.1))) :=
        he.symm ▸ (congrFun hy r : y r ∈ LinearMap.ker (LinearMap.lTensor (a1Compl r.1) (g.toFun (t - r.1))))
      exact hmem
    choose x hx using hcoord; exact ⟨x, funext hx⟩

end SymmetryPhysics.Topology.GeometricBordism
