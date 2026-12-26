/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodChangeOfRings

/-!
# Finite-Type Free `𝒜`-Modules and the Comparison Theorem

Constructs degreewise-finite graded free `𝒜`-modules `freeAFType (g : ℕ → ℕ)` (covering
infinite-generator finite-type modules such as `𝔽₂`, where `Ext¹_𝒜(𝔽₂, 𝔽₂)` has a class `h_i`
in every degree `2^i`) alongside finite-list free modules `freeASum`, and proves the
Comparison Theorem (existence of chain-map lifts and uniqueness up to chain homotopy) for both
truncated `FreeAResolution M S T` and global `GlobalFreeAResolution M`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct
open SymmetryPhysics.Topology.SteenrodA1Algebra

/-! ### Part 1: Degreewise-Finite Graded Free `𝒜`-Modules `freeAFType` -/

/-- Convert a finite list of generator degrees into degreewise generator multiplicities. -/
def listToMult (degs : List ℕ) (d : ℕ) : ℕ := degs.count d

/-- Carrier of `freeAFType g` in degree `t`: `⨁_{d ≤ t} 𝒜_{t - d}^{g d}`. -/
abbrev FreeAFTypeCarrier (g : ℕ → ℕ) (t : ℕ) :=
  ∀ d : Fin (t + 1), Fin (g d.1) → steenrodDeg (t - d.1)

/-- Left `𝒜`-action on `FreeAFTypeCarrier g`. -/
noncomputable def freeAFTypeActA (g : ℕ → ℕ) (p q : ℕ) :
    steenrodDeg p →ₗ[ZMod 2] (FreeAFTypeCarrier g q →ₗ[ZMod 2] FreeAFTypeCarrier g (q + p)) where
  toFun a :=
    { toFun := fun x d i =>
        if hd : d.1 ≤ q then
          ⟨a.1 * (x ⟨d.1, Nat.lt_succ_of_le hd⟩ i).1, by
            have hm := mul_mem_steenrodDeg a.2 (x ⟨d.1, Nat.lt_succ_of_le hd⟩ i).2
            rwa [show p + (q - d.1) = q + p - d.1 by omega] at hm⟩
        else 0
      map_add' := fun x y => funext fun d => funext fun i => by
        simp only [Pi.add_apply]; split_ifs <;> [exact Subtype.ext (mul_add _ _ _); simp]
      map_smul' := fun r x => funext fun d => funext fun i => by
        simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> [exact Subtype.ext (Algebra.mul_smul_comm _ _ _); simp] }
  map_add' a b := LinearMap.ext fun x => funext fun d => funext fun i => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
    split_ifs <;> [exact Subtype.ext (add_mul _ _ _); simp]
  map_smul' r a := LinearMap.ext fun x => funext fun d => funext fun i => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> [exact Subtype.ext (Algebra.smul_mul_assoc _ _ _); simp]

private lemma freeAFTypeActA_apply_val (g : ℕ → ℕ) (p q : ℕ) (a : steenrodDeg p)
    (x : FreeAFTypeCarrier g q) (d : Fin (q + p + 1)) (i : Fin (g d.1)) :
    (freeAFTypeActA g p q a x d i).1 =
      if hd : d.1 ≤ q then a.1 * (x ⟨d.1, Nat.lt_succ_of_le hd⟩ i).1 else 0 := by
  dsimp only [freeAFTypeActA, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> rfl

/-- Finite-type graded free left `𝒜`-module with `g d` generators in each internal degree `d`. -/
noncomputable def freeAFType (g : ℕ → ℕ) : GradedAModule where
  carrier := FreeAFTypeCarrier g
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA := freeAFTypeActA g
  actA_one q x := funext fun d => funext fun i => Subtype.ext <| by
    rw [freeAFTypeActA_apply_val, dif_pos (Nat.le_of_lt_succ d.2), one_mul]
  actA_mul p1 p2 q a b x := by
    have hrec : ∀ {m1 m2 : ℕ} (e : m1 = m2) (y : FreeAFTypeCarrier g m1)
        (d : Fin (m2 + 1)) (i : Fin (g d.1)),
        ((e ▸ y : FreeAFTypeCarrier g m2) d i).1 = (y ⟨d.1, e ▸ d.2⟩ i).1 := by
      intro m1 m2 e; subst e; intro _ _ _; rfl
    funext d; funext i; apply Subtype.ext
    rw [hrec (show q + p2 + p1 = q + (p1 + p2) by omega),
      freeAFTypeActA_apply_val, freeAFTypeActA_apply_val]
    by_cases hd : d.1 ≤ q
    · have hd2 : d.1 ≤ q + p2 := by omega
      rw [dif_pos hd, dif_pos hd2, freeAFTypeActA_apply_val, dif_pos hd, mul_assoc]
    · by_cases hd2 : d.1 ≤ q + p2
      · rw [dif_neg hd, dif_pos hd2, freeAFTypeActA_apply_val, dif_neg hd, mul_zero]
      · rw [dif_neg hd, dif_neg hd2]

private lemma freeAFType_actA_val (g : ℕ → ℕ) (p q : ℕ) (a : steenrodDeg p)
    (x : (freeAFType g).carrier q) (d : Fin (q + p + 1)) (i : Fin (g d.1)) :
    ((freeAFType g).actA p q a x d i).1 =
      if hd : d.1 ≤ q then a.1 * (x ⟨d.1, Nat.lt_succ_of_le hd⟩ i).1 else 0 :=
  freeAFTypeActA_apply_val g p q a x d i

/-- The `(d, i)`-th free generator of `freeAFType g` in degree `d`. -/
noncomputable def freeAFTypeGen (g : ℕ → ℕ) (d : ℕ) (i : Fin (g d)) :
    (freeAFType g).carrier d :=
  fun d' j =>
    if h : d'.1 = d then
      if (h ▸ j : Fin (g d)) = i then
        ⟨1, by rw [h, Nat.sub_self]; exact one_mem_steenrodDeg⟩
      else 0
    else 0

private lemma freeAFType_castDeg_val (g : ℕ → ℕ) {t1 t2 : ℕ} (h : t1 = t2)
    (x : (freeAFType g).carrier t1) (d : Fin (t2 + 1)) (i : Fin (g d.1)) :
    ((freeAFType g).castDeg h x d i).1 = (x ⟨d.1, h ▸ d.2⟩ i).1 := by
  subst h; rfl

lemma freeAFType_decomp (g : ℕ → ℕ) (t : ℕ) (x : (freeAFType g).carrier t) :
    x = ∑ d : Fin (t + 1), ∑ i : Fin (g d.1),
      (freeAFType g).castDeg (Nat.add_sub_of_le (Nat.le_of_lt_succ d.2))
        ((freeAFType g).actA (t - d.1) d.1 (x d i) (freeAFTypeGen g d.1 i)) := by
  funext d'; funext j; apply Subtype.ext
  have hsum : ∀ {α : Type} (s : Finset α) (F : α → (freeAFType g).carrier t),
      ((∑ a ∈ s, F a) d' j).1 = ∑ a ∈ s, (F a d' j).1 := fun s F => by
    classical induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((F a d' j).1 + ·) ih
  rw [hsum]; simp_rw [hsum]
  rw [Finset.sum_eq_single d']
  · rw [Finset.sum_eq_single j]
    · rw [freeAFType_castDeg_val, freeAFType_actA_val, dif_pos le_rfl]; simp [freeAFTypeGen]
    · intro i _ hne
      rw [freeAFType_castDeg_val, freeAFType_actA_val, dif_pos le_rfl]; simp [freeAFTypeGen, if_neg hne.symm]
    · exact fun h => absurd (Finset.mem_univ j) h
  · intro d _ hne; refine Finset.sum_eq_zero fun i _ => ?_
    rw [freeAFType_castDeg_val, freeAFType_actA_val]
    split_ifs
    · simp [freeAFTypeGen, dif_neg (show d'.1 ≠ d.1 from fun h => hne (Fin.ext h.symm))]
    · rfl
  · exact fun h => absurd (Finset.mem_univ d') h

/-- Universal property of `freeAFType g`:
`Hom_𝒜(freeAFType g, N) ≃ₗ[ZMod 2] ∀ d : ℕ, Fin (g d) → N.carrier d`. -/
noncomputable def freeAFTypeHomEquiv (g : ℕ → ℕ) (N : GradedAModule) :
    AHom (freeAFType g) N ≃ₗ[ZMod 2] (∀ d : ℕ, Fin (g d) → N.carrier d) where
  toFun f d i := f.toFun d (freeAFTypeGen g d i)
  invFun imgs :=
    { toFun := fun t =>
        { toFun := fun x =>
            ∑ d : Fin (t + 1), ∑ i : Fin (g d.1),
              N.castDeg (Nat.add_sub_of_le (Nat.le_of_lt_succ d.2))
                (N.actA (t - d.1) d.1 (x d i) (imgs d.1 i))
          map_add' := fun x y => by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
            change N.castDeg _ (N.actA _ _ (x d i + y d i) _) = _; rw [map_add, LinearMap.add_apply, map_add]
          map_smul' := fun r x => by
            rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            change N.castDeg _ (N.actA _ _ (r • x d i) _) = _; rw [map_smul, LinearMap.smul_apply, map_smul] }
      map_actA := fun p q a x => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum]
        conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d : Fin (q + p + 1) => d.1 ≤ q)]
        have hzero : ∑ d ∈ Finset.univ.filter (fun d : Fin (q + p + 1) => ¬ d.1 ≤ q),
            ∑ i : Fin (g d.1), N.castDeg (Nat.add_sub_of_le (Nat.le_of_lt_succ d.2))
              (N.actA (q + p - d.1) d.1 (((freeAFType g).actA p q a x) d i) (imgs d.1 i)) = 0 :=
          Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun i _ => by
            have h0 : ((freeAFType g).actA p q a x) d i = 0 := Subtype.ext <| by
              rw [freeAFType_actA_val, dif_neg (Finset.mem_filter.mp hd).2]; rfl
            rw [h0, map_zero, LinearMap.zero_apply, map_zero]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun d hd => (⟨d.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hd).2⟩ : Fin (q + 1)))
          (fun _ _ => Finset.mem_univ _)
          (fun d1 _ d2 _ h => Fin.ext (congrArg (Fin.val (n := q + 1)) h))
          (fun d _ => ⟨⟨d.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ d.2⟩, rfl⟩)
          (fun d hd => ?_)
        have hle : d.1 ≤ q := (Finset.mem_filter.mp hd).2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [N.actA_castDeg]
        have hmul := N.actA_mul_cast p (q - d.1) d.1 a (x ⟨d.1, Nat.lt_succ_of_le hle⟩ i) (imgs d.1 i)
        have hval : (((freeAFType g).actA p q a x) d i).1 = a.1 * (x ⟨d.1, Nat.lt_succ_of_le hle⟩ i).1 := by
          rw [freeAFType_actA_val, dif_pos hle]
        have hcast : ∀ (k1 k2 : ℕ) (hk : k1 = k2) (h1 : d.1 + k1 = q + p) (h2 : d.1 + k2 = q + p)
            (u1 : steenrodDeg k1) (u2 : steenrodDeg k2), u1.1 = u2.1 →
            N.castDeg h1 (N.actA k1 d.1 u1 (imgs d.1 i)) = N.castDeg h2 (N.actA k2 d.1 u2 (imgs d.1 i)) := by
          rintro k _ rfl _ _ u1 u2 hu; congr 1; exact N.actA_eq_of_val_eq hu _
        rw [hcast (q + p - d.1) (p + (q - d.1)) (by omega) _ (by omega) _
          ⟨a.1 * (x ⟨d.1, Nat.lt_succ_of_le hle⟩ i).1, mul_mem_steenrodDeg a.2 (x ⟨d.1, Nat.lt_succ_of_le hle⟩ i).2⟩ hval,
          hmul, N.castDeg_trans] }
  left_inv f := by
    apply AHom.ext; funext t; apply LinearMap.ext; intro x
    conv_rhs => rw [freeAFType_decomp g t x]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, AHom.map_castDeg, f.map_actA]
  right_inv imgs := funext fun d => funext fun i => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1))]
    · rw [Finset.sum_eq_single i]
      · simp only [freeAFTypeGen, ↓reduceDIte, ↓reduceIte]
        have h1 : ∀ (k : ℕ) (hk : k = 0) (u : steenrodDeg k) (hu : u.1 = 1) (h2 : d + k = d),
            N.castDeg h2 (N.actA k d u (imgs d i)) = imgs d i := by
          rintro _ rfl u hu _; rw [N.actA_eq_of_val_eq (b := ⟨1, one_mem_steenrodDeg⟩) hu, N.actA_one]; rfl
        exact h1 (d - d) (Nat.sub_self d) _ rfl _
      · intro j _ hne; simp [freeAFTypeGen, if_neg hne]
      · exact fun h => absurd (Finset.mem_univ i) h
    · intro d' _ hne; exact Finset.sum_eq_zero fun j _ => by simp [freeAFTypeGen, dif_neg (show d'.1 ≠ d from fun h => hne (Fin.ext h))]
    · exact fun h => absurd (Finset.mem_univ _) h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma liftFreeAFType {g : ℕ → ℕ} {Q K : GradedAModule}
    (u : AHom (freeAFType g) K) (p : AHom Q K)
    (hlift : ∀ d i, ∃ y : Q.carrier d, p.toFun d y = u.toFun d (freeAFTypeGen g d i)) :
    ∃ f : AHom (freeAFType g) Q, p.comp f = u := by
  classical
  let imgs : ∀ d, Fin (g d) → Q.carrier d := fun d i => (hlift d i).choose
  refine ⟨(freeAFTypeHomEquiv g Q).symm imgs,
    (freeAFTypeHomEquiv g K).injective (funext fun d => funext fun i => ?_)⟩
  change p.toFun d (((freeAFTypeHomEquiv g Q).symm imgs).toFun d (freeAFTypeGen g d i)) = _
  rw [show ((freeAFTypeHomEquiv g Q).symm imgs).toFun d (freeAFTypeGen g d i) = imgs d i from
    congrFun (congrFun ((freeAFTypeHomEquiv g Q).apply_symm_apply imgs) d) i]
  exact (hlift d i).choose_spec

/-! ### Part 2: `FreeAResolution`, `GlobalFreeAResolution`, and `freeASum` Lifting -/

/-- A graded free `𝒜`-resolution of `M` exact through homological degree `S` and internal
degree `T`, with `P_s = freeASum (gens s)`. -/
structure FreeAResolution (M : GradedAModule) (S T : ℕ) where
  gens : ℕ → List ℕ
  d0 : AHom (freeASum (gens 0)) M
  d : ∀ s : ℕ, AHom (freeASum (gens (s + 1))) (freeASum (gens s))
  d0_surj : ∀ t ≤ T, Function.Surjective (d0.toFun t)
  exact_zero : 0 < S → ExactAStep (d 0) d0 T
  exact_succ : ∀ s, s + 1 < S → ExactAStep (d (s + 1)) (d s) T

/-- Any minimal `𝒜(1)`-resolution induces a graded free `𝒜`-resolution of `𝒜 ⊗_{𝒜(1)} M`. -/
noncomputable def inducedResolution {M : GradedA1Module} {S T : ℕ}
    (R : MinimalA1Resolution M S T) : FreeAResolution (induceA1ToA M) S T where
  gens := R.gens
  d0 := induceA1ToA_map R.d0
  d s := induceA1ToA_map (R.d s)
  d0_surj := (inducedResolution_exact R).1
  exact_zero := (inducedResolution_exact R).2.1
  exact_succ := (inducedResolution_exact R).2.2

/-- A globally exact finite-type graded free `𝒜`-resolution of `M` (exact in all `s, t : ℕ`),
with `gens s d` generators in homological degree `s` and internal degree `d`. -/
structure GlobalFreeAResolution (M : GradedAModule) where
  gens : ℕ → ℕ → ℕ
  d0 : AHom (freeAFType (gens 0)) M
  d : ∀ s : ℕ, AHom (freeAFType (gens (s + 1))) (freeAFType (gens s))
  d0_surj : ∀ t, Function.Surjective (d0.toFun t)
  exact_zero : ∀ t, LinearMap.range ((d 0).toFun t) = LinearMap.ker (d0.toFun t)
  exact_succ : ∀ s t, LinearMap.range ((d (s + 1)).toFun t) = LinearMap.ker ((d s).toFun t)

/-- The `i`-th free `𝒜`-generator of `freeASum degs` in degree `degs.get i`. -/
noncomputable def freeASumGen (degs : List ℕ) (i : Fin degs.length) :
    (freeASum degs).carrier (degs.get i) :=
  (induceUnit (freeA1Sum degs)).toFun (degs.get i) (freeA1SumGen degs i)

lemma freeASumHomEquiv_symm_gen (degs : List ℕ) (N : GradedAModule)
    (img : ∀ i : Fin degs.length, N.carrier (degs.get i)) (i : Fin degs.length) :
    ((freeASumHomEquiv degs N).symm img).toFun (degs.get i) (freeASumGen degs i) = img i :=
  congrFun ((freeASumHomEquiv degs N).apply_symm_apply img) i

private lemma induceSingleVec_eq_castDeg_actA (M : GradedA1Module) (t r : ℕ) (hr : r ≤ t)
    (v : a1Compl r) (m : M.carrier (t - r)) :
    induceSingleVec M r hr (v ⊗ₜ[ZMod 2] m) =
      (induceA1ToA M).castDeg (Nat.sub_add_cancel hr)
        ((induceA1ToA M).actA r (t - r) v.1 ((induceUnit M).toFun (t - r) m)) := by
  have hsymm : (steenrodFreeOverA1Equiv (r + 0)).symm
      ⟨v.1.1 * 1, mul_mem_steenrodDeg v.1.2 one_mem_steenrodDeg⟩ =
      fun i => if h : i.1 = 0 then
        (show r = r + 0 - basisDeg i.1 by rw [h]; simp [basisDeg]) ▸ v else 0 := by
    apply (steenrodFreeOverA1Equiv (r + 0)).injective
    rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
    simp only [steenrodFreeOverA1Equiv, LinearEquiv.ofBijective_apply, a1RightMulMap,
      LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum]
    rw [Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ r + 0 })]
    · simp only [↓reduceDIte, a1BasisImg, mul_one]
    · intro i _ hne
      simp only [dif_neg (show i.1 ≠ 0 from fun h => hne (Subtype.ext h))]; exact zero_mul _
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  let w0 : (induceA1ToA M).carrier (t - r + r) :=
    induceSingleVec M (r + 0 - basisDeg 0) (by simp [basisDeg])
      (((show r = r + 0 - basisDeg 0 by simp [basisDeg]) ▸ v) ⊗ₜ[ZMod 2]
        M.castDeg (by simp [basisDeg])
          (M.actBasis 0 (t - r - 0) (M.castDeg (Nat.sub_zero (t - r)).symm m)))
  have hact : (induceA1ToA M).actA r (t - r) v.1 ((induceUnit M).toFun (t - r) m) = w0 := by
    change induceActA M r (t - r) v.1 (induceSingleVec M 0 (Nat.zero_le _) _) = _
    rw [induceActA_singleVec]
    simp only [induceActBlock, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.lift.tmul]
    rw [hsymm, Finset.sum_eq_single (⟨0, by simp [basisDeg]⟩ : { i : Fin 8 // basisDeg i ≤ r + 0 })]
    · simp only [↓reduceDIte]; rfl
    · intro i _ hne; dsimp only
      rw [dif_neg (show i.1 ≠ 0 from fun h => hne (Subtype.ext h)), TensorProduct.zero_tmul, map_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hact, (induceA1ToA M).castDeg_eq_rec]
  change induceSingleVec M r hr (v ⊗ₜ[ZMod 2] m) = (Nat.sub_add_cancel hr ▸ (w0 : InduceCarrier M (t - r + r)) : InduceCarrier M t)
  funext s; conv_rhs => rw [induceCarrier_eq_rec]
  dsimp only [w0, induceSingleVec, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hs : s.1 = r
  · rw [dif_pos hs, dif_pos (show s.1 = r + 0 - basisDeg 0 by simp [basisDeg]; omega)]
    have hmerge : ∀ {k d t1 t2 : ℕ} (hd : r = d) (ht : t1 = t2) (hs1 : k = r) (hs2 : k = d)
        (y : M.carrier (t2 - r)) (hsub : t2 - r - 0 + basisDeg 0 = t1 - d),
        (hs1.symm ▸ (v ⊗ₜ[ZMod 2] y) : a1Compl k ⊗[ZMod 2] M.carrier (t2 - k)) =
        (congrArg (· - k) ht) ▸ (hs2.symm ▸ ((hd ▸ v) ⊗ₜ[ZMod 2]
          M.castDeg hsub (M.actBasis 0 (t2 - r - 0) (M.castDeg (Nat.sub_zero (t2 - r)).symm y)))) := by
      rintro _ _ _ _ rfl rfl rfl _ _ _; rfl
    exact hmerge (show r = r + 0 - basisDeg 0 by simp [basisDeg]) (Nat.sub_add_cancel hr) hs
      (show s.1 = r + 0 - basisDeg 0 by simp [basisDeg]; omega) m _
  · rw [dif_neg hs, dif_neg (show s.1 ≠ r + 0 - basisDeg 0 by simp [basisDeg]; omega)]
    have h0 : ∀ {d1 d2 : ℕ} (e : d1 = d2),
        (e ▸ (0 : a1Compl s.1 ⊗[ZMod 2] M.carrier d1) : a1Compl s.1 ⊗[ZMod 2] M.carrier d2) = 0 := by
      rintro _ _ rfl; rfl
    exact (h0 _).symm

/-- Bounded-degree locality for `freeASum`. -/
theorem freeASum_eq_on_le {degs : List ℕ} {N : GradedAModule} {T : ℕ}
    {f g : AHom (freeASum degs) N}
    (hgen : ∀ i : Fin degs.length, degs.get i ≤ T →
      f.toFun (degs.get i) (freeASumGen degs i) = g.toFun (degs.get i) (freeASumGen degs i)) :
    ∀ t ≤ T, f.toFun t = g.toFun t := by
  have hzero : ∀ (h : AHom (freeASum degs) N),
      (∀ i : Fin degs.length, degs.get i ≤ T → h.toFun (degs.get i) (freeASumGen degs i) = 0) →
      ∀ t ≤ T, h.toFun t = 0 := by
    intro h hh t ht
    let ψ : A1Hom (freeA1Sum degs) (restrictAToA1 N) := changeOfRingsHomEquiv (freeA1Sum degs) N h
    have hψ : ∀ k ≤ T, ∀ m : (freeA1Sum degs).carrier k, ψ.toFun k m = 0 := fun k hk m => by
      rw [freeA1Sum_decomp degs k m, map_sum]
      refine Finset.sum_eq_zero fun i _ => by
        rw [map_sum]; refine Finset.sum_eq_zero fun b _ => ?_
        rw [map_smul, ψ.map_castDeg, ψ.map_basis,
          show ψ.toFun (degs.get i) (freeA1SumGen degs i) = 0 from hh i (by have := b.2; omega),
          map_zero, map_zero, smul_zero]
    apply LinearMap.ext; intro x
    let x0 : InduceCarrier (freeA1Sum degs) t := x
    let term : Fin (t + 1) → (freeASum degs).carrier t :=
      fun r => induceSingleVec (freeA1Sum degs) r.1 (Nat.le_of_lt_succ r.2) (x0 r)
    have hx : x = ∑ r : Fin (t + 1), term r := induceCarrier_decomp (freeA1Sum degs) x0
    rw [hx, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    dsimp only [term]
    induction x0 r using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact map_zero (h.toFun t)
    | add _ _ ih1 ih2 =>
      rw [map_add (induceSingleVec (freeA1Sum degs) r.1 (Nat.le_of_lt_succ r.2))]
      exact (map_add (h.toFun t) _ _).trans (by rw [ih1, ih2, add_zero])
    | tmul v m =>
      let u0 : (freeASum degs).carrier (t - r.1) := (induceUnit (freeA1Sum degs)).toFun (t - r.1) m
      rw [induceSingleVec_eq_castDeg_actA, h.map_castDeg]
      change N.castDeg (Nat.sub_add_cancel (Nat.le_of_lt_succ r.2))
        (h.toFun (t - r.1 + r.1) ((freeASum degs).actA r.1 (t - r.1) v.1 u0)) = 0
      rw [h.map_actA]
      have hm0 : h.toFun (t - r.1) u0 = 0 := hψ (t - r.1) (by omega) m
      rw [hm0, map_zero, map_zero]
  intro t ht
  have hdiff := hzero (f - g) (fun i hi => by
    change f.toFun _ _ - g.toFun _ _ = 0; rw [hgen i hi, sub_self]) t ht
  apply LinearMap.ext; intro x; exact sub_eq_zero.mp (LinearMap.congr_fun hdiff x)

/-- Bounded-degree lifting along `p : Q → K` on generators of degree `≤ T`. -/
lemma liftFreeASum_le {degs : List ℕ} {Q K : GradedAModule} {T : ℕ}
    (g : AHom (freeASum degs) K) (p : AHom Q K)
    (hlift : ∀ i : Fin degs.length, degs.get i ≤ T →
      ∃ y : Q.carrier (degs.get i), p.toFun (degs.get i) y = g.toFun (degs.get i) (freeASumGen degs i)) :
    ∃ f : AHom (freeASum degs) Q, ∀ t ≤ T, (p.comp f).toFun t = g.toFun t := by
  classical
  let img : ∀ i : Fin degs.length, Q.carrier (degs.get i) :=
    fun i => if h : degs.get i ≤ T then (hlift i h).choose else 0
  refine ⟨(freeASumHomEquiv degs Q).symm img, freeASum_eq_on_le fun i hi => ?_⟩
  change p.toFun (degs.get i) (((freeASumHomEquiv degs Q).symm img).toFun (degs.get i) (freeASumGen degs i)) = _
  rw [freeASumHomEquiv_symm_gen]; simp only [img, dif_pos hi]; exact (hlift i hi).choose_spec

/-! ### Part 3: Unified Comparison Theorem Engine -/

/-- Resolution with stagewise projective lifting in range `(inS, inT)`. -/
structure GenFreeARes (M : GradedAModule) (inS inT : ℕ → Prop) where
  obj : ℕ → GradedAModule
  d0 : AHom (obj 0) M
  d : ∀ s : ℕ, AHom (obj (s + 1)) (obj s)
  d0_surj : ∀ t, inT t → Function.Surjective (d0.toFun t)
  exact_zero : inS 0 → ∀ t, inT t → LinearMap.range ((d 0).toFun t) = LinearMap.ker (d0.toFun t)
  exact_succ : ∀ s, inS (s + 1) → ∀ t, inT t → LinearMap.range ((d (s + 1)).toFun t) = LinearMap.ker ((d s).toFun t)
  lift : ∀ s (Q K : GradedAModule) (g : AHom (obj s) K) (p : AHom Q K),
    (∀ t, inT t → ∀ x : (obj s).carrier t, g.toFun t x ∈ LinearMap.range (p.toFun t)) →
    ∃ f : AHom (obj s) Q, ∀ t, inT t → (p.comp f).toFun t = g.toFun t

/-- Chain map between `GenFreeARes` resolutions lifting `id_M` in range `(inS, inT)`. -/
structure GenChainMap {M : GradedAModule} {inS inT : ℕ → Prop} (P Q : GenFreeARes M inS inT) where
  f : ∀ s : ℕ, AHom (P.obj s) (Q.obj s)
  comm_d0 : ∀ t, inT t → (Q.d0.comp (f 0)).toFun t = P.d0.toFun t
  comm_d : ∀ s, inS s → ∀ t, inT t → ((Q.d s).comp (f (s + 1))).toFun t = ((f s).comp (P.d s)).toFun t

/-- Chain homotopy between `GenChainMap`s in range `(inS, inT)`. -/
structure GenChainHomotopy {M : GradedAModule} {inS inT : ℕ → Prop}
    {P Q : GenFreeARes M inS inT} (f g : GenChainMap P Q) where
  h : ∀ s : ℕ, AHom (P.obj s) (Q.obj (s + 1))
  htpy_zero : inS 0 → ∀ t, inT t → ((Q.d 0).comp (h 0)).toFun t = (f.f 0 - g.f 0).toFun t
  htpy_succ : ∀ s, inS (s + 1) → ∀ t, inT t →
    ((Q.d (s + 1)).comp (h (s + 1)) + (h s).comp (P.d s)).toFun t = (f.f (s + 1) - g.f (s + 1)).toFun t

private structure PartialMap {M : GradedAModule} {inS inT : ℕ → Prop}
    (P Q : GenFreeARes M inS inT) (n : ℕ) where
  f : ∀ k ≤ n, AHom (P.obj k) (Q.obj k)
  comm0 : ∀ t, inT t → (Q.d0.comp (f 0 (Nat.zero_le n))).toFun t = P.d0.toFun t
  comm : ∀ (k : ℕ) (hk : k + 1 ≤ n), inS k → ∀ t, inT t →
    ((Q.d k).comp (f (k + 1) hk)).toFun t = ((f k (Nat.le_of_succ_le hk)).comp (P.d k)).toFun t

private noncomputable def stepPartialMap {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) (P Q : GenFreeARes M inS inT) (n : ℕ)
    (prev : PartialMap P Q n) : PartialMap P Q (n + 1) :=
  let hnext : ∃ fn1 : AHom (P.obj (n + 1)) (Q.obj (n + 1)),
      inS n → ∀ t, inT t → ((Q.d n).comp fn1).toFun t = ((prev.f n le_rfl).comp (P.d n)).toFun t := by
    classical
    by_cases hn : inS n
    · suffices ∃ fn1, ∀ t, inT t → ((Q.d n).comp fn1).toFun t = ((prev.f n le_rfl).comp (P.d n)).toFun t from
        ⟨this.choose, fun _ => this.choose_spec⟩
      refine P.lift (n + 1) (Q.obj (n + 1)) (Q.obj n) ((prev.f n le_rfl).comp (P.d n)) (Q.d n) fun t ht x => ?_
      cases n with
      | zero =>
        rw [Q.exact_zero hn t ht, LinearMap.mem_ker]
        exact (LinearMap.congr_fun (prev.comm0 t ht) ((P.d 0).toFun t x)).trans
          (LinearMap.mem_ker.mp ((P.exact_zero hn t ht) ▸ ⟨x, rfl⟩))
      | succ n' =>
        rw [Q.exact_succ n' hn t ht, LinearMap.mem_ker]
        have hp0 : (P.d n').toFun t ((P.d (n' + 1)).toFun t x) = 0 :=
          LinearMap.mem_ker.mp ((P.exact_succ n' hn t ht) ▸ ⟨x, rfl⟩)
        exact (LinearMap.congr_fun (prev.comm n' le_rfl (hS n' hn) t ht) ((P.d (n' + 1)).toFun t x)).trans
          (by change (prev.f n' (Nat.le_succ n')).toFun t _ = 0; rw [hp0, map_zero])
    · exact ⟨0, fun h => absurd h hn⟩
  { f := fun k hk => if h : k ≤ n then prev.f k h else (show k = n + 1 by omega) ▸ hnext.choose
    comm0 := by simpa using prev.comm0
    comm := fun k hk hkn t ht => by
      by_cases hle : k + 1 ≤ n
      · simp only [dif_pos hle, dif_pos (Nat.le_of_succ_le hle)]; exact prev.comm k hle hkn t ht
      · have hkeq : k = n := by omega
        subst hkeq; simp only [dif_neg (Nat.not_succ_le_self k), dif_pos le_rfl]
        exact hnext.choose_spec hkn t ht }

private noncomputable def buildPartialMap {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) (P Q : GenFreeARes M inS inT) : ∀ n : ℕ, PartialMap P Q n
  | 0 =>
    let h0 : ∃ f0, ∀ t, inT t → (Q.d0.comp f0).toFun t = P.d0.toFun t :=
      P.lift 0 (Q.obj 0) M P.d0 Q.d0 fun t ht x => Q.d0_surj t ht (P.d0.toFun t x)
    { f := fun k hk => by cases Nat.eq_zero_of_le_zero hk; exact h0.choose
      comm0 := h0.choose_spec
      comm := fun _ hk => absurd hk (Nat.not_succ_le_zero _) }
  | n + 1 => stepPartialMap hS P Q n (buildPartialMap hS P Q n)

private lemma buildPartialMap_agree {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) (P Q : GenFreeARes M inS inT) :
    ∀ (n k : ℕ) (hk : k ≤ n), (buildPartialMap hS P Q n).f k hk = (buildPartialMap hS P Q k).f k le_rfl
  | 0, k, hk => by cases Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k ≤ n
    · simp only [buildPartialMap, stepPartialMap, dif_pos hkn]; exact buildPartialMap_agree hS P Q n k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq; rfl

theorem exists_genChainMap {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) (P Q : GenFreeARes M inS inT) : Nonempty (GenChainMap P Q) := by
  refine ⟨⟨fun s => (buildPartialMap hS P Q s).f s le_rfl,
    (buildPartialMap hS P Q 0).comm0, fun s hs t ht => ?_⟩⟩
  have hstep := (buildPartialMap hS P Q (s + 1)).comm s le_rfl hs t ht
  rwa [buildPartialMap_agree hS P Q (s + 1) s (Nat.le_succ s)] at hstep

private structure PartialHtpy {M : GradedAModule} {inS inT : ℕ → Prop}
    {P Q : GenFreeARes M inS inT} (f g : GenChainMap P Q) (n : ℕ) where
  h : ∀ k ≤ n, AHom (P.obj k) (Q.obj (k + 1))
  htpy0 : inS 0 → ∀ t, inT t → ((Q.d 0).comp (h 0 (Nat.zero_le n))).toFun t = (f.f 0 - g.f 0).toFun t
  htpy : ∀ (k : ℕ) (hk : k + 1 ≤ n), inS (k + 1) → ∀ t, inT t →
    ((Q.d (k + 1)).comp (h (k + 1) hk) + (h k (Nat.le_of_succ_le hk)).comp (P.d k)).toFun t =
      (f.f (k + 1) - g.f (k + 1)).toFun t

private noncomputable def stepPartialHtpy {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) {P Q : GenFreeARes M inS inT} (f g : GenChainMap P Q)
    (n : ℕ) (prev : PartialHtpy f g n) : PartialHtpy f g (n + 1) :=
  let rhs := f.f (n + 1) - g.f (n + 1) - (prev.h n le_rfl).comp (P.d n)
  let hnext : ∃ hn1 : AHom (P.obj (n + 1)) (Q.obj (n + 2)),
      inS (n + 1) → ∀ t, inT t → ((Q.d (n + 1)).comp hn1).toFun t = rhs.toFun t := by
    classical
    by_cases hn : inS (n + 1)
    · suffices ∃ hn1, ∀ t, inT t → ((Q.d (n + 1)).comp hn1).toFun t = rhs.toFun t from
        ⟨this.choose, fun _ => this.choose_spec⟩
      refine P.lift (n + 1) (Q.obj (n + 2)) (Q.obj (n + 1)) rhs (Q.d (n + 1)) fun t ht x => ?_
      rw [Q.exact_succ n hn t ht, LinearMap.mem_ker]
      change (Q.d n).toFun t ((f.f (n + 1)).toFun t x - (g.f (n + 1)).toFun t x -
        (prev.h n le_rfl).toFun t ((P.d n).toFun t x)) = 0
      rw [map_sub, map_sub]
      have hf : (Q.d n).toFun t ((f.f (n + 1)).toFun t x) = (f.f n).toFun t ((P.d n).toFun t x) :=
        LinearMap.congr_fun (f.comm_d n (hS n hn) t ht) x
      have hg : (Q.d n).toFun t ((g.f (n + 1)).toFun t x) = (g.f n).toFun t ((P.d n).toFun t x) :=
        LinearMap.congr_fun (g.comm_d n (hS n hn) t ht) x
      rw [hf, hg]
      cases n with
      | zero =>
        have hh : (Q.d 0).toFun t ((prev.h 0 le_rfl).toFun t ((P.d 0).toFun t x)) =
            (f.f 0).toFun t ((P.d 0).toFun t x) - (g.f 0).toFun t ((P.d 0).toFun t x) :=
          LinearMap.congr_fun (prev.htpy0 (hS 0 hn) t ht) ((P.d 0).toFun t x)
        rw [hh, sub_self]
      | succ n' =>
        have hh : (Q.d (n' + 1)).toFun t ((prev.h (n' + 1) le_rfl).toFun t ((P.d (n' + 1)).toFun t x)) +
            (prev.h n' (Nat.le_succ n')).toFun t ((P.d n').toFun t ((P.d (n' + 1)).toFun t x)) =
            (f.f (n' + 1)).toFun t ((P.d (n' + 1)).toFun t x) - (g.f (n' + 1)).toFun t ((P.d (n' + 1)).toFun t x) :=
          LinearMap.congr_fun (prev.htpy n' le_rfl (hS (n' + 1) hn) t ht) ((P.d (n' + 1)).toFun t x)
        have hp0 : (P.d n').toFun t ((P.d (n' + 1)).toFun t x) = 0 :=
          LinearMap.mem_ker.mp ((P.exact_succ n' (hS (n' + 1) hn) t ht) ▸ ⟨x, rfl⟩)
        rw [hp0, map_zero, add_zero] at hh; rw [hh, sub_self]
    · exact ⟨0, fun h => absurd h hn⟩
  { h := fun k hk => if h : k ≤ n then prev.h k h else (show k = n + 1 by omega) ▸ hnext.choose
    htpy0 := by simpa using prev.htpy0
    htpy := fun k hk hkn t ht => by
      by_cases hle : k + 1 ≤ n
      · simp only [dif_pos hle, dif_pos (Nat.le_of_succ_le hle)]; exact prev.htpy k hle hkn t ht
      · have hkeq : k = n := by omega
        subst hkeq; simp only [dif_neg (Nat.not_succ_le_self k), dif_pos le_rfl]
        apply LinearMap.ext; intro y
        have heq : ((Q.d (k + 1)).comp hnext.choose).toFun t y =
            (f.f (k + 1) - g.f (k + 1)).toFun t y - ((prev.h k le_rfl).comp (P.d k)).toFun t y :=
          LinearMap.congr_fun (hnext.choose_spec hkn t ht) y
        change ((Q.d (k + 1)).comp hnext.choose).toFun t y + ((prev.h k le_rfl).comp (P.d k)).toFun t y = _
        rw [heq, sub_add_cancel] }

private noncomputable def buildPartialHtpy {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) {P Q : GenFreeARes M inS inT} (f g : GenChainMap P Q) :
    ∀ n : ℕ, PartialHtpy f g n
  | 0 =>
    let h0 : ∃ h0 : AHom (P.obj 0) (Q.obj 1),
        inS 0 → ∀ t, inT t → ((Q.d 0).comp h0).toFun t = (f.f 0 - g.f 0).toFun t := by
      classical
      by_cases h0S : inS 0
      · suffices ∃ h0, ∀ t, inT t → ((Q.d 0).comp h0).toFun t = (f.f 0 - g.f 0).toFun t from
          ⟨this.choose, fun _ => this.choose_spec⟩
        refine P.lift 0 (Q.obj 1) (Q.obj 0) (f.f 0 - g.f 0) (Q.d 0) fun t ht x => ?_
        rw [Q.exact_zero h0S t ht, LinearMap.mem_ker]
        change Q.d0.toFun t ((f.f 0).toFun t x - (g.f 0).toFun t x) = 0
        rw [map_sub, show Q.d0.toFun t ((f.f 0).toFun t x) = P.d0.toFun t x from LinearMap.congr_fun (f.comm_d0 t ht) x,
          show Q.d0.toFun t ((g.f 0).toFun t x) = P.d0.toFun t x from LinearMap.congr_fun (g.comm_d0 t ht) x, sub_self]
      · exact ⟨0, fun h => absurd h h0S⟩
    { h := fun k hk => by cases Nat.eq_zero_of_le_zero hk; exact h0.choose
      htpy0 := h0.choose_spec
      htpy := fun _ hk => absurd hk (Nat.not_succ_le_zero _) }
  | n + 1 => stepPartialHtpy hS f g n (buildPartialHtpy hS f g n)

private lemma buildPartialHtpy_agree {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) {P Q : GenFreeARes M inS inT} (f g : GenChainMap P Q) :
    ∀ (n k : ℕ) (hk : k ≤ n), (buildPartialHtpy hS f g n).h k hk = (buildPartialHtpy hS f g k).h k le_rfl
  | 0, k, hk => by cases Nat.eq_zero_of_le_zero hk; rfl
  | n + 1, k, hk => by
    by_cases hkn : k ≤ n
    · simp only [buildPartialHtpy, stepPartialHtpy, dif_pos hkn]; exact buildPartialHtpy_agree hS f g n k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq; rfl

theorem exists_genChainHomotopy {M : GradedAModule} {inS inT : ℕ → Prop}
    (hS : ∀ s, inS (s + 1) → inS s) {P Q : GenFreeARes M inS inT} (f g : GenChainMap P Q) :
    Nonempty (GenChainHomotopy f g) := by
  refine ⟨⟨fun s => (buildPartialHtpy hS f g s).h s le_rfl,
    (buildPartialHtpy hS f g 0).htpy0, fun s hs t ht => ?_⟩⟩
  have hstep := (buildPartialHtpy hS f g (s + 1)).htpy s le_rfl hs t ht
  rwa [buildPartialHtpy_agree hS f g (s + 1) s (Nat.le_succ s)] at hstep

/-! ### Part 4: Specializations to `FreeAResolution` and `GlobalFreeAResolution` -/

noncomputable def FreeAResolution.toGen {M : GradedAModule} {S T : ℕ} (P : FreeAResolution M S T) :
    GenFreeARes M (· < S) (· ≤ T) where
  obj s := freeASum (P.gens s)
  d0 := P.d0
  d := P.d
  d0_surj := P.d0_surj
  exact_zero := P.exact_zero
  exact_succ := P.exact_succ
  lift s _ _ g p h := liftFreeASum_le g p fun i hi => h _ hi (freeASumGen (P.gens s) i)

noncomputable def GlobalFreeAResolution.toGen {M : GradedAModule} (P : GlobalFreeAResolution M) :
    GenFreeARes M (fun _ => True) (fun _ => True) where
  obj s := freeAFType (P.gens s)
  d0 := P.d0
  d := P.d
  d0_surj t _ := P.d0_surj t
  exact_zero _ t _ := P.exact_zero t
  exact_succ s _ t _ := P.exact_succ s t
  lift s _ _ g p h :=
    let ⟨f, hf⟩ := liftFreeAFType g p fun d i => h d trivial (freeAFTypeGen (P.gens s) d i)
    ⟨f, fun t _ => congrArg (fun φ : AHom _ _ => φ.toFun t) hf⟩

/-- Chain map between `FreeAResolution M S T` resolutions lifting `id_M` in `s < S, t ≤ T`. -/
abbrev AChainMap {M : GradedAModule} {S T : ℕ} (P Q : FreeAResolution M S T) :=
  GenChainMap P.toGen Q.toGen

/-- Chain homotopy between `AChainMap`s in `s < S, t ≤ T`. -/
abbrev AChainHomotopy {M : GradedAModule} {S T : ℕ} {P Q : FreeAResolution M S T}
    (f g : AChainMap P Q) := GenChainHomotopy f g

/-- **Comparison Theorem (Existence)** for truncated `FreeAResolution M S T`. -/
theorem exists_chainMap_lift {M : GradedAModule} {S T : ℕ}
    (P Q : FreeAResolution M S T) : Nonempty (AChainMap P Q) :=
  exists_genChainMap (inS := (· < S)) (inT := (· ≤ T)) (fun _ h => Nat.lt_of_succ_lt h) P.toGen Q.toGen

/-- **Comparison Theorem (Homotopy Uniqueness)** for truncated `FreeAResolution M S T`. -/
theorem exists_chainHomotopy {M : GradedAModule} {S T : ℕ}
    {P Q : FreeAResolution M S T} (f g : AChainMap P Q) : Nonempty (AChainHomotopy f g) :=
  exists_genChainHomotopy (inS := (· < S)) (inT := (· ≤ T)) (fun _ h => Nat.lt_of_succ_lt h) f g

end SymmetryPhysics.Topology.GeometricBordism
