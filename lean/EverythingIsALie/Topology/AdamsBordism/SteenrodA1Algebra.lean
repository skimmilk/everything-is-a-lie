/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.SteenrodA1Modules
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Free `𝒜(1)`-Module Direct Sums, Margolis Homology, and Minimal Free Resolutions

Builds on `SteenrodA1AlgebraBase` and `SteenrodA1Modules` (all in the single namespace
`EverythingIsALie.Topology.SteenrodA1Algebra`):

1. **Finite Free Direct Sums & Universal Property:**
   `freeA1Sum`, generators `freeA1SumGen`, basis decomposition `freeA1Sum_decomp`, and
   `freeA1SumHomEquiv`.
2. **Margolis Homology (`Q₀` and `Q₁`):**
   `margolisQ0`, `margolisQ1`, `Q₀² = 0`, `Q₁² = 0`, homology quotients, and acyclicity of
   `freeA1Gen d` for both `Q₀` and `Q₁`.
3. **Minimal Free Resolutions and `Ext` Dimension Lemma:**
   Augmentation ideal `inAugIdeal`, `IsMinimalDiff`, pullback vanishing
   `homPullback_eq_zero_of_isMinimalDiff`, `finrank_hom_freeA1Sum_suspend_trivial`,
   `ExactA1Step`, `MinimalA1Resolution`, and `MinimalA1Resolution.ext_finrank` proving
   `dim_{𝔽₂} Ext^{s,t}_{𝒜(1)}(M, 𝔽₂) = (gens s).count t`.
-/

namespace EverythingIsALie.Topology.SteenrodA1Algebra

open scoped BigOperators

/-- Finite direct sum of free `𝒜(1)`-modules generated in degrees `degs`. -/
def freeA1Sum (degs : List ℕ) : GradedA1Module where
  carrier t := ∀ i : Fin degs.length, (freeA1Gen (degs.get i)).carrier t
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t :=
    { toFun := fun v i => (freeA1Gen (degs.get i)).actSq1 t (v i)
      map_add' := fun _ _ => funext fun i => map_add _ _ _
      map_smul' := fun _ _ => funext fun i => by simp [map_smul] }
  actSq2 t :=
    { toFun := fun v i => (freeA1Gen (degs.get i)).actSq2 t (v i)
      map_add' := fun _ _ => funext fun i => map_add _ _ _
      map_smul' := fun _ _ => funext fun i => by simp [map_smul] }
  sq1_sq1 t v := funext fun i => (freeA1Gen (degs.get i)).sq1_sq1 t (v i)
  sq2_sq2 t v := funext fun i => (freeA1Gen (degs.get i)).sq2_sq2 t (v i)

lemma freeA1Sum_actBasis (degs : List ℕ) :
    ∀ (b : Fin 8) (t : ℕ) (v : (freeA1Sum degs).carrier t) (i : Fin degs.length),
      (freeA1Sum degs).actBasis b t v i = (freeA1Gen (degs.get i)).actBasis b t (v i)
  | 0, _, _, _ | 1, _, _, _ | 2, _, _, _ | 3, _, _, _
  | 4, _, _, _ | 5, _, _, _ | 6, _, _, _ | 7, _, _, _ => rfl

/-- The `i`-th free generator of `freeA1Sum degs` in degree `degs.get i`. -/
def freeA1SumGen (degs : List ℕ) (i : Fin degs.length) :
    (freeA1Sum degs).carrier (degs.get i) :=
  fun j b => if j = i ∧ b.1 = 0 then 1 else 0

lemma freeA1Sum_decomp (degs : List ℕ) (t : ℕ) (v : (freeA1Sum degs).carrier t) :
    v = ∑ i : Fin degs.length, ∑ b : { b : Fin 8 // degs.get i + basisDeg b = t },
      v i b • (freeA1Sum degs).castDeg b.2
        ((freeA1Sum degs).actBasis b.1 (degs.get i) (freeA1SumGen degs i)) := by
  funext j b'
  have hsum : ∀ (s : Finset (Fin degs.length)) (F : Fin degs.length → (freeA1Sum degs).carrier t),
      (∑ i ∈ s, F i) j b' = ∑ i ∈ s, F i j b' := by
    intro s F
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (F a j b' + ·) ih
  have hsum2 : ∀ (i : Fin degs.length) (s : Finset { b : Fin 8 // degs.get i + basisDeg b = t })
      (G : { b : Fin 8 // degs.get i + basisDeg b = t } → (freeA1Sum degs).carrier t),
      (∑ b ∈ s, G b) j b' = ∑ b ∈ s, G b j b' := by
    intro i s G
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (G a j b' + ·) ih
  rw [hsum]
  simp_rw [hsum2]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single b']
    · rcases b' with ⟨b', hb'⟩
      have hval : ((freeA1Sum degs).castDeg hb'
          ((freeA1Sum degs).actBasis b' (degs.get j) (freeA1SumGen degs j))) j ⟨b', hb'⟩ = 1 := by
        subst hb'
        rw [GradedA1Module.castDeg_refl, freeA1Sum_actBasis, freeA1Gen_actBasis]
        simp only [freeA1ActFun, freeA1SumGen]
        rw [Finset.sum_eq_single ⟨0, by simp [basisDeg]⟩]
        · simp [basisMul_zero_right]
        · intro x _ hx; simp [show x.1 ≠ 0 from fun h => hx (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      change v j ⟨b', hb'⟩ = v j ⟨b', hb'⟩ * _
      rw [hval, mul_one]
    · intro b _ hb
      rcases b with ⟨b, hbdeg⟩
      have hzero : ((freeA1Sum degs).castDeg hbdeg
          ((freeA1Sum degs).actBasis b (degs.get j) (freeA1SumGen degs j))) j b' = 0 := by
        subst hbdeg
        rw [GradedA1Module.castDeg_refl, freeA1Sum_actBasis, freeA1Gen_actBasis]
        simp only [freeA1ActFun, freeA1SumGen]
        rw [Finset.sum_eq_single ⟨0, by simp [basisDeg]⟩]
        · simp [basisMul_zero_right, show b ≠ b'.1 from fun h => hb (Subtype.ext h)]
        · intro x _ hx; simp [show x.1 ≠ 0 from fun h => hx (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      change v j ⟨b, hbdeg⟩ * _ = 0
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b') h
  · intro i _ hi
    refine Finset.sum_eq_zero fun b _ => ?_
    rcases b with ⟨b, hbdeg⟩
    have hzero : ((freeA1Sum degs).castDeg hbdeg
        ((freeA1Sum degs).actBasis b (degs.get i) (freeA1SumGen degs i))) j b' = 0 := by
      subst hbdeg
      rw [GradedA1Module.castDeg_refl, freeA1Sum_actBasis, freeA1Gen_actBasis]
      exact Finset.sum_eq_zero fun x _ => by simp [freeA1SumGen, Ne.symm hi]
    change v i ⟨b, hbdeg⟩ * _ = 0
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma freeA1Sum_inv_comm (degs : List ℕ) (M : GradedA1Module)
    (imgs : ∀ i : Fin degs.length, M.carrier (degs.get i)) (g : Fin 8)
    (t : ℕ) (v : (freeA1Sum degs).carrier t) :
    (∑ i : Fin degs.length, ∑ b' : { b : Fin 8 // degs.get i + basisDeg b = t + basisDeg g },
      freeA1Act (degs.get i) g t (v i) b' • M.castDeg b'.2 (M.actBasis b'.1 (degs.get i) (imgs i))) =
    M.actBasis g t (∑ i : Fin degs.length, ∑ b : { b : Fin 8 // degs.get i + basisDeg b = t },
      v i b • M.castDeg b.2 (M.actBasis b.1 (degs.get i) (imgs i))) := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hstep : ∀ b' : { b : Fin 8 // degs.get i + basisDeg b = t + basisDeg g },
      freeA1Act (degs.get i) g t (v i) b' •
        M.castDeg b'.2 (M.actBasis b'.1 (degs.get i) (imgs i)) =
      ∑ b : { b : Fin 8 // degs.get i + basisDeg b = t },
        (if basisMul g b.1 = some b'.1 then v i b else 0) •
          M.castDeg b'.2 (M.actBasis b'.1 (degs.get i) (imgs i)) := by
    intro b'; rw [← Finset.sum_smul]; rfl
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases b with ⟨b, hb⟩
  cases hmul : basisMul g b with
  | none =>
    simp only [reduceCtorEq, ↓reduceIte, zero_smul, Finset.sum_const_zero]
    subst hb
    rw [GradedA1Module.castDeg_refl, map_smul, M.actBasis_comp_none g b hmul (degs.get i) (imgs i),
      smul_zero]
  | some k =>
    have hk : degs.get i + basisDeg k = t + basisDeg g := by
      have := basisMul_deg g b k hmul; omega
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp only [↓reduceIte, map_smul]
      congr 1
      subst hb
      rw [GradedA1Module.castDeg_refl, ← M.actBasis_comp_some g b k hmul (degs.get i) (imgs i),
        GradedA1Module.castDeg_trans, GradedA1Module.castDeg_refl]
    · intro b' _ hb'
      rw [if_neg (by simp [show k ≠ b'.1 from fun h => hb' (Subtype.ext h.symm)]), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Universal property of `freeA1Sum degs`: `A1Hom (freeA1Sum degs) M` is linearly equivalent
to choosing an image in `M.carrier (degs.get i)` for each generator `i`. -/
def freeA1SumHomEquiv (degs : List ℕ) (M : GradedA1Module) :
    A1Hom (freeA1Sum degs) M ≃ₗ[ZMod 2] (∀ i : Fin degs.length, M.carrier (degs.get i)) where
  toFun f i := f.toFun (degs.get i) (freeA1SumGen degs i)
  invFun imgs :=
    { toFun := fun t =>
        { toFun := fun v =>
            ∑ i : Fin degs.length, ∑ b : { b : Fin 8 // degs.get i + basisDeg b = t },
              v i b • M.castDeg b.2 (M.actBasis b.1 (degs.get i) (imgs i))
          map_add' := fun u v => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            change (u i b + v i b) • _ = _
            exact add_smul _ _ _
          map_smul' := fun c v => by
            simp only [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
            change (c * v i b) • _ = _
            exact mul_smul _ _ _ }
      map_sq1 := fun t v => freeA1Sum_inv_comm degs M imgs 1 t v
      map_sq2 := fun t v => freeA1Sum_inv_comm degs M imgs 2 t v }
  left_inv f := by
    ext t v
    conv_rhs => rw [freeA1Sum_decomp degs t v]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, A1Hom.map_castDeg,
      A1Hom.map_basis]
  right_inv imgs := by
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, freeA1SumGen]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single ⟨0, by simp [basisDeg]⟩]
      · simp only [↓reduceIte, one_smul, and_self]; rfl
      · intro b _ hb; simp [show b.1 ≠ 0 from fun h => hb (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj; exact Finset.sum_eq_zero fun _ _ => by simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-! ### Part 3: Margolis Homology (`Q₀` and `Q₁`) and Acyclicity of Free Modules -/

/-- Margolis differential `Q₀ = Sq¹` of degree `+1`. -/
def margolisQ0 (M : GradedA1Module) (t : ℕ) : M.carrier t →ₗ[ZMod 2] M.carrier (t + 1) :=
  M.actSq1 t

/-- Margolis differential `Q₁ = Sq¹ Sq² + Sq² Sq¹` of degree `+3`. -/
def margolisQ1 (M : GradedA1Module) (t : ℕ) : M.carrier t →ₗ[ZMod 2] M.carrier (t + 3) :=
  (M.actSq1 (t + 2)).comp (M.actSq2 t) + (M.actSq2 (t + 1)).comp (M.actSq1 t)

theorem margolisQ0_sq (M : GradedA1Module) (t : ℕ) (x : M.carrier t) :
    margolisQ0 M (t + 1) (margolisQ0 M t x) = 0 :=
  M.sq1_sq1 t x

theorem margolisQ1_sq (M : GradedA1Module) (t : ℕ) (x : M.carrier t) :
    margolisQ1 M (t + 3) (margolisQ1 M t x) = 0 := by
  simp only [margolisQ1, LinearMap.add_apply, map_add, LinearMap.comp_apply]
  rw [M.actSq2_actSq2_actSq1, M.sq1_sq1, map_zero, map_zero, add_zero, zero_add, M.top_rel t x]
  exact zmod2_add_self _

/-- `Q₀`-boundaries in degree `t`. -/
def margolisQ0Bdry (M : GradedA1Module) : ∀ t, Submodule (ZMod 2) (M.carrier t)
  | 0 => ⊥
  | t + 1 => LinearMap.range (margolisQ0 M t)

/-- `Q₁`-boundaries in degree `t`. -/
def margolisQ1Bdry (M : GradedA1Module) : ∀ t, Submodule (ZMod 2) (M.carrier t)
  | 0 | 1 | 2 => ⊥
  | t + 3 => LinearMap.range (margolisQ1 M t)

lemma margolisQ0Bdry_le_ker (M : GradedA1Module) (t : ℕ) :
    margolisQ0Bdry M t ≤ LinearMap.ker (margolisQ0 M t) := by
  cases t with
  | zero => exact bot_le
  | succ t' => rintro _ ⟨x, rfl⟩; exact margolisQ0_sq M t' x

lemma margolisQ1Bdry_le_ker (M : GradedA1Module) (t : ℕ) :
    margolisQ1Bdry M t ≤ LinearMap.ker (margolisQ1 M t) := by
  match t with
  | 0 | 1 | 2 => exact bot_le
  | t' + 3 => rintro _ ⟨x, rfl⟩; exact margolisQ1_sq M t' x

/-- Margolis `Q₀`-homology `H_t(M; Q₀) = ker(Q₀) / im(Q₀)`. -/
abbrev margolisQ0Homology (M : GradedA1Module) (t : ℕ) :=
  LinearMap.ker (margolisQ0 M t) ⧸
    (margolisQ0Bdry M t).comap (LinearMap.ker (margolisQ0 M t)).subtype

/-- Margolis `Q₁`-homology `H_t(M; Q₁) = ker(Q₁) / im(Q₁)`. -/
abbrev margolisQ1Homology (M : GradedA1Module) (t : ℕ) :=
  LinearMap.ker (margolisQ1 M t) ⧸
    (margolisQ1Bdry M t).comap (LinearMap.ker (margolisQ1 M t)).subtype

private lemma freeA1ActFun_eval_unique (d : ℕ) (i : Fin 8) (t : ℕ)
    (f : FreeA1Carrier d t) (k k' : Fin 8)
    (hk : d + basisDeg k = t) (hk' : d + basisDeg k' = t + basisDeg i)
    (huniq : ∀ x : Fin 8, basisMul i x = some k' ↔ x = k) :
    freeA1ActFun d i t f ⟨k', hk'⟩ = f ⟨k, hk⟩ := by
  simp only [freeA1ActFun]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp [(huniq k).mpr rfl]
  · intro x _ hx; simp [huniq, show x.1 ≠ k from fun h => hx (Subtype.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma freeA1ActFun_eval_zero (d : ℕ) (i : Fin 8) (t : ℕ)
    (f : FreeA1Carrier d t) (k' : Fin 8) (hk' : d + basisDeg k' = t + basisDeg i)
    (hnone : ∀ x : Fin 8, basisMul i x ≠ some k') :
    freeA1ActFun d i t f ⟨k', hk'⟩ = 0 :=
  Finset.sum_eq_zero fun x _ => by simp [hnone x.1]

private def q0Lift (d t' : ℕ) (x : FreeA1Carrier d (t' + 1)) : FreeA1Carrier d t' :=
  fun ⟨b, hb⟩ =>
    match b, hb with
    | 0, hb => x ⟨1, by rw [← hb]; rfl⟩
    | 2, hb => x ⟨3, by rw [← hb]; rfl⟩
    | 4, hb => x ⟨5, by rw [← hb]; rfl⟩
    | 6, hb => x ⟨7, by rw [← hb]; rfl⟩
    | _, _ => 0

/-- Acyclicity of `freeA1Gen d` with respect to `Q₀ = Sq¹`. -/
theorem freeA1Gen_margolisQ0_acyclic (d t : ℕ) :
    LinearMap.ker (margolisQ0 (freeA1Gen d) t) = margolisQ0Bdry (freeA1Gen d) t := by
  apply le_antisymm _ (margolisQ0Bdry_le_ker _ _)
  intro x hx
  have hq : ∀ b' : { b : Fin 8 // d + basisDeg b = t + basisDeg 1 }, freeA1ActFun d 1 t x b' = 0 :=
    fun b' => congrFun hx b'
  have hx0 : ∀ (b : Fin 8) (hb : d + basisDeg b = t),
      (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6) → x ⟨b, hb⟩ = 0 := by
    intro b hb hcase
    rcases hcase with rfl | rfl | rfl | rfl
    · have h1 := hq ⟨1, by rw [← hb]; rfl⟩
      rwa [freeA1ActFun_eval_unique d 1 t x 0 1 hb _ (by decide)] at h1
    · have h1 := hq ⟨3, by rw [← hb]; rfl⟩
      rwa [freeA1ActFun_eval_unique d 1 t x 2 3 hb _ (by decide)] at h1
    · have h1 := hq ⟨5, by rw [← hb]; rfl⟩
      rwa [freeA1ActFun_eval_unique d 1 t x 4 5 hb _ (by decide)] at h1
    · have h1 := hq ⟨7, by rw [← hb]; rfl⟩
      rwa [freeA1ActFun_eval_unique d 1 t x 6 7 hb _ (by decide)] at h1
  cases t with
  | zero =>
    rw [margolisQ0Bdry, Submodule.mem_bot]
    funext ⟨b, hb⟩
    match b with
    | 0 => exact hx0 0 hb (Or.inl rfl)
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [basisDeg] at hb
  | succ t' =>
    refine ⟨q0Lift d t' x, ?_⟩
    funext ⟨b', hb'⟩
    have hb1 : d + basisDeg b' = t' + basisDeg 1 := hb'
    change freeA1ActFun d 1 t' (q0Lift d t' x) ⟨b', hb1⟩ = x ⟨b', hb'⟩
    match b' with
    | 0 => rw [freeA1ActFun_eval_zero d 1 t' _ 0 hb1 (by decide), hx0 0 hb' (Or.inl rfl)]
    | 1 => rw [freeA1ActFun_eval_unique d 1 t' _ 0 1 (by simp only [basisDeg] at hb' ⊢; omega) hb1 (by decide)]; rfl
    | 2 => rw [freeA1ActFun_eval_zero d 1 t' _ 2 hb1 (by decide), hx0 2 hb' (Or.inr (Or.inl rfl))]
    | 3 => rw [freeA1ActFun_eval_unique d 1 t' _ 2 3 (by simp only [basisDeg] at hb' ⊢; omega) hb1 (by decide)]; rfl
    | 4 => rw [freeA1ActFun_eval_zero d 1 t' _ 4 hb1 (by decide), hx0 4 hb' (Or.inr (Or.inr (Or.inl rfl)))]
    | 5 => rw [freeA1ActFun_eval_unique d 1 t' _ 4 5 (by simp only [basisDeg] at hb' ⊢; omega) hb1 (by decide)]; rfl
    | 6 => rw [freeA1ActFun_eval_zero d 1 t' _ 6 hb1 (by decide), hx0 6 hb' (Or.inr (Or.inr (Or.inr rfl)))]
    | 7 => rw [freeA1ActFun_eval_unique d 1 t' _ 6 7 (by simp only [basisDeg] at hb' ⊢; omega) hb1 (by decide)]; rfl

private lemma freeA1Gen_margolisQ1_apply (d t : ℕ) (f : FreeA1Carrier d t)
    (b' : { b : Fin 8 // d + basisDeg b = t + 3 }) :
    margolisQ1 (freeA1Gen d) t f b' =
      freeA1ActFun d 3 t f ⟨b'.1, b'.2⟩ + freeA1ActFun d 4 t f ⟨b'.1, b'.2⟩ := by
  change (freeA1Gen d).actBasis 3 t f ⟨b'.1, b'.2⟩ + (freeA1Gen d).actBasis 4 t f ⟨b'.1, b'.2⟩ = _
  rw [freeA1Gen_actBasis d 3 t f, freeA1Gen_actBasis d 4 t f]

private def q1Lift (d t' : ℕ) (x : FreeA1Carrier d (t' + 3)) : FreeA1Carrier d t' :=
  fun ⟨b, hb⟩ =>
    match b, hb with
    | 0, hb => x ⟨3, by rw [← hb]; rfl⟩
    | 1, hb => x ⟨5, by rw [← hb]; rfl⟩
    | 2, hb => x ⟨6, by rw [← hb]; rfl⟩
    | 3, hb => x ⟨7, by rw [← hb]; rfl⟩
    | _, _ => 0

/-- Acyclicity of `freeA1Gen d` with respect to `Q₁ = Sq¹ Sq² + Sq² Sq¹`. -/
theorem freeA1Gen_margolisQ1_acyclic (d t : ℕ) :
    LinearMap.ker (margolisQ1 (freeA1Gen d) t) = margolisQ1Bdry (freeA1Gen d) t := by
  apply le_antisymm _ (margolisQ1Bdry_le_ker _ _)
  intro x hx
  have hq : ∀ (k : Fin 8) (hk3 : d + basisDeg k = t + basisDeg 3)
      (hk4 : d + basisDeg k = t + basisDeg 4),
      freeA1ActFun d 3 t x ⟨k, hk3⟩ + freeA1ActFun d 4 t x ⟨k, hk4⟩ = 0 := fun k hk3 _ => by
    rw [← freeA1Gen_margolisQ1_apply d t x ⟨k, hk3⟩]; exact congrFun hx ⟨k, hk3⟩
  have hx0 : ∀ (b : Fin 8) (hb : d + basisDeg b = t),
      (b = 0 ∨ b = 1 ∨ b = 2) → x ⟨b, hb⟩ = 0 := by
    intro b hb hcase
    rcases hcase with rfl | rfl | rfl
    · have h1 := hq 3 (by rw [← hb]; rfl) (by rw [← hb]; rfl)
      rw [freeA1ActFun_eval_unique d 3 t x 0 3 hb _ (by decide),
        freeA1ActFun_eval_zero d 4 t x 3 _ (by decide), add_zero] at h1; exact h1
    · have h1 := hq 5 (by rw [← hb]; rfl) (by rw [← hb]; rfl)
      rw [freeA1ActFun_eval_unique d 3 t x 1 5 hb _ (by decide),
        freeA1ActFun_eval_zero d 4 t x 5 _ (by decide), add_zero] at h1; exact h1
    · have h1 := hq 6 (by rw [← hb]; rfl) (by rw [← hb]; rfl)
      rw [freeA1ActFun_eval_zero d 3 t x 6 _ (by decide),
        freeA1ActFun_eval_unique d 4 t x 2 6 hb _ (by decide), zero_add] at h1; exact h1
  have hx34 : ∀ (h3 : d + basisDeg 3 = t) (h4 : d + basisDeg 4 = t),
      x ⟨3, h3⟩ = x ⟨4, h4⟩ := by
    intro h3 h4
    have h1 := hq 7 (by rw [← h3]; rfl) (by rw [← h4]; rfl)
    rw [freeA1ActFun_eval_unique d 3 t x 3 7 h3 _ (by decide),
      freeA1ActFun_eval_unique d 4 t x 4 7 h4 _ (by decide)] at h1
    have hadd : x ⟨3, h3⟩ + x ⟨4, h4⟩ + x ⟨4, h4⟩ = x ⟨4, h4⟩ := by rw [h1, zero_add]
    rw [add_assoc, zmod2_add_self, add_zero] at hadd; exact hadd
  match t with
  | 0 | 1 | 2 =>
    rw [margolisQ1Bdry, Submodule.mem_bot]
    funext ⟨b, hb⟩
    match b with
    | 0 => exact hx0 0 hb (Or.inl rfl)
    | 1 => exact hx0 1 hb (Or.inr (Or.inl rfl))
    | 2 => exact hx0 2 hb (Or.inr (Or.inr rfl))
    | 3 | 4 | 5 | 6 | 7 => simp [basisDeg] at hb; try omega
  | t' + 3 =>
    refine ⟨q1Lift d t' x, ?_⟩
    funext ⟨b', hb'⟩
    rw [freeA1Gen_margolisQ1_apply]
    match b' with
    | 0 => rw [freeA1ActFun_eval_zero d 3 t' _ 0 hb' (by decide),
        freeA1ActFun_eval_zero d 4 t' _ 0 hb' (by decide), add_zero, hx0 0 hb' (Or.inl rfl)]
    | 1 => rw [freeA1ActFun_eval_zero d 3 t' _ 1 hb' (by decide),
        freeA1ActFun_eval_zero d 4 t' _ 1 hb' (by decide), add_zero, hx0 1 hb' (Or.inr (Or.inl rfl))]
    | 2 => rw [freeA1ActFun_eval_zero d 3 t' _ 2 hb' (by decide),
        freeA1ActFun_eval_zero d 4 t' _ 2 hb' (by decide), add_zero, hx0 2 hb' (Or.inr (Or.inr rfl))]
    | 3 => rw [freeA1ActFun_eval_unique d 3 t' _ 0 3 (by simp only [basisDeg] at hb' ⊢; omega) hb' (by decide),
        freeA1ActFun_eval_zero d 4 t' _ 3 hb' (by decide), add_zero]; rfl
    | 4 => rw [freeA1ActFun_eval_zero d 3 t' _ 4 hb' (by decide),
        freeA1ActFun_eval_unique d 4 t' _ 0 4 (by simp only [basisDeg] at hb' ⊢; omega) hb' (by decide), zero_add]
           exact hx34 (by simp only [basisDeg] at hb' ⊢; omega) hb'
    | 5 => rw [freeA1ActFun_eval_unique d 3 t' _ 1 5 (by simp only [basisDeg] at hb' ⊢; omega) hb' (by decide),
        freeA1ActFun_eval_zero d 4 t' _ 5 hb' (by decide), add_zero]; rfl
    | 6 => rw [freeA1ActFun_eval_zero d 3 t' _ 6 hb' (by decide),
        freeA1ActFun_eval_unique d 4 t' _ 2 6 (by simp only [basisDeg] at hb' ⊢; omega) hb' (by decide), zero_add]; rfl
    | 7 => rw [freeA1ActFun_eval_unique d 3 t' _ 3 7 (by simp only [basisDeg] at hb' ⊢; omega) hb' (by decide),
        freeA1ActFun_eval_unique d 4 t' _ 4 7 (by simp only [basisDeg] at hb' ⊢; omega) hb' (by decide)]; exact add_zero _

/-! ### Part 4: Augmentation Ideal, Minimal Free Resolutions, and `Ext` Dimension Lemma -/

/-- Element of `freeA1Sum L` lying in the augmentation ideal `I(𝒜(1)) · F(L)`
(vanishing on basis element `0` in every summand). -/
def inAugIdeal (L : List ℕ) (t : ℕ) (v : (freeA1Sum L).carrier t) : Prop :=
  ∀ (i : Fin L.length) (h : L.get i + basisDeg 0 = t), v i ⟨0, h⟩ = 0

/-- A differential `d : F(L₁) → F(L₂)` is minimal if it maps every free generator
into the augmentation ideal `I(𝒜(1)) · F(L₂)`. -/
def IsMinimalDiff {L₁ L₂ : List ℕ} (d : A1Hom (freeA1Sum L₁) (freeA1Sum L₂)) : Prop :=
  ∀ j : Fin L₁.length, inAugIdeal L₂ (L₁.get j) (d.toFun (L₁.get j) (freeA1SumGen L₁ j))

/-- Pullback linear map `f^* : Hom_{𝒜(1)}(N, K) →ₗ Hom_{𝒜(1)}(M, K)`. -/
def homPullback {M N K : GradedA1Module} (f : A1Hom M N) :
    A1Hom N K →ₗ[ZMod 2] A1Hom M K where
  toFun φ := φ.comp f
  map_add' _ _ := by ext t x; rfl
  map_smul' _ _ := by ext t x; rfl

/-- Minimal Resolution Pullback Lemma: if `d : F(L₁) → F(L₂)` lands in `I(𝒜(1)) · F(L₂)`,
then `d^* : Hom_{𝒜(1)}(F(L₂), Σ^t 𝔽₂) → Hom_{𝒜(1)}(F(L₁), Σ^t 𝔽₂)` is identically `0`. -/
theorem homPullback_eq_zero_of_isMinimalDiff {L₁ L₂ : List ℕ}
    (d : A1Hom (freeA1Sum L₁) (freeA1Sum L₂)) (hd : IsMinimalDiff d) (t : ℕ) :
    homPullback (K := suspend t trivialA1Module) d = 0 := by
  refine LinearMap.ext fun φ => ?_
  apply (freeA1SumHomEquiv L₁ (suspend t trivialA1Module)).injective
  funext j
  change φ.toFun (L₁.get j) (d.toFun (L₁.get j) (freeA1SumGen L₁ j)) = 0
  set y := d.toFun (L₁.get j) (freeA1SumGen L₁ j)
  have hy : inAugIdeal L₂ (L₁.get j) y := hd j
  conv_lhs => rw [freeA1Sum_decomp L₂ (L₁.get j) y]
  simp only [map_sum, map_smul, A1Hom.map_castDeg, A1Hom.map_basis]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hb0 : b.1 = 0
  · rcases b with ⟨b, hb⟩; subst hb0; rw [hy i hb, zero_smul]
  · rw [suspend_trivial_actBasis_eq_zero t b.1 hb0, map_zero, smul_zero]

private lemma finrank_suspend_trivial (t d : ℕ) :
    Module.finrank (ZMod 2) ((suspend t trivialA1Module).carrier d) = if d = t then 1 else 0 := by
  by_cases heq : d = t
  · subst heq
    have e : ((suspend d trivialA1Module).carrier d) ≃ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun f => f ⟨le_rfl⟩ ⟨Nat.sub_self d⟩
        invFun := fun c _ _ => c
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [if_pos rfl, e.finrank_eq, Module.finrank_self]
  · rw [if_neg heq]
    have : Subsingleton ((suspend t trivialA1Module).carrier d) :=
      ⟨fun f g => funext fun ⟨hle⟩ => funext fun ⟨hsub⟩ => False.elim (heq (by omega))⟩
    exact Module.finrank_zero_of_subsingleton

private lemma card_fin_get_eq (L : List ℕ) (t : ℕ) :
    (Finset.univ.filter (fun i : Fin L.length => L.get i = t)).card = L.count t := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.count_cons, ← ih]
    have hsum : ∀ (M : List ℕ),
        (Finset.univ.filter (fun i : Fin M.length => M.get i = t)).card =
        ∑ i : Fin M.length, if M.get i = t then 1 else 0 := by
      intro M; rw [Finset.sum_boole, Nat.cast_id]
    rw [hsum (a :: l), hsum l]
    change (∑ i : Fin (l.length + 1), if (a :: l).get i = t then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    by_cases h : a = t <;> simp [h, add_comm]

/-- `finrank (Hom_{𝒜(1)}(F(L), Σ^t 𝔽₂)) = L.count t`. -/
theorem finrank_hom_freeA1Sum_suspend_trivial (L : List ℕ) (t : ℕ) :
    Module.finrank (ZMod 2) (A1Hom (freeA1Sum L) (suspend t trivialA1Module)) = L.count t := by
  rw [(freeA1SumHomEquiv L (suspend t trivialA1Module)).finrank_eq]
  have : ∀ i : Fin L.length, Module.Finite (ZMod 2) ((suspend t trivialA1Module).carrier (L.get i)) := by
    intro i
    by_cases heq : L.get i = t
    · have e : ((suspend t trivialA1Module).carrier (L.get i)) ≃ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun f => f ⟨by omega⟩ ⟨by omega⟩
          invFun := fun c _ _ => c
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact Module.Finite.equiv e.symm
    · have : Subsingleton ((suspend t trivialA1Module).carrier (L.get i)) :=
        ⟨fun _ _ => funext fun ⟨hle⟩ => funext fun ⟨hsub⟩ => False.elim (heq (by omega))⟩
      infer_instance
  rw [Module.finrank_pi_fintype (ZMod 2)]
  simp_rw [finrank_suspend_trivial, Finset.sum_boole, Nat.cast_id]
  exact card_fin_get_eq L t

/-- Exactness of `A → B → C` in all degrees `t ≤ T`. -/
def ExactA1Step {A B C : GradedA1Module} (f : A1Hom A B) (g : A1Hom B C) (T : ℕ) : Prop :=
  ∀ t ≤ T, LinearMap.range (f.toFun t) = LinearMap.ker (g.toFun t)

/-- A minimal free `𝒜(1)`-resolution of `M` verified through homological degree `S`
and internal degree `T`. -/
structure MinimalA1Resolution (M : GradedA1Module) (S T : ℕ) where
  gens : ℕ → List ℕ
  d0 : A1Hom (freeA1Sum (gens 0)) M
  d : ∀ s : ℕ, A1Hom (freeA1Sum (gens (s + 1))) (freeA1Sum (gens s))
  d0_surj : ∀ t ≤ T, Function.Surjective (d0.toFun t)
  exact_zero : 0 < S → ExactA1Step (d 0) d0 T
  exact_succ : ∀ s, s + 1 < S → ExactA1Step (d (s + 1)) (d s) T
  minimal : ∀ s < S, IsMinimalDiff (d s)

namespace MinimalA1Resolution

/-- Coboundary subspace in the `Hom_{𝒜(1)}(F_•, Σ^t 𝔽₂)` cochain complex. -/
def extBdry {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) (s t : ℕ) :
    Submodule (ZMod 2) (A1Hom (freeA1Sum (R.gens s)) (suspend t trivialA1Module)) :=
  match s with
  | 0 => ⊥
  | s' + 1 => LinearMap.range (homPullback (K := suspend t trivialA1Module) (R.d s'))

/-- Cocycle subspace in the `Hom_{𝒜(1)}(F_•, Σ^t 𝔽₂)` cochain complex. -/
def extKer {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) (s t : ℕ) :
    Submodule (ZMod 2) (A1Hom (freeA1Sum (R.gens s)) (suspend t trivialA1Module)) :=
  LinearMap.ker (homPullback (K := suspend t trivialA1Module) (R.d s))

/-- The `(s, t)`-th cohomology `Ext^{s,t}_{𝒜(1)}(M, 𝔽₂)` computed from a minimal resolution. -/
abbrev ext {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T) (s t : ℕ) :=
  R.extKer s t ⧸ (R.extBdry s t).comap (R.extKer s t).subtype

/-- Minimal Resolution Dimension Lemma: for every `s < S` and every `t`,
`dim_{𝔽₂} Ext^{s,t}_{𝒜(1)}(M, 𝔽₂) = (R.gens s).count t`. -/
theorem ext_finrank {M : GradedA1Module} {S T : ℕ} (R : MinimalA1Resolution M S T)
    (s : ℕ) (hs : s < S) (t : ℕ) :
    Module.finrank (ZMod 2) (R.ext s t) = (R.gens s).count t := by
  have hker : R.extKer s t = ⊤ := by
    rw [extKer, homPullback_eq_zero_of_isMinimalDiff (R.d s) (R.minimal s hs) t]
    exact LinearMap.ker_zero
  have hbdry : R.extBdry s t = ⊥ := by
    cases s with
    | zero => rfl
    | succ s' =>
      rw [extBdry, homPullback_eq_zero_of_isMinimalDiff (R.d s') (R.minimal s' (by omega)) t]
      exact LinearMap.range_zero
  have hcomap : (R.extBdry s t).comap (R.extKer s t).subtype = ⊥ := by
    rw [hbdry, Submodule.comap_bot, Submodule.ker_subtype]
  dsimp only [ext]
  rw [hcomap, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq,
    (LinearEquiv.ofEq _ _ hker).finrank_eq, Submodule.topEquiv.finrank_eq]
  exact finrank_hom_freeA1Sum_suspend_trivial (R.gens s) t

end MinimalA1Resolution

/-! ### Part 5: Sanity Checks -/

/-- Sanity check: `Sq¹`, `Sq²`, `Q₀`, `Q₁` multiplication and Cartan coproduct identities. -/
example :
    SteenrodA1.sq1 * SteenrodA1.sq1 = 0 ∧
    SteenrodA1.sq2 * SteenrodA1.sq2 = SteenrodA1.sq1 * SteenrodA1.sq2 * SteenrodA1.sq1 ∧
    SteenrodA1.sq1 * SteenrodA1.sq2 ≠ SteenrodA1.sq2 * SteenrodA1.sq1 ∧
    SteenrodA1.q0 * SteenrodA1.q1 = SteenrodA1.basisElem 5 ∧
    SteenrodA1.coprod SteenrodA1.q1 =
      SteenrodA1.tensorElem SteenrodA1.q1 1 + SteenrodA1.tensorElem 1 SteenrodA1.q1 :=
  ⟨SteenrodA1.sq1_sq, SteenrodA1.sq2_sq, SteenrodA1.sq1_sq2_ne_sq2_sq1,
   SteenrodA1.q0_q1_eq, SteenrodA1.coprod_q1⟩

/-- Sanity check: Margolis `Q₀` and `Q₁` homology vanish identically on `freeA1Gen 0`. -/
theorem sanity_freeA1Gen0_margolis_vanish (t : ℕ) :
    Subsingleton (margolisQ0Homology (freeA1Gen 0) t) ∧
    Subsingleton (margolisQ1Homology (freeA1Gen 0) t) := by
  constructor
  · rw [Submodule.Quotient.subsingleton_iff, freeA1Gen_margolisQ0_acyclic]
    ext ⟨x, hx⟩; simp
  · rw [Submodule.Quotient.subsingleton_iff, freeA1Gen_margolisQ1_acyclic]
    ext ⟨x, hx⟩; simp

/-- Sanity check: Margolis `Q₀` and `Q₁` homology of `trivialA1Module` are 1-dimensional in deg 0. -/
theorem sanity_trivialA1Module_margolis_deg0 :
    Module.finrank (ZMod 2) (margolisQ0Homology trivialA1Module 0) = 1 ∧
    Module.finrank (ZMod 2) (margolisQ1Homology trivialA1Module 0) = 1 := by
  have h0 : Module.finrank (ZMod 2) (trivialA1Module.carrier 0) = 1 := by
    have e : trivialA1Module.carrier 0 ≃ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun f => f ⟨rfl⟩
        invFun := fun c _ => c
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [e.finrank_eq, Module.finrank_self]
  have htop : ∀ {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
      (f : trivialA1Module.carrier 0 →ₗ[ZMod 2] V), f = 0 →
      Module.finrank (ZMod 2)
        (LinearMap.ker f ⧸ (⊥ : Submodule (ZMod 2) _).comap (LinearMap.ker f).subtype) = 1 := by
    intro V _ _ f hf
    have hker : LinearMap.ker f = ⊤ := by rw [hf]; exact LinearMap.ker_zero
    have hcomap : (⊥ : Submodule (ZMod 2) (trivialA1Module.carrier 0)).comap
        (LinearMap.ker f).subtype = ⊥ := by
      rw [Submodule.comap_bot, Submodule.ker_subtype]
    rw [hcomap, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq,
      (LinearEquiv.ofEq _ _ hker).finrank_eq, Submodule.topEquiv.finrank_eq, h0]
  exact ⟨htop _ rfl, htop _ (by
    show (0 : _ →ₗ[ZMod 2] _).comp 0 + (0 : _ →ₗ[ZMod 2] _).comp 0 = 0
    simp)⟩

end EverythingIsALie.Topology.SteenrodA1Algebra
