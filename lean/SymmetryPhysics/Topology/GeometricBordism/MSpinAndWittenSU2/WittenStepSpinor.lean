/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.WittenStepRot

/-!
# `Spin(5)` Chiral Spinor Path and `spinorTensor5` for `WittenSU2` Stabilization

Provides the spinor-bundle half of the homotopy comparing the two paths around the
`(ℍℙ^n)_+ ∧ MSpin` spectrum-step diagram:

1. **`wittenSpinor5L` & `wittenSpinor5R`:** embeddings of `wittenSpinor4` into `SpinorSpace 5`
   on `{0, 1, 2, 3}` (`4 ∉ S`) and `{1, 2, 3, 4}` (`0 ∉ S`), respectively.
2. **`colCycleSpin5Adj` & `wittenStepSpinorPath`:** sign-adjusted lift of `spinToSO 5 colCycleSpin5`
   with `colCycleSpin5Adj • wittenSpinor5L ≠ -wittenSpinor5R`, and the normalized straight-line
   unit-spinor path from `colCycleSpin5Adj • wittenSpinor5L` to `wittenSpinor5R`, pointwise
   invariant under `spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q)`.
3. **`spinorTensor5`:** continuous embedding `RealSpinorSphere k (m + 1) → RealSpinorSphere (k + 5) (m' + 1)`
   tensoring with any unit spinor `w ∈ SpinorSpace 5`, equivariant for both `Spin(k)` on the left
   and `Spin(5)` on the right, and matching `spinorStepEmbed ∘ spinorTensorPlus` at `wittenSpinor5L`
   and `spinorTensorPlus ∘ spinorStepEmbed` at `wittenSpinor5R`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix CliffordAlgebra
open scoped BigOperators Classical Quaternion RealInnerProductSpace unitInterval Topology
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.Theta
  SymmetryPhysics.Topology.GeometricBordism.QuatProj SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

private lemma val_natAddEmb {m : ℕ} (k : ℕ) (i : Fin m) : ((Fin.natAddEmb k : Fin m ↪ Fin (k + m)) i).1 = k + i.1 := rfl
private lemma val_castAddEmb {m : ℕ} (k : ℕ) (i : Fin m) : ((Fin.castAddEmb k : Fin m ↪ Fin (m + k)) i).1 = i.1 := rfl

/-- `wittenSpinor4` embedded in the `{0, 1, 2, 3}` factor of `SpinorSpace 5` (`4 ∉ S`). -/
def wittenSpinor5L : SpinorSpace 5 := spinorStepLin 4 wittenSpinor4

/-- `wittenSpinor4` embedded in the `{1, 2, 3, 4}` factor of `SpinorSpace 5` (`0 ∉ S`). -/
def wittenSpinor5R : SpinorSpace 5 :=
  (EuclideanSpace.equiv (Finset (Fin 5)) ℝ).symm fun S =>
    if (0 : Fin 5) ∉ S then wittenSpinor4 (S.preimage (Fin.natAddEmb 1) (Fin.natAddEmb 1).injective.injOn) else 0

lemma norm_wittenSpinor5L : ‖wittenSpinor5L‖ = 1 := by rw [wittenSpinor5L, norm_spinorStepLin, norm_wittenSpinor4]

lemma norm_wittenSpinor5R : ‖wittenSpinor5R‖ = 1 := by
  have hsq : ‖wittenSpinor5R‖ ^ 2 = ‖wittenSpinor4‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 5) => (0 : Fin 5) ∉ S)]
    have h0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 5) => ¬ (0 : Fin 5) ∉ S), ‖wittenSpinor5R S‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun S hS => by change ‖if (0 : Fin 5) ∉ S then _ else (0 : ℝ)‖ ^ 2 = 0; rw [if_neg (Finset.mem_filter.mp hS).2]; simp
    rw [h0, add_zero]
    refine Finset.sum_bij (fun S _ => S.preimage (Fin.natAddEmb 1) (Fin.natAddEmb 1).injective.injOn)
      (fun _ _ => Finset.mem_univ _)
      (fun S₁ hS₁ S₂ hS₂ heq => by
        ext x; refine Fin.cases ?_ (fun i => ?_) x
        · exact iff_of_false (Finset.mem_filter.mp hS₁).2 (Finset.mem_filter.mp hS₂).2
        · have hi := Finset.ext_iff.mp heq i
          simp only [Finset.mem_preimage] at hi
          have hsi : i.succ = Fin.natAddEmb 1 i := Fin.ext (by rw [val_natAddEmb, Fin.val_succ]; omega)
          rwa [hsi])
      (fun T _ => ⟨T.map (Fin.natAddEmb 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_map, not_exists, not_and]; intro a _ h
        have hv := congrArg Fin.val h; rw [val_natAddEmb] at hv; exact Nat.succ_ne_zero a.1 (by omega)⟩,
        by ext i; simp only [Finset.mem_preimage, Finset.mem_map, (Fin.natAddEmb 1).injective.eq_iff, exists_eq_right]⟩)
      (fun S hS => by change ‖if (0 : Fin 5) ∉ S then _ else (0 : ℝ)‖ ^ 2 = _; rw [if_pos (Finset.mem_filter.mp hS).2])
  rw [norm_wittenSpinor4, one_pow] at hsq; nlinarith [norm_nonneg wittenSpinor5R]

/-- Sign-adjusted `colCycleSpin5Adj ∈ Spin(5)` with the same `SO(5)` image as `colCycleSpin5`
such that `colCycleSpin5Adj • wittenSpinor5L ≠ -wittenSpinor5R`. -/
def colCycleSpin5Adj : SpinGroup 5 :=
  if cliffordRep false 5 colCycleSpin5.1.1 wittenSpinor5L = -wittenSpinor5R then -colCycleSpin5 else colCycleSpin5

private lemma neg_spinGroup_eq_neg_one_mul (g : SpinGroup 5) : -g = (-1 : SpinGroup 5) * g :=
  Subtype.ext (Subtype.ext (by change -g.1.1 = (-1 : RealClifford false 5) * g.1.1; simp))

private lemma neg_spinGroup_inv (g : SpinGroup 5) : (-g)⁻¹ = -(g⁻¹) := by
  apply mul_left_cancel (a := -g)
  rw [mul_inv_cancel]; exact Subtype.ext (Subtype.ext (by
    change (1 : RealClifford false 5) = (-g.1.1) * (-(g⁻¹).1.1)
    rw [neg_mul_neg]; exact (congrArg (fun x : SpinGroup 5 => x.1.1) (mul_inv_cancel g)).symm))

lemma spinToSO_colCycleSpin5Adj : spinToSO 5 colCycleSpin5Adj = spinToSO 5 colCycleSpin5 := by
  unfold colCycleSpin5Adj; split_ifs
  · rw [neg_spinGroup_eq_neg_one_mul, map_mul,
      (spinToSO_eq_one_iff (-1 : SpinGroup 5)).mpr (Or.inr rfl), one_mul]
  · rfl

lemma colCycleSpin5Adj_conj_sp1 (q : UnitQuat) :
    colCycleSpin5Adj * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q) * colCycleSpin5Adj⁻¹ =
      spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q) := by
  unfold colCycleSpin5Adj; split_ifs
  · rw [neg_spinGroup_inv]
    have hneg : (-colCycleSpin5) * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q) * -(colCycleSpin5⁻¹) =
        colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q) * colCycleSpin5⁻¹ :=
      Subtype.ext (Subtype.ext (by
        change (-colCycleSpin5.1.1) * (spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q)).1.1 * -(colCycleSpin5⁻¹).1.1 =
          colCycleSpin5.1.1 * (spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q)).1.1 * (colCycleSpin5⁻¹).1.1
        simp))
    rw [hneg]; exact colCycleSpin5_conj_sp1 q
  · exact colCycleSpin5_conj_sp1 q

private lemma cliffordRep_natAdd1_wittenSpinor5R (a : RealClifford false 4) :
    cliffordRep false 5 (cliffordEmbed (Fin.natAddEmb 1) a) wittenSpinor5R =
      (EuclideanSpace.equiv (Finset (Fin 5)) ℝ).symm fun S =>
        if (0 : Fin 5) ∉ S then cliffordRep false 4 a wittenSpinor4
          (S.preimage (Fin.natAddEmb 1) (Fin.natAddEmb 1).injective.injOn) else 0 := by
  let emb : SpinorSpace 4 →ₗ[ℝ] SpinorSpace 5 :=
    { toFun := fun u => (EuclideanSpace.equiv (Finset (Fin 5)) ℝ).symm fun S =>
        if (0 : Fin 5) ∉ S then u (S.preimage (Fin.natAddEmb 1) (Fin.natAddEmb 1).injective.injOn) else 0
      map_add' := fun u v => PiLp.ext fun S => by
        change (if (0 : Fin 5) ∉ S then u _ + v _ else 0) =
          (if (0 : Fin 5) ∉ S then u _ else 0) + (if (0 : Fin 5) ∉ S then v _ else 0)
        split_ifs <;> simp
      map_smul' := fun c u => PiLp.ext fun S => by
        change (if (0 : Fin 5) ∉ S then c * u _ else 0) = c * (if (0 : Fin 5) ∉ S then u _ else 0)
        split_ifs <;> simp }
  suffices h : ∀ (x : RealClifford false 4) (u : SpinorSpace 4),
      cliffordRep false 5 (cliffordEmbed (Fin.natAddEmb 1) x) (emb u) = emb (cliffordRep false 4 x u) from h a wittenSpinor4
  intro x; induction x using CliffordAlgebra.induction with
  | algebraMap r => intro u; simp [Algebra.algebraMap_eq_smul_one]
  | mul x y ihx ihy => intro u; simp [ihx, ihy]
  | add x y ihx ihy => intro u; simp [ihx, ihy]
  | ι v =>
    intro u
    have hv : v = ∑ i : Fin 4, v i • Pi.single i (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_smul, LinearMap.smul_apply]; congr 1
    rw [cliffordEmbed_ι, extendByZero_single, cliffordRep_ι_single, cliffordRep_ι_single]
    apply PiLp.ext; intro S
    have hne : (0 : Fin 5) ≠ Fin.natAddEmb 1 i := fun h => by
      have hv := congrArg Fin.val h; rw [val_natAddEmb] at hv; exact Nat.succ_ne_zero i.1 (by omega)
    have hflip : ∀ T : Finset (Fin 5), (0 : Fin 5) ∉ T →
        flipSign T (Fin.natAddEmb 1 i) = flipSign (T.preimage (Fin.natAddEmb 1) (Fin.natAddEmb 1).injective.injOn) i := fun T h0 => by
      simp only [flipSign]; congr 1
      refine Finset.card_bij (fun x hx => (⟨x.1 - 1, by
          have hlt : x.1 < (Fin.natAddEmb 1 i).1 := (Finset.mem_filter.mp hx).2
          rw [val_natAddEmb] at hlt; omega⟩ : Fin 4))
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr (by
          have hx0 : x.1 ≠ 0 := fun h => h0 (by convert (Finset.mem_filter.mp hx).1; exact Fin.ext h.symm)
          have hlt : x.1 < (Fin.natAddEmb 1 i).1 := (Finset.mem_filter.mp hx).2
          rw [val_natAddEmb] at hlt
          have heq : Fin.natAddEmb 1 (⟨x.1 - 1, by omega⟩ : Fin 4) = x := Fin.ext (by rw [val_natAddEmb]; dsimp; omega)
          rw [heq]; exact (Finset.mem_filter.mp hx).1), by
          have hx0 : x.1 ≠ 0 := fun h => h0 (by convert (Finset.mem_filter.mp hx).1; exact Fin.ext h.symm)
          have hlt : x.1 < (Fin.natAddEmb 1 i).1 := (Finset.mem_filter.mp hx).2
          rw [val_natAddEmb] at hlt; change x.1 - 1 < i.1; omega⟩)
        (fun x₁ hx₁ x₂ hx₂ heq => by
          have hx1 : x₁.1 ≠ 0 := fun h => h0 (by convert (Finset.mem_filter.mp hx₁).1; exact Fin.ext h.symm)
          have hx2 : x₂.1 ≠ 0 := fun h => h0 (by convert (Finset.mem_filter.mp hx₂).1; exact Fin.ext h.symm)
          exact Fin.ext (by have := congrArg (Fin.val : Fin 4 → ℕ) heq; dsimp at this; omega))
        (fun j hj => ⟨Fin.natAddEmb 1 j, Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp (Finset.mem_filter.mp hj).1,
          by have hlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2; change (Fin.natAddEmb 1 j).1 < (Fin.natAddEmb 1 i).1
             rw [val_natAddEmb, val_natAddEmb]; omega⟩, Fin.ext (by change (Fin.natAddEmb 1 j).1 - 1 = j.1; rw [val_natAddEmb]; omega)⟩)
    change flipSign S (Fin.natAddEmb 1 i) * _ = if (0 : Fin 5) ∉ S then flipSign _ i * _ else 0
    by_cases h0 : (0 : Fin 5) ∉ S
    · rw [if_pos h0, hflip S h0]
      have hmem : Fin.natAddEmb 1 i ∈ S ↔ i ∈ S.preimage (Fin.natAddEmb 1) (Fin.natAddEmb 1).injective.injOn :=
        Finset.mem_preimage.symm
      by_cases hi : Fin.natAddEmb 1 i ∈ S
      · rw [if_pos hi, if_pos (hmem.mp hi)]
        change flipSign _ i * (if (0 : Fin 5) ∉ S.erase (Fin.natAddEmb 1 i) then _ else 0) = _
        rw [if_pos (fun h => h0 (Finset.mem_of_mem_erase h))]
        exact congrArg (flipSign _ i * u ·) (by ext j; simp only [Finset.mem_preimage, Finset.mem_erase, (Fin.natAddEmb 1).injective.ne_iff])
      · rw [if_neg hi, if_neg (mt hmem.mpr hi)]
        change flipSign _ i * (pinSign false * (if (0 : Fin 5) ∉ insert (Fin.natAddEmb 1 i) S then _ else 0)) = _
        rw [if_pos (fun h => (Finset.mem_insert.mp h).elim hne h0)]
        exact congrArg (fun T => flipSign _ i * (pinSign false * u T)) (by ext j; simp only [Finset.mem_preimage, Finset.mem_insert, (Fin.natAddEmb 1).injective.eq_iff])
    · rw [if_neg h0]; have h0' : (0 : Fin 5) ∈ S := not_not.mp h0
      split_ifs with hi
      · change flipSign S (Fin.natAddEmb 1 i) * (if (0 : Fin 5) ∉ S.erase (Fin.natAddEmb 1 i) then _ else 0) = 0
        rw [if_neg (not_not.mpr (Finset.mem_erase.mpr ⟨hne, h0'⟩)), mul_zero]
      · change flipSign S (Fin.natAddEmb 1 i) * (pinSign false * (if (0 : Fin 5) ∉ insert (Fin.natAddEmb 1 i) S then _ else 0)) = 0
        rw [if_neg (not_not.mpr (Finset.mem_insert_of_mem h0')), mul_zero, mul_zero]

lemma cliffordRep_sp1_wittenSpinor5R (q : UnitQuat) :
    cliffordRep false 5 (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q)).1.1 wittenSpinor5R = wittenSpinor5R := by
  change cliffordRep false 5 (cliffordEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q).1.1) wittenSpinor5R = wittenSpinor5R
  rw [cliffordRep_natAdd1_wittenSpinor5R, sp1ToSpin4_smul_wittenSpinor4]; rfl

lemma cliffordRep_sp1_colCycle_wittenSpinor5L (q : UnitQuat) :
    cliffordRep false 5 (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q)).1.1
      (cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L) =
      cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L := by
  have hmul : (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q)).1.1 * colCycleSpin5Adj.1.1 =
      colCycleSpin5Adj.1.1 * (spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q)).1.1 :=
    (congrArg (fun g : SpinGroup 5 => g.1.1) (mul_inv_eq_iff_eq_mul.mp (colCycleSpin5Adj_conj_sp1 q))).symm
  rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply]
  have hcast : cliffordEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q).1.1 =
      cliffordEmbed Fin.castSuccEmb (sp1ToSpin4 q).1.1 := by congr 1
  change cliffordRep false 5 colCycleSpin5Adj.1.1
    (cliffordRep false 5 (cliffordEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q).1.1) (spinorStepLin 4 wittenSpinor4)) = _
  rw [hcast, cliffordRep_cliffordEmbed_step, sp1ToSpin4_smul_wittenSpinor4]; rfl

private lemma norm_colCycleSpin5Adj_wittenSpinor5L :
    ‖cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L‖ = 1 := by
  rw [norm_cliffordRep_pin false colCycleSpin5Adj.1, norm_wittenSpinor5L]

private lemma wittenStepSpinorPath_raw_ne_zero (τ : I) :
    (1 - τ.1) • cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L + τ.1 • wittenSpinor5R ≠ 0 := by
  set w₀ := cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L
  have hw₀ : ‖w₀‖ = 1 := norm_colCycleSpin5Adj_wittenSpinor5L
  have hw₁ : ‖wittenSpinor5R‖ = 1 := norm_wittenSpinor5R
  have hne : w₀ ≠ -wittenSpinor5R := by
    dsimp only [w₀, colCycleSpin5Adj]; split_ifs with h
    · change cliffordRep false 5 (-colCycleSpin5.1.1) wittenSpinor5L ≠ -wittenSpinor5R
      rw [map_neg, LinearMap.neg_apply, h, neg_neg]
      intro h0; have h2 : (2 : ℝ) • wittenSpinor5R = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h0
      have := congrArg norm h2; rw [norm_smul, norm_zero, hw₁] at this; norm_num at this
    · exact h
  intro hzero
  have hlt : ‖(1 - τ.1) • w₀‖ = ‖τ.1 • wittenSpinor5R‖ := by
    have := eq_neg_of_add_eq_zero_left hzero; rw [this, norm_neg]
  rw [norm_smul, norm_smul, hw₀, hw₁, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr τ.2.2), abs_of_nonneg τ.2.1] at hlt
  have hhalf : τ.1 = 1 / 2 := by linarith
  rw [hhalf] at hzero
  have hsum : w₀ + wittenSpinor5R = 0 := by
    have := congrArg (fun v : SpinorSpace 5 => (2 : ℝ) • v) hzero
    simp only [smul_add, smul_smul, smul_zero] at this; norm_num at this; exact this
  exact hne (eq_neg_of_add_eq_zero_left hsum)

/-- Continuous unit-spinor path in `SpinorSpace 5` from `colCycleSpin5Adj • wittenSpinor5L` to
`wittenSpinor5R`, pointwise invariant under `spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q)`. -/
def wittenStepSpinorPath (τ : I) : SpinorSpace 5 :=
  ‖(1 - τ.1) • cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L + τ.1 • wittenSpinor5R‖⁻¹ •
    ((1 - τ.1) • cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L + τ.1 • wittenSpinor5R)

lemma norm_wittenStepSpinorPath (τ : I) : ‖wittenStepSpinorPath τ‖ = 1 := by
  rw [wittenStepSpinorPath, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (wittenStepSpinorPath_raw_ne_zero τ))]
lemma continuous_wittenStepSpinorPath : Continuous wittenStepSpinorPath :=
  (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
    (continuous_subtype_val.smul continuous_const)).norm.inv₀
    (fun τ => norm_ne_zero_iff.mpr (wittenStepSpinorPath_raw_ne_zero τ)) |>.smul
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add (continuous_subtype_val.smul continuous_const))
lemma wittenStepSpinorPath_zero : wittenStepSpinorPath 0 = cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L := by
  simp [wittenStepSpinorPath, norm_colCycleSpin5Adj_wittenSpinor5L]
lemma wittenStepSpinorPath_one : wittenStepSpinorPath 1 = wittenSpinor5R := by simp [wittenStepSpinorPath, norm_wittenSpinor5R]
lemma cliffordRep_sp1_wittenStepSpinorPath (τ : I) (q : UnitQuat) :
    cliffordRep false 5 (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q)).1.1 (wittenStepSpinorPath τ) = wittenStepSpinorPath τ := by
  unfold wittenStepSpinorPath
  rw [map_smul, map_add, map_smul, map_smul, cliffordRep_sp1_colCycle_wittenSpinor5L, cliffordRep_sp1_wittenSpinor5R]

/-! ### 2. Spinor Tensor Product `spinorTensor5` and Equivariance -/

/-- Tensor a spinor sphere element in `RealSpinorSphere k (m + 1)` with a unit spinor `w ∈ SpinorSpace 5`
into `RealSpinorSphere (k + 5) (m' + 1)` (`m ≤ m'`). -/
def spinorTensor5 {k m m' : ℕ} (hmm' : m ≤ m') (w : SpinorSpace 5) (hw : ‖w‖ = 1)
    (u : RealSpinorSphere k (m + 1)) : RealSpinorSphere (k + 5) (m' + 1) :=
  let v : EuclideanSpace ℝ (Fin (m' + 1) × Finset (Fin (k + 5))) :=
    (EuclideanSpace.equiv _ ℝ).symm fun ⟨j, S⟩ =>
      if hj : j.1 < m + 1 then
        u.1 (⟨j.1, hj⟩, S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) *
          w (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)
      else 0
  ⟨v, by
    rw [mem_sphere_zero_iff_norm]
    let eS : Finset (Fin (k + 5)) ≃ Finset (Fin k) × Finset (Fin 5) :=
      { toFun := fun S => (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn,
          S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)
        invFun := fun p => p.1.map (Fin.castAddEmb 5) ∪ p.2.map (Fin.natAddEmb k)
        left_inv := fun S => by
          ext x; simp only [Finset.mem_union, Finset.mem_map]
          by_cases hx : x.1 < k
          · refine ⟨fun h => ?_, fun h => Or.inl ⟨⟨x.1, hx⟩, Finset.mem_preimage.mpr (by
                convert h; exact Fin.ext rfl), Fin.ext rfl⟩⟩
            rcases h with ⟨a, ha, rfl⟩ | ⟨b, _, hb⟩; · exact Finset.mem_preimage.mp ha
            · exact absurd (congrArg Fin.val hb) (by rw [val_natAddEmb]; omega)
          · refine ⟨fun h => ?_, fun h => Or.inr ⟨⟨x.1 - k, by omega⟩, Finset.mem_preimage.mpr (by
                convert h; exact Fin.ext (by rw [val_natAddEmb]; dsimp; omega)),
              Fin.ext (by rw [val_natAddEmb]; dsimp; omega)⟩⟩
            rcases h with ⟨a, _, ha⟩ | ⟨b, hb, rfl⟩; · exact absurd (congrArg Fin.val ha) (by rw [val_castAddEmb]; omega)
            · exact Finset.mem_preimage.mp hb
        right_inv := fun ⟨A, B⟩ => Prod.ext
          (by ext a; simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map]
              refine ⟨?_, fun ha => Or.inl ⟨a, ha, rfl⟩⟩
              rintro (⟨a', ha', heq⟩ | ⟨b, _, hb⟩)
              · exact (Fin.castAddEmb 5).injective heq ▸ ha'
              · exact absurd (congrArg Fin.val hb) (by rw [val_natAddEmb, val_castAddEmb]; omega))
          (by ext b; simp only [Finset.mem_preimage, Finset.mem_union, Finset.mem_map]
              refine ⟨?_, fun hb => Or.inr ⟨b, hb, rfl⟩⟩
              rintro (⟨a, _, ha⟩ | ⟨b', hb', heq⟩)
              · exact absurd (congrArg Fin.val ha) (by rw [val_natAddEmb, val_castAddEmb]; omega)
              · exact (Fin.natAddEmb k).injective heq ▸ hb') }
    have hsq : ‖v‖ ^ 2 = ‖u.1‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hpad : ∑ j : Fin (m' + 1), ∑ S : Finset (Fin (k + 5)), ‖v (j, S)‖ ^ 2 =
          ∑ j : Fin (m + 1), ∑ S : Finset (Fin (k + 5)), ‖v (⟨j.1, by omega⟩, S)‖ ^ 2 := by
        let eJ : Fin ((m + 1) + (m' - m)) ≃ Fin (m' + 1) := finCongr (by omega)
        rw [← Equiv.sum_comp eJ, Fin.sum_univ_add]
        have h0 : ∑ j : Fin (m' - m), ∑ S : Finset (Fin (k + 5)), ‖v (eJ (Fin.natAdd (m + 1) j), S)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun S _ => by
            change ‖if hj : (eJ (Fin.natAdd (m + 1) j)).1 < m + 1 then _ else (0 : ℝ)‖ ^ 2 = 0
            rw [dif_neg (by dsimp [eJ]; omega)]; simp
        rw [h0, add_zero]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S _ => by
          have hj : eJ (Fin.castAdd (m' - m) j) = ⟨j.1, by omega⟩ := Fin.ext (by dsimp [eJ])
          rw [hj]
      rw [hpad, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ => ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun B _ => ?_
      have hAB := eS.apply_symm_apply (A, B)
      have h1 : (eS.symm (A, B)).preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn = A := congrArg Prod.fst hAB
      have h2 : (eS.symm (A, B)).preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn = B := congrArg Prod.snd hAB
      change ‖if hj : j.1 < m + 1 then u.1 (⟨j.1, hj⟩, _) * w _ else (0 : ℝ)‖ ^ 2 = _
      rw [dif_pos j.2, h1, h2, norm_mul, mul_pow]
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [hu1, hw, one_pow, mul_one] at hsq; nlinarith [norm_nonneg v]⟩

private lemma cliffordRep_spinorTensor5_left {k : ℕ} (a : RealClifford false k)
    (u : SpinorSpace k) (w : SpinorSpace 5) :
    let ten : SpinorSpace k →ₗ[ℝ] SpinorSpace (k + 5) :=
      { toFun := fun f => (EuclideanSpace.equiv _ ℝ).symm fun S =>
          f (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) *
            w (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)
        map_add' := fun f₁ f₂ => PiLp.ext fun S => by change (f₁ _ + f₂ _) * w _ = f₁ _ * w _ + f₂ _ * w _; ring
        map_smul' := fun c f => PiLp.ext fun S => by change (c * f _) * w _ = c * (f _ * w _); ring }
    cliffordRep false (k + 5) (cliffordEmbed (Fin.castAddEmb 5) a) (ten u) = ten (cliffordRep false k a u) := by
  intro ten; revert u; induction a using CliffordAlgebra.induction with
  | algebraMap r => intro u; simp [Algebra.algebraMap_eq_smul_one]
  | mul x y ihx ihy => intro u; simp [ihx, ihy]
  | add x y ihx ihy => intro u; simp [ihx, ihy]
  | ι v =>
    intro u; have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_; simp only [map_smul, LinearMap.smul_apply]; congr 1
    rw [cliffordEmbed_ι, extendByZero_single, cliffordRep_ι_single, cliffordRep_ι_single]
    apply PiLp.ext; intro S
    have hflip : flipSign S (Fin.castAddEmb 5 i) = flipSign (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) i := by
      simp only [flipSign]; congr 1
      refine Finset.card_bij (fun x hx => (⟨x.1, lt_trans (Finset.mem_filter.mp hx).2 i.2⟩ : Fin k))
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr (by
          have heq : Fin.castAddEmb 5 (⟨x.1, lt_trans (Finset.mem_filter.mp hx).2 i.2⟩ : Fin k) = x := Fin.ext rfl
          rw [heq]; exact (Finset.mem_filter.mp hx).1), (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun j hj => ⟨Fin.castAddEmb 5 j, Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
    have hdisj : ∀ b : Fin 5, Fin.castAddEmb 5 i ≠ Fin.natAddEmb k b := fun b h =>
      absurd (congrArg Fin.val h) (by rw [val_castAddEmb, val_natAddEmb]; omega)
    change flipSign S (Fin.castAddEmb 5 i) * _ = flipSign _ i * _ * _
    rw [hflip]; have hmem : Fin.castAddEmb 5 i ∈ S ↔ i ∈ S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn :=
      Finset.mem_preimage.symm
    by_cases hi : Fin.castAddEmb 5 i ∈ S
    · rw [if_pos hi, if_pos (hmem.mp hi)]
      have h1 : (S.erase (Fin.castAddEmb 5 i)).preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn =
          (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn).erase i := by
        ext j; simp only [Finset.mem_preimage, Finset.mem_erase, (Fin.castAddEmb 5).injective.ne_iff]
      have h2 : (S.erase (Fin.castAddEmb 5 i)).preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn =
          S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn := by
        ext b; simp only [Finset.mem_preimage, Finset.mem_erase, and_iff_right_iff_imp]; intro _ heq; exact (hdisj b heq.symm).elim
      change flipSign _ i * (u _ * w _) = _; rw [h1, h2]; ring
    · rw [if_neg hi, if_neg (mt hmem.mpr hi)]
      have h1 : (insert (Fin.castAddEmb 5 i) S).preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn =
          insert i (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) := by
        ext j; simp only [Finset.mem_preimage, Finset.mem_insert, (Fin.castAddEmb 5).injective.eq_iff]
      have h2 : (insert (Fin.castAddEmb 5 i) S).preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn =
          S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn := by
        ext b; simp only [Finset.mem_preimage, Finset.mem_insert, or_iff_right_iff_imp]; intro heq; exact (hdisj b heq.symm).elim
      change flipSign _ i * (pinSign false * (u _ * w _)) = _; rw [h1, h2]; ring

lemma spinorTensor5_smul_left {k m m' : ℕ} (hmm' : m ≤ m') (w : SpinorSpace 5) (hw : ‖w‖ = 1)
    (g : SpinGroup k) (u : RealSpinorSphere k (m + 1)) :
    spinEmbed (Fin.castAddEmb 5) g • spinorTensor5 hmm' w hw u = spinorTensor5 hmm' w hw (g • u) := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  by_cases hj : j.1 < m + 1
  · have h := congrArg (fun f : SpinorSpace (k + 5) => f S)
      (cliffordRep_spinorTensor5_left g.1.1 ((EuclideanSpace.equiv _ ℝ).symm fun T => u.1 (⟨j.1, hj⟩, T)) w)
    have hslice : ((EuclideanSpace.equiv (Finset (Fin (k + 5))) ℝ).symm fun T => (spinorTensor5 hmm' w hw u).1 (j, T)) =
        (EuclideanSpace.equiv _ ℝ).symm fun T =>
          u.1 (⟨j.1, hj⟩, T.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) *
            w (T.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn) :=
      PiLp.ext fun _ => by change (if hj' : j.1 < m + 1 then _ else 0) = _; exact dif_pos hj
    change cliffordRep false (k + 5) (cliffordEmbed (Fin.castAddEmb 5) g.1.1) _ S =
      if hj' : j.1 < m + 1 then _ else 0
    rw [dif_pos hj, hslice]; exact h
  · have hslice : ((EuclideanSpace.equiv (Finset (Fin (k + 5))) ℝ).symm fun T => (spinorTensor5 hmm' w hw u).1 (j, T)) = 0 :=
      PiLp.ext fun _ => by change (if hj' : j.1 < m + 1 then _ else 0) = 0; exact dif_neg hj
    change cliffordRep false (k + 5) (cliffordEmbed (Fin.castAddEmb 5) g.1.1) _ S = if hj' : j.1 < m + 1 then _ else 0
    rw [dif_neg hj, hslice, map_zero]; rfl

private lemma cliffordRep_spinorTensor5_right_even {k : ℕ} (a : RealClifford false 5) (ha : involute a = a)
    (u : SpinorSpace k) (w : SpinorSpace 5) :
    let ten : SpinorSpace 5 →ₗ[ℝ] SpinorSpace (k + 5) :=
      { toFun := fun f => (EuclideanSpace.equiv _ ℝ).symm fun S =>
          u (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) *
            f (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)
        map_add' := fun f₁ f₂ => PiLp.ext fun S => by change u _ * (f₁ _ + f₂ _) = u _ * f₁ _ + u _ * f₂ _; ring
        map_smul' := fun c f => PiLp.ext fun S => by change u _ * (c * f _) = c * (u _ * f _); ring }
    cliffordRep false (k + 5) (cliffordEmbed (Fin.natAddEmb k) a) (ten w) = ten (cliffordRep false 5 a w) := by
  intro ten
  let signTen : SpinorSpace 5 →ₗ[ℝ] SpinorSpace (k + 5) :=
    { toFun := fun f => (EuclideanSpace.equiv _ ℝ).symm fun S =>
        (-1 : ℝ) ^ (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn).card *
          u (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) *
            f (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)
      map_add' := fun f₁ f₂ => PiLp.ext fun S => by change _ * u _ * (f₁ _ + f₂ _) = _ * u _ * f₁ _ + _ * u _ * f₂ _; ring
      map_smul' := fun c f => PiLp.ext fun S => by change _ * u _ * (c * f _) = c * (_ * u _ * f _); ring }
  have hι : ∀ (b : Fin 5) (f : SpinorSpace 5),
      cliffordRep false (k + 5) (cliffordEmbed (Fin.natAddEmb k) (CliffordAlgebra.ι _ (Pi.single b (1 : ℝ)))) (ten f) =
        signTen (cliffordRep false 5 (CliffordAlgebra.ι _ (Pi.single b (1 : ℝ))) f) ∧
      cliffordRep false (k + 5) (cliffordEmbed (Fin.natAddEmb k) (CliffordAlgebra.ι _ (Pi.single b (1 : ℝ)))) (signTen f) =
        ten (cliffordRep false 5 (CliffordAlgebra.ι _ (Pi.single b (1 : ℝ))) f) := fun b f => by
    have hflip : ∀ S : Finset (Fin (k + 5)), flipSign S (Fin.natAddEmb k b) =
        (-1 : ℝ) ^ (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn).card *
          flipSign (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn) b := fun S => by
      simp only [flipSign, ← pow_add]; congr 1
      rw [show (S.filter fun x => x < Fin.natAddEmb k b) =
          (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn).map (Fin.castAddEmb 5) ∪
          ((S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn).filter fun y => y < b).map (Fin.natAddEmb k) from by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map]
        by_cases hx : x.1 < k
        · refine ⟨fun ⟨hxS, _⟩ => Or.inl ⟨⟨x.1, hx⟩, Finset.mem_preimage.mpr (by
              convert hxS; exact Fin.ext rfl), Fin.ext rfl⟩, ?_⟩
          rintro (⟨a, ha, rfl⟩ | ⟨c, _, hc⟩)
          · exact ⟨Finset.mem_preimage.mp ha, by change a.1 < k + b.1; omega⟩
          · exact absurd (congrArg Fin.val hc) (by rw [val_natAddEmb]; omega)
        · refine ⟨fun ⟨hxS, hlt⟩ => Or.inr ⟨⟨x.1 - k, by omega⟩, ⟨Finset.mem_preimage.mpr (by
              convert hxS; exact Fin.ext (by rw [val_natAddEmb]; dsimp; omega)),
            by change x.1 - k < b.1; have : x.1 < k + b.1 := hlt; omega⟩, Fin.ext (by rw [val_natAddEmb]; dsimp; omega)⟩, ?_⟩
          rintro (⟨a, _, ha⟩ | ⟨c, ⟨hcS, hclt⟩, rfl⟩)
          · exact absurd (congrArg Fin.val ha) (by rw [val_castAddEmb]; omega)
          · exact ⟨Finset.mem_preimage.mp hcS, by change k + c.1 < k + b.1; have : c.1 < b.1 := hclt; omega⟩]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨c, _, hc⟩
        exact absurd (congrArg Fin.val hc) (by rw [val_castAddEmb, val_natAddEmb]; omega)), Finset.card_map, Finset.card_map]
    have hdisj : ∀ a : Fin k, Fin.castAddEmb 5 a ≠ Fin.natAddEmb k b := fun a h =>
      absurd (congrArg Fin.val h) (by rw [val_castAddEmb, val_natAddEmb]; omega)
    simp only [cliffordEmbed_ι, extendByZero_single, cliffordRep_ι_single]
    have hS_aux : ∀ S : Finset (Fin (k + 5)),
        (gammaOp false (Fin.natAddEmb k b) (ten f)) S = (signTen (gammaOp false b f)) S ∧
        (gammaOp false (Fin.natAddEmb k b) (signTen f)) S = (ten (gammaOp false b f)) S := fun S => by
      have hmem : Fin.natAddEmb k b ∈ S ↔ b ∈ S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn :=
        Finset.mem_preimage.symm
      have hsq : ((-1 : ℝ) ^ (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn).card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      by_cases hb : Fin.natAddEmb k b ∈ S
      · have h1 : (S.erase (Fin.natAddEmb k b)).preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn =
            S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn := by
          ext a; simp only [Finset.mem_preimage, Finset.mem_erase, and_iff_right_iff_imp]; intro _ heq; exact (hdisj a heq).elim
        have h2 : (S.erase (Fin.natAddEmb k b)).preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn =
            (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn).erase b := by
          ext c; simp only [Finset.mem_preimage, Finset.mem_erase, (Fin.natAddEmb k).injective.ne_iff]
        constructor
        · change flipSign S (Fin.natAddEmb k b) * (if Fin.natAddEmb k b ∈ S then u _ * f _ else _) =
            _ * u _ * (flipSign _ b * (if b ∈ _ then f _ else _))
          rw [hflip S, if_pos hb, if_pos (hmem.mp hb), h1, h2]; ring
        · change flipSign S (Fin.natAddEmb k b) * (if Fin.natAddEmb k b ∈ S then _ * u _ * f _ else _) =
            u _ * (flipSign _ b * (if b ∈ _ then f _ else _))
          rw [hflip S, if_pos hb, if_pos (hmem.mp hb), h1, h2]
          linear_combination flipSign (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn) b *
            u (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) *
            f ((S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn).erase b) * hsq
      · have h1 : (insert (Fin.natAddEmb k b) S).preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn =
            S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn := by
          ext a; simp only [Finset.mem_preimage, Finset.mem_insert, or_iff_right_iff_imp]; intro heq; exact (hdisj a heq).elim
        have h2 : (insert (Fin.natAddEmb k b) S).preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn =
            insert b (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn) := by
          ext c; simp only [Finset.mem_preimage, Finset.mem_insert, (Fin.natAddEmb k).injective.eq_iff]
        constructor
        · change flipSign S (Fin.natAddEmb k b) * (if Fin.natAddEmb k b ∈ S then _ else pinSign false * (u _ * f _)) =
            _ * u _ * (flipSign _ b * (if b ∈ _ then _ else pinSign false * f _))
          rw [hflip S, if_neg hb, if_neg (mt hmem.mpr hb), h1, h2]; ring
        · change flipSign S (Fin.natAddEmb k b) * (if Fin.natAddEmb k b ∈ S then _ else pinSign false * (_ * u _ * f _)) =
            u _ * (flipSign _ b * (if b ∈ _ then _ else pinSign false * f _))
          rw [hflip S, if_neg hb, if_neg (mt hmem.mpr hb), h1, h2]
          linear_combination flipSign (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn) b *
            pinSign false * u (S.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) *
            f (insert b (S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn)) * hsq
    exact ⟨PiLp.ext fun S => (hS_aux S).1, PiLp.ext fun S => (hS_aux S).2⟩
  have hboth : ∀ (x : RealClifford false 5) (f : SpinorSpace 5),
      cliffordRep false (k + 5) (cliffordEmbed (Fin.natAddEmb k) x) (ten f) =
        (1 / 2 : ℝ) • ten (cliffordRep false 5 (x + involute x) f) + (1 / 2 : ℝ) • signTen (cliffordRep false 5 (x - involute x) f) ∧
      cliffordRep false (k + 5) (cliffordEmbed (Fin.natAddEmb k) x) (signTen f) =
        (1 / 2 : ℝ) • signTen (cliffordRep false 5 (x + involute x) f) + (1 / 2 : ℝ) • ten (cliffordRep false 5 (x - involute x) f) := by
    intro x; induction x using CliffordAlgebra.induction with
    | algebraMap r =>
      intro f; simp only [AlgHom.commutes, sub_self, map_zero, LinearMap.zero_apply, smul_zero, add_zero,
        ← two_smul ℝ, map_smul, LinearMap.smul_apply, smul_smul]; norm_num
    | ι v =>
      intro f; have hv : v = ∑ b : Fin 5, v b • Pi.single b (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      simp only [involute_ι, add_neg_cancel, sub_neg_eq_add, ← two_smul ℝ, map_zero, LinearMap.zero_apply, smul_zero,
        zero_add, map_smul, LinearMap.smul_apply, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      rw [hv]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      exact ⟨Finset.sum_congr rfl fun b _ => by rw [(hι b f).1],
             Finset.sum_congr rfl fun b _ => by rw [(hι b f).2]⟩
    | add x y ihx ihy =>
      intro f; simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        (ihx f).1, (ihy f).1, (ihx f).2, (ihy f).2, smul_add, smul_sub]
      exact ⟨by abel, by abel⟩
    | mul x y ihx ihy =>
      intro f; simp only [map_mul, Module.End.mul_apply, (ihy f).1, (ihy f).2, map_add, map_smul,
        (ihx _).1, (ihx _).2, smul_add, smul_smul]
      have h1 : ∀ u v : RealClifford false 5,
          (1 / 4 : ℝ) • ((u + involute u) * (v + involute v) + (u - involute u) * (v - involute v)) =
            (1 / 2 : ℝ) • (u * v + involute u * involute v) := fun u v => by
        rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]; module
      have h2 : ∀ u v : RealClifford false 5,
          (1 / 4 : ℝ) • ((u + involute u) * (v - involute v) + (u - involute u) * (v + involute v)) =
            (1 / 2 : ℝ) • (u * v - involute u * involute v) := fun u v => by
        rw [add_mul, mul_sub, mul_sub, sub_mul, mul_add, mul_add]; module
      have hpull : ∀ (L : SpinorSpace 5 →ₗ[ℝ] SpinorSpace (k + 5)) (c : ℝ) (z : RealClifford false 5),
          c • L (cliffordRep false 5 z f) = L (cliffordRep false 5 (c • z) f) := fun L c z => by simp
      refine ⟨?_, ?_⟩
      · calc _ = (1 / 4 : ℝ) • ten (cliffordRep false 5 ((x + involute x) * (y + involute y) + (x - involute x) * (y - involute y)) f) +
                 (1 / 4 : ℝ) • signTen (cliffordRep false 5 ((x + involute x) * (y - involute y) + (x - involute x) * (y + involute y)) f) := by
              simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, smul_add]; norm_num; abel
          _ = _ := by rw [hpull, hpull, h1, h2]; simp only [map_add, map_sub, map_mul, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply]
      · calc _ = (1 / 4 : ℝ) • signTen (cliffordRep false 5 ((x + involute x) * (y + involute y) + (x - involute x) * (y - involute y)) f) +
                 (1 / 4 : ℝ) • ten (cliffordRep false 5 ((x + involute x) * (y - involute y) + (x - involute x) * (y + involute y)) f) := by
              simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, smul_add]; norm_num; abel
          _ = _ := by rw [hpull, hpull, h1, h2]; simp only [map_add, map_sub, map_mul, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply]
  rw [(hboth a w).1, ha, sub_self, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero, ← two_smul ℝ,
    map_smul, LinearMap.smul_apply, map_smul, smul_smul]; norm_num

lemma spinorTensor5_smul_right {k m m' : ℕ} (hmm' : m ≤ m') (w : SpinorSpace 5) (hw : ‖w‖ = 1)
    (h : SpinGroup 5) (u : RealSpinorSphere k (m + 1)) :
    spinEmbed (Fin.natAddEmb k) h • spinorTensor5 hmm' w hw u =
      spinorTensor5 hmm' (cliffordRep false 5 h.1.1 w) (by rw [norm_cliffordRep_pin false h.1, hw]) u := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  by_cases hj : j.1 < m + 1
  · have hstep := congrArg (fun f : SpinorSpace (k + 5) => f S)
      (cliffordRep_spinorTensor5_right_even h.1.1 h.2 ((EuclideanSpace.equiv _ ℝ).symm fun T => u.1 (⟨j.1, hj⟩, T)) w)
    have hslice : ((EuclideanSpace.equiv (Finset (Fin (k + 5))) ℝ).symm fun T => (spinorTensor5 hmm' w hw u).1 (j, T)) =
        (EuclideanSpace.equiv _ ℝ).symm fun T =>
          u.1 (⟨j.1, hj⟩, T.preimage (Fin.castAddEmb 5) (Fin.castAddEmb 5).injective.injOn) *
            w (T.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn) :=
      PiLp.ext fun _ => by change (if hj' : j.1 < m + 1 then _ else 0) = _; exact dif_pos hj
    change cliffordRep false (k + 5) (cliffordEmbed (Fin.natAddEmb k) h.1.1) _ S = if hj' : j.1 < m + 1 then _ else 0
    rw [dif_pos hj, hslice]; exact hstep
  · have hslice : ((EuclideanSpace.equiv (Finset (Fin (k + 5))) ℝ).symm fun T => (spinorTensor5 hmm' w hw u).1 (j, T)) = 0 :=
      PiLp.ext fun _ => by change (if hj' : j.1 < m + 1 then _ else 0) = 0; exact dif_neg hj
    change cliffordRep false (k + 5) (cliffordEmbed (Fin.natAddEmb k) h.1.1) _ S = if hj' : j.1 < m + 1 then _ else 0
    rw [dif_neg hj, hslice, map_zero]; rfl

lemma spinorTensor5_wittenSpinor5L {k m m' : ℕ} (hmm' : m ≤ m') (u : RealSpinorSphere k (m + 1)) :
    spinorTensor5 hmm' wittenSpinor5L norm_wittenSpinor5L u =
      spinorStepEmbed hmm' (spinorTensorPlus k m u) := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  change (if hj : j.1 < m + 1 then _ else 0) = if hj : j.1 < m + 1 then _ else 0
  by_cases hj : j.1 < m + 1
  · rw [dif_pos hj, dif_pos hj]
    change u.1 (⟨j.1, hj⟩, _) * (if Fin.last 4 ∉ S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn then _ else 0) =
      if Fin.last (k + 4) ∉ S then u.1 (⟨j.1, hj⟩, _) * wittenSpinor4 _ else 0
    have hlast : Fin.last 4 ∈ S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn ↔ Fin.last (k + 4) ∈ S := by
      rw [Finset.mem_preimage]; exact iff_of_eq (congrArg (· ∈ S) (Fin.ext (by rw [val_natAddEmb, Fin.val_last, Fin.val_last])))
    by_cases hL : Fin.last (k + 4) ∉ S
    · rw [if_pos hL, if_pos (mt hlast.mp hL)]
      refine congrArg₂ (· * ·) (congrArg u.1 (Prod.ext rfl ?_)) (congrArg wittenSpinor4 ?_)
      · ext a; dsimp only
        have heq : Fin.castAddEmb 5 a = Fin.castSuccEmb (Fin.castAddEmb 4 a) := Fin.ext rfl
        exact (Finset.mem_preimage.trans (iff_of_eq (congrArg (· ∈ S) heq))).trans
          (Finset.mem_preimage.symm.trans Finset.mem_preimage.symm)
      · ext b; exact ((Finset.mem_preimage.trans Finset.mem_preimage).trans
          (iff_of_eq (congrArg (· ∈ S) (Fin.ext (by change k + b.1 = k + b.1; rfl))))).trans
          (Finset.mem_preimage.symm.trans Finset.mem_preimage.symm)
    · rw [if_neg hL, if_neg (fun h => hL (mt hlast.mpr h)), mul_zero]
  · rw [dif_neg hj, dif_neg hj]

lemma spinorTensor5_wittenSpinor5R {k m m' : ℕ} (hmm' : m ≤ m') (u : RealSpinorSphere k (m + 1)) :
    spinorTensor5 hmm' wittenSpinor5R norm_wittenSpinor5R u =
      spinorTensorPlus (k + 1) m' (spinorStepEmbed hmm' u) := by
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  change (if hj : j.1 < m + 1 then _ else 0) =
    (if hj : j.1 < m + 1 then _ else 0) * wittenSpinor4 _
  by_cases hj : j.1 < m + 1
  · rw [dif_pos hj, dif_pos hj]
    change u.1 (⟨j.1, hj⟩, _) * (if (0 : Fin 5) ∉ S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn then _ else 0) =
      (if Fin.last k ∉ S.preimage (Fin.castAddEmb 4) (Fin.castAddEmb 4).injective.injOn then _ else 0) * wittenSpinor4 _
    have hkmem : (0 : Fin 5) ∈ S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn ↔
        Fin.last k ∈ S.preimage (Fin.castAddEmb 4) (Fin.castAddEmb 4).injective.injOn := by
      rw [Finset.mem_preimage, Finset.mem_preimage]
      exact iff_of_eq (congrArg (· ∈ S) (Fin.ext (by rw [val_natAddEmb, val_castAddEmb, Fin.val_zero, Fin.val_last]; omega)))
    by_cases hk : (0 : Fin 5) ∉ S.preimage (Fin.natAddEmb k) (Fin.natAddEmb k).injective.injOn
    · rw [if_pos hk, if_pos (mt hkmem.mpr hk)]
      refine congrArg₂ (· * ·) (congrArg u.1 (Prod.ext rfl ?_)) (congrArg wittenSpinor4 ?_)
      · ext a; dsimp only
        have heq : Fin.castAddEmb 5 a = Fin.castAddEmb 4 (Fin.castSuccEmb a) := Fin.ext rfl
        exact (Finset.mem_preimage.trans (iff_of_eq (congrArg (· ∈ S) heq))).trans
          (Finset.mem_preimage.symm.trans Finset.mem_preimage.symm)
      · ext b; exact ((Finset.mem_preimage.trans Finset.mem_preimage).trans
          (iff_of_eq (congrArg (· ∈ S) (Fin.ext (by change k + (1 + b.1) = (k + 1) + b.1; omega))))).trans
          Finset.mem_preimage.symm
    · rw [if_neg hk, if_neg (fun h => hk (mt hkmem.mp h)), mul_zero, zero_mul]
  · rw [dif_neg hj, dif_neg hj, zero_mul]

/-- Concrete sanity check: `wittenStepSpinorPath` is a unit spinor at `τ = 1 / 2` and starts at
`colCycleSpin5Adj • wittenSpinor5L`. -/
theorem wittenStepSpinor_sanity :
    ‖wittenStepSpinorPath ⟨1 / 2, by norm_num, by norm_num⟩‖ = 1 ∧
    wittenStepSpinorPath 0 = cliffordRep false 5 colCycleSpin5Adj.1.1 wittenSpinor5L :=
  ⟨norm_wittenStepSpinorPath _, wittenStepSpinorPath_zero⟩

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
