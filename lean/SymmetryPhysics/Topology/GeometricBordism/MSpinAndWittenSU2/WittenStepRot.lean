/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.WittenSU2Spin4Map
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.SOActThomSwap

/-!
# Ambient Row-Shift and Column-Cycle Rotations for `WittenSU2` Stabilization

Provides the explicit `SO(N + 2 + 4(k0 + 1))` row-shift path and `Spin(5)` column-cycle
element comparing the two paths around the `(ℍℙ^n)_+ ∧ MSpin` spectrum-step diagram:

1. **`cycleRotPath` & `rowShiftRotPath`:** continuous path from `1` in `SO(N + 2 + 4(k0 + 1))`
   shifting the `4(k0 + 1)` quaternionic coordinates right by `2` and moving row `N + 4(k0 + 1)`
   to row `N` with sign `+1` on every coordinate (`rowShiftRot_soActVec_snoc`).
2. **`colCycleSpin5` & `colCycleSpin5_conj_sp1`:** product of four `spinPlanarRot`s in `Spin(5)`
   whose `SO(5)` projection is the cyclic permutation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 4 ↦ 0` and whose
   conjugation carries `spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q)` to
   `spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q)`.
3. **`rowShiftRot_blockStiefel`:** aligns the stabilized Whitney-smash frame with the
   Whitney-smash of the stabilized frame.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped BigOperators Classical Quaternion RealInnerProductSpace unitInterval Topology
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.Tangential SymmetryPhysics.Topology.GeometricBordism.Theta
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
  SymmetryPhysics.Topology.GeometricBordism.QuatProj SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

/-! ### 1. Cyclic Planar-Rotation Paths in `SO(N)` and `rowShiftRotPath` -/

private lemma continuous_planarRot_mul {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    Continuous (fun τ : I => planarRot i j hij (τ.1 * (Real.pi / 2))) :=
  (continuous_planarRot i j hij).comp (continuous_subtype_val.mul continuous_const)

/-- Continuous path in `SO(N)` starting at `1` whose endpoint `τ = 1` cycles coordinates
`a, a + 1, ..., a + m` as `v (a + j + 1) = v (a + j)` (`j < m`) and `v a = (-1)^m v (a + m)`. -/
def cycleRotPath (N a : ℕ) : (m : ℕ) → (a + m < N) → C(I, Matrix.specialOrthogonalGroup (Fin N) ℝ)
  | 0, _ => ContinuousMap.const I 1
  | m + 1, h =>
    have hij : (⟨a + m, by omega⟩ : Fin N) ≠ ⟨a + m + 1, h⟩ := fun he => by
      have := congrArg Fin.val he; dsimp at this; omega
    ⟨fun τ => cycleRotPath N a m (by omega) τ * planarRot ⟨a + m, by omega⟩ ⟨a + m + 1, h⟩ hij (τ.1 * (Real.pi / 2)),
      (cycleRotPath N a m (by omega)).continuous.mul (continuous_planarRot_mul _ _ hij)⟩

lemma cycleRotPath_zero (N a : ℕ) : ∀ (m : ℕ) (h : a + m < N), cycleRotPath N a m h 0 = 1
  | 0, _ => rfl
  | m + 1, h => by
    change cycleRotPath N a m (by omega) 0 * planarRot _ _ _ (0 * (Real.pi / 2)) = 1
    rw [cycleRotPath_zero N a m (by omega), zero_mul, planarRot_zero, mul_one]

/-- Endpoint `cycleRotPath N a m h 1 ∈ SO(N)`. -/
def cycleRot (N a m : ℕ) (h : a + m < N) : Matrix.specialOrthogonalGroup (Fin N) ℝ :=
  cycleRotPath N a m h 1

private lemma planarRot_pi_div_two_mulVec {N : ℕ} (i j : Fin N) (hij : i ≠ j) (v : Fin N → ℝ) (r : Fin N) :
    ((planarRot i j hij (Real.pi / 2)).1 *ᵥ v) r =
      if r = i then -v j else if r = j then v i else v r := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∑ s : Fin N, (planarRot i j hij (Real.pi / 2)).1 r s * v s =
      (planarRot i j hij (Real.pi / 2)).1 r i * v i + (planarRot i j hij (Real.pi / 2)).1 r j * v j +
        ∑ s ∈ (Finset.univ.erase j).erase i, (planarRot i j hij (Real.pi / 2)).1 r s * v s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]; ring
  rw [hsplit]
  by_cases hri : r = i
  · subst hri
    have h0 : ∑ s ∈ (Finset.univ.erase j).erase r, (planarRot r j hij (Real.pi / 2)).1 r s * v s = 0 :=
      Finset.sum_eq_zero fun s hs => by
        have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
        have hsj : s ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
        simp [planarRot, planarRotMat, hsr, hsj, hsr.symm, hij]
    rw [h0]; simp [planarRot, planarRotMat, hij.symm]
  · by_cases hrj : r = j
    · subst hrj
      have h0 : ∑ s ∈ (Finset.univ.erase r).erase i, (planarRot i r hij (Real.pi / 2)).1 r s * v s = 0 :=
        Finset.sum_eq_zero fun s hs => by
          have hsi : s ≠ i := (Finset.mem_erase.mp hs).1
          have hsr : s ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
          simp [planarRot, planarRotMat, hsi, hsr, hsr.symm, hij.symm]
      rw [h0]; simp [planarRot, planarRotMat, hij.symm]
    · have hmem : r ∈ (Finset.univ.erase j).erase i :=
        Finset.mem_erase.mpr ⟨hri, Finset.mem_erase.mpr ⟨hrj, Finset.mem_univ r⟩⟩
      have hsum : ∑ s ∈ (Finset.univ.erase j).erase i, (planarRot i j hij (Real.pi / 2)).1 r s * v s = v r := by
        rw [Finset.sum_eq_single r]
        · simp [planarRot, planarRotMat, hri, hrj]
        · intro s _ hsr; simp [planarRot, planarRotMat, hri, hrj, hsr.symm]
        · intro h; exact absurd hmem h
      rw [hsum]; simp [planarRot, planarRotMat, hri, hrj]

lemma cycleRot_mulVec (N a : ℕ) : ∀ (m : ℕ) (h : a + m < N) (v : Fin N → ℝ) (r : Fin N),
    ((cycleRot N a m h).1 *ᵥ v) r =
      if r.1 = a then (-1 : ℝ) ^ m * v ⟨a + m, h⟩
      else if hr : a < r.1 ∧ r.1 ≤ a + m then v ⟨r.1 - 1, by omega⟩
      else v r
  | 0, h, v, r => by
    change ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) r = _; rw [Matrix.one_mulVec]
    by_cases hra : r.1 = a
    · rw [if_pos hra, pow_zero, one_mul]; exact congrArg v (Fin.ext (by simp [hra]))
    · rw [if_neg hra, dif_neg (by omega)]
  | m + 1, h, v, r => by
    have hij : (⟨a + m, by omega⟩ : Fin N) ≠ ⟨a + m + 1, h⟩ := fun he => by
      have := congrArg Fin.val he; dsimp at this; omega
    change (((cycleRot N a m (by omega)).1 * (planarRot ⟨a + m, by omega⟩ ⟨a + m + 1, h⟩ hij (1 * (Real.pi / 2))).1) *ᵥ v) r = _
    rw [one_mul, ← Matrix.mulVec_mulVec, cycleRot_mulVec N a m (by omega)]
    set u : Fin N → ℝ := (planarRot ⟨a + m, by omega⟩ ⟨a + m + 1, h⟩ hij (Real.pi / 2)).1 *ᵥ v
    have hu : ∀ s : Fin N, u s = if s.1 = a + m then -v ⟨a + m + 1, h⟩ else if s.1 = a + m + 1 then v ⟨a + m, by omega⟩ else v s := fun s => by
      dsimp only [u]; rw [planarRot_pi_div_two_mulVec]; simp only [Fin.ext_iff]
    by_cases hra : r.1 = a
    · rw [if_pos hra, if_pos hra, hu ⟨a + m, by omega⟩, if_pos rfl,
        show (⟨a + m + 1, h⟩ : Fin N) = ⟨a + (m + 1), h⟩ from Fin.ext (by dsimp; omega)]; ring
    · rw [if_neg hra, if_neg hra]
      by_cases h1 : a < r.1 ∧ r.1 ≤ a + m
      · rw [dif_pos h1, dif_pos (by omega : a < r.1 ∧ r.1 ≤ a + (m + 1)), hu ⟨r.1 - 1, by omega⟩,
          if_neg (by dsimp; omega), if_neg (by dsimp; omega)]
      · rw [dif_neg h1]
        by_cases h2 : r.1 = a + m + 1
        · rw [dif_pos (by omega : a < r.1 ∧ r.1 ≤ a + (m + 1)), hu r, if_neg (by omega), if_pos h2]
          exact congrArg v (Fin.ext (by dsimp; omega))
        · rw [dif_neg (by omega), hu r, if_neg (by omega), if_neg h2]

/-- Continuous path in `SO(N + 2 + 4 * (k0 + 1))` starting at `1` whose endpoint shifts the
`4 * (k0 + 1)` quaternionic coordinates right by `2` and moves `N + 4 * (k0 + 1) ↦ N`. -/
def rowShiftRotPath (N k0 : ℕ) : C(I, Matrix.specialOrthogonalGroup (Fin (N + 2 + 4 * (k0 + 1))) ℝ) where
  toFun τ :=
    cycleRotPath (N + 2 + 4 * (k0 + 1)) (N + 1) (4 * (k0 + 1)) (by omega) τ *
      cycleRotPath (N + 2 + 4 * (k0 + 1)) N (4 * (k0 + 1)) (by omega) τ
  continuous_toFun :=
    (cycleRotPath (N + 2 + 4 * (k0 + 1)) (N + 1) (4 * (k0 + 1)) (by omega)).continuous.mul
      (cycleRotPath (N + 2 + 4 * (k0 + 1)) N (4 * (k0 + 1)) (by omega)).continuous

lemma rowShiftRotPath_zero (N k0 : ℕ) : rowShiftRotPath N k0 0 = 1 := by
  change cycleRotPath _ _ _ _ 0 * cycleRotPath _ _ _ _ 0 = 1
  rw [cycleRotPath_zero, cycleRotPath_zero, mul_one]

/-- Endpoint `rowShiftRotPath N k0 1 ∈ SO(N + 2 + 4 * (k0 + 1))`. -/
def rowShiftRot (N k0 : ℕ) : Matrix.specialOrthogonalGroup (Fin (N + 2 + 4 * (k0 + 1))) ℝ :=
  rowShiftRotPath N k0 1

lemma rowShiftRot_mulVec (N k0 : ℕ) (v : Fin (N + 2 + 4 * (k0 + 1)) → ℝ) (r : Fin (N + 2 + 4 * (k0 + 1))) :
    ((rowShiftRot N k0).1 *ᵥ v) r =
      if r.1 < N then v r
      else if r.1 = N then v ⟨N + 4 * (k0 + 1), by omega⟩
      else if r.1 = N + 1 then v ⟨N + 4 * (k0 + 1) + 1, by omega⟩
      else v ⟨r.1 - 2, by omega⟩ := by
  have heven : (-1 : ℝ) ^ (4 * (k0 + 1)) = 1 := by
    rw [show 4 * (k0 + 1) = 2 * (2 * (k0 + 1)) by ring, pow_mul]; norm_num
  change (((cycleRot (N + 2 + 4 * (k0 + 1)) (N + 1) (4 * (k0 + 1)) (by omega)).1 *
      (cycleRot (N + 2 + 4 * (k0 + 1)) N (4 * (k0 + 1)) (by omega)).1) *ᵥ v) r = _
  rw [← Matrix.mulVec_mulVec, cycleRot_mulVec (N + 2 + 4 * (k0 + 1)) (N + 1) (4 * (k0 + 1)) (by omega)]
  by_cases hrN : r.1 < N
  · rw [if_pos hrN, if_neg (by omega), dif_neg (by omega), cycleRot_mulVec (N + 2 + 4 * (k0 + 1)) N (4 * (k0 + 1)) (by omega),
      if_neg (by omega), dif_neg (by omega)]
  · rw [if_neg hrN]
    by_cases hreqN : r.1 = N
    · rw [if_pos hreqN, if_neg (by omega), dif_neg (by omega), cycleRot_mulVec (N + 2 + 4 * (k0 + 1)) N (4 * (k0 + 1)) (by omega),
        if_pos hreqN, heven, one_mul]
    · rw [if_neg hreqN]
      by_cases hreqN1 : r.1 = N + 1
      · rw [if_pos hreqN1, if_pos hreqN1, heven, one_mul, cycleRot_mulVec (N + 2 + 4 * (k0 + 1)) N (4 * (k0 + 1)) (by omega),
          if_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
        exact congrArg v (Fin.ext (by dsimp; omega))
      · rw [if_neg hreqN1, if_neg hreqN1, dif_pos (by omega), cycleRot_mulVec (N + 2 + 4 * (k0 + 1)) N (4 * (k0 + 1)) (by omega),
          if_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
        exact congrArg v (Fin.ext (by dsimp; omega))

lemma rowShiftRot_soActVec_snoc (N k0 : ℕ) (v₂ : EuclideanSpace ℝ (Fin N))
    (v₁ : EuclideanSpace ℝ (Fin (4 * (k0 + 1)))) (t : ℝ) :
    let w₂ : EuclideanSpace ℝ (Fin (N + 4 * (k0 + 1))) :=
      (EuclideanSpace.equiv _ ℝ).symm (Fin.addCases (fun i => v₂ i) (fun j => v₁ j))
    let w₁ : EuclideanSpace ℝ (Fin (N + 2 + 4 * (k0 + 1))) :=
      (EuclideanSpace.equiv _ ℝ).symm (Fin.addCases (fun i => snocPad (by omega : N + 1 ≤ N + 2) v₂ t i) (fun j => v₁ j))
    soActVec (rowShiftRot N k0) (snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t) = w₁ := by
  intro w₂ w₁; apply PiLp.ext; intro r
  change ((rowShiftRot N k0).1 *ᵥ (snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t : Fin _ → ℝ)) r = w₁ r
  rw [rowShiftRot_mulVec]
  have hsnoc : ∀ i : Fin (N + 2 + 4 * (k0 + 1)),
      snocPad (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) w₂ t i =
        if hi : i.1 < N then v₂ ⟨i.1, hi⟩
        else if hj : i.1 < N + 4 * (k0 + 1) then v₁ ⟨i.1 - N, by omega⟩
        else if i.1 = N + 4 * (k0 + 1) then t else 0 := fun i => by
    change (if hi1 : i.1 < N + 4 * (k0 + 1) + 1 then
      Fin.snoc (α := fun _ => ℝ) (fun a : Fin (N + 4 * (k0 + 1)) => w₂ a) t ⟨i.1, hi1⟩ else 0) = _
    by_cases hi1 : i.1 < N + 4 * (k0 + 1) + 1
    · rw [dif_pos hi1]; simp only [Fin.snoc]
      by_cases hi2 : i.1 < N + 4 * (k0 + 1)
      · rw [dif_pos hi2]; change w₂ ⟨i.1, hi2⟩ = _
        by_cases hiN : i.1 < N
        · rw [dif_pos hiN]; change Fin.addCases (motive := fun _ => ℝ) (fun a => v₂ a) (fun b => v₁ b) (Fin.castAdd (4 * (k0 + 1)) ⟨i.1, hiN⟩) = _
          exact Fin.addCases_left _
        · rw [dif_neg hiN, dif_pos hi2]
          have heq : (⟨i.1, hi2⟩ : Fin (N + 4 * (k0 + 1))) = Fin.natAdd N ⟨i.1 - N, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]; change Fin.addCases (motive := fun _ => ℝ) (fun a => v₂ a) (fun b => v₁ b) (Fin.natAdd N _) = _
          exact Fin.addCases_right _
      · rw [dif_neg hi2, dif_neg (by omega), dif_neg hi2, if_pos (by omega)]; rfl
    · rw [dif_neg hi1, dif_neg (by omega), dif_neg (by omega), if_neg (by omega)]
  have hw1 : ∀ r' : Fin (N + 2 + 4 * (k0 + 1)), w₁ r' =
      if hr' : r'.1 < N then v₂ ⟨r'.1, hr'⟩ else if r'.1 = N then t
      else if r'.1 = N + 1 then 0 else v₁ ⟨r'.1 - (N + 2), by omega⟩ := fun r' => by
    refine Fin.addCases (fun r₁ => ?_) (fun r₂ => ?_) r'
    · change Fin.addCases (motive := fun _ => ℝ) (fun i => snocPad (by omega : N + 1 ≤ N + 2) v₂ t i) (fun j => v₁ j) (Fin.castAdd _ r₁) = _
      rw [Fin.addCases_left]
      change (if h2 : r₁.1 < N + 1 then Fin.snoc (α := fun _ => ℝ) (fun a : Fin N => v₂ a) t ⟨r₁.1, h2⟩ else 0) = _
      by_cases hN : r₁.1 < N
      · rw [dif_pos (by omega), dif_pos (by simpa using hN)]; simp [Fin.snoc, hN]
      · by_cases hEq : r₁.1 = N
        · rw [dif_pos (by omega), dif_neg (by simpa using hN), if_pos (by simpa using hEq)]; simp [Fin.snoc, hN]
        · rw [dif_neg (by omega), dif_neg (by simpa using hN), if_neg (by simpa using hEq), if_pos (by simp; omega)]
    · change Fin.addCases (motive := fun _ => ℝ) (fun i => snocPad (by omega : N + 1 ≤ N + 2) v₂ t i) (fun j => v₁ j) (Fin.natAdd _ r₂) = _
      rw [Fin.addCases_right, dif_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
      exact congrArg v₁ (Fin.ext (by simp))
  rw [hw1 r]
  by_cases hrN : r.1 < N
  · rw [if_pos hrN, dif_pos hrN, hsnoc r, dif_pos hrN]
  · rw [if_neg hrN, dif_neg hrN]
    by_cases hreqN : r.1 = N
    · rw [if_pos hreqN, if_pos hreqN, hsnoc ⟨N + 4 * (k0 + 1), by omega⟩,
        dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), if_pos rfl]
    · rw [if_neg hreqN, if_neg hreqN]
      by_cases hreqN1 : r.1 = N + 1
      · rw [if_pos hreqN1, if_pos hreqN1, hsnoc ⟨N + 4 * (k0 + 1) + 1, by omega⟩,
          dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), if_neg (by dsimp; omega)]
      · rw [if_neg hreqN1, if_neg hreqN1, hsnoc ⟨r.1 - 2, by omega⟩,
          dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
        exact congrArg v₁ (Fin.ext (by dsimp; omega))

/-! ### 2. Column-Cycle Element `colCycleSpin5 ∈ Spin(5)` and `Sp(1)` Conjugation -/

/-- Element of `Spin(5)` projecting to the cyclic permutation `0 ↦ 1 ↦ 2 ↦ 3 ↦ 4 ↦ 0` in `SO(5)`. -/
def colCycleSpin5 : SpinGroup 5 :=
  spinPlanarRot 5 0 1 (by decide) (Real.pi / 2) *
  spinPlanarRot 5 1 2 (by decide) (Real.pi / 2) *
  spinPlanarRot 5 2 3 (by decide) (Real.pi / 2) *
  spinPlanarRot 5 3 4 (by decide) (Real.pi / 2)

lemma spinToSO_colCycleSpin5 : spinToSO 5 colCycleSpin5 = cycleRot 5 0 4 (by decide) := by
  simp only [colCycleSpin5, map_mul, spinToSO_spinPlanarRot, cycleRot, cycleRotPath, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, one_mul, Set.Icc.coe_one, one_mul]
  rfl

lemma spinToSO_colCycleSpin5_entry (a b : Fin 5) :
    (spinToSO 5 colCycleSpin5).1 a b =
      if a = 0 then (if b = 4 then 1 else 0)
      else if a = 1 then (if b = 0 then 1 else 0)
      else if a = 2 then (if b = 1 then 1 else 0)
      else if a = 3 then (if b = 2 then 1 else 0)
      else (if b = 3 then 1 else 0) := by
  have hcol := cycleRot_mulVec 5 0 4 (by decide) (Pi.single (M := fun _ : Fin 5 => ℝ) b 1) a
  have hL : ((cycleRot 5 0 4 (by decide)).1 *ᵥ Pi.single (M := fun _ : Fin 5 => ℝ) b 1) a =
      (spinToSO 5 colCycleSpin5).1 a b := by
    rw [spinToSO_colCycleSpin5, Matrix.mulVec, dotProduct, Finset.sum_eq_single b]
    · simp
    · intro r _ hrb; simp [Pi.single_eq_of_ne hrb]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [← hL, hcol]; fin_cases a <;> fin_cases b <;> (simp [Fin.ext_iff]; try norm_num)

/-- Every unit quaternion `q ∈ Sp(1)` admits a square root `r ∈ Sp(1)` with `r * r = q`. -/
private lemma unitQuat_exists_sq (q : UnitQuat) : ∃ r : UnitQuat, r * r = q := by
  have hnsq_eq : ∀ z : ℍ, ‖z‖ ^ 2 = z.re ^ 2 + z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 := fun z => by
    rw [← Quaternion.linearIsometryEquivTuple.norm_map, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]; rfl
  by_cases hq : q.1 = -1
  · let qi : ℍ := ⟨0, 1, 0, 0⟩
    have hqi : ‖qi‖ = 1 := by
      have h := hnsq_eq qi; change ‖qi‖ ^ 2 = (0 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 at h; nlinarith [norm_nonneg qi]
    refine ⟨⟨qi, by rw [mem_sphere_zero_iff_norm]; exact hqi⟩, Subtype.ext ?_⟩
    rw [hq]; apply Quaternion.ext <;> (simp; dsimp [qi]; norm_num)
  · have hne : (1 : ℍ) + q.1 ≠ 0 := fun h => hq (eq_neg_of_add_eq_zero_right h)
    have hqre : q.1.re ^ 2 + q.1.imI ^ 2 + q.1.imJ ^ 2 + q.1.imK ^ 2 = 1 := by
      have h := hnsq_eq q.1; rw [norm_eq_of_mem_sphere q, one_pow] at h; linarith
    have hnsq : ‖(1 : ℍ) + q.1‖ ^ 2 = 2 * (1 + q.1.re) := by
      have h := hnsq_eq ((1 : ℍ) + q.1)
      have hre : ((1 : ℍ) + q.1).re = 1 + q.1.re := rfl
      have hi : ((1 : ℍ) + q.1).imI = q.1.imI := by simp
      have hj : ((1 : ℍ) + q.1).imJ = q.1.imJ := by simp
      have hk : ((1 : ℍ) + q.1).imK = q.1.imK := by simp
      rw [hre, hi, hj, hk] at h; linarith
    have hpos : 0 < ‖(1 : ℍ) + q.1‖ := norm_pos_iff.mpr hne
    refine ⟨⟨‖(1 : ℍ) + q.1‖⁻¹ • ((1 : ℍ) + q.1), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']⟩, ?_⟩
    apply Subtype.ext
    change (‖(1 : ℍ) + q.1‖⁻¹ • ((1 : ℍ) + q.1)) * (‖(1 : ℍ) + q.1‖⁻¹ • ((1 : ℍ) + q.1)) = q.1
    rw [smul_mul_smul_comm, ← mul_inv, ← sq, hnsq]
    have h1 : 1 + q.1.re ≠ 0 := by nlinarith [sq_pos_of_pos hpos]
    apply Quaternion.ext <;> (simp; field_simp [h1]; nlinarith [hqre])

private lemma spinToSO_colCycleSpin5_conj_sp1 (w : UnitQuat) :
    spinToSO 5 (colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 w) * colCycleSpin5⁻¹ *
      (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 w))⁻¹) = 1 := by
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, map_inv]
  apply Subtype.ext; ext a b
  have hmul_inv : ((spinToSO 5 colCycleSpin5)⁻¹).1 = (spinToSO 5 colCycleSpin5).1ᵀ := by
    have h1 : (spinToSO 5 colCycleSpin5).1 * ((spinToSO 5 colCycleSpin5)⁻¹).1 = 1 :=
      congrArg Subtype.val (mul_inv_cancel (spinToSO 5 colCycleSpin5))
    calc ((spinToSO 5 colCycleSpin5)⁻¹).1
        = ((spinToSO 5 colCycleSpin5).1ᵀ * (spinToSO 5 colCycleSpin5).1) * ((spinToSO 5 colCycleSpin5)⁻¹).1 := by
            rw [(Matrix.mem_orthogonalGroup_iff' (Fin 5) ℝ).mp (spinToSO 5 colCycleSpin5).2.1, Matrix.one_mul]
      _ = (spinToSO 5 colCycleSpin5).1ᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  set M := (spinToSO 5 colCycleSpin5).1
  set A := (spinToSO 5 (spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 w))).1
  set B := (spinToSO 5 (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 w))).1
  let cyc : Fin 5 → Fin 5 := fun x => if x = 0 then 4 else ⟨x.1 - 1, by omega⟩
  have hM : ∀ x y : Fin 5, M x y = if y = cyc x then 1 else 0 := fun x y => by
    change (spinToSO 5 colCycleSpin5).1 x y = _; rw [spinToSO_colCycleSpin5_entry]
    fin_cases x <;> fin_cases y <;> simp [cyc]
  have hconj : ((M * A) * ((spinToSO 5 colCycleSpin5)⁻¹).1) a b = A (cyc a) (cyc b) := by
    rw [hmul_inv, Matrix.mul_apply, Finset.sum_eq_single (cyc b)]
    · rw [Matrix.transpose_apply, hM, if_pos rfl, mul_one, Matrix.mul_apply, Finset.sum_eq_single (cyc a)]
      · rw [hM, if_pos rfl, one_mul]
      · intro r _ hra; rw [hM, if_neg hra, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r _ hrb; rw [Matrix.transpose_apply, hM, if_neg hrb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ((M * A) * ((spinToSO 5 colCycleSpin5)⁻¹).1) a b = B a b
  rw [hconj]; dsimp only [A, B]
  have h4nm : (4 : Fin 5) ∉ Set.range (Fin.castAddEmb 1 : Fin 4 ↪ Fin 5) := by
    rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; change i.1 = 4 at hv; omega
  have h0nm : (0 : Fin 5) ∉ Set.range (Fin.natAddEmb 1 : Fin 4 ↪ Fin 5) := by
    rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; change 1 + i.1 = 0 at hv; omega
  by_cases ha : a = 0
  · subst ha; have hcyc0 : cyc 0 = 4 := rfl; rw [hcyc0]
    by_cases hb : b = 0
    · subst hb; rw [hcyc0, spinToSO_spinEmbed_apply_notMem_right _ _ _ h4nm,
        spinToSO_spinEmbed_apply_notMem_right _ _ _ h0nm]; simp
    · have hb' : b = Fin.natAddEmb 1 (⟨b.1 - 1, by omega⟩ : Fin 4) := Fin.ext (by
        have hbn : b.1 ≠ 0 := fun h => hb (Fin.ext h); change b.1 = 1 + (b.1 - 1); omega)
      have hcycb : cyc b = Fin.castAddEmb 1 (⟨b.1 - 1, by omega⟩ : Fin 4) := Fin.ext (by simp [cyc, hb, Fin.castAddEmb])
      rw [hcycb]; conv_rhs => rw [hb']
      exact (spinToSO_spinEmbed_apply_notMem_left (Fin.castAddEmb 1) (sp1ToSpin4 w) h4nm _).trans
        (spinToSO_spinEmbed_apply_notMem_left (Fin.natAddEmb 1) (sp1ToSpin4 w) h0nm _).symm
  · by_cases hb : b = 0
    · subst hb; have hcyc0 : cyc 0 = 4 := rfl; rw [hcyc0]
      have hcyca : cyc a ≠ 4 := fun h => by
        have hv := congrArg Fin.val h; simp [cyc, ha] at hv; omega
      rw [spinToSO_spinEmbed_apply_notMem_right _ _ _ h4nm,
        spinToSO_spinEmbed_apply_notMem_right _ _ _ h0nm, if_neg hcyca, if_neg ha]
    · have ha' : a = Fin.natAddEmb 1 (⟨a.1 - 1, by omega⟩ : Fin 4) := Fin.ext (by
        have han : a.1 ≠ 0 := fun h => ha (Fin.ext h); change a.1 = 1 + (a.1 - 1); omega)
      have hb' : b = Fin.natAddEmb 1 (⟨b.1 - 1, by omega⟩ : Fin 4) := Fin.ext (by
        have hbn : b.1 ≠ 0 := fun h => hb (Fin.ext h); change b.1 = 1 + (b.1 - 1); omega)
      have hcyca : cyc a = Fin.castAddEmb 1 (⟨a.1 - 1, by omega⟩ : Fin 4) := Fin.ext (by simp [cyc, ha, Fin.castAddEmb])
      have hcycb : cyc b = Fin.castAddEmb 1 (⟨b.1 - 1, by omega⟩ : Fin 4) := Fin.ext (by simp [cyc, hb, Fin.castAddEmb])
      rw [hcyca, hcycb]; conv_rhs => rw [ha', hb']
      exact (spinToSO_spinEmbed_apply_mem (Fin.castAddEmb 1) (sp1ToSpin4 w) _ _).trans
        (spinToSO_spinEmbed_apply_mem (Fin.natAddEmb 1) (sp1ToSpin4 w) _ _).symm

lemma colCycleSpin5_conj_sp1 (q : UnitQuat) :
    colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 q) * colCycleSpin5⁻¹ =
      spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 q) := by
  have hmul : ∀ u v : UnitQuat, sp1ToSpin4 (u * v) = sp1ToSpin4 u * sp1ToSpin4 v :=
    fun u v => sp1ToSpin4_mul u v
  have hsp1_one : sp1ToSpin4 1 = 1 := by
    have h := hmul 1 1; rw [mul_one] at h
    exact mul_left_cancel (a := sp1ToSpin4 1) (h.symm.trans (mul_one _).symm)
  let φ : UnitQuat →* SpinGroup 5 :=
    { toFun := fun u => colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 u) * colCycleSpin5⁻¹ *
        (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 u))⁻¹
      map_one' := by simp [hsp1_one]
      map_mul' := fun u v => by
        have hcent : ∀ z : SpinGroup 5, spinToSO 5 z = 1 → ∀ y : SpinGroup 5, z * y = y * z := fun z hz y => by
          rcases (spinToSO_eq_one_iff z).mp hz with rfl | rfl
          · simp
          · exact Subtype.ext (Subtype.ext (by change (-1 : RealClifford false 5) * y.1.1 = y.1.1 * (-1); simp))
        have hfv := hcent _ (spinToSO_colCycleSpin5_conj_sp1 v) (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 u))⁻¹
        calc colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 (u * v)) * colCycleSpin5⁻¹ *
                (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 (u * v)))⁻¹
            = (colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 u) * colCycleSpin5⁻¹) *
                ((colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 v) * colCycleSpin5⁻¹) *
                  (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 v))⁻¹) *
                (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 u))⁻¹ := by
              rw [hmul, map_mul, map_mul, _root_.mul_inv_rev]; simp only [mul_assoc, inv_mul_cancel_left]
          _ = (colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 u) * colCycleSpin5⁻¹) *
                ((spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 u))⁻¹ *
                  ((colCycleSpin5 * spinEmbed (Fin.castAddEmb 1) (sp1ToSpin4 v) * colCycleSpin5⁻¹) *
                    (spinEmbed (Fin.natAddEmb 1) (sp1ToSpin4 v))⁻¹)) := by rw [mul_assoc, ← hfv]
          _ = _ := by simp only [mul_assoc] }
  obtain ⟨r, rfl⟩ := unitQuat_exists_sq q
  have h1 : φ (r * r) = 1 := by
    rw [map_mul]
    rcases (spinToSO_eq_one_iff (φ r)).mp (spinToSO_colCycleSpin5_conj_sp1 r) with h | h
    · rw [h, one_mul]
    · rw [h]; exact Subtype.ext (Subtype.ext (by change (-1 : RealClifford false 5) * (-1) = 1; simp))
  exact mul_inv_eq_one.mp h1

/-! ### 3. Frame Alignment `rowShiftRot_blockStiefel` -/

private lemma stabilizeStiefel_apply {k N N' : ℕ} (hNN' : N + 1 ≤ N') (F : Stiefel k N)
    (i : Fin N') (a : Fin (k + 1)) :
    (stabilizeStiefel hNN' F).1 i a =
      if ha : a.1 < k then if hi : i.1 < N then F.1 ⟨i.1, hi⟩ ⟨a.1, ha⟩ else 0
      else if i.1 = N then 1 else 0 := by
  change Fin.lastCases (motive := fun _ => ℝ) (if i.1 = N then 1 else 0)
    (fun a' => if hi : i.1 < N then F.1 ⟨i.1, hi⟩ a' else 0) a = _
  refine Fin.lastCases (by simp) (fun a' => by simp [a'.2]) a

private lemma blockStiefel_apply {k₁ N₁ N₂ : ℕ} (F₁ : Stiefel k₁ N₁) (F₂ : Stiefel 4 N₂)
    (i : Fin (N₁ + N₂)) (a : Fin (k₁ + 4)) :
    (blockStiefel F₁ F₂).1 i a =
      if hi : i.1 < N₁ then if ha : a.1 < k₁ then F₁.1 ⟨i.1, hi⟩ ⟨a.1, ha⟩ else 0
      else if ha : a.1 < k₁ then 0 else F₂.1 ⟨i.1 - N₁, by omega⟩ ⟨a.1 - k₁, by omega⟩ := by
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a
  · simp only [blockStiefel, Matrix.of_apply, Fin.addCases_left, Fin.val_castAdd, i₁.2, a₁.2, ↓reduceDIte]
  · simp only [blockStiefel, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
      Fin.val_natAdd, i₁.2, show ¬ (k₁ + a₂.1 < k₁) by omega, ↓reduceDIte]
  · simp only [blockStiefel, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left, Fin.val_castAdd,
      Fin.val_natAdd, show ¬ (N₁ + i₂.1 < N₁) by omega, a₁.2, ↓reduceDIte]
  · simp only [blockStiefel, Matrix.of_apply, Fin.addCases_right, Fin.val_natAdd,
      show ¬ (N₁ + i₂.1 < N₁) by omega, show ¬ (k₁ + a₂.1 < k₁) by omega, ↓reduceDIte,
      Nat.add_sub_cancel_left]

lemma rowShiftRot_blockStiefel (k N k0 : ℕ) (F : Stiefel k N) (z : QuatSphere k0) (g5 : SpinGroup 5)
    (hg5 : spinToSO 5 g5 = spinToSO 5 colCycleSpin5) :
    soToOrthogonal (k + 5) (spinToSO (k + 5) (spinEmbed (Fin.natAddEmb k) g5)) •
      stiefelLeftMul (rowShiftRot N k0)
        (stabilizeStiefel (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) (blockStiefel F (quatFrame k0 z))) =
      blockStiefel (stabilizeStiefel (by omega : N + 1 ≤ N + 2) F) (quatFrame k0 z) := by
  have h5entry : ∀ (x y : Fin (k + 5)),
      (spinToSO (k + 5) (spinEmbed (Fin.natAddEmb k) g5)).1 x y =
        if hx : x.1 < k then (if x = y then 1 else 0)
        else if hy : y.1 < k then 0
        else (spinToSO 5 colCycleSpin5).1 ⟨x.1 - k, by omega⟩ ⟨y.1 - k, by omega⟩ := fun x y => by
    by_cases hy : y.1 < k
    · have hnm : y ∉ Set.range (Fin.natAddEmb k : Fin 5 ↪ Fin (k + 5)) := by
        rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj
        change k + j.1 = y.1 at hv; omega
      rw [spinToSO_spinEmbed_apply_notMem_right (Fin.natAddEmb k) g5 x hnm]
      by_cases hx : x.1 < k
      · rw [dif_pos hx]
      · rw [dif_neg hx, dif_pos hy, if_neg (fun h : x = y => hx (h ▸ hy))]
    · by_cases hx : x.1 < k
      · have hnm : x ∉ Set.range (Fin.natAddEmb k : Fin 5 ↪ Fin (k + 5)) := by
          rintro ⟨j, hj⟩; have hv := congrArg Fin.val hj
          change k + j.1 = x.1 at hv; omega
        have hy' : y = Fin.natAddEmb k ⟨y.1 - k, by omega⟩ := Fin.ext (by
          change y.1 = k + (y.1 - k); omega)
        have hxy : x ≠ y := fun h => hy (h ▸ hx)
        rw [dif_pos hx, if_neg hxy, hy', spinToSO_spinEmbed_apply_notMem_left (Fin.natAddEmb k) g5 hnm]
      · rw [dif_neg hx, dif_neg hy]
        have hx' : x = Fin.natAddEmb k ⟨x.1 - k, by omega⟩ := Fin.ext (by
          change x.1 = k + (x.1 - k); omega)
        have hy' : y = Fin.natAddEmb k ⟨y.1 - k, by omega⟩ := Fin.ext (by
          change y.1 = k + (y.1 - k); omega)
        have hmem := spinToSO_spinEmbed_apply_mem (Fin.natAddEmb k) g5 ⟨x.1 - k, by omega⟩ ⟨y.1 - k, by omega⟩
        rw [← hx', ← hy', hg5] at hmem; exact hmem
  apply Subtype.ext; ext i a
  set M_left : Matrix (Fin (N + 2 + 4 * (k0 + 1))) (Fin (k + 5)) ℝ :=
    (rowShiftRot N k0).1 * (stabilizeStiefel (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) (blockStiefel F (quatFrame k0 z))).1
  change (M_left * (spinToSO (k + 5) (spinEmbed (Fin.natAddEmb k) g5)).1ᵀ) i a =
    (blockStiefel (stabilizeStiefel (by omega : N + 1 ≤ N + 2) F) (quatFrame k0 z)).1 i a
  have hcol : ∀ (b : Fin (k + 5)), M_left i b =
      if hb : b.1 < k then (if hi : i.1 < N then F.1 ⟨i.1, hi⟩ ⟨b.1, hb⟩ else 0)
      else if hb4 : b.1 < k + 4 then (if hi : N + 2 ≤ i.1 then (quatFrame k0 z).1 ⟨i.1 - (N + 2), by omega⟩ ⟨b.1 - k, by omega⟩ else 0)
      else (if i.1 = N then 1 else 0) := fun b => by
    change ((rowShiftRot N k0).1 *ᵥ fun r => (stabilizeStiefel _ (blockStiefel F (quatFrame k0 z))).1 r b) i = _
    rw [rowShiftRot_mulVec]
    have hst : ∀ (r : Fin (N + 2 + 4 * (k0 + 1))),
        (stabilizeStiefel (by omega : N + 4 * (k0 + 1) + 1 ≤ N + 2 + 4 * (k0 + 1)) (blockStiefel F (quatFrame k0 z))).1 r b =
          if hb : b.1 < k then (if hr : r.1 < N then F.1 ⟨r.1, hr⟩ ⟨b.1, hb⟩ else 0)
          else if hb4 : b.1 < k + 4 then (if hr : N ≤ r.1 ∧ r.1 < N + 4 * (k0 + 1) then (quatFrame k0 z).1 ⟨r.1 - N, by omega⟩ ⟨b.1 - k, by omega⟩ else 0)
          else (if r.1 = N + 4 * (k0 + 1) then 1 else 0) := fun r => by
      rw [stabilizeStiefel_apply]
      by_cases hb4 : b.1 < k + 4
      · rw [dif_pos hb4]
        by_cases hb : b.1 < k
        · rw [dif_pos hb]
          by_cases hrN : r.1 < N
          · rw [dif_pos (by omega), dif_pos hrN, blockStiefel_apply, dif_pos hrN, dif_pos hb]
          · rw [dif_neg hrN]; by_cases hr2 : r.1 < N + 4 * (k0 + 1)
            · rw [dif_pos hr2, blockStiefel_apply, dif_neg hrN, dif_pos hb]
            · rw [dif_neg hr2]
        · rw [dif_neg hb, dif_pos hb4]
          by_cases hr : N ≤ r.1 ∧ r.1 < N + 4 * (k0 + 1)
          · rw [dif_pos hr.2, dif_pos hr, blockStiefel_apply, dif_neg (by dsimp; omega), dif_neg hb]
          · rw [dif_neg hr]; by_cases hr2 : r.1 < N + 4 * (k0 + 1)
            · rw [dif_pos hr2, blockStiefel_apply, dif_pos (by dsimp; omega), dif_neg hb]
            · rw [dif_neg hr2]
      · rw [dif_neg hb4, dif_neg (by omega), dif_neg hb4]
    by_cases hiN : i.1 < N
    · rw [if_pos hiN, hst i]; by_cases hb : b.1 < k
      · simp [hb, hiN]
      · by_cases hb4 : b.1 < k + 4 <;> simp [hb, hb4, show ¬ (N ≤ i.1 ∧ i.1 < N + 4 * (k0 + 1)) by omega,
          show ¬ (N + 2 ≤ i.1) by omega, show i.1 ≠ N by omega, show i.1 ≠ N + 4 * (k0 + 1) by omega]
    · rw [if_neg hiN]; by_cases hiEqN : i.1 = N
      · rw [if_pos hiEqN, hst ⟨N + 4 * (k0 + 1), by omega⟩]; by_cases hb : b.1 < k
        · simp [hb, hiN, show ¬ (N + 4 * (k0 + 1) < N) by omega]
        · by_cases hb4 : b.1 < k + 4 <;> simp [hb, hb4, hiEqN, show ¬ (N + 2 ≤ N) by omega]
      · rw [if_neg hiEqN]; by_cases hiEqN1 : i.1 = N + 1
        · rw [if_pos hiEqN1, hst ⟨N + 4 * (k0 + 1) + 1, by omega⟩]; by_cases hb : b.1 < k
          · simp [hb, hiN, show ¬ (N + 4 * (k0 + 1) + 1 < N) by omega]
          · by_cases hb4 : b.1 < k + 4 <;> simp [hb, hb4, hiEqN, show ¬ (N + 2 ≤ i.1) by omega]
        · rw [if_neg hiEqN1, hst ⟨i.1 - 2, by omega⟩]; by_cases hb : b.1 < k
          · simp [hb, hiN, show ¬ (i.1 - 2 < N) by omega]
          · by_cases hb4 : b.1 < k + 4
            · have hi2 := i.2
              simp only [dif_neg hb, dif_pos hb4,
                dif_pos (show N ≤ i.1 - 2 ∧ i.1 - 2 < N + 4 * (k0 + 1) by omega),
                dif_pos (show N + 2 ≤ i.1 by omega)]
              exact congrArg₂ (quatFrame k0 z).1 (Fin.ext (by dsimp; omega)) rfl
            · simp [hb, hb4, hiEqN, show i.1 - 2 ≠ N + 4 * (k0 + 1) by omega]
  rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, hcol, h5entry]
  have hRHS : (blockStiefel (stabilizeStiefel (by omega : N + 1 ≤ N + 2) F) (quatFrame k0 z)).1 i a =
      if ha : a.1 < k then (if hi : i.1 < N then F.1 ⟨i.1, hi⟩ ⟨a.1, ha⟩ else 0)
      else if a.1 = k then (if i.1 = N then 1 else 0)
      else (if hi : N + 2 ≤ i.1 then (quatFrame k0 z).1 ⟨i.1 - (N + 2), by omega⟩ ⟨a.1 - (k + 1), by omega⟩ else 0) := by
    rw [blockStiefel_apply]
    by_cases ha : a.1 < k
    · rw [dif_pos ha]
      by_cases hi : i.1 < N + 2
      · rw [dif_pos hi, dif_pos (by omega), stabilizeStiefel_apply, dif_pos ha]
      · rw [dif_neg hi, dif_pos (by omega), dif_neg (by omega)]
    · rw [dif_neg ha]; by_cases haEq : a.1 = k
      · rw [if_pos haEq]
        by_cases hi : i.1 < N + 2
        · rw [dif_pos hi, dif_pos (by omega), stabilizeStiefel_apply, dif_neg ha]
        · rw [dif_neg hi, dif_pos (by omega), if_neg (by omega)]
      · rw [if_neg haEq]
        by_cases hi : N + 2 ≤ i.1
        · rw [dif_neg (by omega), dif_neg (by omega), dif_pos hi]
        · rw [dif_pos (by omega), dif_neg (by omega), dif_neg hi]
  rw [hRHS]
  by_cases ha : a.1 < k
  · simp_rw [dif_pos ha]; rw [Finset.sum_eq_single a]
    · simp [ha]
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  · simp_rw [dif_neg ha]
    by_cases haEq : a.1 = k
    · rw [if_pos haEq, Finset.sum_eq_single (⟨k + 4, by omega⟩ : Fin (k + 5))]
      · simp only [dif_neg (show ¬ ((⟨k + 4, by omega⟩ : Fin (k + 5)).1 < k) by dsimp; omega),
          dif_neg (show ¬ ((⟨k + 4, by omega⟩ : Fin (k + 5)).1 < k + 4) by dsimp; omega)]
        rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 0 from Fin.ext (by dsimp; omega),
          show (⟨(⟨k + 4, by omega⟩ : Fin (k + 5)).1 - k, by omega⟩ : Fin 5) = 4 from Fin.ext (by dsimp; omega),
          spinToSO_colCycleSpin5_entry]; simp
      · intro b _ hne
        have hne' : b.1 ≠ k + 4 := fun h => hne (Fin.ext h)
        by_cases hb : b.1 < k
        · simp [hb]
        · simp only [dif_neg hb]
          rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 0 from Fin.ext (by dsimp; omega),
            spinToSO_colCycleSpin5_entry]
          have h4 : (⟨b.1 - k, by omega⟩ : Fin 5) ≠ 4 := fun h => hne' (by have := congrArg Fin.val h; dsimp at this; omega)
          simp [h4]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg haEq, Finset.sum_eq_single (⟨a.1 - 1, by omega⟩ : Fin (k + 5))]
      · simp only [dif_neg (show ¬ (a.1 - 1 < k) by omega), dif_pos (show a.1 - 1 < k + 4 by omega)]
        have h1 : (spinToSO 5 colCycleSpin5).1 ⟨a.1 - k, by omega⟩ ⟨a.1 - 1 - k, by omega⟩ = 1 := by
          have hcases : a.1 - k = 1 ∨ a.1 - k = 2 ∨ a.1 - k = 3 ∨ a.1 - k = 4 := by omega
          rcases hcases with h | h | h | h
          · rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 1 from Fin.ext h, show (⟨a.1 - 1 - k, by omega⟩ : Fin 5) = 0 from Fin.ext (by dsimp; omega), spinToSO_colCycleSpin5_entry]; simp
          · rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 2 from Fin.ext h, show (⟨a.1 - 1 - k, by omega⟩ : Fin 5) = 1 from Fin.ext (by dsimp; omega), spinToSO_colCycleSpin5_entry]; simp
          · rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 3 from Fin.ext h, show (⟨a.1 - 1 - k, by omega⟩ : Fin 5) = 2 from Fin.ext (by dsimp; omega), spinToSO_colCycleSpin5_entry]; simp
          · rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 4 from Fin.ext h, show (⟨a.1 - 1 - k, by omega⟩ : Fin 5) = 3 from Fin.ext (by dsimp; omega), spinToSO_colCycleSpin5_entry]; simp
        rw [h1, mul_one]; by_cases hi : N + 2 ≤ i.1
        · simp only [dif_pos hi]; exact congrArg₂ (quatFrame k0 z).1 rfl (Fin.ext (by dsimp; omega))
        · simp only [dif_neg hi]
      · intro b _ hne
        have hne' : b.1 ≠ a.1 - 1 := fun h => hne (Fin.ext h)
        by_cases hb : b.1 < k
        · simp [hb]
        · simp only [dif_neg hb]
          have h0 : (spinToSO 5 colCycleSpin5).1 ⟨a.1 - k, by omega⟩ ⟨b.1 - k, by omega⟩ = 0 := by
            have hcases : a.1 - k = 1 ∨ a.1 - k = 2 ∨ a.1 - k = 3 ∨ a.1 - k = 4 := by omega
            rcases hcases with h | h | h | h
            · rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 1 from Fin.ext h, spinToSO_colCycleSpin5_entry]
              have : (⟨b.1 - k, by omega⟩ : Fin 5) ≠ 0 := fun he => hne' (by have := congrArg Fin.val he; dsimp at this; omega)
              simp [this]
            · rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 2 from Fin.ext h, spinToSO_colCycleSpin5_entry]
              have : (⟨b.1 - k, by omega⟩ : Fin 5) ≠ 1 := fun he => hne' (by have := congrArg Fin.val he; dsimp at this; omega)
              simp [this]
            · rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 3 from Fin.ext h, spinToSO_colCycleSpin5_entry]
              have : (⟨b.1 - k, by omega⟩ : Fin 5) ≠ 2 := fun he => hne' (by have := congrArg Fin.val he; dsimp at this; omega)
              simp [this]
            · rw [show (⟨a.1 - k, by omega⟩ : Fin 5) = 4 from Fin.ext h, spinToSO_colCycleSpin5_entry]
              have : (⟨b.1 - k, by omega⟩ : Fin 5) ≠ 3 := fun he => hne' (by have := congrArg Fin.val he; dsimp at this; omega)
              simp [this]
          rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete sanity check: `rowShiftRotPath 10 1 0 = 1` and `colCycleSpin5` maps `e_4 ↦ e_0`. -/
theorem wittenStepRot_sanity :
    rowShiftRotPath 10 1 0 = 1 ∧ (spinToSO 5 colCycleSpin5).1 0 4 = 1 :=
  ⟨rowShiftRotPath_zero 10 1, by rw [spinToSO_colCycleSpin5_entry]; simp⟩

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
