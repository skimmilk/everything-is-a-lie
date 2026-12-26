/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinSpectrum

/-!
# The Explicit `Sp(1) → Spin(4)` Inclusion and Chiral Spinor Embedding

Constructs the algebraic and representation-theoretic core of the Witten `SU(2)` anomaly map:

1. **`sp1ToSpin4 : UnitQuat → SpinGroup 4`:** explicit continuous multiplicative lift of left
   quaternionic multiplication `q ↦ (x ↦ q * x)` via `p_+ + p_- (a + b e₀e₁ + c e₀e₂ + d e₀e₃)`
   with `p_± = (1 ± e₀e₁e₂e₃) / 2`.
2. **`wittenSpinor4 : SpinorSpace 4`:** chiral unit spinor `‖p_+ • e_∅‖⁻¹ • (p_+ • e_∅)` fixed
   by the entire subgroup `sp1ToSpin4 (UnitQuat) ⊆ SpinGroup 4`.
3. **`spinorTensorPlus (k m : ℕ)`:** continuous `Spin(k)`-equivariant and `Sp(1)`-invariant
   embedding `RealSpinorSphere k (m + 1) → RealSpinorSphere (k + 4) (m + 1)` given by
   `u ↦ u ⊗ wittenSpinor4`.
-/

noncomputable section

open Matrix Set Metric Topology CliffordAlgebra Function
open scoped BigOperators Classical Quaternion RealInnerProductSpace
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.QuatProj

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

/-! ### Part 1: Clifford Relations in `Cl_{0,4}` and `sp1ToSpin4` -/

private abbrev e4 (i : Fin 4) : RealClifford false 4 :=
  ι (euclidQuadForm (pinSign false) 4) (Pi.single (M := fun _ : Fin 4 => ℝ) i 1)

private lemma e4_sq (i : Fin 4) : e4 i * e4 i = -1 := by
  rw [e4, CliffordAlgebra.ι_sq_scalar]
  have hQ : euclidQuadForm (pinSign false) 4 (Pi.single (M := fun _ : Fin 4 => ℝ) i 1) = -1 := by
    change pinSign false * ∑ j : Fin 4, Pi.single (M := fun _ : Fin 4 => ℝ) i 1 j * Pi.single (M := fun _ : Fin 4 => ℝ) i 1 j = -1
    rw [Finset.sum_eq_single i (fun _ _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => absurd (Finset.mem_univ i) h)]; simp [pinSign]
  rw [hQ, map_neg, map_one]
private lemma e4_anticomm {i j : Fin 4} (hij : i ≠ j) : e4 i * e4 j = -(e4 j * e4 i) := by
  have h0 := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclidQuadForm (pinSign false) 4)
    (Pi.single (M := fun _ : Fin 4 => ℝ) i 1) (Pi.single (M := fun _ : Fin 4 => ℝ) j 1)
  have hpol : QuadraticMap.polar (euclidQuadForm (pinSign false) 4)
      (Pi.single (M := fun _ : Fin 4 => ℝ) i 1) (Pi.single (M := fun _ : Fin 4 => ℝ) j 1) = 0 := by
    change pinSign false * ∑ r : Fin 4, _ - pinSign false * ∑ r : Fin 4, _ - pinSign false * ∑ r : Fin 4, _ = 0
    simp only [Pi.add_apply]
    have hsum : ∀ r : Fin 4, (Pi.single (M := fun _ : Fin 4 => ℝ) i 1 r + Pi.single (M := fun _ : Fin 4 => ℝ) j 1 r) *
        (Pi.single (M := fun _ : Fin 4 => ℝ) i 1 r + Pi.single (M := fun _ : Fin 4 => ℝ) j 1 r) =
        Pi.single (M := fun _ : Fin 4 => ℝ) i 1 r * Pi.single (M := fun _ : Fin 4 => ℝ) i 1 r +
        Pi.single (M := fun _ : Fin 4 => ℝ) j 1 r * Pi.single (M := fun _ : Fin 4 => ℝ) j 1 r := fun r => by
      by_cases hri : r = i; · subst hri; simp [Pi.single_eq_of_ne hij]
      · simp [Pi.single_eq_of_ne hri]
    simp_rw [hsum, Finset.sum_add_distrib]; ring
  rw [hpol, map_zero] at h0; exact eq_neg_of_add_eq_zero_left h0
private def vol4 : RealClifford false 4 := e4 0 * e4 1 * e4 2 * e4 3
private def pPlus4 : RealClifford false 4 := ((1 / 2 : ℝ)) • (1 + vol4)
private def pMinus4 : RealClifford false 4 := ((1 / 2 : ℝ)) • (1 - vol4)
private lemma vol4_comm_e4 : ∀ i : Fin 4, vol4 * e4 i = -(e4 i * vol4)
  | 0 => by
    simp only [vol4, mul_assoc]; rw [e4_anticomm (by decide : (3 : Fin 4) ≠ 0), mul_neg, mul_neg, mul_neg,
      ← mul_assoc (e4 2), e4_anticomm (by decide : (2 : Fin 4) ≠ 0), neg_mul, mul_neg, mul_neg, neg_neg,
      ← mul_assoc (e4 1), ← mul_assoc (e4 1), e4_anticomm (by decide : (1 : Fin 4) ≠ 0)]; simp only [neg_mul, mul_neg, mul_assoc]
  | 1 => by
    simp only [vol4, mul_assoc]; rw [e4_anticomm (by decide : (3 : Fin 4) ≠ 1), mul_neg, mul_neg, mul_neg,
      ← mul_assoc (e4 2), e4_anticomm (by decide : (2 : Fin 4) ≠ 1), neg_mul, mul_neg, mul_neg, neg_neg,
      ← mul_assoc (e4 0), e4_anticomm (by decide : (0 : Fin 4) ≠ 1)]; simp only [neg_mul, mul_assoc]
  | 2 => by
    calc vol4 * e4 2 = e4 0 * e4 1 * e4 2 * (e4 3 * e4 2) := by simp only [vol4, mul_assoc]
      _ = -(e4 0 * (e4 1 * e4 2) * e4 2 * e4 3) := by rw [e4_anticomm (by decide : (3 : Fin 4) ≠ 2)]; simp only [mul_neg, mul_assoc]
      _ = (e4 0 * e4 2) * e4 1 * e4 2 * e4 3 := by rw [e4_anticomm (by decide : (1 : Fin 4) ≠ 2)]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(e4 2 * vol4) := by rw [e4_anticomm (by decide : (0 : Fin 4) ≠ 2)]; simp only [vol4, neg_mul, mul_assoc]
  | 3 => by
    calc vol4 * e4 3 = e4 0 * e4 1 * (e4 2 * e4 3) * e4 3 := by simp only [vol4, mul_assoc]
      _ = -(e4 0 * (e4 1 * e4 3) * e4 2 * e4 3) := by rw [e4_anticomm (by decide : (2 : Fin 4) ≠ 3)]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = (e4 0 * e4 3) * e4 1 * e4 2 * e4 3 := by rw [e4_anticomm (by decide : (1 : Fin 4) ≠ 3)]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = -(e4 3 * vol4) := by rw [e4_anticomm (by decide : (0 : Fin 4) ≠ 3)]; simp only [vol4, neg_mul, mul_assoc]
private lemma vol4_mul_e4_0 : vol4 * e4 0 = e4 1 * e4 2 * e4 3 := by
  rw [vol4_comm_e4 0, vol4, ← mul_assoc, ← mul_assoc, ← mul_assoc, e4_sq 0]; simp
private lemma vol4_sq : vol4 * vol4 = 1 := by
  have h2 : e4 1 * e4 2 * e4 3 * e4 1 = -(e4 2 * e4 3) := by
    rw [mul_assoc (e4 1 * e4 2), e4_anticomm (by decide : (3 : Fin 4) ≠ 1), mul_neg,
      ← mul_assoc (e4 1 * e4 2), mul_assoc (e4 1), e4_anticomm (by decide : (2 : Fin 4) ≠ 1),
      mul_neg, neg_mul, neg_neg, ← mul_assoc (e4 1), e4_sq 1]; simp
  have h3 : e4 2 * e4 3 * e4 2 = e4 3 := by rw [mul_assoc, e4_anticomm (by decide : (3 : Fin 4) ≠ 2), mul_neg, ← mul_assoc, e4_sq 2]; simp
  calc vol4 * vol4 = (((vol4 * e4 0) * e4 1) * e4 2) * e4 3 := by simp only [vol4, mul_assoc]
    _ = -((e4 2 * e4 3 * e4 2) * e4 3) := by rw [vol4_mul_e4_0, h2]; simp only [neg_mul]
    _ = 1 := by rw [h3, e4_sq 3, neg_neg]

private lemma pPlus4_add_pMinus4 : pPlus4 + pMinus4 = 1 := by
  simp only [pPlus4, pMinus4, ← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
private lemma pPlus4_mul_pPlus4 : pPlus4 * pPlus4 = pPlus4 := by
  simp only [pPlus4, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, vol4_sq]
  rw [show (1 + vol4) + (vol4 + 1) = (2 : ℝ) • (1 + vol4) by rw [two_smul]; abel, smul_smul]; norm_num
private lemma pMinus4_mul_pMinus4 : pMinus4 * pMinus4 = pMinus4 := by
  simp only [pMinus4, smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, vol4_sq]
  rw [show (1 - vol4) - (vol4 - 1) = (2 : ℝ) • (1 - vol4) by rw [two_smul]; abel, smul_smul]; norm_num
private lemma pPlus4_mul_pMinus4 : pPlus4 * pMinus4 = 0 := by
  simp only [pPlus4, pMinus4, smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, vol4_sq]
  rw [show (1 + vol4) - (vol4 + 1) = 0 by abel, smul_zero]
private lemma pMinus4_mul_pPlus4 : pMinus4 * pPlus4 = 0 := by
  simp only [pPlus4, pMinus4, smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, vol4_sq]
  rw [show (1 - vol4) + (vol4 - 1) = 0 by abel, smul_zero]
private lemma pMinus4_mul_vol4 : pMinus4 * vol4 = -pMinus4 := by
  simp only [pMinus4, smul_mul_assoc, sub_mul, one_mul, vol4_sq, ← smul_neg, neg_sub]
private lemma pPlus4_mul_e4 (i : Fin 4) : pPlus4 * e4 i = e4 i * pMinus4 := by
  simp only [pPlus4, pMinus4, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, vol4_comm_e4]
  rw [sub_eq_add_neg]
private lemma pMinus4_mul_e4 (i : Fin 4) : pMinus4 * e4 i = e4 i * pPlus4 := by
  simp only [pPlus4, pMinus4, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, vol4_comm_e4]
  rw [sub_neg_eq_add]
private lemma pMinus4_comm_pair (i j : Fin 4) : pMinus4 * (e4 i * e4 j) = (e4 i * e4 j) * pMinus4 := by
  rw [← mul_assoc, pMinus4_mul_e4 i, mul_assoc, pPlus4_mul_e4 j, mul_assoc]
private lemma pPlus4_comm_pair (i j : Fin 4) : pPlus4 * (e4 i * e4 j) = (e4 i * e4 j) * pPlus4 := by
  rw [← mul_assoc, pPlus4_mul_e4 i, mul_assoc, pMinus4_mul_e4 j, mul_assoc]
private lemma involute_vol4 : involute vol4 = vol4 := by simp [vol4, map_mul, e4, involute_ι]
private lemma cliffAdj_e4 (i : Fin 4) : cliffAdj false (e4 i) = -e4 i := by
  rw [e4, cliffAdj_ι]; exact neg_one_smul ℝ (e4 i)
private lemma cliffAdj_vol4 : cliffAdj false vol4 = vol4 := by
  calc cliffAdj false vol4 = e4 3 * e4 2 * e4 1 * e4 0 := by simp only [vol4, cliffAdj_mul, cliffAdj_e4, mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(e4 3 * e4 2 * (e4 0 * e4 1)) := by rw [mul_assoc (e4 3 * e4 2), e4_anticomm (by decide : (1 : Fin 4) ≠ 0), mul_neg]
    _ = -(e4 0 * e4 3 * e4 2 * e4 1) := by
        rw [← mul_assoc, mul_assoc (e4 3) (e4 2) (e4 0), e4_anticomm (by decide : (2 : Fin 4) ≠ 0),
          mul_neg, neg_mul, neg_neg, ← mul_assoc (e4 3), e4_anticomm (by decide : (3 : Fin 4) ≠ 0)]; simp only [neg_mul, mul_assoc]
    _ = e4 0 * (e4 2 * e4 3) * e4 1 := by rw [mul_assoc (e4 0) (e4 3) (e4 2), e4_anticomm (by decide : (3 : Fin 4) ≠ 2)]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = -(e4 0 * e4 2 * (e4 1 * e4 3)) := by rw [← mul_assoc (e4 0) (e4 2) (e4 3), mul_assoc (e4 0 * e4 2), e4_anticomm (by decide : (3 : Fin 4) ≠ 1), mul_neg]
    _ = vol4 := by rw [← mul_assoc (e4 0 * e4 2), mul_assoc (e4 0) (e4 2) (e4 1), e4_anticomm (by decide : (2 : Fin 4) ≠ 1)]; simp only [vol4, mul_neg, neg_mul, neg_neg, mul_assoc]

private lemma e4_pair_sq {i j : Fin 4} (hij : i ≠ j) : (e4 i * e4 j) * (e4 i * e4 j) = -1 := by
  calc (e4 i * e4 j) * (e4 i * e4 j) = e4 i * (e4 j * e4 i) * e4 j := by simp only [mul_assoc]
    _ = -((e4 i * e4 i) * (e4 j * e4 j)) := by rw [e4_anticomm hij.symm]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [e4_sq i, e4_sq j]; simp

private lemma pMinus4_quat_rels :
    pMinus4 * (e4 0 * e4 1) * (e4 0 * e4 2) = pMinus4 * (e4 0 * e4 3) ∧
    pMinus4 * (e4 0 * e4 2) * (e4 0 * e4 3) = pMinus4 * (e4 0 * e4 1) ∧
    pMinus4 * (e4 0 * e4 3) * (e4 0 * e4 1) = pMinus4 * (e4 0 * e4 2) := by
  have hred : ∀ {x y : Fin 4}, x ≠ 0 → (e4 0 * e4 x) * (e4 0 * e4 y) = e4 x * e4 y := fun {x y} hx => by
    rw [mul_assoc (e4 0), ← mul_assoc (e4 x) (e4 0), e4_anticomm hx]; simp [← mul_assoc, e4_sq 0]
  have hv3 : vol4 * (e4 0 * e4 3) = -(e4 1 * e4 2) := by
    rw [← mul_assoc, vol4_mul_e4_0, mul_assoc (e4 1 * e4 2), e4_sq 3]; simp
  have hv1 : vol4 * (e4 0 * e4 1) = -(e4 2 * e4 3) := by
    calc vol4 * (e4 0 * e4 1) = e4 1 * e4 2 * (e4 3 * e4 1) := by rw [← mul_assoc, vol4_mul_e4_0, mul_assoc]
      _ = -(e4 1 * (e4 2 * e4 1) * e4 3) := by rw [e4_anticomm (by decide : (3 : Fin 4) ≠ 1)]; simp only [mul_neg, mul_assoc]
      _ = -(e4 2 * e4 3) := by rw [e4_anticomm (by decide : (2 : Fin 4) ≠ 1)]; simp only [mul_neg, neg_mul, neg_neg, ← mul_assoc, e4_sq 1, one_mul]
  have hv2 : vol4 * (e4 0 * e4 2) = -(e4 3 * e4 1) := by
    calc vol4 * (e4 0 * e4 2) = e4 1 * (e4 2 * (e4 3 * e4 2)) := by rw [← mul_assoc, vol4_mul_e4_0]; simp only [mul_assoc]
      _ = e4 1 * e4 3 := by rw [e4_anticomm (by decide : (3 : Fin 4) ≠ 2), mul_neg, ← mul_assoc (e4 2), e4_sq 2]; simp
      _ = -(e4 3 * e4 1) := e4_anticomm (by decide : (1 : Fin 4) ≠ 3)
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, hred (by decide), show e4 1 * e4 2 = -(vol4 * (e4 0 * e4 3)) by rw [hv3, neg_neg], mul_neg, ← mul_assoc, pMinus4_mul_vol4]; simp
  · rw [mul_assoc, hred (by decide), show e4 2 * e4 3 = -(vol4 * (e4 0 * e4 1)) by rw [hv1, neg_neg], mul_neg, ← mul_assoc, pMinus4_mul_vol4]; simp
  · rw [mul_assoc, hred (by decide), show e4 3 * e4 1 = -(vol4 * (e4 0 * e4 2)) by rw [hv2, neg_neg], mul_neg, ← mul_assoc, pMinus4_mul_vol4]; simp

private def quatEven (q : ℍ) : RealClifford false 4 :=
  algebraMap ℝ _ q.re + q.imI • (e4 0 * e4 1) + q.imJ • (e4 0 * e4 2) + q.imK • (e4 0 * e4 3)
/-- Explicit Clifford embedding `q ↦ p_+ + p_- α(q) ∈ RealClifford false 4`. -/
def sp1Clifford (q : ℍ) : RealClifford false 4 := pPlus4 + pMinus4 * quatEven q
private lemma quatEven_comm_p (q : ℍ) :
    quatEven q * pPlus4 = pPlus4 * quatEven q ∧ quatEven q * pMinus4 = pMinus4 * quatEven q := by
  constructor <;> simp only [quatEven, Algebra.algebraMap_eq_smul_one, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one, pPlus4_comm_pair, pMinus4_comm_pair]
private lemma pMinus4_quatEven_mul (q₁ q₂ : ℍ) :
    pMinus4 * quatEven q₁ * quatEven q₂ = pMinus4 * quatEven (q₁ * q₂) := by
  have h12 := pMinus4_quat_rels.1; have h23 := pMinus4_quat_rels.2.1; have h31 := pMinus4_quat_rels.2.2
  have hanti : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 → a ≠ b → (e4 0 * e4 a) * (e4 0 * e4 b) = -((e4 0 * e4 b) * (e4 0 * e4 a)) := fun {a b} ha hb hab => by
    have hred : ∀ {x y : Fin 4}, x ≠ 0 → (e4 0 * e4 x) * (e4 0 * e4 y) = e4 x * e4 y := fun {x y} hx => by
      rw [mul_assoc (e4 0), ← mul_assoc (e4 x) (e4 0), e4_anticomm hx]; simp [← mul_assoc, e4_sq 0]
    rw [hred ha, hred hb, e4_anticomm hab]
  have h21 : pMinus4 * (e4 0 * e4 2) * (e4 0 * e4 1) = -(pMinus4 * (e4 0 * e4 3)) := by rw [mul_assoc, hanti (by decide) (by decide) (by decide), mul_neg, ← mul_assoc, h12]
  have h32 : pMinus4 * (e4 0 * e4 3) * (e4 0 * e4 2) = -(pMinus4 * (e4 0 * e4 1)) := by rw [mul_assoc, hanti (by decide) (by decide) (by decide), mul_neg, ← mul_assoc, h23]
  have h13 : pMinus4 * (e4 0 * e4 1) * (e4 0 * e4 3) = -(pMinus4 * (e4 0 * e4 2)) := by rw [mul_assoc, hanti (by decide) (by decide) (by decide), mul_neg, ← mul_assoc, h31]
  simp only [quatEven, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Algebra.algebraMap_eq_smul_one, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one]
  rw [mul_assoc pMinus4 (e4 0 * e4 1) (e4 0 * e4 1), e4_pair_sq (by decide : (0 : Fin 4) ≠ 1),
      mul_assoc pMinus4 (e4 0 * e4 2) (e4 0 * e4 2), e4_pair_sq (by decide : (0 : Fin 4) ≠ 2),
      mul_assoc pMinus4 (e4 0 * e4 3) (e4 0 * e4 3), e4_pair_sq (by decide : (0 : Fin 4) ≠ 3), h12, h23, h31, h21, h32, h13]
  simp only [mul_neg, mul_one, smul_neg]; module
private lemma sp1Clifford_mul (q₁ q₂ : ℍ) : sp1Clifford q₁ * sp1Clifford q₂ = sp1Clifford (q₁ * q₂) := by
  calc sp1Clifford q₁ * sp1Clifford q₂
      = pPlus4 * pPlus4 + pPlus4 * (pMinus4 * quatEven q₂) + (pMinus4 * quatEven q₁) * pPlus4 +
          (pMinus4 * quatEven q₁) * (pMinus4 * quatEven q₂) := by simp only [sp1Clifford, add_mul, mul_add]; abel
    _ = pPlus4 + (pPlus4 * pMinus4) * quatEven q₂ + (pMinus4 * pPlus4) * quatEven q₁ + ((pMinus4 * pMinus4) * quatEven q₁) * quatEven q₂ := by
          rw [pPlus4_mul_pPlus4, ← mul_assoc pPlus4 pMinus4, mul_assoc pMinus4 (quatEven q₁) pPlus4, (quatEven_comm_p q₁).1,
            ← mul_assoc pMinus4 pPlus4, ← mul_assoc (pMinus4 * quatEven q₁) pMinus4 (quatEven q₂),
            mul_assoc pMinus4 (quatEven q₁) pMinus4, (quatEven_comm_p q₁).2, ← mul_assoc pMinus4 pMinus4]
    _ = pPlus4 + pMinus4 * quatEven (q₁ * q₂) := by rw [pPlus4_mul_pMinus4, pMinus4_mul_pPlus4, pMinus4_mul_pMinus4, pMinus4_quatEven_mul]; simp
private lemma sp1Clifford_one : sp1Clifford 1 = 1 := by
  have h1 : quatEven 1 = 1 := by change algebraMap ℝ _ (1 : ℝ) + (0 : ℝ) • _ + (0 : ℝ) • _ + (0 : ℝ) • _ = 1; simp
  rw [sp1Clifford, h1, mul_one, pPlus4_add_pMinus4]
private lemma sp1Clifford_involute (q : ℍ) : involute (sp1Clifford q) = sp1Clifford q := by
  have h1 : involute pPlus4 = pPlus4 := by simp [pPlus4, involute_vol4]
  have h2 : involute pMinus4 = pMinus4 := by simp [pMinus4, involute_vol4]
  have h3 : involute (quatEven q) = quatEven q := by simp [quatEven, map_add, map_smul, map_mul, e4, involute_ι]
  simp [sp1Clifford, map_add, map_mul, h1, h2, h3]
private lemma quatEven_star (q : ℍ) :
    quatEven (star q) = algebraMap ℝ _ q.re + (-q.imI) • (e4 0 * e4 1) + (-q.imJ) • (e4 0 * e4 2) + (-q.imK) • (e4 0 * e4 3) := by simp [quatEven]
private lemma sp1Clifford_cliffAdj (q : ℍ) : cliffAdj false (sp1Clifford q) = sp1Clifford (star q) := by
  have h1 : cliffAdj false pPlus4 = pPlus4 := by simp [pPlus4, cliffAdj_one, cliffAdj_vol4]
  have h2 : cliffAdj false pMinus4 = pMinus4 := by simp [pMinus4, cliffAdj_one, cliffAdj_vol4]
  have hp : ∀ {i j : Fin 4}, i ≠ j → cliffAdj false (e4 i * e4 j) = -(e4 i * e4 j) := fun hij => by
    rw [cliffAdj_mul, cliffAdj_e4, cliffAdj_e4, neg_mul, mul_neg, neg_neg, e4_anticomm hij.symm]
  have h3 : cliffAdj false (quatEven q) = quatEven (star q) := by
    rw [quatEven_star, quatEven]; simp only [map_add, map_smul, cliffAdj_algebraMap, hp (by decide : (0 : Fin 4) ≠ 1),
      hp (by decide : (0 : Fin 4) ≠ 2), hp (by decide : (0 : Fin 4) ≠ 3), smul_neg, neg_smul]
  simp [sp1Clifford, map_add, cliffAdj_mul, h1, h2, h3, (quatEven_comm_p (star q)).2]

/-- Left quaternionic multiplication `v ↦ q * v` expressed on `Fin 4 → ℝ`. -/
def quatLeftMulVec (q : ℍ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => Quaternion.linearIsometryEquivTuple
    (q * Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 v)) i

private lemma quatLeftMulVec_single (q : ℍ) :
    (quatLeftMulVec q (Pi.single 0 1) 0 = q.re ∧ quatLeftMulVec q (Pi.single 0 1) 1 = q.imI ∧
      quatLeftMulVec q (Pi.single 0 1) 2 = q.imJ ∧ quatLeftMulVec q (Pi.single 0 1) 3 = q.imK) ∧
    (quatLeftMulVec q (Pi.single 1 1) 0 = -q.imI ∧ quatLeftMulVec q (Pi.single 1 1) 1 = q.re ∧
      quatLeftMulVec q (Pi.single 1 1) 2 = q.imK ∧ quatLeftMulVec q (Pi.single 1 1) 3 = -q.imJ) ∧
    (quatLeftMulVec q (Pi.single 2 1) 0 = -q.imJ ∧ quatLeftMulVec q (Pi.single 2 1) 1 = -q.imK ∧
      quatLeftMulVec q (Pi.single 2 1) 2 = q.re ∧ quatLeftMulVec q (Pi.single 2 1) 3 = q.imI) ∧
    (quatLeftMulVec q (Pi.single 3 1) 0 = -q.imK ∧ quatLeftMulVec q (Pi.single 3 1) 1 = q.imJ ∧
      quatLeftMulVec q (Pi.single 3 1) 2 = -q.imI ∧ quatLeftMulVec q (Pi.single 3 1) 3 = q.re) := by
  have hQ : ∀ (a : Fin 4) (r : ℍ),
      Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 4 => ℝ) a 1)) = r →
      quatLeftMulVec q (Pi.single a 1) 0 = q.re * r.re - q.imI * r.imI - q.imJ * r.imJ - q.imK * r.imK ∧
      quatLeftMulVec q (Pi.single a 1) 1 = q.re * r.imI + q.imI * r.re + q.imJ * r.imK - q.imK * r.imJ ∧
      quatLeftMulVec q (Pi.single a 1) 2 = q.re * r.imJ - q.imI * r.imK + q.imJ * r.re + q.imK * r.imI ∧
      quatLeftMulVec q (Pi.single a 1) 3 = q.re * r.imK + q.imI * r.imJ - q.imJ * r.imI + q.imK * r.re :=
    fun _ r hr => by
      simp only [quatLeftMulVec, hr]
      exact ⟨Quaternion.re_mul q r, Quaternion.imI_mul q r, Quaternion.imJ_mul q r, Quaternion.imK_mul q r⟩
  have h0 := hQ 0 ⟨1, 0, 0, 0⟩ (by ext <;> rfl); have h1 := hQ 1 ⟨0, 1, 0, 0⟩ (by ext <;> rfl)
  have h2 := hQ 2 ⟨0, 0, 1, 0⟩ (by ext <;> rfl); have h3 := hQ 3 ⟨0, 0, 0, 1⟩ (by ext <;> rfl)
  exact ⟨⟨by rw [h0.1]; ring, by rw [h0.2.1]; ring, by rw [h0.2.2.1]; ring, by rw [h0.2.2.2]; ring⟩,
    ⟨by rw [h1.1]; ring, by rw [h1.2.1]; ring, by rw [h1.2.2.1]; ring, by rw [h1.2.2.2]; ring⟩,
    ⟨by rw [h2.1]; ring, by rw [h2.2.1]; ring, by rw [h2.2.2.1]; ring, by rw [h2.2.2.2]; ring⟩,
    ⟨by rw [h3.1]; ring, by rw [h3.2.1]; ring, by rw [h3.2.2.1]; ring, by rw [h3.2.2.2]; ring⟩⟩

private lemma sp1Clifford_conj_e4 (q : ℍ) (j : Fin 4) :
    sp1Clifford q * e4 j * sp1Clifford (star q) =
      ι (euclidQuadForm (pinSign false) 4) (quatLeftMulVec q (Pi.single j 1)) := by
  have hmain : sp1Clifford q * e4 j * sp1Clifford (star q) =
      pMinus4 * (quatEven q * e4 j) + pPlus4 * (e4 j * quatEven (star q)) := by
    have h1 : (e4 j * pMinus4) * pPlus4 = 0 := by rw [mul_assoc, pMinus4_mul_pPlus4, mul_zero]
    have h2 : (e4 j * pMinus4) * (pMinus4 * quatEven (star q)) = pPlus4 * (e4 j * quatEven (star q)) := by
      rw [mul_assoc, ← mul_assoc pMinus4 pMinus4, pMinus4_mul_pMinus4, ← mul_assoc, ← pPlus4_mul_e4 j, mul_assoc]
    have h3 : pMinus4 * (quatEven q * e4 j) * pPlus4 = pMinus4 * (quatEven q * e4 j) := by
      rw [mul_assoc, show quatEven q * e4 j * pPlus4 = pMinus4 * (quatEven q * e4 j) by
        rw [mul_assoc, ← pMinus4_mul_e4 j, ← mul_assoc, (quatEven_comm_p q).2, mul_assoc], ← mul_assoc, pMinus4_mul_pMinus4]
    have h4 : pMinus4 * (quatEven q * e4 j) * (pMinus4 * quatEven (star q)) = 0 := by
      rw [← mul_assoc _ pMinus4, mul_assoc pMinus4 _ pMinus4,
        show quatEven q * e4 j * pMinus4 = pPlus4 * (quatEven q * e4 j) by
          rw [mul_assoc, ← pPlus4_mul_e4 j, ← mul_assoc, (quatEven_comm_p q).1, mul_assoc], ← mul_assoc, pMinus4_mul_pPlus4]; simp
    calc sp1Clifford q * e4 j * sp1Clifford (star q)
        = (e4 j * pMinus4) * pPlus4 + (e4 j * pMinus4) * (pMinus4 * quatEven (star q)) +
          pMinus4 * (quatEven q * e4 j) * pPlus4 + pMinus4 * (quatEven q * e4 j) * (pMinus4 * quatEven (star q)) := by
            simp only [sp1Clifford, add_mul, mul_assoc, pPlus4_mul_e4 j, mul_add]; abel
      _ = pMinus4 * (quatEven q * e4 j) + pPlus4 * (e4 j * quatEven (star q)) := by rw [h1, h2, h3, h4, zero_add, add_zero, add_comm]
  rw [hmain]
  have hRHS : ι (euclidQuadForm (pinSign false) 4) (quatLeftMulVec q (Pi.single j 1)) =
      ∑ i : Fin 4, quatLeftMulVec q (Pi.single j 1) i • e4 i := by
    have hv : quatLeftMulVec q (Pi.single j 1) = ∑ i : Fin 4, quatLeftMulVec q (Pi.single j 1) i • Pi.single (M := fun _ : Fin 4 => ℝ) i 1 := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]; simp only [map_smul, e4]
  rw [hRHS, Fin.sum_univ_four]
  have hv0 : vol4 * (e4 0 * e4 1 * e4 2) = -e4 3 := by
    calc vol4 * (e4 0 * e4 1 * e4 2) = -(vol4 * (e4 0 * e4 1 * e4 2) * (e4 3 * e4 3)) := by rw [e4_sq 3]; simp
      _ = -((vol4 * vol4) * e4 3) := by simp only [vol4, mul_assoc]
      _ = -e4 3 := by rw [vol4_sq, one_mul]
  have hv1 : vol4 * (e4 0 * e4 1 * e4 3) = e4 2 := by
    calc vol4 * (e4 0 * e4 1 * e4 3) = e4 1 * e4 2 * (e4 3 * e4 1) * e4 3 := by rw [← mul_assoc, ← mul_assoc, vol4_mul_e4_0]; simp only [mul_assoc]
      _ = -(e4 1 * (e4 2 * e4 1) * (e4 3 * e4 3)) := by rw [e4_anticomm (by decide : (3 : Fin 4) ≠ 1)]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = (e4 1 * e4 1) * e4 2 * (-1) := by rw [e4_anticomm (by decide : (2 : Fin 4) ≠ 1), e4_sq 3]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = e4 2 := by rw [e4_sq 1]; simp
  have hv2 : vol4 * (e4 0 * e4 2 * e4 3) = -e4 1 := by
    calc vol4 * (e4 0 * e4 2 * e4 3) = e4 1 * ((e4 2 * e4 3) * (e4 2 * e4 3)) := by rw [← mul_assoc, ← mul_assoc, vol4_mul_e4_0]; simp only [mul_assoc]
      _ = -e4 1 := by rw [e4_pair_sq (by decide : (2 : Fin 4) ≠ 3)]; simp
  have hpm_sub : pPlus4 - pMinus4 = vol4 := by
    simp only [pPlus4, pMinus4, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
  have hpm_3 : ∀ x, pMinus4 * x + pPlus4 * (-x) = -(vol4 * x) := fun x => by
    rw [mul_neg, ← sub_eq_add_neg, ← sub_mul, ← neg_sub pPlus4 pMinus4, hpm_sub, neg_mul]
  have hpm_3' : ∀ x, pMinus4 * (-x) + pPlus4 * x = vol4 * x := fun x => by
    rw [mul_neg, add_comm, ← sub_eq_add_neg, ← sub_mul, hpm_sub]
  have hpm_1 : ∀ x, pMinus4 * x + pPlus4 * x = x := fun x => by rw [add_comm, ← add_mul, pPlus4_add_pMinus4, one_mul]
  have hself : ∀ {a : Fin 4}, a ≠ 0 → e4 0 * e4 a * e4 a = -e4 0 ∧ e4 a * (e4 0 * e4 a) = e4 0 := fun {a} ha =>
    ⟨by rw [mul_assoc, e4_sq a]; simp, by rw [← mul_assoc, e4_anticomm ha, neg_mul, mul_assoc, e4_sq a]; simp⟩
  have hord : ∀ {a b : Fin 4}, a ≠ 0 → b ≠ 0 → a ≠ b →
      e4 0 * e4 b * e4 a = -(e4 0 * e4 a * e4 b) ∧ e4 a * (e4 0 * e4 b) = -(e4 0 * e4 a * e4 b) ∧
      e4 b * (e4 0 * e4 a) = e4 0 * e4 a * e4 b := fun {a b} ha hb hab =>
    ⟨by rw [mul_assoc (e4 0), e4_anticomm hab.symm]; simp [mul_assoc],
     by rw [← mul_assoc, e4_anticomm ha]; simp [mul_assoc],
     by rw [← mul_assoc, e4_anticomm hb, neg_mul, mul_assoc, e4_anticomm hab.symm]; simp [mul_assoc]⟩
  have hql := quatLeftMulVec_single q
  match j with
  | 0 =>
    rw [hql.1.1, hql.1.2.1, hql.1.2.2.1, hql.1.2.2.2, quatEven_star]
    simp only [quatEven, Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have h0 : ∀ {a : Fin 4}, a ≠ 0 → e4 0 * e4 a * e4 0 = e4 a := fun {a} ha => by
      rw [mul_assoc, e4_anticomm ha, mul_neg, ← mul_assoc, e4_sq 0]; simp
    rw [h0 (by decide), h0 (by decide), h0 (by decide), ← mul_assoc (e4 0) (e4 0) (e4 1),
      ← mul_assoc (e4 0) (e4 0) (e4 2), ← mul_assoc (e4 0) (e4 0) (e4 3), e4_sq 0]
    simp only [neg_mul, one_mul, mul_neg, neg_smul, smul_neg, neg_neg]
    calc _ = q.re • (pMinus4 * e4 0 + pPlus4 * e4 0) + q.imI • (pMinus4 * e4 1 + pPlus4 * e4 1) +
          q.imJ • (pMinus4 * e4 2 + pPlus4 * e4 2) + q.imK • (pMinus4 * e4 3 + pPlus4 * e4 3) := by module
      _ = _ := by rw [hpm_1, hpm_1, hpm_1, hpm_1]
  | 1 =>
    rw [hql.2.1.1, hql.2.1.2.1, hql.2.1.2.2.1, hql.2.1.2.2.2, quatEven_star]
    simp only [quatEven, Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [(hself (by decide : (1 : Fin 4) ≠ 0)).1, (hself (by decide : (1 : Fin 4) ≠ 0)).2,
      (hord (by decide) (by decide) (by decide : (1 : Fin 4) ≠ 2)).1, (hord (by decide) (by decide) (by decide : (1 : Fin 4) ≠ 2)).2.1,
      (hord (by decide) (by decide) (by decide : (1 : Fin 4) ≠ 3)).1, (hord (by decide) (by decide) (by decide : (1 : Fin 4) ≠ 3)).2.1]
    simp only [mul_neg, neg_smul, smul_neg, neg_neg]
    calc _ = -(q.imI • (pMinus4 * e4 0 + pPlus4 * e4 0)) + q.re • (pMinus4 * e4 1 + pPlus4 * e4 1) +
          q.imK • (pMinus4 * (-(e4 0 * e4 1 * e4 3)) + pPlus4 * (e4 0 * e4 1 * e4 3)) +
          q.imJ • (pMinus4 * (-(e4 0 * e4 1 * e4 2)) + pPlus4 * (e4 0 * e4 1 * e4 2)) := by simp only [mul_neg]; module
      _ = _ := by rw [hpm_1, hpm_1, hpm_3', hpm_3', hv0, hv1]; simp only [smul_neg]
  | 2 =>
    rw [hql.2.2.1.1, hql.2.2.1.2.1, hql.2.2.1.2.2.1, hql.2.2.1.2.2.2, quatEven_star]
    simp only [quatEven, Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [(hself (by decide : (2 : Fin 4) ≠ 0)).1, (hself (by decide : (2 : Fin 4) ≠ 0)).2,
      (hord (by decide) (by decide) (by decide : (1 : Fin 4) ≠ 2)).2.2,
      (hord (by decide) (by decide) (by decide : (2 : Fin 4) ≠ 3)).1, (hord (by decide) (by decide) (by decide : (2 : Fin 4) ≠ 3)).2.1]
    simp only [mul_neg, neg_smul, smul_neg, neg_neg]
    calc _ = -(q.imJ • (pMinus4 * e4 0 + pPlus4 * e4 0)) +
          q.imK • (pMinus4 * (-(e4 0 * e4 2 * e4 3)) + pPlus4 * (e4 0 * e4 2 * e4 3)) +
          q.re • (pMinus4 * e4 2 + pPlus4 * e4 2) +
          q.imI • (pMinus4 * (e4 0 * e4 1 * e4 2) + pPlus4 * (-(e4 0 * e4 1 * e4 2))) := by simp only [mul_neg]; module
      _ = _ := by rw [hpm_1, hpm_1, hpm_3', hpm_3, hv0, hv2, neg_neg]; simp only [smul_neg]
  | 3 =>
    rw [hql.2.2.2.1, hql.2.2.2.2.1, hql.2.2.2.2.2.1, hql.2.2.2.2.2.2, quatEven_star]
    simp only [quatEven, Algebra.algebraMap_eq_smul_one, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [(hself (by decide : (3 : Fin 4) ≠ 0)).1, (hself (by decide : (3 : Fin 4) ≠ 0)).2,
      (hord (by decide) (by decide) (by decide : (1 : Fin 4) ≠ 3)).2.2,
      (hord (by decide) (by decide) (by decide : (2 : Fin 4) ≠ 3)).2.2]
    simp only [mul_neg, neg_smul, smul_neg]
    calc _ = -(q.imK • (pMinus4 * e4 0 + pPlus4 * e4 0)) +
          q.imJ • (pMinus4 * (e4 0 * e4 2 * e4 3) + pPlus4 * (-(e4 0 * e4 2 * e4 3))) +
          q.imI • (pMinus4 * (e4 0 * e4 1 * e4 3) + pPlus4 * (-(e4 0 * e4 1 * e4 3))) +
          q.re • (pMinus4 * e4 3 + pPlus4 * e4 3) := by simp only [mul_neg]; module
      _ = _ := by rw [hpm_1, hpm_1, hpm_3, hpm_3, hv1, hv2, neg_neg]; simp only [smul_neg]

private lemma sp1Clifford_conj_vec (q : ℍ) (v : Fin 4 → ℝ) :
    ι (euclidQuadForm (pinSign false) 4) (quatLeftMulVec q v) =
      involute (sp1Clifford q) * ι (euclidQuadForm (pinSign false) 4) v * cliffAdj false (sp1Clifford q) := by
  have hv : v = ∑ j : Fin 4, v j • Pi.single (M := fun _ : Fin 4 => ℝ) j 1 := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : quatLeftMulVec q v = ∑ j : Fin 4, v j • quatLeftMulVec q (Pi.single (M := fun _ : Fin 4 => ℝ) j 1) := by
    ext i; simp only [quatLeftMulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hvec : WithLp.toLp 2 v = ∑ j : Fin 4, v j • WithLp.toLp 2 (Pi.single (M := fun _ : Fin 4 => ℝ) j 1) := by
      apply PiLp.ext; intro r; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvec, map_sum, Finset.mul_sum, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, mul_smul_comm, map_smul]; rfl
  rw [hlin, map_sum, sp1Clifford_involute, sp1Clifford_cliffAdj]
  conv_rhs => rw [hv, map_sum, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by simp only [map_smul, mul_smul_comm, smul_mul_assoc, sp1Clifford_conj_e4]

/-- **Explicit continuous group embedding `Sp(1) → Spin(4)`** lifting left quaternionic
multiplication `q ↦ (x ↦ q * x)` on `ℍ ≃ ℝ⁴`. -/
def sp1ToSpin4 (q : UnitQuat) : SpinGroup 4 :=
  ⟨⟨sp1Clifford q.1,
    ⟨Or.inl (sp1Clifford_involute q.1),
     by rw [sp1Clifford_cliffAdj, sp1Clifford_mul, unitQuat_star_mul, sp1Clifford_one],
     by rw [sp1Clifford_cliffAdj, sp1Clifford_mul, unitQuat_mul_star, sp1Clifford_one],
     fun v => ⟨quatLeftMulVec q.1 v, sp1Clifford_conj_vec q.1 v⟩⟩⟩,
   sp1Clifford_involute q.1⟩

lemma sp1ToSpin4_mul (q₁ q₂ : UnitQuat) :
    sp1ToSpin4 ⟨q₁.1 * q₂.1, by rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_eq_of_mem_sphere q₁, norm_eq_of_mem_sphere q₂, mul_one]⟩ =
      sp1ToSpin4 q₁ * sp1ToSpin4 q₂ :=
  Subtype.ext (Subtype.ext (sp1Clifford_mul q₁.1 q₂.1).symm)

lemma sp1ToSpin4_star (q : UnitQuat) :
    sp1ToSpin4 ⟨star q.1, by rw [Metric.mem_sphere, dist_zero_right, Quaternion.norm_star]; exact norm_eq_of_mem_sphere q⟩ = (sp1ToSpin4 q)⁻¹ :=
  Subtype.ext (Subtype.ext (sp1Clifford_cliffAdj q.1).symm)
lemma spinToSO_sp1ToSpin4_mulVec (q : UnitQuat) (v : Fin 4 → ℝ) :
    (spinToSO 4 (sp1ToSpin4 q)).1 *ᵥ v = quatLeftMulVec q.1 v := by
  have h1 := pinToOrthogonal_mulVec false (sp1ToSpin4 q).1 v; have h2 := sp1Clifford_conj_vec q.1 v
  funext i; have := congrArg (fun z => cliffordEquivSpinor false 4 z {i}) (h1.trans h2.symm)
  rwa [cliffordEquivSpinor_ι_singleton, cliffordEquivSpinor_ι_singleton] at this
lemma continuous_sp1ToSpin4 : Continuous sp1ToSpin4 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  rw [(cliffordHomeoSpinor false 4).isInducing.continuous_iff]
  change Continuous fun q : UnitQuat => cliffordHomeoSpinor false 4 (sp1Clifford q.1)
  have hfun : (fun q : UnitQuat => cliffordHomeoSpinor false 4 (sp1Clifford q.1)) =
      fun q => cliffordEquivSpinor false 4 pPlus4 + q.1.re • cliffordEquivSpinor false 4 pMinus4 +
        q.1.imI • cliffordEquivSpinor false 4 (pMinus4 * (e4 0 * e4 1)) +
        q.1.imJ • cliffordEquivSpinor false 4 (pMinus4 * (e4 0 * e4 2)) +
        q.1.imK • cliffordEquivSpinor false 4 (pMinus4 * (e4 0 * e4 3)) := by
    funext q; change cliffordEquivSpinor false 4 (pPlus4 + pMinus4 * quatEven q.1) = _
    simp only [quatEven, Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_one, map_add, map_smul]; abel
  rw [hfun]
  exact (((continuous_const.add ((Quaternion.continuous_re.comp continuous_subtype_val).smul continuous_const)).add
    ((Quaternion.continuous_imI.comp continuous_subtype_val).smul continuous_const)).add
    ((Quaternion.continuous_imJ.comp continuous_subtype_val).smul continuous_const)).add
    ((Quaternion.continuous_imK.comp continuous_subtype_val).smul continuous_const)

/-! ### Part 2: Fixed Chiral Spinor `wittenSpinor4` and `spinorTensorPlus` -/

/-- Chiral unit spinor `wittenSpinor4 = ‖p_+ • e_∅‖⁻¹ • (p_+ • e_∅) ∈ SpinorSpace 4`,
strictly fixed by the entire `Sp(1) ↪ Spin(4)` subgroup. -/
def wittenSpinor4 : SpinorSpace 4 :=
  ‖cliffordRep false 4 pPlus4 (vacSpinor 4)‖⁻¹ • cliffordRep false 4 pPlus4 (vacSpinor 4)
lemma wittenSpinor4_raw_empty : cliffordRep false 4 pPlus4 (vacSpinor 4) ∅ = 1 / 2 := by
  have hvol : cliffordRep false 4 vol4 (vacSpinor 4) ∅ = 0 := by simp only [vol4, map_mul, Module.End.mul_apply, e4, cliffordRep_ι_single]; simp [gammaOp, vacSpinor]
  have h1 : cliffordRep false 4 (1 : RealClifford false 4) (vacSpinor 4) ∅ = 1 := by simp [vacSpinor]
  simp only [pPlus4, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h1, hvol, add_zero, mul_one]
lemma wittenSpinor4_raw_ne_zero : cliffordRep false 4 pPlus4 (vacSpinor 4) ≠ 0 := fun h => by
  have := congrArg (fun u : SpinorSpace 4 => u ∅) h; rw [wittenSpinor4_raw_empty] at this; norm_num at this
lemma norm_wittenSpinor4 : ‖wittenSpinor4‖ = 1 := by
  rw [wittenSpinor4, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr wittenSpinor4_raw_ne_zero)]
lemma wittenSpinor4_empty_pos : 0 < wittenSpinor4 ∅ := by
  rw [wittenSpinor4, PiLp.smul_apply, smul_eq_mul, wittenSpinor4_raw_empty]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr wittenSpinor4_raw_ne_zero)) (by norm_num)
lemma sp1ToSpin4_smul_wittenSpinor4 (q : UnitQuat) :
    cliffordRep false 4 (sp1ToSpin4 q).1.1 wittenSpinor4 = wittenSpinor4 := by
  have hmul : (sp1ToSpin4 q).1.1 * pPlus4 = pPlus4 := by
    change (pPlus4 + pMinus4 * quatEven q.1) * pPlus4 = pPlus4
    rw [add_mul, pPlus4_mul_pPlus4, mul_assoc, (quatEven_comm_p q.1).1, ← mul_assoc, pMinus4_mul_pPlus4, zero_mul, add_zero]
  rw [wittenSpinor4, map_smul, ← Module.End.mul_apply, ← map_mul, hmul]

private def splitFinsetL {k : ℕ} (S : Finset (Fin (k + 4))) : Finset (Fin k) :=
  S.preimage (Fin.castAddEmb 4) (fun _ _ _ _ h => (Fin.castAddEmb 4).injective h)
private def splitFinsetR {k : ℕ} (S : Finset (Fin (k + 4))) : Finset (Fin 4) :=
  S.preimage (Fin.natAddEmb k) (fun _ _ _ _ h => (Fin.natAddEmb k).injective h)
private lemma mem_splitFinsetL {k : ℕ} {S : Finset (Fin (k + 4))} {i : Fin k} :
    i ∈ splitFinsetL S ↔ Fin.castAddEmb 4 i ∈ S := Finset.mem_preimage
private lemma mem_splitFinsetR {k : ℕ} {S : Finset (Fin (k + 4))} {r : Fin 4} :
    r ∈ splitFinsetR S ↔ Fin.natAddEmb k r ∈ S := Finset.mem_preimage
private lemma castAdd_ne_natAdd {k : ℕ} (i : Fin k) (r : Fin 4) :
    (Fin.castAddEmb 4 i : Fin (k + 4)) ≠ Fin.natAddEmb k r := fun h => by
  have hv : i.1 = k + r.1 := congrArg Fin.val h; omega

/-- Tensor-product spinor embedding `u ↦ u ⊗ w` for any unit spinor `w ∈ SpinorSpace 4`. -/
def spinorTensorUnit (k m : ℕ) (w : SpinorSpace 4) (hw : ‖w‖ = 1) :
    C(RealSpinorSphere k (m + 1), RealSpinorSphere (k + 4) (m + 1)) where
  toFun u :=
    ⟨(EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin (k + 4))) ℝ).symm fun ⟨j, S⟩ =>
        u.1 (j, splitFinsetL S) * w (splitFinsetR S), by
      rw [Metric.mem_sphere, dist_zero_right]
      let eSplit : Finset (Fin (k + 4)) ≃ Finset (Fin k) × Finset (Fin 4) :=
        { toFun := fun S => (splitFinsetL S, splitFinsetR S)
          invFun := fun p => p.1.map (Fin.castAddEmb 4) ∪ p.2.map (Fin.natAddEmb k)
          left_inv := fun S => by
            ext x; simp only [Finset.mem_union, Finset.mem_map, mem_splitFinsetL, mem_splitFinsetR]
            exact Fin.addCases (fun i => ⟨fun h => h.elim (fun ⟨_, hi, h'⟩ => h' ▸ hi) (fun ⟨r, _, h'⟩ => absurd h'.symm (castAdd_ne_natAdd i r)), fun hx => Or.inl ⟨i, hx, rfl⟩⟩)
              (fun r => ⟨fun h => h.elim (fun ⟨i, _, h'⟩ => absurd h' (castAdd_ne_natAdd i r)) (fun ⟨_, hr, h'⟩ => h' ▸ hr), fun hx => Or.inr ⟨r, hx, rfl⟩⟩) x
          right_inv := fun ⟨A, B⟩ => Prod.ext
            (by ext i; simp only [mem_splitFinsetL, Finset.mem_union, Finset.mem_map]; exact ⟨fun h => h.elim (fun ⟨_, hi, h'⟩ => (Fin.castAddEmb 4).injective h' ▸ hi) (fun ⟨r, _, h'⟩ => absurd h'.symm (castAdd_ne_natAdd i r)), fun hi => Or.inl ⟨i, hi, rfl⟩⟩)
            (by ext r; simp only [mem_splitFinsetR, Finset.mem_union, Finset.mem_map]; exact ⟨fun h => h.elim (fun ⟨i, _, h'⟩ => absurd h' (castAdd_ne_natAdd i r)) (fun ⟨_, hr, h'⟩ => (Fin.natAddEmb k).injective h' ▸ hr), fun hr => Or.inr ⟨r, hr, rfl⟩⟩) }
      have hsq : ‖((EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin (k + 4))) ℝ).symm fun ⟨j, S⟩ =>
          u.1 (j, splitFinsetL S) * w (splitFinsetR S))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        calc ∑ j : Fin (m + 1), ∑ S : Finset (Fin (k + 4)), ‖u.1 (j, splitFinsetL S) * w (splitFinsetR S)‖ ^ 2
            = ∑ j : Fin (m + 1), ∑ p : Finset (Fin k) × Finset (Fin 4), (u.1 (j, p.1) ^ 2 * w p.2 ^ 2) :=
                Finset.sum_congr rfl fun j _ => (Equiv.sum_comp eSplit.symm _).symm.trans <|
                  Finset.sum_congr rfl fun p _ => by
                    have hp := eSplit.apply_symm_apply p
                    rw [show splitFinsetL (eSplit.symm p) = p.1 from congrArg Prod.fst hp,
                        show splitFinsetR (eSplit.symm p) = p.2 from congrArg Prod.snd hp, Real.norm_eq_abs, sq_abs, mul_pow]
          _ = (∑ j : Fin (m + 1), ∑ A : Finset (Fin k), u.1 (j, A) ^ 2) * (∑ B : Finset (Fin 4), w B ^ 2) := by
                simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
          _ = 1 := by
                have hu : ∑ j : Fin (m + 1), ∑ A : Finset (Fin k), u.1 (j, A) ^ 2 = 1 := by
                  have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere u); rw [one_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h1; simpa only [Real.norm_eq_abs, sq_abs] using h1
                have hw' : ∑ B : Finset (Fin 4), w B ^ 2 = 1 := by
                  have h1 := congrArg (· ^ 2) hw; rw [one_pow, EuclideanSpace.norm_sq_eq] at h1; simpa only [Real.norm_eq_abs, sq_abs] using h1
                rw [hu, hw', mul_one]
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin (k + 4))) ℝ).symm fun ⟨j, S⟩ => u.1 (j, splitFinsetL S) * w (splitFinsetR S))]⟩
  continuous_toFun := Continuous.subtype_mk ((EuclideanSpace.equiv _ ℝ).symm.continuous.comp <|
    continuous_pi fun ⟨j, S⟩ => ((EuclideanSpace.proj (j, splitFinsetL S)).continuous.comp continuous_subtype_val).mul continuous_const) _

/-- Continuous `Spin(k)`-equivariant and `Sp(1)`-invariant spinor embedding `u ↦ u ⊗ wittenSpinor4`. -/
def spinorTensorPlus (k m : ℕ) :
    C(RealSpinorSphere k (m + 1), RealSpinorSphere (k + 4) (m + 1)) :=
  spinorTensorUnit k m wittenSpinor4 norm_wittenSpinor4

lemma spinorTensorUnit_smul_left (k m : ℕ) (w : SpinorSpace 4) (hw : ‖w‖ = 1)
    (g : SpinGroup k) (u : RealSpinorSphere k (m + 1)) :
    spinorTensorUnit k m w hw (g • u) = spinEmbed (Fin.castAddEmb 4) g • spinorTensorUnit k m w hw u := by
  have hrep : ∀ (a : RealClifford false k) (v : SpinorSpace k) (S : Finset (Fin (k + 4))),
      cliffordRep false (k + 4) (cliffordEmbed (Fin.castAddEmb 4) a)
        ((EuclideanSpace.equiv (Finset (Fin (k + 4))) ℝ).symm fun T => v (splitFinsetL T) * w (splitFinsetR T)) S =
        cliffordRep false k a v (splitFinsetL S) * w (splitFinsetR S) := fun a => by
    induction a using CliffordAlgebra.induction with
    | algebraMap r => intro v S; simp [Algebra.algebraMap_eq_smul_one, mul_assoc]
    | ι x =>
      intro v S
      have hx : x = ∑ i : Fin k, x i • Pi.single (M := fun _ : Fin k => ℝ) i 1 := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum, map_sum, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
        WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [map_smul, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]; congr 1
      rw [cliffordEmbed_ι, extendByZero_single, cliffordRep_ι_single, cliffordRep_ι_single]
      have hflip : flipSign S (Fin.castAddEmb 4 i) = flipSign (splitFinsetL S) i := by
        simp only [flipSign]; congr 1
        refine Finset.card_bij (fun y hy => (⟨y.1, lt_trans (Finset.mem_filter.mp hy).2 i.2⟩ : Fin k))
          (fun y hy => Finset.mem_filter.mpr ⟨mem_splitFinsetL.mpr (by have : (Fin.castAddEmb 4) ⟨y.1, lt_trans (Finset.mem_filter.mp hy).2 i.2⟩ = y := Fin.ext rfl; rw [this]; exact (Finset.mem_filter.mp hy).1), (Finset.mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
          (fun j hj => ⟨Fin.castAddEmb 4 j, Finset.mem_filter.mpr ⟨mem_splitFinsetL.mp (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
      change flipSign S (Fin.castAddEmb 4 i) * _ = (flipSign (splitFinsetL S) i * _) * _
      rw [hflip, mul_assoc]; congr 1
      by_cases hi : Fin.castAddEmb 4 i ∈ S
      · rw [if_pos hi, if_pos (mem_splitFinsetL.mpr hi)]
        have hL : splitFinsetL (S.erase (Fin.castAddEmb 4 i)) = (splitFinsetL S).erase i := by ext j; simp [mem_splitFinsetL, Finset.mem_erase]
        have hR : splitFinsetR (S.erase (Fin.castAddEmb 4 i)) = splitFinsetR S := by ext r; simp only [mem_splitFinsetR, Finset.mem_erase]; exact ⟨fun h => h.2, fun h => ⟨(castAdd_ne_natAdd i r).symm, h⟩⟩
        change v (splitFinsetL (S.erase _)) * w (splitFinsetR (S.erase _)) = _; rw [hL, hR]
      · rw [if_neg hi, if_neg (mt mem_splitFinsetL.mp hi), mul_assoc]
        have hL : splitFinsetL (insert (Fin.castAddEmb 4 i) S) = insert i (splitFinsetL S) := by ext j; simp [mem_splitFinsetL, Finset.mem_insert]
        have hR : splitFinsetR (insert (Fin.castAddEmb 4 i) S) = splitFinsetR S := by ext r; simp only [mem_splitFinsetR, Finset.mem_insert]; exact ⟨fun h => h.resolve_left (castAdd_ne_natAdd i r).symm, Or.inr⟩
        change pinSign false * (v (splitFinsetL (insert _ S)) * w (splitFinsetR (insert _ S))) = _; rw [hL, hR]
    | mul x y ihx ihy =>
      intro v S; simp only [map_mul, Module.End.mul_apply]
      rw [show cliffordRep false (k + 4) (cliffordEmbed (Fin.castAddEmb 4) y) _ =
          (EuclideanSpace.equiv _ ℝ).symm fun T => cliffordRep false k y v (splitFinsetL T) * w (splitFinsetR T) from PiLp.ext fun T => ihy v T, ihx]
    | add x y ihx ihy => intro v S; simp only [map_add, LinearMap.add_apply, PiLp.add_apply, ihx, ihy, add_mul]
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  exact (hrep g.1.1 ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun A => u.1 (j, A)) S).symm

lemma spinorTensorPlus_smul_left (k m : ℕ) (g : SpinGroup k) (u : RealSpinorSphere k (m + 1)) :
    spinorTensorPlus k m (g • u) = spinEmbed (Fin.castAddEmb 4) g • spinorTensorPlus k m u :=
  spinorTensorUnit_smul_left k m wittenSpinor4 norm_wittenSpinor4 g u

lemma spinorTensorPlus_smul_right (k m : ℕ) (q : UnitQuat) (u : RealSpinorSphere k (m + 1)) :
    spinEmbed (Fin.natAddEmb k) (sp1ToSpin4 q) • spinorTensorPlus k m u = spinorTensorPlus k m u := by
  have hsign : ∀ (v : SpinorSpace k) (w : SpinorSpace 4) (r : Fin 4) (S : Finset (Fin (k + 4))),
      cliffordRep false (k + 4) (cliffordEmbed (Fin.natAddEmb k) (e4 r))
        ((EuclideanSpace.equiv _ ℝ).symm fun T => v (splitFinsetL T) * w (splitFinsetR T)) S =
        ((-1 : ℝ) ^ (splitFinsetL S).card) * (v (splitFinsetL S) * cliffordRep false 4 (e4 r) w (splitFinsetR S)) := fun v w r S => by
    rw [cliffordEmbed_ι, extendByZero_single, cliffordRep_ι_single, cliffordRep_ι_single]
    have hflip : flipSign S (Fin.natAddEmb k r) = (-1 : ℝ) ^ (splitFinsetL S).card * flipSign (splitFinsetR S) r := by
      simp only [flipSign, ← pow_add]; congr 1
      have hdisj : Disjoint ((splitFinsetL S).map (Fin.castAddEmb 4)) (((splitFinsetR S).filter (· < r)).map (Fin.natAddEmb k)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨j, _, h⟩; exact castAdd_ne_natAdd i j h.symm
      have heq : S.filter (· < Fin.natAddEmb k r) = (splitFinsetL S).map (Fin.castAddEmb 4) ∪ ((splitFinsetR S).filter (· < r)).map (Fin.natAddEmb k) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, mem_splitFinsetL, mem_splitFinsetR]
        exact Fin.addCases (fun i => ⟨fun ⟨hx, _⟩ => Or.inl ⟨i, hx, rfl⟩, fun h => h.elim (fun ⟨_, hi, h'⟩ => ⟨h' ▸ hi, show (i.1 : ℕ) < k + r.1 by omega⟩) (fun ⟨j, _, h'⟩ => absurd h'.symm (castAdd_ne_natAdd i j))⟩)
          (fun j => ⟨fun ⟨hx, hlt⟩ => Or.inr ⟨j, ⟨hx, by change j.1 < r.1; change k + j.1 < k + r.1 at hlt; omega⟩, rfl⟩,
            fun h => h.elim (fun ⟨i, _, h'⟩ => absurd h' (castAdd_ne_natAdd i j)) (fun ⟨j', ⟨hj', hlt⟩, h'⟩ => ⟨h' ▸ hj', by rw [← h']; change k + j'.1 < k + r.1; omega⟩)⟩) x
      rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    change flipSign S (Fin.natAddEmb k r) * _ = (-1 : ℝ) ^ (splitFinsetL S).card * (v (splitFinsetL S) * (flipSign (splitFinsetR S) r * _))
    rw [hflip]
    by_cases hr : Fin.natAddEmb k r ∈ S
    · rw [if_pos hr, if_pos (mem_splitFinsetR.mpr hr)]
      have hL : splitFinsetL (S.erase (Fin.natAddEmb k r)) = splitFinsetL S := by ext i; simp only [mem_splitFinsetL, Finset.mem_erase]; exact ⟨fun h => h.2, fun h => ⟨castAdd_ne_natAdd i r, h⟩⟩
      have hR : splitFinsetR (S.erase (Fin.natAddEmb k r)) = (splitFinsetR S).erase r := by ext j; simp [mem_splitFinsetR, Finset.mem_erase]
      change _ * (v (splitFinsetL (S.erase _)) * w (splitFinsetR (S.erase _))) = _; rw [hL, hR]; ring
    · rw [if_neg hr, if_neg (mt mem_splitFinsetR.mp hr)]
      have hL : splitFinsetL (insert (Fin.natAddEmb k r) S) = splitFinsetL S := by ext i; simp only [mem_splitFinsetL, Finset.mem_insert]; exact ⟨fun h => h.resolve_left (castAdd_ne_natAdd i r), Or.inr⟩
      have hR : splitFinsetR (insert (Fin.natAddEmb k r) S) = insert r (splitFinsetR S) := by ext j; simp [mem_splitFinsetR, Finset.mem_insert]
      change _ * (pinSign false * (v (splitFinsetL (insert _ S)) * w (splitFinsetR (insert _ S)))) = _; rw [hL, hR]; ring
  have hpair : ∀ (v : SpinorSpace k) (w : SpinorSpace 4) (r₁ r₂ : Fin 4) (S : Finset (Fin (k + 4))),
      cliffordRep false (k + 4) (cliffordEmbed (Fin.natAddEmb k) (e4 r₁ * e4 r₂))
        ((EuclideanSpace.equiv _ ℝ).symm fun T => v (splitFinsetL T) * w (splitFinsetR T)) S =
        v (splitFinsetL S) * cliffordRep false 4 (e4 r₁ * e4 r₂) w (splitFinsetR S) := fun v w r₁ r₂ S => by
    rw [map_mul, map_mul, Module.End.mul_apply]
    let v' : SpinorSpace k := (EuclideanSpace.equiv _ ℝ).symm fun A => (-1 : ℝ) ^ A.card * v A
    rw [show cliffordRep false (k + 4) (cliffordEmbed (Fin.natAddEmb k) (e4 r₂)) _ =
        (EuclideanSpace.equiv _ ℝ).symm fun T => v' (splitFinsetL T) * (cliffordRep false 4 (e4 r₂) w) (splitFinsetR T) from
        PiLp.ext fun T => by rw [hsign v w r₂ T]; change _ = ((-1 : ℝ) ^ (splitFinsetL T).card * v (splitFinsetL T)) * _; ring, hsign v' _ r₁ S]
    change (-1 : ℝ) ^ (splitFinsetL S).card * (((-1 : ℝ) ^ (splitFinsetL S).card * v (splitFinsetL S)) * _) = _
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, map_mul]; rfl
  let P : RealClifford false 4 → Prop := fun a =>
    ∀ (v : SpinorSpace k) (w : SpinorSpace 4) (S : Finset (Fin (k + 4))),
      cliffordRep false (k + 4) (cliffordEmbed (Fin.natAddEmb k) a)
        ((EuclideanSpace.equiv _ ℝ).symm fun T => v (splitFinsetL T) * w (splitFinsetR T)) S =
        v (splitFinsetL S) * cliffordRep false 4 a w (splitFinsetR S)
  have hmul : ∀ {a b}, P a → P b → P (a * b) := fun {a b} ha hb v w S => by
    rw [map_mul, map_mul, Module.End.mul_apply,
      show cliffordRep false (k + 4) (cliffordEmbed (Fin.natAddEmb k) b) _ =
        (EuclideanSpace.equiv _ ℝ).symm fun T => v (splitFinsetL T) * cliffordRep false 4 b w (splitFinsetR T) from PiLp.ext fun T => hb v w T, ha, map_mul]; rfl
  have hvol : P vol4 := by
    rw [show vol4 = (e4 0 * e4 1) * (e4 2 * e4 3) by simp only [vol4, mul_assoc]]
    exact hmul (fun v w S => hpair v w 0 1 S) (fun v w S => hpair v w 2 3 S)
  have hev : ∀ (v : SpinorSpace k) (w : SpinorSpace 4) (S : Finset (Fin (k + 4))),
      ((EuclideanSpace.equiv _ ℝ).symm fun T => v (splitFinsetL T) * w (splitFinsetR T)) S = v (splitFinsetL S) * w (splitFinsetR S) := fun _ _ _ => rfl
  have hpP : P pPlus4 := fun v w S => by
    simp only [pPlus4, map_smul, map_add, map_one, LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hev, hvol v w S]; ring
  have hpM : P pMinus4 := fun v w S => by
    simp only [pMinus4, map_smul, map_sub, map_one, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hev, hvol v w S]; ring
  have hqe : P (quatEven q.1) := fun v w S => by
    simp only [quatEven, Algebra.algebraMap_eq_smul_one, map_add, map_smul, map_one, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hev, hpair v w 0 1 S, hpair v w 0 2 S, hpair v w 0 3 S]; ring
  have hsp1 : P (sp1Clifford q.1) := fun v w S => by
    simp only [sp1Clifford, map_add, LinearMap.add_apply, PiLp.add_apply, hpP v w S, hmul hpM hqe v w S]; ring
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  exact (hsp1 ((EuclideanSpace.equiv _ ℝ).symm fun A => u.1 (j, A)) wittenSpinor4 S).trans (by
    rw [show cliffordRep false 4 (sp1Clifford q.1) wittenSpinor4 = wittenSpinor4 from sp1ToSpin4_smul_wittenSpinor4 q]; rfl)

/-- Sanity check: `sp1ToSpin4 (-1)` acts as `-I` on `ℝ⁴` while fixing `wittenSpinor4`. -/
theorem sp1ToSpin4_sanity :
    let q : UnitQuat := ⟨-1, by simp⟩
    (spinToSO 4 (sp1ToSpin4 q)).1 *ᵥ (Pi.single 0 1) = -(Pi.single 0 1) ∧
    cliffordRep false 4 (sp1ToSpin4 q).1.1 wittenSpinor4 = wittenSpinor4 := by
  refine ⟨?_, sp1ToSpin4_smul_wittenSpinor4 _⟩
  rw [spinToSO_sp1ToSpin4_mulVec]; funext i; have h := (quatLeftMulVec_single (-1 : ℍ)).1
  match i with | 0 => exact h.1.trans (by simp) | 1 => exact h.2.1.trans (by simp) | 2 => exact h.2.2.1.trans (by simp) | 3 => exact h.2.2.2.trans (by simp)

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
