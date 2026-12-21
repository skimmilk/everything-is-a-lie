/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.Classical.SpAndSOCharacters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Compact Spin Group `Spin(n)` and Double Cover `Spin(n) → SO(n)` via Clifford Algebras
Constructs `CompactSpin n` in every dimension `n : ℕ` inside the real negative-definite Clifford
algebra `Cl n = CliffordAlgebra (negSqQ n)` (`ι u * ι u = -‖u‖²`), proving:
1. Householder reflections via twisted Clifford conjugation (`clifford_reflection`, `reflectMat`).
2. Double cover `spinCoverHom n : CompactSpin n →* CompactSO n`, Givens lifts (`spinGivens`),
   and Cartan–Dieudonné surjectivity (`spinCoverHom_surjective`).
3. Exact `ℤ₂` kernel `ker_spinCoverHom` (`n ≥ 2`) via Clifford contraction and the exterior Euler operator.
4. Volume element `volElem k ∈ CompactSpin (2 * k)`, exact center classification for all `n ≥ 3`
   (`ℤ₂`, `ℤ₄`, `ℤ₂ × ℤ₂`), and concrete verifications for `Spin(7)`, `Spin(8)`, and `Spin(10)`.
-/

noncomputable section
namespace EverythingIsALie.CompactLie.Spin
open scoped Matrix
open CliffordAlgebra

/-! ### 1. Negative-Definite Euclidean Clifford Algebra `Cl n` and Householder Reflections -/
abbrev E (n : ℕ) := Fin n → ℝ
abbrev CompactSO (n : ℕ) := EverythingIsALie.CompactLie.CompactSO n
abbrev dot {n : ℕ} (x y : E n) : ℝ := x ⬝ᵥ y
def basisVec {n : ℕ} (i : Fin n) : E n := Pi.single i (1 : ℝ)
@[simp] private lemma compactSO_one_val {n : ℕ} : (1 : CompactSO n).1.1 = 1 := rfl
@[simp] private lemma compactSO_mul_val {n : ℕ} (A B : CompactSO n) : (A * B).1.1 = A.1.1 * B.1.1 := rfl
lemma dot_basisVec_self {n : ℕ} (i : Fin n) : dot (basisVec i) (basisVec i) = 1 := by simp [dot, basisVec]
lemma dot_basisVec_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : dot (basisVec i) (basisVec j) = 0 := by
  simp [dot, basisVec, Pi.single_eq_of_ne h.symm]
/-- Negative-definite Euclidean quadratic form `Q(x) = -∑ i, (x i)²`. -/
def negSqQ (n : ℕ) : QuadraticForm ℝ (E n) :=
  LinearMap.BilinMap.toQuadraticMap <| LinearMap.mk₂ ℝ (fun x y : E n => -dot x y)
    (fun _ _ _ => by simp [dot, add_dotProduct]; ring) (fun _ _ _ => by simp [dot, smul_dotProduct])
    (fun _ _ _ => by simp [dot, dotProduct_add]; ring) (fun _ _ _ => by simp [dot, dotProduct_smul])
lemma negSqQ_apply {n : ℕ} (x : E n) : negSqQ n x = -dot x x := rfl
lemma negSqQ_eq_neg_sum_sq {n : ℕ} (x : E n) : negSqQ n x = -(∑ i : Fin n, (x i) ^ 2) := by simp [negSqQ_apply, dot, dotProduct, sq]
lemma polar_negSqQ {n : ℕ} (x y : E n) : QuadraticMap.polar (negSqQ n) x y = -2 * dot x y := by
  simp only [QuadraticMap.polar, negSqQ_apply, dot, add_dotProduct, dotProduct_add, dotProduct_comm y x]; ring
abbrev Cl (n : ℕ) := CliffordAlgebra (negSqQ n)
abbrev clι (n : ℕ) : E n →ₗ[ℝ] Cl n := CliffordAlgebra.ι (negSqQ n)
lemma clι_injective (n : ℕ) : Function.Injective (clι n) := fun _ _ h => by
  simpa [clι, equivExterior, changeForm_ι] using congrArg (equivExterior (negSqQ n)) h
lemma algebraMap_cl_injective (n : ℕ) : Function.Injective (algebraMap ℝ (Cl n)) := fun _ _ h => by
  simpa [equivExterior, changeForm_algebraMap] using congrArg (equivExterior (negSqQ n)) h
lemma ι_mul_ι_add_swap {n : ℕ} (x y : E n) : clι n x * clι n y + clι n y * clι n x = algebraMap ℝ (Cl n) (-2 * dot x y) := by
  simpa [polar_negSqQ] using CliffordAlgebra.ι_mul_ι_add_swap (Q := negSqQ n) x y
lemma ι_mul_ι_unit {n : ℕ} {u : E n} (hu : dot u u = 1) : clι n u * clι n u = -1 := by
  rw [ι_sq_scalar, negSqQ_apply, hu, map_neg, map_one]
lemma ι_basisVec_anticomm {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    clι n (basisVec i) * clι n (basisVec j) = -(clι n (basisVec j) * clι n (basisVec i)) := by
  have h0 := ι_mul_ι_add_swap (basisVec i) (basisVec j); rw [dot_basisVec_ne h, mul_zero, map_zero] at h0; exact eq_neg_of_add_eq_zero_left h0
def reflect {n : ℕ} (u v : E n) : E n := v - (2 * dot u v) • u
def reflectMat {n : ℕ} (u : E n) : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.of (fun i j => 2 * u i * u j)
lemma reflectMat_mulVec {n : ℕ} (u v : E n) : reflectMat u *ᵥ v = reflect u v := by
  rw [reflectMat, Matrix.sub_mulVec, Matrix.one_mulVec]; ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dot]
  rw [show ∑ j : Fin n, 2 * u i * u j * v j = 2 * (∑ j : Fin n, u j * v j) * u i by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring]
lemma reflectMat_mul_self {n : ℕ} {u : E n} (hu : dot u u = 1) : reflectMat u * reflectMat u = 1 := by
  ext i k
  have h1 : (reflectMat u * reflectMat u) i k = ((1 : Matrix (Fin n) (Fin n) ℝ) i k - 2 * u i * u k) -
      (2 * u i * u k - ∑ j : Fin n, (2 * u i * u j) * (2 * u j * u k)) := by
    simp only [reflectMat, Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply, mul_sub, sub_mul, Finset.sum_sub_distrib,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, show ∑ j : Fin n, (2 * u i * u j) * (2 * u j * u k) = 4 * u i * u k * dot u u by rw [dot, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, hu]; ring
lemma reflectMat_mem_orthogonal {n : ℕ} {u : E n} (hu : dot u u = 1) : reflectMat u ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, show (reflectMat u)ᵀ = reflectMat u by ext i j; simp only [reflectMat, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, eq_comm]; ring, reflectMat_mul_self hu]
lemma reflectMat_det {n : ℕ} {u : E n} (hu : dot u u = 1) : (reflectMat u).det = -1 := by
  rw [show reflectMat u = 1 + Matrix.replicateCol Unit ((-2 : ℝ) • u) * Matrix.replicateRow Unit u by
    ext i j; simp only [reflectMat, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_unique]; ring,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]; change 1 + -2 * dot u u = -1; rw [hu]; norm_num
lemma reflectMat_basisVec {n : ℕ} (a : Fin n) : reflectMat (basisVec a) = Matrix.diagonal (fun i => if i = a then (-1 : ℝ) else 1) := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hia : i = a <;> (simp [reflectMat, basisVec, hia]; try norm_num)
  · simp only [reflectMat, basisVec, Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.of_apply, Matrix.diagonal_apply_ne _ hij, Pi.single_apply]
    by_cases hia : i = a <;> [ (subst hia; simp [Ne.symm hij]); simp [hia] ]
theorem clifford_reflection {n : ℕ} {u : E n} (hu : dot u u = 1) (v : E n) : clι n u * clι n v * clι n u = clι n (reflect u v) := by
  rw [eq_sub_of_add_eq (ι_mul_ι_add_swap u v), sub_mul, mul_assoc, ι_mul_ι_unit hu, mul_neg, mul_one,
    sub_neg_eq_add, ← Algebra.smul_def, reflect, map_sub, map_smul]; simp only [neg_mul, neg_smul, sub_eq_add_neg, add_comm]
theorem clifford_pair_conj {n : ℕ} {u₁ u₂ : E n} (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) (v : E n) :
    (clι n u₁ * clι n u₂) * clι n v * (clι n u₂ * clι n u₁) = clι n ((reflectMat u₁ * reflectMat u₂) *ᵥ v) := by
  rw [show (clι n u₁ * clι n u₂) * clι n v * (clι n u₂ * clι n u₁) = clι n u₁ * (clι n u₂ * clι n v * clι n u₂) * clι n u₁ by simp only [mul_assoc],
    clifford_reflection h₂, clifford_reflection h₁, ← Matrix.mulVec_mulVec, reflectMat_mulVec, reflectMat_mulVec]

/-! ### 2. `CompactSpin n`, Double Cover `spinCoverHom`, Givens Lifts, and Surjectivity -/
def spinGenSet (n : ℕ) : Set (Cl n)ˣ := { g | ∃ u₁ u₂ : E n, dot u₁ u₁ = 1 ∧ dot u₂ u₂ = 1 ∧ g.val = clι n u₁ * clι n u₂ }
set_option linter.dupNamespace false in
/-- Compact spin group `Spin(n)` as the subgroup of `(Cl n)ˣ` generated by unit-vector pairs. -/
def CompactSpin (n : ℕ) : Subgroup (Cl n)ˣ := Subgroup.closure (spinGenSet n)
def spinPairUnit {n : ℕ} {u₁ u₂ : E n} (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) : (Cl n)ˣ where
  val := clι n u₁ * clι n u₂; inv := clι n u₂ * clι n u₁
  val_inv := by rw [mul_assoc, ← mul_assoc (clι n u₂), ι_mul_ι_unit h₂]; simp [ι_mul_ι_unit h₁]
  inv_val := by rw [mul_assoc, ← mul_assoc (clι n u₁), ι_mul_ι_unit h₁]; simp [ι_mul_ι_unit h₂]
def spinPair {n : ℕ} {u₁ u₂ : E n} (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) : CompactSpin n :=
  ⟨spinPairUnit h₁ h₂, Subgroup.subset_closure ⟨u₁, u₂, h₁, h₂, rfl⟩⟩
def reflectPairSO {n : ℕ} {u₁ u₂ : E n} (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) : CompactSO n :=
  ⟨⟨reflectMat u₁ * reflectMat u₂, Submonoid.mul_mem _ (reflectMat_mem_orthogonal h₁) (reflectMat_mem_orthogonal h₂)⟩,
    by rw [Matrix.det_mul, reflectMat_det h₁, reflectMat_det h₂]; norm_num⟩
private lemma units_inv_eq_of_val {n : ℕ} {g : (Cl n)ˣ} {u₁ u₂ : E n}
    (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) (hg : g.val = clι n u₁ * clι n u₂) : g.inv = clι n u₂ * clι n u₁ := by
  have heq : g = spinPairUnit h₁ h₂ := Units.ext hg; rw [heq]; rfl
theorem spin_involute {n : ℕ} (g : CompactSpin n) : involute g.1.val = g.1.val := by
  suffices ∀ x : (Cl n)ˣ, x ∈ CompactSpin n → involute x.val = x.val from this g.1 g.2
  intro x hx; induction hx using Subgroup.closure_induction with
  | mem _ hx => rcases hx with ⟨_, _, _, _, hx⟩; rw [hx, map_mul, involute_ι, involute_ι, neg_mul_neg]
  | one => simp
  | mul _ _ _ _ hx hy => simp [hx, hy]
  | inv x _ hx => simpa [mul_assoc] using congrArg (· * x.inv) (show involute x.inv * x.val = 1 by rw [← hx, ← map_mul, Units.inv_val, map_one])
theorem spin_reverse {n : ℕ} (g : CompactSpin n) : reverse g.1.val = g.1.inv := by
  suffices ∀ x : (Cl n)ˣ, x ∈ CompactSpin n → reverse x.val = x.inv from this g.1 g.2
  intro x hx; induction hx using Subgroup.closure_induction with
  | mem _ hx => rcases hx with ⟨_, _, h₁, h₂, hx⟩; rw [hx, reverse.map_mul, reverse_ι, reverse_ι, units_inv_eq_of_val h₁ h₂ hx]
  | one => simp
  | mul x y _ _ hx hy => change reverse (x.val * y.val) = y.inv * x.inv; rw [reverse.map_mul, hx, hy]
  | inv x _ hx => change reverse x.inv = x.val; rw [← hx, reverse_reverse]
theorem spin_mul_reverse {n : ℕ} (g : CompactSpin n) : g.1.val * reverse g.1.val = 1 := by rw [spin_reverse, Units.val_inv]
theorem spin_exists_SO {n : ℕ} (g : CompactSpin n) : ∃ O : CompactSO n, ∀ v : E n, g.1.val * clι n v * g.1.inv = clι n (O.1.1 *ᵥ v) := by
  suffices ∀ x : (Cl n)ˣ, x ∈ CompactSpin n → ∃ O : CompactSO n, ∀ v : E n, x.val * clι n v * x.inv = clι n (O.1.1 *ᵥ v) from this g.1 g.2
  intro x hx; induction hx using Subgroup.closure_induction with
  | mem _ hx => rcases hx with ⟨_, _, h₁, h₂, hx⟩
                exact ⟨reflectPairSO h₁ h₂, fun v => by rw [hx, units_inv_eq_of_val h₁ h₂ hx]; exact clifford_pair_conj h₁ h₂ v⟩
  | one => exact ⟨1, fun v => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨Ox, hOx⟩ := hx; obtain ⟨Oy, hOy⟩ := hy; refine ⟨Ox * Oy, fun v => ?_⟩
    change (x.val * y.val) * clι n v * (y.inv * x.inv) = clι n ((Ox.1.1 * Oy.1.1) *ᵥ v)
    rw [show (x.val * y.val) * clι n v * (y.inv * x.inv) = x.val * (y.val * clι n v * y.inv) * x.inv by simp only [mul_assoc], hOy, hOx, Matrix.mulVec_mulVec]
  | inv x _ hx =>
    obtain ⟨Ox, hOx⟩ := hx; refine ⟨Ox⁻¹, fun v => ?_⟩; change x.inv * clι n v * x.val = clι n (Ox⁻¹.1.1 *ᵥ v)
    have hinv : Ox.1.1 *ᵥ (Ox⁻¹.1.1 *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, ← compactSO_mul_val, mul_inv_cancel, compactSO_one_val, Matrix.one_mulVec]
    have h1 := congrArg (fun z => x.inv * z * x.val) (hOx (Ox⁻¹.1.1 *ᵥ v)); rw [hinv] at h1
    rw [← h1]; simp only [mul_assoc, Units.inv_val, mul_one]; simp only [← mul_assoc, Units.inv_val, one_mul]
private lemma compactSO_ext_mulVec {n : ℕ} {O₁ O₂ : CompactSO n} (h : ∀ v : E n, O₁.1.1 *ᵥ v = O₂.1.1 *ᵥ v) : O₁ = O₂ := by
  apply Subtype.ext; apply Subtype.ext; ext i j; simpa [basisVec, Matrix.mulVec_single] using congrFun (h (basisVec j)) i
/-- The double covering homomorphism `Spin(n) →* SO(n)` in arbitrary dimension `n`. -/
def spinCoverHom (n : ℕ) : CompactSpin n →* CompactSO n where
  toFun g := Classical.choose (spin_exists_SO g)
  map_one' := compactSO_ext_mulVec fun v => clι_injective n <| by simpa using (Classical.choose_spec (spin_exists_SO (1 : CompactSpin n)) v).symm
  map_mul' g₁ g₂ := compactSO_ext_mulVec fun v => clι_injective n <| by
    rw [← Classical.choose_spec (spin_exists_SO (g₁ * g₂)) v, compactSO_mul_val, ← Matrix.mulVec_mulVec]
    change (g₁.1.val * g₂.1.val) * clι n v * (g₂.1.inv * g₁.1.inv) = _
    rw [show (g₁.1.val * g₂.1.val) * clι n v * (g₂.1.inv * g₁.1.inv) = g₁.1.val * (g₂.1.val * clι n v * g₂.1.inv) * g₁.1.inv by simp only [mul_assoc],
      Classical.choose_spec (spin_exists_SO g₂) v, Classical.choose_spec (spin_exists_SO g₁)]
theorem spinCoverHom_spec {n : ℕ} (g : CompactSpin n) (v : E n) :
    g.1.val * clι n v * g.1.inv = clι n ((spinCoverHom n g).1.1 *ᵥ v) := Classical.choose_spec (spin_exists_SO g) v
theorem spinCoverHom_eq_of_conj {n : ℕ} {g : CompactSpin n} {O : CompactSO n}
    (h : ∀ v : E n, g.1.val * clι n v * g.1.inv = clι n (O.1.1 *ᵥ v)) : spinCoverHom n g = O :=
  compactSO_ext_mulVec fun v => clι_injective n <| (spinCoverHom_spec g v).symm.trans (h v)
theorem spinCoverHom_spinPair {n : ℕ} {u₁ u₂ : E n} (h₁ : dot u₁ u₁ = 1) (h₂ : dot u₂ u₂ = 1) :
    spinCoverHom n (spinPair h₁ h₂) = reflectPairSO h₁ h₂ := spinCoverHom_eq_of_conj fun v => clifford_pair_conj h₁ h₂ v
/-- Spin lift of the Givens rotation by `θ` in the `(i, j)`-plane: `cos(θ/2) + sin(θ/2) ι e_i ι e_j`. -/
def spinGivens {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) : CompactSpin n :=
  spinPair (dot_basisVec_self i) (by
    show dot ((-Real.cos (θ / 2)) • basisVec i + Real.sin (θ / 2) • basisVec j) ((-Real.cos (θ / 2)) • basisVec i + Real.sin (θ / 2) • basisVec j) = 1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_basisVec_self, dot_basisVec_ne hij, dot_basisVec_ne hij.symm]
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)])
theorem spinGivens_val {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (spinGivens hij θ).1.val = Real.cos (θ / 2) • (1 : Cl n) + Real.sin (θ / 2) • (clι n (basisVec i) * clι n (basisVec j)) := by
  change clι n (basisVec i) * clι n ((-Real.cos (θ / 2)) • basisVec i + Real.sin (θ / 2) • basisVec j) = _
  rw [map_add, map_smul, map_smul, mul_add, mul_smul_comm, mul_smul_comm, ι_mul_ι_unit (dot_basisVec_self i)]; simp only [neg_smul, smul_neg, neg_neg]
theorem spinCoverHom_spinGivens_basisVec {n : ℕ} {i j : Fin n} (hij : i ≠ j) (θ : ℝ) :
    (spinCoverHom n (spinGivens hij θ)).1.1 *ᵥ basisVec i = Real.cos θ • basisVec i + Real.sin θ • basisVec j ∧
    (spinCoverHom n (spinGivens hij θ)).1.1 *ᵥ basisVec j = (-Real.sin θ) • basisVec i + Real.cos θ • basisVec j := by
  have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by have := Real.cos_two_mul (θ / 2); rwa [mul_div_cancel₀ θ (by norm_num)] at this
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by have := Real.sin_two_mul (θ / 2); rwa [mul_div_cancel₀ θ (by norm_num)] at this
  have hsq := Real.sin_sq_add_cos_sq (θ / 2); rw [spinGivens, spinCoverHom_spinPair]
  constructor <;>
  · ext k; simp only [reflectPairSO, ← Matrix.mulVec_mulVec, reflectMat_mulVec, reflect, add_dotProduct, dotProduct_sub,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      dot_basisVec_self, dot_basisVec_ne hij, dot_basisVec_ne hij.symm]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [basisVec, hki, hkj, hij, hij.symm] <;> nlinarith
private lemma orthogonal_prod_reflections {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ) (hO : O ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ L : List {u : E n // dot u u = 1}, (L.map (fun u => reflectMat u.1)).prod * O = 1 := by
  have hpres : ∀ {M : Matrix (Fin n) (Fin n) ℝ}, M ∈ Matrix.orthogonalGroup (Fin n) ℝ → ∀ x y : E n, dot (M *ᵥ x) (M *ᵥ y) = dot x y :=
    fun hM x y => by rw [Matrix.mem_orthogonalGroup_iff'] at hM; rw [dot, dot, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hM, Matrix.vecMul_one]
  let S : Matrix (Fin n) (Fin n) ℝ → Finset (Fin n) := fun M => Finset.univ.filter (fun i => M *ᵥ basisVec i ≠ basisVec i)
  suffices ∀ m (M : Matrix (Fin n) (Fin n) ℝ), M ∈ Matrix.orthogonalGroup (Fin n) ℝ → (S M).card ≤ m →
      ∃ L : List {u : E n // dot u u = 1}, (L.map (fun u => reflectMat u.1)).prod * M = 1 from this (S O).card O hO le_rfl
  intro m; induction m with
  | zero =>
    intro M _ hcard; refine ⟨[], ?_⟩; rw [List.map_nil, List.prod_nil, one_mul]; ext i j
    have hMj : M *ᵥ basisVec j = basisVec j := by have hj : j ∉ S M := by rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]; simp
                                                  simpa [S, Finset.mem_filter] using hj
    simpa [basisVec, Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun hMj i
  | succ m ih =>
    intro M hM hcard; by_cases hempty : S M = ∅
    · exact ih M hM (by simp [hempty])
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      set v := M *ᵥ basisVec i; set w := v - basisVec i
      have hww : 0 < dot w w := by
        obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by by_contra h; push Not at h; exact sub_ne_zero.mpr (Finset.mem_filter.mp hi).2 (funext h)
        exact Finset.sum_pos' (fun j _ => mul_self_nonneg (w j)) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
      set r := Real.sqrt (dot w w); have hr : 0 < r := Real.sqrt_pos.mpr hww; have hr2 : r * r = dot w w := Real.mul_self_sqrt (le_of_lt hww)
      set u := r⁻¹ • w
      have hu : dot u u = 1 := by simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]; change r⁻¹ * (r⁻¹ * dot w w) = 1; rw [← hr2]; field_simp [ne_of_gt hr]
      have hvv : dot v v = 1 := by simpa [v, dot_basisVec_self] using hpres hM (basisVec i) (basisVec i)
      have h2wv : 2 * dot w v = dot w w := by simp only [w, sub_dotProduct, dotProduct_sub, dotProduct_comm (basisVec i) v, hvv, dot_basisVec_self]; ring
      have hrefl_v : reflect u v = basisVec i := by
        simp only [reflect, u, smul_dotProduct, smul_eq_mul]; change v - (2 * (r⁻¹ * dot w v)) • (r⁻¹ • w) = basisVec i
        rw [show 2 * (r⁻¹ * dot w v) = r⁻¹ * (2 * dot w v) by ring, h2wv, ← hr2, smul_smul, show r⁻¹ * (r * r) * r⁻¹ = 1 by field_simp [ne_of_gt hr], one_smul]; simp [w]
      have hsub : S (reflectMat u * M) ⊂ S M := Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj => by
        by_contra hjM; have hMj : M *ᵥ basisVec j = basisVec j := by simpa [S, Finset.mem_filter] using hjM
        have hji : j ≠ i := fun h => hjM (h ▸ hi)
        have hdot_wj : dot w (basisVec j) = 0 := by
          simp only [w, sub_dotProduct]; change dot v (basisVec j) - dot (basisVec i) (basisVec j) = 0
          rw [show dot v (basisVec j) = dot (M *ᵥ basisVec i) (M *ᵥ basisVec j) by rw [hMj], hpres hM, dot_basisVec_ne hji.symm, sub_self]
        exact (Finset.mem_filter.mp hj).2 (by rw [← Matrix.mulVec_mulVec, hMj, reflectMat_mulVec, reflect]; simp only [u, smul_dotProduct, smul_eq_mul]
                                              change basisVec j - (2 * (r⁻¹ * dot w (basisVec j))) • u = basisVec j; rw [hdot_wj]; simp),
        fun heq => (Finset.mem_filter.mp (heq ▸ hi : i ∈ S (reflectMat u * M))).2 (by rw [← Matrix.mulVec_mulVec, reflectMat_mulVec]; exact hrefl_v)⟩
      obtain ⟨L, hL⟩ := ih (reflectMat u * M) (Submonoid.mul_mem _ (reflectMat_mem_orthogonal hu) hM) (Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard))
      exact ⟨L ++ [⟨u, hu⟩], by simpa [List.map_append, List.prod_append, mul_assoc] using hL⟩
private lemma exists_spin_of_even_reflections {n : ℕ} :
    ∀ (L : List {u : E n // dot u u = 1}), Even L.length → ∃ g : CompactSpin n, (spinCoverHom n g).1.1 = (L.map (fun u => reflectMat u.1)).prod
  | [], _ => ⟨1, by rw [map_one]; rfl⟩
  | [_], h => absurd h (by simp [Nat.not_even_one])
  | a :: b :: t, h => by
    obtain ⟨g, hg⟩ := exists_spin_of_even_reflections t (by rcases h with ⟨k, hk⟩; exact ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩)
    exact ⟨spinPair a.2 b.2 * g, by rw [map_mul, compactSO_mul_val, spinCoverHom_spinPair, hg]; simp [reflectPairSO, mul_assoc]⟩
/-- Cartan–Dieudonné surjectivity: `spinCoverHom n : Spin(n) →* SO(n)` is surjective for all `n`. -/
theorem spinCoverHom_surjective (n : ℕ) : Function.Surjective (spinCoverHom n) := by
  have hrev : ∀ L : List {u : E n // dot u u = 1}, (L.map (fun u => reflectMat u.1)).prod * (L.reverse.map (fun u => reflectMat u.1)).prod = 1 := fun L => by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one]
      rw [mul_assoc (reflectMat a.1), ← mul_assoc (t.map _).prod, ih, one_mul, reflectMat_mul_self a.2]
  have hdetL : ∀ L : List {u : E n // dot u u = 1}, ((L.map (fun u => reflectMat u.1)).prod).det = (-1 : ℝ) ^ L.length := fun L => by
    induction L with | nil => simp | cons a t ih => rw [List.map_cons, List.prod_cons, List.length_cons, Matrix.det_mul, reflectMat_det a.2, ih, pow_succ']
  intro O; obtain ⟨L, hL⟩ := orthogonal_prod_reflections O.1.1 O.1.2
  have hOeq : O.1.1 = (L.reverse.map (fun u => reflectMat u.1)).prod := by
    have h1 := congrArg ((L.reverse.map (fun u => reflectMat u.1)).prod * ·) hL
    rwa [← mul_assoc, show (L.reverse.map (fun u => reflectMat u.1)).prod * (L.map (fun u => reflectMat u.1)).prod = 1 by simpa using hrev L.reverse, one_mul, mul_one] at h1
  have hdet : (-1 : ℝ) ^ L.reverse.length = 1 := by rw [← hdetL, ← hOeq]; exact O.2
  obtain ⟨g, hg⟩ := exists_spin_of_even_reflections L.reverse ((Nat.even_or_odd _).resolve_right fun ho => by rw [Odd.neg_one_pow ho] at hdet; norm_num at hdet)
  exact ⟨g, Subtype.ext (Subtype.ext (hg.trans hOeq.symm))⟩

/-! ### 3. Exact `ℤ₂` Kernel via Clifford Contraction and Exterior Euler Operator -/
/-- Supercommutator with a vector equals left Clifford contraction by the polarized linear form. -/
theorem ι_mul_sub_involute_mul_ι {n : ℕ} (a : E n) (x : Cl n) :
    clι n a * x - involute x * clι n a = contractLeft ((negSqQ n).polarBilin a) x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [Algebra.commutes]
  | add _ _ hx hy => rw [mul_add, map_add, add_mul, map_add, ← hx, ← hy]; abel
  | ι_mul y b ih =>
    rw [map_mul, involute_ι, neg_mul, neg_mul, sub_neg_eq_add, contractLeft_ι_mul, ← ih, ← mul_assoc,
      CliffordAlgebra.ι_mul_ι_comm (Q := negSqQ n) a b, sub_mul, ← Algebra.smul_def, QuadraticMap.polarBilin_apply_apply]; simp only [mul_assoc, mul_sub]; abel
private abbrev extι (n : ℕ) : E n →ₗ[ℝ] ExteriorAlgebra ℝ (E n) := ExteriorAlgebra.ι ℝ
private abbrev extC (n : ℕ) := contractLeft (R := ℝ) (M := E n) (Q := (0 : QuadraticForm ℝ (E n)))
private def eulerOp (n : ℕ) : ExteriorAlgebra ℝ (E n) →ₗ[ℝ] ExteriorAlgebra ℝ (E n) :=
  ∑ i : Fin n, (LinearMap.mulLeft ℝ (extι n (basisVec i))).comp (extC n (LinearMap.proj i))
private lemma eulerOp_homogeneous {n k : ℕ} {y : ExteriorAlgebra ℝ (E n)} (hy : y ∈ (LinearMap.range (extι n)) ^ k) :
    eulerOp n y = (k : ℝ) • y := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => simp [eulerOp, extC, contractLeft_algebraMap]
  | add _ _ _ _ _ ihx ihy => rw [map_add, ihx, ihy, smul_add]
  | mem_mul _ ha _ x _ ih =>
    obtain ⟨v, rfl⟩ := ha
    have hmul : eulerOp n (extι n v * x) = extι n v * x + extι n v * eulerOp n x := by
      simp only [eulerOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
      have hterm : ∀ i : Fin n, extι n (basisVec i) * extC n (LinearMap.proj i) (extι n v * x) =
          (v i • extι n (basisVec i)) * x + extι n v * (extι n (basisVec i) * extC n (LinearMap.proj i) x) := fun i => by
        change extι n (basisVec i) * extC n (LinearMap.proj i) (CliffordAlgebra.ι (0 : QuadraticForm ℝ (E n)) v * x) = _
        rw [extC, contractLeft_ι_mul, LinearMap.proj_apply, mul_sub, mul_smul_comm, ← smul_mul_assoc, ← mul_assoc]
        have hanti : extι n (basisVec i) * extι n v = -(extι n v * extι n (basisVec i)) := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (basisVec i) v)
        change (v i • extι n (basisVec i)) * x - (extι n (basisVec i) * extι n v) * _ = _; rw [hanti, neg_mul, sub_neg_eq_add, mul_assoc]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        show ∑ i : Fin n, v i • extι n (basisVec i) = extι n v by simp_rw [← map_smul]; rw [← map_sum]; congr 1; ext j; simp [basisVec, Finset.sum_apply, Pi.single_apply]]
    rw [hmul, ih, mul_smul_comm, Nat.cast_succ, add_smul, one_smul, add_comm]
open scoped Classical in
/-- An even element of `Cl n` that commutes with all vectors is a scalar. -/
theorem even_central_eq_algebraMap {n : ℕ} {x : Cl n} (heven : involute x = x) (hcomm : ∀ v : E n, clι n v * x = x * clι n v) :
    ∃ c : ℝ, x = algebraMap ℝ (Cl n) c := by
  have hcontr : ∀ i : Fin n, contractLeft (LinearMap.proj i) x = 0 := fun i => by
    rw [← show (negSqQ n).polarBilin ((-(1 / 2 : ℝ)) • basisVec i) = LinearMap.proj i from
      LinearMap.ext fun v => by rw [QuadraticMap.polarBilin_apply_apply, polar_negSqQ]; simp [dot, basisVec, smul_dotProduct],
      ← ι_mul_sub_involute_mul_ι, heven, hcomm, sub_self]
  let y : ExteriorAlgebra ℝ (E n) := equivExterior (negSqQ n) x
  have heuler0 : eulerOp n y = 0 := by
    simp only [eulerOp, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show extC n (LinearMap.proj i) y = 0 by dsimp only [y, extC, equivExterior]; rw [changeFormEquiv_apply, ← changeForm_contractLeft, hcontr i, map_zero], mul_zero]
  let 𝒜 : ℕ → Submodule ℝ (ExteriorAlgebra ℝ (E n)) := fun k => ⋀[ℝ]^k (E n)
  let d := DirectSum.decompose 𝒜 y
  have hsum : ∑ k ∈ d.support, (d k : ExteriorAlgebra ℝ (E n)) = y := DirectSum.sum_support_decompose 𝒜 y
  have heuler : ∑ k ∈ d.support, ((k : ℝ) • (d k : ExteriorAlgebra ℝ (E n))) = 0 := by
    rw [← heuler0, ← hsum, map_sum]; exact Finset.sum_congr rfl fun k _ => (eulerOp_homogeneous (d k).2).symm
  have hy0 : y ∈ 𝒜 0 := by
    rw [← hsum]; refine Submodule.sum_mem _ fun k hk => ?_
    by_cases hk0 : k = 0
    · subst hk0; exact (d 0).2
    · have hdecomp := congrArg (fun z => DirectSum.decomposeLinearEquiv 𝒜 z k) heuler
      rw [map_zero, map_sum, DFinsupp.finsetSum_apply] at hdecomp
      have hterm : ∀ j ∈ d.support, DirectSum.decomposeLinearEquiv 𝒜 ((j : ℝ) • (d j : ExteriorAlgebra ℝ (E n))) k = if j = k then (k : ℝ) • d k else 0 := fun j _ => by
        change DirectSum.decompose 𝒜 (((j : ℝ) • d j : 𝒜 j) : ExteriorAlgebra ℝ (E n)) k = _
        rw [DirectSum.decompose_coe 𝒜 ((j : ℝ) • d j)]
        by_cases hjk : j = k <;> [ (subst hjk; simp); (rw [if_neg hjk]; exact DirectSum.of_eq_of_ne j k _ (Ne.symm hjk)) ]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hdecomp; simp only [hk, ↓reduceIte, DFinsupp.zero_apply] at hdecomp
      rw [(smul_eq_zero.mp hdecomp).resolve_left (Nat.cast_ne_zero.mpr hk0)]; simp
  obtain ⟨c, hc⟩ := Submodule.mem_one.mp (by simpa [𝒜, pow_zero] using hy0)
  exact ⟨c, (equivExterior (negSqQ n)).injective (by simpa [y, equivExterior, changeForm_algebraMap] using hc.symm)⟩
private lemma basis_pair_sq_neg_one {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (clι n (basisVec a) * clι n (basisVec b)) * (clι n (basisVec a) * clι n (basisVec b)) = -1 := by
  calc _ = clι n (basisVec a) * (clι n (basisVec b) * clι n (basisVec a)) * clι n (basisVec b) := by simp only [mul_assoc]
    _ = -((clι n (basisVec a) * clι n (basisVec a)) * (clι n (basisVec b) * clι n (basisVec b))) := by rw [ι_basisVec_anticomm hab.symm, mul_neg, neg_mul]; simp only [mul_assoc]
    _ = -1 := by rw [ι_mul_ι_unit (dot_basisVec_self a), ι_mul_ι_unit (dot_basisVec_self b)]; norm_num
/-- The central involution `-1 ∈ CompactSpin n` for all `n ≥ 2`. -/
def spinNegOne (n : ℕ) (hn : 2 ≤ n) : CompactSpin n :=
  ⟨(-1 : (Cl n)ˣ), by
    let g := spinPair (dot_basisVec_self (⟨0, by omega⟩ : Fin n)) (dot_basisVec_self (⟨1, by omega⟩ : Fin n))
    rw [← show (g * g).1 = (-1 : (Cl n)ˣ) from Units.ext (basis_pair_sq_neg_one (by simp [Fin.ext_iff]))]; exact (g * g).2⟩
theorem spinNegOne_ne_one {n : ℕ} (hn : 2 ≤ n) : spinNegOne n hn ≠ 1 := fun h => by
  have h1 : (-1 : Cl n) = 1 := congrArg (fun g : CompactSpin n => g.1.val) h
  linarith [algebraMap_cl_injective n (show algebraMap ℝ (Cl n) (-1) = algebraMap ℝ (Cl n) 1 by simpa using h1)]
theorem spinNegOne_sq {n : ℕ} (hn : 2 ≤ n) : spinNegOne n hn * spinNegOne n hn = 1 := Subtype.ext (Units.ext (by simp [spinNegOne]))
theorem spinNegOne_center {n : ℕ} (hn : 2 ≤ n) (g : CompactSpin n) : spinNegOne n hn * g = g * spinNegOne n hn := Subtype.ext (Units.ext (by simp [spinNegOne]))
theorem spinCoverHom_spinNegOne {n : ℕ} (hn : 2 ≤ n) : spinCoverHom n (spinNegOne n hn) = 1 := spinCoverHom_eq_of_conj fun v => by simp [spinNegOne]
/-- Exact `ℤ₂` kernel of `spinCoverHom n : Spin(n) →* SO(n)` for every `n ≥ 2`. -/
theorem ker_spinCoverHom {n : ℕ} (hn : 2 ≤ n) (g : CompactSpin n) : spinCoverHom n g = 1 ↔ g = 1 ∨ g = spinNegOne n hn := by
  constructor
  · intro hg
    obtain ⟨c, hc⟩ := even_central_eq_algebraMap (spin_involute g) fun v => by
      have h1 := spinCoverHom_spec g v; rw [hg] at h1; simpa [mul_assoc] using (congrArg (· * g.1.val) h1).symm
    have hrev : g.1.inv = algebraMap ℝ (Cl n) c := by rw [← spin_reverse g, hc, reverse.commutes]
    have hcc : c * c = 1 := algebraMap_cl_injective n <| (map_mul _ _ _).trans ((congrArg₂ (· * ·) hc.symm hrev.symm).trans (by rw [Units.val_inv, map_one]))
    rcases mul_self_eq_one_iff.mp hcc with rfl | rfl
    · exact Or.inl (Subtype.ext (Units.ext (by simpa using hc)))
    · exact Or.inr (Subtype.ext (Units.ext (by simpa [spinNegOne] using hc)))
  · rintro (rfl | rfl); exact map_one _; exact spinCoverHom_spinNegOne hn

/-! ### 4. Volume Element `ω_{2k}` and Exact Center Classification of `Spin(n)` (`n ≥ 3`) -/
def soNegOne (k : ℕ) : CompactSO (2 * k) :=
  ⟨⟨(-1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ), by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩, by rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin, pow_mul]; norm_num⟩
def basisPair (k : ℕ) (j : Fin k) : CompactSpin (2 * k) :=
  spinPair (dot_basisVec_self (⟨2 * j.1, by omega⟩ : Fin (2 * k))) (dot_basisVec_self (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * k)))
/-- Volume element `ω_{2k} = (ι e₀ ι e₁) ⋯ (ι e_{2k-2} ι e_{2k-1}) ∈ CompactSpin (2 * k)`. -/
def volElem (k : ℕ) : CompactSpin (2 * k) := ((List.finRange k).map (basisPair k)).prod
private lemma basisPair_mul_ι_basisVec (k : ℕ) (j : Fin k) (m : Fin (2 * k)) :
    (basisPair k j).1.val * clι (2 * k) (basisVec m) = (if m.1 / 2 = j.1 then -1 else (1 : ℝ)) • (clι (2 * k) (basisVec m) * (basisPair k j).1.val) := by
  set a : Fin (2 * k) := ⟨2 * j.1, by omega⟩; set b : Fin (2 * k) := ⟨2 * j.1 + 1, by omega⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hval : (basisPair k j).1.val = clι (2 * k) (basisVec a) * clι (2 * k) (basisVec b) := rfl; rw [hval]
  by_cases hma : m = a
  · subst hma; rw [if_pos (by simp [a]), neg_one_smul, mul_assoc, ι_basisVec_anticomm hab.symm, mul_neg, ← mul_assoc, ι_mul_ι_unit (dot_basisVec_self a)]
  · by_cases hmb : m = b
    · subst hmb; rw [if_pos (by dsimp [b]; omega), neg_one_smul, mul_assoc, ι_mul_ι_unit (dot_basisVec_self b),
        mul_neg, mul_one, ← mul_assoc, ι_basisVec_anticomm hab.symm, neg_mul, mul_assoc, ι_mul_ι_unit (dot_basisVec_self b)]; simp
    · have hdiv : m.1 / 2 ≠ j.1 := fun hd => (show m.1 = 2 * j.1 ∨ m.1 = 2 * j.1 + 1 by omega).elim (fun h => hma (Fin.ext h)) (fun h => hmb (Fin.ext h))
      rw [if_neg hdiv, one_smul, mul_assoc, ι_basisVec_anticomm (Ne.symm hmb), mul_neg, ← mul_assoc, ι_basisVec_anticomm (Ne.symm hma), neg_mul, neg_neg, mul_assoc]
/-- The volume element `ω_{2k}` anticommutes with every vector in `E (2 * k)`. -/
theorem volElem_mul_ι {k : ℕ} (v : E (2 * k)) : (volElem k).1.val * clι (2 * k) v = -(clι (2 * k) v * (volElem k).1.val) := by
  have hbasis : ∀ m : Fin (2 * k), (volElem k).1.val * clι (2 * k) (basisVec m) = -(clι (2 * k) (basisVec m) * (volElem k).1.val) := fun m => by
    suffices ∀ L : List (Fin k), ((L.map (basisPair k)).prod).1.val * clι (2 * k) (basisVec m) =
        (L.map (fun j => if m.1 / 2 = j.1 then (-1 : ℝ) else 1)).prod • (clι (2 * k) (basisVec m) * ((L.map (basisPair k)).prod).1.val) by
      have hprod : ((List.finRange k).map (fun j => if m.1 / 2 = j.1 then (-1 : ℝ) else 1)).prod = -1 := by
        rw [← List.prod_toFinset _ (List.nodup_finRange k), Finset.prod_eq_single (⟨m.1 / 2, by omega⟩ : Fin k)]
        · simp
        · exact fun j _ hj => if_neg fun heq => hj (Fin.ext heq.symm)
        · exact fun hnot => absurd (List.mem_toFinset.mpr (List.mem_finRange _)) hnot
      simpa [volElem, hprod] using this (List.finRange k)
    intro L; induction L with
    | nil => simp
    | cons j t ih =>
      simp only [List.map_cons, List.prod_cons]; change ((basisPair k j).1.val * ((t.map (basisPair k)).prod).1.val) * clι (2 * k) (basisVec m) = _
      rw [mul_assoc, ih, mul_smul_comm, ← mul_assoc, basisPair_mul_ι_basisVec, smul_mul_assoc, smul_smul, mul_comm (_ : ℝ), mul_assoc]; rfl
  have hv : v = ∑ m : Fin (2 * k), v m • basisVec m := by ext i; simp [basisVec, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  conv_rhs => rw [hv, map_sum]
  simp only [map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [hbasis m, smul_neg]
theorem spinCoverHom_volElem (k : ℕ) : spinCoverHom (2 * k) (volElem k) = soNegOne k :=
  spinCoverHom_eq_of_conj fun v => by
    rw [volElem_mul_ι, neg_mul, mul_assoc, Units.val_inv, mul_one, ← map_neg]; congr 1
    change -v = (-1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) *ᵥ v; rw [Matrix.neg_mulVec, Matrix.one_mulVec]
theorem volElem_center (k : ℕ) (g : CompactSpin (2 * k)) : volElem k * g = g * volElem k := by
  suffices ∀ x : (Cl (2 * k))ˣ, x ∈ CompactSpin (2 * k) → (volElem k).1.val * x.val = x.val * (volElem k).1.val from Subtype.ext (Units.ext (this g.1 g.2))
  intro x hx; induction hx using Subgroup.closure_induction with
  | mem _ hx => rcases hx with ⟨_, _, _, _, hx⟩; rw [hx, ← mul_assoc, volElem_mul_ι, neg_mul, mul_assoc, volElem_mul_ι, mul_neg, neg_neg, mul_assoc]
  | one => simp
  | mul x y _ _ ihx ihy => change (volElem k).1.val * (x.val * y.val) = (x.val * y.val) * (volElem k).1.val; rw [← mul_assoc, ihx, mul_assoc, ihy, ← mul_assoc]
  | inv x _ ihx => change (volElem k).1.val * x.inv = x.inv * (volElem k).1.val; simpa [mul_assoc] using congrArg (fun z => x.inv * z * x.inv) ihx.symm
theorem volElem_sq_val (k : ℕ) : ((volElem k) ^ 2).1.val = (-1 : Cl (2 * k)) ^ k := by
  have hbp_comm : ∀ j₁ j₂ : Fin k, basisPair k j₁ * basisPair k j₂ = basisPair k j₂ * basisPair k j₁ := fun j₁ j₂ => by
    by_cases h : j₁ = j₂; · subst h; rfl
    · apply Subtype.ext; apply Units.ext
      have h1 := basisPair_mul_ι_basisVec k j₁ ⟨2 * j₂.1, by omega⟩; have h2 := basisPair_mul_ι_basisVec k j₁ ⟨2 * j₂.1 + 1, by omega⟩
      rw [if_neg (by dsimp; omega), one_smul] at h1; rw [if_neg (by dsimp; omega), one_smul] at h2
      change (basisPair k j₁).1.val * (clι (2 * k) (basisVec _) * clι (2 * k) (basisVec _)) = _; rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]; rfl
  suffices ∀ L : List (Fin k), (((L.map (basisPair k)).prod) ^ 2).1.val = (-1 : Cl (2 * k)) ^ L.length by simpa [volElem, List.length_finRange] using this (List.finRange k)
  intro L; induction L with
  | nil => simp
  | cons j t ih =>
    have hcomm : basisPair k j * (t.map (basisPair k)).prod = (t.map (basisPair k)).prod * basisPair k j := by
      clear ih; induction t with | nil => simp | cons j' t' iht => simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, hbp_comm, mul_assoc, iht, ← mul_assoc]
    have hsq : ((j :: t).map (basisPair k)).prod ^ 2 = (basisPair k j * basisPair k j) * ((t.map (basisPair k)).prod ^ 2) := by
      simp only [List.map_cons, List.prod_cons, sq]; rw [mul_assoc, ← mul_assoc _ (basisPair k j), ← hcomm, mul_assoc, ← mul_assoc]
    have hbp_sq : (basisPair k j * basisPair k j).1.val = -1 := basis_pair_sq_neg_one (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
    rw [hsq, List.length_cons, pow_succ' (-1 : Cl (2 * k))]; change (basisPair k j * basisPair k j).1.val * ((t.map (basisPair k)).prod ^ 2).1.val = _; rw [hbp_sq, ih]
theorem volElem_sq_of_even {k : ℕ} (hk : Even k) : volElem k ^ 2 = 1 := Subtype.ext (Units.ext (by rw [volElem_sq_val, Even.neg_one_pow hk]; rfl))
theorem volElem_sq_of_odd {k : ℕ} (hk : Odd k) (hk2 : 2 ≤ 2 * k) : volElem k ^ 2 = spinNegOne (2 * k) hk2 :=
  Subtype.ext (Units.ext (by rw [volElem_sq_val, Odd.neg_one_pow hk]; rfl))
theorem volElem_pow_four (k : ℕ) : volElem k ^ 4 = 1 := by
  apply Subtype.ext; apply Units.ext; rw [show volElem k ^ 4 = volElem k ^ 2 * volElem k ^ 2 by rw [← pow_add]]
  change (volElem k ^ 2).1.val * (volElem k ^ 2).1.val = 1; rw [volElem_sq_val, ← (Commute.refl (-1 : Cl (2 * k))).mul_pow k]; norm_num
private lemma center_spinCoverHom_eq_one_or_neg_one {n : ℕ} (hn : 3 ≤ n) {g : CompactSpin n} (hg : g ∈ Subgroup.center (CompactSpin n)) :
    (spinCoverHom n g).1.1 = 1 ∨ (spinCoverHom n g).1.1 = -1 := by
  set O : Matrix (Fin n) (Fin n) ℝ := (spinCoverHom n g).1.1
  have hOcomm : ∀ h : CompactSpin n, (spinCoverHom n h).1.1 * O = O * (spinCoverHom n h).1.1 := fun h => by
    simpa [map_mul, compactSO_mul_val] using congrArg (fun z => (spinCoverHom n z).1.1) (Subgroup.mem_center_iff.mp hg h)
  have hdiag : ∀ a b : Fin n, a ≠ b → O a b = 0 := fun a b hab => by
    obtain ⟨c, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (show ({a, b} : Finset (Fin n)).card < Fintype.card (Fin n) by rw [Finset.card_pair hab, Fintype.card_fin]; omega)
    have hc' : c ≠ a ∧ c ≠ b := not_or.mp (by simpa using hc); obtain ⟨hca, hcb⟩ := hc'
    have hcomm := congrFun (congrFun (hOcomm (spinPair (dot_basisVec_self a) (dot_basisVec_self c))) a) b; rw [spinCoverHom_spinPair] at hcomm
    change (reflectMat (basisVec a) * reflectMat (basisVec c) * O) a b = (O * (reflectMat (basisVec a) * reflectMat (basisVec c))) a b at hcomm
    rw [reflectMat_basisVec, reflectMat_basisVec, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
    simp [hab.symm, hca.symm, hcb.symm] at hcomm; linarith
  have heq_diag : ∀ a b : Fin n, O a a = O b b := fun a b => by
    by_cases hab : a = b; · subst hab; rfl
    · have hne : a ≠ b := hab; set u2 : E n := (3 / 5 : ℝ) • basisVec a + (4 / 5 : ℝ) • basisVec b
      have hu2 : dot u2 u2 = 1 := by simp only [u2, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, dot_basisVec_self, dot_basisVec_ne hne, dot_basisVec_ne hne.symm]; norm_num
      have hcomm := congrFun (congrFun (hOcomm (spinPair (dot_basisVec_self a) hu2)) a) b; rw [spinCoverHom_spinPair] at hcomm
      set R : Matrix (Fin n) (Fin n) ℝ := reflectMat (basisVec a) * reflectMat u2
      have hRab : R a b = 24 / 25 := by
        rw [show R = Matrix.diagonal (fun i => if i = a then (-1 : ℝ) else 1) * reflectMat u2 by rw [← reflectMat_basisVec], Matrix.diagonal_mul]
        simp [reflectMat, u2, basisVec, Pi.single_apply, hne, hne.symm]; norm_num
      change (∑ k, R a k * O k b) = ∑ k, O a k * R k b at hcomm
      rw [Finset.sum_eq_single b (fun k _ hkb => by rw [hdiag k b hkb, mul_zero]) (by simp), Finset.sum_eq_single a (fun k _ hka => by rw [hdiag a k (Ne.symm hka), zero_mul]) (by simp), hRab] at hcomm; linarith
  have h00 : O ⟨0, by omega⟩ ⟨0, by omega⟩ * O ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    have hOT : O * Oᵀ = 1 := by rw [← Matrix.mem_orthogonalGroup_iff]; exact (spinCoverHom n g).1.2
    have h0 := congrFun (congrFun hOT ⟨0, by omega⟩) ⟨0, by omega⟩; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h0
    rwa [Finset.sum_eq_single ⟨0, by omega⟩ (fun k _ hk => by rw [hdiag ⟨0, by omega⟩ k hk.symm, zero_mul]) (by simp)] at h0
  rcases mul_self_eq_one_iff.mp h00 with h1 | h1
  · left; ext a b; by_cases hab : a = b <;> [ (subst hab; rw [heq_diag a ⟨0, by omega⟩, h1]; simp); (rw [hdiag a b hab]; simp [hab]) ]
  · right; ext a b; by_cases hab : a = b <;> [ (subst hab; rw [heq_diag a ⟨0, by omega⟩, h1]; simp); (rw [hdiag a b hab]; simp [hab]) ]
/-- Exact center of odd-dimensional `Spin(n)` (`n ≥ 3` odd): `Z(Spin(n)) = {1, -1}`. -/
theorem mem_center_spin_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (g : CompactSpin n) :
    g ∈ Subgroup.center (CompactSpin n) ↔ g = 1 ∨ g = spinNegOne n (by omega) := by
  constructor
  · intro hg; rcases center_spinCoverHom_eq_one_or_neg_one hn hg with h1 | hm1
    · exact (ker_spinCoverHom (by omega) g).mp (Subtype.ext (Subtype.ext h1))
    · exfalso; have hdet := (spinCoverHom n g).2; rw [hm1, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, Odd.neg_one_pow hodd] at hdet; norm_num at hdet
  · rintro (rfl | rfl); exact Subgroup.one_mem _; exact Subgroup.mem_center_iff.mpr fun h => (spinNegOne_center (by omega) h).symm
/-- Exact center of even-dimensional `Spin(2k)` (`k ≥ 2`): `Z(Spin(2k)) = {1, -1, ω, -ω}`. -/
theorem mem_center_spin_even {k : ℕ} (hk : 2 ≤ k) (g : CompactSpin (2 * k)) :
    g ∈ Subgroup.center (CompactSpin (2 * k)) ↔ g = 1 ∨ g = spinNegOne (2 * k) (by omega) ∨ g = volElem k ∨ g = spinNegOne (2 * k) (by omega) * volElem k := by
  constructor
  · intro hg; rcases center_spinCoverHom_eq_one_or_neg_one (by omega) hg with h1 | hm1
    · rcases (ker_spinCoverHom (by omega) g).mp (Subtype.ext (Subtype.ext h1)) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
    · have hcov : spinCoverHom (2 * k) (g * (volElem k)⁻¹) = 1 := by
        rw [map_mul, map_inv, spinCoverHom_volElem, show spinCoverHom (2 * k) g = soNegOne k from Subtype.ext (Subtype.ext hm1), mul_inv_cancel]
      rcases (ker_spinCoverHom (by omega) _).mp hcov with h | h
      · exact Or.inr (Or.inr (Or.inl (eq_of_mul_inv_eq_one h)))
      · exact Or.inr (Or.inr (Or.inr (by simpa [mul_assoc] using congrArg (· * volElem k) h)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.mpr fun h => (spinNegOne_center (by omega) h).symm
    · exact Subgroup.mem_center_iff.mpr fun h => (volElem_center k h).symm
    · exact Subgroup.mul_mem _ (Subgroup.mem_center_iff.mpr fun h => (spinNegOne_center _ h).symm) (Subgroup.mem_center_iff.mpr fun h => (volElem_center k h).symm)
private lemma pow_mod_eq {G : Type*} [Group G] {g : G} {d : ℕ} (h : g ^ d = 1) (k : ℕ) : g ^ (k % d) = g ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k d, pow_add, pow_mul, h, one_pow, one_mul]
private lemma pow_zmod2_inj {G : Type*} [Group G] {g : G} (hg : g ≠ 1) {a b : ZMod 2} (h : g ^ a.val = g ^ b.val) : a = b := by
  apply ZMod.val_injective 2; have ha := a.val_lt; have hb := b.val_lt
  interval_cases h1 : a.val <;> interval_cases h2 : b.val <;> simp only [pow_zero, pow_one] at h <;> first | rfl | exact absurd h hg | exact absurd h.symm hg
private lemma soNegOne_ne_one {k : ℕ} (hk : 1 ≤ k) : soNegOne k ≠ 1 := fun h => by
  have h00 := congrFun (congrFun (congrArg (fun M : CompactSO (2 * k) => M.1.1) h) ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [compactSO_one_val] at h00; simp [soNegOne] at h00; norm_num at h00
private def mulEquivZMod {G : Type*} [Group G] (d : ℕ) [NeZero d] (g : G) (hd : g ^ d = 1)
    (hinj : ∀ a b : ℕ, a < d → b < d → g ^ a = g ^ b → a = b) (hsurj : ∀ x : G, ∃ a : ZMod d, g ^ a.val = x) : G ≃* Multiplicative (ZMod d) :=
  let toF : Multiplicative (ZMod d) →* G := { toFun := fun a => g ^ a.toAdd.val, map_one' := by simp, map_mul' := fun a b => by rw [toAdd_mul, ZMod.val_add, pow_mod_eq hd, pow_add] }
  (MulEquiv.ofBijective toF ⟨fun a b h => Multiplicative.toAdd.injective (ZMod.val_injective d (hinj _ _ a.toAdd.val_lt b.toAdd.val_lt h)),
    fun x => let ⟨a, ha⟩ := hsurj x; ⟨Multiplicative.ofAdd a, ha⟩⟩).symm
private def mulEquivZMod2Prod {G : Type*} [Group G] (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hcomm : Commute a b)
    (hinj : ∀ x y : Multiplicative (ZMod 2 × ZMod 2), a ^ x.toAdd.1.val * b ^ x.toAdd.2.val = a ^ y.toAdd.1.val * b ^ y.toAdd.2.val → x = y)
    (hsurj : ∀ g : G, g = 1 ∨ g = a ∨ g = b ∨ g = a * b) : G ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  let toF : Multiplicative (ZMod 2 × ZMod 2) →* G :=
    { toFun := fun x => a ^ x.toAdd.1.val * b ^ x.toAdd.2.val, map_one' := by simp
      map_mul' := fun x y => by
        rw [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add, ZMod.val_add, pow_mod_eq ha, pow_mod_eq hb,
          pow_add, pow_add, mul_assoc, ← mul_assoc (a ^ y.toAdd.1.val), (hcomm.pow_left y.toAdd.1.val).pow_right x.toAdd.2.val, mul_assoc, ← mul_assoc] }
  (MulEquiv.ofBijective toF ⟨hinj, fun g => by
    rcases hsurj g with rfl | rfl | rfl | rfl <;>
      [ exact ⟨Multiplicative.ofAdd (0, 0), by simp [toF]⟩; exact ⟨Multiplicative.ofAdd (1, 0), by simp [toF, ZMod.val_one]⟩;
        exact ⟨Multiplicative.ofAdd (0, 1), by simp [toF, ZMod.val_one]⟩; exact ⟨Multiplicative.ofAdd (1, 1), by simp [toF, ZMod.val_one]⟩ ]⟩).symm
/-- Explicit isomorphism `Z(Spin(n)) ≃* ℤ₂` for every odd `n ≥ 3`. -/
def centerEquivZMod2 {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) : Subgroup.center (CompactSpin n) ≃* Multiplicative (ZMod 2) :=
  let m1 : Subgroup.center (CompactSpin n) := ⟨spinNegOne n (by omega), (mem_center_spin_odd hn hodd _).mpr (Or.inr rfl)⟩
  mulEquivZMod 2 m1 (Subtype.ext (by simpa [sq] using spinNegOne_sq (n := n) (by omega)))
    (fun a b ha hb h => by have hm1 : m1 ≠ 1 := fun h => spinNegOne_ne_one (by omega) (congrArg Subtype.val h)
                           interval_cases a <;> interval_cases b <;> simp only [pow_zero, pow_one] at h <;> first | rfl | exact absurd h hm1 | exact absurd h.symm hm1)
    (fun ⟨g, hg⟩ => by rcases (mem_center_spin_odd hn hodd g).mp hg with rfl | rfl; exact ⟨0, by simp; rfl⟩; exact ⟨1, Subtype.ext (by change (m1 ^ 1).1 = _; simp [m1])⟩)
/-- Explicit isomorphism `Z(Spin(2k)) ≃* ℤ₄` for every odd `k ≥ 3` (e.g. `Spin(6)`, `Spin(10)`). -/
def centerEquivZMod4 {k : ℕ} (hk : 2 ≤ k) (hodd : Odd k) : Subgroup.center (CompactSpin (2 * k)) ≃* Multiplicative (ZMod 4) :=
  let m1 : Subgroup.center (CompactSpin (2 * k)) := ⟨spinNegOne (2 * k) (by omega), (mem_center_spin_even hk _).mpr (Or.inr (Or.inl rfl))⟩
  let w : Subgroup.center (CompactSpin (2 * k)) := ⟨volElem k, (mem_center_spin_even hk _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  have hw2 : w ^ 2 = m1 := Subtype.ext (volElem_sq_of_odd hodd (by omega)); have hw3 : w ^ 3 = m1 * w := by rw [pow_succ, hw2]
  have hso2 : soNegOne k ^ 2 = 1 := Subtype.ext (Subtype.ext (by simp [sq, soNegOne]))
  have hso_ne : soNegOne k ≠ 1 := soNegOne_ne_one (by omega); have hm1_ne : m1 ≠ 1 := fun h => spinNegOne_ne_one (by omega) (congrArg Subtype.val h)
  mulEquivZMod 4 w (Subtype.ext (volElem_pow_four k))
    (fun a b ha hb h => by
      have hcov : soNegOne k ^ a = soNegOne k ^ b := by simpa [w, map_pow, spinCoverHom_volElem] using congrArg (fun z : Subgroup.center _ => spinCoverHom (2 * k) z.1) h
      interval_cases a <;> interval_cases b <;> simp only [pow_zero, hw2, hw3, pow_succ, hso2, one_mul] at h hcov <;>
        first | rfl | exact absurd hso_ne (by tauto) | exact absurd h hm1_ne | exact absurd h.symm hm1_ne |
          (have h' := congrArg (· * w⁻¹) h; simp [mul_assoc] at h'; exact absurd h' hm1_ne) | (have h' := congrArg (· * w⁻¹) h.symm; simp [mul_assoc] at h'; exact absurd h' hm1_ne))
    (fun ⟨g, hg⟩ => by
      rcases (mem_center_spin_even hk g).mp hg with rfl | rfl | rfl | rfl <;>
        [ exact ⟨0, by simp; rfl⟩; exact ⟨2, Subtype.ext (by change (w ^ 2).1 = _; rw [hw2])⟩;
          exact ⟨1, Subtype.ext (by change (w ^ 1).1 = _; simp [w])⟩; exact ⟨3, Subtype.ext (by change (w ^ 3).1 = _; rw [hw3]; rfl)⟩ ])
/-- Explicit isomorphism `Z(Spin(2k)) ≃* ℤ₂ × ℤ₂` for every even `k ≥ 2` (e.g. `Spin(4)`, `Spin(8)`). -/
def centerEquivKlein4 {k : ℕ} (hk : 2 ≤ k) (heven : Even k) : Subgroup.center (CompactSpin (2 * k)) ≃* Multiplicative (ZMod 2 × ZMod 2) :=
  let m1 : Subgroup.center (CompactSpin (2 * k)) := ⟨spinNegOne (2 * k) (by omega), (mem_center_spin_even hk _).mpr (Or.inr (Or.inl rfl))⟩
  let w : Subgroup.center (CompactSpin (2 * k)) := ⟨volElem k, (mem_center_spin_even hk _).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  mulEquivZMod2Prod m1 w (Subtype.ext (by simpa [sq] using spinNegOne_sq (n := 2 * k) (by omega)))
    (Subtype.ext (volElem_sq_of_even heven)) (Subtype.ext (spinNegOne_center (by omega) _))
    (fun a b h => by
      have heval : ∀ c : Multiplicative (ZMod 2 × ZMod 2), spinCoverHom (2 * k) (m1 ^ c.toAdd.1.val * w ^ c.toAdd.2.val).1 = soNegOne k ^ c.toAdd.2.val := fun c => by
        change spinCoverHom (2 * k) (spinNegOne (2 * k) (by omega) ^ c.toAdd.1.val * volElem k ^ c.toAdd.2.val) = _
        rw [map_mul, map_pow, map_pow, spinCoverHom_spinNegOne, spinCoverHom_volElem, one_pow, one_mul]
      have hcov := congrArg (fun z : Subgroup.center _ => spinCoverHom (2 * k) z.1) h; rw [heval, heval] at hcov
      have h2 : a.toAdd.2 = b.toAdd.2 := pow_zmod2_inj (soNegOne_ne_one (by omega)) hcov
      have hm1_ne : m1 ≠ 1 := fun h => spinNegOne_ne_one (by omega) (congrArg Subtype.val h)
      have h1 : a.toAdd.1 = b.toAdd.1 := pow_zmod2_inj hm1_ne (mul_right_cancel (by rwa [h2] at h))
      exact Multiplicative.toAdd.injective (Prod.ext h1 h2))
    (fun ⟨g, hg⟩ => by rcases (mem_center_spin_even hk g).mp hg with rfl | rfl | rfl | rfl <;> tauto)

/-! ### 5. Concrete Verifications for `Spin(7)`, `Spin(8)`, and `Spin(10)` -/
theorem spin7_ker (g : CompactSpin 7) : spinCoverHom 7 g = 1 ↔ g = 1 ∨ g = spinNegOne 7 (by omega) := ker_spinCoverHom (by omega) g
def spin7_centerEquivZMod2 : Subgroup.center (CompactSpin 7) ≃* Multiplicative (ZMod 2) := centerEquivZMod2 (by omega) ⟨3, rfl⟩
theorem spin8_volElem_sq : volElem 4 ^ 2 = 1 := volElem_sq_of_even ⟨2, rfl⟩
theorem spin8_cover_volElem : spinCoverHom 8 (volElem 4) = soNegOne 4 := spinCoverHom_volElem 4
def spin8_centerEquivKlein4 : Subgroup.center (CompactSpin 8) ≃* Multiplicative (ZMod 2 × ZMod 2) := centerEquivKlein4 (by omega) ⟨2, rfl⟩
theorem spin10_volElem_sq : volElem 5 ^ 2 = spinNegOne 10 (by omega) := volElem_sq_of_odd ⟨2, rfl⟩ (by omega)
theorem spin10_volElem_pow_four : volElem 5 ^ 4 = 1 := volElem_pow_four 5
theorem spin10_cover_volElem : spinCoverHom 10 (volElem 5) = soNegOne 5 := spinCoverHom_volElem 5
def spin10_centerEquivZMod4 : Subgroup.center (CompactSpin 10) ≃* Multiplicative (ZMod 4) := centerEquivZMod4 (by omega) ⟨2, rfl⟩

end EverythingIsALie.CompactLie.Spin
