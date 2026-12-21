/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.ArfBrownKervaireBase
import EverythingIsALie.Topology.DiracEta.VanDerBlijTheorem

/-!
# Milgram's Gauss-Sum Theorem and Van der Blij Bridge for Unimodular Lattices

Every symmetric unimodular integer matrix `Q : Matrix (Fin n) (Fin n) ℤ` induces a nondegenerate
`ℤ₄`-valued quadratic enhancement `unimodularQuad Q` on `Fin n → ZMod 2` via `q_Q(x) = xᵀ Q x mod 4`.
Using multidimensional complex Gaussian Poisson summation (`gaussian_poisson_summation`) and the
spectral eigenvalue-prefactor limit (`tendsto_eigenvalue_prefactor`), this module proves:
1. `brownSum_unimodularQuad`: `∑_{x ∈ (ℤ/2ℤ)^n} i^(xᵀ Q x) = (√2)^n * exp(2πi σ(Q) / 8)`.
2. `brownKervaire_unimodularQuad`: `brownKervaire (unimodularQuad Q) = (latticeSignature Q : ZMod 8)`.
3. `brownKervaire_unimodularQuad_eq_characteristic`: exact mod-8 agreement with `wᵀ Q w` for every
   characteristic vector `w` via `VanDerBlij.van_der_blij`.
4. `arfInv_evenUnimodular_eq_zero`: every even unimodular symmetric lattice of rank `2g` induces a
   symplectic `ℤ₂`-quadratic refinement with `arfInv = 0`.
-/

namespace EverythingIsALie.Topology.ArfBrownKervaire

open Complex Real Matrix MeasureTheory Filter _root_.Topology BigOperators
open scoped Matrix

noncomputable section

lemma cexp_brown_int (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * ((((m : ZMod 8).val : ℝ) / 8))) =
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) / 8)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mp
    (show (m : ZMod 8) = (((m : ZMod 8).val : ℤ) : ZMod 8) by simp)
  have hk' : ((m : ZMod 8).val : ℤ) - m = 8 * k := by exact_mod_cast hk
  have hc : (((m : ZMod 8).val : ℝ) : ℂ) = (m : ℂ) + 8 * (k : ℂ) := by
    exact_mod_cast (show ((m : ZMod 8).val : ℤ) = m + 8 * k by linarith)
  exact ⟨k, by rw [hc]; ring⟩

private def liftZ {n : ℕ} (x : Fin n → ZMod 2) : Fin n → ℤ := fun i => ((x i).val : ℤ)
private lemma two_mul_intCast_zmod4 (m : ℤ) : (2 : ZMod 4) * (m : ZMod 4) = 2 * lift24 (m : ZMod 2) := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : ((k + k : ℤ) : ZMod 2) = 0 := by
      rw [show (k + k : ℤ) = 2 * k by ring, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    have h4 : (2 : ZMod 4) * ((k + k : ℤ) : ZMod 4) = 0 := by
      rw [show (k + k : ℤ) = 2 * k by ring, Int.cast_mul, ← mul_assoc, show (2 : ZMod 4) * ((2 : ℤ) : ZMod 4) = 0 by decide, zero_mul]
    rw [h2, h4]; decide
  · have h2 : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
      rw [Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, zero_add, Int.cast_one]
    have h4 : (2 : ZMod 4) * ((2 * k + 1 : ℤ) : ZMod 4) = 2 := by
      rw [Int.cast_add, Int.cast_mul, mul_add, ← mul_assoc, show (2 : ZMod 4) * ((2 : ℤ) : ZMod 4) = 0 by decide, zero_mul, zero_add, Int.cast_one, mul_one]
    rw [h2, h4]; decide
private lemma quad_shift_even_mod4 {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) (v k : Fin n → ℤ) :
    (((v + 2 • k) ⬝ᵥ (Q *ᵥ (v + 2 • k)) : ℤ) : ZMod 4) = ((v ⬝ᵥ (Q *ᵥ v) : ℤ) : ZMod 4) := by
  have hsym : v ⬝ᵥ (Q *ᵥ k) = k ⬝ᵥ (Q *ᵥ v) := by rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]
  have hexp : (v + 2 • k) ⬝ᵥ (Q *ᵥ (v + 2 • k)) = v ⬝ᵥ (Q *ᵥ v) + 4 * (k ⬝ᵥ (Q *ᵥ v) + k ⬝ᵥ (Q *ᵥ k)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, hsym]; ring
  rw [hexp, Int.cast_add, Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul, add_zero]

/-- The nondegenerate `ℤ₄`-quadratic enhancement on `Fin n → ZMod 2` induced by a symmetric
unimodular integer matrix `Q` (`q_Q(x) = xᵀ Q x mod 4`). -/
def unimodularQuad {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    QuadZ4 n where
  B x y := x ⬝ᵥ (Q.map (Int.cast : ℤ → ZMod 2) *ᵥ y)
  q x := ((liftZ x ⬝ᵥ (Q *ᵥ liftZ x) : ℤ) : ZMod 4)
  B_add_left x y z := add_dotProduct x y _
  B_symm x y := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    have hS : (Q.map (Int.cast : ℤ → ZMod 2))ᵀ = Q.map (Int.cast : ℤ → ZMod 2) := by
      ext i j; simp [hSymm.apply i j]
    rw [hS]
  B_nondeg x hx := by
    have hQx : Q.map (Int.cast : ℤ → ZMod 2) *ᵥ x = 0 := by
      ext i
      have h := hx (Pi.single i 1)
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h ⊢
      rw [← h]; exact Finset.sum_congr rfl fun j _ => by rw [hSymm.apply i j, mul_comm]
    have hmul : (Q.adjugate.map (Int.cast : ℤ → ZMod 2)) * (Q.map (Int.cast : ℤ → ZMod 2)) = 1 := by
      have hmap_mul : (Q.adjugate.map (Int.cast : ℤ → ZMod 2)) * (Q.map (Int.cast : ℤ → ZMod 2)) =
          (Q.adjugate * Q).map (Int.cast : ℤ → ZMod 2) := by
        ext i j; simp [Matrix.mul_apply]
      have hdet : (Q.det : ZMod 2) = 1 := by rcases Int.isUnit_iff.mp hUnim with h | h <;> rw [h] <;> decide
      rw [hmap_mul, Matrix.adjugate_mul]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j <;> simp [hij, hdet]
    calc x = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (Q.adjugate.map (Int.cast : ℤ → ZMod 2)) *ᵥ (Q.map (Int.cast : ℤ → ZMod 2) *ᵥ x) := by rw [← hmul, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hQx, Matrix.mulVec_zero]
  q_add x y := by
    let k : Fin n → ℤ := fun i => if x i = 1 ∧ y i = 1 then -1 else 0
    have hxy : liftZ (x + y) = (liftZ x + liftZ y) + 2 • k := by
      ext i; simp only [liftZ, Pi.add_apply, Pi.smul_apply, k]
      rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;> rw [hx, hy] <;> decide
    have hsym : liftZ x ⬝ᵥ (Q *ᵥ liftZ y) = liftZ y ⬝ᵥ (Q *ᵥ liftZ x) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]
    have hbil : ((liftZ x ⬝ᵥ (Q *ᵥ liftZ y) : ℤ) : ZMod 2) = x ⬝ᵥ (Q.map (Int.cast : ℤ → ZMod 2) *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, liftZ, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hxy, quad_shift_even_mod4 hSymm]
    have hexp : (liftZ x + liftZ y) ⬝ᵥ (Q *ᵥ (liftZ x + liftZ y)) =
        liftZ x ⬝ᵥ (Q *ᵥ liftZ x) + liftZ y ⬝ᵥ (Q *ᵥ liftZ y) + 2 * (liftZ x ⬝ᵥ (Q *ᵥ liftZ y)) := by
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsym]; ring
    rw [hexp, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_ofNat, two_mul_intCast_zmod4, hbil]

/-- Exact spectral evaluation of the Fourier transform of `exp(-π t ‖x‖² + (π i / 2) xᵀ Q x)`. -/
private lemma fourier_half_lattice_gaussian_eq {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℤ}
    (hSymm : Q.IsSymm) {t : ℝ} (ht : 0 < t) (m : Fin N → ℝ) :
    (∫ x : Fin N → ℝ,
        Complex.exp (-2 * π * I * ∑ i : Fin N, (m i : ℂ) * (x i : ℂ)) *
          VanDerBlij.gaussFn ((t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - (I / 2) • (Q.map (Int.cast : ℤ → ℂ))) 0 x) =
      (∏ j : Fin N, ((t : ℂ) - I * ((VanDerBlij.isHermitian_latticeReal hSymm).eigenvalues j / 2 : ℂ)) ^ (-(1 / 2 : ℂ))) *
        Complex.exp (∑ j : Fin N,
          -π / ((t : ℂ) - I * ((VanDerBlij.isHermitian_latticeReal hSymm).eigenvalues j / 2 : ℂ)) *
            ((((VanDerBlij.isHermitian_latticeReal hSymm).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ m) j : ℝ) ^ 2) := by
  let hH := VanDerBlij.isHermitian_latticeReal hSymm
  let lam : Fin N → ℝ := hH.eigenvalues
  let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
  let A : Matrix (Fin N) (Fin N) ℂ := (t : ℂ) • 1 - (I / 2) • (Q.map (Int.cast : ℤ → ℂ))
  let u : Fin N → ℝ := Uᵀ *ᵥ m
  have hUUT : Uᵀ * U = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : VanDerBlij.latticeReal Q = U * diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  rw [VanDerBlij.integral_orth_comp hH]
  have h_integrand : ∀ y : Fin N → ℝ,
      Complex.exp (-2 * π * I * ∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) * VanDerBlij.gaussFn A 0 (U *ᵥ y) =
        Complex.exp (-∑ j : Fin N, (π * ((t : ℂ) - I * ((lam j : ℂ) / 2))) * (y j : ℂ) ^ 2 +
          ∑ j : Fin N, (-2 * π * I * (u j : ℂ)) * (y j : ℂ)) := fun y => by
    rw [VanDerBlij.gaussFn, ← Complex.exp_add]; congr 1
    have hUy_norm : (∑ i : Fin N, ((U *ᵥ y) i : ℂ) ^ 2) = ∑ j : Fin N, (y j : ℂ) ^ 2 := by
      have hr : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
      exact_mod_cast (by simpa [dotProduct, sq] using hr : ∑ i : Fin N, (U *ᵥ y) i ^ 2 = ∑ j : Fin N, y j ^ 2)
    have hUy_Q : (∑ i : Fin N, ∑ j : Fin N, (Q i j : ℂ) * ((U *ᵥ y) i : ℂ) * ((U *ᵥ y) j : ℂ)) =
        ∑ j : Fin N, (lam j : ℂ) * (y j : ℂ) ^ 2 := by
      have hr : (U *ᵥ y) ⬝ᵥ (VanDerBlij.latticeReal Q *ᵥ (U *ᵥ y)) = ∑ j : Fin N, lam j * (y j) ^ 2 := by
        calc (U *ᵥ y) ⬝ᵥ (VanDerBlij.latticeReal Q *ᵥ (U *ᵥ y))
            = (U *ᵥ y) ⬝ᵥ (U *ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ (U *ᵥ y)))) := by rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (Uᵀ *ᵥ (U *ᵥ y)) ⬝ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ (U *ᵥ y))) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = y ⬝ᵥ (diagonal lam *ᵥ y) := by rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
          _ = ∑ j : Fin N, lam j * (y j) ^ 2 := by simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun j _ => by ring
      have hcast : (∑ i : Fin N, ∑ j : Fin N, (Q i j : ℂ) * ((U *ᵥ y) i : ℂ) * ((U *ᵥ y) j : ℂ)) =
          (((U *ᵥ y) ⬝ᵥ (VanDerBlij.latticeReal Q *ᵥ (U *ᵥ y)) : ℝ) : ℂ) := by
        let v : Fin N → ℝ := U *ᵥ y
        change (∑ i : Fin N, ∑ j : Fin N, (Q i j : ℂ) * (v i : ℂ) * (v j : ℂ)) = ((v ⬝ᵥ (VanDerBlij.latticeReal Q *ᵥ v) : ℝ) : ℂ)
        simp only [dotProduct, Matrix.mulVec, VanDerBlij.latticeReal, map_apply, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hcast, hr]; push_cast; rfl
    have hquad_y : VanDerBlij.quadC A (U *ᵥ y) = ∑ j : Fin N, ((t : ℂ) - I * ((lam j : ℂ) / 2)) * (y j : ℂ) ^ 2 := by
      simp only [VanDerBlij.quadC, A, Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin N, ∑ j : Fin N, (t : ℂ) * (if i = j then 1 else 0) * ((U *ᵥ y) i : ℂ) * ((U *ᵥ y) j : ℂ)) =
          (t : ℂ) * ∑ j : Fin N, (y j : ℂ) ^ 2 := by rw [← hUy_norm, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [sq, mul_assoc]
      have h2 : (∑ i : Fin N, ∑ j : Fin N, (I / 2) * (Q i j : ℂ) * ((U *ᵥ y) i : ℂ) * ((U *ᵥ y) j : ℂ)) =
          (I / 2) * ∑ j : Fin N, (lam j : ℂ) * (y j : ℂ) ^ 2 := by
        rw [← hUy_Q, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, Finset.mul_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    have hlin_y : (∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) = ∑ j : Fin N, (u j : ℂ) * (y j : ℂ) := by
      have hr : m ⬝ᵥ (U *ᵥ y) = u ⬝ᵥ y := by dsimp only [u]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      exact_mod_cast hr
    have hlin0 : VanDerBlij.linC (0 : Fin N → ℂ) (U *ᵥ y) = 0 := by simp [VanDerBlij.linC]
    rw [hquad_y, hlin0, hlin_y, mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
  change (∫ y : Fin N → ℝ, Complex.exp (-2 * π * I * ∑ i : Fin N, (m i : ℂ) * ((U *ᵥ y) i : ℂ)) * VanDerBlij.gaussFn A 0 (U *ᵥ y)) = _
  simp_rw [h_integrand]
  have hb_pos : ∀ j : Fin N, 0 < (π * ((t : ℂ) - I * ((lam j : ℂ) / 2))).re := fun j => by
    rw [Complex.re_ofReal_mul]; have : ((t : ℂ) - I * ((lam j : ℂ) / 2)).re = t := by simp
    rw [this]; exact mul_pos pi_pos ht
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hb_pos, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hdiv : (π : ℂ) / (π * ((t : ℂ) - I * ((lam j : ℂ) / 2))) = ((t : ℂ) - I * ((lam j : ℂ) / 2))⁻¹ := by
      rw [div_mul_eq_div_div, div_self (Complex.ofReal_ne_zero.mpr pi_ne_zero), one_div]
    have harg : ((t : ℂ) - I * ((lam j : ℂ) / 2)).arg ≠ π := fun h => by
      have hre : ((t : ℂ) - I * ((lam j : ℂ) / 2)).re = t := by simp
      linarith [(Complex.arg_eq_pi_iff.mp h).1]
    rw [hdiv, Complex.inv_cpow _ _ harg, Complex.cpow_neg]
  · congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hne : (t : ℂ) - I * ((lam j : ℂ) / 2) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    dsimp only [u, U, lam, hH]
    field_simp [Complex.ofReal_ne_zero.mpr pi_ne_zero, hne]; ring_nf; simp only [Complex.I_sq]; ring

/-- **Milgram's Gauss-Sum Theorem for Unimodular Symmetric Lattices:**
`∑_{x ∈ (ℤ/2ℤ)^n} i^(xᵀ Q x) = (√2)^n * exp(2πi σ(Q) / 8)`. -/
theorem brownSum_unimodularQuad {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    brownSum (unimodularQuad Q hSymm hUnim) =
      (Real.sqrt 2 : ℂ) ^ n *
        Complex.exp (2 * Real.pi * Complex.I * ((VanDerBlij.latticeSignature Q : ℂ) / 8)) := by
  cases n with
  | zero =>
    have hsig : VanDerBlij.latticeSignature Q = 0 := by rw [VanDerBlij.latticeSignature_eq hSymm]; simp
    rw [hsig]; change (∑ _x : Fin 0 → ZMod 2, Complex.I ^ 0) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique]; simp
  | succ r =>
    let N := r + 1
    let hH := VanDerBlij.isHermitian_latticeReal hSymm
    let lam : Fin N → ℝ := hH.eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
    have hlam_ne : ∀ j : Fin N, lam j ≠ 0 := VanDerBlij.eigenvalues_ne_zero_of_isUnit_det hSymm hUnim
    have hUU : U * Uᵀ = 1 := by simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hUUT : Uᵀ * U = 1 := by simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hspec : VanDerBlij.latticeReal Q = U * diagonal lam * Uᵀ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    have hUTQ : Uᵀ * VanDerBlij.latticeReal Q = diagonal lam * Uᵀ := by rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUUT, Matrix.one_mul]
    let A_fn : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t => (t : ℂ) • 1 - (I / 2) • (Q.map (Int.cast : ℤ → ℂ))
    have hA_symm : ∀ t : ℝ, (A_fn t).IsSymm := fun t => by ext i j; by_cases hij : i = j <;> simp [A_fn, hij, eq_comm, hSymm.apply i j]
    have hA_re : ∀ t : ℝ, VanDerBlij.realPart (A_fn t) = t • (1 : Matrix (Fin N) (Fin N) ℝ) := fun t => by
      ext i j; by_cases hij : i = j <;> simp [VanDerBlij.realPart, A_fn, hij]
    have hA_pos : ∀ t : ℝ, 0 < t → (VanDerBlij.realPart (A_fn t)).PosDef := fun t ht => by
      rw [hA_re t]; refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext i j; by_cases hij : i = j <;> simp [hij, eq_comm], fun x hx => ?_⟩
      simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact mul_pos ht (lt_of_lt_of_le (mul_self_pos.mpr hi) (Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)))
    let eSplit : (Fin N → ZMod 2) × (Fin N → ℤ) ≃ (Fin N → ℤ) :=
      { toFun := fun p i => 2 * p.2 i + ((p.1 i).val : ℤ)
        invFun := fun k => (fun i => (k i : ZMod 2), fun i => k i / 2)
        left_inv := fun ⟨r, m⟩ => Prod.ext (funext fun i => by
            dsimp only
            rw [Int.cast_add, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val])
          (funext fun i => by dsimp only; have := (r i).val_lt; omega)
        right_inv := fun k => funext fun i => by
          dsimp only
          have hm : (((k i : ZMod 2).val : ℤ)) = k i % 2 := by have := ZMod.val_intCast (n := 2) (k i); omega
          rw [hm]; omega }
    have hcexp_quad : ∀ (r : Fin N → ZMod 2) (m : Fin N → ℤ),
        Complex.exp (π * I / 2 * (((eSplit (r, m)) ⬝ᵥ (Q *ᵥ eSplit (r, m)) : ℤ) : ℂ)) =
          Complex.I ^ ((unimodularQuad Q hSymm hUnim).q r).val := fun r m => by
      have hvec : eSplit (r, m) = liftZ r + 2 • m := by ext i; simp [eSplit, liftZ]; ring
      have hmod4 : (((eSplit (r, m) ⬝ᵥ (Q *ᵥ eSplit (r, m)) : ℤ) : ZMod 4)) = ((unimodularQuad Q hSymm hUnim).q r) := by
        rw [hvec, quad_shift_even_mod4 hSymm]; rfl
      have hmod4' : (((((unimodularQuad Q hSymm hUnim).q r).val : ℤ) : ZMod 4)) = ((eSplit (r, m) ⬝ᵥ (Q *ᵥ eSplit (r, m)) : ℤ) : ZMod 4) := by
        rw [hmod4]; simp
      obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp hmod4'.symm
      have hd' : (eSplit (r, m) ⬝ᵥ (Q *ᵥ eSplit (r, m)) : ℤ) = (((unimodularQuad Q hSymm hUnim).q r).val : ℤ) + 4 * (-d) := by
        have hsub : (((unimodularQuad Q hSymm hUnim).q r).val : ℤ) - (eSplit (r, m) ⬝ᵥ (Q *ᵥ eSplit (r, m)) : ℤ) = 4 * d := by exact_mod_cast hd
        linarith
      rw [hd']; push_cast
      have hper : Complex.exp (-(d : ℂ) * (2 * π * I)) = 1 :=
        Complex.exp_eq_one_iff.mpr ⟨-d, by push_cast; ring⟩
      rw [show π * I / 2 * ((((unimodularQuad Q hSymm hUnim).q r).val : ℂ) + 4 * -(d : ℂ)) =
            (((unimodularQuad Q hSymm hUnim).q r).val : ℂ) * ((π : ℂ) / 2 * I) + (-(d : ℂ) * (2 * π * I)) by ring,
          Complex.exp_add, hper, mul_one, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    have hLHS_eq : ∀ (t : ℝ), 0 < t →
        ((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2) * (∑' k : Fin N → ℤ, VanDerBlij.gaussFn (A_fn t) 0 (fun i => (k i : ℝ))) =
          ∑ r : Fin N → ZMod 2, Complex.I ^ ((unimodularQuad Q hSymm hUnim).q r).val *
            ∏ i : Fin N, (((4 * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
              ∑' m : ℤ, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ((m : ℂ) + (((r i).val : ℝ) / 2 : ℝ)) ^ 2)) := fun t ht => by
      have ht4 : 0 < 4 * t := by positivity
      have hterm : ∀ (r : Fin N → ZMod 2) (m : Fin N → ℤ),
          VanDerBlij.gaussFn (A_fn t) 0 (fun i => (eSplit (r, m) i : ℝ)) =
            Complex.I ^ ((unimodularQuad Q hSymm hUnim).q r).val *
              ∏ i : Fin N, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ((m i : ℂ) + (((r i).val : ℝ) / 2 : ℝ)) ^ 2) := fun r m => by
        rw [VanDerBlij.gaussFn, ← Complex.exp_sum, ← hcexp_quad r m, ← Complex.exp_add]; congr 1
        have hlin0 : VanDerBlij.linC (0 : Fin N → ℂ) (fun i => (eSplit (r, m) i : ℝ)) = 0 := by simp [VanDerBlij.linC]
        have hquad : VanDerBlij.quadC (A_fn t) (fun i => (eSplit (r, m) i : ℝ)) =
            (t : ℂ) * (∑ i : Fin N, (eSplit (r, m) i : ℂ) ^ 2) - (I / 2) * ((eSplit (r, m) ⬝ᵥ (Q *ᵥ eSplit (r, m)) : ℤ) : ℂ) := by
          simp only [VanDerBlij.quadC, A_fn, Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, smul_eq_mul,
            sub_mul, Finset.sum_sub_distrib, Complex.ofReal_intCast]
          congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [sq, mul_assoc]
          · simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hlin0, hquad, mul_zero, add_zero]
        have hsq : ∑ i : Fin N, -π * ((4 * t : ℝ) : ℂ) * ((m i : ℂ) + (((r i).val : ℝ) / 2 : ℝ)) ^ 2 =
            -π * ((t : ℂ) * ∑ i : Fin N, (eSplit (r, m) i : ℂ) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            have he_i : (eSplit (r, m) i : ℂ) = 2 * (m i : ℂ) + ((r i).val : ℂ) := by
              change (((2 * m i + ((r i).val : ℤ) : ℤ) : ℂ)) = _; push_cast; rfl
            rw [he_i]; push_cast; ring
        rw [hsq]; ring
      have hsumm_i : ∀ (r : Fin N → ZMod 2) (i : Fin N),
          Summable (fun m : ℤ => ‖Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ((m : ℂ) + (((r i).val : ℝ) / 2 : ℝ)) ^ 2)‖) := fun r i =>
        (VanDerBlij.summable_shifted_exp_neg_sq ht4 (((r i).val : ℝ) / 2)).congr fun m => by
          rw [Complex.norm_exp]; congr 1
          have : (-π * ((4 * t : ℝ) : ℂ) * ((m : ℂ) + (((r i).val : ℝ) / 2 : ℝ)) ^ 2) =
              ((-π * (4 * t) * ((m : ℝ) + ((r i).val : ℝ) / 2) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
      have hsumm_r : ∀ r : Fin N → ZMod 2, Summable (fun m : Fin N → ℤ => VanDerBlij.gaussFn (A_fn t) 0 (fun i => (eSplit (r, m) i : ℝ))) := fun r => by
        simp_rw [hterm r]
        have hsn := VanDerBlij.summable_prod_fin_int_nonneg
          (fun (i : Fin N) (m : ℤ) => ‖Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ((m : ℂ) + (((r i).val : ℝ) / 2 : ℝ)) ^ 2)‖)
          (fun _ _ => norm_nonneg _) (hsumm_i r)
        exact (Summable.of_norm (hsn.congr fun m => (norm_prod _ _).symm)).mul_left _
      have hhas_r : ∀ r : Fin N → ZMod 2,
          HasSum (fun p : (Fin N → ZMod 2) × (Fin N → ℤ) =>
              if p.1 = r then VanDerBlij.gaussFn (A_fn t) 0 (fun i => (eSplit p i : ℝ)) else 0)
            (∑' m : Fin N → ℤ, VanDerBlij.gaussFn (A_fn t) 0 (fun i => (eSplit (r, m) i : ℝ))) := fun r => by
        have hinj : Function.Injective (fun m : Fin N → ℤ => (r, m)) := fun _ _ h => (Prod.mk.inj h).2
        rw [← hinj.hasSum_iff (by rintro ⟨r', m⟩ hne; simp [show r' ≠ r from fun h => hne ⟨m, by subst h; rfl⟩])]
        simpa [Function.comp_def] using (hsumm_r r).hasSum
      have hhas_tot : HasSum (fun p : (Fin N → ZMod 2) × (Fin N → ℤ) => VanDerBlij.gaussFn (A_fn t) 0 (fun i => (eSplit p i : ℝ)))
          (∑ r : Fin N → ZMod 2, ∑' m : Fin N → ℤ, VanDerBlij.gaussFn (A_fn t) 0 (fun i => (eSplit (r, m) i : ℝ))) :=
        (hasSum_sum fun r _ => hhas_r r).congr_fun fun ⟨_, _⟩ => by simp
      rw [← eSplit.tsum_eq, hhas_tot.tsum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [hterm r, tsum_mul_left, VanDerBlij.tsum_prod_fin_int _ (hsumm_i r), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc, mul_comm (((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2)), mul_assoc]
      congr 1; rw [← Complex.cpow_nat_mul]; congr 2; ring
    have h4t : Tendsto (fun t : ℝ => 4 * t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (((continuous_id (X := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul 4)
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos (by norm_num) ht)
    have hLHS_lim : Tendsto
        (fun t : ℝ => ((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2) * (∑' k : Fin N → ℤ, VanDerBlij.gaussFn (A_fn t) 0 (fun i => (k i : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (brownSum (unimodularQuad Q hSymm hUnim))) := by
      have hsum_lim : Tendsto (fun t : ℝ => ∑ r : Fin N → ZMod 2, Complex.I ^ ((unimodularQuad Q hSymm hUnim).q r).val *
          ∏ i : Fin N, (((4 * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' m : ℤ, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ((m : ℂ) + (((r i).val : ℝ) / 2 : ℝ)) ^ 2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ r : Fin N → ZMod 2, Complex.I ^ ((unimodularQuad Q hSymm hUnim).q r).val * 1)) :=
        tendsto_finsetSum Finset.univ fun r _ => tendsto_const_nhds.mul
          (by simpa using tendsto_finsetProd Finset.univ fun i _ => (VanDerBlij.tendsto_shifted_theta (((r i).val : ℝ) / 2)).comp h4t)
      simp only [mul_one] at hsum_lim
      exact hsum_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hLHS_eq t ht).symm)
    let eQ : (Fin N → ℤ) ≃ (Fin N → ℤ) :=
      { toFun := fun k => Q *ᵥ k, invFun := fun m => Q.det • (Q.adjugate *ᵥ m)
        left_inv := fun k => by dsimp only; rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, VanDerBlij.det_sq_eq_one_of_isUnit hUnim, one_smul]
        right_inv := fun m => by dsimp only; rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, VanDerBlij.det_sq_eq_one_of_isUnit hUnim, one_smul] }
    let y_k : (Fin N → ℤ) → (Fin N → ℝ) := fun k => Uᵀ *ᵥ (fun i => (k i : ℝ))
    let Z_fn : ℝ → (Fin N → ℤ) → ℂ := fun t k => 4 * π * (t : ℂ) ^ 2 * ∑ j : Fin N, ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * ((lam j : ℂ) / 2)))
    let S_full : ℝ → ℂ := fun t => ((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2) * ∑' k : Fin N → ℤ, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (∑ i : Fin N, (k i : ℂ) ^ 2) + Z_fn t k)
    let S_main : ℝ → ℂ := fun t => ((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2) * ∑' k : Fin N → ℤ, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2)
    have hynorm_r : ∀ k : Fin N → ℤ, ∑ j : Fin N, (y_k k j) ^ 2 = ∑ i : Fin N, (k i : ℝ) ^ 2 := fun k => by
      have hr : (y_k k) ⬝ᵥ (y_k k) = (fun i => (k i : ℝ)) ⬝ᵥ (fun i => (k i : ℝ)) := by
        dsimp only [y_k]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      simpa [dotProduct, sq] using hr
    have hRHS_eq : ∀ (t : ℝ), 0 < t →
        ((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2) * (∑' k : Fin N → ℤ, VanDerBlij.gaussFn (A_fn t) 0 (fun i => (k i : ℝ))) =
          (∏ j : Fin N, ((t : ℂ) - I * ((lam j : ℂ) / 2)) ^ (-(1 / 2 : ℂ))) * S_full t := fun t ht => by
      rw [VanDerBlij.gaussian_poisson_summation (A_fn t) (hA_symm t) (hA_pos t ht) 0, ← eQ.tsum_eq]
      have hterm_k : ∀ k : Fin N → ℤ,
          (∫ x : Fin N → ℝ, Complex.exp (-2 * π * I * ∑ i : Fin N, ((eQ k i : ℤ) : ℂ) * (x i : ℂ)) * VanDerBlij.gaussFn (A_fn t) 0 x) =
            (∏ j : Fin N, ((t : ℂ) - I * ((lam j : ℂ) / 2)) ^ (-(1 / 2 : ℂ))) *
              Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (∑ i : Fin N, (k i : ℂ) ^ 2) + Z_fn t k) := fun k => by
        have hF := fourier_half_lattice_gaussian_eq hSymm ht (fun i => ((eQ k i : ℤ) : ℝ))
        simp only [Complex.ofReal_intCast] at hF
        change (∫ x : Fin N → ℝ, Complex.exp (-2 * π * I * ∑ i : Fin N, ((eQ k i : ℤ) : ℂ) * (x i : ℂ)) * VanDerBlij.gaussFn (A_fn t) 0 x) = _
        rw [hF]; congr 1
        have hu_k : Uᵀ *ᵥ (fun i => ((eQ k i : ℤ) : ℝ)) = fun j => lam j * y_k k j := by
          have heQ_r : (fun i : Fin N => ((eQ k i : ℤ) : ℝ)) = VanDerBlij.latticeReal Q *ᵥ (fun j => (k j : ℝ)) := by
            ext i; simp [eQ, VanDerBlij.latticeReal, Matrix.mulVec, dotProduct]
          rw [heQ_r, Matrix.mulVec_mulVec, hUTQ, ← Matrix.mulVec_mulVec]; ext j; simp only [Matrix.mulVec_diagonal, y_k]; rfl
        have hyQ : (∑ j : Fin N, (lam j : ℂ) * (y_k k j : ℂ) ^ 2) = ((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ) := by
          have hr : ∑ j : Fin N, lam j * (y_k k j) ^ 2 = (fun i => (k i : ℝ)) ⬝ᵥ (VanDerBlij.latticeReal Q *ᵥ (fun i => (k i : ℝ))) := by
            have h1 : (fun i => (k i : ℝ)) ⬝ᵥ (VanDerBlij.latticeReal Q *ᵥ (fun i => (k i : ℝ))) = (y_k k) ⬝ᵥ (diagonal lam *ᵥ y_k k) := by
              calc (fun i => (k i : ℝ)) ⬝ᵥ (VanDerBlij.latticeReal Q *ᵥ (fun i => (k i : ℝ)))
                  = (fun i => (k i : ℝ)) ⬝ᵥ (U *ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ (fun i => (k i : ℝ))))) := by rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                _ = (y_k k) ⬝ᵥ (diagonal lam *ᵥ y_k k) := by dsimp only [y_k]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun j _ => by ring
          have hcast : (fun i => (k i : ℝ)) ⬝ᵥ (VanDerBlij.latticeReal Q *ᵥ (fun i => (k i : ℝ))) = ((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℝ) := by
            simp only [dotProduct, Matrix.mulVec, VanDerBlij.latticeReal, Matrix.map_apply]; push_cast; rfl
          exact_mod_cast hr.trans hcast
        have hscalar : ∀ j : Fin N, -π / ((t : ℂ) - I * ((lam j : ℂ) / 2)) * ((lam j * y_k k j : ℝ) : ℂ) ^ 2 =
            -2 * π * I * (lam j : ℂ) * (y_k k j : ℂ) ^ 2 - 4 * π * (t : ℂ) * (y_k k j : ℂ) ^ 2 +
              4 * π * (t : ℂ) ^ 2 * ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * ((lam j : ℂ) / 2))) := fun j => by
          have hne : (t : ℂ) - I * ((lam j : ℂ) / 2) ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
          apply mul_left_cancel₀ hne; push_cast
          calc ((t : ℂ) - I * ((lam j : ℂ) / 2)) * (-π / ((t : ℂ) - I * ((lam j : ℂ) / 2)) * ((lam j : ℂ) * (y_k k j : ℂ)) ^ 2)
              = -π * ((lam j : ℂ) * (y_k k j : ℂ)) ^ 2 := by rw [← mul_assoc, mul_div_cancel₀ _ hne]
            _ = ((t : ℂ) - I * ((lam j : ℂ) / 2)) * (-2 * π * I * (lam j : ℂ) * (y_k k j : ℂ) ^ 2 - 4 * π * (t : ℂ) * (y_k k j : ℂ) ^ 2) +
                  4 * π * (t : ℂ) ^ 2 * (y_k k j : ℂ) ^ 2 := by
                linear_combination -(π : ℂ) * (lam j : ℂ) ^ 2 * (y_k k j : ℂ) ^ 2 * Complex.I_sq
            _ = _ := by rw [mul_add]; congr 1; rw [mul_left_comm, mul_div_cancel₀ _ hne]
        have hsplit : (∑ j : Fin N, -π / ((t : ℂ) - I * ((lam j : ℂ) / 2)) * (((Uᵀ *ᵥ (fun i => ((eQ k i : ℤ) : ℝ))) j : ℝ) : ℂ) ^ 2) =
            (-(k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ) * (2 * π * I) + (-π * ((4 * t : ℝ) : ℂ) * (∑ i : Fin N, (k i : ℂ) ^ 2) + Z_fn t k) := by
          rw [hu_k]; simp_rw [hscalar, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : (∑ j : Fin N, -2 * π * I * (lam j : ℂ) * (y_k k j : ℂ) ^ 2) = -2 * π * I * ((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ) := by
            rw [← hyQ, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          have h2 : (∑ j : Fin N, 4 * π * (t : ℂ) * (y_k k j : ℂ) ^ 2) = 4 * π * (t : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2 := by
            rw [← (show (∑ j : Fin N, (y_k k j : ℂ) ^ 2) = ∑ i : Fin N, (k i : ℂ) ^ 2 by exact_mod_cast hynorm_r k), Finset.mul_sum]
          have h3 : (∑ j : Fin N, 4 * π * (t : ℂ) ^ 2 * ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * ((lam j : ℂ) / 2)))) = Z_fn t k := by
            dsimp only [Z_fn]; rw [Finset.mul_sum]
          rw [h1, h2, h3]; push_cast; ring
        have hexp_k1 : Complex.exp ((-(k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ) * (2 * π * I)) = 1 :=
          Complex.exp_eq_one_iff.mpr ⟨-(k ⬝ᵥ (Q *ᵥ k)), by push_cast; ring⟩
        rw [hsplit, Complex.exp_add, hexp_k1, one_mul]
      simp_rw [hterm_k, tsum_mul_left]; dsimp only [S_full]; ring
    have hS_main_lim : Tendsto S_main (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hfactor : ∀ (t : ℝ), 0 < t → S_main t = ∏ _i : Fin N, (((4 * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (k : ℂ) ^ 2)) := fun t ht => by
        dsimp only [S_main]
        have hterm : ∀ k : Fin N → ℤ, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2) = ∏ i : Fin N, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (k i : ℂ) ^ 2) := fun k => by
          rw [Finset.mul_sum, Complex.exp_sum]
        have hsumm : Summable (fun k : ℤ => ‖Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (k : ℂ) ^ 2)‖) :=
          (VanDerBlij.summable_exp_neg_mul_int_sq (by positivity : 0 < π * (4 * t))).congr fun k => by
            rw [Complex.norm_exp]; congr 1
            have : (-π * ((4 * t : ℝ) : ℂ) * (k : ℂ) ^ 2) = ((-π * (4 * t) * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.ofReal_re]; ring
        simp_rw [hterm]; rw [VanDerBlij.tsum_prod_fin_int _ (fun _ => hsumm), Finset.prod_mul_distrib]
        congr 1; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← Complex.cpow_nat_mul]; congr 1; ring
      have hprod : Tendsto (fun t : ℝ => ∏ _i : Fin N, (((4 * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (k : ℂ) ^ 2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h1 : Tendsto (fun t : ℝ => ((4 * t : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (k : ℂ) ^ 2))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using (VanDerBlij.tendsto_shifted_theta 0).comp h4t
        simpa using tendsto_finsetProd (Finset.univ : Finset (Fin N)) (fun _ _ => h1)
      exact hprod.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hfactor t ht).symm)
    let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => |lam j|)
    have hlamMin_pos : 0 < lamMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => abs_pos.mpr (hlam_ne j)
    have hdiff_zero : Tendsto (fun t : ℝ => S_full t - S_main t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      let B_fn : ℝ → ℝ := fun t => (8 * t / lamMin) * (2 : ℝ) ^ N * ∏ _i : Fin N, (t ^ (1 / 2 : ℝ) * ∑' k : ℤ, Real.exp (-π * t * (k : ℝ) ^ 2))
      have hB_lim : Tendsto B_fn (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hth : Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ) * ∑' k : ℤ, Real.exp (-π * t * (k : ℝ) ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          have hc : Tendsto (fun t : ℝ => ((t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-π * (t : ℂ) * (k : ℂ) ^ 2)).re) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            rw [← Complex.one_re]; exact (Complex.continuous_re.tendsto 1).comp (by simpa only [Complex.ofReal_zero, add_zero] using VanDerBlij.tendsto_shifted_theta 0)
          refine hc.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have hct : (t : ℂ) ^ (1 / 2 : ℂ) = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by simpa using (Complex.ofReal_cpow ht.le (1 / 2 : ℝ)).symm
          have hcs : (∑' k : ℤ, Complex.exp (-π * (t : ℂ) * (k : ℂ) ^ 2)) = ((∑' k : ℤ, Real.exp (-π * t * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_tsum]; exact tsum_congr fun k => by rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          simp only [hct, hcs, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hlin0 : Tendsto (fun t : ℝ => (8 * t / lamMin) * (2 : ℝ) ^ N) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using ((((continuous_id (X := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul 8).div_const lamMin |>.mul_const ((2 : ℝ) ^ N)
        simpa only [zero_mul] using hlin0.mul (by simpa using tendsto_finsetProd Finset.univ fun (_ : Fin N) _ => hth)
      refine squeeze_zero_norm' ?_ hB_lim
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (by positivity : 0 < lamMin / 2))] with t (ht : 0 < t) htle
      have hterm_bd : ∀ k : Fin N → ℤ,
          ‖Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (∑ i : Fin N, (k i : ℂ) ^ 2) + Z_fn t k) - Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2)‖ ≤
            (8 * t / lamMin) * Real.exp (-π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) := fun k => by
        have hZ_norm : ‖Z_fn t k‖ ≤ (8 * π * t ^ 2 / lamMin) * ∑ i : Fin N, (k i : ℝ) ^ 2 := by
          dsimp only [Z_fn]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg ht.le]
          have hsum_le : ‖∑ j : Fin N, ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * ((lam j : ℂ) / 2)))‖ ≤ (∑ j : Fin N, (y_k k j) ^ 2) / (lamMin / 2) := by
            rw [Finset.sum_div]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            have hden : lamMin / 2 ≤ ‖(t : ℂ) - I * ((lam j : ℂ) / 2)‖ := by
              have h1 : lamMin / 2 ≤ |lam j| / 2 := div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (by norm_num)
              have him : |((t : ℂ) - I * ((lam j : ℂ) / 2)).im| = |lam j| / 2 := by simp [abs_div]
              exact h1.trans (him ▸ Complex.abs_im_le_norm _)
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
          calc 4 * π * t ^ 2 * ‖∑ j : Fin N, ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * ((lam j : ℂ) / 2)))‖
              ≤ 4 * π * t ^ 2 * ((∑ j : Fin N, (y_k k j) ^ 2) / (lamMin / 2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (8 * π * t ^ 2 / lamMin) * ∑ i : Fin N, (k i : ℝ) ^ 2 := by rw [hynorm_r k]; ring
        have hZ_re : (Z_fn t k).re ≤ 2 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2 := by
          have hre_ex : (Z_fn t k).re = 4 * π * t ^ 2 * ∑ j : Fin N, (y_k k j) ^ 2 * (t / (t ^ 2 + (lam j / 2) ^ 2)) := by
            dsimp only [Z_fn]
            rw [show (4 : ℂ) * π * (t : ℂ) ^ 2 = ((4 * π * t ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            have hnsq : Complex.normSq ((t : ℂ) - I * ((lam j : ℂ) / 2)) = t ^ 2 + (lam j / 2) ^ 2 := by simp [Complex.normSq_apply, sq]
            rw [div_eq_mul_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.inv_re, hnsq]; simp [div_eq_mul_inv]
          rw [hre_ex, ← hynorm_r k, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          have hlj : t ^ 2 ≤ (lam j / 2) ^ 2 := by
            have hle : t ≤ |lam j / 2| := by rw [abs_div, abs_two]; exact htle.trans (div_le_div_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (by norm_num))
            nlinarith [sq_abs (lam j / 2), abs_nonneg (lam j / 2), ht.le]
          have hfrac : t ^ 2 / (t ^ 2 + (lam j / 2) ^ 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          rw [show 4 * π * t ^ 2 * ((y_k k j) ^ 2 * (t / (t ^ 2 + (lam j / 2) ^ 2))) = 4 * π * t * (y_k k j) ^ 2 * (t ^ 2 / (t ^ 2 + (lam j / 2) ^ 2)) by ring]
          have hnn : 0 ≤ 4 * π * t * (y_k k j) ^ 2 := by positivity
          nlinarith
        rw [show Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (∑ i : Fin N, (k i : ℂ) ^ 2) + Z_fn t k) - Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2) =
              Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2) * (Complex.exp (Z_fn t k) - 1) by rw [Complex.exp_add]; ring,
            norm_mul, Complex.norm_exp,
            show (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2).re = -4 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2 by
              have : (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2) = ((-4 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
              rw [this, Complex.ofReal_re]]
        have hsum_nn : 0 ≤ ∑ i : Fin N, (k i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h1 := mul_le_mul_of_nonneg_left ((VanDerBlij.cexp_sub_one_norm_le (Z_fn t k)).trans (mul_le_mul hZ_norm (Real.exp_le_exp.mpr (max_le (by positivity) hZ_re)) (Real.exp_pos _).le (by positivity))) (Real.exp_pos (-4 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2)).le
        have hu : (π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) * Real.exp (-(π * t * ∑ i : Fin N, (k i : ℝ) ^ 2)) ≤ 1 := by
          set u := π * t * ∑ i : Fin N, (k i : ℝ) ^ 2
          calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) := mul_le_mul_of_nonneg_right (le_trans (by linarith) (Real.add_one_le_exp u)) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        refine h1.trans ?_
        have hcomb : Real.exp (-4 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) * ((8 * π * t ^ 2 / lamMin * ∑ i : Fin N, (k i : ℝ) ^ 2) * Real.exp (2 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2)) =
            (8 * t / lamMin) * Real.exp (-π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) * ((π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) * Real.exp (-(π * t * ∑ i : Fin N, (k i : ℝ) ^ 2))) := by
          have hexp : Real.exp (-4 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) * Real.exp (2 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) =
              Real.exp (-π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) * Real.exp (-(π * t * ∑ i : Fin N, (k i : ℝ) ^ 2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc _ = (8 * π * t ^ 2 / lamMin * ∑ i : Fin N, (k i : ℝ) ^ 2) * (Real.exp (-4 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) * Real.exp (2 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2)) := by ring
            _ = _ := by rw [hexp]; ring
        rw [hcomb]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (by positivity)
      have hsumm_t : Summable (fun k : Fin N → ℤ => Real.exp (-π * t * ∑ i : Fin N, (k i : ℝ) ^ 2)) :=
        (VanDerBlij.summable_prod_fin_int_nonneg (fun _ k => Real.exp (-π * t * (k : ℝ) ^ 2)) (fun _ _ => (Real.exp_pos _).le) (fun _ => by simpa [mul_assoc] using VanDerBlij.summable_exp_neg_mul_int_sq (mul_pos pi_pos ht))).congr fun k => by rw [← Real.exp_sum, Finset.mul_sum]
      have hsumm_main : Summable (fun k : Fin N → ℤ => Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2)) :=
        Summable.of_norm_bounded hsumm_t fun k => by
          rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
          have : (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2) = ((-4 * π * t * ∑ i : Fin N, (k i : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.ofReal_re]; have : 0 ≤ ∑ i : Fin N, (k i : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _; nlinarith [mul_pos pi_pos ht]
      have hsumm_diff : Summable (fun k : Fin N → ℤ => ‖Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (∑ i : Fin N, (k i : ℂ) ^ 2) + Z_fn t k) - Complex.exp (-π * ((4 * t : ℝ) : ℂ) * ∑ i : Fin N, (k i : ℂ) ^ 2)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsumm_t.mul_left _)
      have hsumm_full : Summable (fun k : Fin N → ℤ => Complex.exp (-π * ((4 * t : ℝ) : ℂ) * (∑ i : Fin N, (k i : ℂ) ^ 2) + Z_fn t k)) := by
        simpa only [sub_add_cancel] using hsumm_diff.of_norm.add hsumm_main
      have hnorm_4t : ‖((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2)‖ = (2 : ℝ) ^ N * (t ^ (1 / 2 : ℝ)) ^ N := by
        have h1 : ((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2) = (((4 * t) ^ ((N : ℝ) / 2) : ℝ) : ℂ) := by simpa using (Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * t) ((N : ℝ) / 2)).symm
        rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        calc (4 * t) ^ ((N : ℝ) / 2) = ((4 * t) ^ (1 / 2 : ℝ)) ^ N := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
          _ = (2 * t ^ (1 / 2 : ℝ)) ^ N := by rw [Real.mul_rpow (by norm_num) ht.le, h4]
          _ = (2 : ℝ) ^ N * (t ^ (1 / 2 : ℝ)) ^ N := mul_pow _ _ _
      have htsum_t : (∑' k : Fin N → ℤ, Real.exp (-π * t * ∑ i : Fin N, (k i : ℝ) ^ 2)) = ∏ _i : Fin N, ∑' k : ℤ, Real.exp (-π * t * (k : ℝ) ^ 2) := by
        apply Complex.ofReal_injective; rw [Complex.ofReal_tsum, Complex.ofReal_prod]; simp_rw [Complex.ofReal_tsum]
        have hsi : Summable (fun k : ℤ => ‖(Real.exp (-π * t * (k : ℝ) ^ 2) : ℂ)‖) :=
          (VanDerBlij.summable_exp_neg_mul_int_sq (mul_pos pi_pos ht)).congr fun k => by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; congr 2; ring
        rw [← VanDerBlij.tsum_prod_fin_int _ (fun _ => hsi)]
        exact tsum_congr fun k => by rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.mul_sum]
      dsimp only [S_full, S_main, B_fn]
      rw [← mul_sub, norm_mul, hnorm_4t, ← hsumm_full.tsum_sub hsumm_main]
      calc (2 : ℝ) ^ N * (t ^ (1 / 2 : ℝ)) ^ N * ‖∑' k : Fin N → ℤ, _‖
          ≤ (2 : ℝ) ^ N * (t ^ (1 / 2 : ℝ)) ^ N * ∑' k : Fin N → ℤ, ‖_‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsumm_diff) (by positivity)
        _ ≤ (2 : ℝ) ^ N * (t ^ (1 / 2 : ℝ)) ^ N * ∑' k : Fin N → ℤ, (8 * t / lamMin) * Real.exp (-π * t * ∑ i : Fin N, (k i : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm_bd hsumm_diff (hsumm_t.mul_left _)) (by positivity)
        _ = (8 * t / lamMin) * (2 : ℝ) ^ N * ((t ^ (1 / 2 : ℝ)) ^ N * ∑' k : Fin N → ℤ, Real.exp (-π * t * ∑ i : Fin N, (k i : ℝ) ^ 2)) := by rw [tsum_mul_left]; ring
        _ = (8 * t / lamMin) * (2 : ℝ) ^ N * ∏ _i : Fin N, (t ^ (1 / 2 : ℝ) * ∑' k : ℤ, Real.exp (-π * t * (k : ℝ) ^ 2)) := by
            rw [htsum_t, Finset.prod_mul_distrib]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hS_full_lim : Tendsto S_full (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hS_main_lim
    have hpref_lim : Tendsto (fun t : ℝ => ∏ j : Fin N, ((t : ℂ) - I * ((lam j : ℂ) / 2)) ^ (-(1 / 2 : ℂ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.sqrt 2 : ℂ) ^ N * Complex.exp (π * I / 4 * (VanDerBlij.latticeSignature Q : ℂ)))) := by
      have h2t : Tendsto (fun t : ℝ => 2 * t) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa using (((continuous_id (X := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul 2)
          (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos (by norm_num) ht)
      refine (tendsto_const_nhds.mul ((VanDerBlij.tendsto_eigenvalue_prefactor hSymm hUnim).comp h2t)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hscale : ∀ j : Fin N, ((t : ℂ) - I * ((lam j : ℂ) / 2)) ^ (-(1 / 2 : ℂ)) =
          (Real.sqrt 2 : ℂ) * (((2 * t : ℝ) : ℂ) - I * (lam j : ℂ)) ^ (-(1 / 2 : ℂ)) := fun j => by
        set z : ℂ := ((2 * t : ℝ) : ℂ) - I * (lam j : ℂ)
        have hz_ne : z ≠ 0 := fun h => by have := congrArg Complex.re h; simp [z] at this; linarith
        have hhalf_ne : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
        have hmul_eq : (t : ℂ) - I * ((lam j : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) * z := by simp only [z]; push_cast; ring
        have hlog : Complex.log (((1 / 2 : ℝ) : ℂ) * z) = Complex.log ((1 / 2 : ℝ) : ℂ) + Complex.log z := by
          apply Complex.ext
          · simp only [Complex.add_re, Complex.log_re, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
            exact Real.log_mul (by norm_num) (norm_pos_iff.mpr hz_ne).ne'
          · simp only [Complex.add_im, Complex.log_im, Complex.arg_real_mul z (by norm_num : (0 : ℝ) < 1 / 2),
              Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), zero_add]
        have hcpow : (((1 / 2 : ℝ) : ℂ) * z) ^ (-(1 / 2 : ℂ)) = (((1 / 2 : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) * z ^ (-(1 / 2 : ℂ)) := by
          rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hhalf_ne hz_ne), Complex.cpow_def_of_ne_zero hhalf_ne,
            Complex.cpow_def_of_ne_zero hz_ne, hlog, add_mul, Complex.exp_add]
        rw [hmul_eq, hcpow]; congr 1
        have h12 : (((1 / 2 : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) = ((((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) := by
          simpa using (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (-(1 / 2 : ℝ))).symm
        rw [h12, Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
      simp_rw [hscale, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
    have hRHS_lim : Tendsto
        (fun t : ℝ => ((4 * t : ℝ) : ℂ) ^ ((N : ℂ) / 2) * (∑' k : Fin N → ℤ, VanDerBlij.gaussFn (A_fn t) 0 (fun i => (k i : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Real.sqrt 2 : ℂ) ^ N * Complex.exp (π * I / 4 * (VanDerBlij.latticeSignature Q : ℂ)))) := by
      simpa only [mul_one] using (hpref_lim.mul hS_full_lim).congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hRHS_eq t ht).symm)
    have huniq := tendsto_nhds_unique hLHS_lim hRHS_lim
    rw [huniq]; congr 2; ring

/-- **Milgram's Theorem in `ZMod 8`:** For every unimodular symmetric integer lattice `Q`,
`brownKervaire (unimodularQuad Q) = (latticeSignature Q : ZMod 8)`. -/
theorem brownKervaire_unimodularQuad {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    brownKervaire (unimodularQuad Q hSymm hUnim) = (VanDerBlij.latticeSignature Q : ZMod 8) := by
  apply brownKervaire_eq_of_brownSum; rw [brownSum_unimodularQuad hSymm hUnim, cexp_brown_int]
theorem brownKervaire_unimodularQuad_modEq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) :
    ((brownKervaire (unimodularQuad Q hSymm hUnim)).val : ℤ) ≡ VanDerBlij.latticeSignature Q [ZMOD 8] := by
  rw [brownKervaire_unimodularQuad hSymm hUnim]; exact (ZMod.intCast_eq_intCast_iff _ _ 8).mp (by simp)
/-- Direct Van der Blij bridge: for every characteristic vector `w` of a unimodular lattice `Q`,
`brownKervaire (unimodularQuad Q) = (wᵀ Q w : ZMod 8)`. -/
theorem brownKervaire_unimodularQuad_eq_characteristic {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) {w : Fin n → ℤ} (hChar : VanDerBlij.IsCharacteristic Q w) :
    brownKervaire (unimodularQuad Q hSymm hUnim) = ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ZMod 8) := by
  rw [brownKervaire_unimodularQuad hSymm hUnim]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 8).mpr (by exact_mod_cast VanDerBlij.van_der_blij hSymm hUnim hChar)

/-- Symplectic `ℤ₂`-quadratic refinement induced by an even unimodular symmetric lattice `Q` of rank `2g`. -/
def evenUnimodularSympQuad {g : ℕ} (Q : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ)
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det)
    (hEven : ∀ x : Fin (2 * g) → ℤ, (2 : ℤ) ∣ x ⬝ᵥ (Q *ᵥ x)) : SympQuadZ2 g where
  ω := (unimodularQuad Q hSymm hUnim).B
  q₂ x := (((liftZ x ⬝ᵥ (Q *ᵥ liftZ x)) / 2 : ℤ) : ZMod 2)
  ω_add_left := (unimodularQuad Q hSymm hUnim).B_add_left
  ω_symm := (unimodularQuad Q hSymm hUnim).B_symm
  ω_alt x := by
    have hbil : ((liftZ x ⬝ᵥ (Q *ᵥ liftZ x) : ℤ) : ZMod 2) = (unimodularQuad Q hSymm hUnim).B x x := by
      simp only [unimodularQuad, dotProduct, Matrix.mulVec, liftZ, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hbil]; rcases hEven (liftZ x) with ⟨k, hk⟩
    rw [hk, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
  ω_nondeg := (unimodularQuad Q hSymm hUnim).B_nondeg
  q₂_add x y := by
    apply two_mul_lift24_inj
    have h2 : ∀ z : Fin (2 * g) → ZMod 2,
        2 * lift24 ((((liftZ z ⬝ᵥ (Q *ᵥ liftZ z)) / 2 : ℤ) : ZMod 2)) = (unimodularQuad Q hSymm hUnim).q z := fun z => by
      rcases hEven (liftZ z) with ⟨k, hk⟩
      rw [← two_mul_intCast_zmod4, show (liftZ z ⬝ᵥ (Q *ᵥ liftZ z)) / 2 = k by omega]
      change (2 : ZMod 4) * (k : ZMod 4) = ((liftZ z ⬝ᵥ (Q *ᵥ liftZ z) : ℤ) : ZMod 4)
      rw [hk]; push_cast; rfl
    rw [two_mul_lift24_add, two_mul_lift24_add, h2, h2, h2, (unimodularQuad Q hSymm hUnim).q_add]

/-- Every even unimodular symmetric lattice of rank `2g` has vanishing Arf invariant (`Arf = 0`). -/
theorem arfInv_evenUnimodular_eq_zero {g : ℕ} {Q : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) (hEven : ∀ x : Fin (2 * g) → ℤ, (2 : ℤ) ∣ x ⬝ᵥ (Q *ᵥ x)) :
    arfInv (evenUnimodularSympQuad Q hSymm hUnim hEven) = 0 := by
  have hequiv : QuadZ4Equiv (evenUnimodularSympQuad Q hSymm hUnim hEven).toQuadZ4 (unimodularQuad Q hSymm hUnim) :=
    ⟨LinearEquiv.refl (ZMod 2) _, fun x => by
      rcases hEven (liftZ x) with ⟨k, hk⟩
      change ((liftZ x ⬝ᵥ (Q *ᵥ liftZ x) : ℤ) : ZMod 4) = 2 * lift24 ((((liftZ x ⬝ᵥ (Q *ᵥ liftZ x)) / 2 : ℤ) : ZMod 2))
      rw [← two_mul_intCast_zmod4, show (liftZ x ⬝ᵥ (Q *ᵥ liftZ x)) / 2 = k by omega, hk]; push_cast; rfl⟩
  have hβ := brownKervaire_toQuadZ4 (evenUnimodularSympQuad Q hSymm hUnim hEven)
  rw [brownKervaire_eq_of_equiv hequiv, brownKervaire_unimodularQuad hSymm hUnim] at hβ
  rcases VanDerBlij.even_unimodular_signature_dvd_eight hSymm hUnim hEven with ⟨m, hm⟩
  have h0 : (VanDerBlij.latticeSignature Q : ZMod 8) = 0 := by
    rw [hm, Int.cast_mul, show ((8 : ℤ) : ZMod 8) = 0 by decide, zero_mul]
  rw [h0] at hβ; rcases zmod2_cases (arfInv (evenUnimodularSympQuad Q hSymm hUnim hEven)) with ha | ha
  · exact ha
  · rw [ha] at hβ; exact absurd hβ (by decide)
end
end EverythingIsALie.Topology.ArfBrownKervaire
