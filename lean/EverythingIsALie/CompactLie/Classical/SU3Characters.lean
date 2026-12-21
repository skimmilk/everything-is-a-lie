/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.Classical.SUNGeneralWeyl
import EverythingIsALie.Lie.Representations.SL3AllIrredsBridge

/-!
# Compact `SU(3)` Representations, Weyl Character Formula, and 2D Weyl-Measure Orthogonality

Constructs the maximal torus `T² ⊂ SU(3)`, the genuine compact `SU(3)` group representations
`su3GroupHarmonicRep p q` on `SL3Harmonic p q` for all `(p, q) ∈ ℕ²`, the exact `ℤ₃` center
triality action and `PSU(3)` descent criterion, the compact `SU(3)` Weyl character formula on `T²`,
and exact 2D Weyl-measure `intervalIntegral` character orthogonality on `[0, 2π] × [0, 2π]`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open EverythingIsALie.Lie.SL3AllIrredsBridge
noncomputable section

private abbrev pC (c : ℂ) : Poly6 := MvPolynomial.C c
private abbrev pX (v : Var6) : Poly6 := MvPolynomial.X v
private abbrev pD (v : Var6) : Derivation ℂ Poly6 Poly6 := MvPolynomial.pderiv v
private abbrev S3 := Equiv.Perm (Fin 3)

/-! ### 1. Maximal Torus `T² ⊂ SU(3)` and Center `Z(SU(3)) ≅ ℤ₃` -/

/-- Diagonal eigenvalues `(e^{iθ₁}, e^{iθ₂}, e^{-i(θ₁+θ₂)})` of a maximal torus element of `SU(3)`. -/
def su3TorusDiag (θ₁ θ₂ : ℝ) : Fin 3 → ℂ :=
  ![Complex.exp ((θ₁ : ℂ) * Complex.I), Complex.exp ((θ₂ : ℂ) * Complex.I),
    Complex.exp (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I))]

private lemma star_exp_real_mul_I (t : ℝ) :
    star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-((t : ℂ) * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma star_exp_neg_real_mul_I (t : ℝ) :
    star (Complex.exp (-((t : ℂ) * Complex.I))) = Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]

/-- The determinant-one identity `x₀ x₁ x₂ = 1` for `su3TorusDiag θ₁ θ₂`. -/
theorem su3TorusDiag_prod (θ₁ θ₂ : ℝ) :
    su3TorusDiag θ₁ θ₂ 0 * su3TorusDiag θ₁ θ₂ 1 * su3TorusDiag θ₁ θ₂ 2 = 1 := by
  simp only [su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← Complex.exp_add, ← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring

private lemma su3TorusDiag_star_eq (θ₁ θ₂ : ℝ) :
    star (su3TorusDiag θ₁ θ₂ 0) = su3TorusDiag θ₁ θ₂ 1 * su3TorusDiag θ₁ θ₂ 2 ∧
    star (su3TorusDiag θ₁ θ₂ 1) = su3TorusDiag θ₁ θ₂ 2 * su3TorusDiag θ₁ θ₂ 0 ∧
    star (su3TorusDiag θ₁ θ₂ 2) = su3TorusDiag θ₁ θ₂ 0 * su3TorusDiag θ₁ θ₂ 1 := by
  simp only [su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    star_exp_real_mul_I, star_exp_neg_real_mul_I, ← Complex.exp_add]
  exact ⟨congrArg Complex.exp (by push_cast; ring), congrArg Complex.exp (by push_cast; ring),
    congrArg Complex.exp (by push_cast; ring)⟩

private lemma su3TorusDiag_mul_star (θ₁ θ₂ : ℝ) (i : Fin 3) :
    su3TorusDiag θ₁ θ₂ i * star (su3TorusDiag θ₁ θ₂ i) = 1 := by
  have hi : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hi i with rfl | rfl | rfl <;>
    simp only [su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      star_exp_real_mul_I, star_exp_neg_real_mul_I, ← Complex.exp_add] <;> simp

/-- Maximal torus element `diag(e^{iθ₁}, e^{iθ₂}, e^{-i(θ₁+θ₂)}) ∈ SU(3)`. -/
def su3Torus (θ₁ θ₂ : ℝ) : CompactSU 3 :=
  ⟨Matrix.diagonal (su3TorusDiag θ₁ θ₂), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, by rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact su3TorusDiag_prod θ₁ θ₂⟩
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (Matrix.diagonal (su3TorusDiag θ₁ θ₂)) = Matrix.diagonal (fun i => star (su3TorusDiag θ₁ θ₂ i)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    rw [hstar, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simpa [Matrix.diagonal] using su3TorusDiag_mul_star θ₁ θ₂ i
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]⟩

theorem su3Torus_zero : su3Torus 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su3Torus, su3TorusDiag]

theorem su3Torus_add (θ₁ θ₂ φ₁ φ₂ : ℝ) :
    su3Torus (θ₁ + φ₁) (θ₂ + φ₂) = su3Torus θ₁ θ₂ * su3Torus φ₁ φ₂ := by
  apply Subtype.ext
  change Matrix.diagonal (su3TorusDiag (θ₁ + φ₁) (θ₂ + φ₂)) =
    Matrix.diagonal (su3TorusDiag θ₁ θ₂) * Matrix.diagonal (su3TorusDiag φ₁ φ₂)
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    have hi : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hi i with rfl | rfl | rfl <;>
      simp only [su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← Complex.exp_add] <;>
      (congr 1; push_cast; ring)
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The primitive cube root of unity `ω = e^{2πi/3}`. -/
def su3Omega : ℂ := Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)
theorem su3Omega_ne_zero : su3Omega ≠ 0 := Complex.exp_ne_zero _
theorem su3Omega_cube : su3Omega ^ 3 = 1 := by
  rw [su3Omega, ← Complex.exp_nat_mul]; convert Complex.exp_two_pi_mul_I using 2; push_cast; ring
theorem su3Omega_ne_one : su3Omega ≠ 1 := by
  intro h; have hre := congrArg Complex.re h
  rw [su3Omega, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  linarith

/-- The generator `ω · I₃ ∈ Z(SU(3))` of the center of `SU(3)`. -/
def su3CenterOmega : CompactSU 3 := su3Torus (2 * Real.pi / 3) (2 * Real.pi / 3)
theorem su3CenterOmega_val : su3CenterOmega.1 = su3Omega • (1 : Mat3) := by
  have h2 : Complex.exp (-((2 * (Real.pi : ℂ) / 3 + 2 * (Real.pi : ℂ) / 3) * Complex.I)) =
      Complex.exp (2 * (Real.pi : ℂ) / 3 * Complex.I) := by
    rw [show -((2 * (Real.pi : ℂ) / 3 + 2 * (Real.pi : ℂ) / 3) * Complex.I) =
      (2 * (Real.pi : ℂ) / 3 * Complex.I) - 2 * Real.pi * Complex.I by ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [su3CenterOmega, su3Torus, su3TorusDiag, su3Omega, h2]
theorem su3CenterOmega_center (U : CompactSU 3) : su3CenterOmega * U = U * su3CenterOmega :=
  Subtype.ext <| by change su3CenterOmega.1 * U.1 = U.1 * su3CenterOmega.1; rw [su3CenterOmega_val]; simp
theorem su3CenterOmega_cube : su3CenterOmega ^ 3 = 1 :=
  Subtype.ext <| by change su3CenterOmega.1 ^ 3 = (1 : Mat3); rw [su3CenterOmega_val, smul_pow, one_pow, su3Omega_cube, one_smul]

/-! ### 2. Compact `SU(3)` Polynomial Action and `su3GroupHarmonicRep` -/

/-- Polynomial algebra endomorphism of `Poly6 = ℂ[z₀, z₁, z₂, w₀, w₁, w₂]` induced by `U ∈ Mat₃(ℂ)`:
`z_j ↦ ∑_i U_{ij} z_i` and `w_j ↦ ∑_i conj(U_{ij}) w_i`. -/
def su3PolyAut (U : Mat3) : Poly6 →ₐ[ℂ] Poly6 :=
  MvPolynomial.aeval fun v : Var6 => match v with
    | Sum.inl j => ∑ i : Fin 3, pC (U i j) * pX (Sum.inl i)
    | Sum.inr j => ∑ i : Fin 3, pC (star (U i j)) * pX (Sum.inr i)

theorem su3PolyAut_one : su3PolyAut (1 : Mat3) = AlgHom.id ℂ Poly6 := by
  apply MvPolynomial.algHom_ext; intro v; rcases v with j | j <;> fin_cases j <;> simp [su3PolyAut, pC, pX, Fin.sum_univ_three]

theorem su3PolyAut_mul (U V : Mat3) : su3PolyAut (U * V) = (su3PolyAut U).comp (su3PolyAut V) := by
  apply MvPolynomial.algHom_ext; intro v; rcases v with j | j
  · simp only [AlgHom.comp_apply, su3PolyAut, pC, pX, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · simp only [AlgHom.comp_apply, su3PolyAut, pC, pX, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply, star_sum, star_mul',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Exact `SU(3)`-invariance of the radial contraction polynomial `r² = z₀ w₀ + z₁ w₁ + z₂ w₂`. -/
theorem su3PolyAut_rSqPoly (U : CompactSU 3) : su3PolyAut U.1 rSqPoly = rSqPoly := by
  have hUU : ∀ i j : Fin 3, ∑ k : Fin 3, U.1 i k * star (U.1 j k) = (1 : Mat3) i j := fun i j => by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using congrFun (congrFun U.2.1.2 i) j
  have hterm (k : Fin 3) : su3PolyAut U.1 (pX (Sum.inl k) * pX (Sum.inr k)) =
      ∑ i : Fin 3, ∑ j : Fin 3, pC (U.1 i k * star (U.1 j k)) * (pX (Sum.inl i) * pX (Sum.inr j)) := by
    simp only [map_mul, su3PolyAut, pC, pX, MvPolynomial.aeval_X]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [rSqPoly, map_sum, hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
  trans ∑ j : Fin 3, pC (∑ k : Fin 3, U.1 i k * star (U.1 j k)) * (pX (Sum.inl i) * pX (Sum.inr j))
  · exact Finset.sum_congr rfl fun _ _ => by simp only [pC, map_sum, Finset.sum_mul]
  · simp_rw [hUU]; rw [Finset.sum_eq_single i (fun j _ hji => by simp [pC, Ne.symm hji]) (fun h => absurd (Finset.mem_univ _) h)]; simp [pC]

private lemma biPolySub_mul_mem {p₁ q₁ p₂ q₂ : ℕ} {P Q : Poly6} (hP : P ∈ BiPolySub p₁ q₁) (hQ : Q ∈ BiPolySub p₂ q₂) :
    P * Q ∈ BiPolySub (p₁ + p₂) (q₁ + q₂) := by
  intro m hm; have hc : MvPolynomial.coeff m (P * Q) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_mul] at hc; obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hm₁ := hP m₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hm₂ := hQ m₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  rw [← Finset.mem_antidiagonal.mp hmem]
  exact ⟨by have := hm₁.1; have := hm₂.1; simp only [Finsupp.add_apply]; omega,
    by have := hm₁.2; have := hm₂.2; simp only [Finsupp.add_apply]; omega⟩

private lemma biPolySub_pow_mem {a b : ℕ} {P : Poly6} (hP : P ∈ BiPolySub a b) (k : ℕ) :
    P ^ k ∈ BiPolySub (k * a) (k * b) := by
  induction k with
  | zero => intro m hm; rw [pow_zero, show (1 : Poly6) = MvPolynomial.monomial 0 1 from rfl, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm; exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact biPolySub_mul_mem ih hP

private lemma monomial_eq_six_pows (m : Var6 →₀ ℕ) :
    MvPolynomial.monomial m (1 : ℂ) = pX (Sum.inl 0) ^ m (Sum.inl 0) * pX (Sum.inl 1) ^ m (Sum.inl 1) *
      pX (Sum.inl 2) ^ m (Sum.inl 2) * pX (Sum.inr 0) ^ m (Sum.inr 0) * pX (Sum.inr 1) ^ m (Sum.inr 1) * pX (Sum.inr 2) ^ m (Sum.inr 2) := by
  simp only [pX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  refine congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) ?_
  apply Finsupp.ext; intro v; rcases v with i | i <;> fin_cases i <;> simp

/-- `su3PolyAut U` preserves every bihomogeneous subspace `BiPolySub p q`. -/
theorem su3PolyAut_mem_biPolySub (U : Mat3) {p q : ℕ} {P : Poly6} (hP : P ∈ BiPolySub p q) :
    su3PolyAut U P ∈ BiPolySub p q := by
  have hXinl (j : Fin 3) : su3PolyAut U (pX (Sum.inl j)) ∈ BiPolySub 1 0 := by
    simp only [su3PolyAut, pC, pX, MvPolynomial.aeval_X]
    refine Submodule.sum_mem _ fun i _ => by
      rw [← MvPolynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ fun m hm => by
        rw [MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
        subst hm; fin_cases i <;> exact ⟨by simp, by simp⟩
  have hXinr (j : Fin 3) : su3PolyAut U (pX (Sum.inr j)) ∈ BiPolySub 0 1 := by
    simp only [su3PolyAut, pC, pX, MvPolynomial.aeval_X]
    refine Submodule.sum_mem _ fun i _ => by
      rw [← MvPolynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ fun m hm => by
        rw [MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
        subst hm; fin_cases i <;> exact ⟨by simp, by simp⟩
  rw [P.as_sum, map_sum]; refine Submodule.sum_mem _ fun m hm => ?_; have hdeg := hP m hm
  rw [show MvPolynomial.monomial m (MvPolynomial.coeff m P) = MvPolynomial.coeff m P • MvPolynomial.monomial m (1 : ℂ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, monomial_eq_six_pows]
  refine Submodule.smul_mem _ _ ?_; simp only [map_mul, map_pow]
  have hmem := biPolySub_mul_mem (biPolySub_mul_mem (biPolySub_mul_mem (biPolySub_mul_mem
    (biPolySub_mul_mem (biPolySub_pow_mem (hXinl 0) (m (Sum.inl 0))) (biPolySub_pow_mem (hXinl 1) (m (Sum.inl 1))))
      (biPolySub_pow_mem (hXinl 2) (m (Sum.inl 2)))) (biPolySub_pow_mem (hXinr 0) (m (Sum.inr 0))))
      (biPolySub_pow_mem (hXinr 1) (m (Sum.inr 1)))) (biPolySub_pow_mem (hXinr 2) (m (Sum.inr 2)))
  have hp : m (Sum.inl 0) * 1 + m (Sum.inl 1) * 1 + m (Sum.inl 2) * 1 + m (Sum.inr 0) * 0 + m (Sum.inr 1) * 0 + m (Sum.inr 2) * 0 = p := by have := hdeg.1; omega
  have hq : m (Sum.inl 0) * 0 + m (Sum.inl 1) * 0 + m (Sum.inl 2) * 0 + m (Sum.inr 0) * 1 + m (Sum.inr 1) * 1 + m (Sum.inr 2) * 1 = q := by have := hdeg.2; omega
  rwa [hp, hq] at hmem

private lemma pderiv_inl_su3PolyAut (U : Mat3) (k : Fin 3) (P : Poly6) :
    pD (Sum.inl k) (su3PolyAut U P) = ∑ j : Fin 3, pC (U k j) * su3PolyAut U (pD (Sum.inl j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [su3PolyAut, pD]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p v hp =>
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp]
    have hX : pD (Sum.inl k) (su3PolyAut U (pX v)) = ∑ j : Fin 3, pC (U k j) * su3PolyAut U (pD (Sum.inl j) (pX v)) := by
      rcases v with m | m
      · simp only [su3PolyAut, pC, pX, pD, MvPolynomial.aeval_X, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_eq_mul, mul_zero]
        rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik.symm]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single m (fun j _ hjm => by simp [hjm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      · simp [su3PolyAut, pC, pX, pD, MvPolynomial.pderiv_X]
    rw [hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma pderiv_inr_su3PolyAut (U : Mat3) (k : Fin 3) (P : Poly6) :
    pD (Sum.inr k) (su3PolyAut U P) = ∑ j : Fin 3, pC (star (U k j)) * su3PolyAut U (pD (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [su3PolyAut, pD]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p v hp =>
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp]
    have hX : pD (Sum.inr k) (su3PolyAut U (pX v)) = ∑ j : Fin 3, pC (star (U k j)) * su3PolyAut U (pD (Sum.inr j) (pX v)) := by
      rcases v with m | m
      · simp [su3PolyAut, pC, pX, pD, MvPolynomial.pderiv_X]
      · simp only [su3PolyAut, pC, pX, pD, MvPolynomial.aeval_X, map_sum, Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, smul_eq_mul, mul_zero]
        rw [Finset.sum_eq_single k (fun i _ hik => by simp [hik.symm]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single m (fun j _ hjm => by simp [hjm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    rw [hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact `SU(3)`-equivariance of the contraction Laplacian `Δ = ∑_i ∂²/(∂z_i ∂w_i)` on `Poly6`. -/
theorem laplacianOp_su3PolyAut (U : CompactSU 3) (P : Poly6) :
    laplacianOp (su3PolyAut U.1 P) = su3PolyAut U.1 (laplacianOp P) := by
  have hHU : ∀ l j : Fin 3, ∑ k : Fin 3, star (U.1 k l) * U.1 k j = (1 : Mat3) l j := fun l j => by
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using congrFun (congrFun U.2.1.1 l) j
  simp only [laplacianOp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, pderiv_inr_su3PolyAut, map_sum]
  have hinner (k : Fin 3) : ∑ l : Fin 3, pD (Sum.inl k) (pC (star (U.1 k l)) * su3PolyAut U.1 (pD (Sum.inr l) P)) =
      ∑ l : Fin 3, ∑ j : Fin 3, pC (star (U.1 k l) * U.1 k j) * su3PolyAut U.1 (pD (Sum.inl j) (pD (Sum.inr l) P)) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, pD, pC, MvPolynomial.pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, pderiv_inl_su3PolyAut, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [pC, map_mul]; ring
  simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_; rw [Finset.sum_comm]
  trans ∑ j : Fin 3, pC (∑ k : Fin 3, star (U.1 k l) * U.1 k j) * su3PolyAut U.1 (pD (Sum.inl j) (pD (Sum.inr l) P))
  · exact Finset.sum_congr rfl fun _ _ => by simp only [pC, map_sum, Finset.sum_mul]
  · simp_rw [hHU]; rw [Finset.sum_eq_single l (fun j _ hjl => by simp [pC, Ne.symm hjl]) (fun h => absurd (Finset.mem_univ _) h)]; simp [pC]

private lemma su3PolyAut_mem_harmonic (p q : ℕ) (U : CompactSU 3) {P : Poly6} (hP : P ∈ SL3Harmonic p q) :
    su3PolyAut U.1 P ∈ SL3Harmonic p q := by
  cases p with
  | zero => exact su3PolyAut_mem_biPolySub U.1 hP
  | succ _ => cases q with
    | zero => exact su3PolyAut_mem_biPolySub U.1 hP
    | succ _ =>
      refine ⟨su3PolyAut_mem_biPolySub U.1 hP.1, ?_⟩
      change laplacianOp (su3PolyAut U.1 P) = 0; rw [laplacianOp_su3PolyAut, LinearMap.mem_ker.mp hP.2, map_zero]

/-- The genuine compact `SU(3)` group representation on `SL3Harmonic p q` for every `(p, q) ∈ ℕ²`. -/
def su3GroupHarmonicRep (p q : ℕ) : CompactSU 3 →* Module.End ℂ (SL3Harmonic p q) where
  toFun U := (su3PolyAut U.1).toLinearMap.restrict fun _ hP => su3PolyAut_mem_harmonic p q U hP
  map_one' := LinearMap.ext fun P => Subtype.ext (AlgHom.congr_fun su3PolyAut_one P.1)
  map_mul' U V := LinearMap.ext fun P => Subtype.ext (AlgHom.congr_fun (su3PolyAut_mul U.1 V.1) P.1)

/-- Dimension at the identity: `χ_{p,q}(1) = (p + 1)(q + 1)(p + q + 2) / 2`. -/
theorem su3GroupHarmonicRep_char_one (p q : ℕ) :
    groupChar (su3GroupHarmonicRep p q) 1 = ((p : ℂ) + 1) * ((q : ℂ) + 1) * ((p : ℂ) + (q : ℂ) + 2) / 2 := by
  rw [groupChar_one]; have hQ := (sl3Harmonic_weyl_dimension p q).2.1
  rw [(sl3Weight_formulas p q).1] at hQ; simpa using congrArg (Rat.cast (K := ℂ)) hQ

/-! ### 3. Torus Action, Center Triality, and Compact `SU(3)` Weyl Character Formula -/

private lemma coeff_aeval_diag (c : Var6 → ℂ) (P : Poly6) (m : Var6 →₀ ℕ) :
    MvPolynomial.coeff m (MvPolynomial.aeval (fun v : Var6 => pC (c v) * pX v) P) =
      (c (Sum.inl 0) ^ m (Sum.inl 0) * c (Sum.inl 1) ^ m (Sum.inl 1) * c (Sum.inl 2) ^ m (Sum.inl 2)) *
      (c (Sum.inr 0) ^ m (Sum.inr 0) * c (Sum.inr 1) ^ m (Sum.inr 1) * c (Sum.inr 2) ^ m (Sum.inr 2)) *
      MvPolynomial.coeff m P := by
  let eig (d : Var6 →₀ ℕ) : ℂ :=
    (c (Sum.inl 0) ^ d (Sum.inl 0) * c (Sum.inl 1) ^ d (Sum.inl 1) * c (Sum.inl 2) ^ d (Sum.inl 2)) *
    (c (Sum.inr 0) ^ d (Sum.inr 0) * c (Sum.inr 1) ^ d (Sum.inr 1) * c (Sum.inr 2) ^ d (Sum.inr 2))
  have hmon (d : Var6 →₀ ℕ) : MvPolynomial.aeval (fun v : Var6 => pC (c v) * pX v) (MvPolynomial.monomial d (1 : ℂ)) =
      MvPolynomial.monomial d (eig d) := by
    rw [monomial_eq_six_pows]; simp only [pX, pC, map_mul, map_pow, MvPolynomial.aeval_X, mul_pow]; simp only [← map_pow]
    have hstep : (pC (c (Sum.inl 0) ^ d (Sum.inl 0)) * pX (Sum.inl 0) ^ d (Sum.inl 0)) *
        (pC (c (Sum.inl 1) ^ d (Sum.inl 1)) * pX (Sum.inl 1) ^ d (Sum.inl 1)) *
        (pC (c (Sum.inl 2) ^ d (Sum.inl 2)) * pX (Sum.inl 2) ^ d (Sum.inl 2)) *
        (pC (c (Sum.inr 0) ^ d (Sum.inr 0)) * pX (Sum.inr 0) ^ d (Sum.inr 0)) *
        (pC (c (Sum.inr 1) ^ d (Sum.inr 1)) * pX (Sum.inr 1) ^ d (Sum.inr 1)) *
        (pC (c (Sum.inr 2) ^ d (Sum.inr 2)) * pX (Sum.inr 2) ^ d (Sum.inr 2)) = pC (eig d) * MvPolynomial.monomial d (1 : ℂ) := by
      rw [monomial_eq_six_pows]; simp only [pC, eig, map_mul]; ring
    rw [hstep, ← MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  conv_rhs => rw [P.as_sum, MvPolynomial.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [show MvPolynomial.monomial d (MvPolynomial.coeff d P) = MvPolynomial.coeff d P • MvPolynomial.monomial d (1 : ℂ) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hmon]
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
  by_cases hdm : d = m
  · subst hdm; simp [eig, mul_comm]
  · simp [hdm]

private lemma su3PolyAut_diag_eq (d : Fin 3 → ℂ) :
    su3PolyAut (Matrix.diagonal d) = MvPolynomial.aeval fun v : Var6 => pC (Sum.elim d (fun i => star (d i)) v) * pX v := by
  apply MvPolynomial.algHom_ext; intro v; rcases v with j | j <;> fin_cases j <;> simp [su3PolyAut, pC, pX, Fin.sum_univ_three]

/-- Exact `ℤ₃` center triality action: `ω · I₃` acts as `ω^(p - q) · id` on `SL3Harmonic p q`. -/
theorem su3GroupHarmonicRep_center (p q : ℕ) :
    su3GroupHarmonicRep p q su3CenterOmega = (su3Omega ^ ((p : ℤ) - (q : ℤ))) • LinearMap.id := by
  apply LinearMap.ext; intro P; apply Subtype.ext
  have hPbi : P.1 ∈ BiPolySub p q := by
    cases p with | zero => exact P.2 | succ _ => cases q with | zero => exact P.2 | succ _ => exact P.2.1
  have hdiag : su3CenterOmega.1 = Matrix.diagonal (fun _ : Fin 3 => su3Omega) := by
    rw [su3CenterOmega_val]; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  change su3PolyAut su3CenterOmega.1 P.1 = (su3Omega ^ ((p : ℤ) - (q : ℤ))) • P.1
  rw [hdiag, su3PolyAut_diag_eq]; apply MvPolynomial.ext; intro m
  rw [coeff_aeval_diag, MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hm : m ∈ P.1.support
  · have hdeg := hPbi m hm
    have hstar : star su3Omega = su3Omega⁻¹ := by rw [su3Omega, star_exp_real_mul_I, Complex.exp_neg]
    simp only [Sum.elim_inl, Sum.elim_inr, hstar]
    rw [← pow_add, ← pow_add, hdeg.1, ← pow_add, ← pow_add, hdeg.2, inv_pow,
      zpow_sub₀ su3Omega_ne_zero, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, mul_zero]

private lemma su3Omega_zpow_eq_one_iff (k : ℤ) : su3Omega ^ k = 1 ↔ (3 : ℤ) ∣ k := by
  constructor
  · intro hk
    have hmod : su3Omega ^ (k % 3) = 1 := by
      rw [show k = 3 * (k / 3) + k % 3 from (Int.mul_ediv_add_emod k 3).symm, zpow_add₀ su3Omega_ne_zero,
        zpow_mul, show su3Omega ^ (3 : ℤ) = 1 by exact_mod_cast su3Omega_cube, one_zpow, one_mul] at hk; exact hk
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
      have := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0); have := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3); omega
    rcases hcases with h0 | h1 | h2
    · exact Int.dvd_of_emod_eq_zero h0
    · rw [h1, zpow_one] at hmod; exact absurd hmod su3Omega_ne_one
    · rw [h2] at hmod; have hsq : su3Omega ^ 2 = 1 := by exact_mod_cast hmod
      have h3 := su3Omega_cube; rw [pow_succ, hsq, one_mul] at h3; exact absurd h3 su3Omega_ne_one
  · rintro ⟨m, rfl⟩; rw [zpow_mul, show su3Omega ^ (3 : ℤ) = 1 by exact_mod_cast su3Omega_cube, one_zpow]

/-- Exact `PSU(3) = SU(3)/ℤ₃` descent criterion: `ω · I₃` acts trivially on `V(p, q)` iff `3 ∣ (p - q)`. -/
theorem su3GroupHarmonicRep_center_eq_id_iff (p q : ℕ) :
    su3GroupHarmonicRep p q su3CenterOmega = LinearMap.id ↔ (3 : ℤ) ∣ ((p : ℤ) - (q : ℤ)) := by
  rw [su3GroupHarmonicRep_center, ← su3Omega_zpow_eq_one_iff]; constructor
  · intro h
    have hdim_pos : 0 < Module.finrank ℂ (SL3Harmonic p q) := by
      rw [(sl3Harmonic_weyl_dimension p q).1]
      have h1 : 1 ≤ (p + 1) * (q + 1) := Nat.mul_pos (Nat.succ_pos p) (Nat.succ_pos q)
      have h2 : 2 ≤ (p + 1) * (q + 1) * (p + q + 2) := by nlinarith
      omega
    have : Nontrivial (SL3Harmonic p q) := Module.nontrivial_of_finrank_pos hdim_pos
    obtain ⟨v, hv⟩ := exists_ne (0 : SL3Harmonic p q)
    have hv_eq := LinearMap.congr_fun h v
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hv_eq
    exact smul_left_injective ℂ hv (hv_eq.trans (one_smul ℂ v).symm)
  · intro h; rw [h, one_smul]

/-- On `T² ⊂ SU(3)`, `su3GroupHarmonicRep p q` agrees identically with `sl3HarmonicTorusOp`. -/
theorem su3GroupHarmonicRep_torus_eq (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3GroupHarmonicRep p q (su3Torus θ₁ θ₂) =
      sl3HarmonicTorusOp p q (su3TorusDiag θ₁ θ₂) (su3TorusDiag_prod θ₁ θ₂) := by
  have hbi (a b : ℕ) (Q : BiPolySub a b) : su3PolyAut (su3Torus θ₁ θ₂).1 Q.1 = (biPolyTorusOp a b (su3TorusDiag θ₁ θ₂) Q).1 := by
    let Q' : BiPolySub a b := ⟨su3PolyAut (su3Torus θ₁ θ₂).1 Q.1, su3PolyAut_mem_biPolySub _ Q.2⟩
    suffices hQ : Q' = biPolyTorusOp a b (su3TorusDiag θ₁ θ₂) Q from congrArg Subtype.val hQ
    apply (biPolyEquiv a b).injective; funext ab; have hst := su3TorusDiag_star_eq θ₁ θ₂
    simp only [biPolyTorusOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
    change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (ab.1.1 i).1) (fun i => (ab.2.1 i).1)))
        (su3PolyAut (Matrix.diagonal (su3TorusDiag θ₁ θ₂)) Q.1) =
      ((su3TorusDiag θ₁ θ₂ 0 ^ (ab.1.1 0).1 * su3TorusDiag θ₁ θ₂ 1 ^ (ab.1.1 1).1 * su3TorusDiag θ₁ θ₂ 2 ^ (ab.1.1 2).1) *
       ((su3TorusDiag θ₁ θ₂ 1 * su3TorusDiag θ₁ θ₂ 2) ^ (ab.2.1 0).1 * (su3TorusDiag θ₁ θ₂ 2 * su3TorusDiag θ₁ θ₂ 0) ^ (ab.2.1 1).1 *
        (su3TorusDiag θ₁ θ₂ 0 * su3TorusDiag θ₁ θ₂ 1) ^ (ab.2.1 2).1)) *
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (ab.1.1 i).1) (fun i => (ab.2.1 i).1))) Q.1
    rw [su3PolyAut_diag_eq, coeff_aeval_diag]; simp only [Sum.elim_inl, Sum.elim_inr, hst.1, hst.2.1, hst.2.2]; rfl
  cases p with
  | zero => exact LinearMap.ext fun P => Subtype.ext (hbi 0 q P)
  | succ p' => cases q with
    | zero => exact LinearMap.ext fun P => Subtype.ext (hbi (p' + 1) 0 P)
    | succ q' => exact LinearMap.ext fun P => Subtype.ext (hbi (p' + 1) (q' + 1) ⟨P.1, P.2.1⟩)

/-- Shifted partition weight `λ + ρ = (p + q + 2, q + 1, 0)` for `SU(3)` irrep `V(p, q)`. -/
def su3ShiftedWeight (p q : ℕ) : Fin 3 → ℕ := ![p + q + 2, q + 1, 0]
/-- Torus angle coordinates `(θ₁, θ₂, -(θ₁ + θ₂))` on `T² ⊂ SU(3)`. -/
def su3Angle (θ₁ θ₂ : ℝ) : Fin 3 → ℝ := ![θ₁, θ₂, -(θ₁ + θ₂)]
/-- The `SU(3)` Weyl denominator `Δ(θ₁, θ₂) = (x₀ - x₁)(x₀ - x₂)(x₁ - x₂)` on `T²`. -/
def su3WeylDenom (θ₁ θ₂ : ℝ) : ℂ :=
  (su3TorusDiag θ₁ θ₂ 0 - su3TorusDiag θ₁ θ₂ 1) * (su3TorusDiag θ₁ θ₂ 0 - su3TorusDiag θ₁ θ₂ 2) * (su3TorusDiag θ₁ θ₂ 1 - su3TorusDiag θ₁ θ₂ 2)
/-- The `S₃` alternating Weyl numerator `A_{p,q}(θ₁, θ₂)` on `T²`. -/
def su3WeylAlt (p q : ℕ) (θ₁ θ₂ : ℝ) : ℂ :=
  ∑ σ : S3, ((Equiv.Perm.sign σ : ℤ) : ℂ) * Complex.exp ((∑ i : Fin 3, (su3ShiftedWeight p q (σ i) : ℂ) * (su3Angle θ₁ θ₂ i : ℂ)) * Complex.I)

private lemma su3WeylAlt_eq_expanded (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3WeylAlt p q θ₁ θ₂ =
      su3TorusDiag θ₁ θ₂ 0 ^ (p + q + 2) * (su3TorusDiag θ₁ θ₂ 1 ^ (q + 1) - su3TorusDiag θ₁ θ₂ 2 ^ (q + 1)) +
      su3TorusDiag θ₁ θ₂ 1 ^ (p + q + 2) * (su3TorusDiag θ₁ θ₂ 2 ^ (q + 1) - su3TorusDiag θ₁ θ₂ 0 ^ (q + 1)) +
      su3TorusDiag θ₁ θ₂ 2 ^ (p + q + 2) * (su3TorusDiag θ₁ θ₂ 0 ^ (q + 1) - su3TorusDiag θ₁ θ₂ 1 ^ (q + 1)) := by
  have hterm (σ : S3) : Complex.exp ((∑ i : Fin 3, (su3ShiftedWeight p q (σ i) : ℂ) * (su3Angle θ₁ θ₂ i : ℂ)) * Complex.I) =
      su3TorusDiag θ₁ θ₂ 0 ^ su3ShiftedWeight p q (σ 0) * su3TorusDiag θ₁ θ₂ 1 ^ su3ShiftedWeight p q (σ 1) *
        su3TorusDiag θ₁ θ₂ 2 ^ su3ShiftedWeight p q (σ 2) := by
    simp only [Fin.sum_univ_three, su3Angle, su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  unfold su3WeylAlt; simp_rw [hterm]
  let e0 : S3 := 1; let e1 : S3 := Equiv.swap 1 2; let e2 : S3 := Equiv.swap 0 1
  let e3 : S3 := Equiv.swap 0 2; let e4 : S3 := Equiv.swap 0 1 * Equiv.swap 1 2; let e5 : S3 := Equiv.swap 0 2 * Equiv.swap 1 2
  rw [show (Finset.univ : Finset S3) = {e0, e1, e2, e3, e4, e5} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show ¬(e0 = e1 ∨ e0 = e2 ∨ e0 = e3 ∨ e0 = e4 ∨ e0 = e5) by decide, show ¬(e1 = e2 ∨ e1 = e3 ∨ e1 = e4 ∨ e1 = e5) by decide,
    show ¬(e2 = e3 ∨ e2 = e4 ∨ e2 = e5) by decide, show ¬(e3 = e4 ∨ e3 = e5) by decide, show ¬(e4 = e5) by decide, not_false_eq_true]
  have hs : Equiv.Perm.sign e0 = 1 ∧ Equiv.Perm.sign e1 = -1 ∧ Equiv.Perm.sign e2 = -1 ∧
      Equiv.Perm.sign e3 = -1 ∧ Equiv.Perm.sign e4 = 1 ∧ Equiv.Perm.sign e5 = 1 := by decide
  have hv : (e0 0 = 0 ∧ e0 1 = 1 ∧ e0 2 = 2) ∧ (e1 0 = 0 ∧ e1 1 = 2 ∧ e1 2 = 1) ∧
      (e2 0 = 1 ∧ e2 1 = 0 ∧ e2 2 = 2) ∧ (e3 0 = 2 ∧ e3 1 = 1 ∧ e3 2 = 0) ∧
      (e4 0 = 1 ∧ e4 1 = 2 ∧ e4 2 = 0) ∧ (e5 0 = 2 ∧ e5 1 = 0 ∧ e5 2 = 1) := by decide
  rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, hv.1.1, hv.1.2.1, hv.1.2.2, hv.2.1.1, hv.2.1.2.1, hv.2.1.2.2,
    hv.2.2.1.1, hv.2.2.1.2.1, hv.2.2.1.2.2, hv.2.2.2.1.1, hv.2.2.2.1.2.1, hv.2.2.2.1.2.2,
    hv.2.2.2.2.1.1, hv.2.2.2.2.1.2.1, hv.2.2.2.2.1.2.2, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]
  simp only [su3ShiftedWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, pow_zero]; ring

/-- **Exact Compact `SU(3)` Weyl Character Formula on `T²`:**
for all `(p, q) ∈ ℕ²` and all `(θ₁, θ₂) ∈ ℝ²`, `Δ(θ₁, θ₂) · χ_{p,q}(su3Torus θ₁ θ₂) = A_{p,q}(θ₁, θ₂)`. -/
theorem su3_compact_weyl_character_formula (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3WeylDenom θ₁ θ₂ * groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) = su3WeylAlt p q θ₁ θ₂ := by
  rw [groupChar, su3GroupHarmonicRep_torus_eq, su3WeylDenom, su3WeylAlt_eq_expanded]
  exact sl3Harmonic_weyl_character p q (su3TorusDiag θ₁ θ₂) (su3TorusDiag_prod θ₁ θ₂)

/-! ### 4. Exact 2D Compact `SU(3)` Weyl-Measure Character Orthogonality on `T²` -/

private lemma su3WeylAlt_eq_weylAlt (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3WeylAlt p q θ₁ θ₂ = weylAlt (suNCompactWeylData 3 (by omega)) (fun j => (su3ShiftedWeight p q ⟨j.1, by omega⟩ : ℤ)) ![θ₁, θ₂] := by
  have hang : su3Angle θ₁ θ₂ = suNAngle 3 ![θ₁, θ₂] := funext fun i => by fin_cases i <;> simp [su3Angle, suNAngle, Fin.sum_univ_two]
  rw [show su3WeylAlt p q θ₁ θ₂ = suNWeylAlt 3 (su3ShiftedWeight p q) ![θ₁, θ₂] by
        unfold su3WeylAlt suNWeylAlt; rw [hang]; simp only [← Complex.exp_sum, ← Finset.sum_mul, Int.cast_natCast]]
  exact suNWeylAlt_eq_weylAlt (N := 3) (by omega) rfl ![θ₁, θ₂]

/-- **Exact 2D Compact `SU(3)` Weyl-Measure Character Orthogonality on `T²`:**
`(1 / (6 (2π)²)) ∫₀^{2π} ∫₀^{2π} χ_{p₁,q₁}(θ₁,θ₂) conj(χ_{p₂,q₂}(θ₁,θ₂)) |Δ(θ₁,θ₂)|² dθ₂ dθ₁ = δ_{(p₁,q₁),(p₂,q₂)}`. -/
theorem su3_weyl_character_orthogonality (p₁ q₁ p₂ q₂ : ℕ) :
    ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) *
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        groupChar (su3GroupHarmonicRep p₁ q₁) (su3Torus θ₁ θ₂) *
        star (groupChar (su3GroupHarmonicRep p₂ q₂) (su3Torus θ₁ θ₂)) *
        ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0 := by
  let v (p q : ℕ) : Fin 2 → ℤ := fun j => (su3ShiftedWeight p q ⟨j.1, by omega⟩ : ℤ)
  have hdom (p q : ℕ) : (suNCompactWeylData 3 (by omega)).IsStrictDom (v p q) :=
    suNCompactWeylData_isStrictDom (N := 3) (by omega) (fun i j hij => by fin_cases i <;> fin_cases j <;> simp [su3ShiftedWeight] at hij ⊢) rfl
  have hcard : (Fintype.card (suNCompactWeylData 3 (by omega)).W : ℂ) = 6 := by
    change (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) = 6; rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  have hiff : v p₁ q₁ = v p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
    ⟨fun h => by have h0 := congrFun h 0; have h1 := congrFun h 1; simp [v, su3ShiftedWeight] at h0 h1; exact ⟨by omega, by omega⟩,
     fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩
  have hinteg (θ₁ θ₂ : ℝ) :
      groupChar (su3GroupHarmonicRep p₁ q₁) (su3Torus θ₁ θ₂) * star (groupChar (su3GroupHarmonicRep p₂ q₂) (su3Torus θ₁ θ₂)) *
      ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = weylAlt (suNCompactWeylData 3 (by omega)) (v p₁ q₁) ![θ₁, θ₂] * star (weylAlt (suNCompactWeylData 3 (by omega)) (v p₂ q₂) ![θ₁, θ₂]) := by
    rw [show ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = su3WeylDenom θ₁ θ₂ * star (su3WeylDenom θ₁ θ₂) by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      show _ * (_ * _) = (su3WeylDenom θ₁ θ₂ * groupChar (su3GroupHarmonicRep p₁ q₁) (su3Torus θ₁ θ₂)) * star (su3WeylDenom θ₁ θ₂ * groupChar (su3GroupHarmonicRep p₂ q₂) (su3Torus θ₁ θ₂)) by rw [star_mul']; ring,
      su3_compact_weyl_character_formula, su3_compact_weyl_character_formula, su3WeylAlt_eq_weylAlt, su3WeylAlt_eq_weylAlt]
  simp_rw [hinteg]
  rw [← torusIntegral_two (fun θ => weylAlt (suNCompactWeylData 3 (by omega)) (v p₁ q₁) θ * star (weylAlt (suNCompactWeylData 3 (by omega)) (v p₂ q₂) θ)),
    ← hcard, compact_weylAlt_orthogonality (suNCompactWeylData 3 (by omega)) (hdom p₁ q₁) (hdom p₂ q₂)]; simp [hiff]

/-! ### 5. Sanity Checks and Master Summary Theorem -/

/-- Sanity checks on concrete `SU(3)` irreps: trivial `1 = V(0,0)`, fundamental `3 = V(1,0)`,
and adjoint `8 = V(1,1)` (with `PSU(3)` descent separating adjoint from fundamental). -/
theorem su3GroupHarmonicRep_sanity :
    groupChar (su3GroupHarmonicRep 0 0) 1 = 1 ∧ groupChar (su3GroupHarmonicRep 1 0) 1 = 3 ∧
    groupChar (su3GroupHarmonicRep 1 1) 1 = 8 ∧ su3GroupHarmonicRep 1 1 su3CenterOmega = LinearMap.id ∧
    su3GroupHarmonicRep 1 0 su3CenterOmega ≠ LinearMap.id :=
  ⟨by rw [su3GroupHarmonicRep_char_one]; norm_num, by rw [su3GroupHarmonicRep_char_one]; norm_num,
   by rw [su3GroupHarmonicRep_char_one]; norm_num, (su3GroupHarmonicRep_center_eq_id_iff 1 1).mpr (by norm_num),
   fun h => by have := (su3GroupHarmonicRep_center_eq_id_iff 1 0).mp h; norm_num at this⟩

/-- Master summary of compact `SU(3)` representations on `SL3Harmonic p q` for all `(p, q) ∈ ℕ²`,
exact `ℤ₃` center triality, Weyl character formula on `T²`, and 2D Weyl-measure orthogonality. -/
theorem compact_su3_characters_master :
    (∀ (θ₁ θ₂ φ₁ φ₂ : ℝ), su3Torus (θ₁ + φ₁) (θ₂ + φ₂) = su3Torus θ₁ θ₂ * su3Torus φ₁ φ₂) ∧
    (∀ (p q : ℕ), groupChar (su3GroupHarmonicRep p q) 1 = ((p : ℂ) + 1) * ((q : ℂ) + 1) * ((p : ℂ) + (q : ℂ) + 2) / 2) ∧
    (∀ (p q : ℕ), su3GroupHarmonicRep p q su3CenterOmega = (su3Omega ^ ((p : ℤ) - (q : ℤ))) • LinearMap.id) ∧
    (∀ (p q : ℕ), su3GroupHarmonicRep p q su3CenterOmega = LinearMap.id ↔ (3 : ℤ) ∣ ((p : ℤ) - (q : ℤ))) ∧
    (∀ (p q : ℕ) (θ₁ θ₂ : ℝ), su3WeylDenom θ₁ θ₂ * groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) = su3WeylAlt p q θ₁ θ₂) ∧
    (∀ (p₁ q₁ p₂ q₂ : ℕ), ((1 : ℂ) / (6 * (2 * Real.pi : ℂ) ^ 2)) *
        ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
          groupChar (su3GroupHarmonicRep p₁ q₁) (su3Torus θ₁ θ₂) * star (groupChar (su3GroupHarmonicRep p₂ q₂) (su3Torus θ₁ θ₂)) *
          ((‖su3WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = if p₁ = p₂ ∧ q₁ = q₂ then 1 else 0) :=
  ⟨su3Torus_add, su3GroupHarmonicRep_char_one, su3GroupHarmonicRep_center,
    su3GroupHarmonicRep_center_eq_id_iff, su3_compact_weyl_character_formula, su3_weyl_character_orthogonality⟩

end
end EverythingIsALie.CompactLie