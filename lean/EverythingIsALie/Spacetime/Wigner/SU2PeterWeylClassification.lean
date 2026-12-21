/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.L2Irreducibility
import EverythingIsALie.Spacetime.Wigner.MackeyImprimitivity
import EverythingIsALie.Spacetime.Wigner.MackeyIwasawaMeasure

/-!
# Peter–Weyl Classification of Irreducible Unitary `SU(2)` Representations

1. **Spin-`j/2` Characters (`su2Char`) & Clebsch–Gordan Recurrence:** Defines the character
   `su2Char j g := Tr(su2SpinHilbRep j g)` on `SU2`, proves conjugation and inversion invariance,
   reality, and the exact recurrence `χ₁ · χ_{k+1} = χ_{k+2} + χ_k`, expanding the approximate
   identity bump `((1 + Re g₀₀) / 2)^n` as an exact finite linear combination of `{χ_0, ..., χ_n}`.
2. **Nonvanishing Isotypic Projection (`su2_exists_isotypicOp_ne_zero`):** For any strongly
   continuous unitary `SU(2)` representation `σ₀` on a nontrivial (possibly infinite-dimensional)
   complex Hilbert space `K`, proves `∃ j : ℕ, su2IsotypicOp σ₀ hσ₀ j ≠ 0`.
3. **Complete Irreducible Classification (`su2_irred_unitary_classification`):** Decomposes the
   nonvanishing isotypic operator into Haar-averaged intertwiners `SpinHilb j →L[ℂ] K`, applies
   `su2SpinHilbRep_schur` and topological irreducibility to prove automatic finite-dimensionality
   `FiniteDimensional ℂ K` and existence of a unique `j : ℕ` with a unitary equivalence
   `K ≃ₗᵢ[ℂ] SpinHilb j` intertwining `σ₀` with `su2SpinHilbRep j`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace MackeyPolar
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar
noncomputable section

/-! ### Section 1: `SU(2)` Spin Characters & Clebsch–Gordan Expansion -/

/-- Complex group character `χ_j(g) = Tr(su2SpinHilbRep j g)` of the `(j+1)`-dimensional spin-`j/2`
representation on `SU2`. -/
def su2Char (j : ℕ) (g : SU2) : ℂ :=
  LinearMap.trace ℂ (SpinHilb j) (su2SpinHilbRep j g).toLinearMap

private def su2Diag (u : Circle) : SU2 :=
  ⟨⟨!![(u : ℂ), 0; 0, star (u : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, Complex.star_def]
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num⟩,
   by
    have hmul : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hmul, mul_comm (starRingEnd ℂ (u : ℂ))]⟩

private lemma su2_entries_aux (g : SU2) :
    g.1.1 1 1 = star (g.1.1 0 0) ∧ g.1.1 1 0 = -star (g.1.1 0 1) ∧ ‖g.1.1 0 0‖ ^ 2 + ‖g.1.1 0 1‖ ^ 2 = 1 := by
  have hms (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have h00 : g.1.1 0 0 * star (g.1.1 0 0) + g.1.1 0 1 * star (g.1.1 0 1) = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using congr_fun (congr_fun g.2 0) 0
  have hnorm : ‖g.1.1 0 0‖ ^ 2 + ‖g.1.1 0 1‖ ^ 2 = 1 := by rw [hms, hms, ← Complex.ofReal_add] at h00; exact Complex.ofReal_injective (by simpa using h00)
  have hinv : g.1.1ᴴ = Matrix.adjugate g.1.1 := by
    calc g.1.1ᴴ = (Matrix.adjugate g.1.1 * g.1.1) * g.1.1ᴴ := by rw [Matrix.adjugate_mul, g.1.2, one_smul, Matrix.one_mul]
      _ = Matrix.adjugate g.1.1 * (g.1.1 * g.1.1ᴴ) := Matrix.mul_assoc _ _ _
      _ = Matrix.adjugate g.1.1 := by rw [g.2, Matrix.mul_one]
  refine ⟨by simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using (congr_fun (congr_fun hinv 0) 0).symm, ?_, hnorm⟩
  have h1 := congr_fun (congr_fun hinv 0) 1
  simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  simpa [Complex.star_def] using congr_arg (starRingEnd ℂ) h1

private lemma su2_exists_conj_diag (g : SU2) : ∃ (Q : SU2) (u : Circle), g = Q * su2Diag u * Q⁻¹ := by
  obtain ⟨h11, h10, hnorm⟩ := su2_entries_aux g; set a := g.1.1 0 0; set b := g.1.1 0 1
  have hms (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  by_cases hb : b = 0
  · have ha1 : ‖a‖ = 1 := by rw [hb, norm_zero, zero_pow two_ne_zero, add_zero] at hnorm; nlinarith [norm_nonneg a]
    exact ⟨1, ⟨a, mem_sphere_zero_iff_norm.mpr ha1⟩, Subtype.ext (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [su2Diag, a, b, hb, h11, h10]))⟩
  · have hre_le : a.re ^ 2 ≤ 1 := by
      have ha_sq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [sq_nonneg a.im, sq_nonneg ‖b‖]
    let s : ℝ := Real.sqrt (1 - a.re ^ 2); let lam : ℂ := ⟨a.re, s⟩
    have hlam_norm : ‖lam‖ = 1 := by
      have hsq : ‖lam‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [lam, s]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hre_le)]
      nlinarith [norm_nonneg lam]
    have hlam_eq : lam ^ 2 - (a + star a) * lam + 1 = 0 := by
      rw [show a + star a = ((2 * a.re : ℝ) : ℂ) from Complex.ext (by simp; ring) (by simp)]; apply Complex.ext
      · simp only [lam, pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, zero_mul, sub_zero, Complex.zero_re]
        dsimp [s]; rw [show Real.sqrt (1 - a.re ^ 2) * Real.sqrt (1 - a.re ^ 2) = 1 - a.re ^ 2 from Real.mul_self_sqrt (sub_nonneg.mpr hre_le)]; ring
      · simp [lam, pow_two, Complex.mul_im]; ring
    let w0 : ℂ := -b; let w1 : ℂ := a - lam
    have hw_pos : 0 < ‖w0‖ ^ 2 + ‖w1‖ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr (neg_ne_zero.mpr hb))) (sq_nonneg _)
    let n : ℝ := Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2); have hn_pos : 0 < n := Real.sqrt_pos.mpr hw_pos
    let v0 : ℂ := w0 / (n : ℂ); let v1 : ℂ := w1 / (n : ℂ)
    have hv_norm : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = 1 := by
      simp only [v0, v1, norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, div_pow, ← add_div]
      rw [show n ^ 2 = ‖w0‖ ^ 2 + ‖w1‖ ^ 2 from Real.sq_sqrt hw_pos.le, div_self hw_pos.ne']
    have hv_one : v0 * star v0 + v1 * star v1 = 1 := by rw [hms, hms, ← Complex.ofReal_add, hv_norm, Complex.ofReal_one]
    have hv_one_conj : v0 * starRingEnd ℂ v0 + v1 * starRingEnd ℂ v1 = 1 := by simpa [Complex.star_def] using hv_one
    let Q : SU2 := ⟨⟨!![v0, -star v1; v1, star v0], by rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; linear_combination hv_one⟩,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> first | linear_combination hv_one_conj | ring⟩
    let u : Circle := ⟨lam, mem_sphere_zero_iff_norm.mpr hlam_norm⟩
    have hconj : g * Q = Q * su2Diag u := by
      have heig0 : a * v0 + b * v1 = lam * v0 := by simp only [v0, v1, w0, w1]; field_simp [Complex.ofReal_ne_zero.mpr hn_pos.ne']; ring
      have heig1 : (-star b) * v0 + star a * v1 = lam * v1 := by
        have hab : b * star b + a * star a = 1 := by rw [hms, hms, ← Complex.ofReal_add, add_comm, hnorm, Complex.ofReal_one]
        simp only [v0, v1, w0, w1]; field_simp [Complex.ofReal_ne_zero.mpr hn_pos.ne']; linear_combination hab + hlam_eq
      have heig0' : a * (-star v1) + b * star v0 = star lam * (-star v1) := by
        have h := congr_arg (starRingEnd ℂ) heig1; simp only [map_add, map_mul, map_neg, ← Complex.star_def, star_star] at h; linear_combination -h
      have heig1' : (-star b) * (-star v1) + star a * star v0 = star lam * star v0 := by
        have h := congr_arg (starRingEnd ℂ) heig0; simp only [map_add, map_mul, ← Complex.star_def] at h; linear_combination h
      exact Subtype.ext (Subtype.ext (by
        change g.1.1 * Q.1.1 = Q.1.1 * (su2Diag u).1.1
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q, su2Diag, u, Matrix.mul_apply, Fin.sum_univ_two]
        · simpa [a, b] using heig0.trans (mul_comm lam v0)
        · simpa [a, b, Complex.star_def] using heig0'.trans (mul_comm (star lam) (-star v1))
        · simpa [a, b, h10, h11, Complex.star_def] using heig1.trans (mul_comm lam v1)
        · simpa [a, b, h10, h11, Complex.star_def] using heig1'.trans (mul_comm (star lam) (star v0))))
    exact ⟨Q, u, by calc g = (g * Q) * Q⁻¹ := by group
      _ = Q * su2Diag u * Q⁻¹ := by rw [hconj]⟩

lemma su2Char_conj (j : ℕ) (h g : SU2) : su2Char j (h * g * h⁻¹) = su2Char j g := by
  unfold su2Char
  have h1 : (su2SpinHilbRep j (h * g * h⁻¹)).toLinearMap =
      ((su2SpinHilbRep j h).toLinearMap.comp (su2SpinHilbRep j g).toLinearMap).comp (su2SpinHilbRep j h⁻¹).toLinearMap :=
    LinearMap.ext fun v => by simp [map_mul]
  rw [h1, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
  have h2 : (su2SpinHilbRep j h⁻¹).toLinearMap.comp (su2SpinHilbRep j h).toLinearMap = LinearMap.id :=
    LinearMap.ext fun v => congr_arg (fun L : SpinHilb j →ₗᵢ[ℂ] SpinHilb j => L v)
      (by rw [← map_mul, inv_mul_cancel, map_one] : su2SpinHilbRep j h⁻¹ * su2SpinHilbRep j h = 1)
  rw [h2, LinearMap.id_comp]

lemma su2Char_eq_trace_spinRep (j : ℕ) (g : SU2) : su2Char j g = LinearMap.trace ℂ (SpinRep j) (su2SpinRep j g) := by
  unfold su2Char; rw [← show (spinEquiv j).conj (su2SpinRep j g) = (su2SpinHilbRep j g).toLinearMap from rfl, LinearMap.trace_conj']

lemma su2Char_eq_sum_inner (j : ℕ) (g : SU2) :
    su2Char j g = ∑ k : Fin (j + 1), ⟪EuclideanSpace.single k (1 : ℂ), su2SpinHilbRep j g (EuclideanSpace.single k (1 : ℂ))⟫_ℂ := by
  unfold su2Char; let b := EuclideanSpace.basisFun (Fin (j + 1)) ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hbk : b k = EuclideanSpace.single k (1 : ℂ) := by ext i; simp [b, EuclideanSpace.basisFun_apply]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearIsometry.coe_toLinearMap]
  rw [OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply, OrthonormalBasis.coe_toBasis, hbk]

lemma continuous_su2Char (j : ℕ) : Continuous (su2Char j) := by
  rw [show su2Char j = fun g => ∑ k : Fin (j + 1),
      ⟪EuclideanSpace.single k (1 : ℂ), su2SpinHilbRep j g (EuclideanSpace.single k (1 : ℂ))⟫_ℂ from funext (su2Char_eq_sum_inner j)]
  exact continuous_finsetSum _ fun k _ => Continuous.inner continuous_const (continuous_su2SpinHilbRep j _)

lemma norm_su2Char_le (j : ℕ) (g : SU2) : ‖su2Char j g‖ ≤ (j + 1 : ℝ) := by
  rw [su2Char_eq_sum_inner]; refine (norm_sum_le _ _).trans ?_
  have hterm (k : Fin (j + 1)) : ‖⟪EuclideanSpace.single k (1 : ℂ), su2SpinHilbRep j g (EuclideanSpace.single k (1 : ℂ))⟫_ℂ‖ ≤ 1 := by
    have he : ‖(EuclideanSpace.single k (1 : ℂ) : SpinHilb j)‖ = 1 := by simp
    exact (norm_inner_le_norm _ _).trans (by rw [(su2SpinHilbRep j g).norm_map, he, mul_one])
  exact (Finset.sum_le_sum fun k _ => hterm k).trans (by simp)

private lemma su2SpinRep_diag_single (j : ℕ) (u : Circle) (k : Fin (j + 1)) :
    su2SpinRep j (su2Diag u) (Pi.single k (1 : ℂ)) = ((u : ℂ) ^ (j - k.1) * (star (u : ℂ)) ^ k.1) • Pi.single k (1 : ℂ) := by
  apply Function.LeftInverse.injective (f := spinPoly j) (g := extractSpin j) (fun c => funext fun m => by
    simp only [extractSpin, spinPoly, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m (fun r _ hrm => by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg, mul_zero]
      intro h; have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp only [Finsupp.add_apply, Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_add] at h1
      exact hrm (Fin.ext h1)) (by simp)]
    rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one])
  have hact : spinPoly j (su2SpinRep j (su2Diag u) (Pi.single k (1 : ℂ))) =
      MvPolynomial.aeval ![MvPolynomial.C ((su2Diag u).1.1 0 0) * MvPolynomial.X 0 + MvPolynomial.C ((su2Diag u).1.1 1 0) * MvPolynomial.X 1,
        MvPolynomial.C ((su2Diag u).1.1 0 1) * MvPolynomial.X 0 + MvPolynomial.C ((su2Diag u).1.1 1 1) * MvPolynomial.X 1]
        (spinPoly j (Pi.single k (1 : ℂ))) := spinPoly_spinAction j (su2Diag u).1.1 (Pi.single k (1 : ℂ))
  rw [hact]; unfold spinPoly
  rw [Finset.sum_eq_single k (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (by simp),
    Finset.sum_eq_single k (fun r _ hr => by simp [Pi.single_eq_of_ne hr]) (by simp)]
  simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one, map_one, one_mul, map_mul,
    map_pow, MvPolynomial.aeval_X, su2Diag, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, map_zero, zero_mul, add_zero, zero_add]
  rw [mul_pow, mul_pow, ← map_pow, ← map_pow]; ring

private lemma su2Char_diag (j : ℕ) (u : Circle) :
    su2Char j (su2Diag u) = ∑ k : Fin (j + 1), (u : ℂ) ^ (j - k.1) * (star (u : ℂ)) ^ k.1 := by
  rw [su2Char_eq_trace_spinRep, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (j + 1))), Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    su2SpinRep_diag_single, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]

lemma su2Char_inv (j : ℕ) (g : SU2) : su2Char j g⁻¹ = su2Char j g := by
  obtain ⟨Q, u, rfl⟩ := su2_exists_conj_diag g
  rw [show (Q * su2Diag u * Q⁻¹)⁻¹ = Q * (su2Diag u)⁻¹ * Q⁻¹ by group, su2Char_conj, su2Char_conj]
  let J : SU2 := ⟨⟨!![0, (1 : ℂ); -1, 0], by rw [Matrix.det_fin_two]; simp⟩, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]⟩
  have hJ : J * su2Diag u * J⁻¹ = (su2Diag u)⁻¹ := by
    have hmul : J * su2Diag u = (su2Diag u)⁻¹ * J := Subtype.ext (Subtype.ext (by
      have huinv : ((su2Diag u)⁻¹).1.1 = (su2Diag u).1.1ᴴ := by
        have h1 : ((su2Diag u)⁻¹).1.1 * (su2Diag u).1.1 = 1 := congr_arg (fun A : SL2C => A.1) (inv_mul_cancel (su2Diag u).1)
        calc ((su2Diag u)⁻¹).1.1 = ((su2Diag u)⁻¹).1.1 * ((su2Diag u).1.1 * (su2Diag u).1.1ᴴ) := by rw [(su2Diag u).2, Matrix.mul_one]
          _ = (((su2Diag u)⁻¹).1.1 * (su2Diag u).1.1) * (su2Diag u).1.1ᴴ := (Matrix.mul_assoc _ _ _).symm
          _ = (su2Diag u).1.1ᴴ := by rw [h1, Matrix.one_mul]
      change J.1.1 * (su2Diag u).1.1 = ((su2Diag u)⁻¹).1.1 * J.1.1; rw [huinv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, su2Diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]))
    calc J * su2Diag u * J⁻¹ = ((su2Diag u)⁻¹ * J) * J⁻¹ := by rw [hmul]
      _ = (su2Diag u)⁻¹ := by group
  rw [← hJ, su2Char_conj]

lemma su2Char_star (j : ℕ) (g : SU2) : star (su2Char j g) = su2Char j g := by
  obtain ⟨Q, u, rfl⟩ := su2_exists_conj_diag g
  rw [su2Char_conj, su2Char_diag, star_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  have h1 : j - (Fin.rev k).1 = k.1 := by simp [Fin.val_rev]; omega
  have h2 : (Fin.rev k).1 = j - k.1 := by simp [Fin.val_rev]
  rw [Fin.revPerm_apply, star_mul', star_pow, star_pow, star_star, h1, h2, mul_comm]

lemma su2Char_zero (g : SU2) : su2Char 0 g = 1 := by
  obtain ⟨Q, u, rfl⟩ := su2_exists_conj_diag g; rw [su2Char_conj, su2Char_diag]; simp

lemma su2Char_one (g : SU2) : su2Char 1 g = ((2 * (g.1.1 0 0).re : ℝ) : ℂ) := by
  have htr : su2Char 1 g = g.1.1.trace := by
    obtain ⟨Q, u, rfl⟩ := su2_exists_conj_diag g; rw [su2Char_conj, su2Char_diag, Fin.sum_univ_two]
    have htr_conj : (Q * su2Diag u * Q⁻¹).1.1.trace = (su2Diag u).1.1.trace := by
      change (Q.1.1 * (su2Diag u).1.1 * (Q⁻¹).1.1).trace = _
      rw [Matrix.trace_mul_cycle, show (Q⁻¹).1.1 * Q.1.1 = 1 from congr_arg (fun A : SL2C => A.1) (inv_mul_cancel Q.1), Matrix.one_mul]
    rw [htr_conj]; simp [su2Diag, Matrix.trace, Fin.sum_univ_two]
  rw [htr, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, (su2_entries_aux g).1,
    Complex.star_def, Complex.add_conj]

lemma su2Char_one_mul_succ (k : ℕ) (g : SU2) :
    su2Char 1 g * su2Char (k + 1) g = su2Char (k + 2) g + su2Char k g := by
  obtain ⟨Q, u, rfl⟩ := su2_exists_conj_diag g
  rw [su2Char_conj, su2Char_conj, su2Char_conj, su2Char_conj,
    su2Char_diag 1, su2Char_diag (k + 1), su2Char_diag (k + 2), su2Char_diag k]
  set z : ℂ := (u : ℂ); set zb : ℂ := star (u : ℂ)
  have hzz : z * zb = 1 := by
    change (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1
    rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  rw [show ∑ r : Fin 2, z ^ (1 - r.1) * zb ^ r.1 = z + zb by simp [Fin.sum_univ_two],
    add_mul, Finset.mul_sum, Finset.mul_sum,
    Fin.sum_univ_castSucc (f := fun r : Fin (k + 3) => z ^ (k + 2 - r.1) * zb ^ r.1),
    Fin.sum_univ_castSucc (f := fun r : Fin (k + 2) => zb * (z ^ (k + 1 - r.1) * zb ^ r.1))]
  have hA : ∑ r : Fin (k + 2), z * (z ^ (k + 1 - r.1) * zb ^ r.1) = ∑ r : Fin (k + 2), z ^ (k + 2 - r.1) * zb ^ r.1 :=
    Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, ← pow_succ', show k + 1 - r.1 + 1 = k + 2 - r.1 by omega]
  have hB : zb * (z ^ (k + 1 - (k + 1)) * zb ^ (k + 1)) = z ^ (k + 2 - (k + 2)) * zb ^ (k + 2) := by simp [pow_succ']
  have hC : ∑ r : Fin (k + 1), zb * (z ^ (k + 1 - r.1) * zb ^ r.1) = ∑ r : Fin (k + 1), z ^ (k - r.1) * zb ^ r.1 :=
    Finset.sum_congr rfl fun r _ => by
      rw [show z ^ (k + 1 - r.1) = z * z ^ (k - r.1) by rw [← pow_succ', show k - r.1 + 1 = k + 1 - r.1 by omega]]
      calc zb * (z * z ^ (k - r.1) * zb ^ r.1) = (z * zb) * (z ^ (k - r.1) * zb ^ r.1) := by ring
        _ = z ^ (k - r.1) * zb ^ r.1 := by rw [hzz, one_mul]
  simp only [Fin.val_castSucc, Fin.val_last] at hB ⊢; rw [hA, hB, hC]; ring

private lemma su2_bump_in_char_span (n : ℕ) :
    ∃ c : Fin (n + 1) → ℂ, ∀ g : SU2, ((((1 + (g.1.1 0 0).re) / 2) ^ n : ℝ) : ℂ) = ∑ j : Fin (n + 1), c j * su2Char j.1 g := by
  induction n with
  | zero => exact ⟨fun _ => 1, fun g => by simp [su2Char_zero]⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    have hbase (g : SU2) : (((1 + (g.1.1 0 0).re) / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) + (1 / 4 : ℂ) * su2Char 1 g := by rw [su2Char_one]; push_cast; ring
    have hmul_char (j : Fin (m + 1)) : ∃ d : Fin (m + 2) → ℂ, ∀ g : SU2, su2Char 1 g * su2Char j.1 g = ∑ r : Fin (m + 2), d r * su2Char r.1 g := by
      cases hj : j.1 with
      | zero =>
        let i1 : Fin (m + 2) := ⟨1, by omega⟩
        exact ⟨Pi.single i1 1, fun g => by rw [su2Char_zero, mul_one, Finset.sum_eq_single i1 (fun r _ hr => by rw [Pi.single_eq_of_ne hr, zero_mul]) (by simp)]; simp [i1]⟩
      | succ k =>
        let i2 : Fin (m + 2) := ⟨k + 2, by omega⟩; let i0 : Fin (m + 2) := ⟨k, by omega⟩
        refine ⟨Pi.single i2 1 + Pi.single i0 1, fun g => ?_⟩
        rw [su2Char_one_mul_succ]; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single i2 (fun r _ hr => by rw [Pi.single_eq_of_ne hr, zero_mul]) (by simp),
          Finset.sum_eq_single i0 (fun r _ hr => by rw [Pi.single_eq_of_ne hr, zero_mul]) (by simp)]; simp [i2, i0]
    choose d hd using hmul_char
    refine ⟨fun r => (if hr : r.1 < m + 1 then (1 / 2 : ℂ) * c ⟨r.1, hr⟩ else 0) + (1 / 4 : ℂ) * ∑ j : Fin (m + 1), c j * d j r, fun g => ?_⟩
    rw [pow_succ', Complex.ofReal_mul, hbase g, hc g, add_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ r : Fin (m + 2), (if hr : r.1 < m + 1 then (1 / 2 : ℂ) * c ⟨r.1, hr⟩ else 0) * su2Char r.1 g = ∑ j : Fin (m + 1), (1 / 2 : ℂ) * (c j * su2Char j.1 g) := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j : Fin (m + 1), (1 / 4 : ℂ) * su2Char 1 g * (c j * su2Char j.1 g) = ∑ r : Fin (m + 2), ((1 / 4 : ℂ) * ∑ j : Fin (m + 1), c j * d j r) * su2Char r.1 g := by
      calc ∑ j : Fin (m + 1), (1 / 4 : ℂ) * su2Char 1 g * (c j * su2Char j.1 g)
          = (1 / 4 : ℂ) * ∑ j : Fin (m + 1), c j * (su2Char 1 g * su2Char j.1 g) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = (1 / 4 : ℂ) * ∑ j : Fin (m + 1), ∑ r : Fin (m + 2), c j * (d j r * su2Char r.1 g) := by congr 1; exact Finset.sum_congr rfl fun j _ => by rw [hd j g, Finset.mul_sum]
        _ = ∑ r : Fin (m + 2), ((1 / 4 : ℂ) * ∑ j : Fin (m + 1), c j * d j r) * su2Char r.1 g := by
              rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [add_mul, Finset.sum_add_distrib, h1, ← h2]

/-! ### Section 2: Isotypic Projection & Approximate-Identity Nonvanishing -/

section Isotypic
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma integrable_continuous_su2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SU2 → E} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Bounded isotypic projection `Π_j v = (j + 1) ∫ star(χ_j(g)) · σ₀(g) v dg` on `K`. -/
def su2IsotypicOp (σ₀ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ₀ : ∀ v : K, Continuous fun g : SU2 => σ₀ g v) (j : ℕ) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun v => ((j + 1 : ℕ) : ℂ) • ∫ g : SU2, star (su2Char j g) • σ₀ g v ∂su2Haar
      map_add' := fun v₁ v₂ => by
        simp_rw [map_add, smul_add]
        rw [integral_add (integrable_continuous_su2 (f := fun g : SU2 => star (su2Char j g) • σ₀ g v₁) ((continuous_star.comp (continuous_su2Char j)).smul (hσ₀ v₁)))
          (integrable_continuous_su2 (f := fun g : SU2 => star (su2Char j g) • σ₀ g v₂) ((continuous_star.comp (continuous_su2Char j)).smul (hσ₀ v₂))), smul_add]
      map_smul' := fun c v => by simp_rw [map_smul, smul_comm (star (su2Char j _)) c]; rw [integral_smul, RingHom.id_apply, smul_comm] }
    (((j + 1 : ℕ) : ℝ) ^ 2) fun v => by
      change ‖((j + 1 : ℕ) : ℂ) • ∫ g : SU2, star (su2Char j g) • σ₀ g v ∂su2Haar‖ ≤ _; rw [norm_smul, Complex.norm_natCast]
      have hint : ‖∫ g : SU2, star (su2Char j g) • σ₀ g v ∂su2Haar‖ ≤ ((j + 1 : ℕ) : ℝ) * ‖v‖ := by
        calc ‖∫ g : SU2, star (su2Char j g) • σ₀ g v ∂su2Haar‖ ≤ ∫ g : SU2, ‖star (su2Char j g) • σ₀ g v‖ ∂su2Haar := norm_integral_le_integral_norm _
          _ ≤ ∫ _g : SU2, ((j + 1 : ℕ) : ℝ) * ‖v‖ ∂su2Haar := integral_mono (integrable_continuous_su2 (((continuous_star.comp (continuous_su2Char j)).smul (hσ₀ v)).norm))
                (integrable_const _) fun g => by rw [norm_smul, norm_star, (σ₀ g).norm_map]; exact mul_le_mul_of_nonneg_right (by simpa using norm_su2Char_le j g) (norm_nonneg v)
          _ = ((j + 1 : ℕ) : ℝ) * ‖v‖ := by simp
      nlinarith [norm_nonneg v]

/-- **Approximate-Identity Nonvanishing:** For any strongly continuous unitary `SU(2)`
representation `σ₀` on a nontrivial complex Hilbert space `K`, some spin-`j/2` isotypic projection
`su2IsotypicOp σ₀ hσ₀ j` is nonzero. -/
theorem su2_exists_isotypicOp_ne_zero [Nontrivial K]
    (σ₀ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ₀ : ∀ v : K, Continuous fun g : SU2 => σ₀ g v) :
    ∃ j : ℕ, su2IsotypicOp σ₀ hσ₀ j ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : K); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let φ : SU2 → ℝ := fun g => (1 + (g.1.1 0 0).re) / 2
  have hφ_cont : Continuous φ :=
    (continuous_const.add (Complex.continuous_re.comp ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp
      ((continuous_subtype_val : Continuous fun A : SL2C => A.1).comp (continuous_subtype_val : Continuous fun g : SU2 => g.1)))))).div_const 2
  have hφ_bounds (g : SU2) : 0 ≤ φ g ∧ φ g ≤ 1 := by
    have hnorm := (su2_entries_aux g).2.2
    have hsq : (g.1.1 0 0).re ^ 2 ≤ 1 := by
      have h1 : (g.1.1 0 0).re ^ 2 + (g.1.1 0 0).im ^ 2 = ‖g.1.1 0 0‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [sq_nonneg (g.1.1 0 0).im, sq_nonneg ‖g.1.1 0 1‖]
    dsimp [φ]; constructor <;> nlinarith
  have hφ_eq_one (g : SU2) : φ g = 1 ↔ g = 1 := by
    refine ⟨fun h1 => ?_, fun h => by subst h; simp [φ]⟩
    have hre : (g.1.1 0 0).re = 1 := by dsimp [φ] at h1; linarith
    obtain ⟨h11, h10, hnorm⟩ := su2_entries_aux g
    have hsq : (g.1.1 0 0).re ^ 2 + (g.1.1 0 0).im ^ 2 = ‖g.1.1 0 0‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him : (g.1.1 0 0).im = 0 := by nlinarith [sq_nonneg ‖g.1.1 0 1‖]
    have hb0 : g.1.1 0 1 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (g.1.1 0 1)])
    have ha1 : g.1.1 0 0 = 1 := Complex.ext hre him
    exact Subtype.ext (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha1, hb0, h11, h10]))
  let U : Set SU2 := {g | ‖σ₀ g v - v‖ < ‖v‖ / 2}
  have hU_open : IsOpen U := isOpen_lt ((hσ₀ v).sub continuous_const).norm continuous_const
  have h1U : (1 : SU2) ∈ U := by change ‖σ₀ 1 v - v‖ < ‖v‖ / 2; rw [map_one]; simp [hv_pos]
  have hex_n : ∃ n : ℕ, ∫ g : SU2, ((φ g ^ n : ℝ) : ℂ) • σ₀ g v ∂su2Haar ≠ 0 := by
    by_cases hUc : Uᶜ.Nonempty
    · obtain ⟨gmax, hgmax_mem, hgmax⟩ := hU_open.isClosed_compl.isCompact.exists_isMaxOn hUc hφ_cont.continuousOn
      let M : ℝ := φ gmax; have hM_nn : 0 ≤ M := (hφ_bounds gmax).1
      have hM_lt : M < 1 := lt_of_le_of_ne (hφ_bounds gmax).2 fun heq => hgmax_mem (((hφ_eq_one gmax).mp heq) ▸ h1U)
      let r : ℝ := (M + 1) / 2; have hr_pos : 0 < r := by dsimp [r]; linarith
      have hMr : M / r < 1 := (div_lt_one hr_pos).mpr (by dsimp [r]; linarith)
      let V : Set SU2 := {g | r < φ g}; have hV_open : IsOpen V := isOpen_lt continuous_const hφ_cont
      have h1V : (1 : SU2) ∈ V := by change r < φ 1; rw [(hφ_eq_one 1).mpr rfl]; dsimp [r]; linarith
      have hV_pos : 0 < su2Haar.real V := by rw [Measure.real]; exact ENNReal.toReal_pos (hV_open.measure_pos su2Haar ⟨1, h1V⟩).ne' (measure_ne_top su2Haar V)
      obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hM_nn hr_pos.le) hMr) (su2Haar.real V / 4) (by positivity)
      have hratio : (M / r) ^ n < su2Haar.real V / 4 := by
        have h1 := hn n le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (div_nonneg hM_nn hr_pos.le) n)] at h1
      refine ⟨n, fun hzero => ?_⟩; let I : ℝ := ∫ g : SU2, φ g ^ n ∂su2Haar
      have hI_ge : r ^ n * su2Haar.real V ≤ I := by
        have h1 : ∫ g in V, r ^ n ∂su2Haar ≤ ∫ g in V, φ g ^ n ∂su2Haar := setIntegral_mono_on (integrable_const (r ^ n)).integrableOn (integrable_continuous_su2 (hφ_cont.pow n)).integrableOn hV_open.measurableSet fun g hg => pow_le_pow_left₀ hr_pos.le (le_of_lt hg) n
        have h2 : ∫ g in V, φ g ^ n ∂su2Haar ≤ I := setIntegral_le_integral (s := V) (integrable_continuous_su2 (hφ_cont.pow n)) (ae_of_all _ fun g => pow_nonneg (hφ_bounds g).1 n)
        simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1.trans h2
      have hI_pos : 0 < I := lt_of_lt_of_le (mul_pos (pow_pos hr_pos n) hV_pos) hI_ge
      have hUc_le : ∫ g in Uᶜ, φ g ^ n ∂su2Haar ≤ M ^ n := by
        have h1 := setIntegral_mono_on (integrable_continuous_su2 (hφ_cont.pow n)).integrableOn (integrable_const (M ^ n)).integrableOn hU_open.isClosed_compl.measurableSet fun g hg => pow_le_pow_left₀ (hφ_bounds g).1 (hgmax hg) n
        have h2 : su2Haar.real Uᶜ ≤ 1 := by rw [Measure.real]; exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans (by simp)
        calc ∫ g in Uᶜ, φ g ^ n ∂su2Haar ≤ su2Haar.real Uᶜ * M ^ n := by simpa [setIntegral_const, smul_eq_mul] using h1
          _ ≤ 1 * M ^ n := mul_le_mul_of_nonneg_right h2 (pow_nonneg hM_nn n)
          _ = M ^ n := one_mul _
      have hdiff_eq : -((I : ℂ) • v) = ∫ g : SU2, ((φ g ^ n : ℝ) : ℂ) • (σ₀ g v - v) ∂su2Haar := by
        have h1 : ∫ g : SU2, ((φ g ^ n : ℝ) : ℂ) • (σ₀ g v - v) ∂su2Haar = (∫ g : SU2, ((φ g ^ n : ℝ) : ℂ) • σ₀ g v ∂su2Haar) - ∫ g : SU2, ((φ g ^ n : ℝ) : ℂ) • v ∂su2Haar := by
          simp_rw [smul_sub]; exact integral_sub (integrable_continuous_su2 (f := fun g => ((φ g ^ n : ℝ) : ℂ) • σ₀ g v) ((Complex.continuous_ofReal.comp (hφ_cont.pow n)).smul (hσ₀ v)))
            (integrable_continuous_su2 (f := fun g => ((φ g ^ n : ℝ) : ℂ) • v) ((Complex.continuous_ofReal.comp (hφ_cont.pow n)).smul continuous_const))
        rw [h1, hzero, zero_sub, integral_smul_const, show ∫ g : SU2, ((φ g ^ n : ℝ) : ℂ) ∂su2Haar = (I : ℂ) from integral_ofReal]
      have hnorm_le : I * ‖v‖ ≤ ∫ g : SU2, φ g ^ n * ‖σ₀ g v - v‖ ∂su2Haar := by
        rw [show I * ‖v‖ = ‖-((I : ℂ) • v)‖ by rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hI_pos.le], hdiff_eq]
        refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun g => ?_)))
        dsimp only; rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hφ_bounds g).1 n)]
      have hsplit : ∫ g : SU2, φ g ^ n * ‖σ₀ g v - v‖ ∂su2Haar = (∫ g in U, φ g ^ n * ‖σ₀ g v - v‖ ∂su2Haar) + ∫ g in Uᶜ, φ g ^ n * ‖σ₀ g v - v‖ ∂su2Haar :=
        (integral_add_compl hU_open.measurableSet (integrable_continuous_su2 ((hφ_cont.pow n).mul ((hσ₀ v).sub continuous_const).norm))).symm
      have hU_bound : ∫ g in U, φ g ^ n * ‖σ₀ g v - v‖ ∂su2Haar ≤ (‖v‖ / 2) * I := by
        have h1 : ∫ g in U, φ g ^ n * ‖σ₀ g v - v‖ ∂su2Haar ≤ ∫ g in U, φ g ^ n * (‖v‖ / 2) ∂su2Haar :=
          setIntegral_mono_on (integrable_continuous_su2 ((hφ_cont.pow n).mul ((hσ₀ v).sub continuous_const).norm)).integrableOn (integrable_continuous_su2 ((hφ_cont.pow n).mul continuous_const)).integrableOn hU_open.measurableSet fun g hg => mul_le_mul_of_nonneg_left (le_of_lt hg) (pow_nonneg (hφ_bounds g).1 n)
        have h2 : ∫ g in U, φ g ^ n ∂su2Haar ≤ I := setIntegral_le_integral (s := U) (integrable_continuous_su2 (hφ_cont.pow n)) (ae_of_all _ fun g => pow_nonneg (hφ_bounds g).1 n)
        rw [integral_mul_const] at h1; nlinarith [h1, h2]
      have hUc_bound : ∫ g in Uᶜ, φ g ^ n * ‖σ₀ g v - v‖ ∂su2Haar ≤ (2 * ‖v‖) * M ^ n := by
        have h1 : ∫ g in Uᶜ, φ g ^ n * ‖σ₀ g v - v‖ ∂su2Haar ≤ ∫ g in Uᶜ, φ g ^ n * (2 * ‖v‖) ∂su2Haar :=
          setIntegral_mono_on (integrable_continuous_su2 ((hφ_cont.pow n).mul ((hσ₀ v).sub continuous_const).norm)).integrableOn (integrable_continuous_su2 ((hφ_cont.pow n).mul continuous_const)).integrableOn hU_open.isClosed_compl.measurableSet
            fun g _ => mul_le_mul_of_nonneg_left (by calc ‖σ₀ g v - v‖ ≤ ‖σ₀ g v‖ + ‖v‖ := norm_sub_le _ _
              _ = 2 * ‖v‖ := by rw [(σ₀ g).norm_map]; ring) (pow_nonneg (hφ_bounds g).1 n)
        rw [integral_mul_const] at h1; nlinarith [h1, hUc_le]
      have hMn_lt : M ^ n < I / 4 := by
        have hmul := (div_lt_iff₀ (pow_pos hr_pos n)).mp (by rwa [← div_pow] : M ^ n / r ^ n < su2Haar.real V / 4); linarith
      nlinarith [hnorm_le, hsplit, hU_bound, hUc_bound, hMn_lt]
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; refine ⟨0, fun hzero => ?_⟩
      have hdiff_eq : -v = ∫ g : SU2, (σ₀ g v - v) ∂su2Haar := by
        rw [integral_sub (integrable_continuous_su2 (hσ₀ v)) (integrable_const v),
          show ∫ g : SU2, σ₀ g v ∂su2Haar = 0 by simpa using hzero, zero_sub, integral_const]; simp [Measure.real]
      have hle : ‖v‖ ≤ ‖v‖ / 2 := by
        calc ‖v‖ = ‖-v‖ := (norm_neg v).symm
          _ = ‖∫ g : SU2, (σ₀ g v - v) ∂su2Haar‖ := by rw [hdiff_eq]
          _ ≤ ∫ g : SU2, ‖σ₀ g v - v‖ ∂su2Haar := norm_integral_le_integral_norm _
          _ ≤ ∫ _g : SU2, ‖v‖ / 2 ∂su2Haar := integral_mono (integrable_continuous_su2 ((hσ₀ v).sub continuous_const).norm)
              (integrable_const _) fun g => le_of_lt (show g ∈ U by rw [hUc]; trivial)
          _ = ‖v‖ / 2 := by simp [integral_const, Measure.real]
      linarith
  obtain ⟨n, hn_ne⟩ := hex_n; obtain ⟨c, hc⟩ := su2_bump_in_char_span n
  have hexp : ∫ g : SU2, ((φ g ^ n : ℝ) : ℂ) • σ₀ g v ∂su2Haar =
      ∑ j : Fin (n + 1), c j • ∫ g : SU2, star (su2Char j.1 g) • σ₀ g v ∂su2Haar := by
    simp_rw [show ∀ g : SU2, ((φ g ^ n : ℝ) : ℂ) = ∑ j : Fin (n + 1), c j * su2Char j.1 g from hc, Finset.sum_smul, mul_smul]
    rw [integral_finsetSum _ fun j _ => integrable_continuous_su2 (f := fun g => c j • su2Char j.1 g • σ₀ g v)
      (continuous_const.smul ((continuous_su2Char j.1).smul (hσ₀ v)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_smul]; congr 1; exact integral_congr_ae (ae_of_all _ fun g => by dsimp only; rw [su2Char_star])
  rw [hexp] at hn_ne; obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn_ne
  refine ⟨j.1, fun h0 => ?_⟩
  have hv0 : ((j.1 + 1 : ℕ) : ℂ) • ∫ g : SU2, star (su2Char j.1 g) • σ₀ g v ∂su2Haar = 0 := by
    change su2IsotypicOp σ₀ hσ₀ j.1 v = 0; rw [h0]; rfl
  exact hj_ne (by rw [(smul_eq_zero.mp hv0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j.1)), smul_zero])

/-! ### Section 3: Haar-Averaged Intertwiners & Irreducible `SU(2)` Classification -/

private def su2IntertwinerOp (σ₀ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ₀ : ∀ v : K, Continuous fun g : SU2 => σ₀ g v)
    (j : ℕ) (u : SpinHilb j) (v : K) : SpinHilb j →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun w => ∫ g : SU2, ⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ • σ₀ g v ∂su2Haar
      map_add' := fun w₁ w₂ => by
        simp_rw [map_add, inner_add_right, add_smul]
        exact integral_add (integrable_continuous_su2 (f := fun g => ⟪u, su2SpinHilbRep j g⁻¹ w₁⟫_ℂ • σ₀ g v) (((continuous_inner (𝕜 := ℂ)).comp (continuous_const.prodMk ((continuous_su2SpinHilbRep j w₁).comp continuous_inv))).smul (hσ₀ v)))
          (integrable_continuous_su2 (f := fun g => ⟪u, su2SpinHilbRep j g⁻¹ w₂⟫_ℂ • σ₀ g v) (((continuous_inner (𝕜 := ℂ)).comp (continuous_const.prodMk ((continuous_su2SpinHilbRep j w₂).comp continuous_inv))).smul (hσ₀ v)))
      map_smul' := fun c w => by simp_rw [map_smul, inner_smul_right, mul_smul]; rw [integral_smul, RingHom.id_apply] }
    (‖u‖ * ‖v‖) fun w => by
      change ‖∫ g : SU2, ⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ • σ₀ g v ∂su2Haar‖ ≤ _
      calc ‖∫ g : SU2, ⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ • σ₀ g v ∂su2Haar‖ ≤ ∫ g : SU2, ‖⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ • σ₀ g v‖ ∂su2Haar := norm_integral_le_integral_norm _
        _ ≤ ∫ _g : SU2, ‖u‖ * ‖v‖ * ‖w‖ ∂su2Haar := integral_mono (integrable_continuous_su2 ((((continuous_inner (𝕜 := ℂ)).comp (continuous_const.prodMk ((continuous_su2SpinHilbRep j w).comp continuous_inv))).smul (hσ₀ v)).norm))
              (integrable_const _) fun g => by
                rw [norm_smul, (σ₀ g).norm_map]
                have h1 : ‖⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ‖ ≤ ‖u‖ * ‖w‖ := by simpa [(su2SpinHilbRep j g⁻¹).norm_map] using norm_inner_le_norm u (su2SpinHilbRep j g⁻¹ w)
                nlinarith [norm_nonneg v]
        _ = ‖u‖ * ‖v‖ * ‖w‖ := by simp

private lemma su2IntertwinerOp_intertwines (σ₀ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ₀ : ∀ v : K, Continuous fun g : SU2 => σ₀ g v)
    (j : ℕ) (u : SpinHilb j) (v : K) : IntertwinesRep (su2SpinHilbRep j) σ₀ (su2IntertwinerOp σ₀ hσ₀ j u v) := fun h =>
  ContinuousLinearMap.ext fun w => by
    change ∫ g : SU2, ⟪u, su2SpinHilbRep j g⁻¹ (su2SpinHilbRep j h w)⟫_ℂ • σ₀ g v ∂su2Haar = σ₀ h (∫ g : SU2, ⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ • σ₀ g v ∂su2Haar)
    have hcomm := (σ₀ h).toContinuousLinearMap.integral_comp_comm (integrable_continuous_su2 (f := fun g => ⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ • σ₀ g v)
      (((continuous_inner (𝕜 := ℂ)).comp (continuous_const.prodMk ((continuous_su2SpinHilbRep j w).comp continuous_inv))).smul (hσ₀ v)))
    change ∫ g : SU2, σ₀ h (⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ • σ₀ g v) ∂su2Haar = σ₀ h (∫ g : SU2, ⟪u, su2SpinHilbRep j g⁻¹ w⟫_ℂ • σ₀ g v ∂su2Haar) at hcomm
    rw [← hcomm, ← integral_mul_left_eq_self (fun g : SU2 => ⟪u, su2SpinHilbRep j g⁻¹ (su2SpinHilbRep j h w)⟫_ℂ • σ₀ g v) h]
    refine integral_congr_ae (ae_of_all _ fun g => ?_); dsimp only
    have hmul1 : su2SpinHilbRep j (h * g)⁻¹ (su2SpinHilbRep j h w) = su2SpinHilbRep j g⁻¹ w :=
      congr_arg (fun L : SpinHilb j →ₗᵢ[ℂ] SpinHilb j => L w) (by rw [← map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one] : su2SpinHilbRep j (h * g)⁻¹ * su2SpinHilbRep j h = su2SpinHilbRep j g⁻¹)
    rw [hmul1, show σ₀ (h * g) v = σ₀ h (σ₀ g v) by rw [map_mul]; rfl, map_smul]

/-- **Peter–Weyl Classification of Irreducible Unitary `SU(2)` Representations:** Every topologically
irreducible strongly continuous unitary `SU(2)` representation `σ₀` on ANY complex Hilbert space `K`
(finite- or infinite-dimensional) is automatically finite-dimensional and unitarily equivalent to
`su2SpinHilbRep j` for a unique `j : ℕ`. -/
theorem su2_irred_unitary_classification
    (σ₀ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ₀ : ∀ v : K, Continuous fun g : SU2 => σ₀ g v)
    (hirr : IsUnitaryIrreducible σ₀) :
    FiniteDimensional ℂ K ∧
      ∃! j : ℕ, Nonempty { W₀ : K ≃ₗᵢ[ℂ] SpinHilb j // IsUnitaryEquiv σ₀ (su2SpinHilbRep j) W₀ } := by
  have : Nontrivial K := hirr.1
  obtain ⟨j, hj_ne⟩ := su2_exists_isotypicOp_ne_zero σ₀ hσ₀
  have ⟨v, hv_ne⟩ : ∃ v : K, su2IsotypicOp σ₀ hσ₀ j v ≠ 0 := by by_contra h; push Not at h; exact hj_ne (ContinuousLinearMap.ext h)
  have hsum : su2IsotypicOp σ₀ hσ₀ j v =
      ((j + 1 : ℕ) : ℂ) • ∑ k : Fin (j + 1),
        su2IntertwinerOp σ₀ hσ₀ j (EuclideanSpace.single k (1 : ℂ)) v (EuclideanSpace.single k (1 : ℂ)) := by
    change ((j + 1 : ℕ) : ℂ) • ∫ g : SU2, star (su2Char j g) • σ₀ g v ∂su2Haar =
      ((j + 1 : ℕ) : ℂ) • ∑ k : Fin (j + 1),
        ∫ g : SU2, ⟪EuclideanSpace.single k (1 : ℂ), su2SpinHilbRep j g⁻¹ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ • σ₀ g v ∂su2Haar
    congr 1
    rw [← integral_finsetSum _ fun k _ => integrable_continuous_su2
      (f := fun g => ⟪EuclideanSpace.single k (1 : ℂ), su2SpinHilbRep j g⁻¹ (EuclideanSpace.single k (1 : ℂ))⟫_ℂ • σ₀ g v)
      (((continuous_inner (𝕜 := ℂ)).comp (continuous_const.prodMk ((continuous_su2SpinHilbRep j _).comp continuous_inv))).smul (hσ₀ v))]
    refine integral_congr_ae (ae_of_all _ fun g => ?_); dsimp only
    rw [su2Char_star, ← su2Char_inv, su2Char_eq_sum_inner, Finset.sum_smul]
  rw [hsum] at hv_ne; obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hv_ne)
  let T : SpinHilb j →L[ℂ] K := su2IntertwinerOp σ₀ hσ₀ j (EuclideanSpace.single k (1 : ℂ)) v
  have hT_int := su2IntertwinerOp_intertwines σ₀ hσ₀ j (EuclideanSpace.single k (1 : ℂ)) v
  have hT_adj_int (h : SU2) : ContinuousLinearMap.adjoint T ∘L (σ₀ h).toContinuousLinearMap =
      (su2SpinHilbRep j h).toContinuousLinearMap ∘L ContinuousLinearMap.adjoint T := by
    refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
    change ⟪x, ContinuousLinearMap.adjoint T (σ₀ h y)⟫_ℂ = ⟪x, su2SpinHilbRep j h (ContinuousLinearMap.adjoint T y)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h1 : ⟪T x, σ₀ h y⟫_ℂ = ⟪σ₀ h⁻¹ (T x), y⟫_ℂ := by
      have hinv : σ₀ h (σ₀ h⁻¹ (T x)) = T x :=
        congr_arg (fun L : K →ₗᵢ[ℂ] K => L (T x)) (by rw [← map_mul, mul_inv_cancel, map_one] : σ₀ h * σ₀ h⁻¹ = 1)
      conv_lhs => rw [← hinv]
      exact (σ₀ h).inner_map_map _ _
    have h2 : σ₀ h⁻¹ (T x) = T (su2SpinHilbRep j h⁻¹ x) := (congr_arg (fun L : SpinHilb j →L[ℂ] K => L x) (hT_int h⁻¹)).symm
    have h3 : ⟪su2SpinHilbRep j h⁻¹ x, ContinuousLinearMap.adjoint T y⟫_ℂ = ⟪x, su2SpinHilbRep j h (ContinuousLinearMap.adjoint T y)⟫_ℂ := by
      have hinv : su2SpinHilbRep j h (su2SpinHilbRep j h⁻¹ x) = x :=
        congr_arg (fun L : SpinHilb j →ₗᵢ[ℂ] SpinHilb j => L x)
          (by rw [← map_mul, mul_inv_cancel, map_one] : su2SpinHilbRep j h * su2SpinHilbRep j h⁻¹ = 1)
      conv_rhs => rw [← hinv]
      exact ((su2SpinHilbRep j h).inner_map_map _ _).symm
    rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right, h3]
  have hS_comm (h : SU2) : (ContinuousLinearMap.adjoint T ∘L T).toLinearMap.comp (su2SpinHilbRep j h).toLinearMap =
      (su2SpinHilbRep j h).toLinearMap.comp (ContinuousLinearMap.adjoint T ∘L T).toLinearMap :=
    LinearMap.ext fun x => by
      change ContinuousLinearMap.adjoint T (T (su2SpinHilbRep j h x)) = su2SpinHilbRep j h (ContinuousLinearMap.adjoint T (T x))
      rw [show T (su2SpinHilbRep j h x) = σ₀ h (T x) from congr_arg (fun L => L x) (hT_int h)]
      exact congr_arg (fun L => L (T x)) (hT_adj_int h)
  obtain ⟨c, hc⟩ := su2SpinHilbRep_schur j (ContinuousLinearMap.adjoint T ∘L T).toLinearMap hS_comm
  let e0 : SpinHilb j := EuclideanSpace.single k (1 : ℂ); have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hc_eq : c = ((‖T e0‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := congr_arg (fun L : SpinHilb j →ₗ[ℂ] SpinHilb j => ⟪e0, L e0⟫_ℂ) hc
    change ⟪e0, ContinuousLinearMap.adjoint T (T e0)⟫_ℂ = ⟪e0, c • e0⟫_ℂ at h1
    rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, he0_norm] at h1
    simpa using h1.symm
  have hr_pos : 0 < ‖T e0‖ := norm_pos_iff.mpr hk_ne
  let L : SpinHilb j →ₗᵢ[ℂ] K :=
    { toLinearMap := ((‖T e0‖⁻¹ : ℝ) : ℂ) • T.toLinearMap
      norm_map' := fun w => by
        change ‖((‖T e0‖⁻¹ : ℝ) : ℂ) • T w‖ = ‖w‖
        have hTw_sq : ‖T w‖ ^ 2 = (‖T e0‖ * ‖w‖) ^ 2 := by
          have h1 := congr_arg (fun M : SpinHilb j →ₗ[ℂ] SpinHilb j => ⟪w, M w⟫_ℂ) hc
          change ⟪w, ContinuousLinearMap.adjoint T (T w)⟫_ℂ = ⟪w, c • w⟫_ℂ at h1
          rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, hc_eq, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
          rw [mul_pow]; exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow, Complex.ofReal_mul] using h1)
        have hTw : ‖T w‖ = ‖T e0‖ * ‖w‖ := by
          nlinarith [norm_nonneg (T w), mul_nonneg hr_pos.le (norm_nonneg w), sq_nonneg (‖T w‖ - ‖T e0‖ * ‖w‖)]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), hTw, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul] }
  have hL_int (h : SU2) (w : SpinHilb j) : L (su2SpinHilbRep j h w) = σ₀ h (L w) := by
    change ((‖T e0‖⁻¹ : ℝ) : ℂ) • T (su2SpinHilbRep j h w) = σ₀ h (((‖T e0‖⁻¹ : ℝ) : ℂ) • T w)
    rw [map_smul, show T (su2SpinHilbRep j h w) = σ₀ h (T w) from congr_arg (fun M => M w) (hT_int h)]
  have hL_range_top : LinearMap.range L.toLinearMap = ⊤ := by
    have : FiniteDimensional ℂ (LinearMap.range L.toLinearMap) := Module.Finite.range L.toLinearMap
    have hinv : ∀ h : SU2, ∀ y ∈ LinearMap.range L.toLinearMap, σ₀ h y ∈ LinearMap.range L.toLinearMap := by
      rintro h _ ⟨w, rfl⟩; exact ⟨su2SpinHilbRep j h w, hL_int h w⟩
    rcases hirr.2 _ (Submodule.closed_of_finiteDimensional _) hinv with hbot | htop
    · exfalso; have h0 : L e0 = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ ⟨e0, rfl⟩)
      have hn := L.norm_map e0; rw [h0, norm_zero, he0_norm] at hn; norm_num at hn
    · exact htop
  let W_inv : SpinHilb j ≃ₗᵢ[ℂ] K := LinearIsometryEquiv.ofSurjective L (LinearMap.range_eq_top.mp hL_range_top)
  let W₀ : K ≃ₗᵢ[ℂ] SpinHilb j := W_inv.symm
  have hW₀_int : IsUnitaryEquiv σ₀ (su2SpinHilbRep j) W₀ := fun h => ContinuousLinearMap.ext fun y => by
    change W₀ (σ₀ h y) = su2SpinHilbRep j h (W₀ y); apply W_inv.injective; rw [W_inv.apply_symm_apply]
    change σ₀ h y = L (su2SpinHilbRep j h (W₀ y)); rw [hL_int h (W₀ y)]
    change σ₀ h y = σ₀ h (W_inv (W_inv.symm y)); rw [W_inv.apply_symm_apply]
  refine ⟨W_inv.toLinearEquiv.finiteDimensional, j, ⟨⟨W₀, hW₀_int⟩⟩, ?_⟩
  rintro j' ⟨⟨W', _⟩⟩
  have hdim : Module.finrank ℂ (SpinHilb j') = Module.finrank ℂ (SpinHilb j) := (W'.symm.trans W₀).toLinearEquiv.finrank_eq
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hdim; omega

/-- Automatic finite-dimensionality corollary of `su2_irred_unitary_classification`. -/
theorem su2_irred_finiteDimensional (σ₀ : SU2 →* (K →ₗᵢ[ℂ] K))
    (hσ₀ : ∀ v : K, Continuous fun g : SU2 => σ₀ g v) (hirr : IsUnitaryIrreducible σ₀) : FiniteDimensional ℂ K :=
  (su2_irred_unitary_classification σ₀ hσ₀ hirr).1

/-- Version of `su2_irred_unitary_classification` for representations valued in `K ≃ₗᵢ[ℂ] K`. -/
theorem su2_irred_unitaryEquiv_classification (σ₀ : SU2 →* (K ≃ₗᵢ[ℂ] K))
    (hσ₀ : ∀ v : K, Continuous fun g : SU2 => σ₀ g v)
    (hirr : IsUnitaryIrreducible (MonoidHom.comp
      { toFun := fun U : K ≃ₗᵢ[ℂ] K => U.toLinearIsometry, map_one' := rfl, map_mul' := fun _ _ => rfl } σ₀)) :
    FiniteDimensional ℂ K ∧
      ∃! j : ℕ, Nonempty { W₀ : K ≃ₗᵢ[ℂ] SpinHilb j // ∀ g : SU2, ∀ v : K, W₀ (σ₀ g v) = su2SpinHilbRep j g (W₀ v) } := by
  let σ : SU2 →* (K →ₗᵢ[ℂ] K) :=
    { toFun := fun g => (σ₀ g).toLinearIsometry, map_one' := by ext v; simp [map_one], map_mul' := fun g₁ g₂ => by ext v; simp }
  obtain ⟨hfin, j, ⟨⟨W₀, hW₀⟩⟩, huniq⟩ := su2_irred_unitary_classification σ hσ₀ hirr
  refine ⟨hfin, j, ⟨⟨W₀, fun g v => congr_arg (fun L : K →L[ℂ] SpinHilb j => L v) (hW₀ g)⟩⟩, ?_⟩
  rintro j' ⟨⟨W', hW'⟩⟩; exact huniq j' ⟨⟨W', fun g => ContinuousLinearMap.ext fun v => hW' g v⟩⟩

end Isotypic

/-! ### Section 4: Concrete Sanity Checks (`j = 0, 1, 2`) -/

private lemma su2SpinHilbRep_irreducible (j : ℕ) : IsUnitaryIrreducible (su2SpinHilbRep j) := by
  refine ⟨⟨⟨EuclideanSpace.single 0 (1 : ℂ), 0, fun h => by have := congr_arg (fun v : SpinHilb j => v.ofLp 0) h; simp at this⟩⟩, fun S hSc hSinv => ?_⟩
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  obtain ⟨c, hc⟩ := su2SpinHilbRep_schur j S.starProjection.toLinearMap fun R =>
    LinearMap.ext fun v => congr_arg (fun L : SpinHilb j →L[ℂ] SpinHilb j => L v) ((starProjection_comm_unitary (su2SpinHilbRep j) S).mp hSinv R)
  have hidem : c * c = c := by
    have h2 := Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S (EuclideanSpace.single 0 (1 : ℂ)))
    have h3 : S.starProjection (EuclideanSpace.single 0 (1 : ℂ)) = c • EuclideanSpace.single 0 (1 : ℂ) := congr_arg (fun L => L (EuclideanSpace.single 0 (1 : ℂ))) hc
    simpa using congr_arg (fun v : SpinHilb j => v.ofLp 0) (by simpa [h3, smul_smul] using h2 : (c * c) • (EuclideanSpace.single 0 (1 : ℂ) : SpinHilb j) = c • EuclideanSpace.single 0 (1 : ℂ))
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hidem) with rfl | h1
  · left; rw [eq_bot_iff]; intro v hv; have h1 := Submodule.starProjection_eq_self_iff.mpr hv; rw [show S.starProjection v = 0 by simpa using congr_arg (fun L => L v) hc] at h1; exact h1.symm
  · have h1' : c = 1 := sub_eq_zero.mp h1; subst h1'; right; rw [eq_top_iff]; intro v _; exact Submodule.starProjection_eq_self_iff.mp (by simpa using congr_arg (fun L => L v) hc)

/-- Concrete non-vacuity check: `su2_irred_unitary_classification` recovers spin `0, 1/2, 1` (`j = 0, 1, 2`). -/
theorem su2_irred_unitary_classification_sanity (j : ℕ) (hj : j = 0 ∨ j = 1 ∨ j = 2) :
    FiniteDimensional ℂ (SpinHilb j) ∧ ∃! k : ℕ, Nonempty { W₀ : SpinHilb j ≃ₗᵢ[ℂ] SpinHilb k // IsUnitaryEquiv (su2SpinHilbRep j) (su2SpinHilbRep k) W₀ } := by
  let _ := hj; exact su2_irred_unitary_classification (su2SpinHilbRep j) (continuous_su2SpinHilbRep j) (su2SpinHilbRep_irreducible j)

end
end EverythingIsALie.Spacetime.Wigner