/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CCartan

/-!
# `SU(2)` Matrix Coefficients, Transpose Symmetry & Schur Orthogonality

Provides the `SU(2)` representation-theoretic matrix-coefficient identities on `SpinHilb j`:
1. Matrix coefficients `su2MatCoeff j r s k := ⟪e_r, su2SpinHilbRep j k e_s⟫_ℂ`, multiplicativity
   `su2MatCoeff_mul`, unitarity `su2MatCoeff_inv`, and diagonal torus weights `su2MatCoeff_diag`.
2. Exact transpose symmetry `su2MatCoeff_transpose : D_{r, s}^j(kᵀ) = D_{s, r}^j(k)` via real
   coherent-spin expansions.
3. Schur orthogonality `su2_schur_orthogonality` on `(SU2, su2Haar)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory MackeyPolar
open scoped Matrix InnerProductSpace Topology MackeyPolar
noncomputable section

/-- Matrix coefficient `D_{r, s}^j(k) = ⟪e_r, su2SpinHilbRep j k e_s⟫_ℂ` in the standard
orthonormal basis of `SpinHilb j`. -/
def su2MatCoeff (j : ℕ) (r s : Fin (j + 1)) (k : SU2) : ℂ :=
  ⟪(EuclideanSpace.single r (1 : ℂ) : SpinHilb j),
    su2SpinHilbRep j k (EuclideanSpace.single s (1 : ℂ))⟫_ℂ

lemma continuous_su2MatCoeff (j : ℕ) (r s : Fin (j + 1)) : Continuous (su2MatCoeff j r s) :=
  Continuous.inner continuous_const (continuous_su2SpinHilbRep j _)

lemma norm_su2MatCoeff_le_one (j : ℕ) (r s : Fin (j + 1)) (k : SU2) : ‖su2MatCoeff j r s k‖ ≤ 1 := by
  have he (i : Fin (j + 1)) : ‖(EuclideanSpace.single i (1 : ℂ) : SpinHilb j)‖ = 1 := by simp
  exact (norm_inner_le_norm _ _).trans (by rw [(su2SpinHilbRep j k).norm_map, he, he, mul_one])

lemma su2MatCoeff_mul (j : ℕ) (r s : Fin (j + 1)) (k₁ k₂ : SU2) :
    su2MatCoeff j r s (k₁ * k₂) = ∑ p : Fin (j + 1), su2MatCoeff j r p k₁ * su2MatCoeff j p s k₂ := by
  unfold su2MatCoeff
  rw [show su2SpinHilbRep j (k₁ * k₂) (EuclideanSpace.single s (1 : ℂ)) =
      su2SpinHilbRep j k₁ (su2SpinHilbRep j k₂ (EuclideanSpace.single s (1 : ℂ))) by rw [map_mul]; rfl]
  let b := EuclideanSpace.basisFun (Fin (j + 1)) ℂ
  have hbk (i : Fin (j + 1)) : b i = EuclideanSpace.single i (1 : ℂ) := by
    ext m; simp [b, EuclideanSpace.basisFun_apply]
  have hexp : su2SpinHilbRep j k₂ (EuclideanSpace.single s (1 : ℂ)) =
      ∑ p : Fin (j + 1), ⟪EuclideanSpace.single p (1 : ℂ), su2SpinHilbRep j k₂ (EuclideanSpace.single s (1 : ℂ))⟫_ℂ •
        EuclideanSpace.single p (1 : ℂ) := by
    simpa only [hbk] using (b.sum_repr' (su2SpinHilbRep j k₂ (EuclideanSpace.single s (1 : ℂ)))).symm
  conv_lhs => rw [hexp]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

lemma su2MatCoeff_inv (j : ℕ) (r s : Fin (j + 1)) (k : SU2) :
    su2MatCoeff j r s k⁻¹ = star (su2MatCoeff j s r k) := by
  unfold su2MatCoeff
  have hinv : su2SpinHilbRep j k (su2SpinHilbRep j k⁻¹ (EuclideanSpace.single s (1 : ℂ))) =
      EuclideanSpace.single s (1 : ℂ) :=
    congr_arg (fun L : SpinHilb j →ₗᵢ[ℂ] SpinHilb j => L (EuclideanSpace.single s (1 : ℂ)))
      (by rw [← map_mul, mul_inv_cancel, map_one] : su2SpinHilbRep j k * su2SpinHilbRep j k⁻¹ = 1)
  rw [← (su2SpinHilbRep j k).inner_map_map, hinv, ← inner_conj_symm]; rfl

private lemma spinPoly_inj (j : ℕ) : Function.Injective (spinPoly j) :=
  Function.LeftInverse.injective (f := spinPoly j) (g := extractSpin j) fun c => funext fun m => by
    simp only [extractSpin, spinPoly, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m (fun t _ htm => by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_neg, mul_zero]
      intro h; have h1 := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
      simp only [Finsupp.add_apply, Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, zero_add] at h1
      exact htm (Fin.ext h1)) (by simp)]
    rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial, if_pos rfl, mul_one]

lemma su2MatCoeff_diag (j : ℕ) (r s : Fin (j + 1)) (u : Circle) :
    su2MatCoeff j r s (su2Torus u) =
      if r = s then (u : ℂ) ^ (j - s.1) * (star (u : ℂ)) ^ s.1 else 0 := by
  unfold su2MatCoeff
  have hsingle : su2SpinHilbRep j (su2Torus u) (EuclideanSpace.single s (1 : ℂ)) =
      ((u : ℂ) ^ (j - s.1) * (star (u : ℂ)) ^ s.1) • EuclideanSpace.single s (1 : ℂ) := by
    have hrep : su2SpinRep j (su2Torus u) (Pi.single s (1 : ℂ)) =
        ((u : ℂ) ^ (j - s.1) * (star (u : ℂ)) ^ s.1) • Pi.single s (1 : ℂ) := by
      apply spinPoly_inj j
      have hact : spinPoly j (su2SpinRep j (su2Torus u) (Pi.single s (1 : ℂ))) =
          MvPolynomial.aeval ![MvPolynomial.C ((su2Torus u).1.1 0 0) * MvPolynomial.X 0 + MvPolynomial.C ((su2Torus u).1.1 1 0) * MvPolynomial.X 1,
            MvPolynomial.C ((su2Torus u).1.1 0 1) * MvPolynomial.X 0 + MvPolynomial.C ((su2Torus u).1.1 1 1) * MvPolynomial.X 1]
            (spinPoly j (Pi.single s (1 : ℂ))) := spinPoly_spinAction j (su2Torus u).1.1 (Pi.single s (1 : ℂ))
      rw [hact]; unfold spinPoly
      rw [Finset.sum_eq_single s (fun t _ ht => by simp [Pi.single_eq_of_ne ht]) (by simp),
        Finset.sum_eq_single s (fun t _ ht => by simp [Pi.single_eq_of_ne ht]) (by simp)]
      simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one, map_one, one_mul, map_mul,
        map_pow, MvPolynomial.aeval_X, su2Torus, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, map_zero, zero_mul, add_zero, zero_add]
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow]; ring
    have hsymm : (spinEquiv j).symm (EuclideanSpace.single s (1 : ℂ)) =
        (((spinWeight j s : ℝ) : ℂ)⁻¹) • Pi.single s (1 : ℂ) := by
      ext m; by_cases hm : m = s <;> simp [spinEquiv, hm]
    have hfwd : spinEquiv j ((((spinWeight j s : ℝ) : ℂ)⁻¹) • Pi.single s (1 : ℂ)) =
        EuclideanSpace.single s (1 : ℂ) := by
      rw [← hsymm, LinearEquiv.apply_symm_apply]
    change spinEquiv j (su2SpinRep j (su2Torus u) ((spinEquiv j).symm (EuclideanSpace.single s (1 : ℂ)))) = _
    rw [hsymm, map_smul, hrep, map_smul, map_smul, smul_comm, ← map_smul, hfwd]
  rw [hsingle, inner_smul_right]
  by_cases hrs : r = s
  · subst hrs; simp
  · rw [if_neg hrs, EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg hrs]; simp

/-- **Exact Transpose Symmetry of `SU(2)` Matrix Coefficients:**
`D_{r, s}^j(kᵀ) = D_{s, r}^j(k)` for every spin `j`, indices `r, s`, and `k ∈ SU(2)`. -/
theorem su2MatCoeff_transpose (j : ℕ) (r s : Fin (j + 1)) (k : SU2) :
    su2MatCoeff j r s (su2Transpose k) = su2MatCoeff j s r k := by
  have hsesq_l : ∀ (α : Fin (j + 1) → ℂ) (f : Fin (j + 1) → SpinRep j) (y : SpinRep j),
      spinInner j (∑ t, α t • f t) y = ∑ t, star (α t) * spinInner j (f t) y := fun α f y => by
    simp only [spinInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul',
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => by ring
  have hsesq_r : ∀ (β : Fin (j + 1) → ℂ) (g : Fin (j + 1) → SpinRep j) (x : SpinRep j),
      spinInner j x (∑ t, β t • g t) = ∑ t, β t * spinInner j x (g t) := fun β g x => by
    simp only [spinInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => by ring
  have hcoh_act (A : SU2) (u : Fin 2 → ℂ) : su2SpinRep j A (coherentSpin j u) = coherentSpin j (A.1.1 *ᵥ u) := by
    apply spinPoly_inj j
    have hact : spinPoly j (su2SpinRep j A (coherentSpin j u)) =
        MvPolynomial.aeval ![MvPolynomial.C (A.1.1 0 0) * MvPolynomial.X 0 + MvPolynomial.C (A.1.1 1 0) * MvPolynomial.X 1,
          MvPolynomial.C (A.1.1 0 1) * MvPolynomial.X 0 + MvPolynomial.C (A.1.1 1 1) * MvPolynomial.X 1]
          (spinPoly j (coherentSpin j u)) := spinPoly_spinAction j A.1.1 (coherentSpin j u)
    have hpc (v : Fin 2 → ℂ) : spinPoly j (coherentSpin j v) =
        (MvPolynomial.C (v 1) * MvPolynomial.X 1 + MvPolynomial.C (v 0) * MvPolynomial.X 0) ^ j := by
      rw [add_pow]; unfold spinPoly coherentSpin
      rw [Fin.sum_univ_eq_sum_range (fun m => MvPolynomial.C ((j.choose m : ℂ) * v 0 ^ (j - m) * v 1 ^ m) * MvPolynomial.X 0 ^ (j - m) * MvPolynomial.X 1 ^ m) (j + 1)]
      exact Finset.sum_congr rfl fun m _ => by rw [mul_pow, mul_pow, ← map_pow, ← map_pow]; simp only [map_mul, map_natCast]; ring
    rw [hact, hpc, hpc, map_pow]; congr 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hcoh_inner (u v : Fin 2 → ℂ) :
      spinInner j (coherentSpin j u) (coherentSpin j v) =
        (j.factorial : ℂ) * (star (u 1) * v 1 + star (u 0) * v 0) ^ j := by
    rw [add_pow, Finset.mul_sum]; unfold spinInner coherentSpin
    rw [Fin.sum_univ_eq_sum_range (fun m => ((m.factorial * (j - m).factorial : ℕ) : ℂ) *
      star ((j.choose m : ℂ) * u 0 ^ (j - m) * u 1 ^ m) * ((j.choose m : ℂ) * v 0 ^ (j - m) * v 1 ^ m)) (j + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hfac : ((m.factorial * (j - m).factorial : ℕ) : ℂ) * (j.choose m : ℂ) = (j.factorial : ℂ) := by
      exact_mod_cast (by rw [mul_comm, ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
    simp only [star_mul, star_pow, star_natCast, mul_pow]
    linear_combination ((star (u 1) ^ m * v 1 ^ m) * (star (u 0) ^ (j - m) * v 0 ^ (j - m)) * (j.choose m : ℂ)) * hfac
  have hcoh_tr (u v : Fin 2 → ℂ) (hu : ∀ i, star (u i) = u i) (hv : ∀ i, star (v i) = v i) :
      spinInner j (coherentSpin j u) (su2SpinRep j (su2Transpose k) (coherentSpin j v)) =
        spinInner j (coherentSpin j v) (su2SpinRep j k (coherentSpin j u)) := by
    rw [hcoh_act, hcoh_act, hcoh_inner, hcoh_inner]; congr 2
    simp only [su2Transpose, sl2cTranspose, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, hu 0, hu 1, hv 0, hv 1]
    ring
  have hreal_span (c : SpinRep j) (hc : ∀ i, star (c i) = c i) :
      ∃ α : Fin (j + 1) → ℂ, (∀ t, star (α t) = α t) ∧ c = ∑ t : Fin (j + 1), α t • coherentSpin j ![1, (t.1 : ℂ)] := by
    let MR : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := fun m t => (j.choose m.1 : ℝ) * (t.1 : ℝ) ^ m.1
    have hMR_inj : Function.Injective MRᵀ.mulVec := fun f₁ f₂ h => by
      have h0 : MRᵀ.mulVec (f₁ - f₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
      let p : Polynomial ℝ := ∑ m : Fin (j + 1), Polynomial.C ((f₁ m - f₂ m) * (j.choose m.1 : ℝ)) * Polynomial.X ^ m.1
      have hdeg : p.natDegree ≤ j := (Polynomial.natDegree_sum_le _ _).trans
        (Finset.sup_le fun m _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ m.2))
      have hroots : ∀ t : Fin (j + 1), Polynomial.eval (t.1 : ℝ) p = 0 := fun t => by
        have ht := congr_fun h0 t
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, Pi.sub_apply] at ht
        simpa [p, MR, Polynomial.eval_finsetSum, mul_assoc, mul_left_comm, mul_comm] using ht
      have hp0 : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
        (fun a b hab => Fin.ext (Nat.cast_injective hab)) hroots (by rw [Fintype.card_fin]; omega)
      ext m; have hm : p.coeff m.1 = 0 := by rw [hp0, Polynomial.coeff_zero]
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hm
      rw [Finset.sum_eq_single m (fun i _ him => by rw [if_neg (Fin.val_ne_of_ne him).symm, mul_zero]) (by simp)] at hm
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa using hm)).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ m.2)).ne'))
    have hdet : MR.det ≠ 0 := fun hd0 => by
      rw [← Matrix.det_transpose] at hd0
      obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd0
      exact hv (hMR_inj (by rw [h0, Matrix.mulVec_zero]))
    let cR : Fin (j + 1) → ℝ := fun m => (c m).re
    have hc_eq (m : Fin (j + 1)) : c m = (cR m : ℂ) := Complex.ext rfl (by
      have h := congr_arg Complex.im (hc m); simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at h ⊢; linarith)
    let αR : Fin (j + 1) → ℝ := MR⁻¹.mulVec cR
    refine ⟨fun t => (αR t : ℂ), fun t => by simp, ?_⟩
    have hinv := congr_arg (fun A => A.mulVec cR) (Matrix.mul_nonsing_inv MR (isUnit_iff_ne_zero.mpr hdet))
    rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hinv
    ext m
    rw [hc_eq m, ← congr_fun hinv m]
    change ((∑ t : Fin (j + 1), MR m t * αR t : ℝ) : ℂ) = _
    simp only [MR, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coherentSpin, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, mul_one, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun t _ => by ring
  let cr : SpinRep j := (spinEquiv j).symm (EuclideanSpace.single r (1 : ℂ))
  let cs : SpinRep j := (spinEquiv j).symm (EuclideanSpace.single s (1 : ℂ))
  have hcr_real : ∀ i, star (cr i) = cr i := fun i => by
    simp only [cr, spinEquiv, LinearEquiv.coe_symm_mk, PiLp.single_apply]
    by_cases hi : i = r <;> simp [hi]
  have hcs_real : ∀ i, star (cs i) = cs i := fun i => by
    simp only [cs, spinEquiv, LinearEquiv.coe_symm_mk, PiLp.single_apply]
    by_cases hi : i = s <;> simp [hi]
  obtain ⟨α, hα_real, hcr_eq⟩ := hreal_span cr hcr_real
  obtain ⟨β, hβ_real, hcs_eq⟩ := hreal_span cs hcs_real
  have hL : su2MatCoeff j r s (su2Transpose k) = spinInner j cr (su2SpinRep j (su2Transpose k) cs) := by
    unfold su2MatCoeff
    have h1 : EuclideanSpace.single r (1 : ℂ) = spinEquiv j cr := (LinearEquiv.apply_symm_apply _ _).symm
    have h2 : su2SpinHilbRep j (su2Transpose k) (EuclideanSpace.single s (1 : ℂ)) =
        spinEquiv j (su2SpinRep j (su2Transpose k) cs) := rfl
    rw [h1, h2, spinEquiv_inner]
  have hR : su2MatCoeff j s r k = spinInner j cs (su2SpinRep j k cr) := by
    unfold su2MatCoeff
    have h1 : EuclideanSpace.single s (1 : ℂ) = spinEquiv j cs := (LinearEquiv.apply_symm_apply _ _).symm
    have h2 : su2SpinHilbRep j k (EuclideanSpace.single r (1 : ℂ)) = spinEquiv j (su2SpinRep j k cr) := rfl
    rw [h1, h2, spinEquiv_inner]
  rw [hL, hR, hcr_eq, hcs_eq, map_sum, map_sum]
  simp_rw [map_smul]
  rw [hsesq_l, hsesq_l]
  simp_rw [hsesq_r, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  rw [hα_real t₂, hβ_real t₁, hcoh_tr _ _
    (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> simp)]
  ring

/-- **Schur Orthogonality of `SU(2)` Matrix Coefficients:**
`(j + 1) ∫_{SU(2)} star(D_{r, s}^j(k)) · D_{p, q}^j(k) dk = δ_{r, p} δ_{s, q}`. -/
theorem su2_schur_orthogonality (j : ℕ) (r s p q : Fin (j + 1)) :
    ((j + 1 : ℕ) : ℂ) * ∫ k : SU2, star (su2MatCoeff j r s k) * su2MatCoeff j p q k ∂su2Haar =
      if r = p ∧ s = q then 1 else 0 := by
  let er : SpinHilb j := EuclideanSpace.single r (1 : ℂ)
  let es : SpinHilb j := EuclideanSpace.single s (1 : ℂ)
  let ep : SpinHilb j := EuclideanSpace.single p (1 : ℂ)
  let eq_v : SpinHilb j := EuclideanSpace.single q (1 : ℂ)
  let hint (u : SpinHilb j) : Integrable (fun k : SU2 => ⟪su2SpinHilbRep j k es, u⟫_ℂ • su2SpinHilbRep j k eq_v) su2Haar :=
    (((continuous_inner (𝕜 := ℂ)).comp ((continuous_su2SpinHilbRep j es).prodMk continuous_const)).smul
      (continuous_su2SpinHilbRep j eq_v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B : SpinHilb j →ₗ[ℂ] SpinHilb j :=
    { toFun := fun u => ∫ k : SU2, ⟪su2SpinHilbRep j k es, u⟫_ℂ • su2SpinHilbRep j k eq_v ∂su2Haar
      map_add' := fun u₁ u₂ => by simp_rw [inner_add_right, add_smul]; exact integral_add (hint u₁) (hint u₂)
      map_smul' := fun c u => by simp_rw [inner_smul_right, mul_smul]; rw [integral_smul, RingHom.id_apply] }
  have hB_comm (h : SU2) : B.comp (su2SpinHilbRep j h).toLinearMap =
      (su2SpinHilbRep j h).toLinearMap.comp B := LinearMap.ext fun u => by
    change ∫ k : SU2, ⟪su2SpinHilbRep j k es, su2SpinHilbRep j h u⟫_ℂ • su2SpinHilbRep j k eq_v ∂su2Haar =
      (su2SpinHilbRep j h).toContinuousLinearMap (∫ k : SU2, ⟪su2SpinHilbRep j k es, u⟫_ℂ • su2SpinHilbRep j k eq_v ∂su2Haar)
    rw [← (su2SpinHilbRep j h).toContinuousLinearMap.integral_comp_comm (hint u),
      ← integral_mul_left_eq_self (fun k : SU2 => ⟪su2SpinHilbRep j k es, su2SpinHilbRep j h u⟫_ℂ • su2SpinHilbRep j k eq_v) h]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [show su2SpinHilbRep j (h * k) es = su2SpinHilbRep j h (su2SpinHilbRep j k es) by rw [map_mul]; rfl,
      show su2SpinHilbRep j (h * k) eq_v = su2SpinHilbRep j h (su2SpinHilbRep j k eq_v) by rw [map_mul]; rfl,
      (su2SpinHilbRep j h).inner_map_map, map_smul]; rfl
  obtain ⟨c, hc⟩ := su2SpinHilbRep_schur j B hB_comm
  have htr_lhs : LinearMap.trace ℂ (SpinHilb j) B = ⟪es, eq_v⟫_ℂ := by
    let b := EuclideanSpace.basisFun (Fin (j + 1)) ℂ
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    have hterm (i : Fin (j + 1)) : LinearMap.toMatrix b.toBasis b.toBasis B i i =
        ∫ k : SU2, ⟪su2SpinHilbRep j k es, b i⟫_ℂ * ⟪b i, su2SpinHilbRep j k eq_v⟫_ℂ ∂su2Haar := by
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply,
        OrthonormalBasis.coe_toBasis]
      change (innerSL ℂ (b i)) (∫ k : SU2, ⟪su2SpinHilbRep j k es, b i⟫_ℂ • su2SpinHilbRep j k eq_v ∂su2Haar) = _
      rw [← (innerSL ℂ (b i)).integral_comp_comm (hint (b i))]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      change ⟪b i, ⟪su2SpinHilbRep j k es, b i⟫_ℂ • su2SpinHilbRep j k eq_v⟫_ℂ = _
      rw [inner_smul_right]
    simp_rw [Matrix.diag_apply, hterm]
    rw [← integral_finsetSum _ fun i _ =>
      (show Integrable (fun k : SU2 => ⟪su2SpinHilbRep j k es, b i⟫_ℂ * ⟪b i, su2SpinHilbRep j k eq_v⟫_ℂ) su2Haar from
        (((continuous_inner (𝕜 := ℂ)).comp ((continuous_su2SpinHilbRep j es).prodMk continuous_const)).mul
          ((continuous_inner (𝕜 := ℂ)).comp (continuous_const.prodMk (continuous_su2SpinHilbRep j eq_v)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    have hsum_eq (k : SU2) : ∑ i : Fin (j + 1), ⟪su2SpinHilbRep j k es, b i⟫_ℂ * ⟪b i, su2SpinHilbRep j k eq_v⟫_ℂ =
        ⟪es, eq_v⟫_ℂ := by
      have hexp := b.sum_repr' (su2SpinHilbRep j k eq_v)
      have h1 : ⟪su2SpinHilbRep j k es, su2SpinHilbRep j k eq_v⟫_ℂ =
          ∑ i : Fin (j + 1), ⟪su2SpinHilbRep j k es, b i⟫_ℂ * ⟪b i, su2SpinHilbRep j k eq_v⟫_ℂ := by
        conv_lhs => rw [← hexp]
        rw [inner_sum]; refine Finset.sum_congr rfl fun i _ => by rw [inner_smul_right, mul_comm]
      rw [← h1, (su2SpinHilbRep j k).inner_map_map]
    simp_rw [hsum_eq]; simp
  have htr_rhs : LinearMap.trace ℂ (SpinHilb j) B = c * ((j + 1 : ℕ) : ℂ) := by
    rw [hc, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin, smul_eq_mul, mul_comm]
  have hc_val : ((j + 1 : ℕ) : ℂ) * c = ⟪es, eq_v⟫_ℂ := by rw [mul_comm, ← htr_rhs, htr_lhs]
  have heval : ⟪ep, B er⟫_ℂ = ∫ k : SU2, star (su2MatCoeff j r s k) * su2MatCoeff j p q k ∂su2Haar := by
    change (innerSL ℂ ep) (∫ k : SU2, ⟪su2SpinHilbRep j k es, er⟫_ℂ • su2SpinHilbRep j k eq_v ∂su2Haar) = _
    rw [← (innerSL ℂ ep).integral_comp_comm (hint er)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change ⟪ep, ⟪su2SpinHilbRep j k es, er⟫_ℂ • su2SpinHilbRep j k eq_v⟫_ℂ = _
    rw [inner_smul_right]; dsimp only [su2MatCoeff]; rw [Complex.star_def, inner_conj_symm]
  rw [← heval, hc, LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, ← mul_assoc, hc_val]
  have hinner_single (a b : Fin (j + 1)) :
      ⟪(EuclideanSpace.single a (1 : ℂ) : SpinHilb j), EuclideanSpace.single b (1 : ℂ)⟫_ℂ =
        if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg hab]; simp
  simp only [es, eq_v, ep, er, hinner_single]
  by_cases hrp : r = p <;> by_cases hsq : s = q <;> simp [hrp, hsq, eq_comm]

/-- Distinct-spin Schur orthogonality of `SU(2)` matrix coefficients (`j₁ ≠ j₂`). -/
theorem su2_schur_orthogonality_ne {j₁ j₂ : ℕ} (hne : j₁ ≠ j₂)
    (r s : Fin (j₁ + 1)) (p q : Fin (j₂ + 1)) :
    ∫ k : SU2, star (su2MatCoeff j₁ r s k) * su2MatCoeff j₂ p q k ∂su2Haar = 0 := by
  let er : SpinHilb j₁ := EuclideanSpace.single r (1 : ℂ)
  let es : SpinHilb j₁ := EuclideanSpace.single s (1 : ℂ)
  let ep : SpinHilb j₂ := EuclideanSpace.single p (1 : ℂ)
  let eq_v : SpinHilb j₂ := EuclideanSpace.single q (1 : ℂ)
  let hint (u : SpinHilb j₁) : Integrable (fun k : SU2 => ⟪su2SpinHilbRep j₁ k es, u⟫_ℂ • su2SpinHilbRep j₂ k eq_v) su2Haar :=
    (((continuous_inner (𝕜 := ℂ)).comp ((continuous_su2SpinHilbRep j₁ es).prodMk continuous_const)).smul
      (continuous_su2SpinHilbRep j₂ eq_v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let B : SpinHilb j₁ →ₗ[ℂ] SpinHilb j₂ :=
    { toFun := fun u => ∫ k : SU2, ⟪su2SpinHilbRep j₁ k es, u⟫_ℂ • su2SpinHilbRep j₂ k eq_v ∂su2Haar
      map_add' := fun u₁ u₂ => by simp_rw [inner_add_right, add_smul]; exact integral_add (hint u₁) (hint u₂)
      map_smul' := fun c u => by simp_rw [inner_smul_right, mul_smul]; rw [integral_smul, RingHom.id_apply] }
  let Bclm : SpinHilb j₁ →L[ℂ] SpinHilb j₂ := B.toContinuousLinearMap
  have hB_comm (h : SU2) (u : SpinHilb j₁) : Bclm (su2SpinHilbRep j₁ h u) = su2SpinHilbRep j₂ h (Bclm u) := by
    change ∫ k : SU2, ⟪su2SpinHilbRep j₁ k es, su2SpinHilbRep j₁ h u⟫_ℂ • su2SpinHilbRep j₂ k eq_v ∂su2Haar =
      (su2SpinHilbRep j₂ h).toContinuousLinearMap (∫ k : SU2, ⟪su2SpinHilbRep j₁ k es, u⟫_ℂ • su2SpinHilbRep j₂ k eq_v ∂su2Haar)
    rw [← (su2SpinHilbRep j₂ h).toContinuousLinearMap.integral_comp_comm (hint u),
      ← integral_mul_left_eq_self (fun k : SU2 => ⟪su2SpinHilbRep j₁ k es, su2SpinHilbRep j₁ h u⟫_ℂ • su2SpinHilbRep j₂ k eq_v) h]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    dsimp only
    rw [show su2SpinHilbRep j₁ (h * k) es = su2SpinHilbRep j₁ h (su2SpinHilbRep j₁ k es) by rw [map_mul]; rfl,
      show su2SpinHilbRep j₂ (h * k) eq_v = su2SpinHilbRep j₂ h (su2SpinHilbRep j₂ k eq_v) by rw [map_mul]; rfl,
      (su2SpinHilbRep j₁ h).inner_map_map, map_smul]; rfl
  have hBadj_comm (h : SU2) (w : SpinHilb j₂) : Bclm.adjoint (su2SpinHilbRep j₂ h w) = su2SpinHilbRep j₁ h (Bclm.adjoint w) := by
    refine ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hinv : su2SpinHilbRep j₁ h (su2SpinHilbRep j₁ h⁻¹ u) = u := by
      change (su2SpinHilbRep j₁ h * su2SpinHilbRep j₁ h⁻¹) u = u; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    conv_rhs => rw [← hinv, (su2SpinHilbRep j₁ h).inner_map_map, ContinuousLinearMap.adjoint_inner_right]
    conv_lhs => rw [← hinv, hB_comm h, (su2SpinHilbRep j₂ h).inner_map_map]
  obtain ⟨c₁, hc₁⟩ := su2SpinHilbRep_schur j₁ (Bclm.adjoint.comp Bclm).toLinearMap fun h => LinearMap.ext fun u => by
    change Bclm.adjoint (Bclm (su2SpinHilbRep j₁ h u)) = su2SpinHilbRep j₁ h (Bclm.adjoint (Bclm u))
    rw [hB_comm, hBadj_comm]
  obtain ⟨c₂, hc₂⟩ := su2SpinHilbRep_schur j₂ (Bclm.comp Bclm.adjoint).toLinearMap fun h => LinearMap.ext fun w => by
    change Bclm (Bclm.adjoint (su2SpinHilbRep j₂ h w)) = su2SpinHilbRep j₂ h (Bclm (Bclm.adjoint w))
    rw [hBadj_comm, hB_comm]
  have htr : c₁ * ((j₁ + 1 : ℕ) : ℂ) = c₂ * ((j₂ + 1 : ℕ) : ℂ) := by
    have h1 := (LinearMap.trace_comp_comm' (R := ℂ) Bclm.adjoint.toLinearMap Bclm.toLinearMap).symm
    change LinearMap.trace ℂ (SpinHilb j₁) (Bclm.adjoint.comp Bclm).toLinearMap =
      LinearMap.trace ℂ (SpinHilb j₂) (Bclm.comp Bclm.adjoint).toLinearMap at h1
    rw [hc₁, hc₂, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_id,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, smul_eq_mul, smul_eq_mul] at h1
    exact h1
  have hc₁0 : c₁ = 0 := by
    by_contra hne0
    have hceq : c₁ = c₂ := by
      have hneB : Bclm ≠ 0 := fun h0 => hne0 <| by
        have h1 : (c₁ • LinearMap.id : SpinHilb j₁ →ₗ[ℂ] SpinHilb j₁) er = 0 := by
          rw [← hc₁]; simp [h0]
        simpa [er] using congr_arg (fun v : SpinHilb j₁ => v r) h1
      obtain ⟨u, hu⟩ : ∃ u : SpinHilb j₁, Bclm u ≠ 0 := by
        by_contra h; push Not at h; exact hneB (ContinuousLinearMap.ext h)
      have hcomm : Bclm (Bclm.adjoint (Bclm u)) = Bclm (Bclm.adjoint (Bclm u)) := rfl
      have hL : Bclm (Bclm.adjoint (Bclm u)) = c₁ • Bclm u := by
        have := congr_arg (fun f : SpinHilb j₁ →ₗ[ℂ] SpinHilb j₁ => f u) hc₁
        change Bclm.adjoint (Bclm u) = c₁ • u at this; rw [this, map_smul]
      have hR : Bclm (Bclm.adjoint (Bclm u)) = c₂ • Bclm u :=
        congr_arg (fun f : SpinHilb j₂ →ₗ[ℂ] SpinHilb j₂ => f (Bclm u)) hc₂
      exact smul_left_injective ℂ hu (hL.symm.trans hR)
    rw [← hceq] at htr
    have hdim : ((j₁ + 1 : ℕ) : ℂ) = ((j₂ + 1 : ℕ) : ℂ) := mul_left_cancel₀ hne0 htr
    exact hne (Nat.succ.inj (Nat.cast_injective hdim))
  have hB0 : Bclm er = 0 := by
    have hself : ⟪Bclm er, Bclm er⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have := congr_arg (fun f : SpinHilb j₁ →ₗ[ℂ] SpinHilb j₁ => f er) hc₁
      change Bclm.adjoint (Bclm er) = c₁ • er at this
      rw [this, hc₁0, zero_smul, inner_zero_right]
    exact inner_self_eq_zero (𝕜 := ℂ) |>.mp hself
  have heval : ⟪ep, Bclm er⟫_ℂ = ∫ k : SU2, star (su2MatCoeff j₁ r s k) * su2MatCoeff j₂ p q k ∂su2Haar := by
    change (innerSL ℂ ep) (∫ k : SU2, ⟪su2SpinHilbRep j₁ k es, er⟫_ℂ • su2SpinHilbRep j₂ k eq_v ∂su2Haar) = _
    rw [← (innerSL ℂ ep).integral_comp_comm (hint er)]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change ⟪ep, ⟪su2SpinHilbRep j₁ k es, er⟫_ℂ • su2SpinHilbRep j₂ k eq_v⟫_ℂ = _
    rw [inner_smul_right]; dsimp only [su2MatCoeff]; rw [Complex.star_def, inner_conj_symm]
  rw [← heval, hB0, inner_zero_right]

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
