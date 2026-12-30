/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DGaussianWick
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarLaplace
import Mathlib.Analysis.Matrix.Spectrum

/-!
# 4D Free Massive Euclidean Scalar: Real/Imaginary Splitting and PSD Covariance Factorization

Provides the real/imaginary decomposition of positive-time Schwartz functions (`rePosTestFn`,
`imPosTestFn`), propagator bilinearity/reflection identities, and the PSD covariance split
`freeEuclid_cov_factorization`:

For any finite family of real-valued positive-time test functions `h : Fin L → PosTestFn4D`,
the covariance matrix `C a b = G_m(h_a, h_b)` decomposes as `C = B + D` where both
`B a b = G_m(R h_a, h_b)` (via `euclidProp2_theta_eq_laplace`) and `D = C - B`
(via `(1/2) G_m(F - R F, F - R F) ≥ 0`) are real symmetric positive semidefinite matrices,
yielding real square roots `B = M_B M_Bᵀ` and `D = M_D M_Dᵀ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory ProbabilityTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Real/Imaginary Splitting of `TestFn4D` / `PosTestFn4D` and Propagator Properties -/

/-- Real part of a 4D Schwartz test function as a real-valued `TestFn4D`. -/
def reTestFn (f : TestFn4D) : TestFn4D := ((2 : ℂ)⁻¹) • (f + conjTestFn f)

/-- Imaginary part of a 4D Schwartz test function as a real-valued `TestFn4D`. -/
def imTestFn (f : TestFn4D) : TestFn4D := ((2 * I : ℂ)⁻¹) • (f - conjTestFn f)

lemma reTestFn_add_I_imTestFn (f : TestFn4D) : reTestFn f + I • imTestFn f = f := by
  ext x
  change ((2 : ℂ)⁻¹) * (f x + star (f x)) + I * (((2 * I : ℂ)⁻¹) * (f x - star (f x))) = f x
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [h2, hI]; ring

lemma conjTestFn_reTestFn (f : TestFn4D) : conjTestFn (reTestFn f) = reTestFn f := by
  ext x
  change (starRingEnd ℂ) (((2 : ℂ)⁻¹) * (f x + (starRingEnd ℂ) (f x))) =
    ((2 : ℂ)⁻¹) * (f x + (starRingEnd ℂ) (f x))
  rw [map_mul, map_inv₀, map_ofNat, map_add, RingHomCompTriple.comp_apply]
  simp [add_comm]

lemma conjTestFn_imTestFn (f : TestFn4D) : conjTestFn (imTestFn f) = imTestFn f := by
  ext x
  change (starRingEnd ℂ) (((2 * I : ℂ)⁻¹) * (f x - (starRingEnd ℂ) (f x))) =
    ((2 * I : ℂ)⁻¹) * (f x - (starRingEnd ℂ) (f x))
  rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_I, map_sub, RingHomCompTriple.comp_apply]
  simp only [RingHom.id_apply]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [h2, hI]; ring

lemma thetaTestFn_decomp (f : TestFn4D) :
    thetaTestFn f = timeReflectTestFn (reTestFn f) - I • timeReflectTestFn (imTestFn f) := by
  have h1 := congr_arg thetaTestFn (reTestFn_add_I_imTestFn f)
  rw [thetaTestFn_add, thetaTestFn_smul] at h1
  have hre : thetaTestFn (reTestFn f) = timeReflectTestFn (reTestFn f) := by
    ext x; rw [thetaTestFn_apply, timeReflectTestFn_apply]
    have := congr_arg (fun g : TestFn4D => g (timeReflect4D x)) (conjTestFn_reTestFn f)
    simpa [conjTestFn_apply] using this
  have him : thetaTestFn (imTestFn f) = timeReflectTestFn (imTestFn f) := by
    ext x; rw [thetaTestFn_apply, timeReflectTestFn_apply]
    have := congr_arg (fun g : TestFn4D => g (timeReflect4D x)) (conjTestFn_imTestFn f)
    simpa [conjTestFn_apply] using this
  rw [hre, him] at h1
  have hstarI : star (I : ℂ) = -I := Complex.conj_I
  rw [hstarI, neg_smul, ← sub_eq_add_neg] at h1
  exact h1.symm

/-- Real part of a positive-time test function. -/
def rePosTestFn (f : PosTestFn4D) : PosTestFn4D :=
  ⟨reTestFn f.1, fun x hx => by
    change ((2 : ℂ)⁻¹) * (f.1 x + star (f.1 x)) = 0
    simp [f.2 x hx]⟩

/-- Imaginary part of a positive-time test function. -/
def imPosTestFn (f : PosTestFn4D) : PosTestFn4D :=
  ⟨imTestFn f.1, fun x hx => by
    change ((2 * I : ℂ)⁻¹) * (f.1 x - star (f.1 x)) = 0
    simp [f.2 x hx]⟩

lemma euclidFourier1_add (f g : TestFn4D) (p : Momentum) :
    euclidFourier1 (f + g) p = euclidFourier1 f p + euclidFourier1 g p := by
  rw [← euclidFourier1CLE_apply, ← euclidFourier1CLE_apply, ← euclidFourier1CLE_apply, map_add]; rfl

lemma euclidFourier1_smul (c : ℂ) (f : TestFn4D) (p : Momentum) :
    euclidFourier1 (c • f) p = c * euclidFourier1 f p := by
  rw [← euclidFourier1CLE_apply, ← euclidFourier1CLE_apply, map_smul]; rfl

lemma euclidFourier1_sub (f g : TestFn4D) (p : Momentum) :
    euclidFourier1 (f - g) p = euclidFourier1 f p - euclidFourier1 g p := by
  rw [← euclidFourier1CLE_apply, ← euclidFourier1CLE_apply, ← euclidFourier1CLE_apply, map_sub]; rfl

lemma euclidFourier1_timeReflect (f : TestFn4D) (p : Momentum) :
    euclidFourier1 (timeReflectTestFn f) p = euclidFourier1 f (timeReflect4D p) := by
  unfold euclidFourier1
  rw [← measurePreserving_timeReflect4D.integral_comp'
    (g := fun x : Momentum => timeReflectTestFn f x * Complex.exp (I * (euclidDot4D p x : ℂ)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  change f (timeReflect4D (timeReflect4D x)) * Complex.exp (I * (euclidDot4D p (timeReflect4D x) : ℂ)) = _
  rw [timeReflect4D_invol]
  congr 3; unfold euclidDot4D timeReflect4D; simp

lemma euclidProp2_add_left {m : ℝ} (hm : 0 < m) (f₁ f₂ g : TestFn4D) :
    euclidProp2 hm (f₁ + f₂) g = euclidProp2 hm f₁ g + euclidProp2 hm f₂ g := by
  unfold euclidProp2
  have hpt (p : Momentum) :
      euclidFourier1 (f₁ + f₂) p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ) =
      euclidFourier1 f₁ p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ) +
      euclidFourier1 f₂ p * euclidFourier1 g (-p) * (euclidPropWeight m p : ℂ) := by
    rw [euclidFourier1_add]; ring
  simp_rw [hpt]
  exact integral_add (integrable_euclidProp2_integrand hm f₁ g) (integrable_euclidProp2_integrand hm f₂ g)

lemma euclidProp2_add_right {m : ℝ} (hm : 0 < m) (f g₁ g₂ : TestFn4D) :
    euclidProp2 hm f (g₁ + g₂) = euclidProp2 hm f g₁ + euclidProp2 hm f g₂ := by
  rw [euclidProp2_symm hm f, euclidProp2_add_left, euclidProp2_symm hm g₁, euclidProp2_symm hm g₂]

lemma euclidProp2_smul_left {m : ℝ} (hm : 0 < m) (c : ℂ) (f g : TestFn4D) :
    euclidProp2 hm (c • f) g = c * euclidProp2 hm f g := by
  unfold euclidProp2
  simp_rw [euclidFourier1_smul, mul_assoc]
  exact integral_const_mul c _

lemma euclidProp2_smul_right {m : ℝ} (hm : 0 < m) (c : ℂ) (f g : TestFn4D) :
    euclidProp2 hm f (c • g) = c * euclidProp2 hm f g := by
  rw [euclidProp2_symm hm f, euclidProp2_smul_left, euclidProp2_symm hm g]

lemma euclidProp2_sub_left {m : ℝ} (hm : 0 < m) (f₁ f₂ g : TestFn4D) :
    euclidProp2 hm (f₁ - f₂) g = euclidProp2 hm f₁ g - euclidProp2 hm f₂ g := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ f₂, euclidProp2_add_left, euclidProp2_smul_left]; ring

lemma euclidProp2_sub_right {m : ℝ} (hm : 0 < m) (f g₁ g₂ : TestFn4D) :
    euclidProp2 hm f (g₁ - g₂) = euclidProp2 hm f g₁ - euclidProp2 hm f g₂ := by
  rw [euclidProp2_symm hm f, euclidProp2_sub_left, euclidProp2_symm hm g₁, euclidProp2_symm hm g₂]

lemma euclidProp2_timeReflect_both {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    euclidProp2 hm (timeReflectTestFn f) (timeReflectTestFn g) = euclidProp2 hm f g := by
  unfold euclidProp2
  rw [← measurePreserving_timeReflect4D.integral_comp'
    (g := fun p : Momentum => euclidFourier1 (timeReflectTestFn f) p *
      euclidFourier1 (timeReflectTestFn g) (-p) * (euclidPropWeight m p : ℂ))]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  change euclidFourier1 (timeReflectTestFn f) (timeReflect4D p) *
    euclidFourier1 (timeReflectTestFn g) (-(timeReflect4D p)) *
    (euclidPropWeight m (timeReflect4D p) : ℂ) = _
  rw [euclidFourier1_timeReflect, euclidFourier1_timeReflect, timeReflect4D_invol]
  have hneg : timeReflect4D (-timeReflect4D p) = -p := by
    ext μ; fin_cases μ <;> simp [timeReflect4D]
  have hw : euclidPropWeight m (timeReflect4D p) = euclidPropWeight m p := by
    unfold euclidPropWeight euclidNormSq4D euclidDot4D timeReflect4D; simp
  rw [hneg, hw]

lemma euclidProp2_timeReflect_swap {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    euclidProp2 hm (timeReflectTestFn f) g = euclidProp2 hm f (timeReflectTestFn g) := by
  conv_lhs => rw [← timeReflectTestFn_invol g]
  exact euclidProp2_timeReflect_both hm f (timeReflectTestFn g)

lemma euclidProp2_real_of_conj_eq {m : ℝ} (hm : 0 < m) {u v : TestFn4D}
    (hu : conjTestFn u = u) (hv : conjTestFn v = v) :
    euclidProp2 hm u v = ((euclidProp2 hm u v).re : ℂ) := by
  have hconj : star (euclidProp2 hm u v) = euclidProp2 hm u v := by
    unfold euclidProp2
    change (starRingEnd ℂ) (∫ p : Momentum, _) = _
    rw [← integral_conj]
    let eNeg : Momentum ≃ᵐ Momentum := MeasurableEquiv.neg Momentum
    have hmp : MeasurePreserving eNeg volume volume := Measure.measurePreserving_neg volume
    rw [← hmp.integral_comp' (g := fun p : Momentum =>
      (starRingEnd ℂ) (euclidFourier1 u p * euclidFourier1 v (-p) * (euclidPropWeight m p : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [eNeg]
    change (starRingEnd ℂ) (euclidFourier1 u (-p) * euclidFourier1 v (-(-p)) * (euclidPropWeight m (-p) : ℂ)) = _
    rw [neg_neg, euclidPropWeight_neg, map_mul, map_mul, Complex.conj_ofReal]
    have h1 : (starRingEnd ℂ) (euclidFourier1 u (-p)) = euclidFourier1 u p := by
      have := euclidFourier1_conj u (-p); rw [hu, neg_neg] at this; exact this.symm
    have h2 : (starRingEnd ℂ) (euclidFourier1 v p) = euclidFourier1 v (-p) := by
      have := euclidFourier1_conj v p; rw [hv] at this; exact this.symm
    rw [h1, h2]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

/-! ### Section 2: Real Symmetric PSD Square Roots and Covariance Split `C = B + D` -/

private lemma real_psd_sqrt_factor {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ)
    (hSymm : A.IsSymm) (hPSD : ∀ c : Fin L → ℝ, 0 ≤ dotProduct c (A *ᵥ c)) :
    ∃ M : Matrix (Fin L) (Fin L) ℝ, M * Mᵀ = A := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm.eq
  let U : Matrix (Fin L) (Fin L) ℝ := hH.eigenvectorUnitary
  let lam : Fin L → ℝ := hH.eigenvalues
  have hUUT : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hlam_nn (k : Fin L) : 0 ≤ lam k := by
    let e : Fin L → ℝ := Pi.single k 1
    let c : Fin L → ℝ := U *ᵥ e
    have hc := hPSD c
    have hcalc : dotProduct c (A *ᵥ c) = lam k := by
      have h1 : Uᵀ *ᵥ c = e := by
        dsimp only [c]; rw [Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
      have h2 : A *ᵥ c = U *ᵥ (Matrix.diagonal lam *ᵥ e) := by
        calc A *ᵥ c = (U * Matrix.diagonal lam) *ᵥ (Uᵀ *ᵥ c) := by
              rw [hspec, ← Matrix.mulVec_mulVec]
          _ = U *ᵥ (Matrix.diagonal lam *ᵥ e) := by
              rw [h1, ← Matrix.mulVec_mulVec]
      rw [h2, show dotProduct (U *ᵥ e) (U *ᵥ (Matrix.diagonal lam *ᵥ e)) =
          dotProduct e (Matrix.diagonal lam *ᵥ e) by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]]
      simp [e, Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]
    rwa [hcalc] at hc
  let M : Matrix (Fin L) (Fin L) ℝ := U * Matrix.diagonal (fun k => Real.sqrt (lam k))
  refine ⟨M, ?_⟩
  dsimp only [M]
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hsq : (fun k : Fin L => Real.sqrt (lam k) * Real.sqrt (lam k)) = lam :=
    funext fun k => Real.mul_self_sqrt (hlam_nn k)
  rw [hsq, ← Matrix.mul_assoc, ← hspec]

/-- Real symmetric PSD covariance factorization `C = M_B M_Bᵀ + M_D M_Dᵀ`, `B = M_B M_Bᵀ` for any
finite family of real-valued positive-time Schwartz functions `h : Fin L → PosTestFn4D`. -/
theorem freeEuclid_cov_factorization {m : ℝ} (hm : 0 < m) {L : ℕ}
    (h : Fin L → PosTestFn4D) (hreal : ∀ a : Fin L, conjTestFn (h a).1 = (h a).1) :
    ∃ (MB MD : Matrix (Fin L) (Fin L) ℝ),
      (∀ a b : Fin L,
        ((∑ k : Fin L, MB a k * MB b k : ℝ) : ℂ) =
          euclidProp2 hm (timeReflectTestFn (h a).1) (h b).1) ∧
      (∀ a b : Fin L,
        ((∑ k : Fin L, (MB a k * MB b k + MD a k * MD b k) : ℝ) : ℂ) =
          euclidProp2 hm (h a).1 (h b).1) := by
  let C : Matrix (Fin L) (Fin L) ℝ := fun a b => (euclidProp2 hm (h a).1 (h b).1).re
  let B : Matrix (Fin L) (Fin L) ℝ := fun a b => (euclidProp2 hm (timeReflectTestFn (h a).1) (h b).1).re
  let D : Matrix (Fin L) (Fin L) ℝ := C - B
  have hC_symm : C.IsSymm := by
    ext a b
    change (euclidProp2 hm (h b).1 (h a).1).re = (euclidProp2 hm (h a).1 (h b).1).re
    rw [euclidProp2_symm hm]
  have hB_symm : B.IsSymm := by
    ext a b
    change (euclidProp2 hm (timeReflectTestFn (h b).1) (h a).1).re =
      (euclidProp2 hm (timeReflectTestFn (h a).1) (h b).1).re
    rw [euclidProp2_timeReflect_swap hm, euclidProp2_symm hm]
  have hD_symm : D.IsSymm := by
    ext a b; dsimp only [D, Matrix.sub_apply, Matrix.transpose_apply]
    rw [show C b a = C a b from congr_fun (congr_fun hC_symm a) b,
      show B b a = B a b from congr_fun (congr_fun hB_symm a) b]
  have hlinL (c : Fin L → ℝ) (u : Fin L → TestFn4D) (g : TestFn4D) :
      euclidProp2 hm (∑ a : Fin L, (c a : ℂ) • u a) g =
        ∑ a : Fin L, (c a : ℂ) * euclidProp2 hm (u a) g := by
    have hsum (s : Finset (Fin L)) :
        euclidProp2 hm (∑ a ∈ s, (c a : ℂ) • u a) g =
          ∑ a ∈ s, (c a : ℂ) * euclidProp2 hm (u a) g := by
      classical
      induction s using Finset.induction_on with
      | empty =>
        have h0 : euclidProp2 hm 0 g = 0 := by
          have := euclidProp2_smul_left hm 0 0 g; simpa using this
        simpa using h0
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, euclidProp2_add_left, euclidProp2_smul_left, ih, Finset.sum_insert ha]
    exact hsum Finset.univ
  have hlinR (c : Fin L → ℝ) (u : TestFn4D) (v : Fin L → TestFn4D) :
      euclidProp2 hm u (∑ b : Fin L, (c b : ℂ) • v b) =
        ∑ b : Fin L, (c b : ℂ) * euclidProp2 hm u (v b) := by
    rw [euclidProp2_symm hm u, hlinL]
    exact Finset.sum_congr rfl fun b _ => by rw [euclidProp2_symm hm]
  have hRconj (a : Fin L) : conjTestFn (timeReflectTestFn (h a).1) = timeReflectTestFn (h a).1 := by
    ext x; change (starRingEnd ℂ) ((h a).1 (timeReflect4D x)) = (h a).1 (timeReflect4D x)
    have := congr_arg (fun g : TestFn4D => g (timeReflect4D x)) (hreal a)
    simpa [conjTestFn_apply] using this
  have hF_conj (c : Fin L → ℝ) :
      conjTestFn (∑ a : Fin L, (c a : ℂ) • (h a).1) = ∑ a : Fin L, (c a : ℂ) • (h a).1 := by
    ext x; change (starRingEnd ℂ) ((∑ a : Fin L, (c a : ℂ) • (h a).1) x) = _
    rw [_root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (starRingEnd ℂ) ((c a : ℂ) * (h a).1 x) = (c a : ℂ) * (h a).1 x
    rw [map_mul, Complex.conj_ofReal]
    have ha := congr_arg (fun g : TestFn4D => g x) (hreal a)
    simpa [conjTestFn_apply] using congr_arg ((c a : ℂ) * ·) ha
  have hB_psd : ∀ c : Fin L → ℝ, 0 ≤ dotProduct c (B *ᵥ c) := fun c => by
    let F : PosTestFn4D := ⟨∑ a : Fin L, (c a : ℂ) • (h a).1, fun x hx => by
      rw [_root_.sum_apply]
      exact Finset.sum_eq_zero fun a _ => by
        change (c a : ℂ) * (h a).1 x = 0; rw [(h a).2 x hx, mul_zero]⟩
    have hF_theta : thetaTestFn F.1 = timeReflectTestFn F.1 := by
      ext x; rw [thetaTestFn_apply, timeReflectTestFn_apply]
      have := congr_arg (fun g : TestFn4D => g (timeReflect4D x)) (hF_conj c)
      change (starRingEnd ℂ) (F.1 (timeReflect4D x)) = F.1 (timeReflect4D x)
      simpa [F, conjTestFn_apply] using this
    have hquad : ((dotProduct c (B *ᵥ c) : ℝ) : ℂ) = euclidProp2 hm (thetaTestFn F.1) F.1 := by
      rw [hF_theta]
      have htr : timeReflectTestFn F.1 = ∑ a : Fin L, (c a : ℂ) • timeReflectTestFn (h a).1 := by
        change timeReflectTestFn (∑ a : Fin L, (c a : ℂ) • (h a).1) = _
        rw [map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
      rw [htr, hlinL c (fun a => timeReflectTestFn (h a).1) F.1]
      have hR : ∀ a : Fin L, euclidProp2 hm (timeReflectTestFn (h a).1) F.1 =
          ∑ b : Fin L, (c b : ℂ) * euclidProp2 hm (timeReflectTestFn (h a).1) (h b).1 :=
        fun a => hlinR c _ (fun b => (h b).1)
      simp_rw [hR, Finset.mul_sum]
      simp only [dotProduct, Matrix.mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← euclidProp2_real_of_conj_eq hm (hRconj a) (hreal b)]; ring
    have hre : dotProduct c (B *ᵥ c) = (euclidProp2 hm (thetaTestFn F.1) F.1).re := by
      have := congr_arg Complex.re hquad; simpa using this
    rw [hre, euclidProp2_theta_eq_laplace hm F F, ← RCLike.re_eq_complex_re,
      ← integral_re (integrable_osLaplaceFourier_mul hm F F)]
    refine integral_nonneg fun p => ?_
    have hsq : star (osLaplaceFourier hm F p) * osLaplaceFourier hm F p =
        ((‖osLaplaceFourier hm F p‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]; exact_mod_cast (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] :
          osLaplaceFourier hm F p * (starRingEnd ℂ) (osLaplaceFourier hm F p) =
            ((‖osLaplaceFourier hm F p‖ ^ 2 : ℝ) : ℂ))
    rw [hsq, RCLike.re_eq_complex_re, Complex.ofReal_re]
    exact sq_nonneg _
  have hD_psd : ∀ c : Fin L → ℝ, 0 ≤ dotProduct c (D *ᵥ c) := fun c => by
    let F : TestFn4D := ∑ a : Fin L, (c a : ℂ) • (h a).1
    let G : TestFn4D := F - timeReflectTestFn F
    have hG_conj : conjTestFn G = G := by
      ext x
      change (starRingEnd ℂ) (F x - F (timeReflect4D x)) = F x - F (timeReflect4D x)
      rw [map_sub]
      have h1 := congr_arg (fun g : TestFn4D => g x) (hF_conj c)
      have h2 := congr_arg (fun g : TestFn4D => g (timeReflect4D x)) (hF_conj c)
      dsimp only [F]
      simpa [conjTestFn_apply] using congr_arg₂ (· - ·) h1 h2
    have hGG : euclidProp2 hm G G = 2 * (euclidProp2 hm F F - euclidProp2 hm (timeReflectTestFn F) F) := by
      dsimp only [G]
      rw [euclidProp2_sub_left, euclidProp2_sub_right, euclidProp2_sub_right,
        euclidProp2_timeReflect_both, euclidProp2_timeReflect_swap]
      ring
    have hquadD : ((dotProduct c (D *ᵥ c) : ℝ) : ℂ) =
        euclidProp2 hm F F - euclidProp2 hm (timeReflectTestFn F) F := by
      have htr : timeReflectTestFn F = ∑ a : Fin L, (c a : ℂ) • timeReflectTestFn (h a).1 := by
        dsimp only [F]; rw [map_sum]; exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
      rw [htr, hlinL c (fun a => (h a).1) F, hlinL c (fun a => timeReflectTestFn (h a).1) F]
      have hR1 : ∀ a : Fin L, euclidProp2 hm (h a).1 F =
          ∑ b : Fin L, (c b : ℂ) * euclidProp2 hm (h a).1 (h b).1 :=
        fun a => hlinR c _ (fun b => (h b).1)
      have hR2 : ∀ a : Fin L, euclidProp2 hm (timeReflectTestFn (h a).1) F =
          ∑ b : Fin L, (c b : ℂ) * euclidProp2 hm (timeReflectTestFn (h a).1) (h b).1 :=
        fun a => hlinR c _ (fun b => (h b).1)
      simp_rw [hR1, hR2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [dotProduct, Matrix.mulVec, D, Matrix.sub_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Complex.ofReal_sub]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← euclidProp2_real_of_conj_eq hm (hreal a) (hreal b),
        ← euclidProp2_real_of_conj_eq hm (hRconj a) (hreal b)]
      ring
    have hGG_nn : 0 ≤ (euclidProp2 hm G G).re := by
      have h1 : euclidProp2 hm G G = euclidProp2 hm (conjTestFn G) G := by rw [hG_conj]
      rw [h1]
      unfold euclidProp2
      rw [← RCLike.re_eq_complex_re, ← integral_re (integrable_euclidProp2_integrand hm (conjTestFn G) G)]
      refine integral_nonneg fun p => ?_
      have hc : euclidFourier1 (conjTestFn G) p = star (euclidFourier1 G (-p)) := by
        simpa using euclidFourier1_conj G (-p)
      rw [hc]
      have hmul : star (euclidFourier1 G (-p)) * euclidFourier1 G (-p) =
          ((‖euclidFourier1 G (-p)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm]; exact_mod_cast (by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] :
            euclidFourier1 G (-p) * (starRingEnd ℂ) (euclidFourier1 G (-p)) =
              ((‖euclidFourier1 G (-p)‖ ^ 2 : ℝ) : ℂ))
      rw [hmul, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
      exact mul_nonneg (sq_nonneg _) (euclidPropWeight_pos hm p).le
    have hre : 2 * dotProduct c (D *ᵥ c) = (euclidProp2 hm G G).re := by
      have := congr_arg Complex.re (hGG.trans (by rw [← hquadD]))
      simpa using this.symm
    linarith
  obtain ⟨MB, hMB⟩ := real_psd_sqrt_factor B hB_symm hB_psd
  obtain ⟨MD, hMD⟩ := real_psd_sqrt_factor D hD_symm hD_psd
  refine ⟨MB, MD, fun a b => ?_, fun a b => ?_⟩
  · have h1 : ∑ k : Fin L, MB a k * MB b k = B a b := by
      have := congr_fun (congr_fun hMB a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    rw [h1, ← euclidProp2_real_of_conj_eq hm (hRconj a) (hreal b)]
  · have h1 : ∑ k : Fin L, MB a k * MB b k = B a b := by
      have := congr_fun (congr_fun hMB a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    have h2 : ∑ k : Fin L, MD a k * MD b k = D a b := by
      have := congr_fun (congr_fun hMD a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    rw [Finset.sum_add_distrib, h1, h2]
    have h3 : B a b + D a b = C a b := by dsimp only [D, Matrix.sub_apply]; ring
    rw [h3, ← euclidProp2_real_of_conj_eq hm (hreal a) (hreal b)]

/-! ### Measure-Preserving 3-Block Splitting of Standard Gaussian Coordinates -/

def split3LTo (L : ℕ) (z : Fin (3 * L) → ℝ) :
    (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) :=
  (fun a => z ⟨a.1, by omega⟩,
   (fun a => z ⟨L + a.1, by omega⟩, fun a => z ⟨2 * L + a.1, by omega⟩))

def split3LInv (L : ℕ) (xyz : (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)))
    (r : Fin (3 * L)) : ℝ :=
  if h1 : r.1 < L then xyz.1 ⟨r.1, h1⟩
  else if h2 : r.1 < 2 * L then xyz.2.1 ⟨r.1 - L, by omega⟩
  else xyz.2.2 ⟨r.1 - 2 * L, by omega⟩

def split3LEquiv (L : ℕ) : (Fin (3 * L) → ℝ) ≃ᵐ (Fin L → ℝ) × ((Fin L → ℝ) × (Fin L → ℝ)) where
  toFun := split3LTo L
  invFun := split3LInv L
  left_inv z := funext fun r => by
    dsimp only [split3LTo, split3LInv]; split_ifs with h1 h2
    · rfl
    · exact congr_arg z (Fin.ext (by dsimp only; omega))
    · exact congr_arg z (Fin.ext (by dsimp only; omega))
  right_inv xyz := by
    refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_))
    · dsimp only [split3LTo, split3LInv]; rw [dif_pos a.isLt]
    · dsimp only [split3LTo, split3LInv]
      have h1 : ¬ L + a.1 < L := by omega
      have h2 : L + a.1 < 2 * L := by omega
      rw [dif_neg h1, dif_pos h2]
      exact congr_arg xyz.2.1 (Fin.ext (by dsimp only; omega))
    · dsimp only [split3LTo, split3LInv]
      have h1 : ¬ 2 * L + a.1 < L := by omega
      have h2 : ¬ 2 * L + a.1 < 2 * L := by omega
      rw [dif_neg h1, dif_neg h2]
      exact congr_arg xyz.2.2 (Fin.ext (by dsimp only; omega))
  measurable_toFun :=
    (measurable_pi_lambda _ fun a => measurable_pi_apply _).prodMk
      ((measurable_pi_lambda _ fun a => measurable_pi_apply _).prodMk
        (measurable_pi_lambda _ fun a => measurable_pi_apply _))
  measurable_invFun := measurable_pi_lambda _ fun r => by
    change Measurable fun c => split3LInv L c r
    unfold split3LInv; split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

def fin3LEquiv (L : ℕ) : Fin L ⊕ (Fin L ⊕ Fin L) ≃ Fin (3 * L) where
  toFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr (Sum.inl a) => ⟨L + a.1, by omega⟩
    | Sum.inr (Sum.inr a) => ⟨2 * L + a.1, by omega⟩
  invFun r :=
    if h1 : r.1 < L then Sum.inl ⟨r.1, h1⟩
    else if h2 : r.1 < 2 * L then Sum.inr (Sum.inl ⟨r.1 - L, by omega⟩)
    else Sum.inr (Sum.inr ⟨r.1 - 2 * L, by omega⟩)
  left_inv u := by
    rcases u with a | (a | a)
    · simp [a.isLt]
    · have h2 : L + a.1 < 2 * L := by omega
      simp [dif_pos h2]
    · have h1 : ¬ 2 * L + a.1 < L := by omega
      simp [dif_neg h1]
  right_inv r := by
    dsimp only; split_ifs with h1 h2
    · rfl
    · exact Fin.ext (by dsimp only; omega)
    · exact Fin.ext (by dsimp only; omega)

lemma sum_fin3L {L : ℕ} (g : Fin (3 * L) → ℂ) :
    (∑ r : Fin (3 * L), g r) =
      (∑ a : Fin L, g ⟨a.1, by omega⟩) +
      (∑ a : Fin L, g ⟨L + a.1, by omega⟩) +
      (∑ a : Fin L, g ⟨2 * L + a.1, by omega⟩) := by
  rw [← Equiv.sum_comp (fin3LEquiv L), Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

lemma measurePreserving_split3L (L : ℕ) :
    MeasurePreserving (split3LEquiv L) (stdGaussMeasure (3 * L))
      ((stdGaussMeasure L).prod ((stdGaussMeasure L).prod (stdGaussMeasure L))) := by
  have hinv : MeasurePreserving (split3LEquiv L).symm
      ((stdGaussMeasure L).prod ((stdGaussMeasure L).prod (stdGaussMeasure L)))
      (stdGaussMeasure (3 * L)) := by
    refine ⟨(split3LEquiv L).symm.measurable, ?_⟩
    unfold stdGaussMeasure; symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (split3LEquiv L).symm.measurable (MeasurableSet.univ_pi hs)]
    let s1 : Fin L → Set ℝ := fun a => s ⟨a.1, by omega⟩
    let s2 : Fin L → Set ℝ := fun a => s ⟨L + a.1, by omega⟩
    let s3 : Fin L → Set ℝ := fun a => s ⟨2 * L + a.1, by omega⟩
    have hpre : (split3LEquiv L).symm ⁻¹' Set.univ.pi s =
        (Set.univ.pi s1) ×ˢ ((Set.univ.pi s2) ×ˢ (Set.univ.pi s3)) := by
      ext ⟨x, y1, y2⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, s1, s2, s3]
      change (∀ r : Fin (3 * L), split3LInv L (x, y1, y2) r ∈ s r) ↔ _
      constructor
      · intro h
        refine ⟨fun a => by simpa [split3LInv, a.isLt] using h ⟨a.1, by omega⟩,
          fun a => ?_, fun a => ?_⟩
        · have := h ⟨L + a.1, by omega⟩
          have h1 : ¬ L + a.1 < L := by omega
          have h2 : L + a.1 < 2 * L := by omega
          simpa [split3LInv, dif_neg h1, dif_pos h2] using this
        · have := h ⟨2 * L + a.1, by omega⟩
          have h1 : ¬ 2 * L + a.1 < L := by omega
          have h2 : ¬ 2 * L + a.1 < 2 * L := by omega
          simpa [split3LInv, dif_neg h1, dif_neg h2] using this
      · rintro ⟨hx, hy1, hy2⟩ r
        dsimp only [split3LInv]; split_ifs with h1 h2
        · exact hx ⟨r.1, h1⟩
        · have := hy1 ⟨r.1 - L, by omega⟩
          have heq : (⟨L + (r.1 - L), by omega⟩ : Fin (3 * L)) = r := Fin.ext (by dsimp only; omega)
          rwa [heq] at this
        · have := hy2 ⟨r.1 - 2 * L, by omega⟩
          have heq : (⟨2 * L + (r.1 - 2 * L), by omega⟩ : Fin (3 * L)) = r := Fin.ext (by dsimp only; omega)
          rwa [heq] at this
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
    have hfin : (∏ r : Fin (3 * L), gaussianReal 0 1 (s r)) =
        (∏ a : Fin L, gaussianReal 0 1 (s1 a)) *
        ((∏ a : Fin L, gaussianReal 0 1 (s2 a)) * (∏ a : Fin L, gaussianReal 0 1 (s3 a))) := by
      rw [← Equiv.prod_comp (fin3LEquiv L), Fintype.prod_sum_type, Fintype.prod_sum_type]
      rfl
    exact hfin.symm
  exact hinv.symm (split3LEquiv L).symm

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
