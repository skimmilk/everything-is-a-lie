/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SU2HaarWeylIntegration
import EverythingIsALie.CompactLie.Classical.SU3Characters
import EverythingIsALie.Lie.Representations.SL3HarmonicIrreducibility
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# Compact `SU(3)` Haar-Measure Schur Lemma and Character Averaging

Equips every irreducible harmonic representation `SL3Harmonic p q` (`p, q : ℕ`) with its
finite-dimensional complex normed space structure, proves continuity of `su3GroupHarmonicRep p q`
and its character `groupChar (su3GroupHarmonicRep p q)` on `CompactSU 3`, differentiates eight
explicit 1-parameter subgroups of `CompactSU 3` at the identity to recover the full `sl₃(ℂ)`
Lie-algebra action, deduces compact `SU(3)` Schur's lemma from irreducibility of `SL3Harmonic p q`,
and proves the exact Haar-measure character averaging theorem:
`∫ U, groupChar (su3GroupHarmonicRep p q) U ∂μ = if p = 0 ∧ q = 0 then 1 else 0`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open MeasureTheory EverythingIsALie.Lie.SL3AllIrredsBridge
  EverythingIsALie.Lie.SL3HarmonicIrreducibility

noncomputable section

private abbrev pC (c : ℂ) : Poly6 := MvPolynomial.C c
private abbrev pX (v : Var6) : Poly6 := MvPolynomial.X v
private abbrev pD (v : Var6) : Derivation ℂ Poly6 Poly6 := MvPolynomial.pderiv v

/-! ### 1. Normed Space Structure and Continuity of `su3GroupHarmonicRep` and Its Character -/

private lemma harmonic_mem_biPolySub' {p q : ℕ} {P : Poly6} (hP : P ∈ SL3Harmonic p q) :
    P ∈ BiPolySub p q := by
  cases p with | zero => exact hP | succ _ => cases q with | zero => exact hP | succ _ => exact hP.1

private def harmonicToBiPoly (p q : ℕ) : SL3Harmonic p q →ₗ[ℂ] BiPolySub p q where
  toFun P := ⟨P.1, harmonic_mem_biPolySub' P.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def harmonicCoord (p q : ℕ) : SL3Harmonic p q →ₗ[ℂ] (Mon3 p × Mon3 q → ℂ) :=
  (biPolyEquiv p q).toLinearMap.comp (harmonicToBiPoly p q)

private lemma harmonicCoord_injective (p q : ℕ) : Function.Injective (harmonicCoord p q) :=
  (biPolyEquiv p q).injective.comp fun _ _ h => Subtype.ext (congrArg (fun Q : BiPolySub p q => Q.1) h)

/-- Finite-dimensional `NormedAddCommGroup` structure on `SL3Harmonic p q` induced by
monomial coordinates via `biPolyEquiv p q`. -/
instance instNormedAddCommGroupSL3Harmonic (p q : ℕ) : NormedAddCommGroup (SL3Harmonic p q) :=
  NormedAddCommGroup.induced (SL3Harmonic p q) (Mon3 p × Mon3 q → ℂ)
    (harmonicCoord p q).toAddMonoidHom (harmonicCoord_injective p q)

/-- Finite-dimensional `NormedSpace ℂ` structure on `SL3Harmonic p q`. -/
instance instNormedSpaceSL3Harmonic (p q : ℕ) : NormedSpace ℂ (SL3Harmonic p q) :=
  NormedSpace.induced ℂ (SL3Harmonic p q) (Mon3 p × Mon3 q → ℂ) (harmonicCoord p q)

private def biExp {p q : ℕ} (ab : Mon3 p × Mon3 q) : Var6 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun i => (ab.1.1 i).1) (fun i => (ab.2.1 i).1))

private lemma exists_linearFunctional_coeff_expansion {p q : ℕ} (ℓ : SL3Harmonic p q →ₗ[ℂ] ℂ) :
    ∃ c : Mon3 p × Mon3 q → ℂ, ∀ v : SL3Harmonic p q,
      ℓ v = ∑ ab : Mon3 p × Mon3 q, c ab * MvPolynomial.coeff (biExp ab) v.1 := by
  obtain ⟨r, hr⟩ := (harmonicCoord p q).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (harmonicCoord_injective p q))
  refine ⟨fun ab => ℓ (r (Pi.single ab 1)), fun v => ?_⟩
  have hrv : r (harmonicCoord p q v) = v := LinearMap.congr_fun hr v
  have hv : harmonicCoord p q v = ∑ ab : Mon3 p × Mon3 q,
      MvPolynomial.coeff (biExp ab) v.1 • Pi.single ab (1 : ℂ) := by
    ext cd; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  calc ℓ v = ℓ (r (harmonicCoord p q v)) := by rw [hrv]
    _ = ∑ ab : Mon3 p × Mon3 q, MvPolynomial.coeff (biExp ab) v.1 * ℓ (r (Pi.single ab 1)) := by
        rw [hv, map_sum, map_sum]
        exact Finset.sum_congr rfl fun ab _ => by rw [map_smul, map_smul, smul_eq_mul]
    _ = ∑ ab : Mon3 p × Mon3 q, ℓ (r (Pi.single ab 1)) * MvPolynomial.coeff (biExp ab) v.1 :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma coeff_su3PolyAut_X (U : Mat3) (v : Var6) (m : Var6 →₀ ℕ) :
    MvPolynomial.coeff m (su3PolyAut U (pX v)) = match v with
      | Sum.inl j => ∑ i : Fin 3, U i j * MvPolynomial.coeff m (pX (Sum.inl i))
      | Sum.inr j => ∑ i : Fin 3, star (U i j) * MvPolynomial.coeff m (pX (Sum.inr i)) := by
  rcases v with j | j <;> simp [su3PolyAut, pX, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]

private lemma continuous_mat3_entry (i j : Fin 3) : Continuous (fun U : Mat3 => U i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_coeff_su3PolyAut (P : Poly6) :
    ∀ m : Var6 →₀ ℕ, Continuous (fun U : Mat3 => MvPolynomial.coeff m (su3PolyAut U P)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro m
    have hconst : (fun U : Mat3 => MvPolynomial.coeff m (su3PolyAut U (pC a))) =
        fun _ => MvPolynomial.coeff m (pC a) := funext fun U => by simp [su3PolyAut, pC]
    rw [hconst]; exact continuous_const
  | add P₁ P₂ ih₁ ih₂ => intro m; simp_rw [map_add, MvPolynomial.coeff_add]; exact (ih₁ m).add (ih₂ m)
  | mul_X P₁ v ih₁ =>
    intro m; simp_rw [map_mul, MvPolynomial.coeff_mul]
    refine continuous_finsetSum _ fun x _ => (ih₁ x.1).mul ?_
    simp_rw [coeff_su3PolyAut_X]; rcases v with j | j
    · exact continuous_finsetSum _ fun i _ => (continuous_mat3_entry i j).mul continuous_const
    · exact continuous_finsetSum _ fun i _ => (continuous_star.comp (continuous_mat3_entry i j)).mul continuous_const

/-- Any linear functional composed with the `CompactSU 3` action on `SL3Harmonic p q` is continuous. -/
theorem continuous_su3GroupHarmonicRep_linearFunctional (p q : ℕ)
    (ℓ : SL3Harmonic p q →ₗ[ℂ] ℂ) (v : SL3Harmonic p q) :
    Continuous (fun U : CompactSU 3 => ℓ (su3GroupHarmonicRep p q U v)) := by
  obtain ⟨c, hc⟩ := exists_linearFunctional_coeff_expansion ℓ; simp_rw [hc]
  exact continuous_finsetSum _ fun ab _ => continuous_const.mul
    ((continuous_coeff_su3PolyAut v.1 (biExp ab)).comp continuous_subtype_val)

/-- Matrix entries of `su3GroupHarmonicRep p q` in any finite basis vary continuously on `CompactSU 3`. -/
theorem continuous_su3GroupHarmonicRep_matrix (p q : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ (SL3Harmonic p q)) :
    Continuous (fun U : CompactSU 3 => LinearMap.toMatrix b b (su3GroupHarmonicRep p q U)) :=
  continuous_pi fun i => continuous_pi fun j => by
    simpa [LinearMap.toMatrix_apply, Module.Basis.coord_apply] using
      continuous_su3GroupHarmonicRep_linearFunctional p q (b.coord i) (b j)

/-- Operator-norm continuity of `U ↦ LinearMap.toContinuousLinearMap (su3GroupHarmonicRep p q U)`. -/
theorem continuous_su3GroupHarmonicRep_clm (p q : ℕ) :
    Continuous (fun U : CompactSU 3 => LinearMap.toContinuousLinearMap (su3GroupHarmonicRep p q U)) := by
  let b := Module.finBasis ℂ (SL3Harmonic p q)
  let d := Module.finrank ℂ (SL3Harmonic p q)
  let e : (Fin d → Fin d → ℂ) →ₗ[ℂ] (SL3Harmonic p q →L[ℂ] SL3Harmonic p q) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap ((LinearMap.toMatrix b b).symm M)
      map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun v =>
        LinearMap.congr_fun (map_add (LinearMap.toMatrix b b).symm M₁ M₂) v
      map_smul' := fun c M => ContinuousLinearMap.ext fun v =>
        LinearMap.congr_fun (map_smul (LinearMap.toMatrix b b).symm c M) v }
  have hEq : (fun U : CompactSU 3 => LinearMap.toContinuousLinearMap (su3GroupHarmonicRep p q U)) =
      fun U => e (LinearMap.toMatrix b b (su3GroupHarmonicRep p q U)) := funext fun U => by simp [e]
  rw [hEq]; exact e.continuous_of_finiteDimensional.comp (continuous_su3GroupHarmonicRep_matrix p q b)

/-- Continuity of the irreducible `SU(3)` character `U ↦ χ_{p,q}(U)` on `CompactSU 3`. -/
theorem continuous_su3GroupChar (p q : ℕ) :
    Continuous (fun U : CompactSU 3 => groupChar (su3GroupHarmonicRep p q) U) := by
  let b := Module.finBasis ℂ (SL3Harmonic p q)
  have htr : (fun U : CompactSU 3 => groupChar (su3GroupHarmonicRep p q) U) =
      fun U => ∑ i, b.coord i (su3GroupHarmonicRep p q U (b i)) := funext fun U => by
    simp [groupChar, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, LinearMap.toMatrix_apply,
      Module.Basis.coord_apply]
  rw [htr]; exact continuous_finsetSum _ fun i _ =>
    continuous_su3GroupHarmonicRep_linearFunctional p q (b.coord i) (b i)

/-! ### 2. Eight Explicit 1-Parameter Subgroups of `CompactSU 3` and `sl₃(ℂ)` Derivatives -/

private lemma su3_mem_of_mul_star_and_det (M : Mat3) (hU : M * star M = 1) (hdet : M.det = 1) :
    M ∈ CompactSU 3 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; exact ⟨hU, hdet⟩

private def su3Block01 (a b : ℂ) (h : a * star a + b * star b = 1) : CompactSU 3 :=
  ⟨Matrix.of ![![a, b, 0], ![-star b, star a, 0], ![0, 0, 1]],
    su3_mem_of_mul_star_and_det _ (by
      rw [Complex.star_def] at h; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
        first | linear_combination h | ring)
      (by rw [Complex.star_def] at h; rw [Matrix.det_fin_three]; simp; linear_combination h)⟩

private def su3Block02 (a b : ℂ) (h : a * star a + b * star b = 1) : CompactSU 3 :=
  ⟨Matrix.of ![![a, 0, b], ![0, 1, 0], ![-star b, 0, star a]],
    su3_mem_of_mul_star_and_det _ (by
      rw [Complex.star_def] at h; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
        first | linear_combination h | ring)
      (by rw [Complex.star_def] at h; rw [Matrix.det_fin_three]; simp; linear_combination h)⟩

private def su3Block12 (a b : ℂ) (h : a * star a + b * star b = 1) : CompactSU 3 :=
  ⟨Matrix.of ![![1, 0, 0], ![0, a, b], ![0, -star b, star a]],
    su3_mem_of_mul_star_and_det _ (by
      rw [Complex.star_def] at h; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;>
        first | linear_combination h | ring)
      (by rw [Complex.star_def] at h; rw [Matrix.det_fin_three]; simp; linear_combination h)⟩

private lemma real_rot_norm (t : ℝ) :
    (Real.cos t : ℂ) * star (Real.cos t : ℂ) + (Real.sin t : ℂ) * star (Real.sin t : ℂ) = 1 := by
  simp only [Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq t] : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1)

private lemma imag_rot_norm (t : ℝ) :
    (Real.cos t : ℂ) * star (Real.cos t : ℂ) +
      (Complex.I * (Real.sin t : ℂ)) * star (Complex.I * (Real.sin t : ℂ)) = 1 := by
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hcs : (Real.cos t : ℂ) * (Real.cos t : ℂ) + (Real.sin t : ℂ) * (Real.sin t : ℂ) = 1 := by
    exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq t] : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1)
  linear_combination hcs - (Real.sin t : ℂ) ^ 2 * Complex.I_sq

/-- Real `SO(2)` rotations in the `(0, 1)`, `(0, 2)`, and `(1, 2)` blocks of `CompactSU 3`. -/
def su3Rot01 (t : ℝ) : CompactSU 3 := su3Block01 (Real.cos t) (Real.sin t) (real_rot_norm t)
def su3Rot02 (t : ℝ) : CompactSU 3 := su3Block02 (Real.cos t) (Real.sin t) (real_rot_norm t)
def su3Rot12 (t : ℝ) : CompactSU 3 := su3Block12 (Real.cos t) (Real.sin t) (real_rot_norm t)

/-- Imaginary `SU(2)` rotations in the `(0, 1)`, `(0, 2)`, and `(1, 2)` blocks of `CompactSU 3`. -/
def su3IRot01 (t : ℝ) : CompactSU 3 := su3Block01 (Real.cos t) (Complex.I * Real.sin t) (imag_rot_norm t)
def su3IRot02 (t : ℝ) : CompactSU 3 := su3Block02 (Real.cos t) (Complex.I * Real.sin t) (imag_rot_norm t)
def su3IRot12 (t : ℝ) : CompactSU 3 := su3Block12 (Real.cos t) (Complex.I * Real.sin t) (imag_rot_norm t)

private def mkSL3 (M : Mat3) (htr : Matrix.trace M = 0) : SL3 := ⟨M, htr⟩
private def genR01 : SL3 := mkSL3 (Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]) (by simp [Matrix.trace, Fin.sum_univ_three])
private def genR02 : SL3 := mkSL3 (Matrix.of ![![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]]) (by simp [Matrix.trace, Fin.sum_univ_three])
private def genR12 : SL3 := mkSL3 (Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]]) (by simp [Matrix.trace, Fin.sum_univ_three])
private def genI01 : SL3 := mkSL3 (Matrix.of ![![0, Complex.I, 0], ![Complex.I, 0, 0], ![0, 0, 0]]) (by simp [Matrix.trace, Fin.sum_univ_three])
private def genI02 : SL3 := mkSL3 (Matrix.of ![![0, 0, Complex.I], ![0, 0, 0], ![Complex.I, 0, 0]]) (by simp [Matrix.trace, Fin.sum_univ_three])
private def genI12 : SL3 := mkSL3 (Matrix.of ![![0, 0, 0], ![0, 0, Complex.I], ![0, Complex.I, 0]]) (by simp [Matrix.trace, Fin.sum_univ_three])
private def genH02 : SL3 := mkSL3 (Matrix.of ![![Complex.I, 0, 0], ![0, 0, 0], ![0, 0, -Complex.I]]) (by simp [Matrix.trace, Fin.sum_univ_three])
private def genH12 : SL3 := mkSL3 (Matrix.of ![![0, 0, 0], ![0, Complex.I, 0], ![0, 0, -Complex.I]]) (by simp [Matrix.trace, Fin.sum_univ_three])

private lemma hasDerivAt_star_complex {f : ℝ → ℂ} {a : ℂ} (hf : HasDerivAt f a 0) :
    HasDerivAt (fun t : ℝ => star (f t)) (star a) 0 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hf
private lemma hasDerivAt_ofReal_cos_zero : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) 0 0 := by
  simpa using (Real.hasDerivAt_cos 0).ofReal_comp
private lemma hasDerivAt_ofReal_sin_zero : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) 1 0 := by
  simpa using (Real.hasDerivAt_sin 0).ofReal_comp
private lemma hasDerivAt_star_cos_zero : HasDerivAt (fun t : ℝ => star (Real.cos t : ℂ)) 0 0 := by
  simpa using hasDerivAt_star_complex hasDerivAt_ofReal_cos_zero
private lemma hasDerivAt_neg_star_sin_zero : HasDerivAt (fun t : ℝ => -star (Real.sin t : ℂ)) (-1) 0 := by
  simpa using (hasDerivAt_star_complex hasDerivAt_ofReal_sin_zero).fun_neg
private lemma hasDerivAt_I_mul_sin_zero : HasDerivAt (fun t : ℝ => Complex.I * (Real.sin t : ℂ)) Complex.I 0 := by
  simpa using hasDerivAt_ofReal_sin_zero.const_mul Complex.I
private lemma hasDerivAt_neg_star_I_mul_sin_zero :
    HasDerivAt (fun t : ℝ => -star (Complex.I * (Real.sin t : ℂ))) Complex.I 0 := by
  simpa [Complex.star_def, Complex.conj_I] using (hasDerivAt_star_complex hasDerivAt_I_mul_sin_zero).fun_neg
private lemma hasDerivAt_exp_I_zero : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
  simpa using h1.cexp
private lemma hasDerivAt_exp_neg_I_zero :
    HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) * Complex.I))) (-Complex.I) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => -((t : ℂ) * Complex.I)) (-Complex.I) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).fun_neg
  simpa using h1.cexp

private lemma deriv_sum_apply' {ι : Type*} (s : Finset ι) (f : ι → Derivation ℂ Poly6 Poly6) (P : Poly6) :
    (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := by
  classical induction s using Finset.induction with | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma gl3Deriv_apply' (X : Mat3) (P : Poly6) :
    gl3Deriv X P = ∑ i : Fin 3, ∑ j : Fin 3,
      X i j • (pX (Sum.inl i) * pD (Sum.inl j) P - pX (Sum.inr j) * pD (Sum.inr i) P) := by
  unfold gl3Deriv; simp_rw [deriv_sum_apply']
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]; ring

private lemma gl3Deriv_X_inl' (X : Mat3) (k : Fin 3) :
    gl3Deriv X (pX (Sum.inl k)) = ∑ i : Fin 3, X i k • pX (Sum.inl i) := by
  rw [gl3Deriv_apply']; exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_eq_single k (fun j _ hjk => by simp [pX, pD, MvPolynomial.pderiv_X, hjk.symm])
      (fun h => absurd (Finset.mem_univ _) h)]; simp [pX, pD, MvPolynomial.pderiv_X]

private lemma gl3Deriv_X_inr' (X : Mat3) (k : Fin 3) :
    gl3Deriv X (pX (Sum.inr k)) = -∑ j : Fin 3, X k j • pX (Sum.inr j) := by
  rw [gl3Deriv_apply', ← Finset.sum_neg_distrib, Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.sum_eq_single k (fun i _ hik => by simp [pX, pD, MvPolynomial.pderiv_X, hik.symm])
      (fun h => absurd (Finset.mem_univ _) h)]; simp [pX, pD, MvPolynomial.pderiv_X]

/-- Differentiating any smooth `SU(3)` path `γ` with `γ 0 = 1` and skew-Hermitian tangent `X`
yields the exact `gl3Deriv X` action on every polynomial coefficient. -/
private lemma hasDerivAt_coeff_su3PolyAut {γ : ℝ → Mat3} {X : Mat3}
    (h0 : γ 0 = 1) (hskew : ∀ i j, star (X i j) = -X j i)
    (hderiv : ∀ i j, HasDerivAt (fun t : ℝ => γ t i j) (X i j) 0) (P : Poly6) :
    ∀ m : Var6 →₀ ℕ,
      HasDerivAt (fun t : ℝ => MvPolynomial.coeff m (su3PolyAut (γ t) P))
        (MvPolynomial.coeff m (gl3Deriv X P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    intro m
    have hconst : (fun t : ℝ => MvPolynomial.coeff m (su3PolyAut (γ t) (pC a))) =
        fun _ => MvPolynomial.coeff m (pC a) := funext fun t => by simp [su3PolyAut, pC]
    rw [hconst, show gl3Deriv X (pC a) = 0 from by simp [pC], MvPolynomial.coeff_zero]
    exact hasDerivAt_const (0 : ℝ) _
  | add P₁ P₂ ih₁ ih₂ => intro m; simp_rw [map_add, MvPolynomial.coeff_add]; exact (ih₁ m).add (ih₂ m)
  | mul_X P₁ v ih₁ =>
    intro m
    have hX : ∀ k : Var6 →₀ ℕ, HasDerivAt (fun t : ℝ => MvPolynomial.coeff k (su3PolyAut (γ t) (pX v)))
        (MvPolynomial.coeff k (gl3Deriv X (pX v))) 0 := fun k => by
      simp_rw [coeff_su3PolyAut_X]; rcases v with j | j
      · rw [gl3Deriv_X_inl', MvPolynomial.coeff_sum]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
          simpa [MvPolynomial.coeff_smul, smul_eq_mul] using (hderiv i j).mul_const (MvPolynomial.coeff k (pX (Sum.inl i)))
      · rw [gl3Deriv_X_inr', MvPolynomial.coeff_neg, MvPolynomial.coeff_sum, ← Finset.sum_neg_distrib]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => by
          have hs := (hasDerivAt_star_complex (hderiv i j)).mul_const (MvPolynomial.coeff k (pX (Sum.inr i)))
          rw [hskew i j] at hs; simpa [MvPolynomial.coeff_smul, smul_eq_mul, neg_mul] using hs
    simp_rw [map_mul, MvPolynomial.coeff_mul]
    have hprod := HasDerivAt.fun_sum (u := Finset.antidiagonal m) fun x _ => (ih₁ x.1).fun_mul (hX x.2)
    have hder : (∑ x ∈ Finset.antidiagonal m,
        (MvPolynomial.coeff x.1 (gl3Deriv X P₁) * MvPolynomial.coeff x.2 (su3PolyAut (γ 0) (pX v)) +
         MvPolynomial.coeff x.1 (su3PolyAut (γ 0) P₁) * MvPolynomial.coeff x.2 (gl3Deriv X (pX v)))) =
        MvPolynomial.coeff m (gl3Deriv X (P₁ * pX v)) := by
      rw [h0, su3PolyAut_one, AlgHom.id_apply, AlgHom.id_apply, Finset.sum_add_distrib,
        ← MvPolynomial.coeff_mul, ← MvPolynomial.coeff_mul, ← MvPolynomial.coeff_add,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (MvPolynomial.X v)]
    rwa [hder] at hprod

private lemma commute_sl3_of_path {p q : ℕ} (T : Module.End ℂ (SL3Harmonic p q))
    (γ : ℝ → CompactSU 3) (X : SL3) (h0 : (γ 0).1 = 1) (hskew : ∀ i j, star (X.1 i j) = -X.1 j i)
    (hderiv : ∀ i j, HasDerivAt (fun t : ℝ => (γ t).1 i j) (X.1 i j) 0)
    (hcomm : ∀ t : ℝ, T.comp (su3GroupHarmonicRep p q (γ t)) = (su3GroupHarmonicRep p q (γ t)).comp T) :
    T.comp (sl3HarmonicRep p q X) = (sl3HarmonicRep p q X).comp T := by
  apply LinearMap.ext; intro v; apply Subtype.ext; apply MvPolynomial.ext; intro m
  let ℓ : SL3Harmonic p q →ₗ[ℂ] ℂ :=
    { toFun := fun w => MvPolynomial.coeff m (T w).1, map_add' := fun _ _ => by simp [map_add],
      map_smul' := fun _ _ => by simp [map_smul] }
  obtain ⟨c, hc⟩ := exists_linearFunctional_coeff_expansion ℓ
  have hL : HasDerivAt (fun t : ℝ => ℓ (su3GroupHarmonicRep p q (γ t) v)) (ℓ (sl3HarmonicRep p q X v)) 0 := by
    simp_rw [hc]; exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Mon3 p × Mon3 q))) fun ab _ =>
      (hasDerivAt_coeff_su3PolyAut h0 hskew hderiv v.1 (biExp ab)).const_mul (c ab)
  have hR := hasDerivAt_coeff_su3PolyAut h0 hskew hderiv (T v).1 m
  have hfun : (fun t : ℝ => ℓ (su3GroupHarmonicRep p q (γ t) v)) =
      fun t => MvPolynomial.coeff m (su3PolyAut (γ t).1 (T v).1) := funext fun t =>
    congrArg (fun w : SL3Harmonic p q => MvPolynomial.coeff m w.1) (LinearMap.congr_fun (hcomm t) v)
  rw [hfun] at hL; exact hL.unique hR

private lemma sl3_decomp_eight (X : SL3) :
    X = (-Complex.I * X.1 0 0) • genH02 + (-Complex.I * X.1 1 1) • genH12 +
        ((X.1 0 1 - X.1 1 0) / 2) • genR01 + (-Complex.I * (X.1 0 1 + X.1 1 0) / 2) • genI01 +
        ((X.1 0 2 - X.1 2 0) / 2) • genR02 + (-Complex.I * (X.1 0 2 + X.1 2 0) / 2) • genI02 +
        ((X.1 1 2 - X.1 2 1) / 2) • genR12 + (-Complex.I * (X.1 1 2 + X.1 2 1) / 2) • genI12 := by
  have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 = 0 := by
    simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp X.2
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [genH02, genH12, genR01, genR02, genR12, genI01, genI02, genI12, mkSL3]
  · linear_combination (X.1 0 0) * Complex.I_sq
  · linear_combination ((X.1 0 1 + X.1 1 0) / 2) * Complex.I_sq
  · linear_combination ((X.1 0 2 + X.1 2 0) / 2) * Complex.I_sq
  · linear_combination ((X.1 0 1 + X.1 1 0) / 2) * Complex.I_sq
  · linear_combination (X.1 1 1) * Complex.I_sq
  · linear_combination ((X.1 1 2 + X.1 2 1) / 2) * Complex.I_sq
  · linear_combination ((X.1 0 2 + X.1 2 0) / 2) * Complex.I_sq
  · linear_combination ((X.1 1 2 + X.1 2 1) / 2) * Complex.I_sq
  · linear_combination -(X.1 0 0 + X.1 1 1) * Complex.I_sq + htr

/-- Any `CompactSU 3`-equivariant endomorphism of `SL3Harmonic p q` is `sl₃(ℂ)`-equivariant. -/
theorem commute_sl3_of_commute_su3 (p q : ℕ) (T : Module.End ℂ (SL3Harmonic p q))
    (hcomm : ∀ U : CompactSU 3, T.comp (su3GroupHarmonicRep p q U) = (su3GroupHarmonicRep p q U).comp T)
    (X : SL3) : T.comp (sl3HarmonicRep p q X) = (sl3HarmonicRep p q X).comp T := by
  have hR01 := commute_sl3_of_path T su3Rot01 genR01
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot01, su3Block01])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [genR01, mkSL3])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp only [su3Rot01, su3Block01, genR01, mkSL3, Matrix.of_apply] <;>
      first | exact hasDerivAt_ofReal_cos_zero | exact hasDerivAt_ofReal_sin_zero
            | exact hasDerivAt_star_cos_zero | exact hasDerivAt_neg_star_sin_zero | exact hasDerivAt_const (0 : ℝ) _)
    (fun t => hcomm (su3Rot01 t))
  have hR02 := commute_sl3_of_path T su3Rot02 genR02
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot02, su3Block02])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [genR02, mkSL3])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp only [su3Rot02, su3Block02, genR02, mkSL3, Matrix.of_apply] <;>
      first | exact hasDerivAt_ofReal_cos_zero | exact hasDerivAt_ofReal_sin_zero
            | exact hasDerivAt_star_cos_zero | exact hasDerivAt_neg_star_sin_zero | exact hasDerivAt_const (0 : ℝ) _)
    (fun t => hcomm (su3Rot02 t))
  have hR12 := commute_sl3_of_path T su3Rot12 genR12
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [su3Rot12, su3Block12])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [genR12, mkSL3])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp only [su3Rot12, su3Block12, genR12, mkSL3, Matrix.of_apply] <;>
      first | exact hasDerivAt_ofReal_cos_zero | exact hasDerivAt_ofReal_sin_zero
            | exact hasDerivAt_star_cos_zero | exact hasDerivAt_neg_star_sin_zero | exact hasDerivAt_const (0 : ℝ) _)
    (fun t => hcomm (su3Rot12 t))
  have hI01 := commute_sl3_of_path T su3IRot01 genI01
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [su3IRot01, su3Block01])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [genI01, mkSL3, Complex.conj_I])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp only [su3IRot01, su3Block01, genI01, mkSL3, Matrix.of_apply] <;>
      first | exact hasDerivAt_ofReal_cos_zero | exact hasDerivAt_I_mul_sin_zero
            | exact hasDerivAt_star_cos_zero | exact hasDerivAt_neg_star_I_mul_sin_zero | exact hasDerivAt_const (0 : ℝ) _)
    (fun t => hcomm (su3IRot01 t))
  have hI02 := commute_sl3_of_path T su3IRot02 genI02
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [su3IRot02, su3Block02])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [genI02, mkSL3, Complex.conj_I])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp only [su3IRot02, su3Block02, genI02, mkSL3, Matrix.of_apply] <;>
      first | exact hasDerivAt_ofReal_cos_zero | exact hasDerivAt_I_mul_sin_zero
            | exact hasDerivAt_star_cos_zero | exact hasDerivAt_neg_star_I_mul_sin_zero | exact hasDerivAt_const (0 : ℝ) _)
    (fun t => hcomm (su3IRot02 t))
  have hI12 := commute_sl3_of_path T su3IRot12 genI12
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [su3IRot12, su3Block12])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [genI12, mkSL3, Complex.conj_I])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp only [su3IRot12, su3Block12, genI12, mkSL3, Matrix.of_apply] <;>
      first | exact hasDerivAt_ofReal_cos_zero | exact hasDerivAt_I_mul_sin_zero
            | exact hasDerivAt_star_cos_zero | exact hasDerivAt_neg_star_I_mul_sin_zero | exact hasDerivAt_const (0 : ℝ) _)
    (fun t => hcomm (su3IRot12 t))
  have hH02 := commute_sl3_of_path T (fun t => su3Torus t 0) genH02 (by rw [su3Torus_zero]; rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [genH02, mkSL3, Complex.conj_I])
    (fun i j => by fin_cases i <;> fin_cases j <;>
      simp only [su3Torus, su3TorusDiag, genH02, mkSL3, Matrix.diagonal_apply, Matrix.of_apply, add_zero, ↓reduceIte] <;>
      first | exact hasDerivAt_exp_I_zero | exact hasDerivAt_exp_neg_I_zero | exact hasDerivAt_const (0 : ℝ) _)
    (fun t => hcomm (su3Torus t 0))
  have hH12 := commute_sl3_of_path T (fun t => su3Torus 0 t) genH12 (by rw [su3Torus_zero]; rfl)
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [genH12, mkSL3, Complex.conj_I])
    (fun i j => by fin_cases i <;> fin_cases j <;>
      simp only [su3Torus, su3TorusDiag, genH12, mkSL3, Matrix.diagonal_apply, Matrix.of_apply, zero_add, ↓reduceIte] <;>
      first | exact hasDerivAt_exp_I_zero | exact hasDerivAt_exp_neg_I_zero | exact hasDerivAt_const (0 : ℝ) _)
    (fun t => hcomm (su3Torus 0 t))
  rw [sl3_decomp_eight X]
  simp only [map_add, map_smul, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, hH02, hH12, hR01, hR02, hR12, hI01, hI02, hI12]

/-! ### 3. Compact `SU(3)` Group Schur's Lemma on `SL3Harmonic p q` -/

/-- **Group Schur's Lemma for Compact `SU(3)`:** every `SU(3)`-equivariant endomorphism of
`SL3Harmonic p q` is a complex scalar multiple of the identity. -/
theorem su3GroupHarmonicRep_schur (p q : ℕ) (P : Module.End ℂ (SL3Harmonic p q))
    (hcomm : ∀ U : CompactSU 3, P.comp (su3GroupHarmonicRep p q U) = (su3GroupHarmonicRep p q U).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have hsl3 : ∀ X : SL3, ∀ v : SL3Harmonic p q, P ⁅X, v⁆ = ⁅X, P v⁆ := fun X v =>
    LinearMap.congr_fun (commute_sl3_of_commute_su3 p q P hcomm X) v
  have h01 : ⁅sl3E01, P (hwVec p q)⁆ = 0 := by rw [← hsl3, (hwVec_annihilated_by_posRoots p q).1, map_zero]
  have h12 : ⁅sl3E12, P (hwVec p q)⁆ = 0 := by rw [← hsl3, (hwVec_annihilated_by_posRoots p q).2.1, map_zero]
  obtain ⟨c, hc⟩ := harmonic_hwVec_unique p q (P (hwVec p q)) h01 h12; refine ⟨c, ?_⟩
  let Q : Module.End ℂ (SL3Harmonic p q) := P - c • LinearMap.id
  let K : LieSubmodule ℂ SL3 (SL3Harmonic p q) :=
    { toSubmodule := LinearMap.ker Q
      lie_mem := fun {X v} hv => by
        change Q v = 0 at hv; change Q ⁅X, v⁆ = 0
        have hQ : Q ⁅X, v⁆ = ⁅X, Q v⁆ := by
          simp only [Q, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hsl3]
          rw [lie_sub, (sl3HarmonicLieModule p q).lie_smul]
        rw [hQ, hv, lie_zero] }
  have hhwK : hwVec p q ∈ K := by change Q (hwVec p q) = 0; simp [Q, hc]
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hbot =>
    hwVec_ne_zero p q (by rwa [hbot, LieSubmodule.mem_bot] at hhwK)
  exact LinearMap.ext fun v => sub_eq_zero.mp (by rw [hKtop]; trivial : v ∈ K)

/-! ### 4. Haar-Measure Character Averaging on `CompactSU 3` -/

/-- Explicit action of the maximal torus `su3Torus θ₁ θ₂` on the highest-weight vector `z₀^p w₂^q`. -/
theorem su3GroupHarmonicRep_hwVec_torus (p q : ℕ) (θ₁ θ₂ : ℝ) :
    su3GroupHarmonicRep p q (su3Torus θ₁ θ₂) (hwVec p q) =
      Complex.exp (((((p + q : ℕ) : ℂ) * (θ₁ : ℂ) + (q : ℂ) * (θ₂ : ℂ)) * Complex.I)) • hwVec p q := by
  apply Subtype.ext; change su3PolyAut (su3Torus θ₁ θ₂).1 (hwPoly p q) = _
  rw [hwPoly_eq_X_pow, map_mul, map_pow, map_pow]
  have hz0 : su3PolyAut (su3Torus θ₁ θ₂).1 (pX (Sum.inl 0)) =
      pC (Complex.exp ((θ₁ : ℂ) * Complex.I)) * pX (Sum.inl 0) := by
    simp [su3PolyAut, su3Torus, su3TorusDiag, pC, pX, Fin.sum_univ_three]
  have hw2 : su3PolyAut (su3Torus θ₁ θ₂).1 (pX (Sum.inr 2)) =
      pC (Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) * pX (Sum.inr 2) := by
    simp only [su3PolyAut, su3Torus, su3TorusDiag, pC, pX, MvPolynomial.aeval_X, Fin.sum_univ_three,
      Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val, map_zero,
      zero_mul, zero_add, Complex.star_def]
    rw [← Complex.exp_conj]; simp [Complex.conj_I]
  change (su3PolyAut (su3Torus θ₁ θ₂).1 (pX (Sum.inl 0))) ^ p *
      (su3PolyAut (su3Torus θ₁ θ₂).1 (pX (Sum.inr 2))) ^ q = _
  rw [hz0, hw2, mul_pow, mul_pow, ← map_pow, ← map_pow]
  have hmul : pC (Complex.exp ((θ₁ : ℂ) * Complex.I) ^ p) * pX (Sum.inl 0) ^ p *
      (pC (Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) ^ q) * pX (Sum.inr 2) ^ q) =
      pC (Complex.exp ((θ₁ : ℂ) * Complex.I) ^ p * Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) ^ q) *
        (pX (Sum.inl 0) ^ p * pX (Sum.inr 2) ^ q) := by simp only [pC, map_mul]; ring
  rw [hmul, ← MvPolynomial.smul_eq_C_mul]; change _ = _ • hwPoly p q; rw [hwPoly_eq_X_pow]
  congr 1; rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring

/-- For `(p, q) ≠ (0, 0)`, the torus element `su3Torus (π / (p + q)) 0` acts as `-1` on `hwVec p q`. -/
theorem su3GroupHarmonicRep_hwVec_neg_one {p q : ℕ} (hne : ¬(p = 0 ∧ q = 0)) :
    su3GroupHarmonicRep p q (su3Torus (Real.pi / ((p + q : ℕ) : ℝ)) 0) (hwVec p q) = (-1 : ℂ) • hwVec p q := by
  have hpq : (p : ℂ) + (q : ℂ) ≠ 0 := by exact_mod_cast (show p + q ≠ 0 by omega)
  rw [su3GroupHarmonicRep_hwVec_torus]
  rw [show ((((p + q : ℕ) : ℂ) * ((Real.pi / ((p + q : ℕ) : ℝ) : ℝ) : ℂ) + (q : ℂ) * ((0 : ℝ) : ℂ)) * Complex.I) =
      Real.pi * Complex.I by push_cast; field_simp [hpq]; ring, Complex.exp_pi_mul_I]

/-- For `(p, q) ≠ (0, 0)`, `su3GroupHarmonicRep p q` is a nontrivial representation of `CompactSU 3`. -/
theorem su3GroupHarmonicRep_ne_id {p q : ℕ} (hne : ¬(p = 0 ∧ q = 0)) :
    ∃ h : CompactSU 3, su3GroupHarmonicRep p q h ≠ LinearMap.id := by
  refine ⟨su3Torus (Real.pi / ((p + q : ℕ) : ℝ)) 0, fun hid => ?_⟩
  have h1 := LinearMap.congr_fun hid (hwVec p q)
  rw [su3GroupHarmonicRep_hwVec_neg_one hne, LinearMap.id_apply] at h1
  have h2 : (2 : ℂ) • hwVec p q = 0 := by rw [show (2 : ℂ) = 1 - (-1) by norm_num, sub_smul, one_smul, h1, sub_self]
  exact hwVec_ne_zero p q ((smul_eq_zero.mp h2).resolve_left (by norm_num))

private lemma su3GroupHarmonicRep_trivial (U : CompactSU 3) : su3GroupHarmonicRep 0 0 U = LinearMap.id := by
  apply LinearMap.ext; intro P; apply Subtype.ext; change su3PolyAut U.1 P.1 = P.1
  have hP0 : P.1 = pC (MvPolynomial.coeff 0 P.1) := by
    apply MvPolynomial.ext; intro m; rw [pC, MvPolynomial.coeff_C]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg (Ne.symm hm)]; by_contra hne
      have hdeg := P.2 m (MvPolynomial.mem_support_iff.mpr hne)
      exact hm (Finsupp.ext fun v => by rcases v with i | i <;> fin_cases i <;> (have := hdeg.1; have := hdeg.2; dsimp at *; omega))
  rw [hP0]; simp [su3PolyAut, pC]

/-- **Haar-Measure Character Averaging Theorem for Compact `SU(3)`:**
for any bi-invariant Haar probability measure `μ` on `CompactSU 3` and all `(p, q) ∈ ℕ²`,
`∫ U, χ_{p,q}(U) ∂μ = 1` if `(p, q) = (0, 0)` and `0` otherwise. -/
theorem su3_haar_integral_char (p q : ℕ) (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ] :
    ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep p q) U ∂μ =
      if p = 0 ∧ q = 0 then 1 else 0 := by
  by_cases h00 : p = 0 ∧ q = 0
  · obtain ⟨rfl, rfl⟩ := h00; rw [if_pos ⟨rfl, rfl⟩]
    have hconst : (fun U : CompactSU 3 => groupChar (su3GroupHarmonicRep 0 0) U) = fun _ => 1 :=
      funext fun U => by rw [groupChar, su3GroupHarmonicRep_trivial U, LinearMap.trace_id, (sl3Harmonic_weyl_dimension 0 0).1]; norm_num
    rw [hconst, integral_const, probReal_univ, one_smul]
  · rw [if_neg h00]
    let ρ : CompactSU 3 → (SL3Harmonic p q →L[ℂ] SL3Harmonic p q) :=
      fun U => LinearMap.toContinuousLinearMap (su3GroupHarmonicRep p q U)
    have hρ_int : Integrable ρ μ :=
      (continuous_su3GroupHarmonicRep_clm p q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let Pclm : SL3Harmonic p q →L[ℂ] SL3Harmonic p q := ∫ U : CompactSU 3, ρ U ∂μ
    have hleft : ∀ h : CompactSU 3, (su3GroupHarmonicRep p q h).comp Pclm.toLinearMap = Pclm.toLinearMap := fun h => by
      let L := ContinuousLinearMap.compL ℂ (SL3Harmonic p q) (SL3Harmonic p q) (SL3Harmonic p q) (ρ h)
      have hL_eq : (fun U : CompactSU 3 => L (ρ U)) = fun U => ρ (h * U) := funext fun U => by ext v; simp [L, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← L.integral_comp_comm hρ_int, hL_eq, integral_mul_left_eq_self ρ h] : L Pclm = Pclm)
    have hright : ∀ h : CompactSU 3, Pclm.toLinearMap.comp (su3GroupHarmonicRep p q h) = Pclm.toLinearMap := fun h => by
      let R := (ContinuousLinearMap.compL ℂ (SL3Harmonic p q) (SL3Harmonic p q) (SL3Harmonic p q)).flip (ρ h)
      have hR_eq : (fun U : CompactSU 3 => R (ρ U)) = fun U => ρ (U * h) := funext fun U => by ext v; simp [R, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap
        (by rw [← R.integral_comp_comm hρ_int, hR_eq, integral_mul_right_eq_self ρ h] : R Pclm = Pclm)
    obtain ⟨c, hc⟩ := su3GroupHarmonicRep_schur p q Pclm.toLinearMap fun h => by rw [hright h, hleft h]
    have hc0 : c = 0 := by
      let h₀ : CompactSU 3 := su3Torus (Real.pi / ((p + q : ℕ) : ℝ)) 0
      have heq := LinearMap.congr_fun (hleft h₀) (hwVec p q); rw [hc] at heq
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, h₀,
        su3GroupHarmonicRep_hwVec_neg_one h00, smul_smul] at heq
      have h2 : (2 * c) • hwVec p q = 0 := by
        have hsub := sub_eq_zero.mpr heq
        rw [← sub_smul, show c * -1 - c = -(2 * c) by ring, neg_smul, neg_eq_zero] at hsub; exact hsub
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (hwVec_ne_zero p q))).resolve_left (by norm_num)
    let trL : (SL3Harmonic p q →L[ℂ] SL3Harmonic p q) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (SL3Harmonic p q)).comp (ContinuousLinearMap.coeLM ℂ))
    have htr_int : ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep p q) U ∂μ = trL Pclm := by
      simpa [trL, groupChar, ρ] using trL.integral_comp_comm hρ_int
    rw [htr_int]; change LinearMap.trace ℂ (SL3Harmonic p q) Pclm.toLinearMap = 0; rw [hc, hc0, zero_smul, map_zero]

/-! ### 5. Sanity Checks and Master Summary Theorem -/

/-- Sanity checks: Haar character averages on the trivial (`1 = V(0,0)`), fundamental
(`3 = V(1,0)`), antifundamental (`3̄ = V(0,1)`), and adjoint (`8 = V(1,1)`) representations. -/
theorem su3_haar_schur_sanity (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ] :
    ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 0 0) U ∂μ = 1 ∧
    ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 0) U ∂μ = 0 ∧
    ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 0 1) U ∂μ = 0 ∧
    ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep 1 1) U ∂μ = 0 :=
  ⟨by rw [su3_haar_integral_char]; simp, by rw [su3_haar_integral_char]; simp,
   by rw [su3_haar_integral_char]; simp, by rw [su3_haar_integral_char]; simp⟩

/-- Master theorem for compact `SU(3)` Haar-measure Schur's lemma and character averaging:
continuity of `su3GroupHarmonicRep p q` and its character, group Schur's lemma via the eight
1-parameter `SU(3)` subgroups and `sl₃(ℂ)` irreducibility, and exact Haar character averaging. -/
theorem compact_su3_haar_schur_master :
    (∀ p q : ℕ, Continuous (fun U : CompactSU 3 => LinearMap.toContinuousLinearMap (su3GroupHarmonicRep p q U))) ∧
    (∀ p q : ℕ, Continuous (fun U : CompactSU 3 => groupChar (su3GroupHarmonicRep p q) U)) ∧
    (∀ p q : ℕ, ∀ P : Module.End ℂ (SL3Harmonic p q),
      (∀ U : CompactSU 3, P.comp (su3GroupHarmonicRep p q U) = (su3GroupHarmonicRep p q U).comp P) →
      ∃ c : ℂ, P = c • LinearMap.id) ∧
    (∀ p q : ℕ, ∀ (μ : Measure (CompactSU 3)) [Measure.IsHaarMeasure μ]
      [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ],
      ∫ U : CompactSU 3, groupChar (su3GroupHarmonicRep p q) U ∂μ = if p = 0 ∧ q = 0 then 1 else 0) :=
  ⟨continuous_su3GroupHarmonicRep_clm, continuous_su3GroupChar,
    su3GroupHarmonicRep_schur, fun p q μ _ _ _ => su3_haar_integral_char p q μ⟩

end
end EverythingIsALie.CompactLie