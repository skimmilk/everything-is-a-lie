/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelson
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.WickOrthogonality
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Finite-Dimensional Gaussian Wick Orthogonality and Positive-Definite Density Convergence

Provides two general finite-dimensional Gaussian tools used in the lattice-to-continuum
Half-Dirichlet `φ⁴₂` convergence proof:

1. **Exact Wick Orthogonality on `stdGaussianPi` and `latDirGFFMeasure`
   (`integral_wickPoly_stdGaussianPi_mul`, `integral_wickPoly_latDirGFF_mul`):**
   transfers `integral_wickPoly_linMode_mul` to arbitrary finite-dimensional standard Gaussian
   vectors and lattice Dirichlet GFF linear functionals.
2. **Positive-Definite Gaussian Density Convergence (`tendsto_gaussian_integral_of_cov`):**
   if symmetric positive semidefinite matrices `Σ_r` converge entrywise to a strictly positive
   definite matrix `Σ : Matrix ι ι ℝ`, then for every continuous observable `F : (ι → ℝ) → ℝ` of
   polynomial growth, `∫ F dN(0, Σ_r) → ∫ F dN(0, Σ)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Exact Wick Orthogonality on `stdGaussianPi` and `latDirGFFMeasure` -/

/-- Exact Gaussian Mehler / Wick orthogonality for any two linear combinations of standard normal
coordinates `z ~ stdGaussianPi ι`. -/
theorem integral_wickPoly_stdGaussianPi_mul {ι : Type*} [Fintype ι] (a b : ι → ℝ) (n k : ℕ) :
    ∫ z : ι → ℝ, wickPoly n (∑ i : ι, (a i) ^ 2) (∑ i : ι, a i * z i) *
        wickPoly k (∑ i : ι, (b i) ^ 2) (∑ i : ι, b i * z i) ∂stdGaussianPi ι =
      if n = k then (n.factorial : ℝ) * (∑ i : ι, a i * b i) ^ n else 0 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let emb : ι → ℤ × ℤ := fun i => (((e i).1 : ℤ), 0)
  have hemb_inj : Function.Injective emb := fun i j h => by
    have h1 : (e i).1 = (e j).1 := Int.ofNat.inj (congrArg Prod.fst h)
    exact e.injective (Fin.ext h1)
  let S : Finset (ℤ × ℤ) := Finset.univ.image emb
  let T : GFFSample → (ι → ℝ) := fun ω i => Real.sqrt (gffEig 1 (emb i)) * ω (emb i)
  have hT_meas : Measurable T := measurable_pi_lambda _ fun i => measurable_const.mul (measurable_pi_apply (emb i))
  have hT_map : (gffMeasure 1 zero_lt_one).map T = stdGaussianPi ι := by
    let eS : ι ≃ ↥S :=
      ⟨fun i => ⟨emb i, Finset.mem_image_of_mem emb (Finset.mem_univ i)⟩,
       fun p => Classical.choose (Finset.mem_image.mp p.2),
       fun i => hemb_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image_of_mem emb (Finset.mem_univ i)))).2,
       fun p => Subtype.ext (Classical.choose_spec (Finset.mem_image.mp p.2)).2⟩
    let resc : (↥S → ℝ) → (ι → ℝ) := fun z i => Real.sqrt (gffEig 1 (emb i)) * z (eS i)
    have hT_eq : T = resc ∘ Finset.restrict S := rfl
    have hresc_meas : Measurable resc := measurable_pi_lambda _ fun i => measurable_const.mul (measurable_pi_apply (eS i))
    rw [hT_eq, ← Measure.map_map hresc_meas (Finset.measurable_restrict S),
      show gffMeasure 1 zero_lt_one = Measure.infinitePi (fun j => gaussianReal 0 (gffModeVar 1 zero_lt_one j)) from rfl,
      Measure.infinitePi_map_restrict]
    let ePi : (↥S → ℝ) ≃ᵐ (ι → ℝ) := (MeasurableEquiv.piCongrLeft (fun _ : ↥S => ℝ) eS).symm
    let scale : (ι → ℝ) → (ι → ℝ) := fun u i => Real.sqrt (gffEig 1 (emb i)) * u i
    have hresc_eq : resc = scale ∘ ePi := funext fun z => funext fun i => by
      change Real.sqrt (gffEig 1 (emb i)) * z (eS i) = Real.sqrt (gffEig 1 (emb i)) * ePi z i
      simp [ePi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hscale_meas : Measurable scale := measurable_pi_lambda _ fun i => measurable_const.mul (measurable_pi_apply i)
    rw [hresc_eq, ← Measure.map_map hscale_meas ePi.measurable]
    have hmp : MeasurePreserving ePi (Measure.pi fun j : ↥S => gaussianReal 0 (gffModeVar 1 zero_lt_one j.1))
        (Measure.pi fun i : ι => gaussianReal 0 (gffModeVar 1 zero_lt_one (emb i))) :=
      (measurePreserving_piCongrLeft (fun j : ↥S => gaussianReal 0 (gffModeVar 1 zero_lt_one j.1)) eS).symm
    rw [hmp.map_eq]
    have hpi_map := Measure.pi_map_pi (μ := fun i : ι => gaussianReal 0 (gffModeVar 1 zero_lt_one (emb i)))
      (f := fun i x => Real.sqrt (gffEig 1 (emb i)) * x) (fun i => (measurable_const.mul measurable_id).aemeasurable)
    rw [show scale = fun u i => Real.sqrt (gffEig 1 (emb i)) * u i from rfl, hpi_map]
    unfold stdGaussianPi; congr 1; funext i
    rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply Subtype.ext
    change (Real.sqrt (gffEig 1 (emb i))) ^ 2 * (gffEig 1 (emb i))⁻¹ = 1
    rw [Real.sq_sqrt (gffEig_pos zero_lt_one _).le, mul_inv_cancel₀ (gffEig_pos zero_lt_one _).ne']
  have hcont : Continuous (fun z : ι → ℝ => wickPoly n (∑ i : ι, (a i) ^ 2) (∑ i : ι, a i * z i) *
      wickPoly k (∑ i : ι, (b i) ^ 2) (∑ i : ι, b i * z i)) := by
    exact ((continuous_wickPoly n _).comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))).mul
      ((continuous_wickPoly k _).comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)))
  rw [← hT_map, integral_map hT_meas.aemeasurable hcont.aestronglyMeasurable]
  let a' : ℤ × ℤ → ℝ := fun p => if h : ∃ i : ι, emb i = p then a (Classical.choose h) * Real.sqrt (gffEig 1 p) else 0
  let b' : ℤ × ℤ → ℝ := fun p => if h : ∃ i : ι, emb i = p then b (Classical.choose h) * Real.sqrt (gffEig 1 p) else 0
  have ha'_emb : ∀ i : ι, a' (emb i) = a i * Real.sqrt (gffEig 1 (emb i)) := fun i => by
    dsimp only [a']; rw [dif_pos ⟨i, rfl⟩]
    have : Classical.choose (⟨i, rfl⟩ : ∃ j : ι, emb j = emb i) = i :=
      hemb_inj (Classical.choose_spec (⟨i, rfl⟩ : ∃ j : ι, emb j = emb i))
    rw [this]
  have hb'_emb : ∀ i : ι, b' (emb i) = b i * Real.sqrt (gffEig 1 (emb i)) := fun i => by
    dsimp only [b']; rw [dif_pos ⟨i, rfl⟩]
    have : Classical.choose (⟨i, rfl⟩ : ∃ j : ι, emb j = emb i) = i :=
      hemb_inj (Classical.choose_spec (⟨i, rfl⟩ : ∃ j : ι, emb j = emb i))
    rw [this]
  have hsum_a : ∀ ω, ∑ i : ι, a i * T ω i = linMode S a' ω := fun ω => by
    unfold linMode; rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [T]; rw [ha'_emb i]; ring
  have hsum_b : ∀ ω, ∑ i : ι, b i * T ω i = linMode S b' ω := fun ω => by
    unfold linMode; rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [T]; rw [hb'_emb i]; ring
  have hva : ∑ i : ι, (a i) ^ 2 = ∑ p ∈ S, (a' p) ^ 2 * (gffEig 1 p)⁻¹ := by
    rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha'_emb i, mul_pow, Real.sq_sqrt (gffEig_pos zero_lt_one _).le, mul_assoc,
      mul_inv_cancel₀ (gffEig_pos zero_lt_one _).ne', mul_one]
  have hvb : ∑ i : ι, (b i) ^ 2 = ∑ p ∈ S, (b' p) ^ 2 * (gffEig 1 p)⁻¹ := by
    rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb'_emb i, mul_pow, Real.sq_sqrt (gffEig_pos zero_lt_one _).le, mul_assoc,
      mul_inv_cancel₀ (gffEig_pos zero_lt_one _).ne', mul_one]
  have hcov : ∑ i : ι, a i * b i = ∑ p ∈ S, a' p * b' p * (gffEig 1 p)⁻¹ := by
    rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha'_emb i, hb'_emb i, show a i * Real.sqrt (gffEig 1 (emb i)) * (b i * Real.sqrt (gffEig 1 (emb i))) =
      a i * b i * (Real.sqrt (gffEig 1 (emb i))) ^ 2 by ring, Real.sq_sqrt (gffEig_pos zero_lt_one _).le,
      mul_assoc, mul_inv_cancel₀ (gffEig_pos zero_lt_one _).ne', mul_one]
  simp_rw [hsum_a, hsum_b, hva, hvb, hcov]
  exact integral_wickPoly_linMode_mul 1 zero_lt_one S a' b' n k

/-- Exact Gaussian Wick orthogonality for any two linear functionals under `latDirGFFMeasure`. -/
theorem integral_wickPoly_latDirGFF_mul {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) (u v : ↥Ω → ℝ) (n k : ℕ) :
    ∫ φ : ↥Ω → ℝ, wickPoly n (u ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u)) (∑ i : ↥Ω, u i * φ i) *
        wickPoly k (v ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ v)) (∑ i : ↥Ω, v i * φ i)
        ∂latDirGFFMeasure L hL m hm N hN Ω =
      if n = k then (n.factorial : ℝ) * (u ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ v)) ^ n else 0 := by
  let R := latDirSqrt L hL m hm N hN Ω
  have hRRT : R * Rᵀ = latDirCovMat L m N hN Ω := latDirSqrt_mul_transpose L hL m hm N hN Ω
  have hcont : Continuous (fun φ : ↥Ω → ℝ =>
      wickPoly n (u ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u)) (∑ i : ↥Ω, u i * φ i) *
      wickPoly k (v ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ v)) (∑ i : ↥Ω, v i * φ i)) :=
    ((continuous_wickPoly n _).comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))).mul
      ((continuous_wickPoly k _).comp (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)))
  rw [latDirGFFMeasure, integral_map (by fun_prop : Continuous fun z : ↥Ω → ℝ => R *ᵥ z).measurable.aemeasurable
    hcont.aestronglyMeasurable]
  let a : ↥Ω → ℝ := Rᵀ *ᵥ u
  let b : ↥Ω → ℝ := Rᵀ *ᵥ v
  have hlin_u : ∀ z : ↥Ω → ℝ, ∑ i : ↥Ω, u i * (R *ᵥ z) i = ∑ j : ↥Ω, a j * z j := fun z => by
    simpa [dotProduct, Matrix.mulVec_transpose, a, mul_comm] using Matrix.dotProduct_mulVec u R z
  have hlin_v : ∀ z : ↥Ω → ℝ, ∑ i : ↥Ω, v i * (R *ᵥ z) i = ∑ j : ↥Ω, b j * z j := fun z => by
    simpa [dotProduct, Matrix.mulVec_transpose, b, mul_comm] using Matrix.dotProduct_mulVec v R z
  have hquad : ∀ x y : ↥Ω → ℝ, x ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ y) = ∑ j : ↥Ω, (Rᵀ *ᵥ x) j * (Rᵀ *ᵥ y) j := fun x y => by
    rw [← hRRT, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl
  have hvu : u ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u) = ∑ j : ↥Ω, (a j) ^ 2 := by
    rw [hquad u u]; exact Finset.sum_congr rfl fun j _ => by dsimp [a]; rw [sq]
  have hvv : v ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ v) = ∑ j : ↥Ω, (b j) ^ 2 := by
    rw [hquad v v]; exact Finset.sum_congr rfl fun j _ => by dsimp [b]; rw [sq]
  have huv : u ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ v) = ∑ j : ↥Ω, a j * b j := hquad u v
  simp_rw [hlin_u, hlin_v, hvu, hvv, huv]
  exact integral_wickPoly_stdGaussianPi_mul a b n k

/-! ### 2. Positive-Definite Finite-Dimensional Gaussian Density Convergence -/

private lemma measure_pi_stdGaussian_eq_withDensity (ι : Type*) [Fintype ι] :
    stdGaussianPi ι = (volume : Measure (ι → ℝ)).withDensity (fun z =>
      ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι * Real.exp (-(1 / 2 : ℝ) * (z ⬝ᵥ z)))) := by
  have hprod_eq : ∀ z : ι → ℝ, ∏ i : ι, gaussianPDFReal 0 1 (z i) =
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι * Real.exp (-(1 / 2 : ℝ) * (z ⬝ᵥ z)) := fun z => by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 1; congr 1; simp only [dotProduct, Finset.mul_sum, sq]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [← hprod_eq]; unfold stdGaussianPi
  have h1 : (fun _ : ι => gaussianReal 0 1) =
      fun _ : ι => (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) :=
    funext fun _ => by rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  rw [h1]
  refine Measure.pi_eq fun s hs => ?_
  have hgi : ∀ i : ι, Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume := fun i =>
    (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hind : (Set.univ.pi s).indicator (fun z : ι → ℝ => ∏ i : ι, gaussianPDFReal 0 1 (z i)) =
      fun z => ∏ i : ι, (s i).indicator (gaussianPDFReal 0 1) (z i) := funext fun z => by
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]; exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hz i trivial) _).symm
    · rw [Set.indicator_of_notMem hz]; simp only [Set.mem_univ_pi, not_forall] at hz; obtain ⟨i₀, hi₀⟩ := hz
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    show (Set.univ.pi s).indicator (fun z => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (z i))) =
      fun z => ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i)) from funext fun z => by
        rw [← congrFun hind z]; by_cases hz : z ∈ Set.univ.pi s <;> simp [hz],
    show (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι => (volume : Measure ℝ)) from rfl,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hgi) (Eventually.of_forall fun _ =>
      Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _),
    show Measure.pi (fun _ : ι => (volume : Measure ℝ)) = (volume : Measure (ι → ℝ)) from rfl,
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
      integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    show (s i).indicator (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) =
      fun t => ENNReal.ofReal ((s i).indicator (gaussianPDFReal 0 1) t) from funext fun t => by by_cases ht : t ∈ s i <;> simp [ht],
    ← ofReal_integral_eq_lintegral_ofReal (hgi i) (Eventually.of_forall fun _ =>
      Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _)]

/-- Exact Lebesgue density of a nondegenerate centered multivariate Gaussian `N(0, S)` (`S = R Rᵀ > 0`). -/
theorem gaussianMeasure_posDef_eq_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S R : Matrix ι ι ℝ} (hS : S.PosDef) (hR : R * Rᵀ = S) :
    (stdGaussianPi ι).map (fun z => R *ᵥ z) =
      (volume : Measure (ι → ℝ)).withDensity (fun x =>
        ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι * (Real.sqrt S.det)⁻¹ *
          Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ (S⁻¹ *ᵥ x))))) := by
  have hdet_sq : R.det ^ 2 = S.det := by
    rw [sq, show R.det * R.det = (R * Rᵀ).det by rw [Matrix.det_mul, Matrix.det_transpose], hR]
  have hRdet : R.det ≠ 0 := fun h0 => by have := hS.det_pos; rw [← hdet_sq, h0] at this; norm_num at this
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hRdet
  have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRinvT_Rinv : R⁻¹ᵀ * R⁻¹ = S⁻¹ := by
    have h1 : (R⁻¹ᵀ * R⁻¹) * S = 1 := by
      rw [← hR, Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹ R, hRinv_mul, Matrix.one_mul,
        ← Matrix.transpose_mul, hR_mul_inv, Matrix.transpose_one]
    have h2 := congrArg (· * S⁻¹) h1
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      Matrix.mul_one, Matrix.one_mul] at h2
  have habs_det : |R.det⁻¹| = (Real.sqrt S.det)⁻¹ := by
    rw [abs_inv, ← hdet_sq, Real.sqrt_sq_eq_abs]
  ext s hs
  have hR_meas : Measurable (Matrix.toLin' R : (ι → ℝ) → ι → ℝ) := (LinearMap.continuous_on_pi _).measurable
  let c₀ : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι
  let F : (ι → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (c₀ * Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ (S⁻¹ *ᵥ x))))
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp (by fun_prop : Continuous _).measurable
  rw [show (fun z => R *ᵥ z) = Matrix.toLin' R from rfl, Measure.map_apply hR_meas hs,
    measure_pi_stdGaussian_eq_withDensity ι, withDensity_apply _ (hR_meas hs), ← lintegral_indicator (hR_meas hs)]
  have hcomp : ((Matrix.toLin' R) ⁻¹' s).indicator (fun z => ENNReal.ofReal (c₀ * Real.exp (-(1 / 2 : ℝ) * (z ⬝ᵥ z)))) =
      fun z => (s.indicator F) (Matrix.toLin' R z) := funext fun z => by
    by_cases hz : Matrix.toLin' R z ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hz), Set.indicator_of_mem hz]; dsimp only [F]
      have hRz : R⁻¹ *ᵥ (R *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hRinv_mul, Matrix.one_mulVec]
      have hq : z ⬝ᵥ z = (Matrix.toLin' R z) ⬝ᵥ (S⁻¹ *ᵥ (Matrix.toLin' R z)) := by
        change z ⬝ᵥ z = (R *ᵥ z) ⬝ᵥ (S⁻¹ *ᵥ (R *ᵥ z))
        rw [← hRinvT_Rinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, hRz]
      rw [hq]
    · rw [Set.indicator_of_notMem (show z ∉ (Matrix.toLin' R) ⁻¹' s from hz), Set.indicator_of_notMem hz]
  rw [hcomp, ← lintegral_map (hF_meas.indicator hs) hR_meas,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hRdet, lintegral_smul_measure, smul_eq_mul,
    lintegral_indicator hs, withDensity_apply _ hs, ← lintegral_const_mul _ hF_meas]
  refine setLIntegral_congr_fun hs fun x _ => ?_
  dsimp only [F]; rw [habs_det, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]; congr 1; ring

private lemma exists_pos_quadForm_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ι → ℝ, c * ∑ i : ι, (x i) ^ 2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  by_cases hne : IsEmpty ι
  · exact ⟨1, zero_lt_one, fun x => by simp⟩
  · have : Nonempty ι := not_isEmpty_iff.mp hne
    let S : Set (ι → ℝ) := {x : ι → ℝ | ∑ i : ι, (x i) ^ 2 = 1}
    have hS_closed : IsClosed S :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2) continuous_const
    have hS_bdd : Bornology.IsBounded S := by
      refine (Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)).mpr ⟨1, fun x hx => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; rw [Real.norm_eq_abs]
      have hsq : (x i) ^ 2 ≤ 1 := by
        have hle := Finset.single_le_sum (f := fun j : ι => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact hle.trans_eq hx
      nlinarith [sq_abs (x i), abs_nonneg (x i)]
    have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    have hS_ne : S.Nonempty := by
      let i₀ : ι := Classical.arbitrary ι
      refine ⟨Pi.single (M := fun _ : ι => ℝ) i₀ (1 : ℝ), ?_⟩
      change ∑ i : ι, (Pi.single (M := fun _ : ι => ℝ) i₀ (1 : ℝ) i) ^ 2 = 1
      rw [Finset.sum_eq_single i₀ (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
    obtain ⟨x₀, hx₀S, hmin⟩ := hS_comp.exists_isMinOn hS_ne
      (by fun_prop : Continuous fun x : ι → ℝ => x ⬝ᵥ (A *ᵥ x)).continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 => by
      simp [S, h0] at hx₀S
    have hc : 0 < x₀ ⬝ᵥ (A *ᵥ x₀) := by simpa [star_trivial] using hA.dotProduct_mulVec_pos hx₀_ne
    refine ⟨x₀ ⬝ᵥ (A *ᵥ x₀), hc, fun x => ?_⟩
    by_cases hx0 : ∑ i : ι, (x i) ^ 2 = 0
    · have hx : x = 0 := funext fun i => by
        change x i = 0
        have hle := Finset.single_le_sum (f := fun j : ι => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        nlinarith [sq_nonneg (x i)]
      subst hx; simp
    · have hsum_pos : 0 < ∑ i : ι, (x i) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hx0)
      set r : ℝ := Real.sqrt (∑ i : ι, (x i) ^ 2)
      let u : ι → ℝ := fun i => r⁻¹ * x i
      have huS : u ∈ S := by
        change ∑ i : ι, (r⁻¹ * x i) ^ 2 = 1
        simp_rw [mul_pow]
        rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hsum_pos.le, inv_mul_cancel₀ hsum_pos.ne']
      have hle : x₀ ⬝ᵥ (A *ᵥ x₀) ≤ u ⬝ᵥ (A *ᵥ u) := hmin huS
      have hquad_u : u ⬝ᵥ (A *ᵥ u) = (r ^ 2)⁻¹ * (x ⬝ᵥ (A *ᵥ x)) := by
        change (r⁻¹ • x) ⬝ᵥ (A *ᵥ (r⁻¹ • x)) = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
      rw [hquad_u, Real.sq_sqrt hsum_pos.le] at hle
      have := mul_le_mul_of_nonneg_left hle hsum_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hsum_pos.ne', one_mul] at this
      linarith

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma integrable_poly_exp_neg_sq {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) (d : ℕ) :
    Integrable (fun x : ι → ℝ => (1 + ∑ i : ι, |x i|) ^ d * Real.exp (-a * ∑ i : ι, (x i) ^ 2)) volume := by
  have h1d : Integrable (fun t : ℝ => (1 + |t|) ^ d * Real.exp (-a * t ^ 2)) volume := by
    have ha2 : 0 < a / 2 := by positivity
    set K : ℝ := (2 : ℝ) ^ d * (1 + (d.factorial : ℝ) / (a / 2) ^ d)
    have hg : Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq ha2
    refine (hg.const_mul K).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) d) (Real.exp_pos _).le)]
    have h1t : (1 + |t|) ^ d ≤ (2 : ℝ) ^ d * (1 + |t| ^ (2 * d)) := by
      rcases le_total |t| 1 with h | h
      · have h1 : (1 + |t|) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        nlinarith [pow_nonneg (abs_nonneg t) (2 * d), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
      · have h1 : (1 + |t|) ^ d ≤ (2 * |t|) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
        have h2 : |t| ^ d ≤ |t| ^ (2 * d) := pow_le_pow_right₀ h (by omega)
        rw [mul_pow] at h1; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
    have hpow_exp : |t| ^ (2 * d) ≤ ((d.factorial : ℝ) / (a / 2) ^ d) * Real.exp ((a / 2) * t ^ 2) := by
      have hfac := Real.pow_div_factorial_le_exp ((a / 2) * t ^ 2) (by positivity) d
      have hsq : |t| ^ (2 * d) = (t ^ 2) ^ d := by rw [pow_mul, sq_abs]
      rw [mul_pow] at hfac
      rw [hsq]
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
      have ha_pow : (0 : ℝ) < (a / 2) ^ d := by positivity
      rw [div_le_iff₀ hfac_pos] at hfac
      rw [div_mul_eq_mul_div, le_div_iff₀ ha_pow]
      nlinarith
    have h1k : 1 + |t| ^ (2 * d) ≤ (1 + (d.factorial : ℝ) / (a / 2) ^ d) * Real.exp ((a / 2) * t ^ 2) := by
      have hex : 1 ≤ Real.exp ((a / 2) * t ^ 2) := Real.one_le_exp (by positivity)
      nlinarith
    calc (1 + |t|) ^ d * Real.exp (-a * t ^ 2)
        ≤ K * Real.exp ((a / 2) * t ^ 2) * Real.exp (-a * t ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc (1 + |t|) ^ d ≤ (2 : ℝ) ^ d * (1 + |t| ^ (2 * d)) := h1t
            _ ≤ K * Real.exp ((a / 2) * t ^ 2) := by
              dsimp only [K]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1k (by positivity)
      _ = K * Real.exp (-(a / 2) * t ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hprod : Integrable (fun x : ι → ℝ => ∏ i : ι, ((1 + |x i|) ^ d * Real.exp (-a * (x i) ^ 2))) volume :=
    Integrable.fintype_prod fun _ => h1d
  refine hprod.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) d) (Real.exp_pos _).le),
    Finset.prod_mul_distrib, Finset.prod_pow, ← Real.exp_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (by positivity) (one_add_sum_le_prod_one_add Finset.univ (fun i => |x i|) fun _ _ => abs_nonneg _) d

private lemma tendsto_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hAB : ∀ i j, Tendsto (fun r => A r i j) atTop (nhds (B i j))) :
    Tendsto (fun r => (A r).det) atTop (nhds B.det) := by
  simp_rw [Matrix.det_apply]
  refine tendsto_finsetSum Finset.univ fun σ _ => ?_
  exact tendsto_const_nhds.smul (tendsto_finsetProd Finset.univ fun i _ => hAB (σ i) i)

private lemma tendsto_matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℕ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hAB : ∀ i j, Tendsto (fun r => A r i j) atTop (nhds (B i j))) (i j : ι) :
    Tendsto (fun r => (A r).adjugate i j) atTop (nhds (B.adjugate i j)) := by
  simp_rw [Matrix.adjugate_apply]
  refine tendsto_matrix_det fun k l => ?_
  by_cases hk : k = j
  · subst hk; simp only [Matrix.updateRow_self]; exact tendsto_const_nhds
  · simp only [Matrix.updateRow_ne hk]; exact hAB k l

private lemma abs_quadForm_le_sum_abs_mul_sq {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    |x ⬝ᵥ (B *ᵥ x)| ≤ (∑ i : ι, ∑ j : ι, |B i j|) * ∑ k : ι, (x k) ^ 2 := by
  have h1 : x ⬝ᵥ (B *ᵥ x) = ∑ i : ι, ∑ j : ι, B i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  calc |∑ i : ι, ∑ j : ι, B i j * (x i * x j)|
      ≤ ∑ i : ι, |∑ j : ι, B i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |B i j * (x i * x j)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |B i j| * ∑ k : ι, (x k) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hi : (x i) ^ 2 ≤ ∑ k : ι, (x k) ^ 2 :=
          Finset.single_le_sum (f := fun k : ι => (x k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hj : (x j) ^ 2 ≤ ∑ k : ι, (x k) ^ 2 :=
          Finset.single_le_sum (f := fun k : ι => (x k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have ham : |x i * x j| ≤ ((x i) ^ 2 + (x j) ^ 2) / 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
        linarith
    _ = (∑ i : ι, ∑ j : ι, |B i j|) * ∑ k : ι, (x k) ^ 2 := by
        simp_rw [← Finset.sum_mul]

private lemma posDef_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : S⁻¹.PosDef := by
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hsym : Sᵀ = S := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.1
  have hinv_sym : S⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_nonsing_inv, hsym]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hinv_sym, fun x hx => ?_⟩
  let y : ι → ℝ := S⁻¹ *ᵥ x
  have hy_ne : y ≠ 0 := fun h0 => hx (by
    have hmul := congrArg (S *ᵥ ·) h0
    simpa [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunit] using hmul)
  have hxy : S *ᵥ y = x := by
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hunit]
  have hpos : 0 < y ⬝ᵥ (S *ᵥ y) := by simpa [star_trivial] using hS.dotProduct_mulVec_pos hy_ne
  have heq : x ⬝ᵥ (S⁻¹ *ᵥ x) = y ⬝ᵥ (S *ᵥ y) := by
    calc x ⬝ᵥ (S⁻¹ *ᵥ x) = (S *ᵥ y) ⬝ᵥ y := by rw [hxy]
      _ = y ⬝ᵥ (S *ᵥ y) := dotProduct_comm _ _
  simpa [star_trivial, heq] using hpos

/-- Positive-definite finite-dimensional Gaussian convergence: if `R_r * R_rᵀ = S_r → S = R * Rᵀ`
entrywise with `S` strictly positive definite, then expectations of every continuous polynomial-growth
observable `F` converge. -/
theorem tendsto_gaussian_integral_of_cov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S R : Matrix ι ι ℝ} (hS : S.PosDef) (hR : R * Rᵀ = S)
    {S_r R_r : ℕ → Matrix ι ι ℝ} (hR_r : ∀ r, R_r r * (R_r r)ᵀ = S_r r)
    (hS_tendsto : ∀ i j, Tendsto (fun r => S_r r i j) atTop (nhds (S i j)))
    {F : (ι → ℝ) → ℝ} (hF_cont : Continuous F)
    {C : ℝ} {d : ℕ} (hF_growth : ∀ x, |F x| ≤ C * (1 + ∑ i : ι, |x i|) ^ d) :
    Tendsto (fun r => ∫ x, F x ∂((stdGaussianPi ι).map (fun z => R_r r *ᵥ z)))
      atTop (nhds (∫ x, F x ∂((stdGaussianPi ι).map (fun z => R *ᵥ z)))) := by
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := exists_pos_quadForm_lower_bound hS
  obtain ⟨a₀, ha₀_pos, ha₀_lb⟩ := exists_pos_quadForm_lower_bound (posDef_inv hS)
  have hdet_tendsto : Tendsto (fun r => (S_r r).det) atTop (nhds S.det) :=
    tendsto_matrix_det hS_tendsto
  have hinv_tendsto : ∀ i j, Tendsto (fun r => (S_r r)⁻¹ i j) atTop (nhds (S⁻¹ i j)) := fun i j => by
    have hdet_ne : S.det ≠ 0 := hS.det_pos.ne'
    have hinv_eq : ∀ᶠ r in atTop, (S_r r)⁻¹ i j = ((S_r r).det)⁻¹ * (S_r r).adjugate i j := by
      filter_upwards [hdet_tendsto.eventually_ne hdet_ne] with r _
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    have hlim_eq : S⁻¹ i j = (S.det)⁻¹ * S.adjugate i j := by
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hlim_eq]
    exact Tendsto.congr' (hinv_eq.mono fun _ h => h.symm)
      ((hdet_tendsto.inv₀ hdet_ne).mul (tendsto_matrix_adjugate hS_tendsto i j))
  have hsum_diff_S : Tendsto (fun r => ∑ i : ι, ∑ j : ι, |S_r r i j - S i j|) atTop (nhds 0) := by
    have : (0 : ℝ) = ∑ _i : ι, ∑ _j : ι, (0 : ℝ) := by simp
    rw [this]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    simpa [sub_self] using ((hS_tendsto i j).sub (tendsto_const_nhds (x := S i j))).abs
  have hsum_diff_inv : Tendsto (fun r => ∑ i : ι, ∑ j : ι, |(S_r r)⁻¹ i j - S⁻¹ i j|) atTop (nhds 0) := by
    have : (0 : ℝ) = ∑ _i : ι, ∑ _j : ι, (0 : ℝ) := by simp
    rw [this]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    simpa [sub_self] using ((hinv_tendsto i j).sub (tendsto_const_nhds (x := S⁻¹ i j))).abs
  have hsqrt_tendsto : Tendsto (fun r => (Real.sqrt (S_r r).det)⁻¹) atTop (nhds (Real.sqrt S.det)⁻¹) :=
    (hdet_tendsto.sqrt).inv₀ (Real.sqrt_pos.mpr hS.det_pos).ne'
  have hev_posDef : ∀ᶠ r in atTop, (S_r r).PosDef := by
    filter_upwards [hsum_diff_S.eventually (gt_mem_nhds (show (0 : ℝ) < c₀ / 2 by positivity))] with r hr
    have hsym : (S_r r).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        ← hR_r r, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, fun x hx => ?_⟩
    have hxsq : 0 < ∑ i : ι, (x i) ^ 2 := by
      have hne : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      obtain ⟨i₀, hi₀⟩ := hne
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
        (Finset.single_le_sum (f := fun k : ι => (x k) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀))
    have hdiff := abs_quadForm_le_sum_abs_mul_sq (S_r r - S) x
    have hsub : x ⬝ᵥ ((S_r r - S) *ᵥ x) = x ⬝ᵥ (S_r r *ᵥ x) - x ⬝ᵥ (S *ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub] at hdiff
    have hlb := hc₀_lb x
    have habs : -(x ⬝ᵥ (S_r r *ᵥ x) - x ⬝ᵥ (S *ᵥ x)) ≤ (c₀ / 2) * ∑ i : ι, (x i) ^ 2 :=
      (neg_le_abs _).trans (hdiff.trans (mul_le_mul_of_nonneg_right hr.le hxsq.le))
    simpa [star_trivial] using (show 0 < x ⬝ᵥ (S_r r *ᵥ x) by nlinarith)
  have hev_inv_lb : ∀ᶠ r in atTop, ∀ x : ι → ℝ, (a₀ / 2) * ∑ i : ι, (x i) ^ 2 ≤ x ⬝ᵥ ((S_r r)⁻¹ *ᵥ x) := by
    filter_upwards [hsum_diff_inv.eventually (gt_mem_nhds (show (0 : ℝ) < a₀ / 2 by positivity))] with r hr x
    have hdiff := abs_quadForm_le_sum_abs_mul_sq ((S_r r)⁻¹ - S⁻¹) x
    have hsub : x ⬝ᵥ (((S_r r)⁻¹ - S⁻¹) *ᵥ x) = x ⬝ᵥ ((S_r r)⁻¹ *ᵥ x) - x ⬝ᵥ (S⁻¹ *ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub] at hdiff
    have hlb := ha₀_lb x
    have hsq0 : 0 ≤ ∑ i : ι, (x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have habs : -(x ⬝ᵥ ((S_r r)⁻¹ *ᵥ x) - x ⬝ᵥ (S⁻¹ *ᵥ x)) ≤ (a₀ / 2) * ∑ i : ι, (x i) ^ 2 :=
      (neg_le_abs _).trans (hdiff.trans (mul_le_mul_of_nonneg_right hr.le hsq0))
    linarith
  have hev_sqrt_ub : ∀ᶠ r in atTop, (Real.sqrt (S_r r).det)⁻¹ ≤ 2 * (Real.sqrt S.det)⁻¹ :=
    (hsqrt_tendsto.eventually (gt_mem_nhds (show (Real.sqrt S.det)⁻¹ < 2 * (Real.sqrt S.det)⁻¹ by
      have := inv_pos.mpr (Real.sqrt_pos.mpr hS.det_pos); linarith))).mono fun _ h => h.le
  let c₀norm : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι
  let dens : Matrix ι ι ℝ → (ι → ℝ) → ℝ := fun M x =>
    c₀norm * (Real.sqrt M.det)⁻¹ * Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ (M⁻¹ *ᵥ x)))
  have hdens_nonneg : ∀ M x, 0 ≤ dens M x := fun M x => by
    dsimp only [dens, c₀norm]; positivity
  have hint_eq : ∀ {M Q : Matrix ι ι ℝ} (_hM : M.PosDef) (_hQ : Q * Qᵀ = M),
      ∫ x, F x ∂((stdGaussianPi ι).map (fun z => Q *ᵥ z)) = ∫ x, dens M x * F x ∂volume := by
    intro M Q hM hQ
    rw [gaussianMeasure_posDef_eq_withDensity hM hQ,
      show (fun x => ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ Fintype.card ι * (Real.sqrt M.det)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ (M⁻¹ *ᵥ x))))) = fun x => ENNReal.ofReal (dens M x) from rfl,
      integral_withDensity_eq_integral_toReal_smul
        (show Measurable (fun x => ENNReal.ofReal (dens M x)) from
          ENNReal.measurable_ofReal.comp (by fun_prop : Continuous (dens M)).measurable)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hdens_nonneg M x), smul_eq_mul]
  rw [hint_eq hS hR]
  have hev_int_eq : ∀ᶠ r in atTop,
      ∫ x, F x ∂((stdGaussianPi ι).map (fun z => R_r r *ᵥ z)) = ∫ x, dens (S_r r) x * F x ∂volume :=
    hev_posDef.mono fun r hr => hint_eq hr (hR_r r)
  refine Tendsto.congr' (hev_int_eq.mono fun _ h => h.symm) ?_
  let Kdom : ℝ := c₀norm * (2 * (Real.sqrt S.det)⁻¹) * max C 0
  let dom : (ι → ℝ) → ℝ := fun x =>
    Kdom * ((1 + ∑ i : ι, |x i|) ^ d * Real.exp (-(a₀ / 4) * ∑ i : ι, (x i) ^ 2))
  have hdom_int : Integrable dom volume :=
    (integrable_poly_exp_neg_sq (show 0 < a₀ / 4 by positivity) d).const_mul Kdom
  refine tendsto_integral_filter_of_dominated_convergence dom
    (Eventually.of_forall fun r => ((by fun_prop : Continuous (dens (S_r r))).mul hF_cont).aestronglyMeasurable)
    ?_ hdom_int (Eventually.of_forall fun x => ?_)
  · filter_upwards [hev_inv_lb, hev_sqrt_ub] with r hlb hub
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hdens_nonneg _ _)]
    have hC : |F x| ≤ max C 0 * (1 + ∑ i : ι, |x i|) ^ d :=
      (hF_growth x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) d))
    have hexp : Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ ((S_r r)⁻¹ *ᵥ x))) ≤
        Real.exp (-(a₀ / 4) * ∑ i : ι, (x i) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith [hlb x])
    have hd_ub : dens (S_r r) x ≤ c₀norm * (2 * (Real.sqrt S.det)⁻¹) * Real.exp (-(a₀ / 4) * ∑ i : ι, (x i) ^ 2) := by
      dsimp only [dens]
      have hc0 : 0 ≤ c₀norm := by dsimp only [c₀norm]; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hub hc0) hexp (Real.exp_pos _).le (by positivity)
    calc dens (S_r r) x * |F x|
        ≤ (c₀norm * (2 * (Real.sqrt S.det)⁻¹) * Real.exp (-(a₀ / 4) * ∑ i : ι, (x i) ^ 2)) *
            (max C 0 * (1 + ∑ i : ι, |x i|) ^ d) :=
          mul_le_mul hd_ub hC (abs_nonneg _) (by positivity)
      _ = dom x := by dsimp only [dom, Kdom]; ring
  · refine Tendsto.mul ?_ tendsto_const_nhds
    have hquad_tendsto : Tendsto (fun r => x ⬝ᵥ ((S_r r)⁻¹ *ᵥ x)) atTop (nhds (x ⬝ᵥ (S⁻¹ *ᵥ x))) := by
      simp only [dotProduct, Matrix.mulVec]
      exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
        (tendsto_finsetSum _ fun j _ => (hinv_tendsto i j).mul tendsto_const_nhds)
    exact (tendsto_const_nhds.mul hsqrt_tendsto).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hquad_tendsto))

end

end SymmetryPhysics.QFT2D.Phi42D
