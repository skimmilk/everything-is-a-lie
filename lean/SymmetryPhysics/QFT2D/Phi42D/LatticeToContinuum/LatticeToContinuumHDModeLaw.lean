/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDProjSum
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDGauss
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDCore
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDCutoff

/-!
# Finite-Mode Pushforward Law and Fixed-Cutoff Lattice-to-Continuum Convergence

Establishes the finite-dimensional Gaussian weak convergence layer for the lattice Dirichlet GFF
projected onto the first `K²` Dirichlet eigenmodes `posBox2D K`:

1. `stdGaussianPi_map_rect_eq` and `latDirGFFMeasure_map_linear_eq`: pushforward of a finite
   Gaussian measure along any rectangular linear map `B` depends only on `B * Bᵀ`.
2. `gffMeasure_map_restrict_posBox2D`: identification of the continuum `gffMeasure (2 * m)`
   restricted to `posBox2D K` with a diagonal positive-definite Gaussian law.
3. `latModeMat`, `latModeProj`, `latModeMat_cov_eq`, and `tendsto_latDir_modeProj_integral`:
   convergence `∫ F (latModeProj ... φ) ∂μ_{D,r} → ∫ F (Finset.restrict (posBox2D K) ω) ∂μ_{gff}`
   for every continuous polynomial-growth observable `F : (↥(posBox2D K) → ℝ) → ℝ`.
4. `extendPosBox`, `tendsto_latDir_proj_num`, and `tendsto_latDir_proj_exp4`: fixed-cutoff
   convergence of the projected Half-Dirichlet numerator and quartic exponential moment.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Any rectangular linear pushforward `z ↦ B *ᵥ z` of `stdGaussianPi κ` has the same distribution
as `z ↦ R *ᵥ z` under `stdGaussianPi ι` whenever `R * Rᵀ = B * Bᵀ`. -/
theorem stdGaussianPi_map_rect_eq {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (B : Matrix ι κ ℝ) (R : Matrix ι ι ℝ) (hR : R * Rᵀ = B * Bᵀ) :
    (stdGaussianPi κ).map (fun z => B *ᵥ z) = (stdGaussianPi ι).map (fun z => R *ᵥ z) := by
  let e : (ι → ℝ) ≃ₜ EuclideanSpace ℝ ι :=
    { toEquiv := (WithLp.equiv 2 (ι → ℝ)).symm
      continuous_toFun := PiLp.continuous_toLp 2 _
      continuous_invFun := PiLp.continuous_ofLp 2 _ }
  have hBm : Measurable (fun z : κ → ℝ => B *ᵥ z) := (by fun_prop : Continuous _).measurable
  have hRm : Measurable (fun z : ι → ℝ => R *ᵥ z) := (by fun_prop : Continuous _).measurable
  have : IsProbabilityMeasure ((stdGaussianPi κ).map (e ∘ fun z => B *ᵥ z)) :=
    Measure.isProbabilityMeasure_map (e.continuous.measurable.comp hBm).aemeasurable
  have : IsProbabilityMeasure ((stdGaussianPi ι).map (e ∘ fun z => R *ᵥ z)) :=
    Measure.isProbabilityMeasure_map (e.continuous.measurable.comp hRm).aemeasurable
  suffices hE : (stdGaussianPi κ).map (e ∘ fun z => B *ᵥ z) =
      (stdGaussianPi ι).map (e ∘ fun z => R *ᵥ z) by
    have h1 := congrArg (Measure.map e.symm) hE
    rw [Measure.map_map e.symm.continuous.measurable (e.continuous.measurable.comp hBm),
      Measure.map_map e.symm.continuous.measurable (e.continuous.measurable.comp hRm)] at h1
    simpa [Function.comp_def] using h1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, charFun_apply,
    integral_map (e.continuous.measurable.comp hBm).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable,
    integral_map (e.continuous.measurable.comp hRm).aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
  let tv : ι → ℝ := fun i => t.ofLp i
  have hinner : ∀ v : ι → ℝ, @inner ℝ _ _ (e v) t = ∑ i : ι, tv i * v i := fun v => by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp only [RCLike.inner_apply, conj_trivial]; rfl
  have hcf_mat : ∀ {γ : Type} [Fintype γ] (M : Matrix ι γ ℝ),
      ∫ z, Complex.exp ((@inner ℝ _ _ (e (M *ᵥ z)) t : ℝ) * Complex.I) ∂stdGaussianPi γ =
        Complex.exp (-((tv ⬝ᵥ ((M * Mᵀ) *ᵥ tv) : ℝ) : ℂ) / 2) := fun {γ} _ M => by
    let b : γ → ℝ := Mᵀ *ᵥ tv
    have hlin : ∀ z : γ → ℝ, @inner ℝ _ _ (e (M *ᵥ z)) t = ∑ j : γ, b j * z j := fun z => by
      rw [hinner]
      simpa [dotProduct, Matrix.mulVec_transpose, b, mul_comm] using Matrix.dotProduct_mulVec tv M z
    simp_rw [hlin]
    have hcf := congrArg (fun ν => charFun ν (1 : ℝ)) (stdGaussianPi_linear_map_eq b)
    rw [charFun_apply_real, charFun_gaussianReal, integral_map (by fun_prop : Continuous _).measurable.aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable] at hcf
    simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, mul_zero] at hcf
    have hnorm : ∑ j : γ, (b j) ^ 2 = tv ⬝ᵥ ((M * Mᵀ) *ᵥ tv) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp only [dotProduct, b, sq]
    rw [hcf, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), hnorm]; congr 1; ring
  change ∫ z, Complex.exp ((@inner ℝ _ _ (e (B *ᵥ z)) t : ℝ) * Complex.I) ∂stdGaussianPi κ =
    ∫ z, Complex.exp ((@inner ℝ _ _ (e (R *ᵥ z)) t : ℝ) * Complex.I) ∂stdGaussianPi ι
  rw [hcf_mat B, hcf_mat R, hR]

/-- Linear pushforward of `latDirGFFMeasure` by any matrix `A` matches `(stdGaussianPi ι).map (R *ᵥ ·)`
whenever `R * Rᵀ = A * latDirCovMat * Aᵀ`. -/
theorem latDirGFFMeasure_map_linear_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {N : ℕ} (hN : 1 ≤ N)
    (Ω : Finset (Fin N × Fin N)) (A : Matrix ι (↥Ω) ℝ) (R : Matrix ι ι ℝ)
    (hR : R * Rᵀ = A * latDirCovMat L m N hN Ω * Aᵀ) :
    (latDirGFFMeasure L hL m hm N hN Ω).map (fun φ => A *ᵥ φ) =
      (stdGaussianPi ι).map (fun z => R *ᵥ z) := by
  let Q := latDirSqrt L hL m hm N hN Ω
  have hQ : Q * Qᵀ = latDirCovMat L m N hN Ω := latDirSqrt_mul_transpose L hL m hm N hN Ω
  rw [latDirGFFMeasure, Measure.map_map (by fun_prop : Continuous _).measurable (by fun_prop : Continuous _).measurable]
  have hcomp : (fun φ => A *ᵥ φ) ∘ (fun z => Q *ᵥ z) = fun z => (A * Q) *ᵥ z :=
    funext fun z => by simp [Matrix.mulVec_mulVec]
  rw [hcomp]
  refine stdGaussianPi_map_rect_eq (A * Q) R ?_
  rw [hR, Matrix.transpose_mul, Matrix.mul_assoc A Q, ← Matrix.mul_assoc Q, hQ, ← Matrix.mul_assoc]

/-- Identification of `(gffMeasure (2 * m)).map (Finset.restrict (posBox2D K))` with the diagonal
Gaussian pushforward of `stdGaussianPi (↥(posBox2D K))`. -/
theorem gffMeasure_map_restrict_posBox2D {m : ℝ} (hm : 0 < m) (K : ℕ) :
    (gffMeasure (2 * m) (by positivity)).map (Finset.restrict (posBox2D K)) =
      (stdGaussianPi (↥(posBox2D K))).map
        (fun z => Matrix.diagonal (fun k : ↥(posBox2D K) => Real.sqrt (gffEig (2 * m) k.1)⁻¹) *ᵥ z) := by
  have h2m : 0 < 2 * m := by positivity
  rw [show gffMeasure (2 * m) h2m = Measure.infinitePi (fun j => gaussianReal 0 (gffModeVar (2 * m) h2m j)) from rfl,
    Measure.infinitePi_map_restrict]
  have hdiag : (fun z : ↥(posBox2D K) → ℝ =>
      Matrix.diagonal (fun k : ↥(posBox2D K) => Real.sqrt (gffEig (2 * m) k.1)⁻¹) *ᵥ z) =
      fun z k => Real.sqrt (gffEig (2 * m) k.1)⁻¹ * z k :=
    funext fun z => funext fun k => by simp [Matrix.mulVec_diagonal]
  rw [hdiag, show stdGaussianPi (↥(posBox2D K)) = Measure.pi (fun _ : ↥(posBox2D K) => gaussianReal 0 1) from rfl,
    Measure.pi_map_pi (f := fun (k : ↥(posBox2D K)) (x : ℝ) => Real.sqrt (gffEig (2 * m) k.1)⁻¹ * x)
      (fun k => (measurable_const.mul measurable_id).aemeasurable)]
  congr 1; funext k
  rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply Subtype.ext
  change (gffEig (2 * m) k.1)⁻¹ = (Real.sqrt (gffEig (2 * m) k.1)⁻¹) ^ 2 * 1
  rw [mul_one, Real.sq_sqrt (inv_nonneg.mpr (gffEig_pos h2m k.1).le)]

/-- Discrete eigenmode projection matrix `A_{δ, K} : Matrix (↥(posBox2D K)) (↥Ω) ℝ`. -/
def latModeMat (L_T : ℝ) (N : ℕ) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ)
    (Ω : Finset (Fin N × Fin N)) : Matrix (↥(posBox2D K)) (↥Ω) ℝ :=
  Matrix.of fun k i =>
    (2 * L ^ 2)⁻¹ * (latSpacing L_T N) ^ 2 *
      sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1)))

/-- Discrete eigenmode projection vector `η_{δ, K}(φ) = A_{δ, K} *ᵥ φ : ↥(posBox2D K) → ℝ`. -/
def latModeProj (L_T : ℝ) (N : ℕ) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ)
    (Ω : Finset (Fin N × Fin N)) (φ : ↥Ω → ℝ) : ↥(posBox2D K) → ℝ :=
  latModeMat L_T N θ a L K Ω *ᵥ φ

theorem latModeMat_cov_eq {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m) (a : ℝ × ℝ)
    {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0) (K : ℕ)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    (k l : ↥(posBox2D K)) :
    (latModeMat L_T N θ a L K (latQuarterSites L_T N (dirSquare θ a L)) *
      latDirCovMat L_T m N (by omega) (latQuarterSites L_T N (dirSquare θ a L)) *
      (latModeMat L_T N θ a L K (latQuarterSites L_T N (dirSquare θ a L)))ᵀ) k l =
      latModeCov (latSpacing L_T N) m θ a L k.1 l.1 := by
  have hΩb : Bornology.IsBounded (dirSquare θ a L) :=
    ((Metric.isBounded_Ioo (0 : ℝ) (L_T / 2)).prod (Metric.isBounded_Ioo (0 : ℝ) (L_T / 2))).subset hΩsub
  let e := latQuarterSitesEquiv hLT hN4 hNeven hΩb hΩsub
  let Ωq := latQuarterSites L_T N (dirSquare θ a L)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, latModeMat, Matrix.of_apply]
  have hstep1 : ∑ j : ↥Ωq, (∑ i : ↥Ωq,
      (2 * L ^ 2)⁻¹ * (latSpacing L_T N) ^ 2 *
        sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1))) *
        latDirCovMat L_T m N (by omega) Ωq i j) *
      ((2 * L ^ 2)⁻¹ * (latSpacing L_T N) ^ 2 *
        sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D j.1)))) =
      (4 * L ^ 4)⁻¹ * ((latSpacing L_T N) ^ 4 * ∑ i : ↥Ωq, ∑ j : ↥Ωq,
        sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1))) *
        sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D j.1))) *
        latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [latDirCovMat_eq_latticeDirichletGreen hLT hm hN4 hNeven hΩb hΩsub i j]
    ring
  rw [hstep1]; unfold latModeCov; congr 2
  calc ∑ i : ↥Ωq, ∑ j : ↥Ωq,
        sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1))) *
        sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D j.1))) *
        latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)
      = ∑ z : ↥(latticeSites (latSpacing L_T N) (dirSquare θ a L)),
          ∑ w : ↥(latticeSites (latSpacing L_T N) (dirSquare θ a L)),
            sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) z.1)) *
            sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) w.1)) *
            latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) z.1 w.1 :=
        Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl
    _ = ∑ z ∈ latticeSites (latSpacing L_T N) (dirSquare θ a L),
          ∑ w ∈ latticeSites (latSpacing L_T N) (dirSquare θ a L),
            sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) z)) *
            sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) w)) *
            latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) z w := by
        let s := latticeSites (latSpacing L_T N) (dirSquare θ a L)
        have h1 : ∀ z : ↥s,
            ∑ w : ↥s,
              sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) z.1)) *
              sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) w.1)) *
              latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) z.1 w.1 =
            ∑ w ∈ s,
              sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) z.1)) *
              sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) w)) *
              latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) z.1 w := fun z =>
          Finset.sum_attach s (fun w =>
            sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) z.1)) *
            sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) w)) *
            latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) z.1 w)
        refine (Finset.sum_congr rfl fun z _ => h1 z).trans ?_
        exact Finset.sum_attach s (fun z => ∑ w ∈ s,
          sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) z)) *
          sin2D (l.1.1.toNat, l.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) w)) *
          latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) z w)

/-- **Finite-Mode Gaussian Weak Convergence Master Theorem:**
for any continuous observable `F : (↥(posBox2D K) → ℝ) → ℝ` of polynomial growth and any refinement
sequence `N r` of even integers `≥ 4` with `δ_r = L_T / N r → 0`,
`∫ F (latModeProj ... φ) ∂μ_{D,r} → ∫ F (Finset.restrict (posBox2D K) ω) ∂gffMeasure (2 * (L * m))`. -/
theorem tendsto_latDir_modeProj_integral {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    (K : ℕ) {F : (↥(posBox2D K) → ℝ) → ℝ} (hF_cont : Continuous F)
    {C : ℝ} {d : ℕ} (hF_growth : ∀ x, |F x| ≤ C * (1 + ∑ k : ↥(posBox2D K), |x k|) ^ d) :
    Tendsto (fun r => ∫ φ, F (latModeProj L_T (N r) θ a L K (latQuarterSites L_T (N r) (dirSquare θ a L)) φ)
        ∂latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) (latQuarterSites L_T (N r) (dirSquare θ a L)))
      atTop (nhds (∫ ω, F (Finset.restrict (posBox2D K) ω) ∂gffMeasure (2 * (L * m)) (by positivity))) := by
  have h2Lm : 0 < 2 * (L * m) := by positivity
  have hN1 : ∀ r, 1 ≤ N r := fun r => le_trans (by norm_num) (hN4 r)
  let ι := ↥(posBox2D K)
  let A_r : ∀ r, Matrix ι (↥(latQuarterSites L_T (N r) (dirSquare θ a L))) ℝ := fun r =>
    latModeMat L_T (N r) θ a L K (latQuarterSites L_T (N r) (dirSquare θ a L))
  let B_r : ∀ r, Matrix ι (↥(latQuarterSites L_T (N r) (dirSquare θ a L))) ℝ := fun r =>
    A_r r * latDirSqrt L_T hLT m hm (N r) (hN1 r) (latQuarterSites L_T (N r) (dirSquare θ a L))
  let S_r : ℕ → Matrix ι ι ℝ := fun r => B_r r * (B_r r)ᵀ
  have hS_psd : ∀ r, (S_r r).PosSemidef := fun r => by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      dsimp only [S_r]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    · dsimp only [S_r]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simpa [star_trivial, dotProduct, sq] using Finset.sum_nonneg fun j _ => sq_nonneg (((B_r r)ᵀ *ᵥ x) j)
  let R_r : ℕ → Matrix ι ι ℝ := fun r => Classical.choose (psd_exists_sqrt (hS_psd r))
  have hR_r : ∀ r, R_r r * (R_r r)ᵀ = S_r r := fun r => Classical.choose_spec (psd_exists_sqrt (hS_psd r))
  have hS_eq : ∀ r (k l : ι), S_r r k l = latModeCov (latSpacing L_T (N r)) m θ a L k.1 l.1 := fun r k l => by
    have h1 : S_r r = A_r r * latDirCovMat L_T m (N r) (hN1 r) (latQuarterSites L_T (N r) (dirSquare θ a L)) * (A_r r)ᵀ := by
      dsimp only [S_r, B_r]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (latDirSqrt _ _ _ _ _ _ _),
        latDirSqrt_mul_transpose, ← Matrix.mul_assoc]
    rw [h1]
    exact latModeMat_cov_eq hLT hm a (hN4 r) (hNeven r) K hΩsub k l
  let S : Matrix ι ι ℝ := Matrix.diagonal (fun k : ι => (gffEig (2 * (L * m)) k.1)⁻¹)
  let R : Matrix ι ι ℝ := Matrix.diagonal (fun k : ι => Real.sqrt (gffEig (2 * (L * m)) k.1)⁻¹)
  have hS_pd : S.PosDef := Matrix.PosDef.diagonal fun k => inv_pos.mpr (gffEig_pos h2Lm k.1)
  have hR : R * Rᵀ = S := by
    dsimp only [R, S]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1; funext k
    exact Real.mul_self_sqrt (inv_nonneg.mpr (gffEig_pos h2Lm k.1).le)
  have hS_tendsto : ∀ k l : ι, Tendsto (fun r => S_r r k l) atTop (nhds (S k l)) := fun k l => by
    simp_rw [hS_eq]
    have h := tendsto_latModeCov hm θ a hL k.2 l.2 (fun r => latSpacing_pos hLT (hN1 r)) hδ0
    have heq : (if k.1 = l.1 then (gffEig (2 * (L * m)) k.1)⁻¹ else 0) = S k l := by
      dsimp only [S]; rw [Matrix.diagonal_apply]
      by_cases hkl : k = l
      · rw [if_pos hkl, if_pos (congrArg Subtype.val hkl)]
      · rw [if_neg hkl, if_neg (fun h' => hkl (Subtype.ext h'))]
    rwa [heq] at h
  have hlim := tendsto_gaussian_integral_of_cov hS_pd hR hR_r hS_tendsto hF_cont hF_growth
  have hLHS : ∀ r, ∫ φ, F (latModeProj L_T (N r) θ a L K (latQuarterSites L_T (N r) (dirSquare θ a L)) φ)
        ∂latDirGFFMeasure L_T hLT m hm (N r) (hN1 r) (latQuarterSites L_T (N r) (dirSquare θ a L)) =
      ∫ x, F x ∂((stdGaussianPi ι).map (fun z => R_r r *ᵥ z)) := fun r => by
    have hlaw : (latDirGFFMeasure L_T hLT m hm (N r) (hN1 r) (latQuarterSites L_T (N r) (dirSquare θ a L))).map
          (fun φ => A_r r *ᵥ φ) = (stdGaussianPi ι).map (fun z => R_r r *ᵥ z) := by
      refine latDirGFFMeasure_map_linear_eq hLT hm (hN1 r) _ (A_r r) (R_r r) ?_
      rw [hR_r r]; dsimp only [S_r, B_r]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (latDirSqrt _ _ _ _ _ _ _),
        latDirSqrt_mul_transpose, ← Matrix.mul_assoc]
    rw [← hlaw, integral_map (by fun_prop : Continuous _).measurable.aemeasurable hF_cont.aestronglyMeasurable]
    rfl
  have hRHS : ∫ ω, F (Finset.restrict (posBox2D K) ω) ∂gffMeasure (2 * (L * m)) h2Lm =
      ∫ x, F x ∂((stdGaussianPi ι).map (fun z => R *ᵥ z)) := by
    rw [← gffMeasure_map_restrict_posBox2D (mul_pos hL hm) K,
      integral_map (Finset.measurable_restrict (posBox2D K)).aemeasurable hF_cont.aestronglyMeasurable]
  simp_rw [hLHS]; rwa [hRHS]

/-- Extend a finite-mode vector `η : ↥(posBox2D K) → ℝ` by zero outside `posBox2D K` to a `GFFSample`. -/
def extendPosBox (K : ℕ) (η : ↥(posBox2D K) → ℝ) : GFFSample :=
  fun k => if h : k ∈ posBox2D K then η ⟨k, h⟩ else 0

theorem phiDir_extendPosBox_restrict (K : ℕ) (ω : GFFSample) (x : ℝ × ℝ) :
    phiDir K (extendPosBox K (Finset.restrict (posBox2D K) ω)) x = phiDir K ω x := by
  unfold phiDir linMode
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [extendPosBox, hk]

theorem dirWick_extendPosBox_restrict (m : ℝ) (K d : ℕ) (g : ℝ × ℝ → ℝ) (ω : GFFSample) :
    dirWick m K d g (extendPosBox K (Finset.restrict (posBox2D K) ω)) = dirWick m K d g ω := by
  unfold dirWick; simp_rw [phiDir_extendPosBox_restrict]

theorem dirHDActionCutoff_extendPosBox_restrict (m : ℝ) (K : ℕ) (ω : GFFSample) :
    dirHDActionCutoff m K (extendPosBox K (Finset.restrict (posBox2D K) ω)) = dirHDActionCutoff m K ω := by
  unfold dirHDActionCutoff
  rw [dirWick_extendPosBox_restrict, dirWick_extendPosBox_restrict]

/-- Every `dirWick m K d g ∘ extendPosBox K` is continuous and of degree-`≤ d` polynomial growth. -/
theorem continuous_and_polyGrowth_dirWick_extendPosBox (m : ℝ) (K d : ℕ)
    {g : ℝ × ℝ → ℝ} (hg_int : IntegrableOn g unitSquare volume) :
    Continuous (fun η : ↥(posBox2D K) → ℝ => dirWick m K d g (extendPosBox K η)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ↥(posBox2D K) → ℝ,
      |dirWick m K d g (extendPosBox K η)| ≤ C * (1 + ∑ k : ↥(posBox2D K), |η k|) ^ d := by
  obtain ⟨I, c, hdeg, heq⟩ := isModePoly_dirWick m K d hg_int
  have hpoly : ∀ η : ↥(posBox2D K) → ℝ,
      dirWick m K d g (extendPosBox K η) = ∑ α ∈ I, c α * ∏ k : ↥(posBox2D K), (η k) ^ (α k) := fun η => by
    rw [heq]; refine Finset.sum_congr rfl fun α _ => ?_
    congr 1; refine Finset.prod_congr rfl fun k _ => ?_
    simp [extendPosBox, k.2]
  have hrew : (fun η : ↥(posBox2D K) → ℝ => dirWick m K d g (extendPosBox K η)) =
      fun η => ∑ α ∈ I, c α * ∏ k : ↥(posBox2D K), (η k) ^ (α k) := funext hpoly
  refine ⟨?_, ∑ α ∈ I, |c α|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun η => ?_⟩
  · rw [hrew]
    exact continuous_finsetSum I fun α _ =>
      continuous_const.mul (continuous_finsetProd _ fun k _ => (continuous_apply k).pow (α k))
  · rw [hpoly η, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [abs_mul, Finset.abs_prod]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    set S : ℝ := 1 + ∑ k : ↥(posBox2D K), |η k|
    have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hprod : ∏ k : ↥(posBox2D K), |(η k) ^ (α k)| ≤ S ^ (∑ k : ↥(posBox2D K), α k) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => ?_
      rw [abs_pow]
      have hk_le : |η k| ≤ S :=
        (Finset.single_le_sum (f := fun j : ↥(posBox2D K) => |η j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
          (le_add_of_nonneg_left zero_le_one)
      exact pow_le_pow_left₀ (abs_nonneg _) hk_le (α k)
    exact hprod.trans (pow_le_pow_right₀ hS1 (hdeg α hα))

/-- Continuity of `dirHDActionCutoff m K ∘ extendPosBox K`. -/
theorem continuous_dirHDActionCutoff_extendPosBox {m : ℝ} (hm : 0 < m) (K : ℕ) :
    Continuous (fun η : ↥(posBox2D K) → ℝ => dirHDActionCutoff m K (extendPosBox K η)) := by
  have h1 := (continuous_and_polyGrowth_dirWick_extendPosBox m K 4
    (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))).1
  have h2 := (continuous_and_polyGrowth_dirWick_extendPosBox m K 2 (dirWickShiftUnit_integrableOn_sq hm).2.1).1
  exact (h1.sub (continuous_const.mul h2)).add continuous_const

/-- Fixed-`K` convergence of the projected Half-Dirichlet numerator as `r → ∞`. -/
theorem tendsto_latDir_proj_num {L_T m θ L lam : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L) (hlam : 0 ≤ lam)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    (K : ℕ) {n : ℕ} (f : Fin n → TestFnR2) :
    Tendsto (fun r => ∫ φ,
        (∏ i : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f i))
          (extendPosBox K (latModeProj L_T (N r) θ a L K (latQuarterSites L_T (N r) (dirSquare θ a L)) φ))) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K
          (extendPosBox K (latModeProj L_T (N r) θ a L K (latQuarterSites L_T (N r) (dirSquare θ a L)) φ)))
        ∂latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) (latQuarterSites L_T (N r) (dirSquare θ a L)))
      atTop (nhds (∫ ω,
        (∏ i : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f i)) ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω)
        ∂gffMeasure (2 * (L * m)) (by positivity))) := by
  have hLm : 0 < L * m := mul_pos hL hm
  let F : (↥(posBox2D K) → ℝ) → ℝ := fun η =>
    (∏ i : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f i)) (extendPosBox K η)) *
      Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K (extendPosBox K η))
  have hF_cont : Continuous F :=
    (continuous_finsetProd _ fun i _ => continuous_const.mul
      (continuous_and_polyGrowth_dirWick_extendPosBox (L * m) K 1 (integrableOn_dirPullback θ a L (f i)).1).1).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_dirHDActionCutoff_extendPosBox hLm K)))
  have hcf : ∀ i : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ↥(posBox2D K) → ℝ,
      |L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f i)) (extendPosBox K η)| ≤
        C * (1 + ∑ k : ↥(posBox2D K), |η k|) := fun i => by
    obtain ⟨Ci, hCi_nn, hCi⟩ :=
      (continuous_and_polyGrowth_dirWick_extendPosBox (L * m) K 1 (integrableOn_dirPullback θ a L (f i)).1).2
    refine ⟨L ^ 2 * Ci, mul_nonneg (sq_nonneg L) hCi_nn, fun η => ?_⟩
    rw [abs_mul, abs_of_nonneg (sq_nonneg L), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using hCi η) (sq_nonneg L)
  choose Ci hCi_nn hCi using hcf
  set M_exp : ℝ := Real.exp ((L ^ 2 * lam) * (dirHDLogConst (L * m) * (1 + Real.log ((K : ℝ) + 1)) ^ 2))
  have hF_growth : ∀ η : ↥(posBox2D K) → ℝ,
      |F η| ≤ ((∏ i : Fin n, Ci i) * M_exp) * (1 + ∑ k : ↥(posBox2D K), |η k|) ^ n := fun η => by
    dsimp only [F]; rw [abs_mul, Finset.abs_prod, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K (extendPosBox K η)) ≤ M_exp := by
      refine Real.exp_le_exp.mpr ?_
      have hlb := dirHDActionCutoff_ge_log (L * m) hLm K (extendPosBox K η)
      have hα : 0 ≤ L ^ 2 * lam := mul_nonneg (sq_nonneg L) hlam
      nlinarith
    have hprod : ∏ i : Fin n, |L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f i)) (extendPosBox K η)| ≤
        (∏ i : Fin n, Ci i) * (1 + ∑ k : ↥(posBox2D K), |η k|) ^ n := by
      calc _ ≤ ∏ i : Fin n, (Ci i * (1 + ∑ k : ↥(posBox2D K), |η k|)) :=
            Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hCi i η
        _ = (∏ i : Fin n, Ci i) * (1 + ∑ k : ↥(posBox2D K), |η k|) ^ n := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmul := mul_le_mul hprod hexp (Real.exp_pos _).le (mul_nonneg (Finset.prod_nonneg fun i _ => hCi_nn i) (by positivity))
    linarith
  have hlim := tendsto_latDir_modeProj_integral hLT hm a hL hΩsub hN4 hNeven hδ0 K hF_cont hF_growth
  have heq : ∫ ω, F (Finset.restrict (posBox2D K) ω) ∂gffMeasure (2 * (L * m)) (by positivity) =
      ∫ ω, (∏ i : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f i)) ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω) ∂gffMeasure (2 * (L * m)) (by positivity) :=
    integral_congr_ae (Eventually.of_forall fun ω => by
      dsimp only [F]; simp_rw [dirWick_extendPosBox_restrict, dirHDActionCutoff_extendPosBox_restrict])
  rwa [heq] at hlim

/-- Fixed-`K` convergence of the 4th exponential moment of the projected Half-Dirichlet action. -/
theorem tendsto_latDir_proj_exp4 {L_T m θ L lam : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L) (hlam : 0 ≤ lam)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    (K : ℕ) :
    Tendsto (fun r => ∫ φ,
        Real.exp (-(4 * L ^ 2 * lam) * dirHDActionCutoff (L * m) K
          (extendPosBox K (latModeProj L_T (N r) θ a L K (latQuarterSites L_T (N r) (dirSquare θ a L)) φ)))
        ∂latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) (latQuarterSites L_T (N r) (dirSquare θ a L)))
      atTop (nhds (∫ ω, Real.exp (-(4 * L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω)
        ∂gffMeasure (2 * (L * m)) (by positivity))) := by
  have hLm : 0 < L * m := mul_pos hL hm
  let F : (↥(posBox2D K) → ℝ) → ℝ := fun η =>
    Real.exp (-(4 * L ^ 2 * lam) * dirHDActionCutoff (L * m) K (extendPosBox K η))
  have hF_cont : Continuous F :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_dirHDActionCutoff_extendPosBox hLm K))
  set M_exp : ℝ := Real.exp ((4 * L ^ 2 * lam) * (dirHDLogConst (L * m) * (1 + Real.log ((K : ℝ) + 1)) ^ 2))
  have hF_growth : ∀ η : ↥(posBox2D K) → ℝ,
      |F η| ≤ M_exp * (1 + ∑ k : ↥(posBox2D K), |η k|) ^ 0 := fun η => by
    dsimp only [F]; rw [pow_zero, mul_one, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hlb := dirHDActionCutoff_ge_log (L * m) hLm K (extendPosBox K η)
    have hα : 0 ≤ 4 * L ^ 2 * lam := by positivity
    nlinarith
  have hlim := tendsto_latDir_modeProj_integral hLT hm a hL hΩsub hN4 hNeven hδ0 K hF_cont hF_growth
  have heq : ∫ ω, F (Finset.restrict (posBox2D K) ω) ∂gffMeasure (2 * (L * m)) (by positivity) =
      ∫ ω, Real.exp (-(4 * L ^ 2 * lam) * dirHDActionCutoff (L * m) K ω) ∂gffMeasure (2 * (L * m)) (by positivity) :=
    integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [F]; rw [dirHDActionCutoff_extendPosBox_restrict])
  rwa [heq] at hlim

end

end SymmetryPhysics.QFT2D.Phi42D
