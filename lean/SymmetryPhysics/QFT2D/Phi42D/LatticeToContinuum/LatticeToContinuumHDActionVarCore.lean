/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDObsMom
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDProjSum

/-!
# Site-Projected Lattice Field and Exact-Variance Half-Dirichlet Action Core

Constructs the site-projected field `ψ_{r, K}(φ, i) = phiDir K (extendPosBox K (latModeProj ... φ)) (Φ(δ_r i))`
and the exact-variance projected Half-Dirichlet action `latHDActionProjVar`, proving:

1. `latProjFieldVec`, `latProjFieldVec_dot_eq`, `latProjFieldVec_cross_eq`,
   `latProjFieldVec_cov_eq`: exact linear representation and covariances `latCrossCov` and
   `latProjCov` of `ψ_{r, K}`.
2. `latHDActionProjVar`, `latDirWickActionHD_expand`: exact expansion of `latDirWickActionHD` at
   `Δc = G_{δ, free}(0) - c_δ` into fourth and second Dirichlet Wick polynomials plus the
   Wick-shift square term.
3. `integrable_wickPoly4_mul_latDir`, `integrable_wickPoly2_mul_latDir`: integrability of
   products of degree-4 and degree-2 Wick polynomials of linear functionals under `latDirGFFMeasure`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Coefficient vector on `Ω` realizing the mode-projected field
`phiDir K (extendPosBox K (latModeProj ... φ)) (dirSquareToUnit θ a L (latticeScale δ (finToInt2D i.1)))`. -/
def latProjFieldVec (L_T : ℝ) (N : ℕ) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ)
    (Ω : Finset (Fin N × Fin N)) (i : ↥Ω) : ↥Ω → ℝ :=
  fun j => ∑ k : ↥(posBox2D K),
    2 * sin2D (k.1.1.toNat, k.1.2.toNat)
      (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1))) *
      latModeMat L_T N θ a L K Ω k j

theorem latProjFieldVec_dot_eq (L_T : ℝ) (N : ℕ) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ)
    (Ω : Finset (Fin N × Fin N)) (i : ↥Ω) (φ : ↥Ω → ℝ) :
    ∑ j : ↥Ω, latProjFieldVec L_T N θ a L K Ω i j * φ j =
      phiDir K (extendPosBox K (latModeProj L_T N θ a L K Ω φ))
        (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1))) := by
  unfold latProjFieldVec phiDir linMode
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [← Finset.sum_attach (posBox2D K) (fun k =>
    2 * sin2D (k.1.toNat, k.2.toNat)
      (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1))) *
      extendPosBox K (latModeProj L_T N θ a L K Ω φ) k)]
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [extendPosBox, dif_pos k.2, latModeProj, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem latProjFieldVec_cross_eq {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0) (K : ℕ)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    (i i' : ↥(latQuarterSites L_T N (dirSquare θ a L))) :
    (Pi.single i (1 : ℝ)) ⬝ᵥ
      (latDirCovMat L_T m N (le_trans (by norm_num) hN4) (latQuarterSites L_T N (dirSquare θ a L)) *ᵥ
        latProjFieldVec L_T N θ a L K (latQuarterSites L_T N (dirSquare θ a L)) i') =
      latCrossCov (latSpacing L_T N) m θ a L K (finToInt2D i.1) (finToInt2D i'.1) := by
  have hΩb : Bornology.IsBounded (dirSquare θ a L) :=
    ((Metric.isBounded_Ioo (0 : ℝ) (L_T / 2)).prod (Metric.isBounded_Ioo (0 : ℝ) (L_T / 2))).subset hΩsub
  let e := latQuarterSitesEquiv hLT hN4 hNeven hΩb hΩsub
  have h1 : (Pi.single i (1 : ℝ)) ⬝ᵥ
      (latDirCovMat L_T m N (le_trans (by norm_num) hN4) (latQuarterSites L_T N (dirSquare θ a L)) *ᵥ
        latProjFieldVec L_T N θ a L K (latQuarterSites L_T N (dirSquare θ a L)) i') =
      ∑ j : ↥(latQuarterSites L_T N (dirSquare θ a L)),
        latDirCovMat L_T m N (le_trans (by norm_num) hN4) (latQuarterSites L_T N (dirSquare θ a L)) i j *
          latProjFieldVec L_T N θ a L K (latQuarterSites L_T N (dirSquare θ a L)) i' j := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [h1]
  unfold latProjFieldVec latModeMat latCrossCov latGreenProj
  simp only [Matrix.of_apply]
  rw [← Finset.sum_attach (posBox2D K) (fun k =>
    sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i'.1))) *
      ((L ^ 2)⁻¹ * ((latSpacing L_T N) ^ 2 *
        ∑ u ∈ latticeSites (latSpacing L_T N) (dirSquare θ a L),
          sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) u)) *
            latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) (finToInt2D i.1) u)))]
  rw [← Finset.univ_eq_attach]
  conv_lhs =>
    arg 2; ext j; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum_eq : ∑ u ∈ latticeSites (latSpacing L_T N) (dirSquare θ a L),
        sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) u)) *
          latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) (finToInt2D i.1) u =
      ∑ j : ↥(latQuarterSites L_T N (dirSquare θ a L)),
        sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D j.1))) *
          latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1) := by
    rw [← Finset.sum_attach (latticeSites (latSpacing L_T N) (dirSquare θ a L)) (fun u =>
      sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) u)) *
        latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) (finToInt2D i.1) u),
      ← Finset.univ_eq_attach]
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [hsum_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latDirCovMat_eq_latticeDirichletGreen hLT hm hN4 hNeven hΩb hΩsub i j]
  have h2inv : 2 * (2 * L ^ 2)⁻¹ = (L ^ 2)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  calc latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1) *
        (2 * sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i'.1))) *
          ((2 * L ^ 2)⁻¹ * (latSpacing L_T N) ^ 2 *
            sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D j.1)))))
      = (2 * (2 * L ^ 2)⁻¹) * (latSpacing L_T N) ^ 2 *
          sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i'.1))) *
          sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D j.1))) *
          latticeDirichletGreenRegion (latSpacing L_T N) m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1) := by ring
    _ = _ := by rw [h2inv]; ring

theorem latProjFieldVec_cov_eq {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0) (K : ℕ)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    (i i' : ↥(latQuarterSites L_T N (dirSquare θ a L))) :
    (latProjFieldVec L_T N θ a L K (latQuarterSites L_T N (dirSquare θ a L)) i) ⬝ᵥ
      (latDirCovMat L_T m N (le_trans (by norm_num) hN4) (latQuarterSites L_T N (dirSquare θ a L)) *ᵥ
        latProjFieldVec L_T N θ a L K (latQuarterSites L_T N (dirSquare θ a L)) i') =
      latProjCov (latSpacing L_T N) m θ a L K (finToInt2D i.1) (finToInt2D i'.1) := by
  let Ωq := latQuarterSites L_T N (dirSquare θ a L)
  let M := latModeMat L_T N θ a L K Ωq
  let C := latDirCovMat L_T m N (le_trans (by norm_num) hN4) Ωq
  let s : ↥Ωq → ↥(posBox2D K) → ℝ := fun q k =>
    2 * sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D q.1)))
  have hv : ∀ q : ↥Ωq, latProjFieldVec L_T N θ a L K Ωq q = Mᵀ *ᵥ s q := fun q => funext fun j => by
    dsimp only [latProjFieldVec, M, s, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hv i, hv i', dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  unfold latProjCov
  rw [← Finset.sum_attach (posBox2D K) (fun k => ∑ l ∈ posBox2D K,
    4 * latModeCov (latSpacing L_T N) m θ a L k l *
      (sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1))) *
        sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i'.1)))))]
  rw [Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_attach (posBox2D K) (fun l =>
    4 * latModeCov (latSpacing L_T N) m θ a L k.1 l *
      (sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i.1))) *
        sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T N) (finToInt2D i'.1)))))]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hmc := latModeMat_cov_eq hLT hm a hN4 hNeven K hΩsub k l
  dsimp only [M, C, s] at hmc ⊢
  rw [hmc]; ring

/-- Exact-variance projected Half-Dirichlet interaction `V_{r, K}^{var}` on `Ω_r`. -/
def latHDActionProjVar (L_T m : ℝ) (N : ℕ) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ)
    (Ω : Finset (Fin N × Fin N)) (φ : ↥Ω → ℝ) : ℝ :=
  let δ := latSpacing L_T N
  δ ^ 2 * ∑ i : ↥Ω,
    (wickPoly 4 (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D i.1))
        (∑ j : ↥Ω, latProjFieldVec L_T N θ a L K Ω i j * φ j) -
      6 * latticeWickShift δ m (latticeSites δ (dirSquare θ a L)) (finToInt2D i.1) *
        wickPoly 2 (latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D i.1))
          (∑ j : ↥Ω, latProjFieldVec L_T N θ a L K Ω i j * φ j) +
      3 * (latticeWickShift δ m (latticeSites δ (dirSquare θ a L)) (finToInt2D i.1)) ^ 2)

theorem latDirWickActionHD_expand {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    (φ : ↥(latQuarterSites L_T N (dirSquare θ a L)) → ℝ) :
    let δ := latSpacing L_T N
    let Ωq := latQuarterSites L_T N (dirSquare θ a L)
    let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m N
    latDirWickActionHD L_T m N Δc Ωq φ =
      δ ^ 2 * ∑ i : ↥Ωq,
        (wickPoly 4 (latDirCovMat L_T m N (le_trans (by norm_num) hN4) Ωq i i) (φ i) -
          6 * latticeWickShift δ m (latticeSites δ (dirSquare θ a L)) (finToInt2D i.1) *
            wickPoly 2 (latDirCovMat L_T m N (le_trans (by norm_num) hN4) Ωq i i) (φ i) +
          3 * (latticeWickShift δ m (latticeSites δ (dirSquare θ a L)) (finToInt2D i.1)) ^ 2) := by
  intro δ Ωq Δc
  have hΩb : Bornology.IsBounded (dirSquare θ a L) :=
    ((Metric.isBounded_Ioo (0 : ℝ) (L_T / 2)).prod (Metric.isBounded_Ioo (0 : ℝ) (L_T / 2))).subset hΩsub
  unfold latDirWickActionHD
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  have hdiag : latDirCovMat L_T m N (le_trans (by norm_num) hN4) Ωq i i =
      latticeDirichletGreenRegion δ m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D i.1) :=
    latDirCovMat_eq_latticeDirichletGreen hLT hm hN4 hNeven hΩb hΩsub i i
  have hshift : latFullVar L_T m N + Δc =
      latDirCovMat L_T m N (le_trans (by norm_num) hN4) Ωq i i +
        latticeWickShift δ m (latticeSites δ (dirSquare θ a L)) (finToInt2D i.1) := by
    dsimp only [Δc]; rw [hdiag]; unfold latticeWickShift latticeDirichletGreenRegion; ring
  rw [hshift]
  simp only [wickPoly_four, wickPoly_two]; ring

theorem integrable_wickPoly4_mul_latDir {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) (c₁ c₂ : ℝ) (u v : ↥Ω → ℝ) :
    Integrable (fun φ : ↥Ω → ℝ =>
      wickPoly 4 c₁ (∑ j : ↥Ω, u j * φ j) * wickPoly 4 c₂ (∑ j : ↥Ω, v j * φ j))
      (latDirGFFMeasure L hL m hm N hN Ω) := by
  let μD := latDirGFFMeasure L hL m hm N hN Ω
  have h1 := (latDir_linear_pow_two_mul_le hL hm hN Ω u 4).1
  have h2 := (latDir_linear_pow_two_mul_le hL hm hN Ω v 4).1
  set C : ℝ := (1 + 6 * |c₁| + 3 * c₁ ^ 2) * (1 + 6 * |c₂| + 3 * c₂ ^ 2)
  have hdom : Integrable (fun φ : ↥Ω → ℝ =>
      C * ((∑ j : ↥Ω, u j * φ j) ^ 8 + (∑ j : ↥Ω, v j * φ j) ^ 8 + 2)) μD :=
    ((h1.add h2).add (integrable_const 2)).const_mul C
  have hcont : Continuous (fun φ : ↥Ω → ℝ =>
      wickPoly 4 c₁ (∑ j : ↥Ω, u j * φ j) * wickPoly 4 c₂ (∑ j : ↥Ω, v j * φ j)) :=
    ((continuous_wickPoly 4 c₁).comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))).mul
      ((continuous_wickPoly 4 c₂).comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hw4 : ∀ c t : ℝ, |wickPoly 4 c t| ≤ (1 + 6 * |c| + 3 * c ^ 2) * (t ^ 4 + 1) := fun c t => by
    rw [wickPoly_four]
    have ht2 : t ^ 2 ≤ t ^ 4 + 1 := by nlinarith [sq_nonneg (t ^ 2 - 1)]
    have h1 : |t ^ 4 - 6 * c * t ^ 2 + 3 * c ^ 2| ≤ |t ^ 4| + |6 * c * t ^ 2| + |3 * c ^ 2| := by
      have := abs_add_le (t ^ 4 - 6 * c * t ^ 2) (3 * c ^ 2)
      have := abs_sub (t ^ 4) (6 * c * t ^ 2); linarith
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4),
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_of_nonneg (sq_nonneg t), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * c ^ 2)] at h1
    have h2 : 6 * |c| * t ^ 2 ≤ 6 * |c| * (t ^ 4 + 1) :=
      mul_le_mul_of_nonneg_left ht2 (by positivity)
    have ht4 : 0 ≤ t ^ 4 := by positivity
    have h3 : t ^ 4 + 6 * |c| * (t ^ 4 + 1) + 3 * c ^ 2 ≤ (1 + 6 * |c| + 3 * c ^ 2) * (t ^ 4 + 1) := by
      nlinarith [ht4, sq_nonneg c]
    linarith
  have hmul := mul_le_mul (hw4 c₁ (∑ j, u j * φ j)) (hw4 c₂ (∑ j, v j * φ j)) (abs_nonneg _) (by positivity)
  have hsq : ∀ a b : ℝ, (a ^ 4 + 1) * (b ^ 4 + 1) ≤ a ^ 8 + b ^ 8 + 2 := fun a b => by
    nlinarith [sq_nonneg (a ^ 4 - b ^ 4), sq_nonneg (a ^ 4 - 1), sq_nonneg (b ^ 4 - 1)]
  calc |wickPoly 4 c₁ (∑ j, u j * φ j)| * |wickPoly 4 c₂ (∑ j, v j * φ j)|
      ≤ C * (((∑ j, u j * φ j) ^ 4 + 1) * ((∑ j, v j * φ j) ^ 4 + 1)) := by
        dsimp only [C]; linarith
    _ ≤ C * ((∑ j, u j * φ j) ^ 8 + (∑ j, v j * φ j) ^ 8 + 2) :=
        mul_le_mul_of_nonneg_left (hsq _ _) (by dsimp only [C]; positivity)

theorem integrable_wickPoly2_mul_latDir {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) (c₁ c₂ : ℝ) (u v : ↥Ω → ℝ) :
    Integrable (fun φ : ↥Ω → ℝ =>
      wickPoly 2 c₁ (∑ j : ↥Ω, u j * φ j) * wickPoly 2 c₂ (∑ j : ↥Ω, v j * φ j))
      (latDirGFFMeasure L hL m hm N hN Ω) := by
  let μD := latDirGFFMeasure L hL m hm N hN Ω
  have h1 := (latDir_linear_pow_two_mul_le hL hm hN Ω u 2).1
  have h2 := (latDir_linear_pow_two_mul_le hL hm hN Ω v 2).1
  set C : ℝ := (1 + |c₁|) * (1 + |c₂|)
  have hdom : Integrable (fun φ : ↥Ω → ℝ =>
      C * ((∑ j : ↥Ω, u j * φ j) ^ 4 + (∑ j : ↥Ω, v j * φ j) ^ 4 + 2)) μD :=
    ((h1.add h2).add (integrable_const 2)).const_mul C
  have hcont : Continuous (fun φ : ↥Ω → ℝ =>
      wickPoly 2 c₁ (∑ j : ↥Ω, u j * φ j) * wickPoly 2 c₂ (∑ j : ↥Ω, v j * φ j)) :=
    ((continuous_wickPoly 2 c₁).comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))).mul
      ((continuous_wickPoly 2 c₂).comp (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have hw2 : ∀ c t : ℝ, |wickPoly 2 c t| ≤ (1 + |c|) * (t ^ 2 + 1) := fun c t => by
    rw [wickPoly_two]
    have h1 := abs_sub (t ^ 2) c
    rw [abs_of_nonneg (sq_nonneg t)] at h1
    nlinarith [abs_nonneg c, sq_nonneg t]
  have hmul := mul_le_mul (hw2 c₁ (∑ j, u j * φ j)) (hw2 c₂ (∑ j, v j * φ j)) (abs_nonneg _) (by positivity)
  have hsq : ∀ a b : ℝ, (a ^ 2 + 1) * (b ^ 2 + 1) ≤ a ^ 4 + b ^ 4 + 2 := fun a b => by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (a ^ 2 - 1), sq_nonneg (b ^ 2 - 1)]
  calc |wickPoly 2 c₁ (∑ j, u j * φ j)| * |wickPoly 2 c₂ (∑ j, v j * φ j)|
      ≤ C * (((∑ j, u j * φ j) ^ 2 + 1) * ((∑ j, v j * φ j) ^ 2 + 1)) := by dsimp only [C]; linarith
    _ ≤ C * ((∑ j, u j * φ j) ^ 4 + (∑ j, v j * φ j) ^ 4 + 2) :=
        mul_le_mul_of_nonneg_left (hsq _ _) (by dsimp only [C]; positivity)

end

end SymmetryPhysics.QFT2D.Phi42D
