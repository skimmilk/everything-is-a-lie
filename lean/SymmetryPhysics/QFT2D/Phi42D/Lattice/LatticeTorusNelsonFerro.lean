/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonHD
import SymmetryPhysics.QFT2D.Phi42D.Lattice.GKSMonotonicity

/-!
# Exact Ferromagnetic Identification and GKS Volume Monotonicity for Lattice Half-Dirichlet `φ⁴₂`

Computes the exact Lebesgue density of `latDirGFFMeasure` and proves that the lattice Half-Dirichlet
interacting `φ⁴₂` measure `latHDMeasure` on any `Ω : Finset (Fin N × Fin N)` (`N ≥ 2`, `lam > 0`)
coincides identically with `ferroMeasure` from `GKSMonotonicity`:

1. **Exact Dirichlet GFF Lebesgue Density (`latDirGFFMeasure_eq_withDensity`):** pushes forward the
   standard product Gaussian density by the linear automorphism `z ↦ R_Ω *ᵥ z`.
2. **Exact `ferroMeasure` Identification (`latHDMeasure_eq_ferroMeasure`):** identifies
   `latHDMeasure` with `ferroMeasure (fun _ => phi4SiteMeasure a_HD lam_HD) J_Ω` where
   `J_Ω(i, j) = (1/2) A_adj(i, j) ≥ 0` off the diagonal.
3. **GKS Volume Monotonicity (`latHDMoment_monotone_volume`, `latHDSchwinger_monotone_volume`):**
   applies `gks1_nonneg` and `ferroMoment_monotone_volume` verbatim to prove
   `0 ≤ S_{δ,Ω₁}^{HD}(f) ≤ S_{δ,Ω₂}^{HD}(f)` for every `Ω₁ ⊆ Ω₂` and nonnegative `f_k` supported
   in `Ω₁`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma measure_pi_withDensity_ofReal {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ)
    (hg_nn : ∀ i t, 0 ≤ g i t) (hg_int : ∀ i, Integrable (g i) volume)
    [∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g i t)))] :
    Measure.pi (fun i : ι => (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g i t))) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i : ι, g i (x i))) := by
  refine Measure.pi_eq (μ := fun i : ι => (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g i t))) fun s hs => ?_
  have hgi : ∀ i, Integrable ((s i).indicator (g i)) volume := fun i => (hg_int i).indicator (hs i)
  have hind : (Set.univ.pi s).indicator (fun x : ι → ℝ => ∏ i : ι, g i (x i)) =
      fun x => ∏ i : ι, (s i).indicator (g i) (x i) := funext fun x => by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx; obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  have hprod_int : Integrable (fun x : ι → ℝ => ∏ i : ι, (s i).indicator (g i) (x i)) volume :=
    Integrable.fintype_prod hgi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    show (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, g i (x i))) =
      fun x => ENNReal.ofReal (∏ i, (s i).indicator (g i) (x i)) from funext fun x => by
        rw [← congrFun hind x]; by_cases hx : x ∈ Set.univ.pi s <;> simp [hx],
    ← ofReal_integral_eq_lintegral_ofReal hprod_int (Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hg_nn i _) _),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => hg_nn i _) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    show (s i).indicator (fun t => ENNReal.ofReal (g i t)) =
      fun t => ENNReal.ofReal ((s i).indicator (g i) t) from funext fun t => by
        by_cases ht : t ∈ s i <;> simp [ht],
    ← ofReal_integral_eq_lintegral_ofReal (hgi i) (Eventually.of_forall fun t =>
      Set.indicator_nonneg (fun _ _ => hg_nn i _) _)]

private lemma probMeasure_eq_of_proportional_withDensity {α : Type*} [MeasurableSpace α]
    {μ₁ μ₂ ν : Measure α} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {c₁ c₂ : ℝ≥0∞} {w : α → ℝ≥0∞} (h₁ : μ₁ = c₁ • ν.withDensity w) (h₂ : μ₂ = c₂ • ν.withDensity w) :
    μ₁ = μ₂ := by
  have hu1 : c₁ * (ν.withDensity w) Set.univ = 1 := by
    simpa [Measure.smul_apply, smul_eq_mul] using (congrArg (fun μ => μ Set.univ) h₁).symm
  have hu2 : c₂ * (ν.withDensity w) Set.univ = 1 := by
    simpa [Measure.smul_apply, smul_eq_mul] using (congrArg (fun μ => μ Set.univ) h₂).symm
  have hI0 : (ν.withDensity w) Set.univ ≠ 0 := fun h0 => by simp [h0] at hu1
  have hIt : (ν.withDensity w) Set.univ ≠ ⊤ := fun ht => by
    by_cases hc : c₁ = 0
    · simp [hc] at hu1
    · rw [ht, ENNReal.mul_top hc] at hu1; exact ENNReal.top_ne_one hu1
  have hc : c₁ = c₂ := by
    calc c₁ = c₁ * (ν.withDensity w) Set.univ * ((ν.withDensity w) Set.univ)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hI0 hIt, mul_one]
      _ = c₂ * (ν.withDensity w) Set.univ * ((ν.withDensity w) Set.univ)⁻¹ := by rw [hu1, hu2]
      _ = c₂ := by rw [mul_assoc, ENNReal.mul_inv_cancel hI0 hIt, mul_one]
  rw [h₁, h₂, hc]

/-- Exact Lebesgue density of `latDirGFFMeasure`: proportional to `exp (-(1/2) φᵀ A_Ω φ) dφ`. -/
theorem latDirGFFMeasure_eq_withDensity {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) :
    ∃ c : ℝ≥0∞, latDirGFFMeasure L hL m hm N hN Ω =
      c • (volume : Measure (↥Ω → ℝ)).withDensity (fun φ =>
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ))))) := by
  let R := latDirSqrt L hL m hm N hN Ω
  have hRRT : R * Rᵀ = latDirCovMat L m N hN Ω := latDirSqrt_mul_transpose L hL m hm N hN Ω
  have hdet_sq : R.det ^ 2 = (latDirCovMat L m N hN Ω).det := by
    rw [sq, show R.det * R.det = (R * Rᵀ).det by rw [Matrix.det_mul, Matrix.det_transpose], hRRT]
  have hRdet : R.det ≠ 0 := fun h0 => by
    have := (latDirCov_posDef hL hm hN Ω).det_pos; rw [← hdet_sq, h0] at this; norm_num at this
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hRdet
  have hRinv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRinvT_Rinv : R⁻¹ᵀ * R⁻¹ = latDirPrecision L m N hN Ω := by
    have h1 : (R⁻¹ᵀ * R⁻¹) * latDirCovMat L m N hN Ω = 1 := by
      rw [← hRRT, Matrix.mul_assoc, ← Matrix.mul_assoc R⁻¹ R, hRinv_mul, Matrix.one_mul,
        ← Matrix.transpose_mul, hR_mul_inv, Matrix.transpose_one]
    have h2 := congrArg (· * latDirPrecision L m N hN Ω) h1
    rwa [Matrix.mul_assoc, latDirCov_mul_precision hL hm hN, Matrix.mul_one, Matrix.one_mul] at h2
  have hstd : stdGaussianPi (↥Ω) = (volume : Measure (↥Ω → ℝ)).withDensity
      (fun z => ENNReal.ofReal (∏ i : ↥Ω, gaussianPDFReal 0 1 (z i))) := by
    unfold stdGaussianPi
    have h1 : (fun _ : ↥Ω => gaussianReal 0 1) =
        fun _ : ↥Ω => (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) :=
      funext fun _ => by rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
    rw [h1]
    have : ∀ _ : ↥Ω, SigmaFinite ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t))) :=
      fun _ => by
        rw [show (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (gaussianPDFReal 0 1 t)) = gaussianReal 0 1 from
          (gaussianReal_of_var_ne_zero 0 one_ne_zero).symm]; infer_instance
    exact measure_pi_withDensity_ofReal (fun _ => gaussianPDFReal 0 1)
      (fun _ => gaussianPDFReal_nonneg 0 1) (fun _ => integrable_gaussianPDFReal 0 1)
  have hprod_eq : ∀ z : ↥Ω → ℝ, ∏ i : ↥Ω, gaussianPDFReal 0 1 (z i) =
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ (Fintype.card (↥Ω)) * Real.exp (-(1 / 2 : ℝ) * (z ⬝ᵥ z)) := fun z => by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 1; congr 1; simp only [dotProduct, Finset.mul_sum, sq]; exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨ENNReal.ofReal |R.det⁻¹| * ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (Fintype.card (↥Ω))), ?_⟩
  ext s hs
  have hR_meas : Measurable (Matrix.toLin' R : (↥Ω → ℝ) → ↥Ω → ℝ) := (LinearMap.continuous_on_pi _).measurable
  let F : (↥Ω → ℝ) → ℝ≥0∞ := fun φ => ENNReal.ofReal (((Real.sqrt (2 * Real.pi))⁻¹) ^ (Fintype.card (↥Ω)) *
    Real.exp (-(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ))))
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun φ : ↥Ω → ℝ =>
    ((Real.sqrt (2 * Real.pi))⁻¹) ^ (Fintype.card (↥Ω)) * Real.exp (-(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ)))).measurable
  have hG_meas : Measurable (fun φ : ↥Ω → ℝ => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ))))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun φ : ↥Ω → ℝ =>
      Real.exp (-(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ)))).measurable
  rw [latDirGFFMeasure, show (fun z => R *ᵥ z) = Matrix.toLin' R from rfl,
    Measure.map_apply hR_meas hs, hstd, withDensity_apply _ (hR_meas hs), ← lintegral_indicator (hR_meas hs)]
  have hcomp : ((Matrix.toLin' R) ⁻¹' s).indicator (fun z => ENNReal.ofReal (∏ i : ↥Ω, gaussianPDFReal 0 1 (z i))) =
      fun z => (s.indicator F) (Matrix.toLin' R z) := funext fun z => by
    by_cases hz : Matrix.toLin' R z ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hz), Set.indicator_of_mem hz, hprod_eq]
      dsimp only [F]
      have hRz : R⁻¹ *ᵥ (R *ᵥ z) = z := by rw [Matrix.mulVec_mulVec, hRinv_mul, Matrix.one_mulVec]
      have hq : z ⬝ᵥ z = (Matrix.toLin' R z) ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ (Matrix.toLin' R z)) := by
        change z ⬝ᵥ z = (R *ᵥ z) ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ (R *ᵥ z))
        rw [← hRinvT_Rinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, hRz]
      rw [hq]
    · rw [Set.indicator_of_notMem (show z ∉ (Matrix.toLin' R) ⁻¹' s from hz), Set.indicator_of_notMem hz]
  rw [hcomp, ← lintegral_map (hF_meas.indicator hs) hR_meas,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hRdet, lintegral_smul_measure, smul_eq_mul,
    lintegral_indicator hs, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hs, mul_assoc]
  congr 1; dsimp only [F]
  simp_rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)]
  exact lintegral_const_mul _ hG_meas

/-- Ferromagnetic nearest-neighbor coupling `J_T(x, y) = (1/2) A_adj(x, y)` off the diagonal (`≥ 0`). -/
def latTorusCoupling (N : ℕ) (hN : 1 ≤ N) (x y : Fin N × Fin N) : ℝ :=
  if x = y then 0 else (1 / 2 : ℝ) * latTorusAdj N hN x y

theorem latTorusCoupling_nonneg (N : ℕ) (hN : 1 ≤ N) (x y : Fin N × Fin N) :
    0 ≤ latTorusCoupling N hN x y := by
  unfold latTorusCoupling; split_ifs
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (latTorusAdj_nonneg N hN x y)

/-- Single-site quadratic coefficient `a_HD = (4 + δ² m²)/2 - 6 λ δ² (c_δ + Δc)` of the lattice HD `φ⁴₂` measure. -/
def latHDSiteQuad (L m : ℝ) (N : ℕ) (lam Δc : ℝ) : ℝ :=
  (4 + (latSpacing L N) ^ 2 * m ^ 2) / 2 - 6 * lam * (latSpacing L N) ^ 2 * (latFullVar L m N + Δc)

/-- Single-site quartic coefficient `λ_HD = λ δ²` (`> 0`) of the lattice HD `φ⁴₂` measure. -/
def latHDSiteQuartic (L : ℝ) (N : ℕ) (lam : ℝ) : ℝ :=
  lam * (latSpacing L N) ^ 2

theorem latHDSiteQuartic_pos {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    0 < latHDSiteQuartic L N lam :=
  mul_pos hlam (sq_pos_of_pos (latSpacing_pos hL hN))

/-- **Lattice Half-Dirichlet `φ⁴₂` interacting measure** on `↥Ω → ℝ`. -/
def latHDMeasure (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m) (N : ℕ) (hN : 1 ≤ N)
    (lam Δc : ℝ) (Ω : Finset (Fin N × Fin N)) : Measure (↥Ω → ℝ) :=
  (ENNReal.ofReal (latHDPartition L hL m hm N hN lam Δc Ω)⁻¹) •
    (latDirGFFMeasure L hL m hm N hN Ω).withDensity
      (fun φ => ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L m N Δc Ω φ)))

theorem isProbabilityMeasure_latHDMeasure {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ) (Ω : Finset (Fin N × Fin N)) :
    IsProbabilityMeasure (latHDMeasure L hL m hm N hN lam Δc Ω) := by
  let B : ℝ := (latSpacing L N) ^ 2 * ∑ i : ↥Ω, (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc) ^ 2
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hZ_int := (latHD_nelson_uniform hL hm hB hlam.le hN Δc Ω le_rfl).1
  have hZ_pos : 0 < latHDPartition L hL m hm N hN lam Δc Ω :=
    lt_of_lt_of_le (Real.exp_pos _) (latHD_partition_bounds hL hm hB hlam.le hN Δc Ω le_rfl).1
  constructor
  rw [latHDMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul, ← ofReal_integral_eq_lintegral_ofReal hZ_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  change ENNReal.ofReal (latHDPartition L hL m hm N hN lam Δc Ω)⁻¹ *
    ENNReal.ofReal (latHDPartition L hL m hm N hN lam Δc Ω) = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]

/-- **Exact Ferromagnetic Measure Identification (`latHDMeasure_eq_ferroMeasure`):**
for `N ≥ 2` and `lam > 0`, `latHDMeasure` coincides identically with `ferroMeasure` with
single-site `φ⁴` measure `phi4SiteMeasure (latHDSiteQuad ...) (latHDSiteQuartic ...)` and
ferromagnetic nearest-neighbor coupling `latTorusCoupling N hN ≥ 0`. -/
theorem latHDMeasure_eq_ferroMeasure {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ) (Ω : Finset (Fin N × Fin N)) :
    let hN : 1 ≤ N := by omega
    latHDMeasure L hL m hm N hN lam Δc Ω =
      ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure (latHDSiteQuad L m N lam Δc) (latHDSiteQuartic L N lam))
        (fun i j : ↥Ω => latTorusCoupling N hN i.1 j.1) := by
  intro hN
  have hlam_s : 0 < latHDSiteQuartic L N lam := latHDSiteQuartic_pos hL hN hlam
  let a := latHDSiteQuad L m N lam Δc
  let lam_s := latHDSiteQuartic L N lam
  let J : ↥Ω → ↥Ω → ℝ := fun i j => latTorusCoupling N hN i.1 j.1
  have : IsProbabilityMeasure (latHDMeasure L hL m hm N hN lam Δc Ω) :=
    isProbabilityMeasure_latHDMeasure hL hm hN hlam Δc Ω
  have hprob_site : IsProbabilityMeasure (phi4SiteMeasure a lam_s) :=
    isProbabilityMeasure_phi4SiteMeasure a hlam_s
  have : IsProbabilityMeasure (ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure a lam_s) J) :=
    isProbabilityMeasure_ferroMeasure (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam_s) (fun _ => hlam_s) J)
  let E : (↥Ω → ℝ) → ℝ := fun φ =>
    (∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)) + pairEnergy J φ
  let w : (↥Ω → ℝ) → ℝ≥0∞ := fun φ => ENNReal.ofReal (Real.exp (E φ))
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((by fun_prop : Continuous fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)).measurable.add
        (measurable_pairEnergy J)))
  have hE_eq : ∀ φ : ↥Ω → ℝ,
      -(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ)) - lam * latDirWickActionHD L m N Δc Ω φ =
        E φ - 3 * lam * (latSpacing L N) ^ 2 * (Fintype.card (↥Ω) : ℝ) * (latFullVar L m N + Δc) ^ 2 := fun φ => by
    have hquad : -(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ)) =
        -((4 + (latSpacing L N) ^ 2 * m ^ 2) / 2) * ∑ i : ↥Ω, (φ i) ^ 2 + pairEnergy J φ := by
      simp only [dotProduct, Matrix.mulVec, latDirPrecision, Matrix.submatrix_apply, latTorusPrecision,
        Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub, pairEnergy, J, latTorusCoupling]
      have hdiag : ∑ i : ↥Ω, φ i * ∑ j : ↥Ω, (if i.1 = j.1 then 4 + (latSpacing L N) ^ 2 * m ^ 2 else 0) * φ j =
          (4 + (latSpacing L N) ^ 2 * m ^ 2) * ∑ i : ↥Ω, (φ i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i (fun j _ hji => by simp [Ne.symm hji]) (by simp)]
        simp; ring
      have hoff : ∑ i : ↥Ω, φ i * ∑ j : ↥Ω, latTorusAdj N hN i.1 j.1 * φ j =
          2 * ∑ i : ↥Ω, ∑ j : ↥Ω, (if i.1 = j.1 then 0 else (1 / 2 : ℝ) * latTorusAdj N hN i.1 j.1) * φ i * φ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i.1 = j.1
        · rw [if_pos hij, hij, latTorusAdj_self_eq_zero hN2]; ring
        · rw [if_neg hij]; ring
      rw [hdiag, hoff]; ring
    have hwick : -lam * latDirWickActionHD L m N Δc Ω φ =
        ∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 + 6 * lam * (latSpacing L N) ^ 2 * (latFullVar L m N + Δc) * (φ i) ^ 2) -
          3 * lam * (latSpacing L N) ^ 2 * (Fintype.card (↥Ω) : ℝ) * (latFullVar L m N + Δc) ^ 2 := by
      unfold latDirWickActionHD; dsimp only [lam_s, latHDSiteQuartic]
      rw [← mul_assoc, Finset.mul_sum]
      have h1 : ∀ i : ↥Ω, -lam * (latSpacing L N) ^ 2 * wickPoly 4 (latFullVar L m N + Δc) (φ i) =
          (-(lam * (latSpacing L N) ^ 2) * (φ i) ^ 4 + 6 * lam * (latSpacing L N) ^ 2 * (latFullVar L m N + Δc) * (φ i) ^ 2) -
            3 * lam * (latSpacing L N) ^ 2 * (latFullVar L m N + Δc) ^ 2 := fun i => by rw [wickPoly_four]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    rw [sub_eq_add_neg, ← neg_mul, hquad, hwick]
    have hcomb : -((4 + (latSpacing L N) ^ 2 * m ^ 2) / 2) * ∑ i : ↥Ω, (φ i) ^ 2 +
        ∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 + 6 * lam * (latSpacing L N) ^ 2 * (latFullVar L m N + Δc) * (φ i) ^ 2) =
        ∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [a, latHDSiteQuad]; ring
    dsimp only [E]; linarith
  obtain ⟨c_gff, h_gff⟩ := latDirGFFMeasure_eq_withDensity hL hm hN Ω
  have hm_gff : Measurable (fun φ : ↥Ω → ℝ => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ))))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun φ : ↥Ω → ℝ =>
      Real.exp (-(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ)))).measurable
  have hm_hd : Measurable (fun φ : ↥Ω → ℝ => ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L m N Δc Ω φ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_latDirWickActionHD L m N Δc Ω)))
  have h1 : latHDMeasure L hL m hm N hN lam Δc Ω =
      ((ENNReal.ofReal (latHDPartition L hL m hm N hN lam Δc Ω)⁻¹ * c_gff) *
        ENNReal.ofReal (Real.exp (-3 * lam * (latSpacing L N) ^ 2 * (Fintype.card (↥Ω) : ℝ) * (latFullVar L m N + Δc) ^ 2))) •
      (volume : Measure (↥Ω → ℝ)).withDensity w := by
    rw [latHDMeasure, h_gff, withDensity_smul_measure, smul_smul, ← withDensity_mul _ hm_gff hm_hd]
    have hfn : (fun φ => ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * (φ ⬝ᵥ (latDirPrecision L m N hN Ω *ᵥ φ))))) *
        (fun φ => ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L m N Δc Ω φ))) =
        (ENNReal.ofReal (Real.exp (-3 * lam * (latSpacing L N) ^ 2 * (Fintype.card (↥Ω) : ℝ) *
          (latFullVar L m N + Δc) ^ 2))) • w := funext fun φ => by
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, w]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      congr 2; linarith [hE_eq φ]
    rw [hfn, withDensity_smul _ hw_meas, smul_smul]
  have hm_site : Measurable (fun t : ℝ => ENNReal.ofReal (phi4SiteDensity a lam_s t)) :=
    ENNReal.measurable_ofReal.comp (by unfold phi4SiteDensity; fun_prop : Continuous _).measurable
  have hm_sum4 : Measurable (fun φ : ↥Ω → ℝ => ENNReal.ofReal (Real.exp (∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun φ : ↥Ω → ℝ =>
      Real.exp (∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2))).measurable
  have hm_fw : Measurable (fun φ : ↥Ω → ℝ => ENNReal.ofReal (ferroWeight J φ)) :=
    ENNReal.measurable_ofReal.comp (measurable_ferroWeight J)
  have hpi : Measure.pi (fun _ : ↥Ω => phi4SiteMeasure a lam_s) =
      (ENNReal.ofReal ((phi4SitePartition a lam_s)⁻¹ ^ (Fintype.card (↥Ω)))) •
        (volume : Measure (↥Ω → ℝ)).withDensity (fun φ => ENNReal.ofReal (Real.exp (∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)))) := by
    have hsite : (fun _ : ↥Ω => phi4SiteMeasure a lam_s) = fun _ : ↥Ω =>
        (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal ((phi4SitePartition a lam_s)⁻¹ * phi4SiteDensity a lam_s t)) :=
      funext fun _ => by
        rw [phi4SiteMeasure, ← withDensity_smul _ hm_site]
        congr 1; funext t; simp only [Pi.smul_apply, smul_eq_mul]
        exact (ENNReal.ofReal_mul (inv_nonneg.mpr (phi4SitePartition_pos a hlam_s).le)).symm
    rw [hsite]
    have : ∀ _ : ↥Ω, SigmaFinite ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal ((phi4SitePartition a lam_s)⁻¹ * phi4SiteDensity a lam_s t))) :=
      fun i => by rw [← congrFun hsite i]; exact IsFiniteMeasure.toSigmaFinite _
    rw [measure_pi_withDensity_ofReal (fun _ t => (phi4SitePartition a lam_s)⁻¹ * phi4SiteDensity a lam_s t)
      (fun _ t => mul_nonneg (inv_nonneg.mpr (phi4SitePartition_pos a hlam_s).le) (phi4SiteDensity_pos a lam_s t).le)
      (fun _ => (integrable_phi4SiteDensity a hlam_s).const_mul _)]
    have hprod : (fun φ : ↥Ω → ℝ => ENNReal.ofReal (∏ i : ↥Ω, ((phi4SitePartition a lam_s)⁻¹ * phi4SiteDensity a lam_s (φ i)))) =
        (ENNReal.ofReal ((phi4SitePartition a lam_s)⁻¹ ^ (Fintype.card (↥Ω)))) •
          (fun φ => ENNReal.ofReal (Real.exp (∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)))) := funext fun φ => by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, phi4SiteDensity,
        ← Real.exp_sum, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (phi4SitePartition_pos a hlam_s).le) _)
    rw [hprod, withDensity_smul _ hm_sum4]
  have h2 : ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure a lam_s) J =
      (ENNReal.ofReal (ferroPartition (fun _ : ↥Ω => phi4SiteMeasure a lam_s) J)⁻¹ *
        ENNReal.ofReal ((phi4SitePartition a lam_s)⁻¹ ^ (Fintype.card (↥Ω)))) •
      (volume : Measure (↥Ω → ℝ)).withDensity w := by
    rw [ferroMeasure, hpi, withDensity_smul_measure, smul_smul, ← withDensity_mul _ hm_sum4 hm_fw]
    congr 1; congr 1; funext φ; simp only [Pi.mul_apply, w, E, ferroWeight]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact probMeasure_eq_of_proportional_withDensity h1 h2

/-- Lattice Half-Dirichlet multi-index monomial moment `⟨φ^α⟩_{δ,Ω}^{HD}`. -/
def latHDMoment (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m) (N : ℕ) (hN : 1 ≤ N)
    (lam Δc : ℝ) (Ω : Finset (Fin N × Fin N)) (α : (Fin N × Fin N) → ℕ) : ℝ :=
  ∫ φ, monomial (fun i : ↥Ω => α i.1) φ ∂latHDMeasure L hL m hm N hN lam Δc Ω

/-- Exact identification `latHDMoment = volumeMoment` from `GKSMonotonicity.lean`. -/
theorem latHDMoment_eq_volumeMoment {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ)
    (Ω : Finset (Fin N × Fin N)) (α : (Fin N × Fin N) → ℕ) :
    let hN : 1 ≤ N := by omega
    latHDMoment L hL m hm N hN lam Δc Ω α =
      volumeMoment (fun _ => phi4SiteMeasure (latHDSiteQuad L m N lam Δc) (latHDSiteQuartic L N lam))
        (latTorusCoupling N hN) Ω α := by
  intro hN; unfold latHDMoment volumeMoment ferroMoment
  rw [latHDMeasure_eq_ferroMeasure hL hm hN2 hlam Δc Ω]

/-- **GKS-I Positivity and Volume Monotonicity for Lattice Half-Dirichlet Moments:**
`0 ≤ ⟨φ^α⟩_{δ,Ω₁}^{HD} ≤ ⟨φ^α⟩_{δ,Ω₂}^{HD}` for every `Ω₁ ⊆ Ω₂` and `α` supported in `Ω₁`. -/
theorem latHDMoment_monotone_volume {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ)
    {Ω₁ Ω₂ : Finset (Fin N × Fin N)} (hsub : Ω₁ ⊆ Ω₂)
    {α : (Fin N × Fin N) → ℕ} (hα : ∀ x ∉ Ω₁, α x = 0) :
    let hN : 1 ≤ N := by omega
    0 ≤ latHDMoment L hL m hm N hN lam Δc Ω₁ α ∧
      latHDMoment L hL m hm N hN lam Δc Ω₁ α ≤ latHDMoment L hL m hm N hN lam Δc Ω₂ α := by
  intro hN
  rw [latHDMoment_eq_volumeMoment hL hm hN2 hlam Δc Ω₁ α, latHDMoment_eq_volumeMoment hL hm hN2 hlam Δc Ω₂ α]
  have hlam_s : 0 < latHDSiteQuartic L N lam := latHDSiteQuartic_pos hL hN hlam
  let ν : (Fin N × Fin N) → Measure ℝ :=
    fun _ => phi4SiteMeasure (latHDSiteQuad L m N lam Δc) (latHDSiteQuartic L N lam)
  have hprob : ∀ x : Fin N × Fin N, IsProbabilityMeasure (ν x) :=
    fun _ => isProbabilityMeasure_phi4SiteMeasure _ hlam_s
  have heven : ∀ x : Fin N × Fin N, (ν x).map Neg.neg = ν x :=
    fun _ => phi4SiteMeasure_even _ hlam_s
  have hfi1 : FerroIntegrable (fun i : ↥Ω₁ => ν i.1) (fun i j => latTorusCoupling N hN i.1 j.1) :=
    ferroIntegrable_phi4 (fun _ => _) (fun _ => _) (fun _ => hlam_s) _
  have hfi2 : FerroIntegrable (fun i : ↥Ω₂ => ν i.1) (fun i j => latTorusCoupling N hN i.1 j.1) :=
    ferroIntegrable_phi4 (fun _ => _) (fun _ => _) (fun _ => hlam_s) _
  constructor
  · exact @gks1_nonneg (↥Ω₁) _ (fun i => ν i.1) (fun i => hprob i.1) (fun i => heven i.1)
      (fun i j => latTorusCoupling N hN i.1 j.1) (fun i j => latTorusCoupling_nonneg N hN i.1 j.1) hfi1 (fun i => α i.1)
  · exact @ferroMoment_monotone_volume (Fin N × Fin N) _ ν hprob heven
      (latTorusCoupling N hN) (latTorusCoupling_nonneg N hN) Ω₁ Ω₂ hsub hfi2 α hα

/-- Lattice Half-Dirichlet smeared `n`-point Schwinger function
`S_{δ,Ω}^{HD}(f₁, …, f_n) = ∫ ∏_k (δ² ∑_{i ∈ Ω} f_k(i) φ(i)) ∂μ_{δ,Ω}^{HD}`. -/
def latHDSchwinger (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m) (N : ℕ) (hN : 1 ≤ N)
    (lam Δc : ℝ) (Ω : Finset (Fin N × Fin N)) {n : ℕ} (f : Fin n → (Fin N × Fin N) → ℝ) : ℝ :=
  ∫ φ, ∏ k : Fin n, ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i)
    ∂latHDMeasure L hL m hm N hN lam Δc Ω

/-- **GKS Volume Monotonicity for Smeared Lattice Half-Dirichlet Schwinger Functions:**
for `Ω₁ ⊆ Ω₂` and nonnegative test functions `f_k ≥ 0` supported in `Ω₁`,
`0 ≤ S_{δ,Ω₁}^{HD}(f) ≤ S_{δ,Ω₂}^{HD}(f)`. -/
theorem latHDSchwinger_monotone_volume {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ)
    {Ω₁ Ω₂ : Finset (Fin N × Fin N)} (hsub : Ω₁ ⊆ Ω₂)
    {n : ℕ} {f : Fin n → (Fin N × Fin N) → ℝ}
    (hf_nn : ∀ k x, 0 ≤ f k x) (hf_supp : ∀ k, ∀ x ∉ Ω₁, f k x = 0) :
    let hN : 1 ≤ N := by omega
    0 ≤ latHDSchwinger L hL m hm N hN lam Δc Ω₁ f ∧
      latHDSchwinger L hL m hm N hN lam Δc Ω₁ f ≤ latHDSchwinger L hL m hm N hN lam Δc Ω₂ f := by
  classical
  intro hN
  have hlam_s := latHDSiteQuartic_pos hL hN hlam
  set a := latHDSiteQuad L m N lam Δc
  set lam_s := latHDSiteQuartic L N lam
  have : IsProbabilityMeasure (phi4SiteMeasure a lam_s) := isProbabilityMeasure_phi4SiteMeasure a hlam_s
  let mult : (Fin n → Fin N × Fin N) → (Fin N × Fin N) → ℕ := fun s x =>
    (Finset.univ.filter fun k : Fin n => s k = x).card
  have hexp : ∀ (Ω : Finset (Fin N × Fin N)), (∀ k, ∀ x ∉ Ω, f k x = 0) →
      latHDSchwinger L hL m hm N hN lam Δc Ω f =
        ((latSpacing L N) ^ 2) ^ n * ∑ s : Fin n → Fin N × Fin N,
          (∏ k : Fin n, f k (s k)) * latHDMoment L hL m hm N hN lam Δc Ω (mult s) := fun Ω hsupp => by
    have hpt : ∀ φ : ↥Ω → ℝ,
        ∏ k : Fin n, ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i) =
          ((latSpacing L N) ^ 2) ^ n * ∑ s : Fin n → Fin N × Fin N,
            (∏ k : Fin n, f k (s k)) * monomial (fun i : ↥Ω => mult s i.1) φ := fun φ => by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hsum_eq : ∀ k : Fin n, ∑ i : ↥Ω, f k i.1 * φ i =
          ∑ x : Fin N × Fin N, if hx : x ∈ Ω then f k x * φ ⟨x, hx⟩ else 0 := fun k => by
        rw [(Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [hx]).symm, ← Finset.sum_coe_sort Ω]
        exact Finset.sum_congr rfl fun i _ => by simp [i.2]
      simp_rw [hsum_eq, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : ∀ k : Fin n, s k ∈ Ω
      · simp only [hs, ↓reduceDIte, Finset.prod_mul_distrib]; congr 1
        unfold monomial
        rw [← Finset.prod_fiberwise_of_maps_to (g := fun k : Fin n => (⟨s k, hs k⟩ : ↥Ω))
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]), Finset.prod_const]
        congr 1; exact congrArg Finset.card (Finset.filter_congr fun k _ => by simp [Subtype.ext_iff])
      · push Not at hs; obtain ⟨k₀, hk₀⟩ := hs
        rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀]),
          Finset.prod_eq_zero (Finset.mem_univ k₀) (hsupp k₀ (s k₀) hk₀), zero_mul]
    have hint_mon : ∀ α : (Fin N × Fin N) → ℕ,
        Integrable (fun φ : ↥Ω → ℝ => monomial (fun i : ↥Ω => α i.1) φ) (latHDMeasure L hL m hm N hN lam Δc Ω) := fun α => by
      let JΩ : ↥Ω → ↥Ω → ℝ := fun i j => latTorusCoupling N hN i.1 j.1
      rw [latHDMeasure_eq_ferroMeasure hL hm hN2 hlam Δc Ω]
      change Integrable (fun φ : ↥Ω → ℝ => monomial (fun i : ↥Ω => α i.1) φ)
        (ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure a lam_s) JΩ)
      rw [ferroMeasure]
      have hfi := ferroIntegrable_phi4 (fun _ : ↥Ω => a) (fun _ => lam_s) (fun _ => hlam_s) JΩ
      have hne0 : ENNReal.ofReal (ferroPartition (fun _ : ↥Ω => phi4SiteMeasure a lam_s) JΩ)⁻¹ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ferroPartition_pos hfi))).ne'
      have hm_fw : Measurable (fun x : ↥Ω → ℝ => ENNReal.ofReal (ferroWeight JΩ x)) :=
        ENNReal.measurable_ofReal.comp (measurable_ferroWeight JΩ)
      rw [integrable_smul_measure hne0 ENNReal.ofReal_ne_top,
        integrable_withDensity_iff hm_fw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact (integrable_monomial_mul_ferroWeight hfi (fun i : ↥Ω => α i.1)).congr (Eventually.of_forall fun φ => by
        dsimp only; rw [ENNReal.toReal_ofReal (ferroWeight_pos JΩ φ).le, mul_comm])
    unfold latHDSchwinger latHDMoment
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun s _ => (hint_mon (mult s)).const_mul _]
    congr 1; exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  rw [hexp Ω₁ hf_supp, hexp Ω₂ (fun k x hx => hf_supp k x (fun h => hx (hsub h)))]
  constructor
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ?_)
    by_cases hs : ∀ k, s k ∈ Ω₁
    · exact mul_nonneg (Finset.prod_nonneg fun k _ => hf_nn k (s k))
        (latHDMoment_monotone_volume hL hm hN2 hlam Δc hsub (fun x hx => by
          simp only [mult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun k _ h => hx (h ▸ hs k))).1
    · push Not at hs; obtain ⟨k₀, hk₀⟩ := hs
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (hf_supp k₀ (s k₀) hk₀), zero_mul]
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
    by_cases hs : ∀ k, s k ∈ Ω₁
    · exact mul_le_mul_of_nonneg_left
        (latHDMoment_monotone_volume hL hm hN2 hlam Δc hsub (fun x hx => by
          simp only [mult, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun k _ h => hx (h ▸ hs k))).2
        (Finset.prod_nonneg fun k _ => hf_nn k (s k))
    · push Not at hs; obtain ⟨k₀, hk₀⟩ := hs
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (hf_supp k₀ (s k₀) hk₀), zero_mul, zero_mul]

end

end SymmetryPhysics.QFT2D.Phi42D
