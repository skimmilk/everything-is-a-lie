/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonExp
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonConditioning

/-!
# Uniform-in-`δ` Lattice Half-Dirichlet & Full-Dirichlet Nelson Bounds via Gaussian Conditioning

Transfers the uniform-in-`δ` lattice torus Nelson estimate (`LatticeTorusNelsonExp`) to the lattice
Dirichlet GFF measure `μ_{δ,Ω}^D` using the exact Gaussian conditioning identity
`φ_D + S η ~ φ_T|_Ω` (`LatticeTorusNelsonConditioning`) and the Hermite martingale property
`wickPoly_four_martingale` (`GaussianConditioning`):

1. **Half-Dirichlet Exponential Integrability (`latHD_nelson_uniform`):** whenever
   `δ² ∑_{i : ↥Ω} (C_T(i, i) - C_Ω(i, i) + Δc)² ≤ B`,
   `∫ exp (-α V_{δ,Ω}^{HD}) ∂μ_{δ,Ω}^D ≤ latNelsonBound L m B α` uniformly in `N`.
2. **Full-Dirichlet Exponential Integrability (`latFD_nelson_uniform`):** for every subset `Ω` with
   zero deficit hypothesis, `∫ exp (-α V_{δ,Ω}^{FD}) ∂μ_{δ,Ω}^D ≤ latNelsonBound L m 0 α`.
3. **Two-Sided Partition-Function Bounds (`latHD_partition_bounds`):**
   `exp (-3 λ B) ≤ Z_{δ,Ω}^{HD} ≤ latNelsonBound L m B λ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Lattice Half-Dirichlet quartic interaction on `↥Ω → ℝ` with Wick constant `c_δ + Δc`. -/
def latDirWickActionHD (L m : ℝ) (N : ℕ) (Δc : ℝ) (Ω : Finset (Fin N × Fin N))
    (φ : ↥Ω → ℝ) : ℝ :=
  (latSpacing L N) ^ 2 * ∑ i : ↥Ω, wickPoly 4 (latFullVar L m N + Δc) (φ i)

/-- Lattice Full-Dirichlet quartic interaction on `↥Ω → ℝ` with site-dependent variance `C_Ω(i, i)`. -/
def latDirWickActionFD (L m : ℝ) (N : ℕ) (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N))
    (φ : ↥Ω → ℝ) : ℝ :=
  (latSpacing L N) ^ 2 * ∑ i : ↥Ω, wickPoly 4 (latDirCovMat L m N hN Ω i i) (φ i)

theorem continuous_latDirWickActionHD (L m : ℝ) (N : ℕ) (Δc : ℝ) (Ω : Finset (Fin N × Fin N)) :
    Continuous (latDirWickActionHD L m N Δc Ω) := by
  unfold latDirWickActionHD
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
    (continuous_wickPoly 4 _).comp (continuous_apply i))

theorem measurable_latDirWickActionHD (L m : ℝ) (N : ℕ) (Δc : ℝ) (Ω : Finset (Fin N × Fin N)) :
    Measurable (latDirWickActionHD L m N Δc Ω) :=
  (continuous_latDirWickActionHD L m N Δc Ω).measurable

/-- **Uniform-in-`δ` Half-Dirichlet Exponential Integrability via Gaussian Conditioning:**
whenever `δ² ∑_{i : ↥Ω} (C_T(i, i) - C_Ω(i, i) + Δc)² ≤ B`, `exp (-α V_{δ,Ω}^{HD})` is integrable
under `latDirGFFMeasure` with integral bounded by `latNelsonBound L m B α` (independent of `N`). -/
theorem latHD_nelson_uniform {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N)
    (Δc : ℝ) (Ω : Finset (Fin N × Fin N))
    (hdef : (latSpacing L N) ^ 2 * ∑ i : ↥Ω,
      (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc) ^ 2 ≤ B) :
    Integrable (fun φ => Real.exp (-α * latDirWickActionHD L m N Δc Ω φ))
        (latDirGFFMeasure L hL m hm N hN Ω) ∧
      ∫ φ, Real.exp (-α * latDirWickActionHD L m N Δc Ω φ) ∂latDirGFFMeasure L hL m hm N hN Ω ≤
        latNelsonBound L m B α := by
  classical
  obtain ⟨S, hS⟩ := psd_exists_sqrt (latDirCov_le_latTorusCov_psd hL hm hN Ω)
  let f : Fin N × Fin N → ℝ := fun x => if x ∈ Ω then 1 else 0
  let h : Fin N × Fin N → ℝ := fun x =>
    if hx : x ∈ Ω then latFullVar L m N - latDirCovMat L m N hN Ω ⟨x, hx⟩ ⟨x, hx⟩ + Δc else 0
  have hh_L2 : (latSpacing L N) ^ 2 * ∑ x : Fin N × Fin N, f x * (h x) ^ 2 ≤ B := by
    have heq : ∑ x : Fin N × Fin N, f x * (h x) ^ 2 =
        ∑ i : ↥Ω, (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [f, hx], ← Finset.sum_coe_sort Ω]
      exact Finset.sum_congr rfl fun i _ => by simp [f, h, i.2]
    rwa [heq]
  obtain ⟨hT_int, hT_le⟩ := latTorus_nelson_shifted_uniform hL hm hB hα hN (f := f) (h := h)
    (fun x => by dsimp only [f]; split_ifs <;> norm_num)
    (fun x => by dsimp only [f]; split_ifs <;> norm_num) hh_L2
  let V_res : (↥Ω → ℝ) → ℝ := fun ψ =>
    (latSpacing L N) ^ 2 * ∑ i : ↥Ω,
      wickPoly 4 (latFullVar L m N + (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc)) (ψ i)
  have hV_eq : ∀ φ : Fin N × Fin N → ℝ, latWickActionShifted L m N f h φ = V_res (Finset.restrict Ω φ) := fun φ => by
    unfold latWickActionShifted; dsimp only [V_res]; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [f, hx], ← Finset.sum_coe_sort Ω]
    exact Finset.sum_congr rfl fun i _ => by simp [f, h, i.2]
  have hV_meas : Measurable V_res :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply i))
  have hmart : ∀ φ : ↥Ω → ℝ,
      Integrable (fun z => V_res (φ + S *ᵥ z)) (stdGaussianPi (↥Ω)) ∧
      ∫ z, V_res (φ + S *ᵥ z) ∂stdGaussianPi (↥Ω) = latDirWickActionHD L m N Δc Ω φ := fun φ => by
    have h1i : ∀ i : ↥Ω,
        Integrable (fun z => wickPoly 4 (latFullVar L m N + (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc))
          (φ i + (S *ᵥ z) i)) (stdGaussianPi (↥Ω)) ∧
        ∫ z, wickPoly 4 (latFullVar L m N + (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc))
          (φ i + (S *ᵥ z) i) ∂stdGaussianPi (↥Ω) = wickPoly 4 (latFullVar L m N + Δc) (φ i) := fun i => by
      let a : ↥Ω → ℝ := fun j => S i j
      have hlin : (fun z : ↥Ω → ℝ => (S *ᵥ z) i) = fun z => ∑ j : ↥Ω, a j * z j := rfl
      have hvar : ∑ j : ↥Ω, (a j) ^ 2 = latFullVar L m N - latDirCovMat L m N hN Ω i i := by
        have hSii := congrFun (congrFun hS i) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.submatrix_apply,
          latTorusCovMat, Matrix.of_apply, latCov_self, ← sq] at hSii
        simpa only [latFullVar] using hSii
      have hdiff_nn : 0 ≤ latFullVar L m N - latDirCovMat L m N hN Ω i i :=
        sub_nonneg.mpr (latDirCov_diag_le hL hm hN Ω i)
      let v₂ : ℝ≥0 := (latFullVar L m N - latDirCovMat L m N hN Ω i i).toNNReal
      have hv₂ : (v₂ : ℝ) = latFullVar L m N - latDirCovMat L m N hN Ω i i := Real.coe_toNNReal _ hdiff_nn
      have hlaw : (stdGaussianPi (↥Ω)).map (fun z : ↥Ω → ℝ => (S *ᵥ z) i) = gaussianReal 0 v₂ := by
        rw [hlin, stdGaussianPi_linear_map_eq a, hvar]
      let g : ℝ → ℝ := fun y => wickPoly 4 ((latFullVar L m N + Δc) + (v₂ : ℝ)) (φ i + y)
      have hg_cont : Continuous g := (continuous_wickPoly 4 _).comp (continuous_const.add continuous_id)
      have hg_eq : ∀ z, wickPoly 4 (latFullVar L m N + (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc))
          (φ i + (S *ᵥ z) i) = g ((S *ᵥ z) i) := fun z => by
        dsimp only [g]; rw [hv₂]; congr 1; ring
      have hg_int : Integrable g (gaussianReal 0 v₂) := by
        have hi := integrable_pow_gaussianReal_all v₂
        let c1 : ℝ := 4 * φ i ^ 3 - 12 * (latFullVar L m N + Δc + (v₂ : ℝ)) * φ i
        have hexp : g = fun y => (φ i ^ 4 - 6 * (latFullVar L m N + Δc + (v₂ : ℝ)) * φ i ^ 2 +
            3 * (latFullVar L m N + Δc + (v₂ : ℝ)) ^ 2) + c1 * y +
            (6 * φ i ^ 2 - 6 * (latFullVar L m N + Δc + (v₂ : ℝ))) * y ^ 2 +
            (4 * φ i) * y ^ 3 + y ^ 4 := funext fun y => by dsimp only [g, c1]; rw [wickPoly_four]; ring
        rw [hexp]
        have hi1 : Integrable (fun y : ℝ => c1 * y) (gaussianReal 0 v₂) :=
          ((hi 1).const_mul c1).congr (Eventually.of_forall fun _ => by simp)
        exact ((((integrable_const _).add hi1).add ((hi 2).const_mul _)).add ((hi 3).const_mul _)).add (hi 4)
      have hm_lin : Measurable (fun z : ↥Ω → ℝ => (S *ᵥ z) i) := by fun_prop
      simp_rw [hg_eq]
      refine ⟨(integrable_map_measure hg_cont.aestronglyMeasurable hm_lin.aemeasurable).mp (hlaw.symm ▸ hg_int), ?_⟩
      rw [← integral_map hm_lin.aemeasurable hg_cont.aestronglyMeasurable, hlaw]
      exact wickPoly_four_martingale (latFullVar L m N + Δc) v₂ (φ i)
    refine ⟨(integrable_finsetSum Finset.univ fun i _ => (h1i i).1).const_mul _, ?_⟩
    dsimp only [V_res, latDirWickActionHD]; simp only [Pi.add_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (h1i i).1]
    congr 1; exact Finset.sum_congr rfl fun i _ => (h1i i).2
  have hmeas_F : Measurable (fun ψ : ↥Ω → ℝ => ENNReal.ofReal (Real.exp (-α * V_res ψ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas))
  have hmeas_add : Measurable (fun p : (↥Ω → ℝ) × (↥Ω → ℝ) => p.1 + S *ᵥ p.2) := by fun_prop
  have hlint : ∫⁻ φ, ENNReal.ofReal (Real.exp (-α * latDirWickActionHD L m N Δc Ω φ))
        ∂latDirGFFMeasure L hL m hm N hN Ω ≤ ENNReal.ofReal (latNelsonBound L m B α) := by
    have hpt : ∀ φ : ↥Ω → ℝ,
        ENNReal.ofReal (Real.exp (-α * latDirWickActionHD L m N Δc Ω φ)) ≤
          ∫⁻ z, ENNReal.ofReal (Real.exp (-α * V_res (φ + S *ᵥ z))) ∂stdGaussianPi (↥Ω) := fun φ => by
      have hJ := lintegral_exp_neg_ge_of_integrable ((hmart φ).1.const_mul α)
      simpa only [integral_const_mul, (hmart φ).2, neg_mul] using hJ
    calc ∫⁻ φ, ENNReal.ofReal (Real.exp (-α * latDirWickActionHD L m N Δc Ω φ)) ∂latDirGFFMeasure L hL m hm N hN Ω
        ≤ ∫⁻ φ, ∫⁻ z, ENNReal.ofReal (Real.exp (-α * V_res (φ + S *ᵥ z))) ∂stdGaussianPi (↥Ω)
            ∂latDirGFFMeasure L hL m hm N hN Ω := lintegral_mono hpt
      _ = ∫⁻ p, ENNReal.ofReal (Real.exp (-α * V_res (p.1 + S *ᵥ p.2)))
            ∂((latDirGFFMeasure L hL m hm N hN Ω).prod (stdGaussianPi (↥Ω))) :=
          (lintegral_prod _ (hmeas_F.comp hmeas_add).aemeasurable).symm
      _ = ∫⁻ ψ, ENNReal.ofReal (Real.exp (-α * V_res ψ))
            ∂(((latDirGFFMeasure L hL m hm N hN Ω).prod (stdGaussianPi (↥Ω))).map (fun p => p.1 + S *ᵥ p.2)) :=
          (lintegral_map hmeas_F hmeas_add).symm
      _ = ∫⁻ ψ, ENNReal.ofReal (Real.exp (-α * V_res ψ)) ∂((latTorusGFFMeasure L hL m hm N).map (Finset.restrict Ω)) := by
          rw [latDir_add_law_eq_latTorus hL hm hN Ω hS]
      _ = ∫⁻ φ, ENNReal.ofReal (Real.exp (-α * latWickActionShifted L m N f h φ)) ∂latTorusGFFMeasure L hL m hm N := by
          rw [lintegral_map hmeas_F (Finset.measurable_restrict Ω)]; simp_rw [hV_eq]
      _ = ENNReal.ofReal (∫ φ, Real.exp (-α * latWickActionShifted L m N f h φ) ∂latTorusGFFMeasure L hL m hm N) :=
          (ofReal_integral_eq_lintegral_ofReal hT_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal (latNelsonBound L m B α) := ENNReal.ofReal_le_ofReal hT_le
  have hmeas_exp : Measurable (fun φ => Real.exp (-α * latDirWickActionHD L m N Δc Ω φ)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_latDirWickActionHD L m N Δc Ω))
  have hint : Integrable (fun φ => Real.exp (-α * latDirWickActionHD L m N Δc Ω φ)) (latDirGFFMeasure L hL m hm N hN Ω) :=
    ⟨hmeas_exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr
      (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (le_trans (integral_nonneg fun _ => (Real.exp_pos _).le) hT_le),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact hlint

/-- **Uniform-in-`δ` Full-Dirichlet Exponential Integrability (arbitrary `Ω`, zero deficit hypothesis):**
for every `Ω : Finset (Fin N × Fin N)`, `∫ exp (-α V_{δ,Ω}^{FD}) ∂μ_{δ,Ω}^D ≤ latNelsonBound L m 0 α`. -/
theorem latFD_nelson_uniform {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) :
    Integrable (fun φ => Real.exp (-α * latDirWickActionFD L m N hN Ω φ))
        (latDirGFFMeasure L hL m hm N hN Ω) ∧
      ∫ φ, Real.exp (-α * latDirWickActionFD L m N hN Ω φ) ∂latDirGFFMeasure L hL m hm N hN Ω ≤
        latNelsonBound L m 0 α := by
  classical
  obtain ⟨S, hS⟩ := psd_exists_sqrt (latDirCov_le_latTorusCov_psd hL hm hN Ω)
  let f : Fin N × Fin N → ℝ := fun x => if x ∈ Ω then 1 else 0
  obtain ⟨hT_int, hT_le⟩ := latTorus_nelson_shifted_uniform hL hm le_rfl hα hN (f := f) (h := fun _ => 0)
    (fun x => by dsimp only [f]; split_ifs <;> norm_num)
    (fun x => by dsimp only [f]; split_ifs <;> norm_num) (by simp)
  let V_res : (↥Ω → ℝ) → ℝ := fun ψ => (latSpacing L N) ^ 2 * ∑ i : ↥Ω, wickPoly 4 (latFullVar L m N) (ψ i)
  have hV_eq : ∀ φ : Fin N × Fin N → ℝ, latWickActionShifted L m N f (fun _ => 0) φ = V_res (Finset.restrict Ω φ) := fun φ => by
    unfold latWickActionShifted; dsimp only [V_res]; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [f, hx], ← Finset.sum_coe_sort Ω]
    exact Finset.sum_congr rfl fun i _ => by simp [f, i.2]
  have hV_meas : Measurable V_res :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply i))
  have hmart : ∀ φ : ↥Ω → ℝ,
      Integrable (fun z => V_res (φ + S *ᵥ z)) (stdGaussianPi (↥Ω)) ∧
      ∫ z, V_res (φ + S *ᵥ z) ∂stdGaussianPi (↥Ω) = latDirWickActionFD L m N hN Ω φ := fun φ => by
    have h1i : ∀ i : ↥Ω,
        Integrable (fun z => wickPoly 4 (latFullVar L m N) (φ i + (S *ᵥ z) i)) (stdGaussianPi (↥Ω)) ∧
        ∫ z, wickPoly 4 (latFullVar L m N) (φ i + (S *ᵥ z) i) ∂stdGaussianPi (↥Ω) =
          wickPoly 4 (latDirCovMat L m N hN Ω i i) (φ i) := fun i => by
      let a : ↥Ω → ℝ := fun j => S i j
      have hvar : ∑ j : ↥Ω, (a j) ^ 2 = latFullVar L m N - latDirCovMat L m N hN Ω i i := by
        have hSii := congrFun (congrFun hS i) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.submatrix_apply,
          latTorusCovMat, Matrix.of_apply, latCov_self, ← sq] at hSii
        simpa only [latFullVar] using hSii
      let v₂ : ℝ≥0 := (latFullVar L m N - latDirCovMat L m N hN Ω i i).toNNReal
      have hv₂ : (v₂ : ℝ) = latFullVar L m N - latDirCovMat L m N hN Ω i i :=
        Real.coe_toNNReal _ (sub_nonneg.mpr (latDirCov_diag_le hL hm hN Ω i))
      have hlaw : (stdGaussianPi (↥Ω)).map (fun z : ↥Ω → ℝ => (S *ᵥ z) i) = gaussianReal 0 v₂ := by
        change (stdGaussianPi (↥Ω)).map (fun z : ↥Ω → ℝ => ∑ j, a j * z j) = _; rw [stdGaussianPi_linear_map_eq a, hvar]
      let g : ℝ → ℝ := fun y => wickPoly 4 (latDirCovMat L m N hN Ω i i + (v₂ : ℝ)) (φ i + y)
      have hg_cont : Continuous g := (continuous_wickPoly 4 _).comp (continuous_const.add continuous_id)
      have hg_eq : ∀ z, wickPoly 4 (latFullVar L m N) (φ i + (S *ᵥ z) i) = g ((S *ᵥ z) i) := fun z => by
        dsimp only [g]; rw [hv₂]; congr 1; ring
      have hg_int : Integrable g (gaussianReal 0 v₂) := by
        have hi := integrable_pow_gaussianReal_all v₂
        let c1 : ℝ := 4 * φ i ^ 3 - 12 * (latDirCovMat L m N hN Ω i i + (v₂ : ℝ)) * φ i
        have hexp : g = fun y => (φ i ^ 4 - 6 * (latDirCovMat L m N hN Ω i i + (v₂ : ℝ)) * φ i ^ 2 +
            3 * (latDirCovMat L m N hN Ω i i + (v₂ : ℝ)) ^ 2) + c1 * y +
            (6 * φ i ^ 2 - 6 * (latDirCovMat L m N hN Ω i i + (v₂ : ℝ))) * y ^ 2 +
            (4 * φ i) * y ^ 3 + y ^ 4 := funext fun y => by dsimp only [g, c1]; rw [wickPoly_four]; ring
        rw [hexp]
        have hi1 : Integrable (fun y : ℝ => c1 * y) (gaussianReal 0 v₂) :=
          ((hi 1).const_mul c1).congr (Eventually.of_forall fun _ => by simp)
        exact ((((integrable_const _).add hi1).add ((hi 2).const_mul _)).add ((hi 3).const_mul _)).add (hi 4)
      have hm_lin : Measurable (fun z : ↥Ω → ℝ => (S *ᵥ z) i) := by fun_prop
      simp_rw [hg_eq]
      refine ⟨(integrable_map_measure hg_cont.aestronglyMeasurable hm_lin.aemeasurable).mp (hlaw.symm ▸ hg_int), ?_⟩
      rw [← integral_map hm_lin.aemeasurable hg_cont.aestronglyMeasurable, hlaw]
      exact wickPoly_four_martingale (latDirCovMat L m N hN Ω i i) v₂ (φ i)
    refine ⟨(integrable_finsetSum Finset.univ fun i _ => (h1i i).1).const_mul _, ?_⟩
    dsimp only [V_res, latDirWickActionFD]; simp only [Pi.add_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (h1i i).1]
    congr 1; exact Finset.sum_congr rfl fun i _ => (h1i i).2
  have hmeas_F : Measurable (fun ψ : ↥Ω → ℝ => ENNReal.ofReal (Real.exp (-α * V_res ψ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas))
  have hmeas_add : Measurable (fun p : (↥Ω → ℝ) × (↥Ω → ℝ) => p.1 + S *ᵥ p.2) := by fun_prop
  have hlint : ∫⁻ φ, ENNReal.ofReal (Real.exp (-α * latDirWickActionFD L m N hN Ω φ))
        ∂latDirGFFMeasure L hL m hm N hN Ω ≤ ENNReal.ofReal (latNelsonBound L m 0 α) := by
    calc _ ≤ ∫⁻ φ, ∫⁻ z, ENNReal.ofReal (Real.exp (-α * V_res (φ + S *ᵥ z))) ∂stdGaussianPi (↥Ω)
              ∂latDirGFFMeasure L hL m hm N hN Ω :=
            lintegral_mono fun φ => by simpa only [integral_const_mul, (hmart φ).2, neg_mul] using
              lintegral_exp_neg_ge_of_integrable ((hmart φ).1.const_mul α)
      _ = ∫⁻ p, ENNReal.ofReal (Real.exp (-α * V_res (p.1 + S *ᵥ p.2)))
            ∂((latDirGFFMeasure L hL m hm N hN Ω).prod (stdGaussianPi (↥Ω))) :=
            (lintegral_prod _ (hmeas_F.comp hmeas_add).aemeasurable).symm
      _ = ∫⁻ ψ, ENNReal.ofReal (Real.exp (-α * V_res ψ)) ∂((latTorusGFFMeasure L hL m hm N).map (Finset.restrict Ω)) := by
            rw [← latDir_add_law_eq_latTorus hL hm hN Ω hS, lintegral_map hmeas_F hmeas_add]
      _ = ENNReal.ofReal (∫ φ, Real.exp (-α * latWickActionShifted L m N f (fun _ => 0) φ) ∂latTorusGFFMeasure L hL m hm N) := by
            rw [lintegral_map hmeas_F (Finset.measurable_restrict Ω)]; simp_rw [← hV_eq]
            exact (ofReal_integral_eq_lintegral_ofReal hT_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal (latNelsonBound L m 0 α) := ENNReal.ofReal_le_ofReal hT_le
  have hmeas_exp : Measurable (fun φ => Real.exp (-α * latDirWickActionFD L m N hN Ω φ)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ => (continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply i))))
  have hint : Integrable (fun φ => Real.exp (-α * latDirWickActionFD L m N hN Ω φ)) (latDirGFFMeasure L hL m hm N hN Ω) :=
    ⟨hmeas_exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr
      (lt_of_le_of_lt hlint ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (le_trans (integral_nonneg fun _ => (Real.exp_pos _).le) hT_le),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact hlint

/-- Lattice Half-Dirichlet partition function `Z_{δ,Ω}^{HD} = ∫ exp (-λ V_{δ,Ω}^{HD}) ∂μ_{δ,Ω}^D`. -/
def latHDPartition (L : ℝ) (hL : 0 < L) (m : ℝ) (hm : 0 < m) (N : ℕ) (hN : 1 ≤ N)
    (lam Δc : ℝ) (Ω : Finset (Fin N × Fin N)) : ℝ :=
  ∫ φ, Real.exp (-lam * latDirWickActionHD L m N Δc Ω φ) ∂latDirGFFMeasure L hL m hm N hN Ω

/-- Two-sided uniform-in-`δ` bounds on `Z_{δ,Ω}^{HD}`: `exp (-3 λ B) ≤ Z_{δ,Ω}^{HD} ≤ latNelsonBound L m B λ`. -/
theorem latHD_partition_bounds {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {B lam : ℝ} (hB : 0 ≤ B) (hlam : 0 ≤ lam) {N : ℕ} (hN : 1 ≤ N)
    (Δc : ℝ) (Ω : Finset (Fin N × Fin N))
    (hdef : (latSpacing L N) ^ 2 * ∑ i : ↥Ω,
      (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc) ^ 2 ≤ B) :
    Real.exp (-3 * lam * B) ≤ latHDPartition L hL m hm N hN lam Δc Ω ∧
      latHDPartition L hL m hm N hN lam Δc Ω ≤ latNelsonBound L m B lam := by
  obtain ⟨hZ_int, hZ_ub⟩ := latHD_nelson_uniform hL hm hB hlam hN Δc Ω hdef
  have hEV : Integrable (latDirWickActionHD L m N Δc Ω) (latDirGFFMeasure L hL m hm N hN Ω) ∧
      ∫ φ, latDirWickActionHD L m N Δc Ω φ ∂latDirGFFMeasure L hL m hm N hN Ω =
        3 * (latSpacing L N) ^ 2 * ∑ i : ↥Ω, (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc) ^ 2 := by
    have h1i : ∀ i : ↥Ω,
        Integrable (fun φ : ↥Ω → ℝ => wickPoly 4 (latFullVar L m N + Δc) (φ i)) (latDirGFFMeasure L hL m hm N hN Ω) ∧
        ∫ φ, wickPoly 4 (latFullVar L m N + Δc) (φ i) ∂latDirGFFMeasure L hL m hm N hN Ω =
          3 * (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc) ^ 2 := fun i => by
      let v : ℝ≥0 := (latDirCovMat L m N hN Ω i i).toNNReal
      have hlaw : (latDirGFFMeasure L hL m hm N hN Ω).map (fun φ : ↥Ω → ℝ => φ i) = gaussianReal 0 v := by
        simpa [Pi.single_apply, Matrix.mulVec_single, v] using latDir_linear_law_eq hL hm hN Ω (Pi.single i 1)
      have hvi : 0 ≤ latDirCovMat L m N hN Ω i i := by
        have := (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg (Pi.single i 1)
        simpa [star_trivial, Matrix.mulVec_single] using this
      have hv : (v : ℝ) = latDirCovMat L m N hN Ω i i := Real.coe_toNNReal _ hvi
      have hi := integrable_pow_gaussianReal_all v
      obtain ⟨_, h2, _, h4⟩ := integral_pow_gaussianReal_low v
      have hexp : wickPoly 4 (latFullVar L m N + Δc) = fun t => t ^ 4 + (-6 * (latFullVar L m N + Δc)) * t ^ 2 +
          3 * (latFullVar L m N + Δc) ^ 2 := funext fun t => by rw [wickPoly_four]; ring
      have i12 : Integrable (fun y : ℝ => y ^ 4 + (-6 * (latFullVar L m N + Δc)) * y ^ 2) (gaussianReal 0 v) :=
        (hi 4).add ((hi 2).const_mul _)
      have hint_g : Integrable (wickPoly 4 (latFullVar L m N + Δc)) (gaussianReal 0 v) := by
        rw [hexp]; exact i12.add (integrable_const _)
      refine ⟨(integrable_map_measure (continuous_wickPoly 4 _).aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable).mp (hlaw.symm ▸ hint_g), ?_⟩
      rw [← integral_map (measurable_pi_apply i).aemeasurable (continuous_wickPoly 4 _).aestronglyMeasurable, hlaw, hexp]
      dsimp only
      rw [integral_add i12 (integrable_const _), integral_add (hi 4) ((hi 2).const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, h2, h4, hv]; ring
    refine ⟨(integrable_finsetSum Finset.univ fun i _ => (h1i i).1).const_mul _, ?_⟩
    unfold latDirWickActionHD
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => (h1i i).1]
    simp_rw [(h1i _).2, ← Finset.mul_sum]; ring
  have hJ := lintegral_exp_neg_ge_of_integrable (hEV.1.const_mul lam)
  simp_rw [← neg_mul] at hJ
  rw [integral_const_mul, hEV.2, ← ofReal_integral_eq_lintegral_ofReal hZ_int
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hJ
  have hZ_ge := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => (Real.exp_pos _).le)).mp hJ
  have h_exp : Real.exp (-3 * lam * B) ≤ Real.exp (-(lam * (3 * (latSpacing L N) ^ 2 *
      ∑ i : ↥Ω, (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc) ^ 2))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact ⟨h_exp.trans (by simpa [latHDPartition, neg_mul] using hZ_ge), hZ_ub⟩

end

end SymmetryPhysics.QFT2D.Phi42D
