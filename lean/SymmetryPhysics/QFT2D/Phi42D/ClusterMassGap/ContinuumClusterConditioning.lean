/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterGaussian

/-!
# BKAR Conditioning Stability Bound and Single-Square `Z₀` Lower Bound

Identifies `sqNeuGFFMeasure` and `blockNeuCov` as product Gaussian measures, and proves the two
core stability estimates for the fine-lattice cluster expansion:

1. **Area-Extensive BKAR Stability Bound (`bkar_exp_action_le_stab_pow`):**
   for EVERY `1 ≤ M`, `1 ≤ m`, `m * δ ≤ 1`, `γ ⊆ Λ`, `0 ≤ α ≤ 2`, and EVERY PSD covariance `C` on
   `Ω = unionUnitSquares M Λ` satisfying `0 ≤ C ≤ blockNeuCov hM m Λ` and
   `C x x = latticeDirichletGreen δ m Ω x x`:
   `∫ exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ) ∂(gaussianMeasureOfCov C hC) ≤ sqNeuStabConst ^ γ.card`.
2. **Single-Square Partition Lower Bound (`singleSquare_Z0_ge_exp`):**
   `Real.exp (-3 * lam * wickShiftL2Const / Real.sqrt m) ≤ ∫ exp (-lam * sqActionHD M m Λ Δ φ) ∂μ_C`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-- Single-square Half-Dirichlet lattice quartic action on `Ω = unionUnitSquares M Λ`. -/
def sqActionHD (M : ℕ) (m : ℝ) (Λ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ)
    (φ : ↥(unionUnitSquares M Λ) → ℝ) : ℝ :=
  ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥(unionUnitSquares M Λ),
    if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x) else 0

theorem measurable_sqActionHD (M : ℕ) (m : ℝ) (Λ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    Measurable (sqActionHD M m Λ Δ) :=
  measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ => by
    by_cases h : sqOf M x.1 = Δ
    · simp only [h, ↓reduceIte]; exact (continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply x)
    · simp only [h, ↓reduceIte]; exact measurable_const)

/-- **Area-Extensive BKAR Exponential Stability Bound (`bkar_exp_action_le_stab_pow`):**
for EVERY `1 ≤ M`, `1 ≤ m`, `m * δ ≤ 1`, `γ ⊆ Λ`, `0 ≤ α ≤ 2`, and EVERY PSD covariance `C` on
`Ω = unionUnitSquares M Λ` with `0 ≤ C ≤ blockNeuCov hM m Λ` and
`C x x = latticeDirichletGreen δ m Ω x x`,
`∫ exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ) ∂μ_C ≤ sqNeuStabConst ^ γ.card`. -/
theorem bkar_exp_action_le_stab_pow {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ : Finset (ℤ × ℤ)) {γ : Finset (ℤ × ℤ)} (hγ : γ ⊆ Λ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2)
    {C : Matrix ↥(unionUnitSquares M Λ) ↥(unionUnitSquares M Λ) ℝ}
    (hC : C.PosSemidef) (hC_le : (blockNeuCov hM m Λ - C).PosSemidef)
    (hdiag : ∀ x : ↥(unionUnitSquares M Λ),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ) x.1 x.1) :
    Integrable (fun φ => Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)) (gaussianMeasureOfCov C hC) ∧
      ∫ φ, Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ) ∂gaussianMeasureOfCov C hC ≤
        sqNeuStabConst ^ γ.card := by
  classical
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  let Ω := unionUnitSquares M Λ
  let D : Matrix ↥Ω ↥Ω ℝ := blockNeuCov hM m Λ - C
  have hD : D.PosSemidef := hC_le
  have hN : (blockNeuCov hM m Λ).PosSemidef := by
    rw [blockNeuCov_eq_inv hM hm Λ]; exact (blockNeuPrec_posDef hM hm Λ).inv.posSemidef
  have hCD : C + D = blockNeuCov hM m Λ := by dsimp [D]; abel
  let hShift : ℤ × ℤ → Fin M × Fin M → ℝ := fun Δ loc =>
    latticeWickShift (M : ℝ)⁻¹ m Ω (siteOfSqLoc M Δ loc)
  let V_neu : (↥Ω → ℝ) → ℝ := fun ψ =>
    ∑ Δ ∈ γ, ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω,
      if sqOf M x.1 = Δ then
        wickPoly 4 (sqNeuCov M m (locOf hM x.1) (locOf hM x.1) + latticeWickShift (M : ℝ)⁻¹ m Ω x.1) (ψ x)
      else 0
  have hV_neu_eq : ∀ ψ : ↥Ω → ℝ,
      V_neu ψ = ∑ Δ : ↥Λ, if Δ.1 ∈ γ then
        sqNeuWickActionShifted m M (hShift Δ.1)
          (fun loc => ψ ((unionUnitSquaresEquiv hM Λ).symm (Δ, loc))) else 0 := fun ψ => by
    dsimp only [V_neu, sqNeuWickActionShifted, hShift]
    have hreidx : ∀ f : ℤ × ℤ → ℝ, ∑ Δ ∈ γ, f Δ = ∑ Δ : ↥Λ, if Δ.1 ∈ γ then f Δ.1 else 0 := fun f => by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun Δ hΔ => (⟨Δ, hγ hΔ⟩ : ↥Λ)) ?_ ?_ ?_ ?_
      · intro Δ hΔ; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔ⟩
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro Δ hΔ; rcases Finset.mem_filter.mp hΔ with ⟨_, hΔγ⟩
        exact ⟨Δ.1, hΔγ, Subtype.ext rfl⟩
      · intro _ _; rfl
    rw [hreidx]
    refine Finset.sum_congr rfl fun Δ _ => ?_
    by_cases hΔ : Δ.1 ∈ γ
    · rw [if_pos hΔ, if_pos hΔ]; congr 1
      let e := unionUnitSquaresEquiv hM Λ
      rw [Fintype.sum_equiv e _ (fun p : ↥Λ × (Fin M × Fin M) =>
          if p.1.1 = Δ.1 then
            wickPoly 4 (sqNeuCov M m p.2 p.2 + latticeWickShift (M : ℝ)⁻¹ m Ω (siteOfSqLoc M p.1.1 p.2))
              (ψ (e.symm p))
          else 0)
          (fun x => by
            have hx1 : (e x).1.1 = sqOf M x.1 := rfl
            have hx2 : (e x).2 = locOf hM x.1 := rfl
            rw [e.symm_apply_apply, hx1, hx2,
              show siteOfSqLoc M (sqOf M x.1) (locOf hM x.1) = x.1 from site_of_sqOf_locOf hM x.1]),
        Fintype.sum_prod_type, Finset.sum_eq_single Δ
          (fun Δ' _ hne => Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Subtype.ext h)))
          (fun h => (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte]; rfl
    · rw [if_neg hΔ, if_neg hΔ]
  -- Hermite martingale: `𝔼_{η ~ μ_D}[V_neu (φ + η)] = ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ`:
  have hmart : ∀ φ : ↥Ω → ℝ,
      Integrable (fun η => V_neu (φ + η)) (gaussianMeasureOfCov D hD) ∧
      ∫ η, V_neu (φ + η) ∂gaussianMeasureOfCov D hD = ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ := fun φ => by
    have h1x : ∀ x : ↥Ω,
        Integrable (fun η => wickPoly 4 (sqNeuCov M m (locOf hM x.1) (locOf hM x.1) +
          latticeWickShift (M : ℝ)⁻¹ m Ω x.1) (φ x + η x)) (gaussianMeasureOfCov D hD) ∧
        ∫ η, wickPoly 4 (sqNeuCov M m (locOf hM x.1) (locOf hM x.1) +
          latticeWickShift (M : ℝ)⁻¹ m Ω x.1) (φ x + η x) ∂gaussianMeasureOfCov D hD =
            wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x) := fun x => by
      have hDxx_nn : 0 ≤ D x x := by
        simpa [star_trivial, Matrix.mulVec_single] using
          hD.dotProduct_mulVec_nonneg (Pi.single x (1 : ℝ) : ↥Ω → ℝ)
      let v₂ : ℝ≥0 := (D x x).toNNReal
      have hv₂ : (v₂ : ℝ) = D x x := Real.coe_toNNReal _ hDxx_nn
      have hvar_eq : sqNeuCov M m (locOf hM x.1) (locOf hM x.1) + latticeWickShift (M : ℝ)⁻¹ m Ω x.1 =
          freeLatticeGreen (M : ℝ)⁻¹ m 0 + (v₂ : ℝ) := by
        rw [hv₂]; dsimp only [D, Matrix.sub_apply, blockNeuCov, Matrix.of_apply]
        rw [if_pos rfl, hdiag x]; unfold latticeWickShift; ring
      let g : ℝ → ℝ := fun y => wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0 + (v₂ : ℝ)) (φ x + y)
      have hg_cont : Continuous g := (continuous_wickPoly 4 _).comp (continuous_const.add continuous_id)
      have hg_int : Integrable g (gaussianReal 0 v₂) := by
        have hi := integrable_pow_gaussianReal_all v₂
        let c0 : ℝ := freeLatticeGreen (M : ℝ)⁻¹ m 0 + (v₂ : ℝ)
        have hexp : g = fun y => (φ x ^ 4 - 6 * c0 * φ x ^ 2 + 3 * c0 ^ 2) +
            (4 * φ x ^ 3 - 12 * c0 * φ x) * y + (6 * φ x ^ 2 - 6 * c0) * y ^ 2 +
            (4 * φ x) * y ^ 3 + y ^ 4 := funext fun y => by dsimp only [g, c0]; rw [wickPoly_four]; ring
        rw [hexp]
        have hi1 : Integrable (fun y : ℝ => (4 * φ x ^ 3 - 12 * c0 * φ x) * y) (gaussianReal 0 v₂) :=
          ((hi 1).const_mul (4 * φ x ^ 3 - 12 * c0 * φ x)).congr (Eventually.of_forall fun _ => by simp)
        exact ((((integrable_const _).add hi1).add ((hi 2).const_mul _)).add ((hi 3).const_mul _)).add (hi 4)
      have hm_ev : Measurable (fun η : ↥Ω → ℝ => η x) := measurable_pi_apply x
      have hlaw := gaussianMeasureOfCov_eval_law D hD x
      simp_rw [hvar_eq]
      refine ⟨(integrable_map_measure hg_cont.aestronglyMeasurable hm_ev.aemeasurable).mp (hlaw.symm ▸ hg_int), ?_⟩
      change ∫ η, g (η x) ∂gaussianMeasureOfCov D hD = _
      rw [← integral_map hm_ev.aemeasurable hg_cont.aestronglyMeasurable, hlaw]
      exact wickPoly_four_martingale (freeLatticeGreen (M : ℝ)⁻¹ m 0) v₂ (φ x)
    have h1Δ : ∀ Δ ∈ γ,
        Integrable (fun η => ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω, if sqOf M x.1 = Δ then
          wickPoly 4 (sqNeuCov M m (locOf hM x.1) (locOf hM x.1) +
            latticeWickShift (M : ℝ)⁻¹ m Ω x.1) (φ x + η x) else 0)
          (gaussianMeasureOfCov D hD) ∧
        ∫ η, ((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥Ω, if sqOf M x.1 = Δ then
          wickPoly 4 (sqNeuCov M m (locOf hM x.1) (locOf hM x.1) +
            latticeWickShift (M : ℝ)⁻¹ m Ω x.1) (φ x + η x) else 0
          ∂gaussianMeasureOfCov D hD = sqActionHD M m Λ Δ φ := fun Δ _ => by
      have hi : ∀ x : ↥Ω, Integrable (fun η => if sqOf M x.1 = Δ then
          wickPoly 4 (sqNeuCov M m (locOf hM x.1) (locOf hM x.1) +
            latticeWickShift (M : ℝ)⁻¹ m Ω x.1) (φ x + η x) else 0)
          (gaussianMeasureOfCov D hD) := fun x => by
        by_cases hx : sqOf M x.1 = Δ
        · simp only [hx, ↓reduceIte]; exact (h1x x).1
        · simp only [hx, ↓reduceIte]; exact integrable_const (0 : ℝ)
      refine ⟨(integrable_finsetSum Finset.univ fun x _ => hi x).const_mul _, ?_⟩
      rw [integral_const_mul, integral_finsetSum Finset.univ fun x _ => hi x]; unfold sqActionHD; congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : sqOf M x.1 = Δ
      · simp only [hx, ↓reduceIte]; exact (h1x x).2
      · simp only [hx, ↓reduceIte, integral_zero]
    refine ⟨integrable_finsetSum γ fun Δ hΔ => (h1Δ Δ hΔ).1, ?_⟩
    dsimp only [V_neu]; simp only [Pi.add_apply]
    rw [integral_finsetSum γ fun Δ hΔ => (h1Δ Δ hΔ).1]
    exact Finset.sum_congr rfl fun Δ hΔ => (h1Δ Δ hΔ).2
  -- Product `lintegral` bound under `Measure.pi (fun _ : ↥Λ => sqNeuGFFMeasure m M)`:
  have h1sq_bd : ∀ Δ : ↥Λ,
      Integrable (fun ψ : Fin M × Fin M → ℝ =>
        Real.exp (-α * (if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) ψ else 0)))
        (sqNeuGFFMeasure m M) ∧
      ∫ ψ, Real.exp (-α * (if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) ψ else 0))
        ∂sqNeuGFFMeasure m M ≤ if Δ.1 ∈ γ then sqNeuStabConst else 1 := fun Δ => by
    by_cases hΔ : Δ.1 ∈ γ
    · simp only [hΔ, ↓reduceIte]
      have hh_L2 : ((M : ℝ)⁻¹) ^ 2 * ∑ loc : Fin M × Fin M, (hShift Δ.1 loc) ^ 2 ≤ wickShiftL2Const := by
        have hsub : unitSquareSites M Δ.1 ⊆ Ω := Finset.subset_biUnion_of_mem (unitSquareSites M) Δ.2
        have hsum_eq : ∑ loc : Fin M × Fin M, (hShift Δ.1 loc) ^ 2 =
            ∑ x ∈ unitSquareSites M Δ.1, (latticeWickShift (M : ℝ)⁻¹ m Ω x) ^ 2 := by
          dsimp only [hShift]
          refine Finset.sum_nbij (siteOfSqLoc M Δ.1)
            (fun loc _ => siteOfSqLoc_mem_unitSquareSites Δ.1 loc)
            (fun a _ b _ h => by simpa [locOf_siteOfSqLoc hM] using congrArg (locOf hM) h)
            (fun x hx => ⟨locOf hM x, Finset.mem_coe.mpr (Finset.mem_univ _), by
              have hsq := sqOf_eq_of_mem_unitSquareSites hM (Finset.mem_coe.mp hx)
              simpa [siteOfSqLoc, hsq] using site_of_sqOf_locOf hM x⟩)
            (fun _ _ => rfl)
        rw [hsum_eq]
        exact (singleSquare_wickShift_l2_le hM hm1 hmδ Δ.1 hsub).trans
          (div_le_self wickShiftL2Const_pos.le (Real.one_le_sqrt.mpr hm1))
      exact sqNeu_nelson_stab_le hM hm1 hα0 hα2 hh_L2
    · simp only [hΔ, ↓reduceIte, mul_zero, Real.exp_zero]
      exact ⟨integrable_const 1, by simp⟩
  have hpi_lint : ∫⁻ Ψ : ↥Λ → Fin M × Fin M → ℝ,
        ENNReal.ofReal (Real.exp (-α * ∑ Δ : ↥Λ, if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) (Ψ Δ) else 0))
        ∂(Measure.pi fun _ : ↥Λ => sqNeuGFFMeasure m M) ≤ ENNReal.ofReal (sqNeuStabConst ^ γ.card) := by
    have hprod_eq : (fun Ψ : ↥Λ → Fin M × Fin M → ℝ =>
        Real.exp (-α * ∑ Δ : ↥Λ, if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) (Ψ Δ) else 0)) =
        fun Ψ => ∏ Δ : ↥Λ, Real.exp (-α * (if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) (Ψ Δ) else 0)) :=
      funext fun Ψ => by rw [Finset.mul_sum, Real.exp_sum]
    have hpi_int : Integrable (fun Ψ : ↥Λ → Fin M × Fin M → ℝ =>
        Real.exp (-α * ∑ Δ : ↥Λ, if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) (Ψ Δ) else 0))
        (Measure.pi fun _ : ↥Λ => sqNeuGFFMeasure m M) := by
      rw [hprod_eq]
      exact Integrable.fintype_prod (fun Δ => (h1sq_bd Δ).1)
    rw [← ofReal_integral_eq_lintegral_ofReal hpi_int (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hprod_eq, integral_fintype_prod_eq_prod (E := fun _ : ↥Λ => Fin M × Fin M → ℝ)
      (f := fun (Δ : ↥Λ) (ψ : Fin M × Fin M → ℝ) =>
        Real.exp (-α * (if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) ψ else 0)))]
    calc ∏ Δ : ↥Λ, ∫ ψ, Real.exp (-α * (if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) ψ else 0))
            ∂sqNeuGFFMeasure m M
        ≤ ∏ Δ : ↥Λ, (if Δ.1 ∈ γ then sqNeuStabConst else 1) :=
          Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun Δ _ => (h1sq_bd Δ).2
      _ = sqNeuStabConst ^ γ.card := by
          rw [← Finset.prod_filter, Finset.prod_const]; congr 1
          exact Finset.card_bij (fun Δ _ => Δ.1) (fun _ h => (Finset.mem_filter.mp h).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun Δ hΔ => ⟨⟨Δ, hγ hΔ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔ⟩, rfl⟩)
  -- Apply Jensen + Tonelli via `lintegral`:
  have hV_meas : Measurable V_neu := Finset.measurable_sum γ fun Δ _ =>
    measurable_const.mul (Finset.measurable_sum Finset.univ fun x _ => by
      by_cases h : sqOf M x.1 = Δ
      · simp only [h, ↓reduceIte]; exact (continuous_wickPoly 4 _).measurable.comp (measurable_pi_apply x)
      · simp only [h, ↓reduceIte]; exact measurable_const)
  have hmeas_F : Measurable (fun ψ : ↥Ω → ℝ => ENNReal.ofReal (Real.exp (-α * V_neu ψ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas))
  have hmeas_add : Measurable (fun p : (↥Ω → ℝ) × (↥Ω → ℝ) => p.1 + p.2) := by fun_prop
  have hΦm : Measurable (fun (φ : ↥Ω → ℝ) (Δ : ↥Λ) (loc : Fin M × Fin M) =>
      φ ((unionUnitSquaresEquiv hM Λ).symm (Δ, loc))) :=
    measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hlint : ∫⁻ φ, ENNReal.ofReal (Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)) ∂gaussianMeasureOfCov C hC ≤
      ENNReal.ofReal (sqNeuStabConst ^ γ.card) := by
    have hpt : ∀ φ : ↥Ω → ℝ,
        ENNReal.ofReal (Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)) ≤
          ∫⁻ η, ENNReal.ofReal (Real.exp (-α * V_neu (φ + η))) ∂gaussianMeasureOfCov D hD := fun φ => by
      have hsub : ∀ η : ↥Ω → ℝ,
          Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ) * (1 - α * (V_neu (φ + η) - ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)) ≤
            Real.exp (-α * V_neu (φ + η)) := fun η => by
        have h1 := Real.add_one_le_exp (-α * (V_neu (φ + η) - ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ))
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)).le
        rw [← Real.exp_add, show -α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ +
          -α * (V_neu (φ + η) - ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ) = -α * V_neu (φ + η) by ring] at h2
        linarith
      by_cases hI : Integrable (fun η => Real.exp (-α * V_neu (φ + η))) (gaussianMeasureOfCov D hD)
      · rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlin_int : Integrable (fun η => Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ) *
            (1 - α * (V_neu (φ + η) - ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ))) (gaussianMeasureOfCov D hD) :=
          ((integrable_const 1).sub (((hmart φ).1.sub (integrable_const _)).const_mul α)).const_mul _
        have hint := integral_mono hlin_int hI hsub
        have hsub_int : Integrable (fun η => α * (V_neu (φ + η) - ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ))
            (gaussianMeasureOfCov D hD) := ((hmart φ).1.sub (integrable_const _)).const_mul α
        rw [integral_const_mul,
          integral_sub (f := fun _ => (1 : ℝ)) (g := fun η => α * (V_neu (φ + η) - ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ))
            (integrable_const 1) hsub_int,
          integral_const_mul,
          integral_sub (f := fun η => V_neu (φ + η)) (g := fun _ => ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)
            (hmart φ).1 (integrable_const _), (hmart φ).2] at hint
        simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
          sub_self, mul_zero, sub_zero, mul_one] at hint
        exact hint
      · have htop : ∫⁻ η, ENNReal.ofReal (Real.exp (-α * V_neu (φ + η))) ∂gaussianMeasureOfCov D hD = ⊤ := by
          by_contra hlt
          exact hI ⟨(Real.continuous_exp.measurable.comp
            (measurable_const.mul (hV_meas.comp (measurable_const.add measurable_id)))).aestronglyMeasurable,
            by
              rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
              exact lt_top_iff_ne_top.mpr hlt⟩
        rw [htop]; exact le_top
    calc ∫⁻ φ, ENNReal.ofReal (Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)) ∂gaussianMeasureOfCov C hC
        ≤ ∫⁻ φ, ∫⁻ η, ENNReal.ofReal (Real.exp (-α * V_neu (φ + η))) ∂gaussianMeasureOfCov D hD ∂gaussianMeasureOfCov C hC :=
          lintegral_mono hpt
      _ = ∫⁻ p, ENNReal.ofReal (Real.exp (-α * V_neu (p.1 + p.2)))
            ∂((gaussianMeasureOfCov C hC).prod (gaussianMeasureOfCov D hD)) :=
          (lintegral_prod _ (hmeas_F.comp hmeas_add).aemeasurable).symm
      _ = ∫⁻ ψ, ENNReal.ofReal (Real.exp (-α * V_neu ψ))
            ∂(((gaussianMeasureOfCov C hC).prod (gaussianMeasureOfCov D hD)).map (fun p => p.1 + p.2)) :=
          (lintegral_map hmeas_F hmeas_add).symm
      _ = ∫⁻ ψ, ENNReal.ofReal (Real.exp (-α * V_neu ψ)) ∂gaussianMeasureOfCov (blockNeuCov hM m Λ) hN := by
          rw [gaussianMeasureOfCov_add hC hD, gaussianMeasureOfCov_congr (hC.add hD) hN hCD]
      _ = ∫⁻ Ψ, ENNReal.ofReal (Real.exp (-α * ∑ Δ : ↥Λ, if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) (Ψ Δ) else 0))
            ∂(Measure.pi fun _ : ↥Λ => sqNeuGFFMeasure m M) := by
          have hm_Ψ : Measurable (fun Ψ : ↥Λ → Fin M × Fin M → ℝ =>
              ENNReal.ofReal (Real.exp (-α * ∑ Δ : ↥Λ, if Δ.1 ∈ γ then sqNeuWickActionShifted m M (hShift Δ.1) (Ψ Δ) else 0))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
              (Finset.measurable_sum Finset.univ fun Δ _ => by
                by_cases hΔ : Δ.1 ∈ γ
                · simp only [hΔ, ↓reduceIte]
                  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun loc _ =>
                    (continuous_wickPoly 4 _).measurable.comp ((measurable_pi_apply loc).comp (measurable_pi_apply Δ)))
                · simp only [hΔ, ↓reduceIte]; exact measurable_const)))
          rw [← blockNeuGFFMeasure_map_equiv hM hm Λ, lintegral_map hm_Ψ hΦm]
          exact lintegral_congr fun ψ => by rw [hV_neu_eq ψ]
      _ ≤ ENNReal.ofReal (sqNeuStabConst ^ γ.card) := hpi_lint
  have hm_lhs : AEStronglyMeasurable (fun φ => Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)) (gaussianMeasureOfCov C hC) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum γ fun Δ _ => measurable_sqActionHD M m Λ Δ))).aestronglyMeasurable
  have hI_lhs : Integrable (fun φ => Real.exp (-α * ∑ Δ ∈ γ, sqActionHD M m Λ Δ φ)) (gaussianMeasureOfCov C hC) :=
    ⟨hm_lhs, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hI_lhs, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI_lhs (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg sqNeuStabConst_pos.le _)).mp hlint

/-- **Single-Square Partition Function Lower Bound (`singleSquare_Z0_ge_exp`):**
by Jensen's inequality and `singleSquare_wickShift_l2_le`,
`Real.exp (-3 * lam * wickShiftL2Const / Real.sqrt m) ≤ ∫ exp (-lam * sqActionHD M m Λ Δ φ) ∂μ_C`. -/
theorem singleSquare_Z0_ge_exp {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ : Finset (ℤ × ℤ)) {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {C : Matrix ↥(unionUnitSquares M Λ) ↥(unionUnitSquares M Λ) ℝ} (hC : C.PosSemidef)
    (hI_exp : Integrable (fun φ => Real.exp (-lam * sqActionHD M m Λ Δ φ)) (gaussianMeasureOfCov C hC))
    (hdiag : ∀ x : ↥(unionUnitSquares M Λ),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ) x.1 x.1) :
    Real.exp (-3 * lam * wickShiftL2Const / Real.sqrt m) ≤
      ∫ φ, Real.exp (-lam * sqActionHD M m Λ Δ φ) ∂gaussianMeasureOfCov C hC := by
  let Ω := unionUnitSquares M Λ
  have h1x : ∀ x : ↥Ω,
      Integrable (fun φ => wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x)) (gaussianMeasureOfCov C hC) ∧
      ∫ φ, wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x) ∂gaussianMeasureOfCov C hC =
        3 * (latticeWickShift (M : ℝ)⁻¹ m Ω x.1) ^ 2 := fun x => by
    have hCxx_nn : 0 ≤ C x x := by
      simpa [star_trivial, Matrix.mulVec_single] using
        hC.dotProduct_mulVec_nonneg (Pi.single x (1 : ℝ) : ↥Ω → ℝ)
    set v : ℝ≥0 := (C x x).toNNReal
    have hv : (v : ℝ) = C x x := Real.coe_toNNReal _ hCxx_nn
    let hval : ℝ := latticeWickShift (M : ℝ)⁻¹ m Ω x.1
    have hc_eq : freeLatticeGreen (M : ℝ)⁻¹ m 0 = (v : ℝ) + hval := by
      rw [hv, hdiag x]; dsimp only [hval, latticeWickShift]; ring
    let g : ℝ → ℝ := fun t => wickPoly 4 ((v : ℝ) + hval) t
    have hg_cont : Continuous g := continuous_wickPoly 4 _
    have hg_int : Integrable g (gaussianReal 0 v) := by
      have hi := integrable_pow_gaussianReal_all v
      have hexp : g = fun t => t ^ 4 + (-6 * ((v : ℝ) + hval)) * t ^ 2 + 3 * ((v : ℝ) + hval) ^ 2 :=
        funext fun t => by dsimp only [g]; rw [wickPoly_four]; ring
      rw [hexp]; exact ((hi 4).add ((hi 2).const_mul _)).add (integrable_const _)
    have hm_ev : Measurable (fun φ : ↥Ω → ℝ => φ x) := measurable_pi_apply x
    have hlaw := gaussianMeasureOfCov_eval_law C hC x
    rw [hc_eq]
    refine ⟨(integrable_map_measure hg_cont.aestronglyMeasurable hm_ev.aemeasurable).mp (hlaw.symm ▸ hg_int), ?_⟩
    change ∫ φ, g (φ x) ∂gaussianMeasureOfCov C hC = 3 * hval ^ 2
    rw [← integral_map hm_ev.aemeasurable hg_cont.aestronglyMeasurable, hlaw]
    have hshift : g = fun t => wickPoly 4 (v : ℝ) t + (-6 * hval) * wickPoly 2 (v : ℝ) t + 3 * hval ^ 2 :=
      funext fun t => by dsimp only [g]; rw [wickPoly_four_shift]; ring
    rw [hshift]
    have hi4 : Integrable (fun t => wickPoly 4 (v : ℝ) t) (gaussianReal 0 v) := by
      have hi := integrable_pow_gaussianReal_all v
      rw [show (fun t => wickPoly 4 (v : ℝ) t) = fun t => t ^ 4 + (-6 * (v : ℝ)) * t ^ 2 + 3 * (v : ℝ) ^ 2 from
        funext fun t => by rw [wickPoly_four]; ring]
      exact ((hi 4).add ((hi 2).const_mul _)).add (integrable_const _)
    have hi2 : Integrable (fun t => wickPoly 2 (v : ℝ) t) (gaussianReal 0 v) := by
      have hi := integrable_pow_gaussianReal_all v
      rw [show (fun t => wickPoly 2 (v : ℝ) t) = fun t => t ^ 2 + (-(v : ℝ)) from funext fun t => by rw [wickPoly_two]; ring]
      exact (hi 2).add (integrable_const _)
    change ∫ t, ((wickPoly 4 (v : ℝ) t + (-6 * hval) * wickPoly 2 (v : ℝ) t) + 3 * hval ^ 2)
      ∂gaussianReal 0 v = 3 * hval ^ 2
    rw [integral_add (f := fun t => wickPoly 4 (v : ℝ) t + (-6 * hval) * wickPoly 2 (v : ℝ) t)
        (g := fun _ => 3 * hval ^ 2) (hi4.add (hi2.const_mul _)) (integrable_const _),
      integral_add (f := fun t => wickPoly 4 (v : ℝ) t) (g := fun t => (-6 * hval) * wickPoly 2 (v : ℝ) t)
        hi4 (hi2.const_mul _),
      integral_const_mul]
    have hE4 : ∫ t, wickPoly 4 (v : ℝ) t ∂gaussianReal 0 v = 0 := by
      have h := wickPoly_four_martingale 0 v 0; simpa [wickPoly_four] using h
    have hE2 : ∫ t, wickPoly 2 (v : ℝ) t ∂gaussianReal 0 v = 0 := by
      have hvar := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
      have hmean : ∫ t, t ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
      have hsq : ∫ t, t ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
        rw [variance_eq_integral measurable_id.aemeasurable] at hvar
        simpa [hmean] using hvar
      rw [show (fun t => wickPoly 2 (v : ℝ) t) = fun t => t ^ 2 - (v : ℝ) from funext fun t => wickPoly_two _ _,
        integral_sub (integrable_pow_gaussianReal_all v 2) (integrable_const _), hsq, integral_const]
      simp
    rw [hE4, hE2]; simp
  have hV_int : Integrable (sqActionHD M m Λ Δ) (gaussianMeasureOfCov C hC) := by
    unfold sqActionHD
    refine (integrable_finsetSum Finset.univ fun x _ => ?_).const_mul _
    by_cases hx : sqOf M x.1 = Δ
    · simp only [hx, ↓reduceIte]; exact (h1x x).1
    · simp only [hx, ↓reduceIte]; exact integrable_const (0 : ℝ)
  have hEV : ∫ φ, sqActionHD M m Λ Δ φ ∂gaussianMeasureOfCov C hC ≤ 3 * wickShiftL2Const / Real.sqrt m := by
    have hEV_eq : ∫ φ, sqActionHD M m Λ Δ φ ∂gaussianMeasureOfCov C hC =
        3 * (((M : ℝ)⁻¹) ^ 2 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift (M : ℝ)⁻¹ m Ω x) ^ 2) := by
      unfold sqActionHD
      rw [integral_const_mul, integral_finsetSum Finset.univ fun x _ => by
        by_cases hx : sqOf M x.1 = Δ
        · simp only [hx, ↓reduceIte]; exact (h1x x).1
        · simp only [hx, ↓reduceIte]; exact integrable_const (0 : ℝ)]
      have hterm : ∀ x : ↥Ω, ∫ φ, (if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x) else 0)
            ∂gaussianMeasureOfCov C hC =
          if sqOf M x.1 = Δ then 3 * (latticeWickShift (M : ℝ)⁻¹ m Ω x.1) ^ 2 else 0 := fun x => by
        by_cases hx : sqOf M x.1 = Δ
        · simp only [hx, ↓reduceIte]; exact (h1x x).2
        · simp only [hx, ↓reduceIte, integral_zero]
      simp_rw [hterm]
      have hsum : ∑ x : ↥Ω, (if sqOf M x.1 = Δ then 3 * (latticeWickShift (M : ℝ)⁻¹ m Ω x.1) ^ 2 else 0) =
          3 * ∑ x ∈ unitSquareSites M Δ, (latticeWickShift (M : ℝ)⁻¹ m Ω x) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun x => x.1)
          (fun x hx => by
            have hsq := (Finset.mem_filter.mp hx).2
            simpa [hsq] using mem_unitSquareSites_of_sqOf hM x.1)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, Finset.mem_biUnion.mpr ⟨Δ, hΔ, Finset.mem_coe.mp hz⟩⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, sqOf_eq_of_mem_unitSquareSites hM (Finset.mem_coe.mp hz)⟩), rfl⟩)
          (fun _ _ => rfl)
      rw [hsum]; ring
    rw [hEV_eq]
    have hsub : unitSquareSites M Δ ⊆ Ω := Finset.subset_biUnion_of_mem (unitSquareSites M) hΔ
    have hbd := singleSquare_wickShift_l2_le hM hm1 hmδ Δ hsub
    have h3 := mul_le_mul_of_nonneg_left hbd (by norm_num : (0 : ℝ) ≤ 3)
    linarith [show 3 * (wickShiftL2Const / Real.sqrt m) = 3 * wickShiftL2Const / Real.sqrt m by ring]
  set μ : ℝ := ∫ φ, sqActionHD M m Λ Δ φ ∂gaussianMeasureOfCov C hC
  have hjensen : Real.exp (-lam * μ) ≤ ∫ φ, Real.exp (-lam * sqActionHD M m Λ Δ φ) ∂gaussianMeasureOfCov C hC := by
    have hsub : ∀ φ, Real.exp (-lam * μ) * (1 - lam * (sqActionHD M m Λ Δ φ - μ)) ≤
        Real.exp (-lam * sqActionHD M m Λ Δ φ) := fun φ => by
      have h1 := Real.add_one_le_exp (-lam * (sqActionHD M m Λ Δ φ - μ))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-lam * μ)).le
      rw [← Real.exp_add, show -lam * μ + -lam * (sqActionHD M m Λ Δ φ - μ) = -lam * sqActionHD M m Λ Δ φ by ring] at h2
      linarith
    have hlin_int : Integrable (fun φ => Real.exp (-lam * μ) * (1 - lam * (sqActionHD M m Λ Δ φ - μ)))
        (gaussianMeasureOfCov C hC) :=
      ((integrable_const 1).sub ((hV_int.sub (integrable_const μ)).const_mul lam)).const_mul _
    have hint := integral_mono hlin_int hI_exp hsub
    have hsub_int : Integrable (fun φ => lam * (sqActionHD M m Λ Δ φ - μ)) (gaussianMeasureOfCov C hC) :=
      (hV_int.sub (integrable_const μ)).const_mul lam
    rw [integral_const_mul,
      integral_sub (f := fun _ => (1 : ℝ)) (g := fun φ => lam * (sqActionHD M m Λ Δ φ - μ)) (integrable_const 1) hsub_int,
      integral_const_mul,
      integral_sub (f := fun φ => sqActionHD M m Λ Δ φ) (g := fun _ => μ) hV_int (integrable_const μ)] at hint
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
      show ∫ φ, sqActionHD M m Λ Δ φ ∂gaussianMeasureOfCov C hC = μ from rfl,
      sub_self, mul_zero, sub_zero, mul_one] at hint
    exact hint
  refine (Real.exp_le_exp.mpr ?_).trans hjensen
  have := mul_le_mul_of_nonneg_left hEV hlam
  linarith [show -3 * lam * wickShiftL2Const / Real.sqrt m = -(lam * (3 * wickShiftL2Const / Real.sqrt m)) by ring]

end

end SymmetryPhysics.QFT2D.Phi42D
