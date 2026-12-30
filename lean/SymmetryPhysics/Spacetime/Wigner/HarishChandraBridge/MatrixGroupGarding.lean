/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.Mat2Smooth
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Gårding Smoothing & Exact Lie-Algebra Differentiation Engine for Closed `SL(2, ℂ)` Subgroups

Given any closed subgroup `ι : G →* SL(2, ℂ)` with a locally finite, open-pos, left-invariant
Borel measure `μ` and any strongly continuous unitary representation `U : G →* (H →ₗᵢ[ℂ] H)`:
1. `gardingOp_comm_K`: unitary-conjugation-invariant bumps intertwine `U k` when `μ` is
   right-`k⁻¹`-invariant.
2. `exists_garding_repr_of_finDim`: every vector in a finite-dimensional `K`-invariant subspace is
   automatically a Gårding smooth vector `gardingOp μ ι U Ψ u`.
3. `hasDerivAt_gardingOp_curve`, `oneParamDeriv_gardingOp`, `oneParamDeriv_iter_gardingOp`:
   every Gårding vector is infinitely differentiable along every smooth 1-parameter subgroup, with
   exact skew-adjoint (`inner_deriv_skew`) Lie-algebra derivatives `oneParamDeriv U γ`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace ContDiff
noncomputable section

section GardingEngine
variable {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Gårding smoothing operator `U(Φ) v = ∫_G Φ(matOfSL2C (ι g)) · U(g) v dμ`. -/
def gardingOp (μ : Measure G) (ι : G →* SL2C) (U : G →* (H →ₗᵢ[ℂ] H))
    (Φ : Mat2 → ℂ) (v : H) : H :=
  ∫ g : G, Φ (matOfSL2C (ι g)) • U g v ∂μ

omit [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [CompleteSpace H] in
lemma integrable_garding_integrand (μ : Measure G) [IsLocallyFiniteMeasure μ]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    {Φ : Mat2 → ℂ} (hΦc : Continuous Φ) (hΦs : HasCompactSupport Φ) (v : H) :
    Integrable (fun g : G => Φ (matOfSL2C (ι g)) • U g v) μ := by
  have hcont : Continuous fun g : G => Φ (matOfSL2C (ι g)) • U g v :=
    (hΦc.comp hι.continuous).smul (hU v)
  have hsupp : HasCompactSupport fun g : G => Φ (matOfSL2C (ι g)) • U g v := by
    have hcomp : IsCompact ((fun g : G => matOfSL2C (ι g)) ⁻¹' tsupport Φ) :=
      hι.isCompact_preimage hΦs
    refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal (fun g hg => ?_)
      (isClosed_closure.preimage hι.continuous))
    exact subset_closure fun h0 => hg (by simp [h0])
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Gårding operator packaged as a linear map `H →ₗ[ℂ] H`. -/
def gardingOpLM (μ : Measure G) [IsLocallyFiniteMeasure μ]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    {Φ : Mat2 → ℂ} (hΦc : Continuous Φ) (hΦs : HasCompactSupport Φ) : H →ₗ[ℂ] H where
  toFun := gardingOp μ ι U Φ
  map_add' u v := by
    simp only [gardingOp, map_add, smul_add]
    exact integral_add (integrable_garding_integrand μ ι hι U hU hΦc hΦs u)
      (integrable_garding_integrand μ ι hι U hU hΦc hΦs v)
  map_smul' c v := by
    simp only [gardingOp, map_smul, smul_comm (Φ _) c, integral_smul, RingHom.id_apply]

omit [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [CompleteSpace H] in
lemma gardingOp_add_phi (μ : Measure G) [IsLocallyFiniteMeasure μ]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    {Φ₁ Φ₂ : Mat2 → ℂ} (h₁c : Continuous Φ₁) (h₁s : HasCompactSupport Φ₁)
    (h₂c : Continuous Φ₂) (h₂s : HasCompactSupport Φ₂) (v : H) :
    gardingOp μ ι U (fun A => Φ₁ A + Φ₂ A) v = gardingOp μ ι U Φ₁ v + gardingOp μ ι U Φ₂ v := by
  simp only [gardingOp, add_smul]
  exact integral_add (integrable_garding_integrand μ ι hι U hU h₁c h₁s v)
    (integrable_garding_integrand μ ι hι U hU h₂c h₂s v)

omit [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [BorelSpace G]
  [SecondCountableTopology G] [CompleteSpace H] in
lemma gardingOp_smul_phi (μ : Measure G) (ι : G →* SL2C) (U : G →* (H →ₗᵢ[ℂ] H))
    (c : ℂ) (Φ : Mat2 → ℂ) (v : H) :
    gardingOp μ ι U (fun A => c * Φ A) v = c • gardingOp μ ι U Φ v := by
  simp only [gardingOp, mul_smul, integral_smul]

omit [T2Space G] [SecondCountableTopology G] in
/-- **Unitary `K`-Intertwining of Gårding Operators:**
If `k : G` has unitary matrix `matOfSL2C (ι k)`, `μ` is left-invariant and right-`k⁻¹`-invariant,
and `Φ` is invariant under conjugation by `matOfSL2C (ι k)`, then `U k` commutes with `gardingOp`. -/
lemma gardingOp_comm_K (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    {Φ : Mat2 → ℂ} (hΦc : Continuous Φ) (hΦs : HasCompactSupport Φ)
    {k : G} (hk_unit : matMul (matOfSL2C (ι k)) (matAdj (matOfSL2C (ι k))) = matOne)
    (hk_right : Measure.map (· * k⁻¹) μ = μ)
    (hΦ_conj : ∀ A : Mat2, Φ (matMul (matMul (matOfSL2C (ι k)) A) (matAdj (matOfSL2C (ι k)))) = Φ A)
    (v : H) :
    U k (gardingOp μ ι U Φ v) = gardingOp μ ι U Φ (U k v) := by
  have hk_inv : matOfSL2C (ι k⁻¹) = matAdj (matOfSL2C (ι k)) := by
    have hmul : matMul (matOfSL2C (ι k)) (matOfSL2C (ι k⁻¹)) = matOne := by
      rw [← matOfSL2C_mul, ← map_mul, mul_inv_cancel, map_one, matOfSL2C_one]
    have hK : Matrix.of (matOfSL2C (ι k)) * (Matrix.of (matOfSL2C (ι k)))ᴴ = 1 := by
      ext i j; simpa [matMul, matAdj, matOne, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.one_apply] using congr_fun (congr_fun hk_unit i) j
    have hK' : matMul (matAdj (matOfSL2C (ι k))) (matOfSL2C (ι k)) = matOne := by
      have h := mul_eq_one_comm.mp hK
      ext i j; simpa [matMul, matAdj, matOne, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.one_apply] using congr_fun (congr_fun h i) j
    calc matOfSL2C (ι k⁻¹)
        = matMul matOne (matOfSL2C (ι k⁻¹)) := (matMul_one_left _).symm
      _ = matMul (matMul (matAdj (matOfSL2C (ι k))) (matOfSL2C (ι k))) (matOfSL2C (ι k⁻¹)) := by rw [hK']
      _ = matMul (matAdj (matOfSL2C (ι k))) (matMul (matOfSL2C (ι k)) (matOfSL2C (ι k⁻¹))) := matMul_assoc _ _ _
      _ = matAdj (matOfSL2C (ι k)) := by rw [hmul, matMul_one_right]
  change (U k).toContinuousLinearMap (∫ g : G, Φ (matOfSL2C (ι g)) • U g v ∂μ) = _
  rw [← (U k).toContinuousLinearMap.integral_comp_comm
    (integrable_garding_integrand μ ι hι U hU hΦc hΦs v)]
  have hrew : (fun g : G => (U k).toContinuousLinearMap (Φ (matOfSL2C (ι g)) • U g v)) =
      fun g : G => Φ (matOfSL2C (ι (k * g * k⁻¹))) • U (k * g * k⁻¹) (U k v) := funext fun g => by
    change U k (Φ (matOfSL2C (ι g)) • U g v) = _
    rw [map_smul, show matOfSL2C (ι (k * g * k⁻¹)) =
        matMul (matMul (matOfSL2C (ι k)) (matOfSL2C (ι g))) (matAdj (matOfSL2C (ι k))) by
      rw [map_mul, map_mul, matOfSL2C_mul, matOfSL2C_mul, hk_inv],
      hΦ_conj (matOfSL2C (ι g))]
    congr 1
    change (U k * U g) v = (U (k * g * k⁻¹) * U k) v
    rw [← map_mul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [hrew]
  let fconj : G ≃ₜ G := (Homeomorph.mulLeft k).trans (Homeomorph.mulRight k⁻¹)
  have hfconj_mp : MeasurePreserving fconj μ μ := by
    have hL : MeasurePreserving (Homeomorph.mulLeft k) μ μ :=
      ⟨(continuous_const_mul k).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self k⟩
    have hR : MeasurePreserving (Homeomorph.mulRight k⁻¹) μ μ :=
      ⟨(continuous_mul_const k⁻¹).measurable, hk_right⟩
    exact hR.comp hL
  exact hfconj_mp.integral_comp fconj.measurableEmbedding (fun h : G => Φ (matOfSL2C (ι h)) • U h (U k v))

omit [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- **Approximate Identity on Finite Sets of Vectors:**
Given finitely many vectors `v : Fin d → H` and `δ > 0`, there is a single real normalized bump
`Ψ(A) = c · matBump ε hε A` approximating the identity to within `δ` on EVERY `v i`. -/
lemma gardingOp_approx_id_finset (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    {d : ℕ} (v : Fin d → H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (hε : 0 < ε) (c : ℝ), 0 < c ∧
      ∀ i : Fin d, ‖gardingOp μ ι U (fun A => ((c * matBump ε hε A : ℝ) : ℂ)) (v i) - v i‖ < δ := by
  have hopen : IsOpen {g : G | ∀ i : Fin d, ‖U g (v i) - v i‖ < δ / 2} := by
    have heq : {g : G | ∀ i : Fin d, ‖U g (v i) - v i‖ < δ / 2} =
        ⋂ i : Fin d, {g : G | ‖U g (v i) - v i‖ < δ / 2} := by ext g; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt ((hU (v i)).sub continuous_const).norm continuous_const
  have h1_mem : (1 : G) ∈ {g : G | ∀ i : Fin d, ‖U g (v i) - v i‖ < δ / 2} := fun i => by
    simp [map_one]; linarith
  have hnhds : {g : G | ∀ i : Fin d, ‖U g (v i) - v i‖ < δ / 2} ∈ 𝓝 (1 : G) := hopen.mem_nhds h1_mem
  rw [hι.isInducing.nhds_eq_comap, Filter.mem_comap] at hnhds
  obtain ⟨V, hV_nhds, hV_sub⟩ := hnhds
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let ε : ℝ := (r / 2) ^ 2
  have hε : 0 < ε := by positivity
  have hsmall : ∀ g : G, frobDistSq (matOfSL2C (ι g)) ≤ ε → ∀ i : Fin d, ‖U g (v i) - v i‖ < δ / 2 := fun g hg => by
    refine hV_sub (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm, show matOfSL2C (ι 1) = matOne by rw [map_one, matOfSL2C_one]]
    calc ‖matOfSL2C (ι g) - matOne‖ ≤ Real.sqrt (frobDistSq (matOfSL2C (ι g))) := norm_sub_one_le_sqrt_frobDistSq _
      _ ≤ Real.sqrt ε := Real.sqrt_le_sqrt hg
      _ = r / 2 := Real.sqrt_sq (by positivity)
      _ < r := by linarith
  let b : G → ℝ := fun g => matBump ε hε (matOfSL2C (ι g))
  have hb_cont : Continuous b := (contDiff_matBump ε hε).continuous.comp hι.continuous
  have hb_supp : HasCompactSupport b :=
    (hι.isCompact_preimage (hasCompactSupport_matBump ε hε)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun g hg => subset_closure hg) (isClosed_closure.preimage hι.continuous))
  have hb_int : Integrable b μ := hb_cont.integrable_of_hasCompactSupport hb_supp
  let I : ℝ := ∫ g : G, b g ∂μ
  have hI_pos : 0 < I := by
    have hb1 : b 1 = 1 := by simp only [b, map_one, matOfSL2C_one]; exact matBump_one ε hε
    have hUpos : IsOpen {g : G | (1 / 2 : ℝ) < b g} := isOpen_lt continuous_const hb_cont
    have hU_ne : ({g : G | (1 / 2 : ℝ) < b g}).Nonempty := ⟨1, show (1 / 2 : ℝ) < b 1 by rw [hb1]; norm_num⟩
    have hmeas_pos : 0 < μ {g : G | (1 / 2 : ℝ) < b g} := hUpos.measure_pos μ hU_ne
    have hfin : μ {g : G | (1 / 2 : ℝ) < b g} ≠ ⊤ := by
      have hsub_supp : {g : G | (1 / 2 : ℝ) < b g} ⊆ tsupport b := fun g (hg : (1 / 2 : ℝ) < b g) =>
        subset_closure (show b g ≠ 0 by linarith)
      exact ((measure_mono hsub_supp).trans_lt hb_supp.measure_lt_top).ne
    have hle : ∫ g in {g : G | (1 / 2 : ℝ) < b g}, b g ∂μ ≤ I :=
      setIntegral_le_integral hb_int (ae_of_all _ fun g => matBump_nonneg ε hε (matOfSL2C (ι g)))
    have hlow : (1 / 2 : ℝ) * (μ {g : G | (1 / 2 : ℝ) < b g}).toReal ≤
        ∫ g in {g : G | (1 / 2 : ℝ) < b g}, b g ∂μ := by
      calc (1 / 2 : ℝ) * (μ {g : G | (1 / 2 : ℝ) < b g}).toReal
          = ∫ _g in {g : G | (1 / 2 : ℝ) < b g}, (1 / 2 : ℝ) ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ g in {g : G | (1 / 2 : ℝ) < b g}, b g ∂μ :=
              setIntegral_mono_on (integrableOn_const hfin) hb_int.integrableOn hUpos.measurableSet
                fun g (hg : (1 / 2 : ℝ) < b g) => hg.le
    have htoReal_pos : 0 < (μ {g : G | (1 / 2 : ℝ) < b g}).toReal :=
      ENNReal.toReal_pos hmeas_pos.ne' hfin
    linarith [mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) htoReal_pos]
  refine ⟨ε, hε, I⁻¹, inv_pos.mpr hI_pos, fun i => ?_⟩
  have hdiff : gardingOp μ ι U (fun A => ((I⁻¹ * matBump ε hε A : ℝ) : ℂ)) (v i) - v i =
      I⁻¹ • ∫ g : G, b g • (U g (v i) - v i) ∂μ := by
    have h1 : gardingOp μ ι U (fun A => ((I⁻¹ * matBump ε hε A : ℝ) : ℂ)) (v i) =
        I⁻¹ • ∫ g : G, b g • U g (v i) ∂μ := by
      simp only [gardingOp, b, Complex.ofReal_mul, ← Complex.coe_smul, mul_smul, integral_smul]
    have h2 : v i = I⁻¹ • ∫ g : G, b g • v i ∂μ := by
      rw [integral_smul_const, smul_smul, inv_mul_cancel₀ hI_pos.ne', one_smul]
    have hint1 : Integrable (fun g : G => b g • U g (v i)) μ :=
      (hb_cont.smul (hU (v i))).integrable_of_hasCompactSupport
        (hb_supp.of_isClosed_subset isClosed_closure
          (closure_minimal (fun g hg => subset_closure fun h0 => hg (by simp [h0])) isClosed_closure))
    have hint2 : Integrable (fun g : G => b g • v i) μ := hb_int.smul_const (v i)
    calc gardingOp μ ι U (fun A => ((I⁻¹ * matBump ε hε A : ℝ) : ℂ)) (v i) - v i
        = I⁻¹ • ∫ g : G, b g • U g (v i) ∂μ - I⁻¹ • ∫ g : G, b g • v i ∂μ := by rw [h1, ← h2]
      _ = I⁻¹ • (∫ g : G, b g • U g (v i) ∂μ - ∫ g : G, b g • v i ∂μ) := (smul_sub _ _ _).symm
      _ = I⁻¹ • ∫ g : G, (b g • U g (v i) - b g • v i) ∂μ := by rw [integral_sub hint1 hint2]
      _ = I⁻¹ • ∫ g : G, b g • (U g (v i) - v i) ∂μ := by
          congr 1; exact integral_congr_ae (ae_of_all _ fun g => (smul_sub _ _ _).symm)
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hI_pos.le)]
  have hnorm_le : ‖∫ g : G, b g • (U g (v i) - v i) ∂μ‖ ≤ I * (δ / 2) := by
    calc ‖∫ g : G, b g • (U g (v i) - v i) ∂μ‖
        ≤ ∫ g : G, ‖b g • (U g (v i) - v i)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ g : G, b g * (δ / 2) ∂μ := by
          refine integral_mono ?_ (hb_int.mul_const _) fun g => ?_
          · have hcont : Continuous fun g : G => ‖b g • (U g (v i) - v i)‖ :=
              (hb_cont.smul ((hU (v i)).sub continuous_const)).norm
            have hsupp : HasCompactSupport fun g : G => ‖b g • (U g (v i) - v i)‖ :=
              hb_supp.of_isClosed_subset isClosed_closure
                (closure_minimal (fun g hg => subset_closure fun h0 => hg (by simp [h0])) isClosed_closure)
            exact hcont.integrable_of_hasCompactSupport hsupp
          · rw [norm_smul, Real.norm_of_nonneg (matBump_nonneg ε hε (matOfSL2C (ι g)))]
            by_cases hle : frobDistSq (matOfSL2C (ι g)) ≤ ε
            · exact mul_le_mul_of_nonneg_left (hsmall g hle i).le (matBump_nonneg ε hε (matOfSL2C (ι g)))
            · have h0 : matBump ε hε (matOfSL2C (ι g)) = 0 := matBump_eq_zero_of_ge ε hε (le_of_not_ge hle)
              simp only [b, h0, zero_mul, le_refl]
      _ = I * (δ / 2) := integral_mul_const _ _
  calc I⁻¹ * ‖∫ g : G, b g • (U g (v i) - v i) ∂μ‖
      ≤ I⁻¹ * (I * (δ / 2)) := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hI_pos.le)
    _ = δ / 2 := by field_simp [hI_pos.ne']
    _ < δ := by linarith

omit [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] in
/-- **Automatic Smoothness of Finite-Dimensional `K`-Types:**
If `W : Submodule ℂ H` is finite-dimensional and preserved by every `gardingOp` with real
`matBump ε hε`, then there exists a SINGLE smooth compactly supported unitary-conjugation-invariant
function `Ψ : Mat2 → ℂ` such that every `w ∈ W` equals `gardingOp μ ι U Ψ u` for some `u ∈ W`. -/
theorem exists_garding_repr_of_finDim (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    (W : Submodule ℂ H) [FiniteDimensional ℂ W]
    (hW_pres : ∀ (ε : ℝ) (hε : 0 < ε) (w : H), w ∈ W →
      gardingOp μ ι U (fun A => (matBump ε hε A : ℂ)) w ∈ W) :
    ∃ (ε : ℝ) (hε : 0 < ε) (c : ℝ),
      let Ψ : Mat2 → ℂ := fun A => ((c * matBump ε hε A : ℝ) : ℂ)
      ContDiff ℝ ∞ Ψ ∧ HasCompactSupport Ψ ∧
      (∀ (k A : Mat2), matMul k (matAdj k) = matOne → Ψ (matMul (matMul k A) (matAdj k)) = Ψ A) ∧
      ∀ w ∈ W, ∃ u ∈ W, gardingOp μ ι U Ψ u = w := by
  let d := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := stdOrthonormalBasis ℂ W
  obtain ⟨ε, hε, c, _, happrox⟩ := gardingOp_approx_id_finset μ ι hι U hU
    (fun i : Fin d => (b i).1) (δ := (2 * (d + 1 : ℝ))⁻¹) (by positivity)
  let Ψ : Mat2 → ℂ := fun A => ((c * matBump ε hε A : ℝ) : ℂ)
  have hΨ_cd : ContDiff ℝ ∞ Ψ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_matBump ε hε))
  have hΨ_supp : HasCompactSupport Ψ :=
    ((hasCompactSupport_matBump ε hε).mul_left).comp_left Complex.ofReal_zero
  have hΨ_conj : ∀ (k A : Mat2), matMul k (matAdj k) = matOne →
      Ψ (matMul (matMul k A) (matAdj k)) = Ψ A := fun k A hk => by
    simp only [Ψ, matBump_conj_unitary ε hε k A hk]
  have hΨ_pres : ∀ w ∈ W, gardingOp μ ι U Ψ w ∈ W := fun w hw => by
    have hsm : gardingOp μ ι U Ψ w = (c : ℂ) • gardingOp μ ι U (fun A => (matBump ε hε A : ℂ)) w := by
      simpa only [Ψ, Complex.ofReal_mul] using gardingOp_smul_phi μ ι U (c : ℂ) (fun A => (matBump ε hε A : ℂ)) w
    rw [hsm]; exact W.smul_mem _ (hW_pres ε hε w hw)
  let T : W →ₗ[ℂ] W := (gardingOpLM μ ι hι U hU hΨ_cd.continuous hΨ_supp).restrict hΨ_pres
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hw_exp : w = ∑ i : Fin d, ⟪b i, w⟫_ℂ • b i := (b.sum_repr' w).symm
    have hdiff : ‖T w - w‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
      have h1 : (T w - w : W).1 = ∑ i : Fin d, ⟪b i, w⟫_ℂ • (gardingOp μ ι U Ψ (b i).1 - (b i).1) := by
        conv_lhs => rw [hw_exp]
        simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub, AddSubmonoidClass.coe_finsetSum,
          Submodule.coe_smul_of_tower]
        rfl
      change ‖(T w - w : W).1‖ ≤ (1 / 2 : ℝ) * ‖w‖
      rw [h1]
      calc ‖∑ i : Fin d, ⟪b i, w⟫_ℂ • (gardingOp μ ι U Ψ (b i).1 - (b i).1)‖
          ≤ ∑ i : Fin d, ‖⟪b i, w⟫_ℂ • (gardingOp μ ι U Ψ (b i).1 - (b i).1)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin d, ‖w‖ * (2 * (d + 1 : ℝ))⁻¹ := Finset.sum_le_sum fun i _ => by
            rw [norm_smul]
            have hcs : ‖⟪b i, w⟫_ℂ‖ ≤ ‖w‖ := by
              have h := norm_inner_le_norm (𝕜 := ℂ) (b i) w
              rwa [b.orthonormal.1 i, one_mul] at h
            exact mul_le_mul hcs (happrox i).le (norm_nonneg _) (norm_nonneg w)
        _ = (d : ℝ) * (‖w‖ * (2 * (d + 1 : ℝ))⁻¹) := by simp
        _ ≤ (1 / 2 : ℝ) * ‖w‖ := by
            have hle : (d : ℝ) * (2 * (d + 1 : ℝ))⁻¹ ≤ 1 / 2 := by
              rw [mul_inv_le_iff₀ (by positivity)]; linarith
            nlinarith [norm_nonneg w]
    rw [hw, zero_sub, norm_neg] at hdiff
    exact norm_eq_zero.mp (by linarith [norm_nonneg w])
  have hsurj : Function.Surjective T := LinearMap.surjective_of_injective hinj
  refine ⟨ε, hε, c, hΨ_cd, hΨ_supp, hΨ_conj, fun w hw => ?_⟩
  obtain ⟨⟨u, hu⟩, hTu⟩ := hsurj ⟨w, hw⟩
  exact ⟨u, hu, congr_arg Subtype.val hTu⟩

/-! ### Section 4: Differentiation of Gårding Vectors Along Smooth 1-Parameter Subgroups -/

/-- Canonical Lie-algebra derivative along a 1-parameter subgroup `γ : ℝ → G`. -/
def oneParamDeriv (U : G →* (H →ₗᵢ[ℂ] H)) (γ : ℝ → G) (v : H) : H :=
  deriv (fun t : ℝ => U (γ t) v) 0

omit [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [CompleteSpace H] in
/-- **Skew-Adjointness of `oneParamDeriv`:** for any two vectors differentiable at `0` along `γ`,
`⟪u, dU(γ) v⟫_ℂ = -⟪dU(γ) u, v⟫_ℂ`. -/
lemma inner_deriv_skew (U : G →* (H →ₗᵢ[ℂ] H)) {γ : ℝ → G} (hγ0 : γ 0 = 1)
    {u v du dv : H}
    (hu : HasDerivAt (fun t : ℝ => U (γ t) u) du 0)
    (hv : HasDerivAt (fun t : ℝ => U (γ t) v) dv 0) :
    ⟪u, dv⟫_ℂ = -⟪du, v⟫_ℂ := by
  let B : H →L[ℝ] H →L[ℝ] ℂ :=
    LinearMap.mkContinuous₂
      { toFun := fun x =>
          { toFun := fun y => ⟪x, y⟫_ℂ
            map_add' := inner_add_right x
            map_smul' := fun r y => by rw [← Complex.coe_smul, inner_smul_right]; rfl }
        map_add' := fun x₁ x₂ => by ext y; exact inner_add_left x₁ x₂ y
        map_smul' := fun r x => by ext y; change ⟪r • x, y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ; rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal] }
      1 fun x y => by rw [one_mul]; exact norm_inner_le_norm x y
  have hd1 : HasDerivAt (fun t : ℝ => ⟪U (γ t) u, U (γ t) v⟫_ℂ)
      (⟪U (γ 0) u, dv⟫_ℂ + ⟪du, U (γ 0) v⟫_ℂ) 0 := by
    exact (B.isBoundedBilinearMap.hasFDerivAt (U (γ 0) u, U (γ 0) v)).comp_hasDerivAt 0 (hu.prodMk hv)
  rw [hγ0, map_one] at hd1
  change HasDerivAt _ (⟪u, dv⟫_ℂ + ⟪du, v⟫_ℂ) 0 at hd1
  have hconst : (fun t : ℝ => ⟪U (γ t) u, U (γ t) v⟫_ℂ) = fun _ => ⟪u, v⟫_ℂ :=
    funext fun t => (U (γ t)).inner_map_map u v
  have hd0 : HasDerivAt (fun t : ℝ => ⟪U (γ t) u, U (γ t) v⟫_ℂ) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 _
  exact eq_neg_of_add_eq_zero_left (hd1.unique hd0)

omit [SecondCountableTopology G] in
/-- **Smooth Differentiation of Gårding Vectors:**
Along any smooth 1-parameter subgroup `γ : ℝ → G` with `HasDerivAt (fun t => matOfSL2C (ι (γ t))) X 0`,
`t ↦ U (γ t) (gardingOp μ ι U Φ v)` is differentiable at every `t₀ : ℝ` with exact derivative
`U (γ t₀) (gardingOp μ ι U (matLeftDeriv X Φ) v)`. -/
theorem hasDerivAt_gardingOp_curve (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    {γ : ℝ → G} {X : Mat2}
    (hγ0 : γ 0 = 1) (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hγ_cd : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (ι (γ t)))
    (hγ_deriv : HasDerivAt (fun t : ℝ => matOfSL2C (ι (γ t))) X 0)
    {Φ : Mat2 → ℂ} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_supp : HasCompactSupport Φ)
    (v : H) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => U (γ t) (gardingOp μ ι U Φ v))
      (U (γ t₀) (gardingOp μ ι U (matLeftDeriv X Φ) v)) t₀ := by
  suffices h0 : HasDerivAt (fun s : ℝ => U (γ s) (gardingOp μ ι U Φ v))
      (gardingOp μ ι U (matLeftDeriv X Φ) v) 0 by
    have hsub0 : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have h0' : HasDerivAt (fun s : ℝ => (U (γ t₀)) (U (γ s) (gardingOp μ ι U Φ v)))
        ((U (γ t₀)) (gardingOp μ ι U (matLeftDeriv X Φ) v)) (t₀ - t₀) := by
      rw [sub_self]
      exact ((U (γ t₀)).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0
    have hcomp := HasDerivAt.scomp (h := fun t : ℝ => t - t₀) t₀ h0' hsub0
    have hfun : ((fun s : ℝ => (U (γ t₀)) (U (γ s) (gardingOp μ ι U Φ v))) ∘
        fun t : ℝ => t - t₀) = fun t : ℝ => U (γ t) (gardingOp μ ι U Φ v) := funext fun t => by
      change (U (γ t₀) * U (γ (t - t₀))) (gardingOp μ ι U Φ v) = U (γ t) (gardingOp μ ι U Φ v)
      rw [← map_mul, ← hγ_add, add_sub_cancel]
    rw [hfun, one_smul] at hcomp; exact hcomp
  have hshift (s : ℝ) : U (γ s) (gardingOp μ ι U Φ v) =
      ∫ g : G, Φ (matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι g))) • U g v ∂μ := by
    change (U (γ s)).toContinuousLinearMap (∫ g : G, Φ (matOfSL2C (ι g)) • U g v ∂μ) = _
    rw [← (U (γ s)).toContinuousLinearMap.integral_comp_comm
      (integrable_garding_integrand μ ι hι U hU hΦ_cd.continuous hΦ_supp v)]
    have hrew : (fun g : G => (U (γ s)).toContinuousLinearMap (Φ (matOfSL2C (ι g)) • U g v)) =
        fun g : G => Φ (matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι (γ s * g)))) • U (γ s * g) v :=
      funext fun g => by
        change U (γ s) (Φ (matOfSL2C (ι g)) • U g v) = _
        rw [map_smul, show matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι (γ s * g))) = matOfSL2C (ι g) by
          rw [← matOfSL2C_mul, ← map_mul, ← mul_assoc, ← hγ_add, neg_add_cancel, hγ0, one_mul]]
        congr 1; change (U (γ s) * U g) v = _; rw [← map_mul]
    rw [hrew]
    exact integral_mul_left_eq_self (fun h : G => Φ (matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι h))) • U h v) (γ s)
  simp_rw [hshift]
  have hmat_deriv (s : ℝ) (A : Mat2) :
      HasDerivAt (fun t : ℝ => matMul (matOfSL2C (ι (γ (-t)))) A)
        (-(matMul X (matMul (matOfSL2C (ι (γ (-s)))) A))) s := by
    have hmul_right : HasDerivAt (fun u : ℝ => matMul (matOfSL2C (ι (γ u))) (matMul (matOfSL2C (ι (γ (-s)))) A))
        (matMul X (matMul (matOfSL2C (ι (γ (-s)))) A)) (s - s) := by
      rw [sub_self]
      exact (matRightMulCLM (matMul (matOfSL2C (ι (γ (-s)))) A)).hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
    have hsub : HasDerivAt (fun t : ℝ => s - t) (-1) s := by
      simpa using (hasDerivAt_const s s).fun_sub (hasDerivAt_id s)
    have hcomp := hmul_right.scomp s hsub
    have hfun : ((fun u : ℝ => matMul (matOfSL2C (ι (γ u))) (matMul (matOfSL2C (ι (γ (-s)))) A)) ∘
        fun t : ℝ => s - t) = fun t : ℝ => matMul (matOfSL2C (ι (γ (-t)))) A := funext fun t => by
      dsimp only [Function.comp_apply]
      rw [← matMul_assoc, ← matOfSL2C_mul, ← map_mul, ← hγ_add, show s - t + -s = -t by ring]
    rw [hfun, neg_one_smul] at hcomp; exact hcomp
  let F : ℝ → G → H := fun s g => Φ (matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι g))) • U g v
  let F' : ℝ → G → H := fun s g => matLeftDeriv X Φ (matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι g))) • U g v
  have hF_deriv : ∀ s : ℝ, ∀ g : G, HasDerivAt (fun t => F t g) (F' s g) s := fun s g =>
    (((hΦ_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s (hmat_deriv s (matOfSL2C (ι g)))).smul_const _
  let S : Set Mat2 := (fun t : ℝ => matOfSL2C (ι (γ t))) '' Set.Icc (-1) 1
  have hS_comp : IsCompact S := isCompact_Icc.image hγ_cd.continuous
  have hmul_cont : Continuous fun p : Mat2 × Mat2 => matMul p.1 p.2 :=
    continuous_pi fun i => continuous_pi fun j =>
      (((contDiff_mat2_entry i 0).continuous.comp continuous_fst).mul
        ((contDiff_mat2_entry 0 j).continuous.comp continuous_snd)).add
        (((contDiff_mat2_entry i 1).continuous.comp continuous_fst).mul
        ((contDiff_mat2_entry 1 j).continuous.comp continuous_snd))
  let Kmat : Set Mat2 := (fun p : Mat2 × Mat2 => matMul p.1 p.2) '' (S ×ˢ tsupport Φ)
  have hKmat_comp : IsCompact Kmat := (hS_comp.prod hΦ_supp).image hmul_cont
  let KG : Set G := (fun g : G => matOfSL2C (ι g)) ⁻¹' Kmat
  have hKG_comp : IsCompact KG := hι.isCompact_preimage hKmat_comp
  have hF'_supp : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ g : G, g ∉ KG → F' s g = 0 := fun s hs g hg => by
    have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs; exact ⟨hs.1.le, hs.2.le⟩
    have hnot : matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι g)) ∉ tsupport Φ := fun hmem => hg <| by
      refine ⟨(matOfSL2C (ι (γ s)), matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι g))), ⟨⟨s, hs1, rfl⟩, hmem⟩, ?_⟩
      dsimp only; rw [← matMul_assoc, ← matOfSL2C_mul, ← map_mul, ← hγ_add, add_neg_cancel, hγ0,
        map_one, matOfSL2C_one, matMul_one_left]
    have h0 : matLeftDeriv X Φ (matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι g))) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hnot (tsupport_matLeftDeriv_subset X Φ hm)
    simp [F', h0]
  have hF'_cont : Continuous fun p : ℝ × G =>
      ‖matLeftDeriv X Φ (matMul (matOfSL2C (ι (γ (-p.1)))) (matOfSL2C (ι p.2)))‖ :=
    ((contDiff_matLeftDeriv X hΦ_cd).continuous.comp
      (hmul_cont.comp ((hγ_cd.continuous.comp continuous_neg).comp continuous_fst |>.prodMk
        (hι.continuous.comp continuous_snd)))).norm
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hKG_comp).exists_bound_of_continuousOn
    hF'_cont.continuousOn
  let bound : G → ℝ := Set.indicator KG (fun _ => max C 0 * ‖v‖)
  have hbound_int : Integrable bound μ :=
    (integrableOn_const hKG_comp.measure_lt_top.ne).integrable_indicator hKG_comp.measurableSet
  have hF_int (s : ℝ) : Integrable (F s) μ := by
    have hcont : Continuous (F s) :=
      (hΦ_cd.continuous.comp (hmul_cont.comp (continuous_const.prodMk hι.continuous))).smul (hU v)
    have hsupp : HasCompactSupport (F s) := by
      have hcomp : IsCompact ((fun g : G => matOfSL2C (ι g)) ⁻¹'
          (matLeftMulCLM (matOfSL2C (ι (γ s))) '' tsupport Φ)) :=
        hι.isCompact_preimage (hΦ_supp.image (matLeftMulCLM _).continuous)
      refine hcomp.of_isClosed_subset isClosed_closure (closure_minimal (fun g hg => ?_)
        ((hΦ_supp.image (matLeftMulCLM _).continuous).isClosed.preimage hι.continuous))
      refine ⟨matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι g)),
        subset_closure fun h0 => hg (by simp [F, h0]), ?_⟩
      change matMul (matOfSL2C (ι (γ s))) (matMul (matOfSL2C (ι (γ (-s)))) (matOfSL2C (ι g))) = matOfSL2C (ι g)
      rw [← matMul_assoc, ← matOfSL2C_mul, ← map_mul, ← hγ_add, add_neg_cancel, hγ0,
        map_one, matOfSL2C_one, matMul_one_left]
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun s => (hF_int s).aestronglyMeasurable)
    (hF_int 0)
    (by
      have h0 : F' 0 = fun g : G => matLeftDeriv X Φ (matOfSL2C (ι g)) • U g v := funext fun g => by
        simp only [F', neg_zero, hγ0, map_one, matOfSL2C_one, matMul_one_left]
      rw [h0]
      exact (integrable_garding_integrand μ ι hι U hU
        (contDiff_matLeftDeriv X hΦ_cd).continuous (hasCompactSupport_matLeftDeriv X hΦ_supp) v).aestronglyMeasurable)
    (ae_of_all _ fun g s hs => by
      by_cases hg : g ∈ KG
      · simp only [bound, Set.indicator_of_mem hg, F', norm_smul, (U g).norm_map]
        have hs1 : s ∈ Set.Icc (-1 : ℝ) 1 := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs; exact ⟨hs.1.le, hs.2.le⟩
        have hb := hC (s, g) ⟨hs1, hg⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
        exact mul_le_mul_of_nonneg_right (hb.trans (le_max_left C 0)) (norm_nonneg v)
      · simp only [bound, Set.indicator_of_notMem hg, hF'_supp s hs g hg, norm_zero, le_refl])
    hbound_int
    (ae_of_all _ fun g s _ => hF_deriv s g)).2
  have hval0 : ∫ g : G, F' 0 g ∂μ = gardingOp μ ι U (matLeftDeriv X Φ) v := by
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [F', neg_zero, hγ0, map_one, matOfSL2C_one, matMul_one_left]
  rwa [hval0] at hmain

omit [SecondCountableTopology G] in
lemma oneParamDeriv_gardingOp (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    {γ : ℝ → G} {X : Mat2}
    (hγ0 : γ 0 = 1) (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hγ_cd : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (ι (γ t)))
    (hγ_deriv : HasDerivAt (fun t : ℝ => matOfSL2C (ι (γ t))) X 0)
    {Φ : Mat2 → ℂ} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_supp : HasCompactSupport Φ) (v : H) :
    oneParamDeriv U γ (gardingOp μ ι U Φ v) = gardingOp μ ι U (matLeftDeriv X Φ) v := by
  have h := hasDerivAt_gardingOp_curve μ ι hι U hU hγ0 hγ_add hγ_cd hγ_deriv hΦ_cd hΦ_supp v 0
  rw [hγ0, map_one] at h; exact h.deriv

omit [SecondCountableTopology G] in
/-- Exact `n`-th iterated derivative of a Gårding vector along a smooth 1-parameter subgroup. -/
lemma oneParamDeriv_iter_gardingOp (μ : Measure G) [IsLocallyFiniteMeasure μ] [μ.IsMulLeftInvariant]
    (ι : G →* SL2C) (hι : Topology.IsClosedEmbedding fun g : G => matOfSL2C (ι g))
    (U : G →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : G => U g v)
    {γ : ℝ → G} {X : Mat2}
    (hγ0 : γ 0 = 1) (hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hγ_cd : ContDiff ℝ ∞ fun t : ℝ => matOfSL2C (ι (γ t)))
    (hγ_deriv : HasDerivAt (fun t : ℝ => matOfSL2C (ι (γ t))) X 0)
    {Φ : Mat2 → ℂ} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_supp : HasCompactSupport Φ) (v : H) :
    ∀ n : ℕ, ((oneParamDeriv U γ)^[n] (gardingOp μ ι U Φ v)) =
      gardingOp μ ι U ((matLeftDeriv X)^[n] Φ) v ∧
      ContDiff ℝ ∞ ((matLeftDeriv X)^[n] Φ) ∧
      HasCompactSupport ((matLeftDeriv X)^[n] Φ) := by
  intro n; induction n with
  | zero => exact ⟨rfl, hΦ_cd, hΦ_supp⟩
  | succ n ih =>
    rcases ih with ⟨heq, hcd, hsupp⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
    exact ⟨oneParamDeriv_gardingOp μ ι hι U hU hγ0 hγ_add hγ_cd hγ_deriv hcd hsupp v,
      contDiff_matLeftDeriv X hcd, hasCompactSupport_matLeftDeriv X hsupp⟩

end GardingEngine

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
