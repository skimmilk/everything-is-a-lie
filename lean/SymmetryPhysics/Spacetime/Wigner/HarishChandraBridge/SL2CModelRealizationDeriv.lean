/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SL2CModelRealizationCore
import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CComplementaryAction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Duality Casimir Identification & Uniform Möbius Differentiation for `SL(2, ℂ)`

Provides the two analytical bridges shared by the `SL(2, ℂ)` principal-series and
complementary-series realizations:
1. `sl2c_casimirs_of_duality`: extracts the exact `(F.casimir1Val, F.casimir2Val)` of an
   irreducible unitary representation `(H, U)` from strong differentiability at `t = 0` of the
   six one-parameter subgroups on smooth functions supported in `closedBall (0 : ℂ) 2`.
2. `mulChar` and `sl2c_action_unif_deriv`: unifies both `psChar ν m` and `‖·‖^{-2(1+σ)}` on
   `Metric.ball (1 : ℂ) (1/2)` and proves uniform first-order Taylor convergence of the Möbius
   action on `closedBall (0 : ℂ) 4` with vanishing outside `closedBall (0 : ℂ) 4`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace ContDiff Real
noncomputable section

section SL2CRealizationDeriv

/-! ### Section 1: Abstract Duality Casimir Extraction -/

/-- Extracts the exact Casimir eigenvalues `(F.casimir1Val, F.casimir2Val)` of an irreducible
unitary `SL(2, ℂ)` representation from strong derivatives of the six one-parameter subgroups on
smooth functions supported in `closedBall (0 : ℂ) 2`. -/
theorem sl2c_casimirs_of_duality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : SL2C →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SL2C => U g v)
    (hirr : IsUnitaryIrreducible U) {F : SL2CUnitaryFamily}
    (e : SL2CGKUnitaryEquiv (sl2cIrredToGKModule U hU hirr) (sl2cGKModel F))
    (α β : ℂ) (ι : (ℂ → ℂ) → H)
    (hι_add : ∀ f g, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
      ContDiff ℝ ∞ g → tsupport g ⊆ Metric.closedBall (0 : ℂ) 2 →
      ι (fun z => f z + g z) = ι f + ι g)
    (hι_smul : ∀ (c : ℂ) f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
      ι (fun z => c * f z) = c • ι f)
    (hι_congr : ∀ f g, (∀ z, f z = g z) → ι f = ι g)
    (hι_J1 : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
      HasDerivAt (fun t => U (su2Rot1 t).1 (ι f)) (ι (sl2cDiffOp α β sl2cMatJ1 f)) 0)
    (hι_J2 : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
      HasDerivAt (fun t => U (su2Rot2 t).1 (ι f)) (ι (sl2cDiffOp α β sl2cMatJ2 f)) 0)
    (hι_J3 : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
      HasDerivAt (fun t => U (su2Rot3 t).1 (ι f)) (ι (sl2cDiffOp α β sl2cMatJ3 f)) 0)
    (hι_K1 : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
      HasDerivAt (fun t => U (sl2cBoost1 t) (ι f)) (ι (sl2cDiffOp α β sl2cMatK1 f)) 0)
    (hι_K2 : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
      HasDerivAt (fun t => U (sl2cBoost2 t) (ι f)) (ι (sl2cDiffOp α β sl2cMatK2 f)) 0)
    (hι_K3 : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
      HasDerivAt (fun t => U (sl2cBoost3 t) (ι f)) (ι (sl2cDiffOp α β sl2cMatK3 f)) 0)
    {f₀ : ℂ → ℂ} (hf₀_cd : ContDiff ℝ ∞ f₀) (hf₀_supp : tsupport f₀ ⊆ Metric.closedBall (0 : ℂ) 2)
    (hf₀_ne : ι f₀ ≠ 0) :
    ((F.casimir1Val : ℝ) : ℂ) = (α * (α + 2) + β * (β + 2)) / 2 ∧
    ((F.casimir2Val : ℝ) : ℂ) = I * (α * (α + 2) - β * (β + 2)) / 4 := by
  let M := sl2cIrredToGKModule U hU hirr
  let hsm := sl2cKFinite_le_gardingSmooth U hU hirr
  let J1 : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU := (1 / 2 : ℂ) • (M.Jp + M.Jm)
  let J2 : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU := (-(I / 2 : ℂ)) • (M.Jp - M.Jm)
  let K1 : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU := (1 / 2 : ℂ) • (M.Kp + M.Km)
  let K2 : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU := (-(I / 2 : ℂ)) • (M.Kp - M.Km)
  have hI2 : I * I = -1 := Complex.I_mul_I
  have hJ1_coe (v : SL2CKFinite U hU) : (J1 v).1 = I • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 := by
    change (1 / 2 : ℂ) • ((I • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 +
      I • (I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1)) +
      (I • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 -
      I • (I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1))) = _
    module
  have hJ2_coe (v : SL2CKFinite U hU) : (J2 v).1 = I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1 := by
    change (-(I / 2 : ℂ)) • ((I • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 +
      I • (I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1)) -
      (I • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 -
      I • (I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1))) = _
    simp only [smul_add, smul_sub, smul_smul]
    have hc : (-(I / 2 : ℂ)) * (I * I) * 2 = I := by linear_combination -(I / 2) * 2 * Complex.I_sq
    calc (-(I / 2 : ℂ) * I) • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 +
          (-(I / 2 : ℂ) * (I * I)) • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1 -
          ((-(I / 2 : ℂ) * I) • oneParamDeriv U (fun t => (su2Rot1 t).1) v.1 -
            (-(I / 2 : ℂ) * (I * I)) • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1)
        = ((-(I / 2 : ℂ)) * (I * I) * 2) • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1 := by module
      _ = I • oneParamDeriv U (fun t => (su2Rot2 t).1) v.1 := by rw [hc]
  have hK1_coe (v : SL2CKFinite U hU) : (K1 v).1 = I • oneParamDeriv U sl2cBoost1 v.1 := by
    change (1 / 2 : ℂ) • ((I • oneParamDeriv U sl2cBoost1 v.1 + I • (I • oneParamDeriv U sl2cBoost2 v.1)) +
      (I • oneParamDeriv U sl2cBoost1 v.1 - I • (I • oneParamDeriv U sl2cBoost2 v.1))) = _
    module
  have hK2_coe (v : SL2CKFinite U hU) : (K2 v).1 = I • oneParamDeriv U sl2cBoost2 v.1 := by
    change (-(I / 2 : ℂ)) • ((I • oneParamDeriv U sl2cBoost1 v.1 + I • (I • oneParamDeriv U sl2cBoost2 v.1)) -
      (I • oneParamDeriv U sl2cBoost1 v.1 - I • (I • oneParamDeriv U sl2cBoost2 v.1))) = _
    simp only [smul_add, smul_sub, smul_smul]
    have hc : (-(I / 2 : ℂ)) * (I * I) * 2 = I := by linear_combination -(I / 2) * 2 * Complex.I_sq
    calc (-(I / 2 : ℂ) * I) • oneParamDeriv U sl2cBoost1 v.1 +
          (-(I / 2 : ℂ) * (I * I)) • oneParamDeriv U sl2cBoost2 v.1 -
          ((-(I / 2 : ℂ) * I) • oneParamDeriv U sl2cBoost1 v.1 -
            (-(I / 2 : ℂ) * (I * I)) • oneParamDeriv U sl2cBoost2 v.1)
        = ((-(I / 2 : ℂ)) * (I * I) * 2) • oneParamDeriv U sl2cBoost2 v.1 := by module
      _ = I • oneParamDeriv U sl2cBoost2 v.1 := by rw [hc]
  have hJp_eq (v) : M.Jp v = J1 v + I • J2 v := by
    simp only [J1, J2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_add, smul_sub, smul_smul]
    have hc : I * -(I / 2 : ℂ) = 1 / 2 := by linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [hc]; module
  have hJm_eq (v) : M.Jm v = J1 v - I • J2 v := by
    simp only [J1, J2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_add, smul_sub, smul_smul]
    have hc : I * -(I / 2 : ℂ) = 1 / 2 := by linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [hc]; module
  have hKp_eq (v) : M.Kp v = K1 v + I • K2 v := by
    simp only [K1, K2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_add, smul_sub, smul_smul]
    have hc : I * -(I / 2 : ℂ) = 1 / 2 := by linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [hc]; module
  have hKm_eq (v) : M.Km v = K1 v - I • K2 v := by
    simp only [K1, K2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, smul_add, smul_sub, smul_smul]
    have hc : I * -(I / 2 : ℂ) = 1 / 2 := by linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [hc]; module
  have hC1_eq (v : SL2CKFinite U hU) : M.casimir1 v =
      (J1 (J1 v) + J2 (J2 v) + M.J3 (M.J3 v)) - (K1 (K1 v) + K2 (K2 v) + M.K3 (M.K3 v)) := by
    simp only [SL2CUnitaryGKModule.casimir1, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.smul_apply]
    rw [hJp_eq, hJm_eq, hJm_eq, hJp_eq, hKp_eq, hKm_eq, hKm_eq, hKp_eq]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul, hI2]; module
  have hC2_eq (v : SL2CKFinite U hU) : M.casimir2 v =
      K1 (J1 v) + K2 (J2 v) + M.K3 (M.J3 v) := by
    have hsum : M.Jp (M.Km v) + M.Jm (M.Kp v) = M.Kp (M.Jm v) + M.Km (M.Jp v) := by
      have hA : M.Jp (M.Km v) = M.Km (M.Jp v) + (2 : ℂ) • M.K3 v := eq_add_of_sub_eq' (M.comm_Jp_Km v)
      have hB : M.Jm (M.Kp v) = M.Kp (M.Jm v) + (-2 : ℂ) • M.K3 v := eq_add_of_sub_eq' (M.comm_Jm_Kp v)
      rw [hA, hB]; module
    simp only [SL2CUnitaryGKModule.casimir2, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    rw [M.J3_K3_eq v, hsum, hKp_eq, hJm_eq, hKm_eq, hJp_eq]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul, hI2]; module
  -- Single-step duality: `⟪(L v).1, ι f⟫ = I * ⟪v.1, ι (sl2cDiffOp α β X f)⟫`.
  have hdual (L : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU) (γ : ℝ → SL2C) (X : Mat2)
      (h0 : γ 0 = 1) (ha : ∀ s t, γ (s + t) = γ s * γ t)
      (hc : ContDiff ℝ ∞ fun t => matOfSL2C (γ t)) (hd : HasDerivAt (fun t => matOfSL2C (γ t)) X 0)
      (hL : ∀ v, (L v).1 = I • oneParamDeriv U γ v.1)
      (hι : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
        HasDerivAt (fun t => U (γ t) (ι f)) (ι (sl2cDiffOp α β X f)) 0)
      (v : SL2CKFinite U hU) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Metric.closedBall (0 : ℂ) 2) :
      ⟪(L v).1, ι f⟫_ℂ = I * ⟪v.1, ι (sl2cDiffOp α β X f)⟫_ℂ := by
    have hv := sl2cGardingSmooth_hasDerivAt_zero U hU h0 ha hc hd (hsm v.2)
    have hsk := inner_deriv_skew U h0 hv (hι f hf hs)
    rw [hL v, inner_smul_left, Complex.conj_I]; linear_combination -I * hsk
  have hdual2 (L₁ L₂ : SL2CKFinite U hU →ₗ[ℂ] SL2CKFinite U hU) (γ₁ γ₂ : ℝ → SL2C) (X₁ X₂ : Mat2)
      (h10 : γ₁ 0 = 1) (h1a : ∀ s t, γ₁ (s + t) = γ₁ s * γ₁ t)
      (h1c : ContDiff ℝ ∞ fun t => matOfSL2C (γ₁ t)) (h1d : HasDerivAt (fun t => matOfSL2C (γ₁ t)) X₁ 0)
      (hL₁ : ∀ v, (L₁ v).1 = I • oneParamDeriv U γ₁ v.1)
      (hι₁ : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
        HasDerivAt (fun t => U (γ₁ t) (ι f)) (ι (sl2cDiffOp α β X₁ f)) 0)
      (h20 : γ₂ 0 = 1) (h2a : ∀ s t, γ₂ (s + t) = γ₂ s * γ₂ t)
      (h2c : ContDiff ℝ ∞ fun t => matOfSL2C (γ₂ t)) (h2d : HasDerivAt (fun t => matOfSL2C (γ₂ t)) X₂ 0)
      (hL₂ : ∀ v, (L₂ v).1 = I • oneParamDeriv U γ₂ v.1)
      (hι₂ : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall (0 : ℂ) 2 →
        HasDerivAt (fun t => U (γ₂ t) (ι f)) (ι (sl2cDiffOp α β X₂ f)) 0)
      (v : SL2CKFinite U hU) :
      ⟪(L₁ (L₂ v)).1, ι f₀⟫_ℂ = -⟪v.1, ι (sl2cDiffOp α β X₂ (sl2cDiffOp α β X₁ f₀))⟫_ℂ := by
    rw [hdual L₁ γ₁ X₁ h10 h1a h1c h1d hL₁ hι₁ (L₂ v) hf₀_cd hf₀_supp,
      hdual L₂ γ₂ X₂ h20 h2a h2c h2d hL₂ hι₂ v
        (contDiff_sl2cDiffOp α β X₁ hf₀_cd) ((tsupport_sl2cDiffOp_subset α β X₁ f₀).trans hf₀_supp)]
    linear_combination ⟪v.1, ι (sl2cDiffOp α β X₂ (sl2cDiffOp α β X₁ f₀))⟫_ℂ * Complex.I_sq
  have hM_c1 (v : SL2CKFinite U hU) : M.casimir1 v = ((F.casimir1Val : ℝ) : ℂ) • v := by
    apply e.toEquiv.injective
    have he1 : e.toEquiv (M.casimir1 v) = (sl2cGKModel F).casimir1 (e.toEquiv v) := by
      dsimp only [M]
      simp only [SL2CUnitaryGKModule.casimir1, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.smul_apply, map_sub, map_add, map_smul,
        e.map_J3, e.map_Jp, e.map_Jm, e.map_K3, e.map_Kp, e.map_Km]
    rw [he1, map_smul]; exact (sl2cGKModel_realizes_family F).1 (e.toEquiv v)
  have hM_c2 (v : SL2CKFinite U hU) : M.casimir2 v = ((F.casimir2Val : ℝ) : ℂ) • v := by
    apply e.toEquiv.injective
    have he2 : e.toEquiv (M.casimir2 v) = (sl2cGKModel F).casimir2 (e.toEquiv v) := by
      dsimp only [M]
      simp only [SL2CUnitaryGKModule.casimir2, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.smul_apply, map_add, map_smul,
        e.map_J3, e.map_Jp, e.map_Jm, e.map_K3, e.map_Kp, e.map_Km]
    rw [he2, map_smul]; exact (sl2cGKModel_realizes_family F).2.1 (e.toEquiv v)
  have hcd2 (X Y : Mat2) : ContDiff ℝ ∞ (sl2cDiffOp α β X (sl2cDiffOp α β Y f₀)) :=
    contDiff_sl2cDiffOp α β X (contDiff_sl2cDiffOp α β Y hf₀_cd)
  have hsp2 (X Y : Mat2) : tsupport (sl2cDiffOp α β X (sl2cDiffOp α β Y f₀)) ⊆ Metric.closedBall (0 : ℂ) 2 :=
    (tsupport_sl2cDiffOp_subset α β X _).trans ((tsupport_sl2cDiffOp_subset α β Y f₀).trans hf₀_supp)
  have hadd_supp {g₁ g₂ : ℂ → ℂ} (h1 : tsupport g₁ ⊆ Metric.closedBall (0 : ℂ) 2)
      (h2 : tsupport g₂ ⊆ Metric.closedBall (0 : ℂ) 2) :
      tsupport (fun z => g₁ z + g₂ z) ⊆ Metric.closedBall (0 : ℂ) 2 :=
    (tsupport_add (f := g₁) (g := g₂)).trans (Set.union_subset h1 h2)
  have hneg_supp {g : ℂ → ℂ} (h1 : tsupport g ⊆ Metric.closedBall (0 : ℂ) 2) :
      tsupport (fun z => -g z) ⊆ Metric.closedBall (0 : ℂ) 2 := by
    simpa [tsupport_neg] using h1
  have hι_neg {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Metric.closedBall (0 : ℂ) 2) :
      ι (fun z => -g z) = -ι g := by
    have h1 := hι_smul (-1 : ℂ) g hg hs; rw [neg_one_smul] at h1
    exact (hι_congr _ _ fun z => by ring).trans h1
  have hdense : (SL2CKFinite U hU).topologicalClosure = ⊤ := sl2cKFinite_dense U hU
  have heq_of_inner {c d : ℂ} (h : ∀ v : SL2CKFinite U hU, ⟪v.1, (c - d) • ι f₀⟫_ℂ = 0) : c = d := by
    have hcl : ∀ x ∈ (SL2CKFinite U hU).topologicalClosure, ⟪x, (c - d) • ι f₀⟫_ℂ = 0 :=
      (isClosed_eq ((innerSL ℂ ((c - d) • ι f₀)).continuous.comp continuous_id |> fun _ =>
        continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const).closure_subset_iff.mpr
        (fun x hx => h ⟨x, hx⟩)
    have h0 : ⟪(c - d) • ι f₀, (c - d) • ι f₀⟫_ℂ = 0 := hcl _ (hdense ▸ Submodule.mem_top)
    exact sub_eq_zero.mp ((smul_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ) |>.mp h0)).resolve_right hf₀_ne)
  refine ⟨heq_of_inner fun v => ?_, heq_of_inner fun v => ?_⟩
  · have hL : ⟪(M.casimir1 v).1, ι f₀⟫_ℂ = ⟪v.1, ((F.casimir1Val : ℝ) : ℂ) • ι f₀⟫_ℂ := by
      rw [hM_c1 v]; change ⟪((F.casimir1Val : ℝ) : ℂ) • v.1, ι f₀⟫_ℂ = _
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hR : ⟪(M.casimir1 v).1, ι f₀⟫_ℂ = ⟪v.1, ((α * (α + 2) + β * (β + 2)) / 2) • ι f₀⟫_ℂ := by
      rw [hC1_eq v, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_add, Submodule.coe_add, Submodule.coe_add,
        inner_sub_left, inner_add_left, inner_add_left, inner_add_left, inner_add_left,
        hdual2 J1 J1 _ _ _ _ su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt hJ1_coe hι_J1
          su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt hJ1_coe hι_J1 v,
        hdual2 J2 J2 _ _ _ _ su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt hJ2_coe hι_J2
          su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt hJ2_coe hι_J2 v,
        hdual2 M.J3 M.J3 _ _ _ _ su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt (fun _ => rfl) hι_J3
          su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt (fun _ => rfl) hι_J3 v,
        hdual2 K1 K1 _ _ _ _ sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt hK1_coe hι_K1
          sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt hK1_coe hι_K1 v,
        hdual2 K2 K2 _ _ _ _ sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt hK2_coe hι_K2
          sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt hK2_coe hι_K2 v,
        hdual2 M.K3 M.K3 _ _ _ _ sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt (fun _ => rfl) hι_K3
          sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt (fun _ => rfl) hι_K3 v]
      have hvec :
          -(ι (sl2cDiffOp α β sl2cMatJ1 (sl2cDiffOp α β sl2cMatJ1 f₀)) +
            ι (sl2cDiffOp α β sl2cMatJ2 (sl2cDiffOp α β sl2cMatJ2 f₀)) +
            ι (sl2cDiffOp α β sl2cMatJ3 (sl2cDiffOp α β sl2cMatJ3 f₀))) +
           (ι (sl2cDiffOp α β sl2cMatK1 (sl2cDiffOp α β sl2cMatK1 f₀)) +
            ι (sl2cDiffOp α β sl2cMatK2 (sl2cDiffOp α β sl2cMatK2 f₀)) +
            ι (sl2cDiffOp α β sl2cMatK3 (sl2cDiffOp α β sl2cMatK3 f₀))) =
          ((α * (α + 2) + β * (β + 2)) / 2) • ι f₀ := by
        rw [← hι_add _ _ (hcd2 _ _) (hsp2 _ _) (hcd2 _ _) (hsp2 _ _),
          ← hι_add _ _ ((hcd2 _ _).add (hcd2 _ _)) (hadd_supp (hsp2 _ _) (hsp2 _ _)) (hcd2 _ _) (hsp2 _ _),
          ← hι_neg (((hcd2 _ _).add (hcd2 _ _)).add (hcd2 _ _)) (hadd_supp (hadd_supp (hsp2 _ _) (hsp2 _ _)) (hsp2 _ _)),
          ← hι_add _ _ (hcd2 _ _) (hsp2 _ _) (hcd2 _ _) (hsp2 _ _),
          ← hι_add _ _ ((hcd2 _ _).add (hcd2 _ _)) (hadd_supp (hsp2 _ _) (hsp2 _ _)) (hcd2 _ _) (hsp2 _ _),
          ← hι_add _ _ ((((hcd2 _ _).add (hcd2 _ _)).add (hcd2 _ _)).neg)
            (hneg_supp (hadd_supp (hadd_supp (hsp2 _ _) (hsp2 _ _)) (hsp2 _ _)))
            (((hcd2 _ _).add (hcd2 _ _)).add (hcd2 _ _)) (hadd_supp (hadd_supp (hsp2 _ _) (hsp2 _ _)) (hsp2 _ _)),
          hι_congr _ _ (sl2cDiffOp_casimir1 α β hf₀_cd), hι_smul _ _ hf₀_cd hf₀_supp]
      rw [← hvec, inner_add_right, inner_neg_right, inner_add_right, inner_add_right, inner_add_right, inner_add_right]
      ring
    rw [sub_smul, inner_sub_right, ← hL, hR, sub_self]
  · have hL : ⟪(M.casimir2 v).1, ι f₀⟫_ℂ = ⟪v.1, ((F.casimir2Val : ℝ) : ℂ) • ι f₀⟫_ℂ := by
      rw [hM_c2 v]; change ⟪((F.casimir2Val : ℝ) : ℂ) • v.1, ι f₀⟫_ℂ = _
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hR : ⟪(M.casimir2 v).1, ι f₀⟫_ℂ = ⟪v.1, (I * (α * (α + 2) - β * (β + 2)) / 4) • ι f₀⟫_ℂ := by
      rw [hC2_eq v, Submodule.coe_add, Submodule.coe_add, inner_add_left, inner_add_left,
        hdual2 K1 J1 _ _ _ _ sl2cBoost1_zero sl2cBoost1_add sl2cBoost1_contDiff sl2cBoost1_hasDerivAt hK1_coe hι_K1
          su2Rot1_zero su2Rot1_add su2Rot1_contDiff su2Rot1_hasDerivAt hJ1_coe hι_J1 v,
        hdual2 K2 J2 _ _ _ _ sl2cBoost2_zero sl2cBoost2_add sl2cBoost2_contDiff sl2cBoost2_hasDerivAt hK2_coe hι_K2
          su2Rot2_zero su2Rot2_add su2Rot2_contDiff su2Rot2_hasDerivAt hJ2_coe hι_J2 v,
        hdual2 M.K3 M.J3 _ _ _ _ sl2cBoost3_zero sl2cBoost3_add sl2cBoost3_contDiff sl2cBoost3_hasDerivAt (fun _ => rfl) hι_K3
          su2Rot3_zero su2Rot3_add su2Rot3_contDiff su2Rot3_hasDerivAt (fun _ => rfl) hι_J3 v]
      have hvec :
          -(ι (sl2cDiffOp α β sl2cMatJ1 (sl2cDiffOp α β sl2cMatK1 f₀)) +
            ι (sl2cDiffOp α β sl2cMatJ2 (sl2cDiffOp α β sl2cMatK2 f₀)) +
            ι (sl2cDiffOp α β sl2cMatJ3 (sl2cDiffOp α β sl2cMatK3 f₀))) =
          (I * (α * (α + 2) - β * (β + 2)) / 4) • ι f₀ := by
        rw [← hι_add _ _ (hcd2 _ _) (hsp2 _ _) (hcd2 _ _) (hsp2 _ _),
          ← hι_add _ _ ((hcd2 _ _).add (hcd2 _ _)) (hadd_supp (hsp2 _ _) (hsp2 _ _)) (hcd2 _ _) (hsp2 _ _),
          ← hι_neg (((hcd2 _ _).add (hcd2 _ _)).add (hcd2 _ _)) (hadd_supp (hadd_supp (hsp2 _ _) (hsp2 _ _)) (hsp2 _ _)),
          hι_congr _ _ (sl2cDiffOp_casimir2 α β hf₀_cd), hι_smul _ _ hf₀_cd hf₀_supp]
      rw [← hvec, inner_neg_right, inner_add_right, inner_add_right]; ring
    rw [sub_smul, inner_sub_right, ← hL, hR, sub_self]

/-! ### Section 2: Unified Character & Uniform First-Order Taylor Convergence on `closedBall 0 4` -/

/-- Unified holomorphic/antiholomorphic multiplier `u^α ū^β = exp(α log u + β star(log u))`. -/
def mulChar (α β u : ℂ) : ℂ :=
  Complex.exp (α * Complex.log u + β * star (Complex.log u))

lemma psChar_eq_mulChar (ν : ℝ) (m : ℤ) {u : ℂ} (hu : u ≠ 0) :
    psChar ν m u = mulChar (((-2 + (m : ℂ) + I * (ν : ℂ)) / 2)) (((-2 - (m : ℂ) + I * (ν : ℂ)) / 2)) u := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hlog : Complex.log u = (Real.log ‖u‖ : ℂ) + (u.arg : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have hslog : star (Complex.log u) = (Real.log ‖u‖ : ℂ) - (u.arg : ℂ) * I := by
    rw [hlog, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  have hexp_eq : ((-2 + (m : ℂ) + I * (ν : ℂ)) / 2) * Complex.log u +
      ((-2 - (m : ℂ) + I * (ν : ℂ)) / 2) * star (Complex.log u) =
      ((-2 * Real.log ‖u‖ : ℝ) : ℂ) + I * ((ν * Real.log ‖u‖ : ℝ) : ℂ) + (m : ℤ) * ((u.arg : ℂ) * I) := by
    rw [hslog, hlog]; push_cast; ring
  rw [mulChar, hexp_eq, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul, ← Complex.ofReal_exp]
  have h1 : Real.exp (-2 * Real.log ‖u‖) = (‖u‖ ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg, show (2 : ℝ) * Real.log ‖u‖ = (2 : ℕ) * Real.log ‖u‖ by norm_num,
      Real.exp_nat_mul, Real.exp_log hnu]
  have h2 : Complex.exp ((u.arg : ℂ) * I) = u / (‖u‖ : ℂ) := by
    have hnorm : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu.ne'
    exact (eq_div_iff hnorm).mpr (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I u)
  rw [h1, h2, psChar, if_neg hu]

lemma compChar_eq_mulChar (σ : ℝ) {u : ℂ} (hu : u ≠ 0) :
    ((‖u‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) = mulChar (-1 - (σ : ℂ)) (-1 - (σ : ℂ)) u := by
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hlog : Complex.log u = (Real.log ‖u‖ : ℂ) + (u.arg : ℂ) * I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have hslog : star (Complex.log u) = (Real.log ‖u‖ : ℂ) - (u.arg : ℂ) * I := by
    rw [hlog, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [mulChar, hslog, hlog, Real.rpow_def_of_pos hnu, Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- **Unified Uniform First-Order Taylor Convergence:**
For any smooth `f` supported in `closedBall (0 : ℂ) 2`, any smooth 1-parameter subgroup `γ : ℝ → SL2C`
with `γ 0 = 1`, `γ'(0) = X`, `tr X = 0`, and any action agreeing with `mulChar α β (mobiusDenom) * f(mobiusAct)`
near `1`, the action vanishes outside `closedBall (0 : ℂ) 4` for small `|t|`, and its difference quotient
converges uniformly on `closedBall (0 : ℂ) 4` to `sl2cDiffOp α β X f`. -/
theorem sl2c_action_unif_deriv (α β : ℂ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport f ⊆ Metric.closedBall (0 : ℂ) 2)
    {γ : ℝ → SL2C} {X : Mat2} (hγ0 : γ 0 = 1)
    (hγ_cd : ContDiff ℝ ∞ fun t => matOfSL2C (γ t))
    (hγ_d : HasDerivAt (fun t => matOfSL2C (γ t)) X 0)
    (hX_tr : X 0 0 + X 1 1 = 0)
    (act : ℝ → ℂ → ℂ)
    (hact_eq : ∀ t z, z ∈ mobiusDom (γ t)⁻¹ → mobiusDenom (γ t)⁻¹ z ∈ Metric.ball (1 : ℂ) (1 / 2) →
      act t z = mulChar α β (mobiusDenom (γ t)⁻¹ z) * f (mobiusAct (γ t)⁻¹ z))
    (hact_zero_dom : ∀ t z, z ∉ mobiusDom (γ t)⁻¹ → act t z = 0)
    (hact_zero_f : ∀ t z, z ∈ mobiusDom (γ t)⁻¹ → f (mobiusAct (γ t)⁻¹ z) = 0 → act t z = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t, |t| ≤ δ → ∀ z ∈ Metric.closedBall (0 : ℂ) 4,
        mobiusDenom (γ t)⁻¹ z ∈ Metric.ball (1 : ℂ) (1 / 2)) ∧
      (∀ t, |t| ≤ δ → ∀ z, z ∉ Metric.closedBall (0 : ℂ) 4 → act t z = 0) ∧
      (∀ t, |t| ≤ δ → ∀ p ∈ (sl2cPoleSet (γ t) : Set ℂ), 4 < ‖p‖) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
        ∀ t, 0 < |t| → |t| < η → ∀ z ∈ Metric.closedBall (0 : ℂ) 4,
          ‖((t : ℂ)⁻¹ * (act t z - f z)) - sl2cDiffOp α β X f z‖ ≤ ε := by
  let proj (i j : Fin 2) : Mat2 →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)
  have hent_cd (i j : Fin 2) : ContDiff ℝ ∞ fun t => (γ t).1 i j :=
    (proj i j).contDiff.comp hγ_cd
  have hent_d (i j : Fin 2) : HasDerivAt (fun t => (γ t).1 i j) (X i j) 0 :=
    (proj i j).hasFDerivAt.comp_hasDerivAt 0 hγ_d
  have hent_cont (i j : Fin 2) : Continuous fun t => (γ t).1 i j := (hent_cd i j).continuous
  -- Choose `δ > 0` so that for `|t| ≤ δ`, `γ t` is within `1/16` of `I` in every entry.
  have hball_nhds : ∀ i j : Fin 2, ∀ᶠ t in 𝓝 (0 : ℝ), ‖(γ t).1 i j - matOne i j‖ ≤ 1 / 16 := fun i j => by
    have h0 : ‖(γ 0).1 i j - matOne i j‖ < 1 / 16 := by
      fin_cases i <;> fin_cases j <;> simp [hγ0, matOne]
    exact (((hent_cont i j).sub continuous_const).norm.continuousAt.eventually
      (Iio_mem_nhds h0)).mono fun _ ht => ht.le
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖(γ t).1 0 0 - 1‖ ≤ 1 / 16 ∧ ‖(γ t).1 0 1‖ ≤ 1 / 16 ∧
      ‖(γ t).1 1 0‖ ≤ 1 / 16 ∧ ‖(γ t).1 1 1 - 1‖ ≤ 1 / 16 := by
    filter_upwards [hball_nhds 0 0, hball_nhds 0 1, hball_nhds 1 0, hball_nhds 1 1] with t h00 h01 h10 h11
    exact ⟨by simpa [matOne] using h00, by simpa [matOne] using h01,
      by simpa [matOne] using h10, by simpa [matOne] using h11⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hall
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hclose {t : ℝ} (ht : |t| ≤ δ) :
      ‖(γ t).1 0 0 - 1‖ ≤ 1 / 16 ∧ ‖(γ t).1 0 1‖ ≤ 1 / 16 ∧
      ‖(γ t).1 1 0‖ ≤ 1 / 16 ∧ ‖(γ t).1 1 1 - 1‖ ≤ 1 / 16 :=
    hδ₀ (by dsimp only [δ] at ht; rw [Real.dist_eq, sub_zero]; linarith)
  have hinv_entries (t : ℝ) :
      ((γ t)⁻¹).1 0 0 = (γ t).1 1 1 ∧ ((γ t)⁻¹).1 0 1 = -(γ t).1 0 1 ∧
      ((γ t)⁻¹).1 1 0 = -(γ t).1 1 0 ∧ ((γ t)⁻¹).1 1 1 = (γ t).1 0 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.adjugate_fin_two]
  have hden_ball : ∀ t, |t| ≤ δ → ∀ z ∈ Metric.closedBall (0 : ℂ) 4,
      mobiusDenom (γ t)⁻¹ z ∈ Metric.ball (1 : ℂ) (1 / 2) := fun t ht z hz => by
    rcases hclose ht with ⟨h00, _, h10, _⟩
    rcases hinv_entries t with ⟨_, _, hi10, hi11⟩
    rw [Metric.mem_ball, dist_eq_norm, mobiusDenom, hi10, hi11]
    have hz4 : ‖z‖ ≤ 4 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    calc ‖-(γ t).1 1 0 * z + (γ t).1 0 0 - 1‖
        = ‖-(γ t).1 1 0 * z + ((γ t).1 0 0 - 1)‖ := by ring_nf
      _ ≤ ‖-(γ t).1 1 0 * z‖ + ‖(γ t).1 0 0 - 1‖ := norm_add_le _ _
      _ = ‖(γ t).1 1 0‖ * ‖z‖ + ‖(γ t).1 0 0 - 1‖ := by rw [norm_mul, norm_neg]
      _ ≤ (1 / 16) * 4 + 1 / 16 := by nlinarith [norm_nonneg z]
      _ < 1 / 2 := by norm_num
  have hout_zero : ∀ t, |t| ≤ δ → ∀ z, z ∉ Metric.closedBall (0 : ℂ) 4 → act t z = 0 := fun t ht z hz => by
    by_cases hdom : z ∈ mobiusDom (γ t)⁻¹
    · refine hact_zero_f t z hdom (image_eq_zero_of_notMem_tsupport fun hmem => ?_)
      have hw2 : ‖mobiusAct (γ t)⁻¹ z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hsupp hmem
      have hz4 : 4 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rcases hclose ht with ⟨h00, h01, h10, h11⟩
      rcases hinv_entries t with ⟨hi00, hi01, hi10, hi11⟩
      have hden_pos : 0 < ‖mobiusDenom (γ t)⁻¹ z‖ := norm_pos_iff.mpr hdom
      have hnum_lb : (7 / 8 : ℝ) * ‖z‖ ≤ ‖((γ t)⁻¹).1 0 0 * z + ((γ t)⁻¹).1 0 1‖ := by
        rw [hi00, hi01]
        have htri := norm_sub_le ((γ t).1 1 1 * z + -(γ t).1 0 1) (z)
        have hdiff : ((γ t).1 1 1 * z + -(γ t).1 0 1) - z = ((γ t).1 1 1 - 1) * z - (γ t).1 0 1 := by ring
        have h1 : ‖z‖ - ‖((γ t).1 1 1 - 1) * z - (γ t).1 0 1‖ ≤ ‖(γ t).1 1 1 * z + -(γ t).1 0 1‖ := by
          have := norm_sub_norm_le z ((γ t).1 1 1 * z + -(γ t).1 0 1)
          rw [norm_sub_rev, hdiff] at this; linarith
        have h2 : ‖((γ t).1 1 1 - 1) * z - (γ t).1 0 1‖ ≤ (1 / 16) * ‖z‖ + 1 / 16 :=
          (norm_sub_le _ _).trans (by rw [norm_mul]; nlinarith [norm_nonneg z])
        linarith
      have hden_ub : ‖mobiusDenom (γ t)⁻¹ z‖ ≤ (3 / 8 : ℝ) * ‖z‖ := by
        rw [mobiusDenom, hi10, hi11]
        have h1 : ‖-(γ t).1 1 0 * z + (γ t).1 0 0‖ ≤ ‖(γ t).1 1 0‖ * ‖z‖ + (‖(γ t).1 0 0 - 1‖ + 1) := by
          have := norm_add_le (-(γ t).1 1 0 * z) ((γ t).1 0 0)
          have h00' : ‖(γ t).1 0 0‖ ≤ ‖(γ t).1 0 0 - 1‖ + 1 := by
            have := norm_add_le ((γ t).1 0 0 - 1) (1 : ℂ); simpa using this
          rw [norm_mul, norm_neg] at this; linarith
        nlinarith
      rw [mobiusAct, norm_div, div_le_iff₀ hden_pos] at hw2
      linarith
    · exact hact_zero_dom t z hdom
  have hpole_gt : ∀ t, |t| ≤ δ → ∀ p ∈ (sl2cPoleSet (γ t) : Set ℂ), 4 < ‖p‖ := fun t ht p hp => by
    rcases hclose ht with ⟨_, _, h10, h11⟩
    by_cases hc : (γ t).1 1 0 = 0
    · simp [sl2cPoleSet, hc] at hp
    · have hp_eq : p = -((γ t).1 1 1) / (γ t).1 1 0 := by simpa [sl2cPoleSet, hc] using hp
      rw [hp_eq, norm_div, norm_neg, lt_div_iff₀ (norm_pos_iff.mpr hc)]
      have h11_lb : 15 / 16 ≤ ‖(γ t).1 1 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((γ t).1 1 1); rw [norm_sub_rev] at this; norm_num at this; linarith
      nlinarith
  -- Compute exact `t`-derivative `G(t, z)` of `F(t, z) = mulChar α β (d(t, z)) * f (w(t, z))` on `[-δ, δ] × closedBall 0 4`.
  let d : ℝ → ℂ → ℂ := fun t z => -(γ t).1 1 0 * z + (γ t).1 0 0
  let num : ℝ → ℂ → ℂ := fun t z => (γ t).1 1 1 * z - (γ t).1 0 1
  let w : ℝ → ℂ → ℂ := fun t z => num t z / d t z
  let dd : ℝ → ℂ → ℂ := fun t z => -deriv (fun s => (γ s).1 1 0) t * z + deriv (fun s => (γ s).1 0 0) t
  let dnum : ℝ → ℂ → ℂ := fun t z => deriv (fun s => (γ s).1 1 1) t * z - deriv (fun s => (γ s).1 0 1) t
  let dw : ℝ → ℂ → ℂ := fun t z => (dnum t z * d t z - num t z * dd t z) / (d t z) ^ 2
  let dM : ℝ → ℂ → ℂ := fun t z =>
    mulChar α β (d t z) * (α * (dd t z / d t z) + β * star (dd t z / d t z))
  let F : ℝ → ℂ → ℂ := fun t z => mulChar α β (d t z) * f (w t z)
  let G : ℝ → ℂ → ℂ := fun t z => dM t z * f (w t z) + mulChar α β (d t z) * (fderiv ℝ f (w t z) (dw t z))
  have hd_eq (t z) : d t z = mobiusDenom (γ t)⁻¹ z := by
    rcases hinv_entries t with ⟨_, _, hi10, hi11⟩; simp [d, mobiusDenom, hi10, hi11]
  have hw_eq (t z) : w t z = mobiusAct (γ t)⁻¹ z := by
    rcases hinv_entries t with ⟨hi00, hi01, hi10, hi11⟩
    simp [w, num, d, mobiusAct, mobiusDenom, hi00, hi01, hi10, hi11, sub_eq_add_neg]
  have hd_slit {t : ℝ} (ht : |t| ≤ δ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 4) :
      d t z ∈ Complex.slitPlane := by
    have hb : d t z ∈ Metric.ball (1 : ℂ) (1 / 2) := by rw [hd_eq]; exact hden_ball t ht z hz
    left
    have hre := (Complex.abs_re_le_norm (d t z - 1)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hb)
    simp only [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_lt.mp hre).1]
  have hd_ne {t : ℝ} (ht : |t| ≤ δ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 4) : d t z ≠ 0 :=
    Complex.slitPlane_ne_zero (hd_slit ht hz)
  have hF_hasDeriv {t : ℝ} (ht : |t| ≤ δ) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 4) :
      HasDerivAt (fun s => F s z) (G t z) t := by
    have hcd_diff (i j : Fin 2) : HasDerivAt (fun s => (γ s).1 i j) (deriv (fun s => (γ s).1 i j) t) t :=
      ((hent_cd i j).differentiable (by simp) t).hasDerivAt
    have hdd : HasDerivAt (fun s => d s z) (dd t z) t :=
      (((hcd_diff 1 0).neg.mul_const z).add (hcd_diff 0 0))
    have hdnum' : HasDerivAt (fun s => num s z) (dnum t z) t :=
      (((hcd_diff 1 1).mul_const z).sub (hcd_diff 0 1))
    have hdw' : HasDerivAt (fun s => w s z) (dw t z) t := hdnum'.div hdd (hd_ne ht hz)
    have hlog_d : HasDerivAt (fun s => Complex.log (d s z)) (dd t z / d t z) t := by
      have h1 := ((Complex.hasDerivAt_log (hd_slit ht hz)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hdd
      exact h1.congr_deriv (by simp [div_eq_inv_mul, mul_comm])
    have hslog_d : HasDerivAt (fun s => star (Complex.log (d s z))) (star (dd t z / d t z)) t :=
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hlog_d)
    have hM_d : HasDerivAt (fun s => mulChar α β (d s z)) (dM t z) t := by
      have harg := (hlog_d.const_mul α).add (hslog_d.const_mul β)
      have hexp := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t harg
      exact hexp.congr_deriv (by
        simp only [dM, mulChar, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, Pi.add_apply, smul_eq_mul]; ring)
    have hf_d : HasDerivAt (fun s => f (w s z)) (fderiv ℝ f (w t z) (dw t z)) t :=
      (hf.differentiable (by simp) (w t z)).hasFDerivAt.comp_hasDerivAt t hdw'
    exact hM_d.mul hf_d
  have hG0 (z : ℂ) : G 0 z = sl2cDiffOp α β X f z := by
    have hd0 : d 0 z = 1 := by simp [d, hγ0]
    have hnum0 : num 0 z = z := by simp [num, hγ0]
    have hw0 : w 0 z = z := by simp [w, hd0, hnum0]
    have hdd0 : dd 0 z = -X 1 0 * z + X 0 0 := by simp [dd, (hent_d 1 0).deriv, (hent_d 0 0).deriv]
    have hdnum0 : dnum 0 z = -X 0 0 * z - X 0 1 := by
      simp only [dnum, (hent_d 1 1).deriv, (hent_d 0 1).deriv]
      have h11 : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right hX_tr
      rw [h11]
    have hdw0 : dw 0 z = X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1 := by
      dsimp only [dw]; rw [hd0, hnum0, hdd0, hdnum0]; ring
    have hM0 : mulChar α β 1 = 1 := by simp [mulChar]
    have hdM0 : dM 0 z = α * (-X 1 0 * z + X 0 0) + β * star (-X 1 0 * z + X 0 0) := by
      simp [dM, hd0, hdd0, hM0]
    dsimp only [G]; rw [hdM0, hw0, hd0, hM0, one_mul, hdw0, fderiv_eq_dZ_dZbar (X 1 0 * z ^ 2 - 2 * X 0 0 * z - X 0 1)]
    simp only [sl2cDiffOp, holOp, antiholOp]; ring
  -- Continuity of `G` on the compact product `Icc (-δ) δ ×ˢ closedBall (0 : ℂ) 4` gives uniform continuity!
  let K : Set (ℝ × ℂ) := Set.Icc (-δ) δ ×ˢ Metric.closedBall (0 : ℂ) 4
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 4)
  have hG_contOn : ContinuousOn (fun p : ℝ × ℂ => G p.1 p.2) K := by
    have hc_ent (i j : Fin 2) : Continuous (fun p : ℝ × ℂ => (γ p.1).1 i j) := (hent_cont i j).comp continuous_fst
    have hc_dent (i j : Fin 2) : Continuous (fun p : ℝ × ℂ => deriv (fun s => (γ s).1 i j) p.1) :=
      ((hent_cd i j).continuous_deriv (by simp)).comp continuous_fst
    have hc_d : Continuous (fun p : ℝ × ℂ => d p.1 p.2) := ((hc_ent 1 0).neg.mul continuous_snd).add (hc_ent 0 0)
    have hc_num : Continuous (fun p : ℝ × ℂ => num p.1 p.2) := ((hc_ent 1 1).mul continuous_snd).sub (hc_ent 0 1)
    have hc_dd : Continuous (fun p : ℝ × ℂ => dd p.1 p.2) := ((hc_dent 1 0).neg.mul continuous_snd).add (hc_dent 0 0)
    have hc_dnum : Continuous (fun p : ℝ × ℂ => dnum p.1 p.2) := ((hc_dent 1 1).mul continuous_snd).sub (hc_dent 0 1)
    have hd_ne_K : ∀ p ∈ K, d p.1 p.2 ≠ 0 := fun p hp => hd_ne (abs_le.mpr hp.1) hp.2
    have hc_w : ContinuousOn (fun p : ℝ × ℂ => w p.1 p.2) K := hc_num.continuousOn.div hc_d.continuousOn hd_ne_K
    have hc_dw : ContinuousOn (fun p : ℝ × ℂ => dw p.1 p.2) K :=
      ((hc_dnum.mul hc_d).sub (hc_num.mul hc_dd)).continuousOn.div (hc_d.pow 2).continuousOn
        fun p hp => pow_ne_zero 2 (hd_ne_K p hp)
    have hc_log : ContinuousOn (fun p : ℝ × ℂ => Complex.log (d p.1 p.2)) K := fun p hp =>
      ((Complex.hasDerivAt_log (hd_slit (abs_le.mpr hp.1) hp.2)).continuousAt.comp
        (f := fun q : ℝ × ℂ => d q.1 q.2) hc_d.continuousAt).continuousWithinAt
    have hc_M : ContinuousOn (fun p : ℝ × ℂ => mulChar α β (d p.1 p.2)) K :=
      Complex.continuous_exp.comp_continuousOn ((continuousOn_const.mul hc_log).add
        (continuousOn_const.mul (Complex.conjCLE.continuous.comp_continuousOn hc_log)))
    have hc_dM : ContinuousOn (fun p : ℝ × ℂ => dM p.1 p.2) K :=
      hc_M.mul ((continuousOn_const.mul (hc_dd.continuousOn.div hc_d.continuousOn hd_ne_K)).add
        (continuousOn_const.mul (Complex.conjCLE.continuous.comp_continuousOn
          (hc_dd.continuousOn.div hc_d.continuousOn hd_ne_K))))
    have hc_f : ContinuousOn (fun p : ℝ × ℂ => f (w p.1 p.2)) K := hf.continuous.comp_continuousOn hc_w
    have hc_fd : ContinuousOn (fun p : ℝ × ℂ => fderiv ℝ f (w p.1 p.2) (dw p.1 p.2)) K :=
      ((hf.continuous_fderiv (by simp)).comp_continuousOn hc_w).clm_apply hc_dw
    exact (hc_dM.mul hc_f).add (hc_M.mul hc_fd)
  have hG_unif := hK_comp.uniformContinuousOn_of_continuous hG_contOn
  refine ⟨δ, hδ_pos, hden_ball, hout_zero, hpole_gt, fun ε hε => ?_⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuousOn_iff.mp hG_unif ε hε
  let η : ℝ := min δ r
  have hη_pos : 0 < η := lt_min hδ_pos hr_pos
  refine ⟨η, hη_pos, min_le_left _ _, fun t ht_pos ht_lt z hz => ?_⟩
  have ht_le : |t| ≤ δ := ht_lt.le.trans (min_le_left _ _)
  have hact_t : act t z = F t z := by
    have hb := hden_ball t ht_le z hz
    have hdom : z ∈ mobiusDom (γ t)⁻¹ := by
      have : mobiusDenom (γ t)⁻¹ z ≠ 0 := by rw [← hd_eq]; exact hd_ne ht_le hz
      exact this
    dsimp only [F]; rw [hact_eq t z hdom hb, hd_eq, hw_eq]
  have hF0 : F 0 z = f z := by simp [F, d, w, num, hγ0, mulChar]
  -- Apply 1D MVT to `s ↦ F s z - (s : ℂ) * G 0 z` on the closed segment between `0` and `t`.
  let φ : ℝ → ℂ := fun s => F s z - (s : ℂ) * G 0 z
  have hseg_bound : ∀ s ∈ Set.uIcc (0 : ℝ) t, ‖G s z - G 0 z‖ ≤ ε := fun s hs => by
    have hs_abs : |s| ≤ |t| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    have hsK : (s, z) ∈ K := ⟨abs_le.mp (hs_abs.trans ht_le), hz⟩
    have h0K : (0, z) ∈ K := ⟨⟨by linarith, hδ_pos.le⟩, hz⟩
    have hdist : dist (s, z) (0, z) < r := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg s)]
      exact hs_abs.trans_lt (ht_lt.trans_le (min_le_right _ _))
    exact (dist_eq_norm (G s z) (G 0 z) ▸ hr (s, z) hsK (0, z) h0K hdist).le
  have hφ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivWithinAt φ (G s z - G 0 z) (Set.uIcc 0 t) s := fun s hs => by
    have hs_abs : |s| ≤ δ := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1]; exact h2.trans ((le_abs_self t).trans ht_le)
      · rw [abs_of_nonpos h2]; linarith [neg_le_abs t]
    have h1 := hF_hasDeriv hs_abs hz
    have h2 : HasDerivAt (fun r : ℝ => (r : ℂ) * G 0 z) (G 0 z) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (G 0 z)
    exact (h1.sub h2).hasDerivWithinAt
  have hmvt := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hseg_bound
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hsub_eq : φ t - φ 0 = act t z - f z - (t : ℂ) * sl2cDiffOp α β X f z := by
    simp only [φ, hact_t, hF0, hG0, Complex.ofReal_zero, zero_mul, sub_zero]; ring
  rw [hsub_eq, Real.norm_eq_abs, sub_zero] at hmvt
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp ht_pos)
  have hrew : (t : ℂ)⁻¹ * (act t z - f z) - sl2cDiffOp α β X f z =
      (t : ℂ)⁻¹ * (act t z - f z - (t : ℂ) * sl2cDiffOp α β X f z) := by
    field_simp [htC]
  rw [hrew, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_mul_le_iff₀ ht_pos]
  linarith

end SL2CRealizationDeriv

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
