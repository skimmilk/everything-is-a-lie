/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.SpatialInvFT4D

/-!
# Regularized Momentum-Space Tempered Distributions on the Energy Half-Space

Constructs the regularized `m`-variable momentum-space tempered distribution
`regMomDist4D E m ε hε hε1 : SchwartzConfig m →L[ℂ] ℂ` for every `ε ∈ (0, 1]` by pairing
`regDensity4D E m ε hε` against `spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ)`:

1. **Uniform-Order Seminorm Bound (`regMomDist4D_seminorm_bound`):**
   There exist an `ε`-independent constant `C ≥ 0` and an `ε`-independent finite seminorm set
   `s : Finset (ℕ × ℕ)` such that
   `‖regMomDist4D E m ε hε hε1 ψ‖ ≤ C * ε⁻¹ ^ (regTubeN E m) * ∑ kl ∈ s, seminorm ℂ kl.1 kl.2 ψ`
   for all `ε ∈ (0, 1]` and all `ψ : SchwartzConfig m`.
2. **Exact Half-Space Support (`regMomDist4D_eq_zero_of_disjoint_halfSpace`):**
   Vanishes whenever `tsupport ψ` is disjoint from `HalfSpaceConfig m = {p | ∀ j, 0 ≤ p j 0}`.
3. **Exact Spatial Fourier Inversion and Laplace Evaluation (`spatialFT4D`, `euclidWaveSchwartz`,
   `regMomDist4D_eval_euclidWave`):**
   Recovers `∫ y, g y * regTube4D E m ε hε w y` identically for every `w ∈ RightPolytube (Fin m)`
   and every spatial Schwartz function `g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical FourierTransform

noncomputable section

/-! ### Energy Half-Space and Spatial Fourier Transform -/

/-- The joint non-negative energy half-space `{p : Fin m → Momentum | ∀ j, 0 ≤ p j 0}`. -/
def HalfSpaceConfig (m : ℕ) : Set (Fin m → Momentum) :=
  {p : Fin m → Momentum | ∀ j : Fin m, 0 ≤ p j 0}

lemma closedForwardConeConfig_subset_halfSpaceConfig (m : ℕ) :
    ClosedForwardConeConfig m ⊆ HalfSpaceConfig m :=
  fun _ hp j => (hp j).1

/-- Flattening continuous linear equivalence `(Fin m → Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m * 3))`. -/
def eucSpaceEquiv (m : ℕ) : (Fin m → Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m * 3)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (WithLp.equiv 2 (Fin (m * 3) → ℝ)).symm
        (fun i => y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
      invFun := fun v j a => (WithLp.equiv 2 (Fin (m * 3) → ℝ) v) (finProdFinEquiv (j, a))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun y => by
        funext j a
        change y (finProdFinEquiv.symm (finProdFinEquiv (j, a))).1
          (finProdFinEquiv.symm (finProdFinEquiv (j, a))).2 = y j a
        rw [Equiv.symm_apply_apply]
      right_inv := fun v => by
        ext i
        change v.ofLp (finProdFinEquiv (finProdFinEquiv.symm i)) = v.ofLp i
        rw [Equiv.apply_symm_apply] }

lemma inner_eucSpaceEquiv {m : ℕ} (y p_sp : Fin m → Fin 3 → ℝ) :
    inner ℝ (eucSpaceEquiv m y) (eucSpaceEquiv m p_sp) =
      ∑ j : Fin m, ∑ a : Fin 3, p_sp j a * y j a := by
  rw [PiLp.inner_apply]
  have hsum := Equiv.sum_comp finProdFinEquiv (fun i : Fin (m * 3) =>
    inner ℝ ((eucSpaceEquiv m y).ofLp i) ((eucSpaceEquiv m p_sp).ofLp i))
  rw [← hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  have he (v : Fin m → Fin 3 → ℝ) : (eucSpaceEquiv m v).ofLp (finProdFinEquiv (j, a)) = v j a := by
    change v (finProdFinEquiv.symm (finProdFinEquiv (j, a))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, a))).2 = v j a
    rw [Equiv.symm_apply_apply]
  simp [RCLike.inner_apply, he]

lemma measurePreserving_eucSpaceEquiv (m : ℕ) :
    MeasurePreserving (eucSpaceEquiv m) (volume : Measure (Fin m → Fin 3 → ℝ)) volume := by
  have hmeas : Measurable (eucSpaceEquiv m) := (eucSpaceEquiv m).continuous.measurable
  refine ⟨hmeas, ?_⟩
  let e1 : (Fin m → Fin 3 → ℝ) ≃ᵐ (Fin (m * 3) → ℝ) :=
    { toFun := fun y i => y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      invFun := fun v j a => v (finProdFinEquiv (j, a))
      left_inv := fun y => by funext j a; dsimp only; rw [Equiv.symm_apply_apply]
      right_inv := fun v => by funext i; dsimp only; rw [Equiv.apply_symm_apply]
      measurable_toFun := measurable_pi_lambda _ fun i =>
        (measurable_pi_apply (finProdFinEquiv.symm i).2).comp (measurable_pi_apply (finProdFinEquiv.symm i).1)
      measurable_invFun := measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun a =>
        measurable_pi_apply (finProdFinEquiv (j, a)) }
  have hmp1 : MeasurePreserving e1 (volume : Measure (Fin m → Fin 3 → ℝ)) volume := by
    refine ⟨e1.measurable, ?_⟩
    rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e1.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e1 ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : Fin m => Set.univ.pi (fun a : Fin 3 => s (finProdFinEquiv (j, a)))) := by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, e1, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      refine ⟨fun h j a => by simpa [Equiv.symm_apply_apply] using h (finProdFinEquiv (j, a)),
        fun h i => by have h1 := h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2; rwa [Equiv.apply_symm_apply] at h1⟩
    rw [hpre, volume_pi, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type fun p : Fin m × Fin 3 => volume (s (finProdFinEquiv p))).symm.trans
      (Equiv.prod_comp finProdFinEquiv fun i : Fin (m * 3) => volume (s i))
  have hmp2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (m * 3) → ℝ))
      (volume : Measure (Fin (m * 3) → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin (m * 3)))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m * 3))).symm
  exact (hmp2.comp hmp1).map_eq

/-- Rescaling equivalence `p_sp ↦ c • p_sp` on `Fin m → Fin 3 → ℝ`. -/
private def scaleSpaceCLE (m : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (Fin m → Fin 3 → ℝ) ≃L[ℝ] (Fin m → Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => c • p
      invFun := fun p => c⁻¹ • p
      map_add' := fun x y => smul_add c x y
      map_smul' := fun r x => smul_comm c r x
      left_inv := fun p => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      right_inv := fun p => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hc, one_smul] }

/-- Forward spatial Fourier transform CLE on `SchwartzMap (Fin m → Fin 3 → ℝ) ℂ`:
`(spatialFT4DCLE m g) p_sp = ∫ y, g y * exp (-I * ∑ j, ∑ a, p_sp j a * y j a)`. -/
def spatialFT4DCLE (m : ℕ) :
    SchwartzMap (Fin m → Fin 3 → ℝ) ℂ ≃L[ℂ] SchwartzMap (Fin m → Fin 3 → ℝ) ℂ :=
  let toEuc := schwartzCompCLE (eucSpaceEquiv m).symm
  let fourierEuc := FourierTransform.fourierCLE ℂ (SchwartzMap (EuclideanSpace ℝ (Fin (m * 3))) ℂ)
  let pullback := schwartzCompCLE (scaleSpaceCLE m (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0)))
  toEuc.trans (fourierEuc.trans (toEuc.symm.trans pullback))

theorem spatialFT4DCLE_apply {m : ℕ} (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ)
    (p_sp : Fin m → Fin 3 → ℝ) :
    spatialFT4DCLE m g p_sp =
      ∫ y : Fin m → Fin 3 → ℝ,
        g y * Complex.exp (-I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)) := by
  let q : Fin m → Fin 3 → ℝ := (2 * Real.pi)⁻¹ • p_sp
  have hlhs : spatialFT4DCLE m g p_sp =
      (𝓕 (schwartzCompCLE (eucSpaceEquiv m).symm g)) (eucSpaceEquiv m q) := rfl
  rw [hlhs, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hemb := (eucSpaceEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← (measurePreserving_eucSpaceEquiv m).integral_comp hemb]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only [schwartzCompCLE_apply, q]
  rw [ContinuousLinearEquiv.symm_apply_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    map_smul, inner_smul_right, inner_eucSpaceEquiv, mul_comm]
  congr 2
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hsum : (∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)) =
      ((∑ j : Fin m, ∑ a : Fin 3, p_sp j a * y j a : ℝ) : ℂ) := by push_cast; rfl
  rw [hsum]; push_cast; field_simp [hpiC]

/-- Exact `ℝ^{3m}` Fourier inversion formula for `spatialFT4DCLE m`. -/
theorem spatialFT4DCLE_inversion {m : ℕ} (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ)
    (y : Fin m → Fin 3 → ℝ) :
    (((2 * Real.pi : ℝ) ^ (3 * m))⁻¹ : ℂ) *
      ∫ p_sp : Fin m → Fin 3 → ℝ,
        spatialFT4DCLE m g p_sp *
          Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)) = g y := by
  have hinv : ((spatialFT4DCLE m).symm (spatialFT4DCLE m g)) y = g y := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [← hinv]
  let S := scaleSpaceCLE m (inv_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0))
  have hlhs : ((spatialFT4DCLE m).symm (spatialFT4DCLE m g)) y =
      (𝓕⁻ (schwartzCompCLE (eucSpaceEquiv m).symm (schwartzCompCLE S.symm (spatialFT4DCLE m g))))
        (eucSpaceEquiv m y) := rfl
  rw [hlhs, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hemb := (eucSpaceEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← (measurePreserving_eucSpaceEquiv m).integral_comp hemb]
  have hS_inv (q : Fin m → Fin 3 → ℝ) : S.symm q = (2 * Real.pi) • q := by
    funext j a; simp [S, scaleSpaceCLE]
  have hintegrand : (fun q : Fin m → Fin 3 → ℝ =>
      Real.fourierChar (inner ℝ (eucSpaceEquiv m q) (eucSpaceEquiv m y)) •
        (schwartzCompCLE (eucSpaceEquiv m).symm (schwartzCompCLE S.symm (spatialFT4DCLE m g)))
          (eucSpaceEquiv m q)) =
      fun q : Fin m → Fin 3 → ℝ =>
        spatialFT4DCLE m g ((2 * Real.pi) • q) *
          Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((((2 * Real.pi) • q) j a * y j a : ℝ) : ℂ)) := by
    funext q
    simp only [schwartzCompCLE_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [hS_inv q, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm, inner_eucSpaceEquiv]
    congr 2
    have hsum : ∑ j : Fin m, ∑ a : Fin 3, ((((2 * Real.pi) • q) j a * y j a : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ j : Fin m, ∑ a : Fin 3, y j a * q j a : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsum]; push_cast; ring
  rw [hintegrand]
  let f : (Fin m → Fin 3 → ℝ) → ℂ := fun p_sp =>
    spatialFT4DCLE m g p_sp * Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))
  have hscale := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (Fin m → Fin 3 → ℝ))) (hR := (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) f (2 * Real.pi)
  have hfin : Module.finrank ℝ (Fin m → Fin 3 → ℝ) = 3 * m := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp; ring
  rw [hfin] at hscale
  symm
  change ∫ q : Fin m → Fin 3 → ℝ, f ((2 * Real.pi) • q) = _
  rw [hscale, Complex.real_smul]; push_cast
  congr 1; exact integral_congr_ae (ae_of_all _ fun p_sp => by dsimp only [f]; push_cast; rfl)

/-! ### Regularized Momentum-Space Tempered Distribution `regMomDist4D` -/

/-- Integrable domination bound combining `regDensity4D` and `spatialInvFT4D (timeDiffOp4D ψ)`. -/
private lemma regMomDist4D_integrand_bound (E : OS1975SchwingerSystem4D) (m : ℕ) :
    ∃ (C_m : ℝ) (s_m : Finset (ℕ × ℕ)), 0 ≤ C_m ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (ψ : SchwartzConfig m)
        (E_vec : Fin m → ℝ) (y : Fin m → Fin 3 → ℝ),
        ‖regDensity4D E m ε hε E_vec y *
            spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) E_vec y‖ ≤
          (C_m * ε⁻¹ ^ regTubeN E m * ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ) *
            ((∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2) *
              (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹)) := by
  obtain ⟨C_d, hCd_nn, hdens⟩ := norm_regDensity4D_le E m
  let A : ℕ := regTubeM E m + 3
  let K : ℕ := regTubeQ E m + 1
  obtain ⟨C_f, s_f, hCf_nn, hft⟩ := norm_spatialInvFT4D_le m A K
  let T : SchwartzConfig m →L[ℂ] SchwartzConfig m := timeDiffOp4D m (regTubeP E m)
  have hsem (kl : ℕ × ℕ) : ∃ (s_kl : Finset (ℕ × ℕ)) (C_kl : ℝ), 0 ≤ C_kl ∧
      ∀ ψ : SchwartzConfig m, SchwartzMap.seminorm ℂ kl.1 kl.2 (T ψ) ≤
        C_kl * ∑ pq ∈ s_kl, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
    have hcont : Continuous ((SchwartzMap.seminorm ℂ kl.1 kl.2).comp T.toLinearMap) :=
      ((schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).continuous_seminorm kl).comp T.continuous
    obtain ⟨s_kl, C_kl, -, hbd⟩ := Seminorm.bound_of_continuous
      (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
      ((SchwartzMap.seminorm ℂ kl.1 kl.2).comp T.toLinearMap) hcont
    refine ⟨s_kl, C_kl, C_kl.coe_nonneg, fun ψ => (hbd ψ).trans (mul_le_mul_of_nonneg_left ?_ C_kl.coe_nonneg)⟩
    exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun pq hpq =>
      Finset.single_le_sum (fun _ _ => apply_nonneg _ _) hpq
  choose s_kl C_kl hCkl_nn hCkl_bd using hsem
  let s_m : Finset (ℕ × ℕ) := s_f.biUnion s_kl
  let C_T : ℝ := ∑ kl ∈ s_f, C_kl kl
  have hCT_nn : 0 ≤ C_T := Finset.sum_nonneg fun kl _ => hCkl_nn kl
  let C_m : ℝ := C_d * C_f * C_T * (2 : ℝ) ^ (3 * m * regTubeQ E m)
  have hCm_nn : 0 ≤ C_m := by positivity
  refine ⟨C_m, s_m, hCm_nn, fun {ε} hε hε1 ψ E_vec y => ?_⟩
  rw [norm_mul]
  have h1 := hdens hε hε1 E_vec y
  have h2 := hft (T ψ) E_vec y
  have hT_sem : (∑ kl ∈ s_f, SchwartzMap.seminorm ℂ kl.1 kl.2 (T ψ)) ≤
      C_T * ∑ pq ∈ s_m, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun kl hkl => (hCkl_bd kl ψ).trans (mul_le_mul_of_nonneg_left ?_ (hCkl_nn kl))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem s_kl hkl)
      fun _ _ _ => apply_nonneg _ _
  have hE_cancel : (∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
      (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) = ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hpos : (0 : ℝ) < 1 + |E_vec j| := by positivity
    dsimp only [A]
    rw [show regTubeM E m + 3 = (regTubeM E m + 1) + 2 by omega,
      pow_add ((1 + |E_vec j|)⁻¹), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
  have hy_cancel : (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) *
      (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ K) ≤
      (2 : ℝ) ^ (3 * m * regTubeQ E m) * ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ := by
    have h1y (j : Fin m) : 1 + ‖y j‖ ≤ ∏ a : Fin 3, (2 * (1 + (y j a) ^ 2)) := by
      have hnorm : ‖y j‖ ≤ ∑ a : Fin 3, |y j a| := by
        refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun a => ?_
        simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun b : Fin 3 => |y j b|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
      have hprod_ge : 1 + ∑ a : Fin 3, |y j a| ≤ ∏ a : Fin 3, (1 + |y j a|) :=
        one_add_sum_le_prod_one_add Finset.univ (fun a => |y j a|) (fun _ _ => abs_nonneg _)
      have hsq (a : Fin 3) : 1 + |y j a| ≤ 2 * (1 + (y j a) ^ 2) := by
        have hab : |y j a| ^ 2 = (y j a) ^ 2 := sq_abs (y j a)
        nlinarith [sq_nonneg (|y j a| - 1), abs_nonneg (y j a)]
      exact (by linarith : 1 + ‖y j‖ ≤ 1 + ∑ a : Fin 3, |y j a|).trans
        (hprod_ge.trans (Finset.prod_le_prod (fun _ _ => by positivity) fun a _ => hsq a))
    have hpow_j (j : Fin m) : (1 + ‖y j‖) ^ regTubeQ E m *
        (∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ K) ≤
        (2 : ℝ) ^ (3 * regTubeQ E m) * ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ := by
      have hp1 : (1 + ‖y j‖) ^ regTubeQ E m ≤
          (2 : ℝ) ^ (3 * regTubeQ E m) * ∏ a : Fin 3, (1 + (y j a) ^ 2) ^ regTubeQ E m := by
        calc (1 + ‖y j‖) ^ regTubeQ E m
            ≤ (∏ a : Fin 3, (2 * (1 + (y j a) ^ 2))) ^ regTubeQ E m :=
              pow_le_pow_left₀ (by positivity) (h1y j) _
          _ = ∏ a : Fin 3, ((2 : ℝ) ^ regTubeQ E m * (1 + (y j a) ^ 2) ^ regTubeQ E m) := by
              rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun _ _ => mul_pow _ _ _
          _ = (2 : ℝ) ^ (3 * regTubeQ E m) * ∏ a : Fin 3, (1 + (y j a) ^ 2) ^ regTubeQ E m := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ← pow_mul, mul_comm (regTubeQ E m) 3]
      refine (mul_le_mul_of_nonneg_right hp1 (Finset.prod_nonneg fun _ _ => by positivity)).trans_eq ?_
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun a _ => ?_
      have hpos : (0 : ℝ) < 1 + (y j a) ^ 2 := by positivity
      dsimp only [K]; rw [pow_succ ((1 + (y j a) ^ 2)⁻¹), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul]
    rw [← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod (fun _ _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
      fun j _ => hpow_j j).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1; congr 1; ring
  have hnn_f : 0 ≤ C_f * (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) *
      (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ K) :=
    mul_nonneg (mul_nonneg hCf_nn (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  have hnn_d : 0 ≤ C_d * ε⁻¹ ^ regTubeN E m * (∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
      (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCd_nn (by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hprod := mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hT_sem hnn_f)) (norm_nonneg _) hnn_d
  refine hprod.trans ?_
  have hrearr :
      (C_d * ε⁻¹ ^ regTubeN E m * (∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) *
        (∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m)) *
      (C_f * (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A) *
        (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ K) *
        (C_T * ∑ pq ∈ s_m, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ)) =
      (C_d * C_f * C_T * ε⁻¹ ^ regTubeN E m * ∑ pq ∈ s_m, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ) *
        ((∏ j : Fin m, (1 + |E_vec j|) ^ (regTubeM E m + 1)) * (∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ A)) *
        ((∏ j : Fin m, (1 + ‖y j‖) ^ regTubeQ E m) * (∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹ ^ K)) := by ring
  rw [hrearr, hE_cancel]
  have hnn1 : 0 ≤ (C_d * C_f * C_T * ε⁻¹ ^ regTubeN E m * ∑ pq ∈ s_m, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ) *
      ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
      (Finset.prod_nonneg fun _ _ => by positivity)
  exact (mul_le_mul_of_nonneg_left hy_cancel hnn1).trans_eq (by dsimp only [C_m]; ring)

private lemma integrable_dom4D (m : ℕ) :
    Integrable (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      (∏ j : Fin m, (1 + |p.1 j|)⁻¹ ^ 2) * (∏ j : Fin m, ∏ a : Fin 3, (1 + (p.2 j a) ^ 2)⁻¹))
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))) := by
  have hE : Integrable (fun E_vec : Fin m → ℝ => ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2) volume :=
    Integrable.fintype_prod fun _ : Fin m => integrable_inv_one_add_abs_sq
  have hy1 : Integrable (fun v : Fin 3 → ℝ => ∏ a : Fin 3, (1 + (v a) ^ 2)⁻¹) volume :=
    Integrable.fintype_prod fun _ : Fin 3 => by
      simpa [one_pow] using integrable_inv_sq_add_sq zero_lt_one
  have hy : Integrable (fun y : Fin m → Fin 3 → ℝ => ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹) volume :=
    Integrable.fintype_prod fun _ : Fin m => hy1
  exact Integrable.mul_prod
    (f := fun E_vec : Fin m → ℝ => ∏ j : Fin m, (1 + |E_vec j|)⁻¹ ^ 2)
    (g := fun y : Fin m → Fin 3 → ℝ => ∏ j : Fin m, ∏ a : Fin 3, (1 + (y j a) ^ 2)⁻¹) hE hy

private lemma integrable_regMomDist4D_integrand (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ψ : SchwartzConfig m) :
    Integrable (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
      regDensity4D E m ε hε p.1 p.2 *
        spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) p.1 p.2)
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))) := by
  obtain ⟨C_m, s_m, -, hbd⟩ := regMomDist4D_integrand_bound E m
  let M : ℝ := C_m * ε⁻¹ ^ regTubeN E m * ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ
  have hdom := (integrable_dom4D m).const_mul M
  have hmeas_ft : AEStronglyMeasurable
      (fun p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ) =>
        spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) p.1 p.2)
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))) := by
    unfold spatialInvFT4D
    refine aestronglyMeasurable_const.mul ?_
    have hcont_int : Continuous (fun q : ((Fin m → ℝ) × (Fin m → Fin 3 → ℝ)) × (Fin m → Fin 3 → ℝ) =>
        timeDiffOp4D m (regTubeP E m) ψ (joinTimeSpace4D m q.1.1 q.2) *
          Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((q.2 j a * q.1.2 j a : ℝ) : ℂ))) := by
      refine ((timeDiffOp4D m (regTubeP E m) ψ).continuous.comp
        ((splitTimeSpace4D m).symm.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).mul ?_
      fun_prop
    exact hcont_int.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  exact hdom.mono' ((continuous_regDensity4D E m hε hε1).aestronglyMeasurable.mul hmeas_ft)
    (ae_of_all _ fun p => hbd hε hε1 ψ p.1 p.2)

/-- Raw linear functional underlying `regMomDist4D`. -/
def regMomDist4D_fun (E : OS1975SchwingerSystem4D) (m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (ψ : SchwartzConfig m) : ℂ :=
  ∫ p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
    regDensity4D E m ε hε p.1 p.2 *
      spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) p.1 p.2
    ∂((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ)))

/-- **Uniform-Order Seminorm Bound for `regMomDist4D_fun`:**
the seminorm index set `s_m` and prefactor `C_m` are completely independent of `ε ∈ (0, 1]`. -/
theorem norm_regMomDist4D_fun_le (E : OS1975SchwingerSystem4D) (m : ℕ) :
    ∃ (C_m : ℝ) (s_m : Finset (ℕ × ℕ)), 0 ≤ C_m ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (ψ : SchwartzConfig m),
        ‖regMomDist4D_fun E m hε ψ‖ ≤
          C_m * ε⁻¹ ^ regTubeN E m * ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ := by
  obtain ⟨C₀, s_m, hC0_nn, hbd⟩ := regMomDist4D_integrand_bound E m
  let μ := (volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))
  let I_tot : ℝ := ∫ p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
    (∏ j : Fin m, (1 + |p.1 j|)⁻¹ ^ 2) * (∏ j : Fin m, ∏ a : Fin 3, (1 + (p.2 j a) ^ 2)⁻¹) ∂μ
  have hI_nn : 0 ≤ I_tot := integral_nonneg fun _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  refine ⟨C₀ * I_tot, s_m, mul_nonneg hC0_nn hI_nn, fun {ε} hε hε1 ψ => ?_⟩
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  let M : ℝ := C₀ * ε⁻¹ ^ regTubeN E m * ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ
  refine (MeasureTheory.integral_mono (integrable_regMomDist4D_integrand E m hε hε1 ψ).norm
    ((integrable_dom4D m).const_mul M) fun p => hbd hε hε1 ψ p.1 p.2).trans_eq ?_
  rw [MeasureTheory.integral_const_mul]; dsimp only [M, I_tot, μ]; ring

/-- **Regularized Momentum-Space Tempered Distribution `regMomDist4D E m ε hε hε1`.** -/
def regMomDist4D (E : OS1975SchwingerSystem4D) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    SchwartzConfig m →L[ℂ] ℂ :=
  let L : SchwartzConfig m →ₗ[ℂ] ℂ :=
    { toFun := regMomDist4D_fun E m hε
      map_add' := fun ψ₁ ψ₂ => by
        unfold regMomDist4D_fun
        rw [← MeasureTheory.integral_add (integrable_regMomDist4D_integrand E m hε hε1 ψ₁)
          (integrable_regMomDist4D_integrand E m hε hε1 ψ₂)]
        refine integral_congr_ae (ae_of_all _ fun ⟨E_vec, y⟩ => ?_)
        dsimp only
        have hft_add : spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) (ψ₁ + ψ₂)) E_vec y =
            spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ₁) E_vec y +
            spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ₂) E_vec y := by
          unfold spatialInvFT4D
          rw [map_add, ← mul_add, ← MeasureTheory.integral_add
            (integrable_spatialInvFT4D_integrand (timeDiffOp4D m (regTubeP E m) ψ₁) E_vec y)
            (integrable_spatialInvFT4D_integrand (timeDiffOp4D m (regTubeP E m) ψ₂) E_vec y)]
          congr 1; exact integral_congr_ae (ae_of_all _ fun p_sp => by
            change ((timeDiffOp4D m (regTubeP E m) ψ₁) _ + (timeDiffOp4D m (regTubeP E m) ψ₂) _) * _ = _; ring)
        rw [hft_add, mul_add]
      map_smul' := fun c ψ => by
        unfold regMomDist4D_fun
        simp only [RingHom.id_apply, smul_eq_mul, ← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun ⟨E_vec, y⟩ => ?_)
        dsimp only
        have hft_smul : spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) (c • ψ)) E_vec y =
            c * spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) E_vec y := by
          unfold spatialInvFT4D
          rw [map_smul, ← mul_assoc, mul_comm c, mul_assoc]
          congr 1
          rw [← MeasureTheory.integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun p_sp => by
            change (c * (timeDiffOp4D m (regTubeP E m) ψ) (joinTimeSpace4D m E_vec p_sp)) * _ = _; ring)
        rw [hft_smul]; ring }
  { toLinearMap := L
    cont := by
      obtain ⟨C_m, s_m, hCm_nn, hbd⟩ := norm_regMomDist4D_fun_le E m
      refine WithSeminorms.continuous_of_isBounded
        (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ) (norm_withSeminorms ℂ ℂ) L fun _ => ?_
      refine ⟨s_m, ⟨C_m * ε⁻¹ ^ regTubeN E m * (s_m.card : ℝ), by positivity⟩, fun ψ => ?_⟩
      change ‖regMomDist4D_fun E m hε ψ‖ ≤ _
      refine (hbd hε hε1 ψ).trans ?_
      have hsum_le : (∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ) ≤
          (s_m.card : ℝ) * (s_m.sup fun kl => SchwartzMap.seminorm ℂ kl.1 kl.2) ψ := by
        calc ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ
            ≤ ∑ _kl ∈ s_m, (s_m.sup fun pq => SchwartzMap.seminorm ℂ pq.1 pq.2) ψ :=
              Finset.sum_le_sum fun kl hkl =>
                Seminorm.le_def.mp (Finset.le_sup (f := fun pq : ℕ × ℕ => SchwartzMap.seminorm ℂ pq.1 pq.2) hkl) ψ
          _ = (s_m.card : ℝ) * (s_m.sup fun pq => SchwartzMap.seminorm ℂ pq.1 pq.2) ψ := by
              rw [Finset.sum_const, nsmul_eq_mul]
      calc C_m * ε⁻¹ ^ regTubeN E m * ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ
          ≤ C_m * ε⁻¹ ^ regTubeN E m * ((s_m.card : ℝ) * (s_m.sup fun pq => SchwartzMap.seminorm ℂ pq.1 pq.2) ψ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (C_m * ε⁻¹ ^ regTubeN E m * (s_m.card : ℝ)) * (s_m.sup fun pq => SchwartzMap.seminorm ℂ pq.1 pq.2) ψ := by ring }

lemma regMomDist4D_apply (E : OS1975SchwingerSystem4D) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ψ : SchwartzConfig m) :
    regMomDist4D E m hε hε1 ψ =
      ∫ p : (Fin m → ℝ) × (Fin m → Fin 3 → ℝ),
        regDensity4D E m ε hε p.1 p.2 *
          spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) p.1 p.2
        ∂((volume : Measure (Fin m → ℝ)).prod (volume : Measure (Fin m → Fin 3 → ℝ))) := rfl

/-- **Uniform-Order Seminorm Bound for `regMomDist4D`:** `s_m` and `C_m` are `ε`-independent. -/
theorem regMomDist4D_seminorm_bound (E : OS1975SchwingerSystem4D) (m : ℕ) :
    ∃ (C_m : ℝ) (s_m : Finset (ℕ × ℕ)), 0 ≤ C_m ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ψ : SchwartzConfig m),
        ‖regMomDist4D E m hε hε1 ψ‖ ≤
          C_m * ε⁻¹ ^ regTubeN E m * ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ :=
  norm_regMomDist4D_fun_le E m

/-- **Exact Half-Space Support:** `regMomDist4D E m hε hε1 ψ = 0` whenever `tsupport ψ` is disjoint
from `HalfSpaceConfig m = {p | ∀ j, 0 ≤ p j 0}`. -/
theorem regMomDist4D_eq_zero_of_disjoint_halfSpace (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {ψ : SchwartzConfig m}
    (hdisj : Disjoint (tsupport (ψ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m)) :
    regMomDist4D E m hε hε1 ψ = 0 := by
  rw [regMomDist4D_apply]
  have hU_open : IsOpen (tsupport (ψ : (Fin m → Momentum) → ℂ))ᶜ :=
    (isClosed_tsupport (ψ : (Fin m → Momentum) → ℂ)).isOpen_compl
  have hU_zero : ∀ p ∈ (tsupport (ψ : (Fin m → Momentum) → ℂ))ᶜ, ψ p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport hp
  have hTD_zero := timeDiffOp4D_eq_zero_on_open (regTubeP E m) hU_open hU_zero
  refine integral_eq_zero_of_ae (ae_of_all _ fun ⟨E_vec, y⟩ => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hnn : ∀ j : Fin m, 0 ≤ E_vec j
  · have hft0 : spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) E_vec y = 0 := by
      unfold spatialInvFT4D
      have hzero_int : (∫ p_sp : Fin m → Fin 3 → ℝ,
          timeDiffOp4D m (regTubeP E m) ψ (joinTimeSpace4D m E_vec p_sp) *
            Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) = 0 :=
        integral_eq_zero_of_ae (ae_of_all _ fun p_sp => by
          dsimp only [Pi.zero_apply]
          have hmem : joinTimeSpace4D m E_vec p_sp ∈ (tsupport (ψ : (Fin m → Momentum) → ℂ))ᶜ :=
            Set.disjoint_right.mp hdisj hnn
          rw [hTD_zero _ hmem, zero_mul])
      rw [hzero_int, mul_zero]
    rw [hft0, mul_zero]
  · push Not at hnn
    rcases hnn with ⟨j₀, hj₀⟩
    rw [regDensity4D_eq_zero_of_neg E m hε hε1 hj₀ y, zero_mul]

/-- **Exact Laplace–Fourier Evaluation of `regMomDist4D`:**
for any `ψ : SchwartzConfig m` that agrees with `(spatialFT4DCLE m g)(p_sp) * exp (-∑ w_j p_j⁰)`
on an open neighborhood `U` of `HalfSpaceConfig m`, `regMomDist4D E m hε hε1 ψ` equals
`∫ y, g y * regTube4D E m ε hε w y`. -/
theorem regMomDist4D_eval_of_eqOn_halfSpace (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {w : Fin m → ℂ} (hw : w ∈ RightPolytube (Fin m))
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ)
    {ψ : SchwartzConfig m} {U : Set (Fin m → Momentum)} (hU_open : IsOpen U)
    (hU_sub : HalfSpaceConfig m ⊆ U)
    (hψ : ∀ p ∈ U, ψ p = spatialFT4DCLE m g (fun j a => p j a.succ) *
      Complex.exp (-∑ j : Fin m, w j * (p j 0 : ℂ))) :
    regMomDist4D E m hε hε1 ψ =
      ∫ y : Fin m → Fin 3 → ℝ, g y * regTube4D E m ε hε w y := by
  have hTD := timeDiffOp4D_eval_exp_on_open (regTubeP E m) hU_open w (spatialFT4DCLE m g) hψ
  rw [regMomDist4D_apply, MeasureTheory.integral_prod_symm _ (integrable_regMomDist4D_integrand E m hε hε1 ψ)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [regTube4D_eq_laplace_regDensity4D E m hε hε1 hw y, ← mul_assoc, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun E_vec => ?_)
  dsimp only
  by_cases hnn : ∀ j : Fin m, 0 ≤ E_vec j
  · have hft_eq : spatialInvFT4D m (timeDiffOp4D m (regTubeP E m) ψ) E_vec y =
        (∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) *
          Complex.exp (-∑ j : Fin m, w j * (E_vec j : ℂ)) * g y := by
      unfold spatialInvFT4D
      have hint : (∫ p_sp : Fin m → Fin 3 → ℝ,
          timeDiffOp4D m (regTubeP E m) ψ (joinTimeSpace4D m E_vec p_sp) *
            Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) =
          ((∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) *
            Complex.exp (-∑ j : Fin m, w j * (E_vec j : ℂ))) *
          ∫ p_sp : Fin m → Fin 3 → ℝ,
            spatialFT4DCLE m g p_sp *
              Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)) := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun p_sp => ?_)
        dsimp only
        have hmem : joinTimeSpace4D m E_vec p_sp ∈ U := hU_sub hnn
        rw [hTD _ hmem]
        change ((∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) *
            (spatialFT4DCLE m g p_sp * Complex.exp (-∑ j : Fin m, w j * (E_vec j : ℂ)))) * _ = _
        ring
      rw [hint]
      calc (((2 * Real.pi : ℝ) ^ (3 * m))⁻¹ : ℂ) *
            (((∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) *
                Complex.exp (-∑ j : Fin m, w j * (E_vec j : ℂ))) *
              ∫ p_sp : Fin m → Fin 3 → ℝ,
                spatialFT4DCLE m g p_sp *
                  Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ)))
          = ((∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) *
              Complex.exp (-∑ j : Fin m, w j * (E_vec j : ℂ))) *
            ((((2 * Real.pi : ℝ) ^ (3 * m))⁻¹ : ℂ) *
              ∫ p_sp : Fin m → Fin 3 → ℝ,
                spatialFT4DCLE m g p_sp *
                  Complex.exp (I * ∑ j : Fin m, ∑ a : Fin 3, ((p_sp j a * y j a : ℝ) : ℂ))) := by ring
        _ = (∏ j : Fin m, (1 + w j) ^ (regTubeP E m + 2)) *
              Complex.exp (-∑ j : Fin m, w j * (E_vec j : ℂ)) * g y := by
            rw [spatialFT4DCLE_inversion g y]
    rw [hft_eq]; ring
  · push Not at hnn
    rcases hnn with ⟨j₀, hj₀⟩
    rw [regDensity4D_eq_zero_of_neg E m hε hε1 hj₀ y, zero_mul, zero_mul, mul_zero]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
