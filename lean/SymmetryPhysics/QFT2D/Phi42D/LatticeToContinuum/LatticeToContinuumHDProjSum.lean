/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDCrossSq

/-!
# Projected-Field Covariance Quartic and Wick-Shift Sum Convergence

Proves `tendsto_latSum_projCov_pow4` and `tendsto_latSum_wickShift_projCov_sq` by finite-mode
expansion using `tendsto_latModeCov`, `tendsto_latSum_continuous`, and `tendsto_latSum_wickShift_mul`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Convergence of `δ_r⁴ ∑_{z, w ∈ Λ_r} (latProjCov ... z w)⁴`. -/
theorem tendsto_latSum_projCov_pow4 {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (K : ℕ) {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          (latProjCov (δ r) m θ a L K z w) ^ 4)
      atTop (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirCov (L * m) K uv.1 uv.2) ^ 4)) := by
  have hLm : 0 < L * m := mul_pos hL hm
  let P : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := posBox2D K ×ˢ posBox2D K
  let I : Finset (Fin 4 → (ℤ × ℤ) × (ℤ × ℤ)) := Fintype.piFinset (fun _ : Fin 4 => P)
  have hrew : ∀ r, (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
      ∑ w ∈ latticeSites (δ r) (dirSquare θ a L), (latProjCov (δ r) m θ a L K z w) ^ 4 =
      ∑ p ∈ I, (∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
        ((δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
        ((δ r) ^ 2 * ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) := fun r => by
    have hpow : ∀ z w : ℤ × ℤ, (latProjCov (δ r) m θ a L K z w) ^ 4 =
        ∑ p ∈ I, (∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
          (∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
          (∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) := fun z w => by
      unfold latProjCov; rw [← Finset.sum_product', Finset.sum_pow']
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.prod_mul_distrib]; ring
    simp_rw [hpow]
    have hsw1 : ∀ z : ℤ × ℤ, ∑ w ∈ latticeSites (δ r) (dirSquare θ a L), ∑ p ∈ I,
        (∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
          (∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
          (∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) =
        ∑ p ∈ I, ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
        (∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
          (∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
          (∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) :=
      fun z => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
            (∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
            (∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
            (∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w)))
        = (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
            ((∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
              (∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))) *
            (∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
              ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) := by
          congr 1; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = (δ r) ^ 4 * ((∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
            (∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
              ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))) *
            (∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
              ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ = _ := by ring
  simp_rw [hrew]
  have hterm : ∀ p ∈ I, Tendsto (fun r =>
      (∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
        ((δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
        ((δ r) ^ 2 * ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))))
      atTop (nhds ((∏ i : Fin 4, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0) *
        (L ^ 2 * ∫ u in unitSquare, ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u) *
        (L ^ 2 * ∫ v in unitSquare, ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v))) := fun p hp => by
    have hpm : ∀ i : Fin 4, (p i).1 ∈ posBox2D K ∧ (p i).2 ∈ posBox2D K := fun i => by
      have hi := (Fintype.mem_piFinset.mp hp) i; exact Finset.mem_product.mp hi
    have hM : Tendsto (fun r => ∏ i : Fin 4, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) atTop
        (nhds (∏ i : Fin 4, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0)) :=
      tendsto_finsetProd _ fun i _ =>
        (tendsto_latModeCov hm θ a hL (hpm i).1 (hpm i).2 hδ_pos hδ0).const_mul 4
    have hS1 : Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))
        atTop (nhds (L ^ 2 * ∫ u in unitSquare, ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u)) := by
      have hcont : Continuous (fun x : ℝ × ℝ =>
          ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L x)) :=
        continuous_finsetProd _ fun i _ => (continuous_sin2D _).comp (continuous_dirSquareToUnit θ a L)
      have h := tendsto_latSum_continuous θ (dirSquareCorner θ a L) hL hcont hδ_pos hδ0
      rw [← dirSquare_eq_rotSquare θ a L] at h
      have hlim : ∫ x in dirSquare θ a L, ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L x) =
          L ^ 2 * ∫ u in unitSquare, ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u := by
        rw [integral_dirSquare_eq_unitSquare θ a hL]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun u => by simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne'])
      rwa [hlim] at h
    have hS2 : Tendsto (fun r => (δ r) ^ 2 * ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
        ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w)))
        atTop (nhds (L ^ 2 * ∫ v in unitSquare, ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v)) := by
      have hcont : Continuous (fun x : ℝ × ℝ =>
          ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L x)) :=
        continuous_finsetProd _ fun i _ => (continuous_sin2D _).comp (continuous_dirSquareToUnit θ a L)
      have h := tendsto_latSum_continuous θ (dirSquareCorner θ a L) hL hcont hδ_pos hδ0
      rw [← dirSquare_eq_rotSquare θ a L] at h
      have hlim : ∫ x in dirSquare θ a L, ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L x) =
          L ^ 2 * ∫ v in unitSquare, ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v := by
        rw [integral_dirSquare_eq_unitSquare θ a hL]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun v => by simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne'])
      rwa [hlim] at h
    exact (hM.mul hS1).mul hS2
  have hsum := tendsto_finsetSum I hterm
  -- Identify the finite sum with `L ^ 4 * ∬_{U²} (dirCov (L * m) K u v)^4`:
  have hid : ∑ p ∈ I,
      (∏ i : Fin 4, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0) *
        (L ^ 2 * ∫ u in unitSquare, ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u) *
        (L ^ 2 * ∫ v in unitSquare, ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v) =
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, (dirCov (L * m) K uv.1 uv.2) ^ 4 := by
    have hcoeff : ∀ k l : ℤ × ℤ, k ∈ posBox2D K → l ∈ posBox2D K →
        4 * (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0) =
          if k = l then (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ else 0 := fun k l hk _ => by
      split_ifs with hkl
      · simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk
        have heig : gffEig (2 * (L * m)) k = 4 * dirEig (L * m) (k.1.toNat, k.2.toNat) := by
          unfold gffEig dirEig neuEig
          have h1 : ((k.1.toNat : ℕ) : ℝ) = (k.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          have h2 : ((k.2.toNat : ℕ) : ℝ) = (k.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [h1, h2]; ring
        rw [heig, mul_inv]; field_simp [(dirEig_pos hLm _).ne']
      · ring
    have hcov : ∀ u v : ℝ × ℝ, dirCov (L * m) K u v =
        ∑ kl ∈ P, (4 * if kl.1 = kl.2 then (gffEig (2 * (L * m)) kl.1)⁻¹ else 0) *
          (sin2D (kl.1.1.toNat, kl.1.2.toNat) u * sin2D (kl.2.1.toNat, kl.2.2.toNat) v) := fun u v => by
      rw [dirCov_eq_posBox2D_sin2D, Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_eq_single k (fun l hl hlk => by rw [if_neg (Ne.symm hlk)]; ring) (fun h => absurd hk h),
        hcoeff k k hk hk, if_pos rfl]
    have hpow_u : ∀ uv : (ℝ × ℝ) × (ℝ × ℝ), (dirCov (L * m) K uv.1 uv.2) ^ 4 =
        ∑ p ∈ I, (∏ i : Fin 4, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0) *
          ((∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) uv.1) *
           (∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) uv.2)) := fun uv => by
      rw [hcov uv.1 uv.2, Finset.sum_pow']
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.prod_mul_distrib]
    have hint_p : ∀ p ∈ I, Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        (∏ i : Fin 4, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0) *
          ((∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) uv.1) *
           (∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) uv.2)))
        (volume.restrict (unitSquare ×ˢ unitSquare)) := fun p _ =>
      (continuous_const.mul ((continuous_finsetProd _ fun i _ => (continuous_sin2D _).comp continuous_fst).mul
        (continuous_finsetProd _ fun i _ => (continuous_sin2D _).comp continuous_snd))).continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
    simp_rw [hpow_u]
    rw [integral_finsetSum I hint_p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul]
    conv_rhs =>
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul (f := fun u => ∏ i : Fin 4, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u)
          (g := fun v => ∏ i : Fin 4, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v)]
    ring
  rwa [hid] at hsum

/-- Convergence of `δ_r⁴ ∑_{z, w ∈ Λ_r} w_r(z) w_r(w) (latProjCov ... z w)²`. -/
theorem tendsto_latSum_wickShift_projCov_sq {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (K : ℕ) {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z *
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w *
          (latProjCov (δ r) m θ a L K z w) ^ 2)
      atTop (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirCov (L * m) K uv.1 uv.2) ^ 2 *
          (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2))) := by
  have hLm : 0 < L * m := mul_pos hL hm
  let P : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := posBox2D K ×ˢ posBox2D K
  let I : Finset (Fin 2 → (ℤ × ℤ) × (ℤ × ℤ)) := Fintype.piFinset (fun _ : Fin 2 => P)
  have hrew : ∀ r, (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
      ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
        latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z *
        latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w *
        (latProjCov (δ r) m θ a L K z w) ^ 2 =
      ∑ p ∈ I, (∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
        ((δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z) *
        ((δ r) ^ 2 * ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w) := fun r => by
    have hpow : ∀ z w : ℤ × ℤ,
        latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z *
        latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w *
        (latProjCov (δ r) m θ a L K z w) ^ 2 =
        ∑ p ∈ I, (∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
          ((∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z) *
          ((∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w) := fun z w => by
      unfold latProjCov; rw [← Finset.sum_product', Finset.sum_pow', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.prod_mul_distrib]; ring
    simp_rw [hpow]
    have hsw1 : ∀ z : ℤ × ℤ, ∑ w ∈ latticeSites (δ r) (dirSquare θ a L), ∑ p ∈ I,
        (∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
          ((∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z) *
          ((∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w) =
        ∑ p ∈ I, ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
        (∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
          ((∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z) *
          ((∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w) :=
      fun z => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    calc (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
            (∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
              ((∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
                latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z) *
              ((∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
                latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w)
        = (δ r) ^ 4 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
            ((∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
              ((∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
                latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z)) *
            (∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
              (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
                latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w) := by
          congr 1; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ = (δ r) ^ 4 * ((∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
            (∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
              (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
                latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z)) *
            (∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
              (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
                latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ = _ := by ring
  simp_rw [hrew]
  have hterm : ∀ p ∈ I, Tendsto (fun r =>
      (∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) *
        ((δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z) *
        ((δ r) ^ 2 * ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
          (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
            latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w))
      atTop (nhds ((∏ i : Fin 2, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0) *
        (L ^ 2 * ∫ u in unitSquare, (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u) * dirWickShiftUnit (L * m) u) *
        (L ^ 2 * ∫ v in unitSquare, (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v) * dirWickShiftUnit (L * m) v))) := fun p hp => by
    have hpm : ∀ i : Fin 2, (p i).1 ∈ posBox2D K ∧ (p i).2 ∈ posBox2D K := fun i => by
      have hi : p i ∈ posBox2D K ×ˢ posBox2D K := (Fintype.mem_piFinset.mp hp) i
      exact ⟨(Finset.mem_product.mp hi).1, (Finset.mem_product.mp hi).2⟩
    have hM : Tendsto (fun r => ∏ i : Fin 2, 4 * latModeCov (δ r) m θ a L (p i).1 (p i).2) atTop
        (nhds (∏ i : Fin 2, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0)) :=
      tendsto_finsetProd _ fun i _ =>
        (tendsto_latModeCov hm θ a hL (hpm i).1 (hpm i).2 hδ_pos hδ0).const_mul 4
    have hS1 := tendsto_latSum_wickShift_mul hm θ a hL
      (continuous_finsetProd Finset.univ fun i _ => (continuous_sin2D ((p i).1.1.toNat, (p i).1.2.toNat)).comp (continuous_dirSquareToUnit θ a L))
      hδ_pos hδ0
    have hS2 := tendsto_latSum_wickShift_mul hm θ a hL
      (continuous_finsetProd Finset.univ fun i _ => (continuous_sin2D ((p i).2.1.toNat, (p i).2.2.toNat)).comp (continuous_dirSquareToUnit θ a L))
      hδ_pos hδ0
    have hS1' : Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z)
        atTop (nhds (L ^ 2 * ∫ u in unitSquare, (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u) * dirWickShiftUnit (L * m) u)) := by
      have hlim : ∫ u in unitSquare, dirWickShiftUnit (L * m) u *
            (∏ i : Fin 2, (sin2D ((p i).1.1.toNat, (p i).1.2.toNat) ∘ dirSquareToUnit θ a L) (unitToDirSquare θ a L u)) =
          ∫ u in unitSquare, (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u) * dirWickShiftUnit (L * m) u :=
        integral_congr_ae (Eventually.of_forall fun u => by
          dsimp only [Function.comp_apply]; simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']; ring)
      rw [hlim] at hS1
      exact hS1.congr fun r => by
        congr 1; exact Finset.sum_congr rfl fun z _ => by dsimp only [Function.comp_apply]; ring
    have hS2' : Tendsto (fun r => (δ r) ^ 2 * ∑ w ∈ latticeSites (δ r) (dirSquare θ a L),
        (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) w))) *
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) w)
        atTop (nhds (L ^ 2 * ∫ v in unitSquare, (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v) * dirWickShiftUnit (L * m) v)) := by
      have hlim : ∫ v in unitSquare, dirWickShiftUnit (L * m) v *
            (∏ i : Fin 2, (sin2D ((p i).2.1.toNat, (p i).2.2.toNat) ∘ dirSquareToUnit θ a L) (unitToDirSquare θ a L v)) =
          ∫ v in unitSquare, (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v) * dirWickShiftUnit (L * m) v :=
        integral_congr_ae (Eventually.of_forall fun v => by
          dsimp only [Function.comp_apply]; simp_rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']; ring)
      rw [hlim] at hS2
      exact hS2.congr fun r => by
        congr 1; exact Finset.sum_congr rfl fun w _ => by dsimp only [Function.comp_apply]; ring
    exact (hM.mul hS1').mul hS2'
  have hsum := tendsto_finsetSum I hterm
  have hid : ∑ p ∈ I,
      (∏ i : Fin 2, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0) *
        (L ^ 2 * ∫ u in unitSquare, (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u) * dirWickShiftUnit (L * m) u) *
        (L ^ 2 * ∫ v in unitSquare, (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v) * dirWickShiftUnit (L * m) v) =
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        (dirCov (L * m) K uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2) := by
    have hcoeff : ∀ k l : ℤ × ℤ, k ∈ posBox2D K → l ∈ posBox2D K →
        4 * (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0) =
          if k = l then (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ else 0 := fun k l hk _ => by
      split_ifs with hkl
      · simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk
        have heig : gffEig (2 * (L * m)) k = 4 * dirEig (L * m) (k.1.toNat, k.2.toNat) := by
          unfold gffEig dirEig neuEig
          have h1 : ((k.1.toNat : ℕ) : ℝ) = (k.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          have h2 : ((k.2.toNat : ℕ) : ℝ) = (k.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [h1, h2]; ring
        rw [heig, mul_inv]; field_simp [(dirEig_pos hLm _).ne']
      · ring
    have hcov : ∀ u v : ℝ × ℝ, dirCov (L * m) K u v =
        ∑ kl ∈ P, (4 * if kl.1 = kl.2 then (gffEig (2 * (L * m)) kl.1)⁻¹ else 0) *
          (sin2D (kl.1.1.toNat, kl.1.2.toNat) u * sin2D (kl.2.1.toNat, kl.2.2.toNat) v) := fun u v => by
      rw [dirCov_eq_posBox2D_sin2D, Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_eq_single k (fun l hl hlk => by rw [if_neg (Ne.symm hlk)]; ring) (fun h => absurd hk h),
        hcoeff k k hk hk, if_pos rfl]
    have hpow_u : ∀ uv : (ℝ × ℝ) × (ℝ × ℝ),
        (dirCov (L * m) K uv.1 uv.2) ^ 2 * (dirWickShiftUnit (L * m) uv.1 * dirWickShiftUnit (L * m) uv.2) =
        ∑ p ∈ I, (∏ i : Fin 2, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0) *
          (((∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) uv.1) * dirWickShiftUnit (L * m) uv.1) *
           ((∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) uv.2) * dirWickShiftUnit (L * m) uv.2)) := fun uv => by
      rw [hcov uv.1 uv.2, Finset.sum_pow', Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [Finset.prod_mul_distrib]; ring
    have hwi : IntegrableOn (dirWickShiftUnit (L * m)) unitSquare volume :=
      (dirWickShiftUnit_integrableOn_sq hLm).2.1
    have hint_p : ∀ p ∈ I, IntegrableOn (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        (∏ i : Fin 2, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0) *
          (((∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) uv.1) * dirWickShiftUnit (L * m) uv.1) *
           ((∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) uv.2) * dirWickShiftUnit (L * m) uv.2)))
        (unitSquare ×ˢ unitSquare) volume := fun p _ => by
      have hi1 : Integrable (fun u => (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u) * dirWickShiftUnit (L * m) u)
          (volume.restrict unitSquare) :=
        (hwi.abs.const_mul 4).mono' ((continuous_finsetProd _ fun i _ => continuous_sin2D _).measurable.aestronglyMeasurable.mul hwi.1)
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul]
            have h4 : |∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u| ≤ 4 := by
              rw [Fin.prod_univ_two, abs_mul]
              exact (mul_le_mul (abs_sin2D_le _ _) (abs_sin2D_le _ _) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
            exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
      have hi2 : Integrable (fun v => (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v) * dirWickShiftUnit (L * m) v)
          (volume.restrict unitSquare) :=
        (hwi.abs.const_mul 4).mono' ((continuous_finsetProd _ fun i _ => continuous_sin2D _).measurable.aestronglyMeasurable.mul hwi.1)
          (Eventually.of_forall fun v => by
            rw [Real.norm_eq_abs, abs_mul]
            have h4 : |∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v| ≤ 4 := by
              rw [Fin.prod_univ_two, abs_mul]
              exact (mul_le_mul (abs_sin2D_le _ _) (abs_sin2D_le _ _) (abs_nonneg _) zero_le_two).trans_eq (by norm_num)
            exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
      have h12 := (hi1.mul_prod hi2).const_mul (∏ i : Fin 2, 4 * if (p i).1 = (p i).2 then (gffEig (2 * (L * m)) (p i).1)⁻¹ else 0)
      unfold IntegrableOn; rwa [Measure.volume_eq_prod, ← Measure.prod_restrict]
    simp_rw [hpow_u]
    rw [integral_finsetSum I hint_p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul]
    conv_rhs =>
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul
          (f := fun u => (∏ i : Fin 2, sin2D ((p i).1.1.toNat, (p i).1.2.toNat) u) * dirWickShiftUnit (L * m) u)
          (g := fun v => (∏ i : Fin 2, sin2D ((p i).2.1.toNat, (p i).2.2.toNat) v) * dirWickShiftUnit (L * m) v)]
    ring
  rwa [hid] at hsum

end

end SymmetryPhysics.QFT2D.Phi42D
