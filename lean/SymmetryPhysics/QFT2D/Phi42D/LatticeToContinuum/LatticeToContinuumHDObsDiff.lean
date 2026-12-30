/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDObsMom
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDDirL2

/-!
# Observable `L²` Approximation and Uniform `L⁴` Moment Bounds

Combines the Gaussian product moment bounds (`LatticeToContinuumHDObsMom`) with Green-function
convergence (`tendsto_latSum_green_mul`, `tendsto_latModeCov`, `tendsto_dirCov_L2`) to prove:

1. `tendsto_latObs_diff_var`: convergence of the lattice, projected, and difference variances of
   every smeared field `φ_r(g)`.
2. `eventually_latDir_obs_bounds_and_diff`: uniform-in-`(r, K)` `L⁴` moment bounds for `X_r` and
   `X_{r, K}` and `L²` approximation `∫ (X_r - X_{r, K})² ∂μ_{D, r} ≤ ε` for all large `K, r`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- `dirGreenKernelUnit m` belongs to `L²([0, 1]² × [0, 1]²)`. -/
theorem memLp_dirGreenKernelUnit_two {m : ℝ} (hm : 0 < m) :
    MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m uv.1 uv.2) 2
      (volume.restrict (unitSquare ×ˢ unitSquare)) := by
  have h0 : IntegrableOn (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      (dirCov m 0 z.1 z.2 - dirGreenKernelUnit m z.1 z.2) ^ 2) (unitSquare ×ˢ unitSquare) volume :=
    (tendsto_dirCov_L2 hm).1 0
  have hc0 : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m 0 z.1 z.2) := by
    have hr : (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m 0 z.1 z.2) =
        fun z => ∑ k ∈ posBox2D 0, (dirEig m (k.1.toNat, k.2.toNat))⁻¹ *
          (sin2D (k.1.toNat, k.2.toNat) z.1 * sin2D (k.1.toNat, k.2.toNat) z.2) :=
      funext fun z => dirCov_eq_posBox2D_sin2D _ _ _ _
    rw [hr]; exact continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (((continuous_sin2D _).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd))
  have hm0 : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m 0 z.1 z.2) 2
      (volume.restrict (unitSquare ×ˢ unitSquare)) :=
    (memLp_two_iff_integrable_sq hc0.aestronglyMeasurable).mpr
      ((hc0.pow 2).continuousOn.integrableOn_compact
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
  have hmeasG : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit m z.1 z.2) :=
    measurable_dirGreenKernelUnit m
  have hmd : MemLp (fun z : (ℝ × ℝ) × (ℝ × ℝ) => dirCov m 0 z.1 z.2 - dirGreenKernelUnit m z.1 z.2) 2
      (volume.restrict (unitSquare ×ˢ unitSquare)) :=
    (memLp_two_iff_integrable_sq (hc0.measurable.sub hmeasG).aestronglyMeasurable).mpr h0
  exact (hm0.sub hmd).ae_eq (Eventually.of_forall fun _ => by dsimp only [Pi.sub_apply]; ring)

def latObsVec (L_T : ℝ) (N : ℕ) (Ω : Finset (Fin N × Fin N)) (g : TestFnR2) : ↥Ω → ℝ :=
  fun i => (latSpacing L_T N) ^ 2 * g.toFun (latticeScale (latSpacing L_T N) (finToInt2D i.1))

/-- Mode-projected smeared-field coefficient vector `v_{r, K}` on `Ω_r` matching
`L² * dirWick (L * m) K 1 (dirPullback θ a L g) (extendPosBox K (latModeProj ... φ))`. -/
def latObsProjVec (L_T : ℝ) (N : ℕ) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ)
    (Ω : Finset (Fin N × Fin N)) (g : TestFnR2) : ↥Ω → ℝ :=
  fun i => ∑ k : ↥(posBox2D K),
    (2 * L ^ 2 * ∫ u in unitSquare, sin2D (k.1.1.toNat, k.1.2.toNat) u * dirPullback θ a L g u) *
      latModeMat L_T N θ a L K Ω k i

theorem latObsProjVec_dot_eq (L_T m : ℝ) (N : ℕ) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (K : ℕ)
    (Ω : Finset (Fin N × Fin N)) (g : TestFnR2) (φ : ↥Ω → ℝ) :
    ∑ i : ↥Ω, latObsProjVec L_T N θ a L K Ω g i * φ i =
      L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L g)
        (extendPosBox K (latModeProj L_T N θ a L K Ω φ)) := by
  unfold dirWick phiDir linMode
  simp_rw [wickPoly_one]
  have h1 : ∀ u : ℝ × ℝ,
      (∑ k ∈ posBox2D K, 2 * sin2D (k.1.toNat, k.2.toNat) u *
          extendPosBox K (latModeProj L_T N θ a L K Ω φ) k) * dirPullback θ a L g u =
      ∑ k : ↥(posBox2D K), latModeProj L_T N θ a L K Ω φ k *
        (2 * (sin2D (k.1.1.toNat, k.1.2.toNat) u * dirPullback θ a L g u)) := fun u => by
    rw [Finset.univ_eq_attach, Finset.sum_mul]
    rw [← Finset.sum_attach (posBox2D K) (fun k =>
      2 * sin2D (k.1.toNat, k.2.toNat) u *
        extendPosBox K (latModeProj L_T N θ a L K Ω φ) k * dirPullback θ a L g u)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [extendPosBox, dif_pos k.2]; ring
  simp_rw [h1]
  have hint_k : ∀ k : ↥(posBox2D K), Integrable (fun x : ℝ × ℝ =>
      latModeProj L_T N θ a L K Ω φ k * (2 * (sin2D (k.1.1.toNat, k.1.2.toNat) x * dirPullback θ a L g x)))
      (volume.restrict unitSquare) := fun k => by
    have hc : Continuous (fun x : ℝ × ℝ => 2 * (sin2D (k.1.1.toNat, k.1.2.toNat) x * dirPullback θ a L g x)) :=
      continuous_const.mul ((continuous_sin2D _).mul (continuous_dirPullback θ a L g))
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).const_mul _
  rw [integral_finsetSum Finset.univ fun k _ => hint_k k]
  simp_rw [integral_const_mul, Finset.mul_sum]
  unfold latObsProjVec latModeProj
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Convergence of the single-observable `L²` difference variance `Var(Y_r - Y_{r, K})`. -/
theorem tendsto_latObs_diff_var {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    (K : ℕ) (g : TestFnR2) :
    let Ωq := fun r => latQuarterSites L_T (N r) (dirSquare θ a L)
    let C := fun r => latDirCovMat L_T m (N r) (le_trans (by norm_num) (hN4 r)) (Ωq r)
    let u := fun r => latObsVec L_T (N r) (Ωq r) g
    let v := fun r => latObsProjVec L_T (N r) θ a L K (Ωq r) g
    Tendsto (fun r => u r ⬝ᵥ (C r *ᵥ u r)) atTop
      (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2)) ∧
    Tendsto (fun r => v r ⬝ᵥ (C r *ᵥ v r)) atTop
      (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2)) ∧
    Tendsto (fun r => (u r - v r) ⬝ᵥ (C r *ᵥ (u r - v r))) atTop
      (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 *
          (dirGreenKernelUnit (L * m) uv.1 uv.2 - dirCov (L * m) K uv.1 uv.2))) := by
  intro Ωq C u v
  have hLm : 0 < L * m := mul_pos hL hm
  have hΩb : Bornology.IsBounded (dirSquare θ a L) :=
    ((Metric.isBounded_Ioo (0 : ℝ) (L_T / 2)).prod (Metric.isBounded_Ioo (0 : ℝ) (L_T / 2))).subset hΩsub
  have hN1 : ∀ r, 1 ≤ N r := fun r => le_trans (by norm_num) (hN4 r)
  have hδp : ∀ r, 0 < latSpacing L_T (N r) := fun r => latSpacing_pos hLT (hN1 r)
  let c : ↥(posBox2D K) → ℝ := fun k =>
    2 * L ^ 2 * ∫ x in unitSquare, sin2D (k.1.1.toNat, k.1.2.toNat) x * dirPullback θ a L g x
  -- 1. `u_r ⬝ᵥ C_r *ᵥ u_r → L^4 ∬ g g G_unit`:
  have h_uu : Tendsto (fun r => u r ⬝ᵥ (C r *ᵥ u r)) atTop
      (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2)) := by
    have h1 := tendsto_latSum_green_mul hm θ a hL g.continuous g.continuous hδp hδ0
    refine h1.congr fun r => ?_
    let e := latQuarterSitesEquiv hLT (hN4 r) (hNeven r) hΩb hΩsub
    dsimp only [u, C, latObsVec, dotProduct, Matrix.mulVec]
    calc (latSpacing L_T (N r)) ^ 4 * ∑ z ∈ latticeSites (latSpacing L_T (N r)) (dirSquare θ a L),
            ∑ w ∈ latticeSites (latSpacing L_T (N r)) (dirSquare θ a L),
              g.toFun (latticeScale (latSpacing L_T (N r)) z) *
              g.toFun (latticeScale (latSpacing L_T (N r)) w) *
              latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z w
        = (latSpacing L_T (N r)) ^ 4 * ∑ i : ↥(Ωq r), ∑ j : ↥(Ωq r),
            g.toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) *
            g.toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D j.1)) *
            latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1) := by
          congr 1
          calc ∑ z ∈ latticeSites (latSpacing L_T (N r)) (dirSquare θ a L),
                ∑ w ∈ latticeSites (latSpacing L_T (N r)) (dirSquare θ a L),
                  g.toFun (latticeScale (latSpacing L_T (N r)) z) *
                  g.toFun (latticeScale (latSpacing L_T (N r)) w) *
                  latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z w
              = ∑ z : ↥(latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)),
                  ∑ w : ↥(latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)),
                    g.toFun (latticeScale (latSpacing L_T (N r)) z.1) *
                    g.toFun (latticeScale (latSpacing L_T (N r)) w.1) *
                    latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z.1 w.1 := by
                simp_rw [Finset.univ_eq_attach]
                rw [← Finset.sum_attach (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) (fun z =>
                  ∑ w ∈ latticeSites (latSpacing L_T (N r)) (dirSquare θ a L),
                    g.toFun (latticeScale (latSpacing L_T (N r)) z) *
                    g.toFun (latticeScale (latSpacing L_T (N r)) w) *
                    latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z w)]
                exact Finset.sum_congr rfl fun z _ =>
                  (Finset.sum_attach (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) (fun w =>
                    g.toFun (latticeScale (latSpacing L_T (N r)) z.1) *
                    g.toFun (latticeScale (latSpacing L_T (N r)) w) *
                    latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z.1 w)).symm
            _ = _ := (Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl).symm
      _ = ∑ i : ↥(Ωq r), (latSpacing L_T (N r)) ^ 2 * g.toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) *
            ∑ j : ↥(Ωq r), (latDirCovMat L_T m (N r) (hN1 r) (Ωq r) i j *
              ((latSpacing L_T (N r)) ^ 2 * g.toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D j.1)))) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [latDirCovMat_eq_latticeDirichletGreen hLT hm (hN4 r) (hNeven r) hΩb hΩsub i j]; ring
  -- 2. `v_r ⬝ᵥ C_r *ᵥ v_r → L^4 ∬ g g dirCov K`:
  have hcov_id : ∀ k : ↥(posBox2D K),
      (c k) ^ 2 * (gffEig (2 * (L * m)) k.1)⁻¹ =
        L ^ 4 * ((dirEig (L * m) (k.1.1.toNat, k.1.2.toNat))⁻¹ *
          (∫ x in unitSquare, sin2D (k.1.1.toNat, k.1.2.toNat) x * dirPullback θ a L g x) ^ 2) := fun k => by
    have hk := k.2; simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk
    have heig : gffEig (2 * (L * m)) k.1 = 4 * dirEig (L * m) (k.1.1.toNat, k.1.2.toNat) := by
      unfold gffEig dirEig neuEig
      have h1 : ((k.1.1.toNat : ℕ) : ℝ) = (k.1.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have h2 : ((k.1.2.toNat : ℕ) : ℝ) = (k.1.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [h1, h2]; ring
    dsimp only [c]; rw [heig, mul_inv]; field_simp [(dirEig_pos hLm _).ne']; ring
  have hdirCov_int : L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2 =
      ∑ k : ↥(posBox2D K), (c k) ^ 2 * (gffEig (2 * (L * m)) k.1)⁻¹ := by
    have hrew : ∀ uv : (ℝ × ℝ) × (ℝ × ℝ),
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2 =
        ∑ k : ↥(posBox2D K), (dirEig (L * m) (k.1.1.toNat, k.1.2.toNat))⁻¹ *
          ((sin2D (k.1.1.toNat, k.1.2.toNat) uv.1 * dirPullback θ a L g uv.1) *
           (sin2D (k.1.1.toNat, k.1.2.toNat) uv.2 * dirPullback θ a L g uv.2)) := fun uv => by
      rw [dirCov_eq_posBox2D_sin2D, Finset.mul_sum, Finset.univ_eq_attach,
        ← Finset.sum_attach (posBox2D K) (fun k => dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 *
          ((dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ *
            (sin2D (k.1.toNat, k.2.toNat) uv.1 * sin2D (k.1.toNat, k.2.toNat) uv.2)))]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hrew]
    have hint_k : ∀ k : ↥(posBox2D K), Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        (dirEig (L * m) (k.1.1.toNat, k.1.2.toNat))⁻¹ *
          ((sin2D (k.1.1.toNat, k.1.2.toNat) uv.1 * dirPullback θ a L g uv.1) *
           (sin2D (k.1.1.toNat, k.1.2.toNat) uv.2 * dirPullback θ a L g uv.2)))
        (volume.restrict (unitSquare ×ˢ unitSquare)) := fun k => by
      have hc : Continuous (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
          (dirEig (L * m) (k.1.1.toNat, k.1.2.toNat))⁻¹ *
            ((sin2D (k.1.1.toNat, k.1.2.toNat) uv.1 * dirPullback θ a L g uv.1) *
             (sin2D (k.1.1.toNat, k.1.2.toNat) uv.2 * dirPullback θ a L g uv.2))) :=
        continuous_const.mul ((((continuous_sin2D _).comp continuous_fst).mul ((continuous_dirPullback θ a L g).comp continuous_fst)).mul
          (((continuous_sin2D _).comp continuous_snd).mul ((continuous_dirPullback θ a L g).comp continuous_snd)))
      exact hc.continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
    rw [integral_finsetSum Finset.univ fun k _ => hint_k k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hcov_id k]
    change L ^ 4 * (_ * ∫ uv, _ ∂(volume.restrict (unitSquare ×ˢ unitSquare))) = _
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_prod_mul (f := fun x => sin2D (k.1.1.toNat, k.1.2.toNat) x * dirPullback θ a L g x)
        (g := fun y => sin2D (k.1.1.toNat, k.1.2.toNat) y * dirPullback θ a L g y), sq]
  have h_vv : Tendsto (fun r => v r ⬝ᵥ (C r *ᵥ v r)) atTop
      (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2)) := by
    have hrew : ∀ r, v r ⬝ᵥ (C r *ᵥ v r) =
        ∑ k : ↥(posBox2D K), ∑ l : ↥(posBox2D K), c k * c l * latModeCov (latSpacing L_T (N r)) m θ a L k.1 l.1 := fun r => by
      have hv_eq : v r = (latModeMat L_T (N r) θ a L K (Ωq r))ᵀ *ᵥ c := funext fun i => by
        dsimp only [v, latObsProjVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hv_eq, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [latModeMat_cov_eq hLT hm a (hN4 r) (hNeven r) K hΩsub k l]; ring
    simp_rw [hrew, hdirCov_int]
    have hlim := tendsto_finsetSum Finset.univ fun k : ↥(posBox2D K) => fun _ =>
      tendsto_finsetSum Finset.univ fun l : ↥(posBox2D K) => fun _ =>
        (tendsto_latModeCov hm θ a hL k.2 l.2 hδp hδ0).const_mul (c k * c l)
    have hsum_eq : ∑ k : ↥(posBox2D K), ∑ l : ↥(posBox2D K),
        c k * c l * (if k.1 = l.1 then (gffEig (2 * (L * m)) k.1)⁻¹ else 0) =
        ∑ k : ↥(posBox2D K), (c k) ^ 2 * (gffEig (2 * (L * m)) k.1)⁻¹ :=
      Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_eq_single k (fun l _ hlk => by rw [if_neg (fun h => hlk (Subtype.ext h.symm))]; ring)
          (fun h => absurd (Finset.mem_univ k) h), if_pos rfl]; ring
    rwa [hsum_eq] at hlim
  -- 3. Cross term `u_r ⬝ᵥ C_r *ᵥ v_r → L^4 ∬ g g dirCov K`:
  have h_uv : Tendsto (fun r => u r ⬝ᵥ (C r *ᵥ v r)) atTop
      (nhds (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2)) := by
    have hrew : ∀ r, u r ⬝ᵥ (C r *ᵥ v r) =
        ∑ k : ↥(posBox2D K), c k * (2 * L ^ 2)⁻¹ *
          ((latSpacing L_T (N r)) ^ 4 * ∑ z ∈ latticeSites (latSpacing L_T (N r)) (dirSquare θ a L),
            ∑ w ∈ latticeSites (latSpacing L_T (N r)) (dirSquare θ a L),
              g.toFun (latticeScale (latSpacing L_T (N r)) z) *
              sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T (N r)) w)) *
              latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z w) := fun r => by
      let e := latQuarterSitesEquiv hLT (hN4 r) (hNeven r) hΩb hΩsub
      dsimp only [u, v, C, latObsVec, latObsProjVec, latModeMat, dotProduct, Matrix.mulVec, Matrix.of_apply]
      have h1 : ∑ i : ↥(Ωq r),
          (latSpacing L_T (N r)) ^ 2 * g.toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) *
            ∑ j : ↥(Ωq r), latDirCovMat L_T m (N r) (hN1 r) (Ωq r) i j *
              ∑ k : ↥(posBox2D K), c k * ((2 * L ^ 2)⁻¹ * (latSpacing L_T (N r)) ^ 2 *
                sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T (N r)) (finToInt2D j.1)))) =
          ∑ k : ↥(posBox2D K), c k * (2 * L ^ 2)⁻¹ * ((latSpacing L_T (N r)) ^ 4 *
            ∑ i : ↥(Ωq r), ∑ j : ↥(Ωq r),
              g.toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) *
              sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T (N r)) (finToInt2D j.1))) *
              latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)) := by
        simp_rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [latDirCovMat_eq_latticeDirichletGreen hLT hm (hN4 r) (hNeven r) hΩb hΩsub i j]; ring
      rw [h1]; refine Finset.sum_congr rfl fun k _ => ?_; congr 2
      calc ∑ i : ↥(Ωq r), ∑ j : ↥(Ωq r),
            g.toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) *
            sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T (N r)) (finToInt2D j.1))) *
            latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) (finToInt2D i.1) (finToInt2D j.1)
          = ∑ z : ↥(latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)),
              ∑ w : ↥(latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)),
                g.toFun (latticeScale (latSpacing L_T (N r)) z.1) *
                sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T (N r)) w.1)) *
                latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z.1 w.1 :=
            Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => rfl
        _ = _ := by
            simp_rw [Finset.univ_eq_attach]
            rw [Finset.sum_attach (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) (fun z =>
              ∑ w ∈ (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)).attach,
                g.toFun (latticeScale (latSpacing L_T (N r)) z) *
                sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T (N r)) w.1)) *
                latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z w.1)]
            exact Finset.sum_congr rfl fun z _ =>
              Finset.sum_attach (latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)) (fun w =>
                g.toFun (latticeScale (latSpacing L_T (N r)) z) *
                sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (latSpacing L_T (N r)) w)) *
                latticeDirichletGreenRegion (latSpacing L_T (N r)) m (dirSquare θ a L) z w)
    simp_rw [hrew, hdirCov_int]
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    have hcont_sk : Continuous (fun y => sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L y)) :=
      (continuous_sin2D _).comp (continuous_dirSquareToUnit θ a L)
    have h1 := (tendsto_latSum_green_mul hm θ a hL g.continuous hcont_sk hδp hδ0).const_mul (c k * (2 * L ^ 2)⁻¹)
    have heq : c k * (2 * L ^ 2)⁻¹ * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
          g.toFun (unitToDirSquare θ a L uv.1) *
          sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (unitToDirSquare θ a L uv.2)) *
          dirGreenKernelUnit (L * m) uv.1 uv.2) =
        (c k) ^ 2 * (gffEig (2 * (L * m)) k.1)⁻¹ := by
      have hsimp : ∫ uv in unitSquare ×ˢ unitSquare,
            g.toFun (unitToDirSquare θ a L uv.1) *
            sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (unitToDirSquare θ a L uv.2)) *
            dirGreenKernelUnit (L * m) uv.1 uv.2 =
          (dirEig (L * m) (k.1.1.toNat, k.1.2.toNat))⁻¹ *
            ∫ x in unitSquare, sin2D (k.1.1.toNat, k.1.2.toNat) x * dirPullback θ a L g x := by
        have hae : ∀ uv : (ℝ × ℝ) × (ℝ × ℝ),
            g.toFun (unitToDirSquare θ a L uv.1) *
            sin2D (k.1.1.toNat, k.1.2.toNat) (dirSquareToUnit θ a L (unitToDirSquare θ a L uv.2)) *
            dirGreenKernelUnit (L * m) uv.1 uv.2 =
            dirPullback θ a L g uv.1 * (dirGreenKernelUnit (L * m) uv.1 uv.2 * sin2D (k.1.1.toNat, k.1.2.toNat) uv.2) := fun uv => by
          rw [dirSquareToUnit_unitToDirSquare θ a hL.ne']; unfold dirPullback; ring
        simp_rw [hae]
        have hint : Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
            dirPullback θ a L g uv.1 * (dirGreenKernelUnit (L * m) uv.1 uv.2 * sin2D (k.1.1.toNat, k.1.2.toNat) uv.2))
            ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) := by
          have hG2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirGreenKernelUnit (L * m) uv.1 uv.2) 2
              (volume.restrict (unitSquare ×ˢ unitSquare)) := memLp_dirGreenKernelUnit_two hLm
          have hB2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
              dirPullback θ a L g uv.1 * sin2D (k.1.1.toNat, k.1.2.toNat) uv.2) 2
              (volume.restrict (unitSquare ×ˢ unitSquare)) := by
            refine (memLp_two_iff_integrable_sq
              (((continuous_dirPullback θ a L g).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd)).aestronglyMeasurable).mpr ?_
            exact ((((continuous_dirPullback θ a L g).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd)).pow 2).continuousOn.integrableOn_compact
              ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
          have h : Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
              dirPullback θ a L g uv.1 * (dirGreenKernelUnit (L * m) uv.1 uv.2 * sin2D (k.1.1.toNat, k.1.2.toNat) uv.2))
              (volume.restrict (unitSquare ×ˢ unitSquare)) :=
            (hG2.integrable_mul hB2).congr (Eventually.of_forall fun uv => by dsimp only [Pi.mul_apply]; ring)
          rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
        change ∫ uv, _ ∂(volume.restrict (unitSquare ×ˢ unitSquare)) = _
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint]
        have hinner : ∀ x ∈ unitSquare,
            ∫ y in unitSquare, dirPullback θ a L g x * (dirGreenKernelUnit (L * m) x y * sin2D (k.1.1.toNat, k.1.2.toNat) y) =
            (dirEig (L * m) (k.1.1.toNat, k.1.2.toNat))⁻¹ * (sin2D (k.1.1.toNat, k.1.2.toNat) x * dirPullback θ a L g x) := fun x _ => by
          rw [integral_const_mul, integral_dirGreenKernelUnit_mul_sin2D hLm]; ring
        rw [setIntegral_congr_fun measurableSet_unitSquare hinner, integral_const_mul]
      rw [hsimp, hcov_id k]; dsimp only [c]; field_simp [hL.ne']
    rwa [heq] at h1
  refine ⟨h_uu, h_vv, ?_⟩
  have hquad : ∀ r, (u r - v r) ⬝ᵥ (C r *ᵥ (u r - v r)) =
      u r ⬝ᵥ (C r *ᵥ u r) - 2 * (u r ⬝ᵥ (C r *ᵥ v r)) + v r ⬝ᵥ (C r *ᵥ v r) := fun r => by
    have hsym : (C r)ᵀ = C r := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (latDirCov_posSemidef hLT hm (hN1 r) (Ωq r)).isHermitian
    have hvu : v r ⬝ᵥ (C r *ᵥ u r) = u r ⬝ᵥ (C r *ᵥ v r) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hvu]; ring
  simp_rw [hquad]
  have hlim := (h_uu.sub (h_uv.const_mul 2)).add h_vv
  have hsub_int : (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2) -
      2 * (L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2) +
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2 =
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 *
          (dirGreenKernelUnit (L * m) uv.1 uv.2 - dirCov (L * m) K uv.1 uv.2) := by
    have hG2 := memLp_dirGreenKernelUnit_two hLm
    have hB2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2) 2
        (volume.restrict (unitSquare ×ˢ unitSquare)) :=
      (memLp_two_iff_integrable_sq
        (((continuous_dirPullback θ a L g).comp continuous_fst).mul ((continuous_dirPullback θ a L g).comp continuous_snd)).aestronglyMeasurable).mpr
        (((((continuous_dirPullback θ a L g).comp continuous_fst).mul ((continuous_dirPullback θ a L g).comp continuous_snd)).pow 2).continuousOn.integrableOn_compact
          ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
    have hC2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) 2
        (volume.restrict (unitSquare ×ˢ unitSquare)) := by
      have hc : Continuous (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) := by
        have hr : (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) =
            fun uv => ∑ k ∈ posBox2D K, (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ *
              (sin2D (k.1.toNat, k.2.toNat) uv.1 * sin2D (k.1.toNat, k.2.toNat) uv.2) :=
          funext fun uv => dirCov_eq_posBox2D_sin2D _ _ _ _
        rw [hr]; exact continuous_finsetSum _ fun _ _ =>
          continuous_const.mul (((continuous_sin2D _).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd))
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
        ((hc.pow 2).continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
    have hi1 : Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2)
        (volume.restrict (unitSquare ×ˢ unitSquare)) := hB2.integrable_mul hG2
    have hi2 : Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2)
        (volume.restrict (unitSquare ×ˢ unitSquare)) := hB2.integrable_mul hC2
    have hsub := integral_sub hi1 hi2
    have heq : (∫ uv in unitSquare ×ˢ unitSquare, dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2) -
        ∫ uv in unitSquare ×ˢ unitSquare, dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 * dirCov (L * m) K uv.1 uv.2 =
        ∫ uv in unitSquare ×ˢ unitSquare, dirPullback θ a L g uv.1 * dirPullback θ a L g uv.2 *
          (dirGreenKernelUnit (L * m) uv.1 uv.2 - dirCov (L * m) K uv.1 uv.2) := by
      rw [← hsub]; exact integral_congr_ae (Eventually.of_forall fun uv => by ring)
    rw [← heq]; ring
  rwa [hsub_int] at hlim

/-- Uniform `L⁴` observable bounds and `L²` mode-projection approximation for `n`-point products. -/
theorem eventually_latDir_obs_bounds_and_diff {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    {n : ℕ} (f : Fin n → TestFnR2) :
    let Ωq := fun r => latQuarterSites L_T (N r) (dirSquare θ a L)
    let μD := fun r => latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) (Ωq r)
    let X := fun r (φ : ↥(Ωq r) → ℝ) =>
      ∏ j : Fin n, (latSpacing L_T (N r)) ^ 2 * ∑ i : ↥(Ωq r),
        (f j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D i.1)) * φ i
    let XK := fun (K r : ℕ) (φ : ↥(Ωq r) → ℝ) =>
      ∏ j : Fin n, L ^ 2 * dirWick (L * m) K 1 (dirPullback θ a L (f j))
        (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))
    (∃ M_obs : ℝ, 0 ≤ M_obs ∧
      (∀ᶠ r in atTop, ∫ φ, (X r φ) ^ 4 ∂μD r ≤ M_obs) ∧
      (∀ K : ℕ, ∀ᶠ r in atTop, ∫ φ, (XK K r φ) ^ 4 ∂μD r ≤ M_obs)) ∧
    (∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ r in atTop,
      ∫ φ, (X r φ - XK K r φ) ^ 2 ∂μD r ≤ ε) := by
  intro Ωq μD X XK
  have hLm : 0 < L * m := mul_pos hL hm
  have hN1 : ∀ r, 1 ≤ N r := fun r => le_trans (by norm_num) (hN4 r)
  let C := fun r => latDirCovMat L_T m (N r) (hN1 r) (Ωq r)
  let u := fun r (j : Fin n) => latObsVec L_T (N r) (Ωq r) (f j)
  let v := fun K r (j : Fin n) => latObsProjVec L_T (N r) θ a L K (Ωq r) (f j)
  have hX_eq : ∀ r φ, X r φ = ∏ j : Fin n, ∑ i : ↥(Ωq r), u r j i * φ i := fun r φ =>
    Finset.prod_congr rfl fun j _ => by dsimp only [u, latObsVec]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hXK_eq : ∀ K r φ, XK K r φ = ∏ j : Fin n, ∑ i : ↥(Ωq r), v K r j i * φ i := fun K r φ =>
    Finset.prod_congr rfl fun j _ => (latObsProjVec_dot_eq L_T m (N r) θ a L K (Ωq r) (f j) φ).symm
  -- Continuum limiting variance and uniform-in-`K` upper bound `V`:
  let vLim : Fin n → ℝ := fun j => L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
    dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2
  let vLimK : ℕ → Fin n → ℝ := fun K j => L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
    dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 * dirCov (L * m) K uv.1 uv.2
  have hvLimK_tendsto : ∀ j : Fin n, Tendsto (fun K => vLimK K j) atTop (nhds (vLim j)) := fun j => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hL2 := (tendsto_dirCov_L2 hLm).2
    have hB2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2) 2
        (volume.restrict (unitSquare ×ˢ unitSquare)) :=
      (memLp_two_iff_integrable_sq
        (((continuous_dirPullback θ a L (f j)).comp continuous_fst).mul ((continuous_dirPullback θ a L (f j)).comp continuous_snd)).aestronglyMeasurable).mpr
        (((((continuous_dirPullback θ a L (f j)).comp continuous_fst).mul ((continuous_dirPullback θ a L (f j)).comp continuous_snd)).pow 2).continuousOn.integrableOn_compact
          ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
    set Bnorm : ℝ := Real.sqrt (∫ uv in unitSquare ×ˢ unitSquare,
      (dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2) ^ 2)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_)
      (by simpa using ((Real.continuous_sqrt.continuousAt.tendsto.comp hL2).const_mul Bnorm).const_mul (L ^ 4))
    have hG2 := memLp_dirGreenKernelUnit_two hLm
    have hC2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) 2
        (volume.restrict (unitSquare ×ˢ unitSquare)) := by
      have hc : Continuous (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) := by
        have hr : (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) =
            fun uv => ∑ k ∈ posBox2D K, (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ *
              (sin2D (k.1.toNat, k.2.toNat) uv.1 * sin2D (k.1.toNat, k.2.toNat) uv.2) :=
          funext fun uv => dirCov_eq_posBox2D_sin2D _ _ _ _
        rw [hr]; exact continuous_finsetSum _ fun _ _ =>
          continuous_const.mul (((continuous_sin2D _).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd))
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
        ((hc.pow 2).continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
    have hiC : Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 * dirCov (L * m) K uv.1 uv.2)
        (volume.restrict (unitSquare ×ˢ unitSquare)) := hB2.integrable_mul hC2
    have hiG : Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2)
        (volume.restrict (unitSquare ×ˢ unitSquare)) := hB2.integrable_mul hG2
    dsimp only [vLimK, vLim]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 4),
      ← integral_sub hiC hiG]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub_eq : (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
        dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 * dirCov (L * m) K uv.1 uv.2 -
        dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2) =
        fun uv => (dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2) *
          (dirCov (L * m) K uv.1 uv.2 - dirGreenKernelUnit (L * m) uv.1 uv.2) := funext fun _ => by ring
    rw [hsub_eq]
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hB2 (hC2.sub hG2)
    exact hcs.trans_eq (by congr 2)
  -- Uniform upper bound `V ≥ 1` on `vLim j` and `vLimK K j`:
  have hv_bdd : ∃ V : ℝ, 1 ≤ V ∧ (∀ j : Fin n, vLim j < V) ∧ (∀ K (j : Fin n), vLimK K j < V) := by
    have h1 : ∀ j : Fin n, ∃ M : ℝ, ∀ K, vLimK K j ≤ M := fun j => by
      obtain ⟨M, hM⟩ := (hvLimK_tendsto j).bddAbove_range
      exact ⟨M, fun K => hM ⟨K, rfl⟩⟩
    choose Mj hMj using h1
    set V : ℝ := 1 + ∑ j : Fin n, (max (vLim j) 0 + max (Mj j) 0) + 1
    refine ⟨V, by
      have : 0 ≤ ∑ j : Fin n, (max (vLim j) 0 + max (Mj j) 0) := Finset.sum_nonneg fun _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
      dsimp only [V]; linarith, fun j => ?_, fun K j => ?_⟩
    · have hle : max (vLim j) 0 + max (Mj j) 0 ≤ ∑ l : Fin n, (max (vLim l) 0 + max (Mj l) 0) :=
        Finset.single_le_sum (f := fun l => max (vLim l) 0 + max (Mj l) 0) (fun _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ j)
      have := le_max_left (vLim j) 0; have := le_max_right (Mj j) 0; dsimp only [V]; linarith
    · have hle : max (vLim j) 0 + max (Mj j) 0 ≤ ∑ l : Fin n, (max (vLim l) 0 + max (Mj l) 0) :=
        Finset.single_le_sum (f := fun l => max (vLim l) 0 + max (Mj l) 0) (fun _ _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) (Finset.mem_univ j)
      have := hMj j K; have := le_max_left (Mj j) 0; have := le_max_right (vLim j) 0; dsimp only [V]; linarith
  obtain ⟨V, hV1, hvLim_lt, hvLimK_lt⟩ := hv_bdd
  have hev_u : ∀ᶠ r in atTop, ∀ j : Fin n, u r j ⬝ᵥ (C r *ᵥ u r j) ≤ V := by
    have hfin : ∀ j : Fin n, ∀ᶠ r in atTop, u r j ⬝ᵥ (C r *ᵥ u r j) ≤ V := fun j =>
      ((tendsto_latObs_diff_var hLT hm a hL hΩsub hN4 hNeven hδ0 0 (f j)).1.eventually
        (gt_mem_nhds (hvLim_lt j))).mono fun _ h => h.le
    exact (Filter.eventually_all.mpr hfin)
  have hev_v : ∀ K : ℕ, ∀ᶠ r in atTop, ∀ j : Fin n, v K r j ⬝ᵥ (C r *ᵥ v K r j) ≤ V := fun K => by
    have hfin : ∀ j : Fin n, ∀ᶠ r in atTop, v K r j ⬝ᵥ (C r *ᵥ v K r j) ≤ V := fun j =>
      ((tendsto_latObs_diff_var hLT hm a hL hΩsub hN4 hNeven hδ0 K (f j)).2.1.eventually
        (gt_mem_nhds (hvLimK_lt K j))).mono fun _ h => h.le
    exact (Filter.eventually_all.mpr hfin)
  set M_obs : ℝ := (n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1
  refine ⟨⟨M_obs, by positivity, ?_, ?_⟩, ?_⟩
  · filter_upwards [hev_u] with r hr
    simp_rw [hX_eq]; exact (latDir_prod_linear_pow_four_le hLT hm (hN1 r) (Ωq r) (u r) hr).2
  · intro K; filter_upwards [hev_v K] with r hr
    simp_rw [hXK_eq]; exact (latDir_prod_linear_pow_four_le hLT hm (hN1 r) (Ωq r) (v K r) hr).2
  · intro ε hε
    set C_tele : ℝ := (n : ℝ) ^ 2 * (5 * Real.sqrt M_obs) + 1
    have hC_pos : 0 < C_tele := by positivity
    set η : ℝ := ε / C_tele
    have hη_pos : 0 < η := div_pos hε hC_pos
    have hK_ev : ∀ j : Fin n, ∀ᶠ K in atTop, vLim j - vLimK K j < η := fun j => by
      have hsub : Tendsto (fun K => vLim j - vLimK K j) atTop (nhds 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := vLim j)).sub (hvLimK_tendsto j)
      exact hsub.eventually (gt_mem_nhds hη_pos)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hK_ev)
    refine ⟨K₀, fun K hK => ?_⟩
    have hev_d : ∀ᶠ r in atTop, ∀ j : Fin n, (u r j - v K r j) ⬝ᵥ (C r *ᵥ (u r j - v K r j)) ≤ η := by
      refine Filter.eventually_all.mpr fun j => ?_
      have h3 := (tendsto_latObs_diff_var hLT hm a hL hΩsub hN4 hNeven hδ0 K (f j)).2.2
      have hlt : L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
          dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 *
            (dirGreenKernelUnit (L * m) uv.1 uv.2 - dirCov (L * m) K uv.1 uv.2) < η := by
        have hsub : vLim j - vLimK K j = L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare,
            dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 *
              (dirGreenKernelUnit (L * m) uv.1 uv.2 - dirCov (L * m) K uv.1 uv.2) := by
          have hG2 := memLp_dirGreenKernelUnit_two hLm
          have hB2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2) 2
              (volume.restrict (unitSquare ×ˢ unitSquare)) :=
            (memLp_two_iff_integrable_sq
              (((continuous_dirPullback θ a L (f j)).comp continuous_fst).mul ((continuous_dirPullback θ a L (f j)).comp continuous_snd)).aestronglyMeasurable).mpr
              (((((continuous_dirPullback θ a L (f j)).comp continuous_fst).mul ((continuous_dirPullback θ a L (f j)).comp continuous_snd)).pow 2).continuousOn.integrableOn_compact
                ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
          have hC2 : MemLp (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) 2
              (volume.restrict (unitSquare ×ˢ unitSquare)) := by
            have hc : Continuous (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) := by
              have hr : (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => dirCov (L * m) K uv.1 uv.2) =
                  fun uv => ∑ k ∈ posBox2D K, (dirEig (L * m) (k.1.toNat, k.2.toNat))⁻¹ *
                    (sin2D (k.1.toNat, k.2.toNat) uv.1 * sin2D (k.1.toNat, k.2.toNat) uv.2) :=
                funext fun uv => dirCov_eq_posBox2D_sin2D _ _ _ _
              rw [hr]; exact continuous_finsetSum _ fun _ _ =>
                continuous_const.mul (((continuous_sin2D _).comp continuous_fst).mul ((continuous_sin2D _).comp continuous_snd))
            exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
              ((hc.pow 2).continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
          have hiG : Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
              dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 * dirGreenKernelUnit (L * m) uv.1 uv.2)
              (volume.restrict (unitSquare ×ˢ unitSquare)) := hB2.integrable_mul hG2
          have hiC : Integrable (fun uv : (ℝ × ℝ) × (ℝ × ℝ) =>
              dirPullback θ a L (f j) uv.1 * dirPullback θ a L (f j) uv.2 * dirCov (L * m) K uv.1 uv.2)
              (volume.restrict (unitSquare ×ˢ unitSquare)) := hB2.integrable_mul hC2
          dsimp only [vLim, vLimK]; rw [← mul_sub, ← integral_sub hiG hiC]
          congr 1; exact integral_congr_ae (Eventually.of_forall fun uv => by ring)
        rw [← hsub]; exact hK₀ K hK j
      exact (h3.eventually (gt_mem_nhds hlt)).mono fun _ h => h.le
    filter_upwards [hev_u, hev_v K, hev_d] with r hru hrv hrd
    simp_rw [hX_eq, hXK_eq]
    have hbd := latDir_prod_linear_sub_sq_le hLT hm (hN1 r) (Ωq r) (u r) (v K r) hη_pos.le hru hrv hrd
    refine hbd.trans ?_
    have hle : (n : ℝ) ^ 2 * (5 * η * Real.sqrt M_obs) ≤ C_tele * η := by
      dsimp only [C_tele]; nlinarith [hη_pos]
    exact hle.trans_eq (by dsimp only [η]; exact mul_div_cancel₀ ε hC_pos.ne')

end

end SymmetryPhysics.QFT2D.Phi42D
