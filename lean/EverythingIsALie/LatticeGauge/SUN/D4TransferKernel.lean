/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SU2.D4TransferKernel
import EverythingIsALie.CompactLie.Classical.SUNConjugacyAndDensity

/-!
# All-Rank 4D Finite-Volume `SU(N)` Wilson Lattice Transfer Kernel & `L²` Transfer Operator

Generalizes the 4D finite-volume `SU(2)` Wilson lattice transfer kernel and transfer operator
(`LatticeSU2D4TransferKernel`) to **every `CompactSU N`** (`N : ℕ`, in particular `N ≥ 2` and
`SU(3)` QCD) on the normalized bi-invariant Haar probability measure `suNHaarMeasure N`
(`CompactSUNConjugacyAndDensity`):

1. **All-`N` `CompactSU N` Trace, Euclidean Inner-Product Representation & Haar Positivity:**
   `suNReTr N U = (U.1.trace).re`, entry norm bound `‖U.1 i j‖ ≤ 1`, trace bound
   `|suNReTr N U| ≤ N`, exact inner-product identity
   `suNReTr N (U * V⁻¹) = ∑ i j, ((U.1 i j).re * (V.1 i j).re + (U.1 i j).im * (V.1 i j).im)`,
   inversion and left/right translation invariance of `suNHaarMeasure N`, `IsOpenPosMeasure`,
   and single-link crossing kernel positivity `suN_crossing_kernel_pos_def` for every `β ≥ 0`.
2. **3D Spatial Link Space & Product Haar Measure:** `SpatialConfigSUN3D N Lx Ly Lz`,
   `spatialHaarSUN3D N Lx Ly Lz` with `IsProbabilityMeasure` and `IsOpenPosMeasure`, and
   measure-preserving local 3D `SU(N)` gauge action `spatialGaugeActSUN3D`.
3. **Symmetric 4D `SU(N)` Wilson Transfer Kernel:** `spatialPlaqSUN3D`, `spatialActionSUN3D`,
   `temporalActionSUN3D`, `wilsonKernelSUN3D N β`, continuity, symmetry, local gauge invariance,
   explicit uniform bounds
   `0 < wilsonKernelSUNMin N β Lx Ly Lz ≤ wilsonKernelSUN3D N β U V ≤ wilsonKernelSUNMax N β Lx Ly Lz`,
   and exact **positive-semidefiniteness** `wilsonKernelSUN3D_pos_def` for every `N : ℕ` and `β ≥ 0`.
4. **Transfer Operator on `C` and `Lp ℝ 2`:** `transferOpSUN3D N β` and `transferOpL2_SUN3D N β`
   (self-adjoint, positive-semidefinite for `β ≥ 0`, bounded by `wilsonKernelSUNMax N β Lx Ly Lz`).

**Scope boundary:** Strictly finite 3D spatial lattices `(Lx, Ly, Lz)` for arbitrary `N : ℕ`.
The thermodynamic limit `L → ∞`, continuum scaling `β → ∞`, and 4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real InnerProductSpace ENNReal

noncomputable section

/-! ### 1. All-`N` `CompactSU N` Trace, Inner-Product Identity & Haar Positivity -/

/-- Real trace `Re Tr(U)` on `CompactSU N`. -/
def suNReTr (N : ℕ) (U : CompactSU N) : ℝ := (U.1.trace).re

/-- Matrix-entry projection `U ↦ U_{i,j}` on `CompactSU N` is continuous. -/
theorem continuous_suN_entry (N : ℕ) (i j : Fin N) :
    Continuous (fun U : CompactSU N => U.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- Real/imaginary coordinate map on `CompactSU N` indexed by `Fin N × Fin N × Bool`. -/
def suNEntryCoord (N : ℕ) (U : CompactSU N) (a : Fin N × Fin N × Bool) : ℝ :=
  if a.2.2 then (U.1 a.1 a.2.1).re else (U.1 a.1 a.2.1).im

theorem continuous_suNEntryCoord (N : ℕ) (a : Fin N × Fin N × Bool) :
    Continuous (fun U : CompactSU N => suNEntryCoord N U a) := by
  unfold suNEntryCoord
  split_ifs
  · exact Complex.continuous_re.comp (continuous_suN_entry N a.1 a.2.1)
  · exact Complex.continuous_im.comp (continuous_suN_entry N a.1 a.2.1)

theorem suNReTr_eq_sum_diag (N : ℕ) (U : CompactSU N) :
    suNReTr N U = ∑ i : Fin N, (U.1 i i).re := by
  simp [suNReTr, Matrix.trace, Matrix.diag]

theorem suNReTr_continuous (N : ℕ) : Continuous (suNReTr N) := by
  rw [show suNReTr N = fun U => ∑ i : Fin N, (U.1 i i).re from funext (suNReTr_eq_sum_diag N)]
  exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (continuous_suN_entry N i i)

theorem suNReTr_one (N : ℕ) : suNReTr N 1 = (N : ℝ) := by
  rw [suNReTr_eq_sum_diag]; simp

theorem suNReTr_inv (N : ℕ) (U : CompactSU N) : suNReTr N U⁻¹ = suNReTr N U := by
  rw [suNReTr_eq_sum_diag, suNReTr_eq_sum_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((star U.1) i i).re = (U.1 i i).re
  simp [Matrix.star_apply]

theorem suNReTr_conj (N : ℕ) (h U : CompactSU N) : suNReTr N (h * U * h⁻¹) = suNReTr N U := by
  unfold suNReTr
  change ((h.1 * U.1 * h⁻¹.1).trace).re = (U.1.trace).re
  rw [Matrix.trace_mul_cycle, show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.one_mul]

/-- Every matrix entry of `U ∈ CompactSU N` has norm at most `1`, since `∑_k ‖U_{i,k}‖² = 1`. -/
theorem norm_suN_entry_le_one (N : ℕ) (U : CompactSU N) (i j : Fin N) : ‖U.1 i j‖ ≤ 1 := by
  have hrow : ∑ k : Fin N, ‖U.1 i k‖ ^ 2 = 1 := by
    have hunit : (U.1 * star U.1) i i = 1 := by
      have h := congrFun (congrFun U.2.1.2 i) i
      simpa using h
    have hre := congrArg Complex.re hunit
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hle : ‖U.1 i j‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U.1 i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U.1 i j)]

theorem abs_suNEntryCoord_le_one (N : ℕ) (U : CompactSU N) (a : Fin N × Fin N × Bool) :
    |suNEntryCoord N U a| ≤ 1 := by
  unfold suNEntryCoord
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (norm_suN_entry_le_one N U a.1 a.2.1)
  · exact (Complex.abs_im_le_norm _).trans (norm_suN_entry_le_one N U a.1 a.2.1)

/-- Uniform trace bound `|Re Tr(U)| ≤ N` for every `U ∈ CompactSU N`. -/
theorem abs_suNReTr_le (N : ℕ) (U : CompactSU N) : |suNReTr N U| ≤ (N : ℝ) := by
  rw [suNReTr_eq_sum_diag]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin N, |(U.1 i i).re|
      ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ =>
          (Complex.abs_re_le_norm _).trans (norm_suN_entry_le_one N U i i)
    _ = (N : ℝ) := by simp

/-- Exact Euclidean inner-product representation of `Re Tr(U V⁻¹)` on `CompactSU N`:
`Re Tr(U V⁻¹) = ∑ i j, ((U_{ij}).re (V_{ij}).re + (U_{ij}).im (V_{ij}).im)`. -/
theorem suNReTr_mul_inv_eq_inner (N : ℕ) (U V : CompactSU N) :
    suNReTr N (U * V⁻¹) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((U.1 i j).re * (V.1 i j).re + (U.1 i j).im * (V.1 i j).im) := by
  rw [suNReTr_eq_sum_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((U.1 * star V.1) i i).re = _
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem suNReTr_mul_inv_eq_coord_sum (N : ℕ) (U V : CompactSU N) :
    suNReTr N (U * V⁻¹) =
      ∑ a : Fin N × Fin N × Bool, suNEntryCoord N U a * suNEntryCoord N V a := by
  rw [suNReTr_mul_inv_eq_inner, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => by simp [suNEntryCoord]

/-- Full topological support of `suNHaarMeasure N`. -/
theorem suNHaarMeasure_isOpenPosMeasure (N : ℕ) :
    Measure.IsOpenPosMeasure (suNHaarMeasure N) := inferInstance

/-- Inversion invariance of `suNHaarMeasure N` on `CompactSU N`. -/
theorem suNHaarMeasure_map_inv (N : ℕ) :
    Measure.map Inv.inv (suNHaarMeasure N) = suNHaarMeasure N := by
  let μ : Measure (CompactSU N) := Measure.map Inv.inv (suNHaarMeasure N)
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  have : Measure.IsMulLeftInvariant μ := ⟨fun V => by
    have hc : (fun g : CompactSU N => V * g) ∘ Inv.inv = Inv.inv ∘ (fun g => g * V⁻¹) :=
      funext fun g => by simp [mul_inv_rev]
    simp only [μ, Measure.map_map (continuous_const_mul V).measurable continuous_inv.measurable, hc]
    rw [← Measure.map_map continuous_inv.measurable (continuous_mul_const V⁻¹).measurable,
      (measurePreserving_mul_right (suNHaarMeasure N) V⁻¹).map_eq]⟩
  have : Measure.IsHaarMeasure μ :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ
      (by simp [Set.univ_nonempty]) (by simp) (by simp)
  exact suNHaarMeasure_unique N μ

theorem measurePreserving_inv_suN (N : ℕ) :
    MeasurePreserving (Inv.inv : CompactSU N → CompactSU N) (suNHaarMeasure N) (suNHaarMeasure N) :=
  ⟨continuous_inv.measurable, suNHaarMeasure_map_inv N⟩

theorem measurePreserving_left_right_mul_suN (N : ℕ) (a b : CompactSU N) :
    MeasurePreserving (fun u : CompactSU N => a * u * b) (suNHaarMeasure N) (suNHaarMeasure N) :=
  (measurePreserving_mul_right (suNHaarMeasure N) b).comp
    (measurePreserving_mul_left (suNHaarMeasure N) a)

/-- **Single-Link Crossing Kernel Positive-Semidefiniteness on `CompactSU N`** for every `N : ℕ`,
every `β ≥ 0`, and every continuous `f : CompactSU N → ℝ`. -/
theorem suN_crossing_kernel_pos_def (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {f : CompactSU N → ℝ} (hf : Continuous f) :
    0 ≤ ∫ U, ∫ V, f U * Real.exp (β * suNReTr N (U * V⁻¹)) * f V
      ∂(suNHaarMeasure N) ∂(suNHaarMeasure N) := by
  have heq : ∀ U V : CompactSU N,
      f U * Real.exp (β * suNReTr N (U * V⁻¹)) * f V =
        f U * f V * Real.exp (β * ∑ a : Fin N × Fin N × Bool,
          suNEntryCoord N U a * suNEntryCoord N V a) := fun U V => by
    rw [← suNReTr_mul_inv_eq_coord_sum]; ring
  rw [show (∫ U, ∫ V, f U * Real.exp (β * suNReTr N (U * V⁻¹)) * f V
        ∂(suNHaarMeasure N) ∂(suNHaarMeasure N)) =
      ∫ U, ∫ V, f U * f V * Real.exp (β * ∑ a : Fin N × Fin N × Bool,
        suNEntryCoord N U a * suNEntryCoord N V a)
        ∂(suNHaarMeasure N) ∂(suNHaarMeasure N) from
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      integral_congr_ae (Filter.Eventually.of_forall fun V => heq U V))]
  exact exp_inner_pos_def_integral hβ hf (continuous_suNEntryCoord N) (abs_suNEntryCoord_le_one N)

/-! ### 2. 3D Spatial Link Configurations & Full-Support Product Haar Measure -/

abbrev SpatialConfigSUN3D (N Lx Ly Lz : ℕ) := SpatialLink3D Lx Ly Lz → CompactSU N

/-- Normalized product Haar probability measure on 3D spatial `SU(N)` link configurations. -/
def spatialHaarSUN3D (N Lx Ly Lz : ℕ) : Measure (SpatialConfigSUN3D N Lx Ly Lz) :=
  Measure.pi (fun _ : SpatialLink3D Lx Ly Lz => suNHaarMeasure N)

instance instIsProbabilityMeasure_spatialHaarSUN3D (N Lx Ly Lz : ℕ) :
    IsProbabilityMeasure (spatialHaarSUN3D N Lx Ly Lz) := by unfold spatialHaarSUN3D; infer_instance

instance instIsOpenPosMeasure_spatialHaarSUN3D (N Lx Ly Lz : ℕ) :
    Measure.IsOpenPosMeasure (spatialHaarSUN3D N Lx Ly Lz) := by
  refine ⟨fun U hU ⟨x, hx⟩ => ?_⟩
  rw [isOpen_pi_iff] at hU; rcases hU x hx with ⟨I, t, ht, hsub⟩
  classical
  let s : SpatialLink3D Lx Ly Lz → Set (CompactSU N) := fun i => if i ∈ I then t i else Set.univ
  have hs_sub : Set.univ.pi s ⊆ U := fun y hy => hsub fun i hi => by
    have hmem : y i ∈ s i := hy i (Set.mem_univ i)
    dsimp only [s] at hmem; rwa [if_pos (Finset.mem_coe.mp hi)] at hmem
  have hs_pos : spatialHaarSUN3D N Lx Ly Lz (Set.univ.pi s) ≠ 0 := by
    rw [spatialHaarSUN3D, Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hi : i ∈ I
    · simpa [s, hi] using (ht i hi).1.measure_ne_zero (suNHaarMeasure N) ⟨x i, (ht i hi).2⟩
    · simp [s, hi]
  exact fun h0 => hs_pos (le_antisymm ((measure_mono hs_sub).trans h0.le) bot_le)

section SpatialWilsonSUN3D
variable {N Lx Ly Lz : ℕ}

/-- Local 3D `SU(N)` gauge action on spatial link configurations. -/
def spatialGaugeActSUN3D (N : ℕ) (g : Site3D Lx Ly Lz → CompactSU N)
    (U : SpatialConfigSUN3D N Lx Ly Lz) : SpatialConfigSUN3D N Lx Ly Lz :=
  fun e => g (linkSrc3D e) * U e * (g (linkDst3D e))⁻¹

theorem spatialGaugeActSUN3D_continuous (N : ℕ) (g : Site3D Lx Ly Lz → CompactSU N) :
    Continuous (spatialGaugeActSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N g) :=
  continuous_pi fun e => ((continuous_const_mul _).mul continuous_const).comp (continuous_apply e)

theorem measurePreserving_spatialGaugeActSUN3D (N : ℕ) (g : Site3D Lx Ly Lz → CompactSU N) :
    MeasurePreserving (spatialGaugeActSUN3D N g)
      (spatialHaarSUN3D N Lx Ly Lz) (spatialHaarSUN3D N Lx Ly Lz) := by
  have hm : Measurable (spatialGaugeActSUN3D N g) := (spatialGaugeActSUN3D_continuous N g).measurable
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show spatialGaugeActSUN3D N g ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e => (fun u => g (linkSrc3D e) * u * (g (linkDst3D e))⁻¹) ⁻¹' s e) from by
      ext U; simp [Set.mem_pi, spatialGaugeActSUN3D],
    spatialHaarSUN3D, Measure.pi_pi]
  exact Finset.prod_congr rfl fun e _ =>
    (measurePreserving_left_right_mul_suN N (g (linkSrc3D e)) (g (linkDst3D e))⁻¹).measure_preimage
      (hs e).nullMeasurableSet

/-! ### 3. 3D Spatial Plaquette Action, Temporal Coupling & 4D `SU(N)` Wilson Transfer Kernel -/

/-- Oriented 3D spatial `SU(N)` plaquette holonomy on `SpatialConfigSUN3D N Lx Ly Lz`. -/
def spatialPlaqSUN3D (N : ℕ) (U : SpatialConfigSUN3D N Lx Ly Lz) :
    SpatialPlaq3D Lx Ly Lz → CompactSU N
  | .xy (x, y, z) =>
      U (.x (x, y.castSucc, z)) * U (.y (x.succ, y, z)) *
      (U (.x (x, y.succ, z)))⁻¹ * (U (.y (x.castSucc, y, z)))⁻¹
  | .yz (x, y, z) =>
      U (.y (x, y, z.castSucc)) * U (.z (x, y.succ, z)) *
      (U (.y (x, y, z.succ)))⁻¹ * (U (.z (x, y.castSucc, z)))⁻¹
  | .zx (x, y, z) =>
      U (.z (x.castSucc, y, z)) * U (.x (x, y, z.succ)) *
      (U (.z (x.succ, y, z)))⁻¹ * (U (.x (x, y, z.castSucc)))⁻¹

theorem spatialPlaqSUN3D_continuous (N : ℕ) (p : SpatialPlaq3D Lx Ly Lz) :
    Continuous (fun U : SpatialConfigSUN3D N Lx Ly Lz => spatialPlaqSUN3D N U p) := by
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · exact (((continuous_apply (Link3D.x (x, y.castSucc, z))).mul (continuous_apply (Link3D.y (x.succ, y, z)))).mul
      (continuous_apply (Link3D.x (x, y.succ, z))).inv).mul (continuous_apply (Link3D.y (x.castSucc, y, z))).inv
  · exact (((continuous_apply (Link3D.y (x, y, z.castSucc))).mul (continuous_apply (Link3D.z (x, y.succ, z)))).mul
      (continuous_apply (Link3D.y (x, y, z.succ))).inv).mul (continuous_apply (Link3D.z (x, y.castSucc, z))).inv
  · exact (((continuous_apply (Link3D.z (x.castSucc, y, z))).mul (continuous_apply (Link3D.x (x, y, z.succ)))).mul
      (continuous_apply (Link3D.z (x.succ, y, z))).inv).mul (continuous_apply (Link3D.x (x, y, z.castSucc))).inv

theorem spatialPlaqSUN3D_gauge_covariant (N : ℕ) (g : Site3D Lx Ly Lz → CompactSU N)
    (U : SpatialConfigSUN3D N Lx Ly Lz) (p : SpatialPlaq3D Lx Ly Lz) :
    spatialPlaqSUN3D N (spatialGaugeActSUN3D N g U) p =
      g (plaqBase3D p) * spatialPlaqSUN3D N U p * (g (plaqBase3D p))⁻¹ := by
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;>
    simp only [spatialPlaqSUN3D, plaqBase3D, spatialGaugeActSUN3D, linkSrc3D, linkDst3D] <;> group

/-- Spatial plaquette Wilson action `∑_p Re Tr(U_p)` on a 3D time slice. -/
def spatialActionSUN3D (N : ℕ) (U : SpatialConfigSUN3D N Lx Ly Lz) : ℝ :=
  ∑ p : SpatialPlaq3D Lx Ly Lz, suNReTr N (spatialPlaqSUN3D N U p)

theorem spatialActionSUN3D_continuous (N : ℕ) :
    Continuous (spatialActionSUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N) :=
  continuous_finsetSum _ fun p _ => (suNReTr_continuous N).comp (spatialPlaqSUN3D_continuous N p)

theorem spatialActionSUN3D_gauge_invariant (N : ℕ) (g : Site3D Lx Ly Lz → CompactSU N)
    (U : SpatialConfigSUN3D N Lx Ly Lz) :
    spatialActionSUN3D N (spatialGaugeActSUN3D N g U) = spatialActionSUN3D N U :=
  Finset.sum_congr rfl fun p _ => by rw [spatialPlaqSUN3D_gauge_covariant, suNReTr_conj]

theorem abs_spatialActionSUN3D_le (N : ℕ) (U : SpatialConfigSUN3D N Lx Ly Lz) :
    |spatialActionSUN3D N U| ≤ (N : ℝ) * (Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun p _ => abs_suNReTr_le N (spatialPlaqSUN3D N U p)).trans_eq (by simp [mul_comm])

/-- Temporal-gauge link coupling `∑_l Re Tr(U_l V_l⁻¹)` between adjacent 3D time slices. -/
def temporalActionSUN3D (N : ℕ) (U V : SpatialConfigSUN3D N Lx Ly Lz) : ℝ :=
  ∑ l : SpatialLink3D Lx Ly Lz, suNReTr N (U l * (V l)⁻¹)

theorem temporalActionSUN3D_continuous (N : ℕ) :
    Continuous (fun p : SpatialConfigSUN3D N Lx Ly Lz × SpatialConfigSUN3D N Lx Ly Lz =>
      temporalActionSUN3D N p.1 p.2) :=
  continuous_finsetSum _ fun l _ =>
    (suNReTr_continuous N).comp (((continuous_apply l).comp continuous_fst).mul
      ((continuous_apply l).comp continuous_snd).inv)

theorem temporalActionSUN3D_symm (N : ℕ) (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    temporalActionSUN3D N U V = temporalActionSUN3D N V U :=
  Finset.sum_congr rfl fun l _ => by rw [← suNReTr_inv, mul_inv_rev, inv_inv]

theorem temporalActionSUN3D_gauge_invariant (N : ℕ) (g : Site3D Lx Ly Lz → CompactSU N)
    (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    temporalActionSUN3D N (spatialGaugeActSUN3D N g U) (spatialGaugeActSUN3D N g V) =
      temporalActionSUN3D N U V :=
  Finset.sum_congr rfl fun l _ => by
    simp only [spatialGaugeActSUN3D]
    rw [show g (linkSrc3D l) * U l * (g (linkDst3D l))⁻¹ *
        (g (linkSrc3D l) * V l * (g (linkDst3D l))⁻¹)⁻¹ =
      g (linkSrc3D l) * (U l * (V l)⁻¹) * (g (linkSrc3D l))⁻¹ by group, suNReTr_conj]

theorem abs_temporalActionSUN3D_le (N : ℕ) (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    |temporalActionSUN3D N U V| ≤ (N : ℝ) * (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun l _ => abs_suNReTr_le N (U l * (V l)⁻¹)).trans_eq (by simp [mul_comm])

/-- Symmetric 4D `SU(N)` Wilson lattice transfer kernel in temporal gauge:
`K_β(U, V) = exp((β / 2) S_3D(U) + β S_temp(U, V) + (β / 2) S_3D(V))`. -/
def wilsonKernelSUN3D (N : ℕ) (β : ℝ) (U V : SpatialConfigSUN3D N Lx Ly Lz) : ℝ :=
  Real.exp ((β / 2) * spatialActionSUN3D N U + β * temporalActionSUN3D N U V +
    (β / 2) * spatialActionSUN3D N V)

/-- Exponent envelope `N |β| (|Plaq3D| + |Link3D|)` bounding the 4D `SU(N)` Wilson kernel. -/
def wilsonKernelSUNBoundExp (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) : ℝ :=
  (N : ℝ) * |β| *
    ((Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ) + (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ))

def wilsonKernelSUNMin (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) : ℝ :=
  Real.exp (-wilsonKernelSUNBoundExp N β Lx Ly Lz)

def wilsonKernelSUNMax (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) : ℝ :=
  Real.exp (wilsonKernelSUNBoundExp N β Lx Ly Lz)

theorem continuous_wilsonKernelSUN3D (N : ℕ) (β : ℝ) :
    Continuous (fun p : SpatialConfigSUN3D N Lx Ly Lz × SpatialConfigSUN3D N Lx Ly Lz =>
      wilsonKernelSUN3D N β p.1 p.2) :=
  Real.continuous_exp.comp (((continuous_const.mul ((spatialActionSUN3D_continuous N).comp continuous_fst)).add
    (continuous_const.mul (temporalActionSUN3D_continuous N))).add
      (continuous_const.mul ((spatialActionSUN3D_continuous N).comp continuous_snd)))

theorem wilsonKernelSUN3D_symm (N : ℕ) (β : ℝ) (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    wilsonKernelSUN3D N β U V = wilsonKernelSUN3D N β V U := by
  unfold wilsonKernelSUN3D; rw [temporalActionSUN3D_symm]; ring_nf

theorem wilsonKernelSUN3D_gauge_invariant (N : ℕ) (β : ℝ) (g : Site3D Lx Ly Lz → CompactSU N)
    (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    wilsonKernelSUN3D N β (spatialGaugeActSUN3D N g U) (spatialGaugeActSUN3D N g V) =
      wilsonKernelSUN3D N β U V := by
  simp only [wilsonKernelSUN3D, spatialActionSUN3D_gauge_invariant, temporalActionSUN3D_gauge_invariant]

theorem wilsonKernelSUN3D_beta_zero (N : ℕ) (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    wilsonKernelSUN3D N 0 U V = 1 := by simp [wilsonKernelSUN3D]

theorem wilsonKernelSUNBoundExp_nonneg (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) :
    0 ≤ wilsonKernelSUNBoundExp N β Lx Ly Lz := by unfold wilsonKernelSUNBoundExp; positivity

theorem wilsonKernelSUNMin_pos (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) :
    0 < wilsonKernelSUNMin N β Lx Ly Lz := Real.exp_pos _

theorem wilsonKernelSUNMax_pos (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) :
    0 < wilsonKernelSUNMax N β Lx Ly Lz := Real.exp_pos _

theorem wilsonKernelSUNMin_le_wilsonKernelSUNMax (N : ℕ) (β : ℝ) (Lx Ly Lz : ℕ) :
    wilsonKernelSUNMin N β Lx Ly Lz ≤ wilsonKernelSUNMax N β Lx Ly Lz :=
  Real.exp_le_exp.mpr (by linarith [wilsonKernelSUNBoundExp_nonneg N β Lx Ly Lz])

theorem wilsonKernelSUNMin_beta_zero (N Lx Ly Lz : ℕ) :
    wilsonKernelSUNMin N 0 Lx Ly Lz = 1 := by simp [wilsonKernelSUNMin, wilsonKernelSUNBoundExp]

theorem wilsonKernelSUNMax_beta_zero (N Lx Ly Lz : ℕ) :
    wilsonKernelSUNMax N 0 Lx Ly Lz = 1 := by simp [wilsonKernelSUNMax, wilsonKernelSUNBoundExp]

theorem wilsonKernelSUNMin_lt_wilsonKernelSUNMax {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : β ≠ 0)
    (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) :
    wilsonKernelSUNMin N β Lx Ly Lz < wilsonKernelSUNMax N β Lx Ly Lz := by
  apply Real.exp_lt_exp.mpr
  have hlinks : 0 < Fintype.card (SpatialLink3D Lx Ly Lz) := by
    rw [card_Link3D]
    rcases hL with hx | hy | hz
    · have h : 0 < Lx * (Ly + 1) * (Lz + 1) := by positivity
      omega
    · have h : 0 < (Lx + 1) * Ly * (Lz + 1) := by positivity
      omega
    · have h : 0 < (Lx + 1) * (Ly + 1) * Lz := by positivity
      omega
  have hpos : 0 < wilsonKernelSUNBoundExp N β Lx Ly Lz := by
    unfold wilsonKernelSUNBoundExp
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have habs : 0 < |β| := abs_pos.mpr hβ
    have hcard : (0 : ℝ) < (Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ) +
        (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ) := by
      have : (0 : ℝ) < (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ) := Nat.cast_pos.mpr hlinks
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (SpatialPlaq3D Lx Ly Lz))]
    positivity
  linarith

private lemma abs_wilsonKernelSUNExp_le (N : ℕ) (β : ℝ) (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    |(β / 2) * spatialActionSUN3D N U + β * temporalActionSUN3D N U V +
        (β / 2) * spatialActionSUN3D N V| ≤ wilsonKernelSUNBoundExp N β Lx Ly Lz := by
  have hU := abs_spatialActionSUN3D_le N U; have hV := abs_spatialActionSUN3D_le N V
  have hT := abs_temporalActionSUN3D_le N U V
  have h1 : |(β / 2) * spatialActionSUN3D N U| ≤
      (|β| / 2) * ((N : ℝ) * (Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hU (div_nonneg (abs_nonneg β) (by norm_num))
  have h2 : |β * temporalActionSUN3D N U V| ≤
      |β| * ((N : ℝ) * (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hT (abs_nonneg β)
  have h3 : |(β / 2) * spatialActionSUN3D N V| ≤
      (|β| / 2) * ((N : ℝ) * (Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hV (div_nonneg (abs_nonneg β) (by norm_num))
  have ht1 := abs_add_le ((β / 2) * spatialActionSUN3D N U + β * temporalActionSUN3D N U V)
    ((β / 2) * spatialActionSUN3D N V)
  have ht2 := abs_add_le ((β / 2) * spatialActionSUN3D N U) (β * temporalActionSUN3D N U V)
  unfold wilsonKernelSUNBoundExp; linarith

theorem wilsonKernelSUNMin_le_wilsonKernelSUN3D (N : ℕ) (β : ℝ) (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    wilsonKernelSUNMin N β Lx Ly Lz ≤ wilsonKernelSUN3D N β U V :=
  Real.exp_le_exp.mpr (by linarith [(abs_le.mp (abs_wilsonKernelSUNExp_le N β U V)).1])

theorem wilsonKernelSUN3D_le_wilsonKernelSUNMax (N : ℕ) (β : ℝ) (U V : SpatialConfigSUN3D N Lx Ly Lz) :
    wilsonKernelSUN3D N β U V ≤ wilsonKernelSUNMax N β Lx Ly Lz :=
  Real.exp_le_exp.mpr (abs_le.mp (abs_wilsonKernelSUNExp_le N β U V)).2

/-- **Positive-Semidefiniteness of the 4D `SU(N)` Wilson Transfer Kernel** for every `N : ℕ`,
every `β ≥ 0`, and every continuous observable `f : SpatialConfigSUN3D N Lx Ly Lz → ℝ`. -/
theorem wilsonKernelSUN3D_pos_def (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {f : SpatialConfigSUN3D N Lx Ly Lz → ℝ} (hf : Continuous f) :
    0 ≤ ∫ U, ∫ V, f U * wilsonKernelSUN3D N β U V * f V
      ∂(spatialHaarSUN3D N Lx Ly Lz) ∂(spatialHaarSUN3D N Lx Ly Lz) := by
  let Φ : SpatialConfigSUN3D N Lx Ly Lz → ℝ :=
    fun U => f U * Real.exp ((β / 2) * spatialActionSUN3D N U)
  let Ψ : SpatialConfigSUN3D N Lx Ly Lz →
      SpatialLink3D Lx Ly Lz × (Fin N × Fin N × Bool) → ℝ :=
    fun U a => suNEntryCoord N (U a.1) a.2
  have heq : ∀ U V, f U * wilsonKernelSUN3D N β U V * f V =
      Φ U * Φ V * Real.exp (β * ∑ a, Ψ U a * Ψ V a) := fun U V => by
    have htemp : temporalActionSUN3D N U V = ∑ a, Ψ U a * Ψ V a := by
      unfold temporalActionSUN3D
      simp_rw [suNReTr_mul_inv_eq_coord_sum, Fintype.sum_prod_type]
      rfl
    unfold wilsonKernelSUN3D; rw [htemp, Real.exp_add, Real.exp_add]; dsimp only [Φ]; ring
  rw [show (∫ U, ∫ V, f U * wilsonKernelSUN3D N β U V * f V
        ∂(spatialHaarSUN3D N Lx Ly Lz) ∂(spatialHaarSUN3D N Lx Ly Lz)) =
      ∫ U, ∫ V, Φ U * Φ V * Real.exp (β * ∑ a, Ψ U a * Ψ V a)
        ∂(spatialHaarSUN3D N Lx Ly Lz) ∂(spatialHaarSUN3D N Lx Ly Lz) from
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      integral_congr_ae (Filter.Eventually.of_forall fun V => heq U V))]
  exact exp_inner_pos_def_integral hβ
    (hf.mul (Real.continuous_exp.comp (continuous_const.mul (spatialActionSUN3D_continuous N))))
    (fun a => (continuous_suNEntryCoord N a.2).comp (continuous_apply a.1))
    (fun U a => abs_suNEntryCoord_le_one N (U a.1) a.2)

/-! ### 4. 4D `SU(N)` Wilson Lattice Transfer Operator on `C` and `Lp ℝ 2` -/

/-- 4D `SU(N)` Wilson lattice transfer operator on continuous 3D spatial link observables. -/
def transferOpSUN3D (N : ℕ) (β : ℝ) :
    C(SpatialConfigSUN3D N Lx Ly Lz, ℝ) →ₗ[ℝ] C(SpatialConfigSUN3D N Lx Ly Lz, ℝ) :=
  kernelOpC (spatialHaarSUN3D N Lx Ly Lz) (wilsonKernelSUN3D N β) (continuous_wilsonKernelSUN3D N β)

/-- 4D `SU(N)` Wilson lattice transfer operator as a bounded linear operator on `Lp ℝ 2`. -/
def transferOpL2_SUN3D (N : ℕ) (β : ℝ) :
    Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz) →L[ℝ] Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz) :=
  kernelOpL2 (spatialHaarSUN3D N Lx Ly Lz) (wilsonKernelSUN3D N β) (continuous_wilsonKernelSUN3D N β)
    (wilsonKernelSUNMax N β Lx Ly Lz) (wilsonKernelSUNMax_pos N β Lx Ly Lz).le
    (fun U V => by
      rw [abs_of_pos (lt_of_lt_of_le (wilsonKernelSUNMin_pos N β Lx Ly Lz)
        (wilsonKernelSUNMin_le_wilsonKernelSUN3D N β U V))]
      exact wilsonKernelSUN3D_le_wilsonKernelSUNMax N β U V)

@[simp]
theorem transferOpSUN3D_apply (N : ℕ) (β : ℝ) (f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ))
    (U : SpatialConfigSUN3D N Lx Ly Lz) :
    transferOpSUN3D N β f U = ∫ V, wilsonKernelSUN3D N β U V * f V ∂(spatialHaarSUN3D N Lx Ly Lz) := rfl

theorem transferOpSUN3D_symm (N : ℕ) (β : ℝ) (f g : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)) :
    ∫ U, f U * transferOpSUN3D N β g U ∂(spatialHaarSUN3D N Lx Ly Lz) =
      ∫ U, transferOpSUN3D N β f U * g U ∂(spatialHaarSUN3D N Lx Ly Lz) :=
  kernelOpC_symm (continuous_wilsonKernelSUN3D N β) (wilsonKernelSUN3D_symm N β) f g

theorem transferOpSUN3D_pos_def (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)) :
    0 ≤ ∫ U, f U * transferOpSUN3D N β f U ∂(spatialHaarSUN3D N Lx Ly Lz) := by
  have heq : (∫ U, f U * transferOpSUN3D N β f U ∂(spatialHaarSUN3D N Lx Ly Lz)) =
      ∫ U, ∫ V, f U * wilsonKernelSUN3D N β U V * f V
        ∂(spatialHaarSUN3D N Lx Ly Lz) ∂(spatialHaarSUN3D N Lx Ly Lz) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [transferOpSUN3D_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by ring)
  rw [heq]; exact wilsonKernelSUN3D_pos_def N hβ f.continuous

theorem transferOpSUN3D_L2_sq_bound (N : ℕ) (β : ℝ) (f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)) :
    ∫ U, (transferOpSUN3D N β f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz) ≤
      (wilsonKernelSUNMax N β Lx Ly Lz) ^ 2 * ∫ U, (f U) ^ 2 ∂(spatialHaarSUN3D N Lx Ly Lz) :=
  kernelOpC_L2_sq_bound (continuous_wilsonKernelSUN3D N β) (wilsonKernelSUNMax_pos N β Lx Ly Lz).le
    (fun U V => by
      rw [abs_of_pos (lt_of_lt_of_le (wilsonKernelSUNMin_pos N β Lx Ly Lz)
        (wilsonKernelSUNMin_le_wilsonKernelSUN3D N β U V))]
      exact wilsonKernelSUN3D_le_wilsonKernelSUNMax N β U V) f

theorem transferOpL2_SUN3D_symm (N : ℕ) (β : ℝ) (f g : Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz)) :
    ⟪f, transferOpL2_SUN3D N β g⟫_ℝ = ⟪transferOpL2_SUN3D N β f, g⟫_ℝ :=
  kernelOpL2_symm (continuous_wilsonKernelSUN3D N β) (wilsonKernelSUN3D_symm N β) _ _ f g

theorem transferOpL2_SUN3D_norm_le (N : ℕ) (β : ℝ) (f : Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz)) :
    ‖transferOpL2_SUN3D N β f‖ ≤ wilsonKernelSUNMax N β Lx Ly Lz * ‖f‖ :=
  kernelOpL2_norm_le _ _ _ f

theorem transferOpL2_SUN3D_opNorm_le (N : ℕ) (β : ℝ) :
    ‖transferOpL2_SUN3D (Lx := Lx) (Ly := Ly) (Lz := Lz) N β‖ ≤ wilsonKernelSUNMax N β Lx Ly Lz :=
  kernelOpL2_opNorm_le _ _ _

theorem transferOpL2_SUN3D_toLp_eq (N : ℕ) (β : ℝ) (f : C(SpatialConfigSUN3D N Lx Ly Lz, ℝ)) :
    transferOpL2_SUN3D N β (ContinuousMap.toLp 2 (spatialHaarSUN3D N Lx Ly Lz) ℝ f) =
      ContinuousMap.toLp 2 (spatialHaarSUN3D N Lx Ly Lz) ℝ (transferOpSUN3D N β f) :=
  kernelOpL2_toLp_eq _ _ _ f

/-- **Positive-Semidefiniteness of `transferOpL2_SUN3D N β` on `Lp ℝ 2`** for every `N : ℕ` and `β ≥ 0`. -/
theorem transferOpL2_SUN3D_pos_def (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (f : Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz)) :
    0 ≤ ⟪f, transferOpL2_SUN3D N β f⟫_ℝ := by
  have hclosed : IsClosed {u : Lp ℝ 2 (spatialHaarSUN3D N Lx Ly Lz) |
      0 ≤ ⟪u, transferOpL2_SUN3D N β u⟫_ℝ} :=
    isClosed_le continuous_const (continuous_id.inner (transferOpL2_SUN3D N β).continuous)
  have hdense : DenseRange (ContinuousMap.toLp 2 (spatialHaarSUN3D N Lx Ly Lz) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (spatialHaarSUN3D N Lx Ly Lz) ℝ (by norm_num)
  refine hclosed.closure_subset_iff.mpr ?_ (hdense f)
  rintro _ ⟨g, rfl⟩
  change 0 ≤ ⟪ContinuousMap.toLp 2 (spatialHaarSUN3D N Lx Ly Lz) ℝ g,
    transferOpL2_SUN3D N β (ContinuousMap.toLp 2 (spatialHaarSUN3D N Lx Ly Lz) ℝ g)⟫_ℝ
  rw [transferOpL2_SUN3D_toLp_eq, L2.inner_def]
  have heq : (∫ U, ⟪(ContinuousMap.toLp 2 (spatialHaarSUN3D N Lx Ly Lz) ℝ g) U,
      (ContinuousMap.toLp 2 (spatialHaarSUN3D N Lx Ly Lz) ℝ (transferOpSUN3D N β g)) U⟫_ℝ
      ∂(spatialHaarSUN3D N Lx Ly Lz)) =
      ∫ U, g U * transferOpSUN3D N β g U ∂(spatialHaarSUN3D N Lx Ly Lz) := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := spatialHaarSUN3D N Lx Ly Lz) (𝕜 := ℝ) g,
      ContinuousMap.coeFn_toLp (p := 2) (μ := spatialHaarSUN3D N Lx Ly Lz) (𝕜 := ℝ)
        (transferOpSUN3D N β g)] with U h1 h2
    rw [h1, h2, RCLike.inner_apply]; simp [mul_comm]
  rw [heq]; exact transferOpSUN3D_pos_def N hβ g

end SpatialWilsonSUN3D
end
end EverythingIsALie.LatticeGauge.SUND4
