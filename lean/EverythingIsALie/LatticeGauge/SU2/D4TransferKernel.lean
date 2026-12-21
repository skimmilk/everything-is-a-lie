/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SU2.D4ReflectionPositivity
import EverythingIsALie.LatticeGauge.SU2.D4OSHilbertSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# 4D Finite-Volume `SU(2)` Wilson Lattice Transfer Kernel & `L²` Transfer Operator

Constructs the finite-volume 3D spatial link configuration space, full-support product Haar
probability measure, symmetric 4D `SU(2)` Wilson transfer kernel `wilsonKernel3D β`, and bounded
self-adjoint positive-semidefinite transfer operator `transferOp3D β` (on `C(SpatialConfig3D, ℝ)`)
and `transferOpL2_3D β` (on `Lp ℝ 2 (spatialHaar3D Lx Ly Lz)`):

1. **3D Spatial Link Space & Product Haar Measure:** `SpatialLink3D`, `SpatialPlaq3D`,
   `SpatialConfig3D`, `spatialHaar3D` with `IsProbabilityMeasure` and `IsOpenPosMeasure`, and
   measure-preserving local 3D `SU(2)` gauge action `spatialGaugeAct3D`.
2. **Symmetric 4D Wilson Transfer Kernel:** `spatialAction3D`, `temporalAction3D`,
   `wilsonKernel3D β U V = exp ((β / 2) * spatialAction3D U + β * temporalAction3D U V + (β / 2) * spatialAction3D V)`,
   continuity, symmetry, local gauge invariance, explicit uniform bounds
   `0 < wilsonKernelMin β Lx Ly Lz ≤ wilsonKernel3D β U V ≤ wilsonKernelMax β Lx Ly Lz`, and
   exact **positive-semidefiniteness** for every `β ≥ 0`.
3. **Transfer Operator on `C` and `Lp ℝ 2`:** General continuous-kernel integral operators
   `kernelOpC` and `kernelOpL2`, specialized to `transferOp3D β` and `transferOpL2_3D β`
   (self-adjoint, positive-semidefinite for `β ≥ 0`, bounded by `wilsonKernelMax β Lx Ly Lz`).

**Scope boundary:** Strictly finite 3D spatial lattices `(Lx, Ly, Lz)`. The thermodynamic limit
`L → ∞`, continuum limit `β → ∞`, and uniform-in-volume mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real InnerProductSpace ENNReal

noncomputable section

/-! ### 1. 3D Spatial Link Configurations & Full-Support Product Haar Measure -/

abbrev SpatialLink3D (Lx Ly Lz : ℕ) := Link3D Lx Ly Lz
abbrev SpatialPlaq3D (Lx Ly Lz : ℕ) := Plaq3D Lx Ly Lz
abbrev SpatialConfig3D (Lx Ly Lz : ℕ) := SpatialLink3D Lx Ly Lz → CompactSU 2

/-- Normalized product Haar probability measure on 3D spatial `SU(2)` link configurations. -/
def spatialHaar3D (Lx Ly Lz : ℕ) : Measure (SpatialConfig3D Lx Ly Lz) :=
  Measure.pi (fun _ : SpatialLink3D Lx Ly Lz => su2HaarMeasure)

instance instIsProbabilityMeasure_spatialHaar3D (Lx Ly Lz : ℕ) :
    IsProbabilityMeasure (spatialHaar3D Lx Ly Lz) := by unfold spatialHaar3D; infer_instance

instance instIsOpenPosMeasure_spatialHaar3D (Lx Ly Lz : ℕ) :
    Measure.IsOpenPosMeasure (spatialHaar3D Lx Ly Lz) := by
  refine ⟨fun U hU ⟨x, hx⟩ => ?_⟩
  rw [isOpen_pi_iff] at hU; rcases hU x hx with ⟨I, t, ht, hsub⟩
  classical
  let s : SpatialLink3D Lx Ly Lz → Set (CompactSU 2) := fun i => if i ∈ I then t i else Set.univ
  have hs_sub : Set.univ.pi s ⊆ U := fun y hy => hsub fun i hi => by
    have hmem : y i ∈ s i := hy i (Set.mem_univ i)
    dsimp only [s] at hmem; rwa [if_pos (Finset.mem_coe.mp hi)] at hmem
  have hs_pos : spatialHaar3D Lx Ly Lz (Set.univ.pi s) ≠ 0 := by
    rw [spatialHaar3D, Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hi : i ∈ I
    · simpa [s, hi] using (ht i hi).1.measure_ne_zero su2HaarMeasure ⟨x i, (ht i hi).2⟩
    · simp [s, hi]
  exact fun h0 => hs_pos (le_antisymm ((measure_mono hs_sub).trans h0.le) bot_le)

section SpatialWilson3D
variable {Lx Ly Lz : ℕ}

/-- Local 3D `SU(2)` gauge action on spatial link configurations. -/
def spatialGaugeAct3D (g : Site3D Lx Ly Lz → CompactSU 2) (U : SpatialConfig3D Lx Ly Lz) :
    SpatialConfig3D Lx Ly Lz := fun e => g (linkSrc3D e) * U e * (g (linkDst3D e))⁻¹

theorem measurePreserving_spatialGaugeAct3D (g : Site3D Lx Ly Lz → CompactSU 2) :
    MeasurePreserving (spatialGaugeAct3D g) (spatialHaar3D Lx Ly Lz) (spatialHaar3D Lx Ly Lz) := by
  have hm : Measurable (spatialGaugeAct3D g) :=
    measurable_pi_lambda _ fun e =>
      ((continuous_const_mul _).mul continuous_const).measurable.comp (measurable_pi_apply e)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show spatialGaugeAct3D g ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e => (fun u => g (linkSrc3D e) * u * (g (linkDst3D e))⁻¹) ⁻¹' s e) from by
      ext U; simp [Set.mem_pi, spatialGaugeAct3D],
    spatialHaar3D, Measure.pi_pi]
  exact Finset.prod_congr rfl fun e _ =>
    (measurePreserving_left_right_mul_su2 (g (linkSrc3D e)) (g (linkDst3D e))⁻¹).measure_preimage
      (hs e).nullMeasurableSet

/-! ### 2. 3D Spatial Plaquette Action, Temporal Coupling & Wilson Transfer Kernel -/

private lemma abs_mat2ToE4_le_one_su2 (U : CompactSU 2) (i : Fin 4) : |mat2ToE4 U.1 i| ≤ 1 := by
  have h1 := PiLp.norm_apply_le (mat2ToE4 U.1) i
  have hn : ‖mat2ToE4 U.1‖ = 1 := mem_sphere_zero_iff_norm.mp (su2EquivS3 U).2
  rwa [Real.norm_eq_abs, hn] at h1

private lemma continuous_mat2ToE4_coord_su2 (i : Fin 4) :
    Continuous (fun U : CompactSU 2 => mat2ToE4 U.1 i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp
    (mat2ToE4.continuous_of_finiteDimensional.comp continuous_subtype_val)

theorem abs_su2TraceM_le_two (U : CompactSU 2) : |su2TraceM U| ≤ 2 := by
  rw [su2TraceM_eq_two_re, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  simpa [mat2ToE4] using
    mul_le_mul_of_nonneg_left (abs_mat2ToE4_le_one_su2 U 0) (by norm_num : (0 : ℝ) ≤ 2)

/-- Oriented 3D spatial `SU(2)` plaquette holonomy on `SpatialConfig3D Lx Ly Lz`. -/
def spatialPlaq3D (U : SpatialConfig3D Lx Ly Lz) : SpatialPlaq3D Lx Ly Lz → CompactSU 2
  | .xy (x, y, z) =>
      U (.x (x, y.castSucc, z)) * U (.y (x.succ, y, z)) *
      (U (.x (x, y.succ, z)))⁻¹ * (U (.y (x.castSucc, y, z)))⁻¹
  | .yz (x, y, z) =>
      U (.y (x, y, z.castSucc)) * U (.z (x, y.succ, z)) *
      (U (.y (x, y, z.succ)))⁻¹ * (U (.z (x, y.castSucc, z)))⁻¹
  | .zx (x, y, z) =>
      U (.z (x.castSucc, y, z)) * U (.x (x, y, z.succ)) *
      (U (.z (x.succ, y, z)))⁻¹ * (U (.x (x, y, z.castSucc)))⁻¹

theorem spatialPlaq3D_continuous (p : SpatialPlaq3D Lx Ly Lz) :
    Continuous (fun U : SpatialConfig3D Lx Ly Lz => spatialPlaq3D U p) := by
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · exact (((continuous_apply (Link3D.x (x, y.castSucc, z))).mul (continuous_apply (Link3D.y (x.succ, y, z)))).mul (continuous_apply (Link3D.x (x, y.succ, z))).inv).mul (continuous_apply (Link3D.y (x.castSucc, y, z))).inv
  · exact (((continuous_apply (Link3D.y (x, y, z.castSucc))).mul (continuous_apply (Link3D.z (x, y.succ, z)))).mul (continuous_apply (Link3D.y (x, y, z.succ))).inv).mul (continuous_apply (Link3D.z (x, y.castSucc, z))).inv
  · exact (((continuous_apply (Link3D.z (x.castSucc, y, z))).mul (continuous_apply (Link3D.x (x, y, z.succ)))).mul (continuous_apply (Link3D.z (x.succ, y, z))).inv).mul (continuous_apply (Link3D.x (x, y, z.castSucc))).inv
theorem spatialPlaq3D_gauge_covariant (g : Site3D Lx Ly Lz → CompactSU 2) (U : SpatialConfig3D Lx Ly Lz) (p : SpatialPlaq3D Lx Ly Lz) :
    spatialPlaq3D (spatialGaugeAct3D g U) p = g (plaqBase3D p) * spatialPlaq3D U p * (g (plaqBase3D p))⁻¹ := by
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> simp only [spatialPlaq3D, plaqBase3D, spatialGaugeAct3D, linkSrc3D, linkDst3D] <;> group
/-- Spatial plaquette Wilson action `∑_p Re Tr(U_p)` on a 3D time slice. -/
def spatialAction3D (U : SpatialConfig3D Lx Ly Lz) : ℝ := ∑ p : SpatialPlaq3D Lx Ly Lz, su2TraceM (spatialPlaq3D U p)
theorem spatialAction3D_continuous : Continuous (spatialAction3D (Lx := Lx) (Ly := Ly) (Lz := Lz)) :=
  continuous_finsetSum _ fun p _ => su2TraceM_continuous.comp (spatialPlaq3D_continuous p)
theorem spatialAction3D_gauge_invariant (g : Site3D Lx Ly Lz → CompactSU 2) (U : SpatialConfig3D Lx Ly Lz) :
    spatialAction3D (spatialGaugeAct3D g U) = spatialAction3D U :=
  Finset.sum_congr rfl fun p _ => by rw [spatialPlaq3D_gauge_covariant, su2TraceM_conj]
theorem abs_spatialAction3D_le (U : SpatialConfig3D Lx Ly Lz) :
    |spatialAction3D U| ≤ 2 * (Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun p _ => abs_su2TraceM_le_two (spatialPlaq3D U p)).trans_eq (by simp [mul_comm])
/-- Temporal-gauge link coupling `∑_l Re Tr(U_l V_l⁻¹)` between adjacent 3D time slices. -/
def temporalAction3D (U V : SpatialConfig3D Lx Ly Lz) : ℝ := ∑ l : SpatialLink3D Lx Ly Lz, su2TraceM (U l * (V l)⁻¹)
theorem temporalAction3D_continuous :
    Continuous (fun p : SpatialConfig3D Lx Ly Lz × SpatialConfig3D Lx Ly Lz => temporalAction3D p.1 p.2) :=
  continuous_finsetSum _ fun l _ => su2TraceM_continuous.comp (((continuous_apply l).comp continuous_fst).mul ((continuous_apply l).comp continuous_snd).inv)
theorem temporalAction3D_symm (U V : SpatialConfig3D Lx Ly Lz) : temporalAction3D U V = temporalAction3D V U :=
  Finset.sum_congr rfl fun l _ => by rw [← su2TraceM_inv, mul_inv_rev, inv_inv]
theorem temporalAction3D_gauge_invariant (g : Site3D Lx Ly Lz → CompactSU 2) (U V : SpatialConfig3D Lx Ly Lz) :
    temporalAction3D (spatialGaugeAct3D g U) (spatialGaugeAct3D g V) = temporalAction3D U V :=
  Finset.sum_congr rfl fun l _ => by
    simp only [spatialGaugeAct3D]
    rw [show g (linkSrc3D l) * U l * (g (linkDst3D l))⁻¹ * (g (linkSrc3D l) * V l * (g (linkDst3D l))⁻¹)⁻¹ =
      g (linkSrc3D l) * (U l * (V l)⁻¹) * (g (linkSrc3D l))⁻¹ by group, su2TraceM_conj]
theorem abs_temporalAction3D_le (U V : SpatialConfig3D Lx Ly Lz) :
    |temporalAction3D U V| ≤ 2 * (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun l _ => abs_su2TraceM_le_two (U l * (V l)⁻¹)).trans_eq (by simp [mul_comm])

/-- Symmetric 4D `SU(2)` Wilson lattice transfer kernel in temporal gauge:
`K_β(U, V) = exp((β / 2) S_3D(U) + β S_temp(U, V) + (β / 2) S_3D(V))`. -/
def wilsonKernel3D (β : ℝ) (U V : SpatialConfig3D Lx Ly Lz) : ℝ :=
  Real.exp ((β / 2) * spatialAction3D U + β * temporalAction3D U V + (β / 2) * spatialAction3D V)

/-- Exponent envelope `2 |β| (|Plaq3D| + |Link3D|)` bounding the Wilson transfer kernel. -/
def wilsonKernelBoundExp (β : ℝ) (Lx Ly Lz : ℕ) : ℝ :=
  2 * |β| * ((Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ) + (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ))

def wilsonKernelMin (β : ℝ) (Lx Ly Lz : ℕ) : ℝ := Real.exp (-wilsonKernelBoundExp β Lx Ly Lz)
def wilsonKernelMax (β : ℝ) (Lx Ly Lz : ℕ) : ℝ := Real.exp (wilsonKernelBoundExp β Lx Ly Lz)

theorem continuous_wilsonKernel3D (β : ℝ) :
    Continuous (fun p : SpatialConfig3D Lx Ly Lz × SpatialConfig3D Lx Ly Lz => wilsonKernel3D β p.1 p.2) :=
  Real.continuous_exp.comp (((continuous_const.mul (spatialAction3D_continuous.comp continuous_fst)).add
    (continuous_const.mul temporalAction3D_continuous)).add (continuous_const.mul (spatialAction3D_continuous.comp continuous_snd)))
theorem wilsonKernel3D_symm (β : ℝ) (U V : SpatialConfig3D Lx Ly Lz) : wilsonKernel3D β U V = wilsonKernel3D β V U := by
  unfold wilsonKernel3D; rw [temporalAction3D_symm]; ring_nf
theorem wilsonKernel3D_gauge_invariant (β : ℝ) (g : Site3D Lx Ly Lz → CompactSU 2) (U V : SpatialConfig3D Lx Ly Lz) :
    wilsonKernel3D β (spatialGaugeAct3D g U) (spatialGaugeAct3D g V) = wilsonKernel3D β U V := by
  simp only [wilsonKernel3D, spatialAction3D_gauge_invariant, temporalAction3D_gauge_invariant]
theorem wilsonKernel3D_beta_zero (U V : SpatialConfig3D Lx Ly Lz) : wilsonKernel3D 0 U V = 1 := by simp [wilsonKernel3D]
theorem wilsonKernelBoundExp_nonneg (β : ℝ) (Lx Ly Lz : ℕ) : 0 ≤ wilsonKernelBoundExp β Lx Ly Lz := by
  unfold wilsonKernelBoundExp; positivity
theorem wilsonKernelMin_pos (β : ℝ) (Lx Ly Lz : ℕ) : 0 < wilsonKernelMin β Lx Ly Lz := Real.exp_pos _
theorem wilsonKernelMax_pos (β : ℝ) (Lx Ly Lz : ℕ) : 0 < wilsonKernelMax β Lx Ly Lz := Real.exp_pos _
theorem wilsonKernelMin_le_wilsonKernelMax (β : ℝ) (Lx Ly Lz : ℕ) :
    wilsonKernelMin β Lx Ly Lz ≤ wilsonKernelMax β Lx Ly Lz :=
  Real.exp_le_exp.mpr (by linarith [wilsonKernelBoundExp_nonneg β Lx Ly Lz])
theorem wilsonKernelMin_beta_zero (Lx Ly Lz : ℕ) : wilsonKernelMin 0 Lx Ly Lz = 1 := by simp [wilsonKernelMin, wilsonKernelBoundExp]
theorem wilsonKernelMax_beta_zero (Lx Ly Lz : ℕ) : wilsonKernelMax 0 Lx Ly Lz = 1 := by simp [wilsonKernelMax, wilsonKernelBoundExp]

theorem wilsonKernelMin_lt_wilsonKernelMax {β : ℝ} (hβ : β ≠ 0) (hL : 0 < Lx ∨ 0 < Ly ∨ 0 < Lz) :
    wilsonKernelMin β Lx Ly Lz < wilsonKernelMax β Lx Ly Lz := by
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
  have hpos : 0 < wilsonKernelBoundExp β Lx Ly Lz := by
    unfold wilsonKernelBoundExp
    have habs : 0 < |β| := abs_pos.mpr hβ
    have hcard : (0 : ℝ) < (Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ) +
        (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ) := by
      have : (0 : ℝ) < (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ) := Nat.cast_pos.mpr hlinks
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (SpatialPlaq3D Lx Ly Lz))]
    positivity
  linarith

private lemma abs_wilsonKernelExp_le (β : ℝ) (U V : SpatialConfig3D Lx Ly Lz) :
    |(β / 2) * spatialAction3D U + β * temporalAction3D U V + (β / 2) * spatialAction3D V| ≤
      wilsonKernelBoundExp β Lx Ly Lz := by
  have hU := abs_spatialAction3D_le U; have hV := abs_spatialAction3D_le V
  have hT := abs_temporalAction3D_le U V
  have h1 : |(β / 2) * spatialAction3D U| ≤ |β| * (Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ) := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [abs_nonneg β]
  have h2 : |β * temporalAction3D U V| ≤ 2 * |β| * (Fintype.card (SpatialLink3D Lx Ly Lz) : ℝ) := by
    rw [abs_mul]; nlinarith [abs_nonneg β]
  have h3 : |(β / 2) * spatialAction3D V| ≤ |β| * (Fintype.card (SpatialPlaq3D Lx Ly Lz) : ℝ) := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [abs_nonneg β]
  have ht1 := abs_add_le ((β / 2) * spatialAction3D U + β * temporalAction3D U V) ((β / 2) * spatialAction3D V)
  have ht2 := abs_add_le ((β / 2) * spatialAction3D U) (β * temporalAction3D U V)
  unfold wilsonKernelBoundExp; linarith

theorem wilsonKernelMin_le_wilsonKernel3D (β : ℝ) (U V : SpatialConfig3D Lx Ly Lz) :
    wilsonKernelMin β Lx Ly Lz ≤ wilsonKernel3D β U V :=
  Real.exp_le_exp.mpr (by linarith [(abs_le.mp (abs_wilsonKernelExp_le β U V)).1])

theorem wilsonKernel3D_le_wilsonKernelMax (β : ℝ) (U V : SpatialConfig3D Lx Ly Lz) :
    wilsonKernel3D β U V ≤ wilsonKernelMax β Lx Ly Lz :=
  Real.exp_le_exp.mpr (abs_le.mp (abs_wilsonKernelExp_le β U V)).2

/-- **Positive-Semidefiniteness of the 4D `SU(2)` Wilson Transfer Kernel** for every `β ≥ 0` and
every continuous observable `f : SpatialConfig3D Lx Ly Lz → ℝ`. -/
theorem wilsonKernel3D_pos_def {β : ℝ} (hβ : 0 ≤ β) {f : SpatialConfig3D Lx Ly Lz → ℝ} (hf : Continuous f) :
    0 ≤ ∫ U, ∫ V, f U * wilsonKernel3D β U V * f V
      ∂(spatialHaar3D Lx Ly Lz) ∂(spatialHaar3D Lx Ly Lz) := by
  let Φ : SpatialConfig3D Lx Ly Lz → ℝ := fun U => f U * Real.exp ((β / 2) * spatialAction3D U)
  let Ψ : SpatialConfig3D Lx Ly Lz → SpatialLink3D Lx Ly Lz × Fin 4 → ℝ :=
    fun U a => mat2ToE4 (U a.1).1 a.2
  have heq : ∀ U V, f U * wilsonKernel3D β U V * f V =
      Φ U * Φ V * Real.exp ((2 * β) * ∑ a, Ψ U a * Ψ V a) := fun U V => by
    have htemp : β * temporalAction3D U V = (2 * β) * ∑ a, Ψ U a * Ψ V a := by
      unfold temporalAction3D
      simp_rw [su2TraceM_mul_inv_eq_two_inner, ← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [Ψ]; ring
    unfold wilsonKernel3D; rw [htemp, Real.exp_add, Real.exp_add]; dsimp only [Φ]; ring
  rw [show (∫ U, ∫ V, f U * wilsonKernel3D β U V * f V
        ∂(spatialHaar3D Lx Ly Lz) ∂(spatialHaar3D Lx Ly Lz)) =
      ∫ U, ∫ V, Φ U * Φ V * Real.exp ((2 * β) * ∑ a, Ψ U a * Ψ V a)
        ∂(spatialHaar3D Lx Ly Lz) ∂(spatialHaar3D Lx Ly Lz) from
    integral_congr_ae (Filter.Eventually.of_forall fun U =>
      integral_congr_ae (Filter.Eventually.of_forall fun V => heq U V))]
  exact exp_inner_pos_def_integral (by linarith : 0 ≤ 2 * β)
    (hf.mul (Real.continuous_exp.comp (continuous_const.mul spatialAction3D_continuous)))
    (fun a => (continuous_mat2ToE4_coord_su2 a.2).comp (continuous_apply a.1))
    (fun U a => abs_mat2ToE4_le_one_su2 (U a.1) a.2)

end SpatialWilson3D

/-! ### 3. Integral Operator on `C(X, ℝ)` and `Lp ℝ 2 μ` -/

section GeneralKernelOperator

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Pointwise integral operator `(K f)(x) = ∫ y, K(x, y) f(y) dμ(y)`. -/
def kernelIntegral (μ : Measure X) (K : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ := ∫ y, K x y * f y ∂μ

theorem continuous_kernelIntegral {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) {f : X → ℝ} (hf : Integrable f μ) :
    Continuous (kernelIntegral μ K f) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  refine continuous_of_dominated (bound := fun y => max B 0 * ‖f y‖)
    (fun x => (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hB (x, y) (Set.mem_univ _)).trans (le_max_left B 0)) (norm_nonneg _))
    (hf.norm.const_mul _)
    (Filter.Eventually.of_forall fun y => (hK.comp (continuous_id.prodMk continuous_const)).mul continuous_const)

/-- Linear integral operator on `C(X, ℝ)` induced by a continuous kernel `K`. -/
def kernelOpC (μ : Measure X) [IsFiniteMeasure μ]
    (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2)) : C(X, ℝ) →ₗ[ℝ] C(X, ℝ) where
  toFun f := ⟨kernelIntegral μ K f, continuous_kernelIntegral hK (integrable_of_continuous_compact f.continuous)⟩
  map_add' f g := by
    ext x; change ∫ y, K x y * (f y + g y) ∂μ = (∫ y, K x y * f y ∂μ) + ∫ y, K x y * g y ∂μ
    have hKx : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
    have h1 : Integrable (fun y => K x y * f y) μ := integrable_of_continuous_compact (hKx.mul f.continuous)
    have h2 : Integrable (fun y => K x y * g y) μ := integrable_of_continuous_compact (hKx.mul g.continuous)
    rw [← integral_add h1 h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_add _ _ _)
  map_smul' c f := by
    ext x; change ∫ y, K x y * (c * f y) ∂μ = c * ∫ y, K x y * f y ∂μ
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

@[simp]
theorem kernelOpC_apply {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (f : C(X, ℝ)) (x : X) :
    kernelOpC μ K hK f x = ∫ y, K x y * f y ∂μ := rfl

theorem kernelOpC_symm {μ : Measure X} [IsFiniteMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    (hK_symm : ∀ x y, K x y = K y x) (f g : C(X, ℝ)) :
    ∫ x, f x * kernelOpC μ K hK g x ∂μ = ∫ x, kernelOpC μ K hK f x * g x ∂μ := by
  have hint : Integrable (fun p : X × X => f p.1 * K p.1 p.2 * g p.2) (μ.prod μ) :=
    integrable_of_continuous_compact (((f.continuous.comp continuous_fst).mul hK).mul (g.continuous.comp continuous_snd))
  have hL : (∫ x, f x * kernelOpC μ K hK g x ∂μ) = ∫ x, ∫ y, f x * K x y * g y ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [kernelOpC_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hR : (∫ x, kernelOpC μ K hK f x * g x ∂μ) = ∫ y, ∫ x, f x * K x y * g y ∂μ ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only; rw [kernelOpC_apply, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hK_symm y x]; ring)
  rw [hL, hR, integral_integral_swap hint]

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
/-- Elementary Cauchy–Schwarz inequality for probability integrals:
`(∫ y, |f y| dμ)² ≤ ∫ y, (f y)² dμ`. -/
theorem sq_integral_abs_le_integral_sq {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : MemLp f 2 μ) : (∫ y, |f y| ∂μ) ^ 2 ≤ ∫ y, (f y) ^ 2 ∂μ := by
  have hf1 : Integrable (fun y => |f y|) μ := (hf.integrable one_le_two).abs
  have hf2 : Integrable (fun y => (f y) ^ 2) μ := by simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  set c := ∫ z, |f z| ∂μ
  have hnonneg : 0 ≤ ∫ y, (|f y| - c) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have h1 : Integrable (fun y => 2 * c * |f y|) μ := hf1.const_mul (2 * c)
  have hsub : Integrable (fun y => (f y) ^ 2 - 2 * c * |f y|) μ := hf2.sub h1
  have hexp : (∫ y, (|f y| - c) ^ 2 ∂μ) = (∫ y, (f y) ^ 2 ∂μ) - c ^ 2 := by
    have hpt : (fun y => (|f y| - c) ^ 2) = fun y => ((f y) ^ 2 - 2 * c * |f y|) + c ^ 2 := by
      funext y; rw [sub_sq, sq_abs]; ring
    rw [hpt, integral_add hsub (integrable_const _), integral_sub hf2 h1, integral_const_mul, integral_const]
    simp [c]; ring
  linarith

omit [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem kernelIntegral_abs_le_mul_L2 {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} {M : ℝ} (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M)
    {f : X → ℝ} (hf : MemLp f 2 μ) (x : X) :
    |kernelIntegral μ K f x| ≤ M * Real.sqrt (∫ y, (f y) ^ 2 ∂μ) := by
  have h1 : |kernelIntegral μ K f x| ≤ ∫ y, M * |f y| ∂μ :=
    abs_integral_le_integral_abs.trans <|
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        ((hf.integrable one_le_two).abs.const_mul M)
        (Filter.Eventually.of_forall fun y => by
          dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK_le x y) (abs_nonneg _))
  rw [integral_const_mul] at h1
  have h2 : ∫ y, |f y| ∂μ ≤ Real.sqrt (∫ y, (f y) ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]
    exact Real.sqrt_le_sqrt (sq_integral_abs_le_integral_sq hf)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)

omit [SecondCountableTopology X] in
theorem memLp_of_continuous_compact {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → ℝ} (hg : Continuous g) : MemLp g 2 μ := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => hB x (Set.mem_univ _))

theorem kernelOpC_L2_sq_bound {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M) (f : C(X, ℝ)) :
    ∫ x, (kernelOpC μ K hK f x) ^ 2 ∂μ ≤ M ^ 2 * ∫ x, (f x) ^ 2 ∂μ := by
  have hpt : ∀ x, (kernelOpC μ K hK f x) ^ 2 ≤ M ^ 2 * ∫ y, (f y) ^ 2 ∂μ := fun x => by
    have hab := kernelIntegral_abs_le_mul_L2 hM hK_le (memLp_of_continuous_compact (μ := μ) f.continuous) x
    have hsq : (kernelOpC μ K hK f x) ^ 2 ≤ (M * Real.sqrt (∫ y, (f y) ^ 2 ∂μ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  calc ∫ x, (kernelOpC μ K hK f x) ^ 2 ∂μ
      ≤ ∫ _x, M ^ 2 * ∫ y, (f y) ^ 2 ∂μ ∂μ :=
        integral_mono (integrable_of_continuous_compact ((kernelOpC μ K hK f).continuous.pow 2))
          (integrable_const _) hpt
    _ = M ^ 2 * ∫ y, (f y) ^ 2 ∂μ := by simp

private def kernelOpL2Fun (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2)) (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_of_continuous_compact (μ := μ)
    (continuous_kernelIntegral hK ((Lp.memLp f).integrable one_le_two))).toLp (kernelIntegral μ K f)

private lemma kernelOpL2Fun_coeFn {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2)) (f : Lp ℝ 2 μ) :
    (kernelOpL2Fun μ K hK f : X → ℝ) =ᵐ[μ] kernelIntegral μ K f := MemLp.coeFn_toLp _

private theorem kernelOpL2Fun_norm_le {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M) (f : Lp ℝ 2 μ) :
    ‖kernelOpL2Fun μ K hK f‖ ≤ M * ‖f‖ := by
  have hf2 : ‖f‖ ^ 2 = ∫ y, (f y) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [sq])
  have hsq : ‖kernelOpL2Fun μ K hK f‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hpt : ∀ x, (kernelIntegral μ K f x) ^ 2 ≤ (M * ‖f‖) ^ 2 := fun x => by
      have hab := kernelIntegral_abs_le_mul_L2 hM hK_le (Lp.memLp f) x
      rw [← hf2, Real.sqrt_sq (norm_nonneg f)] at hab
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    calc ∫ x, ⟪(kernelOpL2Fun μ K hK f) x, (kernelOpL2Fun μ K hK f) x⟫_ℝ ∂μ
        = ∫ x, (kernelIntegral μ K f x) ^ 2 ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [kernelOpL2Fun_coeFn hK f] with x hx; rw [hx]; simp [sq]
      _ ≤ ∫ _x, (M * ‖f‖) ^ 2 ∂μ :=
            integral_mono (integrable_of_continuous_compact
              ((continuous_kernelIntegral hK ((Lp.memLp f).integrable one_le_two)).pow 2))
              (integrable_const _) hpt
      _ = (M * ‖f‖) ^ 2 := by simp
  nlinarith [norm_nonneg (kernelOpL2Fun μ K hK f), mul_nonneg hM (norm_nonneg f)]

/-- Bounded linear integral operator on `Lp ℝ 2 μ` induced by a continuous kernel `K` with `|K| ≤ M`. -/
def kernelOpL2 (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X → X → ℝ) (hK : Continuous (fun p : X × X => K p.1 p.2))
    (M : ℝ) (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := kernelOpL2Fun μ K hK
      map_add' := fun f₁ f₂ => by
        apply Lp.ext_iff.mpr
        filter_upwards [kernelOpL2Fun_coeFn hK (f₁ + f₂), kernelOpL2Fun_coeFn hK f₁,
          kernelOpL2Fun_coeFn hK f₂,
          Lp.coeFn_add (kernelOpL2Fun μ K hK f₁) (kernelOpL2Fun μ K hK f₂)] with x hx hx1 hx2 hadd
        rw [hx, hadd, Pi.add_apply, hx1, hx2]
        have hKx : Continuous (fun y => K x y) := hK.comp (continuous_const.prodMk continuous_id)
        obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hKx.continuousOn
        have hint : ∀ u : Lp ℝ 2 μ, Integrable (fun y => K x y * u y) μ := fun u =>
          ((Lp.memLp u).integrable one_le_two).bdd_mul hKx.aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => hB y (Set.mem_univ _))
        change ∫ y, K x y * (f₁ + f₂) y ∂μ = (∫ y, K x y * f₁ y ∂μ) + ∫ y, K x y * f₂ y ∂μ
        rw [← integral_add (hint f₁) (hint f₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with y hy; rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext_iff.mpr
        filter_upwards [kernelOpL2Fun_coeFn hK (c • f), kernelOpL2Fun_coeFn hK f,
          Lp.coeFn_smul c (kernelOpL2Fun μ K hK f)] with x hx hx1 hsmul
        rw [hx, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx1]
        change ∫ y, K x y * (c • f) y ∂μ = c * ∫ y, K x y * f y ∂μ
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy; rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    M (kernelOpL2Fun_norm_le hK hM hK_le)

theorem kernelOpL2_coeFn {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M) (f : Lp ℝ 2 μ) :
    (kernelOpL2 μ K hK M hM hK_le f : X → ℝ) =ᵐ[μ] kernelIntegral μ K f := kernelOpL2Fun_coeFn hK f
theorem kernelOpL2_norm_le {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M) (f : Lp ℝ 2 μ) :
    ‖kernelOpL2 μ K hK M hM hK_le f‖ ≤ M * ‖f‖ := kernelOpL2Fun_norm_le hK hM hK_le f
theorem kernelOpL2_opNorm_le {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M) :
    ‖kernelOpL2 μ K hK M hM hK_le‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (kernelOpL2_norm_le hK hM hK_le)

theorem kernelOpL2_symm {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    (hK_symm : ∀ x y, K x y = K y x) {M : ℝ} (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M)
    (f g : Lp ℝ 2 μ) :
    ⟪f, kernelOpL2 μ K hK M hM hK_le g⟫_ℝ = ⟪kernelOpL2 μ K hK M hM hK_le f, g⟫_ℝ := by
  have hint_prod : Integrable (fun p : X × X => f p.1 * K p.1 p.2 * g p.2) (μ.prod μ) := by
    have hfg : Integrable (fun p : X × X => f p.1 * g p.2) (μ.prod μ) :=
      ((Lp.memLp f).integrable one_le_two).mul_prod ((Lp.memLp g).integrable one_le_two)
    rw [show (fun p : X × X => f p.1 * K p.1 p.2 * g p.2) = fun p => K p.1 p.2 * (f p.1 * g p.2)
      from funext fun p => by ring]
    exact hfg.bdd_mul hK.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by simpa [Real.norm_eq_abs] using hK_le p.1 p.2)
  have hL : ⟪f, kernelOpL2 μ K hK M hM hK_le g⟫_ℝ = ∫ x, ∫ y, f x * K x y * g y ∂μ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [kernelOpL2_coeFn hK hM hK_le g] with x hx
    rw [hx, RCLike.inner_apply]; simp only [conj_trivial, mul_comm, kernelIntegral]
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have hR : ⟪kernelOpL2 μ K hK M hM hK_le f, g⟫_ℝ = ∫ y, ∫ x, f x * K x y * g y ∂μ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [kernelOpL2_coeFn hK hM hK_le f] with y hy
    rw [hy, RCLike.inner_apply]; simp only [conj_trivial, mul_comm, kernelIntegral]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hK_symm y x]; ring)
  rw [hL, hR, integral_integral_swap hint_prod]

theorem kernelOpL2_toLp_eq {μ : Measure X} [IsProbabilityMeasure μ]
    {K : X → X → ℝ} (hK : Continuous (fun p : X × X => K p.1 p.2))
    {M : ℝ} (hM : 0 ≤ M) (hK_le : ∀ x y, |K x y| ≤ M) (f : C(X, ℝ)) :
    kernelOpL2 μ K hK M hM hK_le (ContinuousMap.toLp 2 μ ℝ f) =
      ContinuousMap.toLp 2 μ ℝ (kernelOpC μ K hK f) := by
  apply Lp.ext_iff.mpr
  filter_upwards [kernelOpL2_coeFn hK hM hK_le (ContinuousMap.toLp 2 μ ℝ f),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (kernelOpC μ K hK f)] with x hx1 hx2
  rw [hx1, hx2, kernelOpC_apply, kernelIntegral]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) f] with y hy; rw [hy]

end GeneralKernelOperator

/-! ### 4. 4D `SU(2)` Wilson Lattice Transfer Operator on `C` and `Lp ℝ 2` -/

section WilsonTransferOperator
variable {Lx Ly Lz : ℕ}

/-- 4D `SU(2)` Wilson lattice transfer operator on continuous 3D spatial link observables. -/
def transferOp3D (β : ℝ) : C(SpatialConfig3D Lx Ly Lz, ℝ) →ₗ[ℝ] C(SpatialConfig3D Lx Ly Lz, ℝ) :=
  kernelOpC (spatialHaar3D Lx Ly Lz) (wilsonKernel3D β) (continuous_wilsonKernel3D β)

/-- 4D `SU(2)` Wilson lattice transfer operator as a bounded linear operator on `Lp ℝ 2`. -/
def transferOpL2_3D (β : ℝ) :
    Lp ℝ 2 (spatialHaar3D Lx Ly Lz) →L[ℝ] Lp ℝ 2 (spatialHaar3D Lx Ly Lz) :=
  kernelOpL2 (spatialHaar3D Lx Ly Lz) (wilsonKernel3D β) (continuous_wilsonKernel3D β)
    (wilsonKernelMax β Lx Ly Lz) (wilsonKernelMax_pos β Lx Ly Lz).le
    (fun U V => by
      rw [abs_of_pos (lt_of_lt_of_le (wilsonKernelMin_pos β Lx Ly Lz)
        (wilsonKernelMin_le_wilsonKernel3D β U V))]
      exact wilsonKernel3D_le_wilsonKernelMax β U V)

@[simp]
theorem transferOp3D_apply (β : ℝ) (f : C(SpatialConfig3D Lx Ly Lz, ℝ)) (U : SpatialConfig3D Lx Ly Lz) :
    transferOp3D β f U = ∫ V, wilsonKernel3D β U V * f V ∂(spatialHaar3D Lx Ly Lz) := rfl

theorem transferOp3D_symm (β : ℝ) (f g : C(SpatialConfig3D Lx Ly Lz, ℝ)) :
    ∫ U, f U * transferOp3D β g U ∂(spatialHaar3D Lx Ly Lz) = ∫ U, transferOp3D β f U * g U ∂(spatialHaar3D Lx Ly Lz) :=
  kernelOpC_symm (continuous_wilsonKernel3D β) (wilsonKernel3D_symm β) f g
theorem transferOp3D_pos_def {β : ℝ} (hβ : 0 ≤ β) (f : C(SpatialConfig3D Lx Ly Lz, ℝ)) :
    0 ≤ ∫ U, f U * transferOp3D β f U ∂(spatialHaar3D Lx Ly Lz) := by
  have heq : (∫ U, f U * transferOp3D β f U ∂(spatialHaar3D Lx Ly Lz)) =
      ∫ U, ∫ V, f U * wilsonKernel3D β U V * f V ∂(spatialHaar3D Lx Ly Lz) ∂(spatialHaar3D Lx Ly Lz) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [transferOp3D_apply, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun V => by ring)
  rw [heq]; exact wilsonKernel3D_pos_def hβ f.continuous
theorem transferOp3D_L2_sq_bound (β : ℝ) (f : C(SpatialConfig3D Lx Ly Lz, ℝ)) :
    ∫ U, (transferOp3D β f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz) ≤
      (wilsonKernelMax β Lx Ly Lz) ^ 2 * ∫ U, (f U) ^ 2 ∂(spatialHaar3D Lx Ly Lz) :=
  kernelOpC_L2_sq_bound (continuous_wilsonKernel3D β) (wilsonKernelMax_pos β Lx Ly Lz).le
    (fun U V => by
      rw [abs_of_pos (lt_of_lt_of_le (wilsonKernelMin_pos β Lx Ly Lz) (wilsonKernelMin_le_wilsonKernel3D β U V))]
      exact wilsonKernel3D_le_wilsonKernelMax β U V) f
theorem transferOpL2_3D_symm (β : ℝ) (f g : Lp ℝ 2 (spatialHaar3D Lx Ly Lz)) :
    ⟪f, transferOpL2_3D β g⟫_ℝ = ⟪transferOpL2_3D β f, g⟫_ℝ :=
  kernelOpL2_symm (continuous_wilsonKernel3D β) (wilsonKernel3D_symm β) _ _ f g
theorem transferOpL2_3D_norm_le (β : ℝ) (f : Lp ℝ 2 (spatialHaar3D Lx Ly Lz)) :
    ‖transferOpL2_3D β f‖ ≤ wilsonKernelMax β Lx Ly Lz * ‖f‖ := kernelOpL2_norm_le _ _ _ f
theorem transferOpL2_3D_opNorm_le (β : ℝ) :
    ‖transferOpL2_3D (Lx := Lx) (Ly := Ly) (Lz := Lz) β‖ ≤ wilsonKernelMax β Lx Ly Lz := kernelOpL2_opNorm_le _ _ _
theorem transferOpL2_3D_toLp_eq (β : ℝ) (f : C(SpatialConfig3D Lx Ly Lz, ℝ)) :
    transferOpL2_3D β (ContinuousMap.toLp 2 (spatialHaar3D Lx Ly Lz) ℝ f) =
      ContinuousMap.toLp 2 (spatialHaar3D Lx Ly Lz) ℝ (transferOp3D β f) := kernelOpL2_toLp_eq _ _ _ f

/-- **Positive-Semidefiniteness of `transferOpL2_3D β` on `Lp ℝ 2`** for every `β ≥ 0`. -/
theorem transferOpL2_3D_pos_def {β : ℝ} (hβ : 0 ≤ β) (f : Lp ℝ 2 (spatialHaar3D Lx Ly Lz)) :
    0 ≤ ⟪f, transferOpL2_3D β f⟫_ℝ := by
  have hclosed : IsClosed {u : Lp ℝ 2 (spatialHaar3D Lx Ly Lz) | 0 ≤ ⟪u, transferOpL2_3D β u⟫_ℝ} :=
    isClosed_le continuous_const (continuous_id.inner (transferOpL2_3D β).continuous)
  have hdense : DenseRange (ContinuousMap.toLp 2 (spatialHaar3D Lx Ly Lz) ℝ) :=
    ContinuousMap.toLp_denseRange ℝ (spatialHaar3D Lx Ly Lz) ℝ (by norm_num)
  refine hclosed.closure_subset_iff.mpr ?_ (hdense f)
  rintro _ ⟨g, rfl⟩
  change 0 ≤ ⟪ContinuousMap.toLp 2 (spatialHaar3D Lx Ly Lz) ℝ g,
    transferOpL2_3D β (ContinuousMap.toLp 2 (spatialHaar3D Lx Ly Lz) ℝ g)⟫_ℝ
  rw [transferOpL2_3D_toLp_eq, L2.inner_def]
  have heq : (∫ U, ⟪(ContinuousMap.toLp 2 (spatialHaar3D Lx Ly Lz) ℝ g) U,
      (ContinuousMap.toLp 2 (spatialHaar3D Lx Ly Lz) ℝ (transferOp3D β g)) U⟫_ℝ
      ∂(spatialHaar3D Lx Ly Lz)) =
      ∫ U, g U * transferOp3D β g U ∂(spatialHaar3D Lx Ly Lz) := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := spatialHaar3D Lx Ly Lz) (𝕜 := ℝ) g,
      ContinuousMap.coeFn_toLp (p := 2) (μ := spatialHaar3D Lx Ly Lz) (𝕜 := ℝ) (transferOp3D β g)] with U h1 h2
    rw [h1, h2, RCLike.inner_apply]; simp [mul_comm]
  rw [heq]; exact transferOp3D_pos_def hβ g

end WilsonTransferOperator

end
end EverythingIsALie.LatticeGauge.SU2D4
