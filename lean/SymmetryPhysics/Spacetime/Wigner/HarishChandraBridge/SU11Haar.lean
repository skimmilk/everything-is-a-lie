/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SU11MultiplicityOne
import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.MatrixGroupGarding
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# `SU(1, 1)` Haar Measure, Right-`U(1)` Invariance & Smooth 1-Parameter Subgroups

1. Proves `SU11` embeds as a closed subgroup of `Mat2 := Fin 2 → Fin 2 → ℂ`, hence is locally
   compact, second-countable, and Hausdorff.
2. Equips `SU11` with its left-invariant Borel Haar measure `su11Haar` and proves right-`U(1)`
   invariance (`su11Haar_map_mul_right_rot`) via the complex-conjugation automorphism `su11Conj`
   (`su11Conj (su11Rot θ) = (su11Rot θ)⁻¹`) and Haar uniqueness.
3. Establishes the three smooth 1-parameter subgroups `su11Rot`, `su11Boost`, `su11BoostY` of
   `SU(1, 1)` together with their tangent matrices `su11MatRot`, `su11MatB1`, `su11MatB2` in `Mat2`
   and exact `𝔰𝔲(1, 1)` matrix commutator relations.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix ENNReal ContDiff
noncomputable section

/-! ### Section 1: Closed Embedding, Locally Compact Instances & `SU(1, 1)` Haar Measure -/

lemma isClosedEmbedding_su11ToMat2 : Topology.IsClosedEmbedding (fun g : SU11 => matOfSL2C g.1) := by
  have hclosed : IsClosed (SU11 : Set SL2C) := by
    have he (r c : Fin 2) : Continuous fun A : SL2C => A.1 r c :=
      (continuous_apply c).comp ((continuous_apply r).comp isClosedEmbedding_matOfSL2C.continuous)
    have hmul : Continuous fun A : SL2C => A.1 * etaSU11 * A.1ᴴ :=
      continuous_pi fun i => continuous_pi fun j => by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        refine ((((he i 0).mul continuous_const).add ((he i 1).mul continuous_const)).mul
          (Complex.continuous_conj.comp (he j 0))).add
          ((((he i 0).mul continuous_const).add ((he i 1).mul continuous_const)).mul
          (Complex.continuous_conj.comp (he j 1)))
    exact isClosed_eq hmul continuous_const
  have hsub : Topology.IsClosedEmbedding (Subtype.val : SU11 → SL2C) :=
    ⟨Topology.IsEmbedding.subtypeVal, by rw [Subtype.range_coe]; exact hclosed⟩
  exact isClosedEmbedding_matOfSL2C.comp hsub

namespace SU11HaarScope

scoped instance instLocallyCompactSpaceSU11 : LocallyCompactSpace SU11 :=
  isClosedEmbedding_su11ToMat2.locallyCompactSpace

scoped instance instSecondCountableSU11 : SecondCountableTopology SU11 :=
  isClosedEmbedding_su11ToMat2.isInducing.secondCountableTopology

scoped instance instMeasurableSpaceSU11 : MeasurableSpace SU11 := borel SU11
scoped instance instBorelSpaceSU11 : BorelSpace SU11 := ⟨rfl⟩

/-- A fixed compact neighborhood of `1 : SU11` used to normalize `su11Haar`. -/
def su11PosCompact : TopologicalSpace.PositiveCompacts SU11 :=
  let h := exists_compact_mem_nhds (1 : SU11)
  ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩,
    ⟨1, mem_interior_iff_mem_nhds.mpr (Classical.choose_spec h).2⟩⟩

/-- Left-invariant Borel Haar measure on `SU(1, 1)`. -/
def su11Haar : Measure SU11 := Measure.haarMeasure su11PosCompact

scoped instance instIsHaarMeasureSU11 : Measure.IsHaarMeasure su11Haar :=
  Measure.isHaarMeasure_haarMeasure su11PosCompact

private lemma isHaarMeasure_map_homeo (f : SU11 ≃ₜ SU11)
    (hleft : (Measure.map f su11Haar).IsMulLeftInvariant) :
    Measure.IsHaarMeasure (Measure.map f su11Haar) := by
  have hlf : IsLocallyFiniteMeasure (Measure.map f su11Haar) := ⟨fun x => by
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (f.symm x)
    refine ⟨f.symm ⁻¹' K, f.symm.continuous.continuousAt.preimage_mem_nhds hK_nhds, ?_⟩
    have hpre : f ⁻¹' (f.symm ⁻¹' K) = K := by ext y; simp
    have hcl : MeasurableSet (f.symm ⁻¹' K) := hK_comp.isClosed.preimage f.symm.continuous |>.measurableSet
    rw [Measure.map_apply f.continuous.measurable hcl, hpre]
    exact hK_comp.measure_lt_top⟩
  have hop : (Measure.map f su11Haar).IsOpenPosMeasure := ⟨fun U hU hne => by
    rw [Measure.map_apply f.continuous.measurable hU.measurableSet]
    obtain ⟨y, hy⟩ := hne
    exact ((hU.preimage f.continuous).measure_pos su11Haar ⟨f.symm y, by simpa using hy⟩).ne'⟩
  exact ⟨⟩

lemma continuous_su11Conj : Continuous (su11Conj : SU11 → SU11) :=
  continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_conj.comp ((continuous_apply j).comp ((continuous_apply i).comp
      isClosedEmbedding_su11ToMat2.continuous))

lemma su11Conj_rot (θ : ℝ) : su11Conj (su11Rot θ) = (su11Rot θ)⁻¹ := by
  have h1 : (su11Rot θ)⁻¹ = su11Rot (-θ) :=
    (eq_inv_of_mul_eq_one_right (by rw [← su11Rot_add, add_neg_cancel, su11Rot_zero])).symm
  rw [h1]
  apply su11_ext_top_row
  · have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    change starRingEnd ℂ (Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) = Complex.exp ((((-θ) / 2 : ℝ) : ℂ) * I)
    rw [← Complex.exp_conj]; congr 1; simp [neg_div, h2]
  · change starRingEnd ℂ (0 : ℂ) = 0; simp

/-- **Right-`U(1)` Invariance of `su11Haar`:**
`Measure.map (· * su11Rot θ) su11Haar = su11Haar` for every `θ : ℝ`. -/
theorem su11Haar_map_mul_right_rot (θ : ℝ) :
    Measure.map (· * su11Rot θ) su11Haar = su11Haar := by
  have hscale (g : SU11) :
      Measure.map (· * g) su11Haar = (Measure.map (· * g) su11Haar su11PosCompact) • su11Haar := by
    have hleft : (Measure.map (· * g) su11Haar).IsMulLeftInvariant := ⟨fun h => by
      rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable,
        show (fun x : SU11 => h * x) ∘ (fun x : SU11 => x * g) = (fun x => x * g) ∘ (fun x => h * x) from
          funext fun x => (mul_assoc h x g).symm,
        ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
    have : Measure.IsHaarMeasure (Measure.map (· * g) su11Haar) :=
      isHaarMeasure_map_homeo (Homeomorph.mulRight g) hleft
    exact Measure.haarMeasure_unique (Measure.map (· * g) su11Haar) su11PosCompact
  have hconj_haar : Measure.IsHaarMeasure (Measure.map (su11Conj : SU11 → SU11) su11Haar) := by
    have hleft : (Measure.map (su11Conj : SU11 → SU11) su11Haar).IsMulLeftInvariant := ⟨fun h => by
      rw [Measure.map_map (continuous_const_mul h).measurable continuous_su11Conj.measurable,
        show (fun x : SU11 => h * x) ∘ (su11Conj : SU11 → SU11) =
            (su11Conj : SU11 → SU11) ∘ (fun x => su11Conj.symm h * x) from
          funext fun x => by simp [map_mul],
        ← Measure.map_map continuous_su11Conj.measurable (continuous_const_mul _).measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
    exact isHaarMeasure_map_homeo ⟨su11Conj.toEquiv, continuous_su11Conj, continuous_su11Conj⟩ hleft
  have hconj_scale :
      Measure.map (su11Conj : SU11 → SU11) su11Haar =
        (Measure.map (su11Conj : SU11 → SU11) su11Haar su11PosCompact) • su11Haar :=
    Measure.haarMeasure_unique (Measure.map (su11Conj : SU11 → SU11) su11Haar) su11PosCompact
  set c : ℝ≥0∞ := Measure.map (· * su11Rot θ) su11Haar su11PosCompact
  set c' : ℝ≥0∞ := Measure.map (· * (su11Rot θ)⁻¹) su11Haar su11PosCompact
  set α : ℝ≥0∞ := Measure.map (su11Conj : SU11 → SU11) su11Haar su11PosCompact
  have hK1 : su11Haar su11PosCompact = 1 := Measure.haarMeasure_self
  have hprod : c' * c = 1 := by
    have hcomp : Measure.map (· * (su11Rot θ)⁻¹) (Measure.map (· * su11Rot θ) su11Haar) = su11Haar := by
      rw [Measure.map_map (continuous_mul_const _).measurable (continuous_mul_const _).measurable]
      simp [Function.comp_def]
    rw [hscale (su11Rot θ), Measure.map_smul, hscale (su11Rot θ)⁻¹, smul_smul] at hcomp
    have heval := congr_arg (fun μ : Measure SU11 => μ su11PosCompact) hcomp
    simp only [Measure.smul_apply, smul_eq_mul, hK1, mul_one] at heval
    rwa [mul_comm] at heval
  have hconj_eq : c' * α = α * c := by
    have h1 : Measure.map (· * (su11Rot θ)⁻¹) (Measure.map (su11Conj : SU11 → SU11) su11Haar) =
        Measure.map (su11Conj : SU11 → SU11) (Measure.map (· * su11Rot θ) su11Haar) := by
      rw [Measure.map_map (continuous_mul_const _).measurable continuous_su11Conj.measurable,
        Measure.map_map continuous_su11Conj.measurable (continuous_mul_const _).measurable]
      congr 1; funext x; simp [map_mul, su11Conj_rot]
    rw [hconj_scale, hscale (su11Rot θ), Measure.map_smul, Measure.map_smul,
      hscale (su11Rot θ)⁻¹, hconj_scale, smul_smul, smul_smul] at h1
    have heval := congr_arg (fun μ : Measure SU11 => μ su11PosCompact) h1
    simp only [Measure.smul_apply, smul_eq_mul, hK1, mul_one] at heval
    change α * c' = c * α at heval; rw [mul_comm, heval, mul_comm]
  have hα_ne0 : α ≠ 0 :=
    ((isOpen_interior.measure_pos (Measure.map (su11Conj : SU11 → SU11) su11Haar)
      su11PosCompact.interior_nonempty).trans_le (measure_mono interior_subset)).ne'
  have hα_top : α ≠ ⊤ := su11PosCompact.isCompact'.measure_lt_top.ne
  have hcc' : c' = c := by
    rw [mul_comm c' α] at hconj_eq
    exact (ENNReal.mul_right_inj hα_ne0 hα_top).mp hconj_eq
  rw [hcc'] at hprod
  have hc1 : c = 1 := by
    have hc_ne0 : c ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
    have hc_top : c ≠ ⊤ := fun ht => by rw [ht, ENNReal.top_mul_top] at hprod; exact ENNReal.top_ne_one hprod
    have hto : c.toReal * c.toReal = 1 := by
      rw [← ENNReal.toReal_mul, hprod, ENNReal.toReal_one]
    have hto1 : c.toReal = 1 := by nlinarith [ENNReal.toReal_nonneg (a := c)]
    rw [← ENNReal.ofReal_toReal hc_top, hto1, ENNReal.ofReal_one]
  rw [hscale (su11Rot θ), show Measure.map (· * su11Rot θ) su11Haar su11PosCompact = c from rfl, hc1, one_smul]

end SU11HaarScope

/-! ### Section 2: Three Smooth 1-Parameter Subgroups & `𝔰𝔲(1, 1)` Tangent Matrices -/

/-- Second hyperbolic boost subgroup `su11BoostY t = su11Rot (π/2) * su11Boost t * su11Rot (-π/2)`. -/
def su11BoostY (t : ℝ) : SU11 :=
  su11Rot (Real.pi / 2) * su11Boost t * su11Rot (-(Real.pi / 2))

lemma su11Boost_zero : su11Boost 0 = 1 := by
  apply su11_ext_top_row <;> simp [su11Boost]

lemma su11Boost_add (s t : ℝ) : su11Boost (s + t) = su11Boost s * su11Boost t := by
  apply su11_ext_top_row
  · change (su11Boost (s + t)).1.1 0 0 = ((su11Boost s).1.1 * (su11Boost t).1.1) 0 0
    simp only [su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.cosh_add]; push_cast; ring
  · change (su11Boost (s + t)).1.1 0 1 = ((su11Boost s).1.1 * (su11Boost t).1.1) 0 1
    simp only [su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.sinh_add]; push_cast; ring

lemma su11BoostY_zero : su11BoostY 0 = 1 := by
  simp [su11BoostY, su11Boost_zero, ← su11Rot_add, su11Rot_zero]

lemma su11BoostY_add (s t : ℝ) : su11BoostY (s + t) = su11BoostY s * su11BoostY t := by
  simp only [su11BoostY, su11Boost_add]
  have hinv : su11Rot (-(Real.pi / 2)) * su11Rot (Real.pi / 2) = 1 := by
    rw [← su11Rot_add, neg_add_cancel, su11Rot_zero]
  calc su11Rot (Real.pi / 2) * (su11Boost s * su11Boost t) * su11Rot (-(Real.pi / 2))
      = su11Rot (Real.pi / 2) * su11Boost s * (su11Rot (-(Real.pi / 2)) * su11Rot (Real.pi / 2)) *
          su11Boost t * su11Rot (-(Real.pi / 2)) := by rw [hinv]; group
    _ = _ := by group

lemma su11BoostY_top_row (t : ℝ) :
    (su11BoostY t).1.1 0 0 = ((Real.cosh t : ℝ) : ℂ) ∧
    (su11BoostY t).1.1 0 1 = I * ((Real.sinh t : ℝ) : ℂ) := by
  have hexp_pos : Complex.exp (((Real.pi / 2 / 2 : ℝ) : ℂ) * I) *
      Complex.exp (((-(Real.pi / 2) / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; convert Complex.exp_zero; push_cast; ring
  have hexp_sq : Complex.exp (((Real.pi / 2 / 2 : ℝ) : ℂ) * I) *
      Complex.exp (((-(-(Real.pi / 2) / 2) : ℝ) : ℂ) * I) = I := by
    rw [← Complex.exp_add]
    have he : (((Real.pi / 2 / 2 : ℝ) : ℂ) * I + ((-(-(Real.pi / 2) / 2) : ℝ) : ℂ) * I) =
        (Real.pi : ℂ) / 2 * I := by push_cast; ring
    rw [he, Complex.exp_pi_div_two_mul_I]
  constructor
  · change ((su11Rot (Real.pi / 2)).1.1 * (su11Boost t).1.1 * (su11Rot (-(Real.pi / 2))).1.1) 0 0 = _
    simp only [su11Rot, su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero]
    calc Complex.exp (((Real.pi / 2 / 2 : ℝ) : ℂ) * I) * ((Real.cosh t : ℝ) : ℂ) *
            Complex.exp (((-(Real.pi / 2) / 2 : ℝ) : ℂ) * I)
        = (Complex.exp (((Real.pi / 2 / 2 : ℝ) : ℂ) * I) *
            Complex.exp (((-(Real.pi / 2) / 2 : ℝ) : ℂ) * I)) * ((Real.cosh t : ℝ) : ℂ) := by ring
      _ = ((Real.cosh t : ℝ) : ℂ) := by rw [hexp_pos, one_mul]
  · change ((su11Rot (Real.pi / 2)).1.1 * (su11Boost t).1.1 * (su11Rot (-(Real.pi / 2))).1.1) 0 1 = _
    simp only [su11Rot, su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    calc Complex.exp (((Real.pi / 2 / 2 : ℝ) : ℂ) * I) * ((Real.sinh t : ℝ) : ℂ) *
            Complex.exp (((-(-(Real.pi / 2) / 2) : ℝ) : ℂ) * I)
        = (Complex.exp (((Real.pi / 2 / 2 : ℝ) : ℂ) * I) *
            Complex.exp (((-(-(Real.pi / 2) / 2) : ℝ) : ℂ) * I)) * ((Real.sinh t : ℝ) : ℂ) := by ring
      _ = I * ((Real.sinh t : ℝ) : ℂ) := by rw [hexp_sq]

/-- Tangent matrix of `su11Rot` at `0`: `diag(i/2, -i/2)`. -/
def su11MatRot : Mat2 := fun i j =>
  match i, j with
  | 0, 0 => (1 / 2 : ℂ) * I
  | 1, 1 => -(1 / 2 : ℂ) * I
  | _, _ => 0

/-- Tangent matrix of `su11Boost` at `0`: `[[0, 1], [1, 0]]`. -/
def su11MatB1 : Mat2 := fun i j =>
  match i, j with
  | 0, 1 => 1
  | 1, 0 => 1
  | _, _ => 0

/-- Tangent matrix of `su11BoostY` at `0`: `[[0, i], [-i, 0]]`. -/
def su11MatB2 : Mat2 := fun i j =>
  match i, j with
  | 0, 1 => I
  | 1, 0 => -I
  | _, _ => 0

lemma su11Rot_unitary (θ : ℝ) :
    matMul (matOfSL2C (su11Rot θ).1) (matAdj (matOfSL2C (su11Rot θ).1)) = matOne := by
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matMul, matAdj, matOfSL2C, matOne, su11Rot, ← Complex.exp_conj, ← Complex.exp_add, h2]

lemma matComm_su11MatRot_B1 : matComm su11MatRot su11MatB1 = su11MatB2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matComm, matMul, su11MatRot, su11MatB1, su11MatB2] <;> ring

lemma matComm_su11MatRot_B2 : matComm su11MatRot su11MatB2 = (-1 : ℝ) • su11MatB1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matComm, matMul, su11MatRot, su11MatB1, su11MatB2] <;> ring_nf <;> simp [Complex.I_sq]

lemma matComm_su11MatB1_B2 : matComm su11MatB1 su11MatB2 = (-4 : ℝ) • su11MatRot := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matComm, matMul, su11MatRot, su11MatB1, su11MatB2, Complex.real_smul] <;> ring

lemma su11Rot_contDiff : ContDiff ℝ ∞ (fun θ : ℝ => matOfSL2C (su11Rot θ).1) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · change ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2)).mul contDiff_const)
  · exact contDiff_const
  · exact contDiff_const
  · change ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (((-(θ / 2) : ℝ) : ℂ) * I)
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp (contDiff_id.div_const 2).neg).mul contDiff_const)

lemma su11Rot_hasDerivAt : HasDerivAt (fun θ : ℝ => matOfSL2C (su11Rot θ).1) su11MatRot 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun θ : ℝ => Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) ((1 / 2 : ℂ) * I) 0
    have h1 : HasDerivAt (fun θ : ℝ => ((θ / 2 : ℝ) : ℂ) * I) (((1 / 2 : ℝ) : ℂ) * I) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const 2).ofReal_comp).mul_const I
    simpa [Complex.exp_zero] using h1.cexp
  · exact hasDerivAt_const 0 (0 : ℂ)
  · exact hasDerivAt_const 0 (0 : ℂ)
  · change HasDerivAt (fun θ : ℝ => Complex.exp (((-(θ / 2) : ℝ) : ℂ) * I)) (-(1 / 2 : ℂ) * I) 0
    have h1 : HasDerivAt (fun θ : ℝ => ((-(θ / 2) : ℝ) : ℂ) * I) (((-(1 / 2) : ℝ) : ℂ) * I) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).div_const 2).neg).ofReal_comp).mul_const I
    simpa [Complex.exp_zero] using h1.cexp

private lemma contDiff_real_cosh : ContDiff ℝ ∞ Real.cosh := by
  have heq : Real.cosh = fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
  rw [heq]; exact (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma contDiff_real_sinh : ContDiff ℝ ∞ Real.sinh := by
  have heq : Real.sinh = fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
  rw [heq]; exact (Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div_const 2

private lemma hasDerivAt_real_cosh_zero : HasDerivAt Real.cosh 0 0 := by
  have heq : Real.cosh = fun t : ℝ => (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
  rw [heq]
  have h1 := ((Real.hasDerivAt_exp 0).add ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))).div_const 2
  simpa [Real.exp_zero] using h1

private lemma hasDerivAt_real_sinh_zero : HasDerivAt Real.sinh 1 0 := by
  have heq : Real.sinh = fun t : ℝ => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
  rw [heq]
  have h1 := ((Real.hasDerivAt_exp 0).sub ((Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg 0))).div_const 2
  simpa [Real.exp_zero] using h1

lemma su11Boost_contDiff : ContDiff ℝ ∞ (fun t : ℝ => matOfSL2C (su11Boost t).1) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_cosh
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_sinh
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_sinh
  · exact Complex.ofRealCLM.contDiff.comp contDiff_real_cosh

lemma su11Boost_hasDerivAt : HasDerivAt (fun t : ℝ => matOfSL2C (su11Boost t).1) su11MatB1 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun t : ℝ => ((Real.cosh t : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hasDerivAt_real_cosh_zero.ofReal_comp
  · change HasDerivAt (fun t : ℝ => ((Real.sinh t : ℝ) : ℂ)) 1 0
    simpa only [Complex.ofReal_one] using hasDerivAt_real_sinh_zero.ofReal_comp
  · change HasDerivAt (fun t : ℝ => ((Real.sinh t : ℝ) : ℂ)) 1 0
    simpa only [Complex.ofReal_one] using hasDerivAt_real_sinh_zero.ofReal_comp
  · change HasDerivAt (fun t : ℝ => ((Real.cosh t : ℝ) : ℂ)) 0 0
    simpa only [Complex.ofReal_zero] using hasDerivAt_real_cosh_zero.ofReal_comp

lemma su11BoostY_contDiff : ContDiff ℝ ∞ (fun t : ℝ => matOfSL2C (su11BoostY t).1) := by
  have heq : (fun t : ℝ => matOfSL2C (su11BoostY t).1) = fun t =>
      matMul (matMul (matOfSL2C (su11Rot (Real.pi / 2)).1) (matOfSL2C (su11Boost t).1))
        (matOfSL2C (su11Rot (-(Real.pi / 2))).1) :=
    funext fun t => by simp only [su11BoostY, Subgroup.coe_mul, matOfSL2C_mul]
  rw [heq]
  exact (matRightMulCLM _).contDiff.comp ((matLeftMulCLM _).contDiff.comp su11Boost_contDiff)

lemma su11BoostY_hasDerivAt : HasDerivAt (fun t : ℝ => matOfSL2C (su11BoostY t).1) su11MatB2 0 := by
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  have hent (t : ℝ) :
      (su11BoostY t).1.1 0 0 = ((Real.cosh t : ℝ) : ℂ) ∧
      (su11BoostY t).1.1 0 1 = I * ((Real.sinh t : ℝ) : ℂ) ∧
      (su11BoostY t).1.1 1 0 = -I * ((Real.sinh t : ℝ) : ℂ) ∧
      (su11BoostY t).1.1 1 1 = ((Real.cosh t : ℝ) : ℂ) := by
    obtain ⟨h00, h01⟩ := su11BoostY_top_row t
    refine ⟨h00, h01, ?_, ?_⟩
    · rw [(su11_entries_eq _).2, h01, star_mul', Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal, mul_comm]
    · rw [(su11_entries_eq _).1, h00, Complex.star_def, Complex.conj_ofReal]
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun t : ℝ => (su11BoostY t).1.1 0 0) 0 0
    simp_rw [(hent _).1]; simpa only [Complex.ofReal_zero] using hasDerivAt_real_cosh_zero.ofReal_comp
  · change HasDerivAt (fun t : ℝ => (su11BoostY t).1.1 0 1) I 0
    simp_rw [(hent _).2.1]
    simpa only [Complex.ofReal_one, mul_one] using hasDerivAt_real_sinh_zero.ofReal_comp.const_mul I
  · change HasDerivAt (fun t : ℝ => (su11BoostY t).1.1 1 0) (-I) 0
    simp_rw [(hent _).2.2.1]
    simpa only [Complex.ofReal_one, mul_one] using hasDerivAt_real_sinh_zero.ofReal_comp.const_mul (-I)
  · change HasDerivAt (fun t : ℝ => (su11BoostY t).1.1 1 1) 0 0
    simp_rw [(hent _).2.2.2]; simpa only [Complex.ofReal_zero] using hasDerivAt_real_cosh_zero.ofReal_comp

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
