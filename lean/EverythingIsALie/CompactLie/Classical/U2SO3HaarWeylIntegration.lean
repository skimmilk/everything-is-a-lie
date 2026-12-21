/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SU2HaarWeylIntegration
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Haar-Measure Weyl Integration and Character Orthogonality for `SO(3)` and `U(2)`

Constructs normalized bi-invariant Haar probability measures on compact `SO(3)` and rank-2 `U(2)`
via the surjective 2-to-1 Lie group homomorphisms `SU(2) → SO(3)` and `U(1) × SU(2) → U(2)`,
proves `Measure.IsHaarMeasure`, right-invariance, and Haar uniqueness, establishes maximal-torus
conjugacy, proves the exact Haar-measure Weyl integration formulas, and deduces Haar-measure Schur
character orthogonality for all integer-spin `SO(3)` and highest-weight `U(2)` representations.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal
open MeasureTheory Metric Set
noncomputable section

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Mat3R := Matrix (Fin 3) (Fin 3) ℝ
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
/-- Compact rotation group `SO(3)`. -/
abbrev CompactSO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
/-- Compact rank-2 unitary group `U(2)`. -/
abbrev CompactU2 := Matrix.unitaryGroup (Fin 2) ℂ

/-! ### 1. Pushforward Haar Measure Helpers and Topological/Borel Instances -/

private lemma haar_map_hom {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H] (μ : Measure G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    (φ : G →* H) (hφ : Continuous φ) (hsurj : Function.Surjective φ) :
    IsProbabilityMeasure (μ.map φ) ∧ Measure.IsMulLeftInvariant (μ.map φ) ∧
      Measure.IsMulRightInvariant (μ.map φ) ∧ Measure.IsHaarMeasure (μ.map φ) := by
  have hprob : IsProbabilityMeasure (μ.map φ) := ⟨by rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hL : Measure.IsMulLeftInvariant (μ.map φ) := ⟨fun h => by
    obtain ⟨g, rfl⟩ := hsurj h; rw [Measure.map_map (continuous_const_mul (φ g)).measurable hφ.measurable,
      show (fun x => φ g * x) ∘ (φ : G → H) = (φ : G → H) ∘ (fun x => g * x) from funext fun x => (map_mul φ g x).symm,
      ← Measure.map_map hφ.measurable (continuous_const_mul g).measurable, map_mul_left_eq_self]⟩
  have hR : Measure.IsMulRightInvariant (μ.map φ) := ⟨fun h => by
    obtain ⟨g, rfl⟩ := hsurj h; rw [Measure.map_map (continuous_mul_const (φ g)).measurable hφ.measurable,
      show (fun x => x * φ g) ∘ (φ : G → H) = (φ : G → H) ∘ (fun x => x * g) from funext fun x => (map_mul φ x g).symm,
      ← Measure.map_map hφ.measurable (continuous_mul_const g).measurable, map_mul_right_eq_self]⟩
  exact ⟨hprob, hL, hR, Measure.isHaarMeasure_of_isCompact_nonempty_interior (μ.map φ) Set.univ
    isCompact_univ (by simp [Set.univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])⟩
private lemma continuous_of_comp_compact_surj {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactSpace X] [T2Space Y] {φ : X → Y} (hφ : Continuous φ)
    (hsurj : Function.Surjective φ) {f : Y → Z} (hf : Continuous (f ∘ φ)) : Continuous f :=
  (hφ.isClosedMap.isQuotientMap hφ hsurj).continuous_iff.mpr hf

instance compactSpace_compactSO3 : CompactSpace CompactSO3 := by
  have hcl : IsClosed (CompactSO3 : Set Mat3R) := by
    have hO : IsClosed (Matrix.orthogonalGroup (Fin 3) ℝ : Set Mat3R) :=
      (Set.ext fun A => by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ (A := A) :
        (Matrix.orthogonalGroup (Fin 3) ℝ : Set Mat3R) = (fun A : Mat3R => A * star A) ⁻¹' {1}) ▸
        isClosed_singleton.preimage (continuous_id.mul continuous_star)
    exact (Set.ext fun _ => Matrix.mem_specialOrthogonalGroup_iff :
      (CompactSO3 : Set Mat3R) = (Matrix.orthogonalGroup (Fin 3) ℝ : Set Mat3R) ∩ (Matrix.det ⁻¹' {1})) ▸
      hO.inter (isClosed_singleton.preimage continuous_id.matrix_det)
  refine isCompact_iff_compactSpace.mp <| ((isCompact_univ_pi fun _ : Fin 3 => isCompact_univ_pi fun _ : Fin 3 =>
    isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset hcl) fun A hA i _ j _ => ?_
  have hdiag : ∑ k : Fin 3, (A i k) ^ 2 = 1 := by
    let M : Mat3R := A; have hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := hA.1
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM) i) i
    rw [Matrix.mul_apply] at h; simp_rw [Matrix.transpose_apply, ← sq] at h; simpa [M] using h
  have hle : (A i j) ^ 2 ≤ 1 := hdiag ▸ Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; nlinarith [sq_abs (A i j), abs_nonneg (A i j)]

instance instContinuousInvCompactSO3 : ContinuousInv CompactSO3 := ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩
instance instIsTopologicalGroupCompactSO3 : IsTopologicalGroup CompactSO3 where
instance instMeasurableSpaceCompactSO3 : MeasurableSpace CompactSO3 := borel CompactSO3
instance instBorelSpaceCompactSO3 : BorelSpace CompactSO3 := ⟨rfl⟩
instance instContinuousInvCompactU2 : ContinuousInv CompactU2 := ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩
instance instIsTopologicalGroupCompactU2 : IsTopologicalGroup CompactU2 where
instance instMeasurableSpaceCompactU2 : MeasurableSpace CompactU2 := borel CompactU2
instance instBorelSpaceCompactU2 : BorelSpace CompactU2 := ⟨rfl⟩
instance instMeasurableSpaceCircle : MeasurableSpace Circle := borel Circle
instance instBorelSpaceCircle : BorelSpace Circle := ⟨rfl⟩

/-! ### 2. The Double Cover `SU(2) → SO(3)` and `SO(3)` Haar-Measure Weyl Integration -/

/-- Standard `z`-axis rotation `rotZSO3 θ ∈ SO(3)`. -/
def rotZSO3 (θ : ℝ) : CompactSO3 :=
  ⟨Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]], by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ]
    refine ⟨?_, by rw [Matrix.det_fin_three]; simp; nlinarith [Real.sin_sq_add_cos_sq θ]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith [Real.sin_sq_add_cos_sq θ]⟩

private def quatRotMat (x : E4) : Mat3R :=
  Matrix.of ![![x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2, 2 * (x 2 * x 3 - x 0 * x 1), 2 * (x 0 * x 3 + x 1 * x 2)],
    ![2 * (x 0 * x 1 + x 2 * x 3), x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2, 2 * (x 1 * x 3 - x 0 * x 2)],
    ![2 * (x 1 * x 2 - x 0 * x 3), 2 * (x 0 * x 2 + x 1 * x 3), x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2]]
private lemma su2_coe_e4ToMat2 (U : CompactSU 2) : e4ToMat2 (mat2ToE4 U.1) = U.1 := congrArg Subtype.val (su2EquivS3.left_inv U)
private lemma su2_norm_sq_coords (U : CompactSU 2) :
    let x := mat2ToE4 U.1; x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  have h1 : ‖mat2ToE4 U.1‖ = 1 := mem_sphere_zero_iff_norm.mp (su2EquivS3 U).2
  have hsq : ‖mat2ToE4 U.1‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] using hsq
private lemma quatRotMat_mem_so3 {x : E4} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) : quatRotMat x ∈ CompactSO3 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ]
  have hsq : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 = 1 := by rw [hx]; norm_num
  have hcu : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 = 1 := by rw [hx]; norm_num
  refine ⟨?_, by rw [Matrix.det_fin_three]; simp [quatRotMat]; linear_combination hcu⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, quatRotMat] <;> first | (linear_combination hsq) | ring
private lemma quatRotMat_mul (U V : CompactSU 2) :
    quatRotMat (mat2ToE4 (U.1 * V.1)) = quatRotMat (mat2ToE4 U.1) * quatRotMat (mat2ToE4 V.1) := by
  set x := mat2ToE4 U.1; set y := mat2ToE4 V.1
  rw [show mat2ToE4 (U.1 * V.1) = mat2ToE4 (e4ToMat2 x * e4ToMat2 y) by rw [su2_coe_e4ToMat2 U, su2_coe_e4ToMat2 V]]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quatRotMat, mat2ToE4, e4ToMat2, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

/-- Surjective 2-to-1 double cover `SU(2) → SO(3)`. -/
def su2ToSO3 : CompactSU 2 →* CompactSO3 where
  toFun U := ⟨quatRotMat (mat2ToE4 U.1), quatRotMat_mem_so3 (su2_norm_sq_coords U)⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [quatRotMat, mat2ToE4]
  map_mul' U V := Subtype.ext (quatRotMat_mul U V)
lemma continuous_su2ToSO3 : Continuous su2ToSO3 := by
  have hc : ∀ k : Fin 4, Continuous fun U : CompactSU 2 => (mat2ToE4 U.1) k := fun k =>
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) k).comp (mat2ToE4.continuous_of_finiteDimensional.comp continuous_subtype_val)
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  fin_cases i <;> fin_cases j <;>
    first | exact (((h0.pow 2).sub (h1.pow 2)).add (h2.pow 2)).sub (h3.pow 2)
          | exact (((h0.pow 2).sub (h1.pow 2)).sub (h2.pow 2)).add (h3.pow 2)
          | exact (((h0.pow 2).add (h1.pow 2)).sub (h2.pow 2)).sub (h3.pow 2)
          | exact continuous_const.mul ((h2.mul h3).sub (h0.mul h1))
          | exact continuous_const.mul ((h0.mul h3).add (h1.mul h2))
          | exact continuous_const.mul ((h0.mul h1).add (h2.mul h3))
          | exact continuous_const.mul ((h1.mul h3).sub (h0.mul h2))
          | exact continuous_const.mul ((h1.mul h2).sub (h0.mul h3))
          | exact continuous_const.mul ((h0.mul h2).add (h1.mul h3))
lemma su2ToSO3_torus (θ : ℝ) : su2ToSO3 (su2Torus θ) = rotZSO3 (2 * θ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2ToSO3, quatRotMat, mat2ToE4, su2Torus, rotZSO3, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Real.cos_two_mul, Real.sin_two_mul] <;> nlinarith [Real.sin_sq_add_cos_sq θ]
lemma su2ToSO3_ker_iff (U : CompactSU 2) : su2ToSO3 U = 1 ↔ U = 1 ∨ U = su2NegOne :=
  ⟨fun h => by
    set x := mat2ToE4 U.1; have hx := su2_norm_sq_coords U
    have h22 : x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 = 1 := by simpa [su2ToSO3, quatRotMat, x] using congrFun (congrFun (congrArg Subtype.val h) 2) 2
    have h00 : x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 = 1 := by simpa [su2ToSO3, quatRotMat, x] using congrFun (congrFun (congrArg Subtype.val h) 0) 0
    have hx123 : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
    rcases mul_eq_zero.mp (show (x 0 - 1) * (x 0 + 1) = 0 by nlinarith) with h0 | h0
    · left; ext i j; rw [← su2_coe_e4ToMat2 U]; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [e4ToMat2, x, show x 0 = 1 by linarith, hx123.1, hx123.2.1, hx123.2.2]
    · right; ext i j; rw [← su2_coe_e4ToMat2 U]; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [e4ToMat2, su2NegOne, x, show x 0 = -1 by linarith, hx123.1, hx123.2.1, hx123.2.2],
   by rintro (rfl | rfl); · exact map_one su2ToSO3
      · rw [← su2Torus_pi, su2ToSO3_torus]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotZSO3, Real.cos_two_pi, Real.sin_two_pi]⟩
private lemma su2ToSO3_exists_col2 (w : Fin 3 → ℝ) (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1) :
    ∃ U : CompactSU 2, ∀ i : Fin 3, (su2ToSO3 U).1 i 2 = w i := by
  by_cases hneg : w 2 = -1
  · have hw01 : w 0 = 0 ∧ w 1 = 0 := ⟨by nlinarith, by nlinarith⟩; let x : E4 := WithLp.toLp 2 ![0, 0, 1, 0]
    let U : CompactSU 2 := s3ToSU2 ⟨x, mem_sphere_zero_iff_norm.mpr <| by rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_four]⟩
    exact ⟨U, fun i => by have hx : mat2ToE4 U.1 = x := congrArg Subtype.val (su2EquivS3.right_inv _); fin_cases i <;> simp [su2ToSO3, quatRotMat, hx, x, hw01.1, hw01.2, hneg]⟩
  · have hpos : 0 < 1 + w 2 := lt_of_le_of_ne (by nlinarith) (fun h => hneg (by linarith))
    set a := Real.sqrt ((1 + w 2) / 2); have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity); have ha2 : a ^ 2 = (1 + w 2) / 2 := Real.sq_sqrt (by positivity)
    let x : E4 := WithLp.toLp 2 ![a, 0, -w 1 / (2 * a), w 0 / (2 * a)]
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, x]; field_simp [ha_pos.ne']; nlinarith [ha2, hw]
      nlinarith [norm_nonneg x]
    let U : CompactSU 2 := s3ToSU2 ⟨x, mem_sphere_zero_iff_norm.mpr hx_norm⟩
    exact ⟨U, fun i => by have hx : mat2ToE4 U.1 = x := congrArg Subtype.val (su2EquivS3.right_inv _); fin_cases i <;> (simp [su2ToSO3, quatRotMat, hx, x]; field_simp [ha_pos.ne']; try nlinarith [ha2, hw])⟩

/-- `su2ToSO3 : CompactSU 2 →* CompactSO3` is surjective. -/
theorem su2ToSO3_surjective : Function.Surjective su2ToSO3 := by
  intro A
  have hA' : A.1ᵀ * A.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using A.2.1.1
  have hcol2 : A.1 0 2 ^ 2 + A.1 1 2 ^ 2 + A.1 2 2 ^ 2 = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrFun (congrFun hA' 2) 2
  obtain ⟨U, hU⟩ := su2ToSO3_exists_col2 (fun i => A.1 i 2) hcol2
  let Q : CompactSO3 := (su2ToSO3 U)⁻¹ * A
  have hQcol : ∀ i : Fin 3, Q.1 i 2 = (1 : Mat3R) i 2 := fun i => by
    have hmul : (su2ToSO3 U)⁻¹.1 * (su2ToSO3 U).1 = 1 := (su2ToSO3 U).2.1.1
    simpa [Q, Matrix.mul_apply, Fin.sum_univ_three, hU] using congrFun (congrFun hmul i) 2
  have hQc : Q.1 0 2 = 0 ∧ Q.1 1 2 = 0 ∧ Q.1 2 2 = 1 := ⟨by simpa using hQcol 0, by simpa using hQcol 1, by simpa using hQcol 2⟩
  have hQ_o : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp Q.2.1
  have hQ_o' : Q.1ᵀ * Q.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Q.2.1.1
  have hrow2 : Q.1 2 0 ^ 2 + Q.1 2 1 ^ 2 + Q.1 2 2 ^ 2 = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrFun (congrFun hQ_o 2) 2
  have hQr : Q.1 2 0 = 0 ∧ Q.1 2 1 = 0 := ⟨by nlinarith [hQc.2.2], by nlinarith [hQc.2.2]⟩
  have hnorm0 : Q.1 0 0 ^ 2 + Q.1 1 0 ^ 2 = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, hQr.1] using congrFun (congrFun hQ_o' 0) 0
  have hnorm1 : Q.1 0 1 ^ 2 + Q.1 1 1 ^ 2 = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, hQr.2] using congrFun (congrFun hQ_o' 1) 1
  have hdet : Q.1 0 0 * Q.1 1 1 - Q.1 0 1 * Q.1 1 0 = 1 := by
    have hd : Q.1.det = 1 := Q.2.2; rw [Matrix.det_fin_three] at hd; simp [hQc.1, hQc.2.1, hQc.2.2, hQr.1, hQr.2] at hd; exact hd
  have hQb : Q.1 1 1 = Q.1 0 0 ∧ Q.1 0 1 = -Q.1 1 0 :=
    ⟨by nlinarith [sq_nonneg (Q.1 0 0 - Q.1 1 1), sq_nonneg (Q.1 0 1 + Q.1 1 0)],
     by nlinarith [sq_nonneg (Q.1 0 0 - Q.1 1 1), sq_nonneg (Q.1 0 1 + Q.1 1 0)]⟩
  let z : ℂ := ⟨Q.1 0 0, Q.1 1 0⟩; have hz : ‖z‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← sq, hnorm0]
  set φ := Complex.arg z
  have hcs : Real.cos φ = Q.1 0 0 ∧ Real.sin φ = Q.1 1 0 :=
    ⟨by simpa [φ, z, hz] using Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hz; norm_num at hz), by simpa [φ, z, hz] using Complex.sin_arg z⟩
  have hQ : Q = rotZSO3 φ := by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZSO3, hcs.1, hcs.2, hQb.1, hQb.2, hQc.1, hQc.2.1, hQc.2.2, hQr.1, hQr.2]
  exact ⟨U * su2Torus (φ / 2), by rw [map_mul, su2ToSO3_torus, mul_div_cancel₀ _ two_ne_zero, ← hQ]; simp [Q]⟩

/-- Maximal-torus conjugacy on `SO(3)`: every `A ∈ SO(3)` is conjugate to `rotZSO3 θ`. -/
theorem so3_exists_conj_torus (A : CompactSO3) : ∃ (h : CompactSO3) (θ : ℝ), h * A * h⁻¹ = rotZSO3 θ := by
  obtain ⟨U, rfl⟩ := su2ToSO3_surjective A; obtain ⟨V, hV⟩ := su2_exists_conj_torus U
  exact ⟨su2ToSO3 V, 2 * Real.arccos (U.1 0 0).re, by rw [← map_inv, ← map_mul, ← map_mul, hV, su2ToSO3_torus]⟩

/-- Normalized bi-invariant Haar probability measure on `SO(3)` pushed forward from `SU(2)`. -/
def so3HaarMeasure : Measure CompactSO3 := su2HaarMeasure.map su2ToSO3
instance so3HaarMeasure_isProbability : IsProbabilityMeasure so3HaarMeasure := (haar_map_hom su2HaarMeasure su2ToSO3 continuous_su2ToSO3 su2ToSO3_surjective).1
instance so3HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant so3HaarMeasure := (haar_map_hom su2HaarMeasure su2ToSO3 continuous_su2ToSO3 su2ToSO3_surjective).2.1
instance so3HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant so3HaarMeasure := (haar_map_hom su2HaarMeasure su2ToSO3 continuous_su2ToSO3 su2ToSO3_surjective).2.2.1
instance so3HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure so3HaarMeasure := (haar_map_hom su2HaarMeasure su2ToSO3 continuous_su2ToSO3 su2ToSO3_surjective).2.2.2
/-- Every normalized Haar probability measure on `SO(3)` equals `so3HaarMeasure`. -/
theorem so3HaarMeasure_unique (μ : Measure CompactSO3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = so3HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ so3HaarMeasure

/-- Exact `SO(3)` Haar-measure Weyl integration formula in `sin²(θ/2)` form. -/
theorem so3_haar_weyl_integration_sin (μ : Measure CompactSO3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactSO3 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g, f g ∂μ = ((1 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (rotZSO3 θ) * ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  rw [so3HaarMeasure_unique μ, so3HaarMeasure, integral_map continuous_su2ToSO3.measurable.aemeasurable hcont.aestronglyMeasurable,
    su2_haar_weyl_integration_zero_pi su2HaarMeasure (fun U => f (su2ToSO3 U)) (hcont.comp continuous_su2ToSO3) (fun g h => by simp [map_mul, map_inv, hclass])]
  simp_rw [su2ToSO3_torus]; let φ : ℝ → ℂ := fun θ => f (rotZSO3 θ) * ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi) (c := (2 : ℝ)) (f := φ) two_ne_zero
  simp only [mul_zero, Complex.real_smul] at hsub
  rw [intervalIntegral.integral_congr (fun α _ => show f (rotZSO3 (2 * α)) * _ = φ (2 * α) by simp [φ]), hsub, ← mul_assoc]
  congr 1; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]

/-- Exact `SO(3)` Haar-measure Weyl integration formula in `‖e^{iθ} - 1‖² / 2` form. -/
theorem so3_haar_weyl_integration_formula (μ : Measure CompactSO3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactSO3 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g, f g ∂μ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (rotZSO3 θ) * ((‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 / 2 : ℝ) : ℂ) := by
  have hdet : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 / 2 = 2 * Real.sin (θ / 2) ^ 2 := fun θ => by
    have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I (θ : ℂ)]; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sq]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by have := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [hsq]; nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
  simp_rw [hdet]; rw [so3_haar_weyl_integration_sin μ f hcont hclass,
    show (∫ θ in (0 : ℝ)..(2 * Real.pi), f (rotZSO3 θ) * ((2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)) =
        2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (rotZSO3 θ) * ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun θ _ => by push_cast; ring, ← mul_assoc]
  congr 1; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]
/-- Normalization sanity check: the `SO(3)` Weyl weight integrates to `1` on `[0, 2π]`. -/
theorem so3_haar_weyl_norm_one : ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 / 2 : ℝ) : ℂ) = 1 := by
  have h := so3_haar_weyl_integration_formula so3HaarMeasure (fun _ => (1 : ℂ)) continuous_const (fun _ _ => rfl)
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, one_mul] at h; exact h.symm

/-! ### 3. Integer-Spin `SO(3)` Representations and Haar-Measure Schur Orthogonality -/

private def so3Lift (A : CompactSO3) : CompactSU 2 := (su2ToSO3_surjective A).choose
private lemma su2ToSO3_so3Lift (A : CompactSO3) : su2ToSO3 (so3Lift A) = A := (su2ToSO3_surjective A).choose_spec
private lemma su2SpinGroupRep_even_eq_of_su2ToSO3_eq (l : ℕ) {U V : CompactSU 2} (h : su2ToSO3 U = su2ToSO3 V) :
    su2SpinGroupRep (2 * l) U = su2SpinGroupRep (2 * l) V := by
  rcases (su2ToSO3_ker_iff (U * V⁻¹)).mp (by rw [map_mul, map_inv, h, mul_inv_cancel]) with h1 | h1
  · rw [eq_of_mul_inv_eq_one h1]
  · rw [show U = su2NegOne * V by rw [← h1]; simp, map_mul, su2SpinGroupRep_negOne_even l]; rfl

/-- The `(2l + 1)`-dimensional integer-spin representation of `SO(3)` descended from `SU(2)`. -/
def so3SpinGroupRep (l : ℕ) : CompactSO3 →* (SU2SpinSpace (2 * l) →ₗ[ℂ] SU2SpinSpace (2 * l)) where
  toFun A := su2SpinGroupRep (2 * l) (so3Lift A)
  map_one' := (su2SpinGroupRep_even_eq_of_su2ToSO3_eq l (by rw [su2ToSO3_so3Lift, map_one])).trans (map_one _)
  map_mul' A B := (su2SpinGroupRep_even_eq_of_su2ToSO3_eq l (by rw [su2ToSO3_so3Lift, map_mul, su2ToSO3_so3Lift, su2ToSO3_so3Lift])).trans (map_mul _ _ _)
/-- Character of the `(2l + 1)`-dimensional integer-spin representation of `SO(3)`. -/
def so3Char (l : ℕ) (A : CompactSO3) : ℂ := groupChar (so3SpinGroupRep l) A
lemma so3Char_su2ToSO3 (l : ℕ) (U : CompactSU 2) : so3Char l (su2ToSO3 U) = su2SpinGroupChar (2 * l) U := by
  simp only [so3Char, su2SpinGroupChar, groupChar, so3SpinGroupRep, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [su2SpinGroupRep_even_eq_of_su2ToSO3_eq l (su2ToSO3_so3Lift (su2ToSO3 U))]
lemma so3Char_one (l : ℕ) : so3Char l 1 = (2 * l + 1 : ℂ) := by
  rw [← map_one su2ToSO3, so3Char_su2ToSO3, su2SpinGroupChar, su2SpinGroupRep_char_one]; push_cast; rfl
lemma continuous_so3Char (l : ℕ) : Continuous (so3Char l) :=
  continuous_of_comp_compact_surj continuous_su2ToSO3 su2ToSO3_surjective <| by
    simpa only [Function.comp_def, so3Char_su2ToSO3] using continuous_su2SpinGroupChar (2 * l)

/-- Haar-measure Schur character orthogonality on `SO(3)` for all integer spins `l₁, l₂ : ℕ`. -/
theorem so3_haar_schur_character_orthogonality (μ : Measure CompactSO3) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (l₁ l₂ : ℕ) :
    ∫ g, star (so3Char l₁ g) * so3Char l₂ g ∂μ = if l₁ = l₂ then (1 : ℂ) else 0 := by
  rw [so3HaarMeasure_unique μ, so3HaarMeasure,
    integral_map (f := fun g => star (so3Char l₁ g) * so3Char l₂ g) continuous_su2ToSO3.measurable.aemeasurable
      ((continuous_star.comp (continuous_so3Char l₁)).mul (continuous_so3Char l₂)).aestronglyMeasurable]
  simp_rw [so3Char_su2ToSO3, mul_comm (star (su2SpinGroupChar (2 * l₁) _))]
  rw [su2_haar_schur_character_orthogonality su2HaarMeasure (2 * l₂) (2 * l₁)]
  by_cases h : l₁ = l₂; · subst h; simp
  · rw [if_neg (by omega), if_neg h]

/-! ### 4. Normalized Haar Measure on `Circle` and the Cover `U(1) × SU(2) → U(2)` -/

/-- Normalized Haar probability measure on `Circle` induced by `(2π)⁻¹ dφ` on `(0, 2π]`. -/
def circleHaarMeasure : Measure Circle :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • Measure.map Circle.exp (volume.restrict (Set.Ioc 0 (2 * Real.pi)))
instance circleHaarMeasure_isProbability : IsProbabilityMeasure circleHaarMeasure := ⟨by
  simp only [circleHaarMeasure, Measure.smul_apply, smul_eq_mul, Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)), one_div_mul_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0), ENNReal.ofReal_one]⟩
lemma integral_circleHaarMeasure {F : Circle → ℂ} (hcont : Continuous F) :
    ∫ z, F z ∂circleHaarMeasure = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ φ in (0 : ℝ)..(2 * Real.pi), F (Circle.exp φ) := by
  rw [circleHaarMeasure, integral_smul_measure, integral_map Circle.exp.continuous.measurable.aemeasurable hcont.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
instance circleHaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant circleHaarMeasure := ⟨fun z => by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective z
  have hcomp : (fun w => Circle.exp α * w) ∘ Circle.exp = Circle.exp ∘ (fun φ => φ + α) :=
    funext fun φ => by rw [Function.comp_apply, Function.comp_apply, Circle.exp_add, mul_comm]
  simp only [circleHaarMeasure, Measure.map_smul, Measure.map_map (continuous_const_mul (Circle.exp α)).measurable Circle.exp.continuous.measurable, hcomp]
  congr 1; ext s hs; rw [Measure.map_apply (Circle.exp.continuous.comp (continuous_add_const α)).measurable hs, Measure.map_apply Circle.exp.continuous.measurable hs]
  let A : Set ℝ := Circle.exp ⁻¹' s; have hAm : MeasurableSet A := Circle.exp.continuous.measurable hs
  have hper : Function.Periodic (A.indicator (1 : ℝ → ℝ)) (2 * Real.pi) := fun φ => by
    have hmem : φ + 2 * Real.pi ∈ A ↔ φ ∈ A := by simp [A, Circle.exp_add, Circle.exp_two_pi]
    by_cases h : φ ∈ A <;> simp [Set.indicator, h, hmem]
  have hvol : volume.restrict (Set.Ioc 0 (2 * Real.pi)) ((fun φ => φ + α) ⁻¹' A) = volume.restrict (Set.Ioc α (α + 2 * Real.pi)) A := by
    have hset : (fun φ => φ + α) ⁻¹' A ∩ Set.Ioc 0 (2 * Real.pi) = (fun φ => φ + α) ⁻¹' (A ∩ Set.Ioc α (α + 2 * Real.pi)) := by
      ext φ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, by linarith, by linarith⟩⟩
    rw [Measure.restrict_apply ((measurable_add_const α) hAm), hset, measure_preimage_add_right volume α (A ∩ Set.Ioc α (α + 2 * Real.pi)), Measure.restrict_apply hAm]
  change volume.restrict (Set.Ioc 0 (2 * Real.pi)) ((fun φ => φ + α) ⁻¹' A) = _; rw [hvol]
  have htoReal : ∀ a : ℝ, (volume.restrict (Set.Ioc a (a + 2 * Real.pi)) A).toReal = ∫ φ in a..(a + 2 * Real.pi), A.indicator (1 : ℝ → ℝ) φ := fun a => by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_indicator_one hAm, Measure.real]
  have hfin : ∀ a : ℝ, volume.restrict (Set.Ioc a (a + 2 * Real.pi)) A ≠ ⊤ := fun a =>
    ne_top_of_le_ne_top (by rw [Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left]; exact ENNReal.ofReal_ne_top) (measure_mono (Set.subset_univ _))
  exact (ENNReal.toReal_eq_toReal_iff' (hfin α) (by simpa using hfin 0)).mp (by
    rw [htoReal α, show (volume.restrict (Set.Ioc 0 (2 * Real.pi)) A).toReal = ∫ φ in (0 : ℝ)..(2 * Real.pi), A.indicator (1 : ℝ → ℝ) φ by simpa using htoReal 0]
    simpa using hper.intervalIntegral_add_eq α 0)⟩
instance circleHaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant circleHaarMeasure :=
  ⟨fun z => by simpa [mul_comm] using map_mul_left_eq_self circleHaarMeasure z⟩

/-- Surjective 2-to-1 Lie group homomorphism `U(1) × SU(2) → U(2)` sending `(z, g) ↦ z • g`. -/
def u1Su2ToU2 : Circle × CompactSU 2 →* CompactU2 where
  toFun p := ⟨(p.1 : ℂ) • p.2.1, by rw [Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, p.2.2.1.2, Complex.star_def, mul_comm (p.1 : ℂ), Complex.conj_mul', Circle.norm_coe]; simp⟩
  map_one' := Subtype.ext <| by simp
  map_mul' p q := Subtype.ext <| by change ((p.1 * q.1 : Circle) : ℂ) • (p.2.1 * q.2.1) = ((p.1 : ℂ) • p.2.1) * ((q.1 : ℂ) • q.2.1); rw [Circle.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
lemma continuous_u1Su2ToU2 : Continuous u1Su2ToU2 :=
  ((continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
lemma u1Su2ToU2_surjective : Function.Surjective u1Su2ToU2 := fun u => by
  have hdet_mul : u.1.det * star u.1.det = 1 := by
    rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.det_mul, Matrix.mem_unitaryGroup_iff.mp u.2, Matrix.det_one]
  have hdet_norm : ‖u.1.det‖ = 1 := by
    have hsq : ‖u.1.det‖ ^ 2 = 1 := by have h := congrArg Complex.re hdet_mul; rw [Complex.star_def, mul_comm, Complex.conj_mul'] at h; simpa [sq] using h
    nlinarith [norm_nonneg u.1.det]
  set φ := Complex.arg u.1.det / 2; let z : Circle := Circle.exp φ
  have hz2 : (z : ℂ) ^ 2 = u.1.det := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, show (2 : ℕ) * ((φ : ℂ) * Complex.I) = (Complex.arg u.1.det : ℂ) * Complex.I by simp [φ]; ring]
    simpa [hdet_norm] using Complex.norm_mul_exp_arg_mul_I u.1.det
  let g : CompactSU 2 := ⟨((z⁻¹ : Circle) : ℂ) • u.1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by rw [Matrix.det_smul, Fintype.card_fin, Circle.coe_inv, inv_pow, hz2, inv_mul_cancel₀ (by intro h; rw [h, norm_zero] at hdet_norm; norm_num at hdet_norm)]⟩
    rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mem_unitaryGroup_iff.mp u.2, Complex.star_def, mul_comm, Complex.conj_mul', Circle.norm_coe]; simp⟩
  exact ⟨(z, g), Subtype.ext <| by change (z : ℂ) • (((z⁻¹ : Circle) : ℂ) • u.1) = u.1; rw [smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]⟩
lemma u1Su2ToU2_ker_iff (p : Circle × CompactSU 2) : u1Su2ToU2 p = 1 ↔ p = (1, 1) ∨ p = (-1, su2NegOne) :=
  ⟨fun h => by
    have hmat : (p.1 : ℂ) • p.2.1 = 1 := congrArg Subtype.val h; have hgdet : p.2.1.det = 1 := p.2.2.2
    have hdet : (p.1 : ℂ) ^ 2 = 1 := by have hd := congrArg Matrix.det hmat; rw [Matrix.det_smul, Fintype.card_fin, hgdet, mul_one, Matrix.det_one] at hd; exact hd
    rcases sq_eq_one_iff.mp hdet with hz | hz
    · left; exact Prod.ext (Subtype.ext hz) (Subtype.ext (by simpa [hz] using hmat))
    · right; refine Prod.ext (Subtype.ext hz) (Subtype.ext ?_); have hneg : -p.2.1 = 1 := by simpa [hz] using hmat
      change p.2.1 = (-1 : Mat2); rw [← neg_neg p.2.1, hneg],
   by rintro (rfl | rfl); · exact map_one u1Su2ToU2
      · ext i j; simp [u1Su2ToU2, su2NegOne]⟩

/-- Maximal torus element `diag(e^{iθ₁}, e^{iθ₂}) ∈ U(2)`. -/
def u2Torus (θ₁ θ₂ : ℝ) : CompactU2 :=
  ⟨Matrix.diagonal ![Complex.exp (Complex.I * (θ₁ : ℂ)), Complex.exp (Complex.I * (θ₂ : ℂ))], by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (Matrix.diagonal ![Complex.exp (Complex.I * (θ₁ : ℂ)), Complex.exp (Complex.I * (θ₂ : ℂ))]) =
        Matrix.diagonal ![Complex.exp (-(Complex.I * (θ₁ : ℂ))), Complex.exp (-(Complex.I * (θ₂ : ℂ)))] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_conj, Complex.conj_I]
    rw [hstar, Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add]⟩
private lemma continuous_u2Torus : Continuous fun p : ℝ × ℝ => u2Torus p.1 p.2 :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _
lemma u1Su2ToU2_torus (φ α : ℝ) : u1Su2ToU2 (Circle.exp φ, su2Torus α) = u2Torus (φ + α) (φ - α) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [u1Su2ToU2, su2Torus, u2Torus, Circle.coe_exp, ← Complex.exp_add] <;> congr 1 <;> ring
/-- Maximal-torus conjugacy on `U(2)`: every `u ∈ U(2)` is conjugate to `u2Torus θ₁ θ₂`. -/
theorem u2_exists_conj_torus (u : CompactU2) : ∃ (h : CompactU2) (θ₁ θ₂ : ℝ), h * u * h⁻¹ = u2Torus θ₁ θ₂ := by
  obtain ⟨⟨z, g⟩, rfl⟩ := u1Su2ToU2_surjective u; obtain ⟨φ, rfl⟩ := Circle.exp_surjective z; obtain ⟨h, hh⟩ := su2_exists_conj_torus g
  refine ⟨u1Su2ToU2 (1, h), φ + Real.arccos (g.1 0 0).re, φ - Real.arccos (g.1 0 0).re, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]; change u1Su2ToU2 (1 * Circle.exp φ * 1⁻¹, h * g * h⁻¹) = _; rw [one_mul, inv_one, mul_one, hh, u1Su2ToU2_torus]

/-! ### 5. Rank-2 `U(2)` Haar Measure and Exact Weyl Integration Formula -/

/-- Normalized bi-invariant Haar probability measure on `U(2)` pushed forward from `U(1) × SU(2)`. -/
def u2HaarMeasure : Measure CompactU2 := (circleHaarMeasure.prod su2HaarMeasure).map u1Su2ToU2
instance u2HaarMeasure_isProbability : IsProbabilityMeasure u2HaarMeasure := (haar_map_hom (circleHaarMeasure.prod su2HaarMeasure) u1Su2ToU2 continuous_u1Su2ToU2 u1Su2ToU2_surjective).1
instance u2HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant u2HaarMeasure := (haar_map_hom (circleHaarMeasure.prod su2HaarMeasure) u1Su2ToU2 continuous_u1Su2ToU2 u1Su2ToU2_surjective).2.1
instance u2HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant u2HaarMeasure := (haar_map_hom (circleHaarMeasure.prod su2HaarMeasure) u1Su2ToU2 continuous_u1Su2ToU2 u1Su2ToU2_surjective).2.2.1
instance u2HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure u2HaarMeasure := (haar_map_hom (circleHaarMeasure.prod su2HaarMeasure) u1Su2ToU2 continuous_u1Su2ToU2 u1Su2ToU2_surjective).2.2.2
/-- Every normalized Haar probability measure on `U(2)` equals `u2HaarMeasure`. -/
theorem u2HaarMeasure_unique (μ : Measure CompactU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = u2HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ u2HaarMeasure

private lemma double_periodic_diag_change {G : ℝ → ℝ → ℂ} (hcont : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (hper1 : ∀ x y, G (x + 2 * Real.pi) y = G x y) (hper2 : ∀ x y, G x (y + 2 * Real.pi) = G x y) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi), G (φ + α) (φ - α) =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂ := by
  have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hswap : ∀ (K : ℝ → ℝ → ℂ), Continuous (fun p : ℝ × ℝ => K p.1 p.2) →
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), K x y = ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), K x y := fun K hK => by
    simp only [intervalIntegral.integral_of_le hpi0]; refine MeasureTheory.integral_integral_swap ?_; rw [Measure.prod_restrict]
    exact (hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hshift1 : ∀ α : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi), G (φ + α) (φ - α) = ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), G θ₁ (θ₁ - 2 * α) := fun α => by
    let ψ : ℝ → ℂ := fun θ₁ => G θ₁ (θ₁ - 2 * α)
    have hper : Function.Periodic ψ (2 * Real.pi) := fun θ₁ => by simp only [ψ, show θ₁ + 2 * Real.pi - 2 * α = (θ₁ - 2 * α) + 2 * Real.pi by ring, hper1, hper2]
    rw [intervalIntegral.integral_congr (fun φ _ => show G (φ + α) (φ - α) = ψ (φ + α) by simp only [ψ]; congr 1; ring),
      intervalIntegral.integral_comp_add_right ψ α, zero_add, add_comm (2 * Real.pi) α]; simpa using hper.intervalIntegral_add_eq α 0
  have hinner2 : ∀ θ₁ : ℝ, ∫ α in (0 : ℝ)..(2 * Real.pi), G θ₁ (θ₁ - 2 * α) = ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂ := fun θ₁ => by
    let h : ℝ → ℂ := fun u => G θ₁ (θ₁ - u)
    have hh_cont : Continuous h := hcont.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
    have hh_per : Function.Periodic h (2 * Real.pi) := fun u => by
      simp only [h, show θ₁ - (u + 2 * Real.pi) = (θ₁ - u) - 2 * Real.pi by ring]; have := hper2 θ₁ ((θ₁ - u) - 2 * Real.pi); rw [sub_add_cancel] at this; exact this.symm
    have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ)) (f := h) two_ne_zero
    simp only [mul_zero, Complex.real_smul] at hmul
    have h4pi : ∫ u in (0 : ℝ)..(2 * (2 * Real.pi)), h u = 2 * ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hh_cont.intervalIntegrable 0 (2 * Real.pi)) (hh_cont.intervalIntegrable (2 * Real.pi) (2 * (2 * Real.pi))),
        show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, hh_per.intervalIntegral_add_eq (2 * Real.pi) 0, zero_add]; ring
    have hsub_u : ∫ u in (0 : ℝ)..(2 * Real.pi), h u = ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂ := by
      rw [show (∫ u in (0 : ℝ)..(2 * Real.pi), h u) = ∫ θ₂ in (θ₁ - 2 * Real.pi)..θ₁, G θ₁ θ₂ by simp [h, intervalIntegral.integral_comp_sub_left (fun θ₂ => G θ₁ θ₂) θ₁]]
      simpa [sub_add_cancel] using (show Function.Periodic (fun θ₂ => G θ₁ θ₂) (2 * Real.pi) from hper2 θ₁).intervalIntegral_add_eq (θ₁ - 2 * Real.pi) 0
    change ∫ α in (0 : ℝ)..(2 * Real.pi), h (2 * α) = _; rw [hmul, h4pi, hsub_u]; push_cast; ring
  rw [hswap (fun φ α => G (φ + α) (φ - α)) (hcont.comp ((continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)))]
  simp_rw [hshift1]; rw [hswap (fun α θ₁ => G θ₁ (θ₁ - 2 * α)) (hcont.comp (continuous_snd.prodMk (continuous_snd.sub ((continuous_const (y := (2 : ℝ))).mul continuous_fst))))]
  exact intervalIntegral.integral_congr fun θ₁ _ => hinner2 θ₁

/-- Exact rank-2 `U(2)` Haar-measure Weyl integration formula on `[0, 2π]²`. -/
theorem u2_haar_weyl_integration_formula (μ : Measure CompactU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactU2 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ u, f u ∂μ = ((1 : ℂ) / (2 * (2 * Real.pi) ^ 2)) *
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), f (u2Torus θ₁ θ₂) *
        ((‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  rw [u2HaarMeasure_unique μ, u2HaarMeasure, integral_map continuous_u1Su2ToU2.measurable.aemeasurable hcont.aestronglyMeasurable,
    integral_prod (fun p : Circle × CompactSU 2 => f (u1Su2ToU2 p)) ((hcont.comp continuous_u1Su2ToU2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner : ∀ z : Circle, ∫ g : CompactSU 2, f (u1Su2ToU2 (z, g)) ∂su2HaarMeasure =
      ((1 : ℂ) / (2 * (2 * Real.pi))) * ∫ α in (0 : ℝ)..(2 * Real.pi), f (u1Su2ToU2 (z, su2Torus α)) *
        ((‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) :=
    fun z => su2_haar_weyl_integration_formula su2HaarMeasure (fun g => f (u1Su2ToU2 (z, g)))
      (hcont.comp (continuous_u1Su2ToU2.comp (continuous_const.prodMk continuous_id)))
      (fun g h => by rw [show u1Su2ToU2 (z, h * g * h⁻¹) = u1Su2ToU2 (1, h) * u1Su2ToU2 (z, g) * (u1Su2ToU2 (1, h))⁻¹ by rw [← map_inv, ← map_mul, ← map_mul]; simp, hclass])
  simp_rw [hinner]; rw [integral_const_mul]
  let F : Circle → ℂ := fun z => ∫ α in (0 : ℝ)..(2 * Real.pi), f (u1Su2ToU2 (z, su2Torus α)) *
    ((‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)
  have hF_cont : Continuous F := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((hcont.comp (continuous_u1Su2ToU2.comp (continuous_fst.prodMk (Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _)))).mul (by fun_prop)) 0 (2 * Real.pi)
  rw [integral_circleHaarMeasure hF_cont]
  let G : ℝ → ℝ → ℂ := fun θ₁ θ₂ => f (u2Torus θ₁ θ₂) * ((‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 : ℝ) : ℂ)
  have hnorm_eq : ∀ φ α : ℝ, ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 =
      ‖Complex.exp (Complex.I * ((φ + α : ℝ) : ℂ)) - Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ))‖ ^ 2 := fun φ α => by
    have hfac : Complex.exp (Complex.I * ((φ + α : ℝ) : ℂ)) - Complex.exp (Complex.I * ((φ - α : ℝ) : ℂ)) =
        Complex.exp ((φ : ℂ) * Complex.I) * (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hG_eq : ∫ φ in (0 : ℝ)..(2 * Real.pi), F (Circle.exp φ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ α in (0 : ℝ)..(2 * Real.pi), G (φ + α) (φ - α) :=
    intervalIntegral.integral_congr fun φ _ => intervalIntegral.integral_congr fun α _ => by simp only [G, u1Su2ToU2_torus, hnorm_eq φ α]
  have hG_per : ∀ (x y : ℝ), G (x + 2 * Real.pi) y = G x y ∧ G x (y + 2 * Real.pi) = G x y := fun x y => by
    have he : ∀ t : ℝ, Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.exp (Complex.I * (t : ℂ)) := fun t => by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add, show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]
    have ht1 : u2Torus (x + 2 * Real.pi) y = u2Torus x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [u2Torus]; simpa using he x
    have ht2 : u2Torus x (y + 2 * Real.pi) = u2Torus x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [u2Torus]; simpa using he y
    exact ⟨by simp only [G, ht1, he x], by simp only [G, ht2, he y]⟩
  rw [hG_eq, double_periodic_diag_change ((hcont.comp continuous_u2Torus).mul (by fun_prop)) (fun x y => (hG_per x y).1) (fun x y => (hG_per x y).2), ← mul_assoc]
  congr 1; have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]

/-- Normalization sanity check: the rank-2 `U(2)` Weyl weight integrates to `1` on `[0, 2π]²`. -/
theorem u2_haar_weyl_norm_one : ((1 : ℂ) / (2 * (2 * Real.pi) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
    ((‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 : ℝ) : ℂ) = 1 := by
  have h := u2_haar_weyl_integration_formula u2HaarMeasure (fun _ => (1 : ℂ)) continuous_const (fun _ _ => rfl)
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, one_mul] at h; exact h.symm

/-! ### 6. Irreducible `U(2)` Representations and Haar-Measure Schur Orthogonality -/

private def u2PolyAct (M : Mat2) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 => ∑ j : Fin 2, MvPolynomial.C (M j i) * MvPolynomial.X j
private lemma u2PolyAct_one : u2PolyAct (1 : Mat2) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [u2PolyAct, Fin.sum_univ_two]
private lemma u2PolyAct_mul (A B : Mat2) : u2PolyAct (A * B) = (u2PolyAct A).comp (u2PolyAct B) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, u2PolyAct, MvPolynomial.aeval_X, Fin.sum_univ_two, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply]; ring
private lemma u2PolyAct_isHomogeneous (M : Mat2) {n : ℕ} {p : MvPolynomial (Fin 2) ℂ} (hp : p.IsHomogeneous n) :
    (u2PolyAct M p).IsHomogeneous n := by
  rw [← one_mul n]; exact hp.aeval _ fun i => MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ => MvPolynomial.isHomogeneous_C_mul_X (M j i) j
private lemma u2PolyAct_smul_one (c : ℂ) {n : ℕ} {p : MvPolynomial (Fin 2) ℂ} (hp : p.IsHomogeneous n) :
    u2PolyAct (c • (1 : Mat2)) p = c ^ n • p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : d.degree = n := by by_contra hne; exact MvPolynomial.mem_support_iff.mp hd (hp.coeff_eq_zero hne)
  have hX : ∀ i : Fin 2, u2PolyAct (c • (1 : Mat2)) (MvPolynomial.X i) = MvPolynomial.C c * MvPolynomial.X i := fun i => by fin_cases i <;> simp [u2PolyAct, Fin.sum_univ_two]
  have hmon : u2PolyAct (c • (1 : Mat2)) (MvPolynomial.monomial d (MvPolynomial.coeff d p)) =
      MvPolynomial.C (c ^ d.degree) * MvPolynomial.monomial d (MvPolynomial.coeff d p) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod,
      show u2PolyAct (c • (1 : Mat2)) (MvPolynomial.C (MvPolynomial.coeff d p)) = MvPolynomial.C (MvPolynomial.coeff d p) by simp [u2PolyAct],
      show (∏ x ∈ d.support, u2PolyAct (c • (1 : Mat2)) (MvPolynomial.X x ^ d x)) = MvPolynomial.C (c ^ d.degree) * ∏ x ∈ d.support, MvPolynomial.X x ^ d x by
        simp_rw [map_pow, hX, mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply]]; ring
  rw [hmon, hdeg, MvPolynomial.smul_eq_C_mul]

/-- Irreducible `(m₁ - m₂ + 1)`-dimensional representation of `U(2)` with highest weight `(m₁, m₂)`. -/
def u2IrrepGroupRep (m₁ m₂ : ℤ) : CompactU2 →* (SU2SpinSpace (m₁ - m₂).toNat →ₗ[ℂ] SU2SpinSpace (m₁ - m₂).toNat) where
  toFun u := (u.1.det ^ m₂) • ((u2PolyAct u.1).toLinearMap.restrict fun _ hp => u2PolyAct_isHomogeneous u.1 hp)
  map_one' := LinearMap.ext fun p => Subtype.ext <| by simp [Matrix.det_one, one_zpow, AlgHom.congr_fun u2PolyAct_one p.1]
  map_mul' u v := LinearMap.ext fun p => Subtype.ext <| by
    change (u.1 * v.1).det ^ m₂ • u2PolyAct (u.1 * v.1) p.1 = u.1.det ^ m₂ • u2PolyAct u.1 (v.1.det ^ m₂ • u2PolyAct v.1 p.1)
    rw [Matrix.det_mul, mul_zpow, u2PolyAct_mul, AlgHom.comp_apply, map_smul, smul_smul]
/-- Complex character of the irreducible highest-weight `(m₁, m₂)` representation of `U(2)`. -/
def u2Char (m₁ m₂ : ℤ) (u : CompactU2) : ℂ := groupChar (u2IrrepGroupRep m₁ m₂) u
lemma u2Char_one {m₁ m₂ : ℤ} (h : m₂ ≤ m₁) : u2Char m₁ m₂ 1 = ((m₁ - m₂ + 1 : ℤ) : ℂ) := by
  rw [u2Char, groupChar_one, finrank_su2SpinSpace]
  have hcast : ((m₁ - m₂).toNat : ℤ) = m₁ - m₂ := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  exact_mod_cast (show ((m₁ - m₂).toNat : ℤ) + 1 = m₁ - m₂ + 1 by omega)
lemma u2Char_u1Su2ToU2 {m₁ m₂ : ℤ} (h : m₂ ≤ m₁) (z : Circle) (g : CompactSU 2) :
    u2Char m₁ m₂ (u1Su2ToU2 (z, g)) = ((z : ℂ) ^ (m₁ + m₂)) * su2SpinGroupChar (m₁ - m₂).toNat g := by
  have hrep : u2IrrepGroupRep m₁ m₂ (u1Su2ToU2 (z, g)) = ((z : ℂ) ^ (m₁ + m₂)) • su2SpinGroupRep (m₁ - m₂).toNat g := by
    apply LinearMap.ext; intro p; apply Subtype.ext
    change (((z : ℂ) • g.1).det ^ m₂) • u2PolyAct ((z : ℂ) • g.1) p.1 = ((z : ℂ) ^ (m₁ + m₂)) • (su2SpinGroupRep (m₁ - m₂).toNat g p).1
    have hgdet : g.1.det = 1 := g.2.2; have hdet : ((z : ℂ) • g.1).det = (z : ℂ) ^ 2 := by rw [Matrix.det_smul, Fintype.card_fin, hgdet, mul_one]
    have hact : u2PolyAct ((z : ℂ) • g.1) p.1 = (z : ℂ) ^ (m₁ - m₂).toNat • u2PolyAct g.1 p.1 := by
      rw [show (z : ℂ) • g.1 = ((z : ℂ) • (1 : Mat2)) * g.1 by simp, u2PolyAct_mul, AlgHom.comp_apply, u2PolyAct_smul_one _ (u2PolyAct_isHomogeneous g.1 p.2)]
    rw [hdet, hact, smul_smul, ← zpow_natCast (z : ℂ) 2, ← zpow_mul, ← zpow_natCast (z : ℂ),
      ← zpow_add₀ (Circle.coe_ne_zero z), Int.toNat_of_nonneg (sub_nonneg.mpr h), show ((2 : ℕ) : ℤ) * m₂ + (m₁ - m₂) = m₁ + m₂ by omega]; rfl
  simp only [u2Char, su2SpinGroupChar, groupChar, hrep, map_smul, smul_eq_mul]
private lemma continuous_circle_coe_zpow (k : ℤ) : Continuous fun z : Circle => (z : ℂ) ^ k :=
  (continuous_subtype_val.comp (continuous_zpow (G := Circle) k)).congr fun z => Circle.coe_zpow z k
lemma continuous_u2Char {m₁ m₂ : ℤ} (h : m₂ ≤ m₁) : Continuous (u2Char m₁ m₂) := by
  refine continuous_of_comp_compact_surj continuous_u1Su2ToU2 u1Su2ToU2_surjective ?_
  rw [show u2Char m₁ m₂ ∘ u1Su2ToU2 = fun p : Circle × CompactSU 2 => ((p.1 : ℂ) ^ (m₁ + m₂)) * su2SpinGroupChar (m₁ - m₂).toNat p.2 from funext fun p => u2Char_u1Su2ToU2 h p.1 p.2]
  exact ((continuous_circle_coe_zpow (m₁ + m₂)).comp continuous_fst).mul ((continuous_su2SpinGroupChar _).comp continuous_snd)
private lemma integral_circleHaarMeasure_zpow (k : ℤ) : ∫ z : Circle, (z : ℂ) ^ k ∂circleHaarMeasure = if k = 0 then (1 : ℂ) else 0 := by
  rw [integral_circleHaarMeasure (continuous_circle_coe_zpow k)]
  by_cases hk : k = 0
  · subst hk; simp only [zpow_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul, ite_true]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; push_cast; field_simp [hpi]
  · rw [if_neg hk]
    simp_rw [show ∀ φ : ℝ, (Circle.exp φ : ℂ) ^ k = Complex.exp (((k : ℂ) * Complex.I) * (φ : ℂ)) from fun φ => by rw [Circle.coe_exp, ← Complex.exp_int_mul]; congr 1; ring]
    have hki : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hprim : ∀ φ : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (t : ℂ)) / ((k : ℂ) * Complex.I))
        (Complex.exp (((k : ℂ) * Complex.I) * (φ : ℂ))) φ := fun φ => by
      simpa [mul_div_cancel_right₀ _ hki] using (((by simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul ((k : ℂ) * Complex.I) :
        HasDerivAt (fun t : ℝ => ((k : ℂ) * Complex.I) * (t : ℂ)) ((k : ℂ) * Complex.I) φ).cexp).div_const ((k : ℂ) * Complex.I))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hprim φ) ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)]
    have hexp2pi : Complex.exp (((k : ℂ) * Complex.I) * (2 * (Real.pi : ℂ))) = 1 := by
      rw [show ((k : ℂ) * Complex.I) * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp2pi, sub_self, mul_zero]

/-- Haar-measure Schur character orthogonality on rank-2 `U(2)` for all highest weights `m₁ ≥ m₂`. -/
theorem u2_haar_schur_character_orthogonality (μ : Measure CompactU2) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] {m₁ m₂ m₁' m₂' : ℤ} (h : m₂ ≤ m₁) (h' : m₂' ≤ m₁') :
    ∫ u, star (u2Char m₁ m₂ u) * u2Char m₁' m₂' u ∂μ = if m₁ = m₁' ∧ m₂ = m₂' then (1 : ℂ) else 0 := by
  rw [u2HaarMeasure_unique μ, u2HaarMeasure,
    integral_map (f := fun u => star (u2Char m₁ m₂ u) * u2Char m₁' m₂' u) continuous_u1Su2ToU2.measurable.aemeasurable
      ((continuous_star.comp (continuous_u2Char h)).mul (continuous_u2Char h')).aestronglyMeasurable]
  have hsep : ∀ p : Circle × CompactSU 2, star (u2Char m₁ m₂ (u1Su2ToU2 p)) * u2Char m₁' m₂' (u1Su2ToU2 p) =
      ((p.1 : ℂ) ^ ((m₁' + m₂') - (m₁ + m₂))) * (su2SpinGroupChar (m₁' - m₂').toNat p.2 * star (su2SpinGroupChar (m₁ - m₂).toNat p.2)) := fun ⟨z, g⟩ => by
    rw [u2Char_u1Su2ToU2 h z g, u2Char_u1Su2ToU2 h' z g, star_mul,
      show star ((z : ℂ) ^ (m₁ + m₂)) = (z : ℂ) ^ (-(m₁ + m₂)) by rw [star_zpow₀, Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow, zpow_neg],
      show star (su2SpinGroupChar (m₁ - m₂).toNat g) * (z : ℂ) ^ (-(m₁ + m₂)) * ((z : ℂ) ^ (m₁' + m₂') * su2SpinGroupChar (m₁' - m₂').toNat g) =
        ((z : ℂ) ^ (m₁' + m₂') * (z : ℂ) ^ (-(m₁ + m₂))) * (su2SpinGroupChar (m₁' - m₂').toNat g * star (su2SpinGroupChar (m₁ - m₂).toNat g)) by ring,
      ← zpow_add₀ (Circle.coe_ne_zero z), ← sub_eq_add_neg]
  simp_rw [hsep]; rw [integral_prod_mul (fun z : Circle => (z : ℂ) ^ ((m₁' + m₂') - (m₁ + m₂)))
      (fun g : CompactSU 2 => su2SpinGroupChar (m₁' - m₂').toNat g * star (su2SpinGroupChar (m₁ - m₂).toNat g)),
    integral_circleHaarMeasure_zpow, su2_haar_schur_character_orthogonality su2HaarMeasure (m₁' - m₂').toNat (m₁ - m₂).toNat]
  by_cases heq : m₁ = m₁' ∧ m₂ = m₂'
  · rcases heq with ⟨rfl, rfl⟩; simp
  · rw [if_neg heq]; by_cases hsum : m₁' + m₂' - (m₁ + m₂) = 0
    · rw [if_pos hsum, one_mul, if_neg]; intro hdiff
      have hdiffZ : m₁' - m₂' = m₁ - m₂ := by
        have := congrArg (Nat.cast (R := ℤ)) hdiff; rwa [Int.toNat_of_nonneg (sub_nonneg.mpr h'), Int.toNat_of_nonneg (sub_nonneg.mpr h)] at this
      exact heq ⟨by omega, by omega⟩
    · rw [if_neg hsum, zero_mul]

/-! ### 7. Master Summary Theorem -/

/-- Master theorem bundling normalized bi-invariant Haar measures, Haar uniqueness, maximal-torus
conjugacy, exact Weyl integration formulas, normalization checks, and Haar-measure Schur character
orthogonality for compact `SO(3)` and rank-2 `U(2)`. -/
theorem compact_u2_so3_haar_weyl_master :
    (Measure.IsHaarMeasure so3HaarMeasure ∧ Measure.IsMulRightInvariant so3HaarMeasure ∧ IsProbabilityMeasure so3HaarMeasure ∧
      (∀ (μ : Measure CompactSO3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = so3HaarMeasure) ∧
      (∀ A : CompactSO3, ∃ (h : CompactSO3) (θ : ℝ), h * A * h⁻¹ = rotZSO3 θ) ∧
      (∀ (μ : Measure CompactSO3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (f : CompactSO3 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ g, f g ∂μ = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (rotZSO3 θ) * ((‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 / 2 : ℝ) : ℂ)) ∧
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ((‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 / 2 : ℝ) : ℂ) = 1) ∧
      (∀ (μ : Measure CompactSO3) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (l₁ l₂ : ℕ), ∫ g, star (so3Char l₁ g) * so3Char l₂ g ∂μ = if l₁ = l₂ then (1 : ℂ) else 0)) ∧
    (Measure.IsHaarMeasure u2HaarMeasure ∧ Measure.IsMulRightInvariant u2HaarMeasure ∧ IsProbabilityMeasure u2HaarMeasure ∧
      (∀ (μ : Measure CompactU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = u2HaarMeasure) ∧
      (∀ u : CompactU2, ∃ (h : CompactU2) (θ₁ θ₂ : ℝ), h * u * h⁻¹ = u2Torus θ₁ θ₂) ∧
      (∀ (μ : Measure CompactU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (f : CompactU2 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ u, f u ∂μ = ((1 : ℂ) / (2 * (2 * Real.pi) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), f (u2Torus θ₁ θ₂) *
          ((‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 : ℝ) : ℂ)) ∧
      (((1 : ℂ) / (2 * (2 * Real.pi) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        ((‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 : ℝ) : ℂ) = 1) ∧
      (∀ (μ : Measure CompactU2) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (m₁ m₂ m₁' m₂' : ℤ), m₂ ≤ m₁ → m₂' ≤ m₁' →
        ∫ u, star (u2Char m₁ m₂ u) * u2Char m₁' m₂' u ∂μ = if m₁ = m₁' ∧ m₂ = m₂' then (1 : ℂ) else 0)) :=
  ⟨⟨so3HaarMeasure_isHaarMeasure, so3HaarMeasure_isMulRightInvariant, so3HaarMeasure_isProbability, fun μ _ _ => so3HaarMeasure_unique μ, so3_exists_conj_torus,
      fun μ _ _ f hc hcl => so3_haar_weyl_integration_formula μ f hc hcl, so3_haar_weyl_norm_one, fun μ _ _ l₁ l₂ => so3_haar_schur_character_orthogonality μ l₁ l₂⟩,
   ⟨u2HaarMeasure_isHaarMeasure, u2HaarMeasure_isMulRightInvariant, u2HaarMeasure_isProbability, fun μ _ _ => u2HaarMeasure_unique μ, u2_exists_conj_torus,
      fun μ _ _ f hc hcl => u2_haar_weyl_integration_formula μ f hc hcl, u2_haar_weyl_norm_one, fun μ _ _ _ _ _ _ h h' => u2_haar_schur_character_orthogonality μ h h'⟩⟩

end
end EverythingIsALie.CompactLie