/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.U2SO3HaarWeylIntegration

/-!
# Haar-Measure Weyl Integration and Character Orthogonality for `Spin(4)` and `SO(4)`

Constructs normalized bi-invariant Haar probability measures on the rank-2 compact semisimple
Lie groups `Spin(4) = SU(2) × SU(2)` and `SO(4)` via the explicit surjective 2-to-1 Lie group
homomorphism `Spin(4) → SO(4)`, proves `Measure.IsHaarMeasure`, right-invariance, and Haar
uniqueness, establishes maximal-torus conjugacy, proves the exact rank-2 Weyl integration
formulas (including the `D₂` Weyl denominator `4 (cos θ₁ - cos θ₂)²`), and deduces Haar-measure
Schur character orthogonality for all `Spin(4)` and single-valued `SO(4)` representations.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal
open MeasureTheory Metric Set
noncomputable section

private abbrev Mat4R := Matrix (Fin 4) (Fin 4) ℝ
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
/-- Compact rank-2 semisimple spin group `Spin(4) ≅ SU(2) × SU(2)`. -/
abbrev CompactSpin4 := CompactSU 2 × CompactSU 2
/-- Compact rank-2 Euclidean 4D rotation group `SO(4)`. -/
abbrev CompactSO4 := Matrix.specialOrthogonalGroup (Fin 4) ℝ

instance instSecondCountableTopologyCompactSU2 : SecondCountableTopology (CompactSU 2) :=
  su2EquivS3.isEmbedding.secondCountableTopology

/-! ### 1. Rank-2 `Spin(4) = SU(2) × SU(2)` Haar Measure, Weyl Integration, and Schur Orthogonality -/

/-- Normalized bi-invariant Haar probability measure on `Spin(4) = SU(2) × SU(2)`. -/
def spin4HaarMeasure : Measure CompactSpin4 := su2HaarMeasure.prod su2HaarMeasure
instance spin4HaarMeasure_isProbability : IsProbabilityMeasure spin4HaarMeasure :=
  Measure.prod.instIsProbabilityMeasure su2HaarMeasure su2HaarMeasure
instance spin4HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant spin4HaarMeasure :=
  ⟨fun p => by
    rw [spin4HaarMeasure, show (fun q : CompactSpin4 => p * q) = Prod.map (p.1 * ·) (p.2 * ·) from rfl,
      ← Measure.map_prod_map _ _ (continuous_const_mul p.1).measurable (continuous_const_mul p.2).measurable,
      map_mul_left_eq_self, map_mul_left_eq_self]⟩
instance spin4HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant spin4HaarMeasure :=
  ⟨fun p => by
    rw [spin4HaarMeasure, show (fun q : CompactSpin4 => q * p) = Prod.map (· * p.1) (· * p.2) from rfl,
      ← Measure.map_prod_map _ _ (continuous_mul_const p.1).measurable (continuous_mul_const p.2).measurable,
      map_mul_right_eq_self, map_mul_right_eq_self]⟩
instance spin4HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure spin4HaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior spin4HaarMeasure Set.univ isCompact_univ
    (by simp [Set.univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])

/-- Every normalized Haar probability measure on `CompactSpin4` equals `spin4HaarMeasure`. -/
theorem spin4HaarMeasure_unique (μ : Measure CompactSpin4) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] : μ = spin4HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ spin4HaarMeasure

/-- Maximal-torus conjugacy on `Spin(4)`: every `(u, v)` is conjugate to `(su2Torus α, su2Torus β)`. -/
theorem spin4_exists_conj_torus (p : CompactSpin4) :
    ∃ (h : CompactSpin4) (α β : ℝ), h * p * h⁻¹ = (su2Torus α, su2Torus β) := by
  obtain ⟨h₁, hh₁⟩ := su2_exists_conj_torus p.1; obtain ⟨h₂, hh₂⟩ := su2_exists_conj_torus p.2
  exact ⟨(h₁, h₂), Real.arccos (p.1.1 0 0).re, Real.arccos (p.2.1 0 0).re, Prod.ext hh₁ hh₂⟩

private lemma continuous_su2Torus_local : Continuous su2Torus :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _

/-- Exact rank-2 Haar-measure Weyl integration formula on `Spin(4) = SU(2) × SU(2)` (`|W| = 4`). -/
theorem spin4_haar_weyl_integration_formula (μ : Measure CompactSpin4)
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactSpin4 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ p, f p ∂μ = ((1 : ℂ) / (4 * (2 * Real.pi) ^ 2)) *
      ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), f (su2Torus α, su2Torus β) *
        ((‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 *
          ‖Complex.exp ((β : ℂ) * Complex.I) - Complex.exp (-((β : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  let w : ℝ → ℝ := fun θ => ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ^ 2
  rw [spin4HaarMeasure_unique μ, spin4HaarMeasure,
    integral_prod f (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner : ∀ u : CompactSU 2, ∫ v : CompactSU 2, f (u, v) ∂su2HaarMeasure =
      ((1 : ℂ) / (2 * (2 * Real.pi))) * ∫ β in (0 : ℝ)..(2 * Real.pi), f (u, su2Torus β) * ((w β : ℝ) : ℂ) :=
    fun u => su2_haar_weyl_integration_formula su2HaarMeasure (fun v => f (u, v))
      (hcont.comp (continuous_const.prodMk continuous_id)) (fun v h => by simpa using hclass (u, v) (1, h))
  simp_rw [hinner]; rw [integral_const_mul]
  let F : CompactSU 2 → ℂ := fun u => ∫ β in (0 : ℝ)..(2 * Real.pi), f (u, su2Torus β) * ((w β : ℝ) : ℂ)
  have hF_cont : Continuous F := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((hcont.comp (continuous_fst.prodMk (continuous_su2Torus_local.comp continuous_snd))).mul
      (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun p : CompactSU 2 × ℝ => w p.2))) 0 (2 * Real.pi)
  have hF_class : ∀ u h, F (h * u * h⁻¹) = F u := fun u h => intervalIntegral.integral_congr fun β _ => by
    have hcl := hclass (u, su2Torus β) (h, 1); simp only [Prod.mk_mul_mk, Prod.inv_mk, inv_one, one_mul, mul_one] at hcl; rw [hcl]
  rw [su2_haar_weyl_integration_formula su2HaarMeasure F hF_cont hF_class, ← mul_assoc,
    show ((1 : ℂ) / (2 * (2 * Real.pi))) * ((1 : ℂ) / (2 * (2 * Real.pi))) = (1 : ℂ) / (4 * (2 * Real.pi) ^ 2) by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero; field_simp [hpi]; ring]
  congr 1; refine intervalIntegral.integral_congr fun α _ => ?_
  change (∫ β in (0 : ℝ)..(2 * Real.pi), f (su2Torus α, su2Torus β) * ((w β : ℝ) : ℂ)) * ((w α : ℝ) : ℂ) = _
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun β _ => by simp only [w, Complex.ofReal_mul]; ring

/-- Normalization sanity check: the rank-2 `Spin(4)` Weyl weight integrates to `1` on `[0, 2π]²`. -/
theorem spin4_haar_weyl_norm_one : ((1 : ℂ) / (4 * (2 * Real.pi) ^ 2)) *
    ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
      ((‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 *
        ‖Complex.exp ((β : ℂ) * Complex.I) - Complex.exp (-((β : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) = 1 := by
  have h := spin4_haar_weyl_integration_formula spin4HaarMeasure (fun _ => (1 : ℂ)) continuous_const (fun _ _ => rfl)
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, one_mul] at h; exact h.symm

/-- Complex character of the irreducible `(j_L, j_R) = (nL/2, nR/2)` representation of `Spin(4)`. -/
def spin4Char (nL nR : ℕ) (p : CompactSpin4) : ℂ := su2SpinGroupChar nL p.1 * su2SpinGroupChar nR p.2
lemma spin4Char_one (nL nR : ℕ) : spin4Char nL nR 1 = ((nL + 1 : ℂ) * (nR + 1 : ℂ)) := by simp [spin4Char, su2SpinGroupChar, su2SpinGroupRep_char_one]
lemma spin4Char_conj (nL nR : ℕ) (g h : CompactSpin4) : spin4Char nL nR (h * g * h⁻¹) = spin4Char nL nR g := by simp [spin4Char, su2SpinGroupChar_conj]
lemma continuous_spin4Char (nL nR : ℕ) : Continuous (spin4Char nL nR) :=
  ((continuous_su2SpinGroupChar nL).comp continuous_fst).mul ((continuous_su2SpinGroupChar nR).comp continuous_snd)

/-- Haar-measure Schur character orthogonality on `Spin(4)` for all `(nL, nR) ∈ ℕ × ℕ`. -/
theorem spin4_haar_schur_character_orthogonality (μ : Measure CompactSpin4)
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (nL nR nL' nR' : ℕ) :
    ∫ p, star (spin4Char nL nR p) * spin4Char nL' nR' p ∂μ = if nL = nL' ∧ nR = nR' then (1 : ℂ) else 0 := by
  rw [spin4HaarMeasure_unique μ, spin4HaarMeasure]
  simp_rw [show ∀ p : CompactSpin4, star (spin4Char nL nR p) * spin4Char nL' nR' p =
    (su2SpinGroupChar nL' p.1 * star (su2SpinGroupChar nL p.1)) *
    (su2SpinGroupChar nR' p.2 * star (su2SpinGroupChar nR p.2)) from fun p => by simp only [spin4Char, star_mul]; ring]
  rw [integral_prod_mul (fun u : CompactSU 2 => su2SpinGroupChar nL' u * star (su2SpinGroupChar nL u))
      (fun v : CompactSU 2 => su2SpinGroupChar nR' v * star (su2SpinGroupChar nR v)),
    su2_haar_schur_character_orthogonality su2HaarMeasure nL' nL, su2_haar_schur_character_orthogonality su2HaarMeasure nR' nR]
  by_cases hL : nL = nL' <;> by_cases hR : nR = nR' <;> simp [hL, hR, eq_comm]

/-! ### 2. Compact `SO(4)`, Maximal Torus `so4Torus`, and the Double Cover `Spin(4) → SO(4)` -/

instance compactSpace_compactSO4 : CompactSpace CompactSO4 := by
  have hcl : IsClosed (CompactSO4 : Set Mat4R) := by
    have hO : IsClosed (Matrix.orthogonalGroup (Fin 4) ℝ : Set Mat4R) :=
      (Set.ext fun A => by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ (A := A) :
        (Matrix.orthogonalGroup (Fin 4) ℝ : Set Mat4R) = (fun A : Mat4R => A * star A) ⁻¹' {1}) ▸
        isClosed_singleton.preimage (continuous_id.mul continuous_star)
    exact (Set.ext fun _ => Matrix.mem_specialOrthogonalGroup_iff :
      (CompactSO4 : Set Mat4R) = (Matrix.orthogonalGroup (Fin 4) ℝ : Set Mat4R) ∩ (Matrix.det ⁻¹' {1})) ▸
      hO.inter (isClosed_singleton.preimage continuous_id.matrix_det)
  refine isCompact_iff_compactSpace.mp <| ((isCompact_univ_pi fun _ : Fin 4 => isCompact_univ_pi fun _ : Fin 4 =>
    isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset hcl) fun A hA i _ j _ => ?_
  have hdiag : ∑ k : Fin 4, (A i k) ^ 2 = 1 := by
    let M : Mat4R := A; have hM : M ∈ Matrix.orthogonalGroup (Fin 4) ℝ := hA.1
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp hM) i) i
    rw [Matrix.mul_apply] at h; simp_rw [Matrix.transpose_apply, ← sq] at h; simpa [M] using h
  have hle : (A i j) ^ 2 ≤ 1 := hdiag ▸ Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; nlinarith [sq_abs (A i j), abs_nonneg (A i j)]

instance instContinuousInvCompactSO4 : ContinuousInv CompactSO4 := ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩
instance instIsTopologicalGroupCompactSO4 : IsTopologicalGroup CompactSO4 where
instance instMeasurableSpaceCompactSO4 : MeasurableSpace CompactSO4 := borel CompactSO4
instance instBorelSpaceCompactSO4 : BorelSpace CompactSO4 := ⟨rfl⟩

private lemma fin4_det_of_row0_23 {A : Mat4R} (h02 : A 0 2 = 0) (h03 : A 0 3 = 0) :
    A.det = A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
        A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) - A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, h02, h03, show Fin.succ (0 : Fin 3) = 1 from rfl,
    show Fin.succ (1 : Fin 3) = 2 from rfl, show Fin.succ (2 : Fin 3) = 3 from rfl, show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl,
    show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl, show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl, show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
    show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl, show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl, Fin.val_zero, Fin.val_one]; ring

private def so4TorusMat (θ₁ θ₂ : ℝ) : Mat4R :=
  Matrix.of ![![Real.cos θ₁, -Real.sin θ₁, 0, 0], ![Real.sin θ₁, Real.cos θ₁, 0, 0],
    ![0, 0, Real.cos θ₂, -Real.sin θ₂], ![0, 0, Real.sin θ₂, Real.cos θ₂]]
private lemma so4TorusMat_det (θ₁ θ₂ : ℝ) : (so4TorusMat θ₁ θ₂).det = 1 := by
  rw [fin4_det_of_row0_23 rfl rfl]; simp [so4TorusMat]; nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]

/-- Block-diagonal maximal torus element `blockDiag(R(θ₁), R(θ₂)) ∈ SO(4)`. -/
def so4Torus (θ₁ θ₂ : ℝ) : CompactSO4 :=
  ⟨so4TorusMat θ₁ θ₂, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ]
    refine ⟨?_, so4TorusMat_det θ₁ θ₂⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [so4TorusMat, Matrix.mul_apply, Fin.sum_univ_four] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]⟩
private lemma continuous_so4Torus : Continuous fun p : ℝ × ℝ => so4Torus p.1 p.2 :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by fin_cases i <;> fin_cases j <;> simp [so4TorusMat] <;> fun_prop) _
private lemma so4Torus_periodic_left (θ₁ θ₂ : ℝ) : so4Torus (θ₁ + 2 * Real.pi) θ₂ = so4Torus θ₁ θ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so4Torus, so4TorusMat, Real.cos_add_two_pi, Real.sin_add_two_pi]
private lemma so4Torus_periodic_right (θ₁ θ₂ : ℝ) : so4Torus θ₁ (θ₂ + 2 * Real.pi) = so4Torus θ₁ θ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so4Torus, so4TorusMat, Real.cos_add_two_pi, Real.sin_add_two_pi]

private def stdE4 : OrthonormalBasis (Fin 4) ℝ E4 := EuclideanSpace.basisFun (Fin 4) ℝ
/-- Left-right `SU(2) × SU(2)` orthogonal action `q ↦ u q v⁻¹` on `ℝ⁴ ≅ ℍ`. -/
def spin4Act (p : CompactSpin4) : E4 ≃ₗᵢ[ℝ] E4 := (su2RightRot p.2⁻¹).trans (su2LeftRot p.1)

private lemma e4ToMat2_mat2ToE4_su2 (U : CompactSU 2) : e4ToMat2 (mat2ToE4 U.1) = U.1 := congrArg Subtype.val (su2EquivS3.left_inv U)
private lemma su2_coords_norm_sq (U : CompactSU 2) : let x := mat2ToE4 U.1; x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
  have h1 : ‖mat2ToE4 U.1‖ = 1 := mem_sphere_zero_iff_norm.mp (su2EquivS3 U).2
  have hsq : ‖mat2ToE4 U.1‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] using hsq
private lemma e4ToMat2_mul_su2_right (x : E4) (V : CompactSU 2) : e4ToMat2 (mat2ToE4 (e4ToMat2 x * V.1)) = e4ToMat2 x * V.1 := by
  set y := mat2ToE4 V.1; rw [show V.1 = e4ToMat2 y from (e4ToMat2_mat2ToE4_su2 V).symm]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [e4ToMat2, mat2ToE4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
private lemma spin4Act_apply (p : CompactSpin4) (x : E4) : spin4Act p x = mat2ToE4 (p.1.1 * e4ToMat2 x * p.2⁻¹.1) := by
  change mat2ToE4 (p.1.1 * e4ToMat2 (mat2ToE4 (e4ToMat2 x * p.2⁻¹.1))) = _; rw [e4ToMat2_mul_su2_right, Matrix.mul_assoc]
private lemma spin4Act_one (x : E4) : spin4Act 1 x = x := by
  rw [spin4Act_apply]; simp only [Prod.fst_one, Prod.snd_one, inv_one, OneMemClass.coe_one, Matrix.mul_one, Matrix.one_mul]
  ext i; fin_cases i <;> simp [mat2ToE4, e4ToMat2]
private lemma spin4Act_mul (p q : CompactSpin4) (x : E4) : spin4Act (p * q) x = spin4Act p (spin4Act q x) := by
  rw [spin4Act_apply, spin4Act_apply, spin4Act_apply]
  have hcl : e4ToMat2 (mat2ToE4 (q.1.1 * e4ToMat2 x * q.2⁻¹.1)) = q.1.1 * e4ToMat2 x * q.2⁻¹.1 := by
    have h1 : e4ToMat2 (mat2ToE4 (q.1.1 * e4ToMat2 x)) = q.1.1 * e4ToMat2 x := by
      set y := mat2ToE4 q.1.1; rw [show q.1.1 = e4ToMat2 y from (e4ToMat2_mat2ToE4_su2 q.1).symm]
      ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [e4ToMat2, mat2ToE4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [← h1]; exact e4ToMat2_mul_su2_right _ q.2⁻¹
  rw [hcl]; have hinv : (p * q).2⁻¹.1 = q.2⁻¹.1 * p.2⁻¹.1 := by change (p.2 * q.2)⁻¹.1 = _; rw [mul_inv_rev]; rfl
  change mat2ToE4 ((p.1.1 * q.1.1) * e4ToMat2 x * (p * q).2⁻¹.1) = _; rw [hinv]; simp only [Matrix.mul_assoc]

private def spin4MatHom : CompactSpin4 →* Mat4R where
  toFun p := LinearMap.toMatrix stdE4.toBasis stdE4.toBasis (spin4Act p).toLinearMap
  map_one' := by rw [show (spin4Act 1).toLinearMap = LinearMap.id from LinearMap.ext spin4Act_one, LinearMap.toMatrix_id]
  map_mul' p q := by rw [show (spin4Act (p * q)).toLinearMap = (spin4Act p).toLinearMap.comp (spin4Act q).toLinearMap from
    LinearMap.ext (spin4Act_mul p q), LinearMap.toMatrix_comp stdE4.toBasis stdE4.toBasis stdE4.toBasis]
private lemma spin4MatHom_apply (p : CompactSpin4) (i j : Fin 4) : spin4MatHom p i j = (spin4Act p (stdE4 j)) i := by
  simp only [spin4MatHom, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]; simp [stdE4]
private lemma spin4MatHom_orth (p : CompactSpin4) : spin4MatHom p ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ]
  have htr : (spin4MatHom p)ᵀ = spin4MatHom p⁻¹ := by
    ext i j; rw [Matrix.transpose_apply, spin4MatHom_apply, spin4MatHom_apply]
    have hcoord : ∀ (v : E4) (k : Fin 4), v k = @inner ℝ E4 _ (stdE4 k) v := fun v k => by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single k]
      · simp [stdE4, EuclideanSpace.basisFun_apply]
      · intro b _ hb; simp [stdE4, EuclideanSpace.basisFun_apply, hb]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hcoord (spin4Act p (stdE4 i)) j, ← (spin4Act p⁻¹).inner_map_map, ← spin4Act_mul,
      inv_mul_cancel, spin4Act_one, real_inner_comm, ← hcoord (spin4Act p⁻¹ (stdE4 j)) i]
  rw [htr, ← map_mul, mul_inv_cancel, map_one]
private lemma spin4MatHom_torus (α β : ℝ) : spin4MatHom (su2Torus α, su2Torus β) = so4TorusMat (α - β) (α + β) := by
  have hinv : (su2Torus β)⁻¹ = su2Torus (-β) := by ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2Torus, ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star, Matrix.star_apply, ← Complex.exp_conj, Complex.conj_I]
  have hexp_neg : ∀ θ : ℝ, Complex.exp (-((θ : ℂ) * Complex.I)) = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := fun θ => by congr 1; push_cast; ring
  ext i j; rw [spin4MatHom_apply, spin4Act_apply, hinv]
  fin_cases i <;> fin_cases j <;> simp [stdE4, EuclideanSpace.basisFun_apply, mat2ToE4, e4ToMat2, su2Torus, so4TorusMat, Matrix.mul_apply,
    Fin.sum_univ_two, hexp_neg, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add] <;> ring
private lemma spin4MatHom_det (p : CompactSpin4) : (spin4MatHom p).det = 1 := by
  have h1_tor : (1 : CompactSU 2) = su2Torus 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [su2Torus]
  have hL : ∀ u : CompactSU 2, (spin4MatHom (u, 1)).det = 1 := fun u => by
    obtain ⟨h, hh⟩ := su2_exists_conj_torus u
    have hd := congrArg Matrix.det (show spin4MatHom (h, 1) * spin4MatHom (u, 1) * spin4MatHom (h⁻¹, 1) =
      spin4MatHom (su2Torus (Real.arccos (u.1 0 0).re), su2Torus 0) by rw [← map_mul, ← map_mul, ← h1_tor]; exact congrArg spin4MatHom (Prod.ext hh (by simp)))
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← map_mul,
      show (h, (1 : CompactSU 2)) * (h⁻¹, 1) = 1 from Prod.ext (mul_inv_cancel h) (mul_one 1), map_one, Matrix.det_one, one_mul, spin4MatHom_torus, so4TorusMat_det] at hd; exact hd
  have hR : ∀ v : CompactSU 2, (spin4MatHom (1, v)).det = 1 := fun v => by
    obtain ⟨h, hh⟩ := su2_exists_conj_torus v
    have hd := congrArg Matrix.det (show spin4MatHom (1, h) * spin4MatHom (1, v) * spin4MatHom (1, h⁻¹) =
      spin4MatHom (su2Torus 0, su2Torus (Real.arccos (v.1 0 0).re)) by rw [← map_mul, ← map_mul, ← h1_tor]; exact congrArg spin4MatHom (Prod.ext (by simp) hh))
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← map_mul,
      show ((1 : CompactSU 2), h) * (1, h⁻¹) = 1 from Prod.ext (mul_one 1) (mul_inv_cancel h), map_one, Matrix.det_one, one_mul, spin4MatHom_torus, so4TorusMat_det] at hd; exact hd
  rw [show p = (p.1, 1) * (1, p.2) from Prod.ext (mul_one _).symm (one_mul _).symm, map_mul, Matrix.det_mul, hL p.1, hR p.2, one_mul]

/-- Explicit surjective 2-to-1 Lie group double cover `Spin(4) = SU(2) × SU(2) → SO(4)`. -/
def spin4ToSO4Cover : CompactSpin4 →* CompactSO4 where
  toFun p := ⟨spin4MatHom p, ⟨spin4MatHom_orth p, spin4MatHom_det p⟩⟩
  map_one' := Subtype.ext (map_one spin4MatHom)
  map_mul' p q := Subtype.ext (map_mul spin4MatHom p q)
private lemma spin4ToSO4Cover_apply (p : CompactSpin4) (i j : Fin 4) : (spin4ToSO4Cover p).1 i j = (mat2ToE4 (p.1.1 * e4ToMat2 (stdE4 j) * p.2⁻¹.1)) i := by
  change spin4MatHom p i j = _; rw [spin4MatHom_apply, spin4Act_apply]
lemma continuous_spin4ToSO4Cover : Continuous spin4ToSO4Cover := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  rw [show (fun p : CompactSpin4 => spin4MatHom p i j) = fun p => (mat2ToE4 (p.1.1 * e4ToMat2 (stdE4 j) * p.2⁻¹.1)) i from funext fun p => spin4ToSO4Cover_apply p i j]
  exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp <| mat2ToE4.continuous_of_finiteDimensional.comp <|
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (continuous_subtype_val.comp (continuous_inv.comp continuous_snd))
lemma spin4ToSO4Cover_torus (α β : ℝ) : spin4ToSO4Cover (su2Torus α, su2Torus β) = so4Torus (α - β) (α + β) := Subtype.ext (spin4MatHom_torus α β)
private lemma e4ToMat2_stdE4_0 : e4ToMat2 (stdE4 0) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [stdE4, EuclideanSpace.basisFun_apply, e4ToMat2]
private lemma spin4ToSO4Cover_diag_entries (u : CompactSU 2) :
    let x := mat2ToE4 u.1; (spin4ToSO4Cover (u, u)).1 0 1 = 0 ∧ (spin4ToSO4Cover (u, u)).1 1 1 = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 ∧
    (spin4ToSO4Cover (u, u)).1 2 1 = 2 * (x 0 * x 3 + x 1 * x 2) ∧ (spin4ToSO4Cover (u, u)).1 3 1 = 2 * (x 1 * x 3 - x 0 * x 2) ∧
    (spin4ToSO4Cover (u, u)).1 2 2 = x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 := by
  set x := mat2ToE4 u.1; have hinv : u⁻¹.1 = star u.1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [spin4ToSO4Cover_apply, hinv, show u.1 = e4ToMat2 x from (e4ToMat2_mat2ToE4_su2 u).symm];
     simp [stdE4, EuclideanSpace.basisFun_apply, mat2ToE4, e4ToMat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, x]; ring)

/-- The kernel of `spin4ToSO4Cover` is the central `ℤ/2` subgroup `{(1, 1), (-1, -1)}`. -/
theorem spin4ToSO4Cover_ker_iff (p : CompactSpin4) : spin4ToSO4Cover p = 1 ↔ p = (1, 1) ∨ p = (su2NegOne, su2NegOne) := by
  constructor
  · intro h
    have h0 : mat2ToE4 (p.1.1 * p.2⁻¹.1) = stdE4 0 := by
      ext i; have hi := congrFun (congrFun (congrArg Subtype.val h) i) 0
      rw [spin4ToSO4Cover_apply, e4ToMat2_stdE4_0, Matrix.mul_one] at hi; simpa [stdE4, EuclideanSpace.basisFun_apply, Matrix.one_apply] using hi
    have hp2 : p.2 = p.1 := (eq_of_mul_inv_eq_one (Subtype.ext <| by
      rw [← e4ToMat2_mat2ToE4_su2 (p.1 * p.2⁻¹)]; change e4ToMat2 (mat2ToE4 (p.1.1 * p.2⁻¹.1)) = 1; rw [h0, e4ToMat2_stdE4_0])).symm
    have hpp : spin4ToSO4Cover (p.1, p.1) = 1 := by rwa [show (p.1, p.1) = p from Prod.ext rfl hp2.symm]
    obtain ⟨_, h11, _, _, h22⟩ := spin4ToSO4Cover_diag_entries p.1; set x := mat2ToE4 p.1.1; have hx := su2_coords_norm_sq p.1
    have hv11 : x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 = 1 := by rw [← h11, hpp]; rfl
    have hv22 : x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 = 1 := by rw [← h22, hpp]; rfl
    have hxyz : x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
    rcases mul_eq_zero.mp (show (x 0 - 1) * (x 0 + 1) = 0 by nlinarith) with h1 | h1
    · have hu : p.1 = 1 := Subtype.ext <| by rw [← e4ToMat2_mat2ToE4_su2 p.1]; ext i j; fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;> simp [e4ToMat2, x, show x 0 = 1 by linarith, hxyz.1, hxyz.2.1, hxyz.2.2]
      exact Or.inl (Prod.ext hu (hp2.trans hu))
    · have hu : p.1 = su2NegOne := Subtype.ext <| by rw [← e4ToMat2_mat2ToE4_su2 p.1]; ext i j; fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;> simp [e4ToMat2, su2NegOne, x, show x 0 = -1 by linarith, hxyz.1, hxyz.2.1, hxyz.2.2]
      exact Or.inr (Prod.ext hu (hp2.trans hu))
  · rintro (rfl | rfl)
    · exact map_one spin4ToSO4Cover
    · apply Subtype.ext; ext i j; rw [spin4ToSO4Cover_apply, show su2NegOne⁻¹ = su2NegOne from inv_eq_of_mul_eq_one_right su2NegOne_sq]
      change (mat2ToE4 ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * e4ToMat2 (stdE4 j) * (-1))) i = (1 : Mat4R) i j
      simp only [neg_mul, one_mul, mul_neg, mul_one, neg_neg]
      rw [show mat2ToE4 (e4ToMat2 (stdE4 j)) = stdE4 j by ext k; fin_cases k <;> simp [mat2ToE4, e4ToMat2]]
      fin_cases i <;> fin_cases j <;> simp [stdE4, EuclideanSpace.basisFun_apply]

private lemma spin4ToSO4Cover_diag_exists_col1 (w₁ w₂ w₃ : ℝ) (hw : w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2 = 1) :
    ∃ v : CompactSU 2, (spin4ToSO4Cover (v, v)).1 1 1 = w₁ ∧ (spin4ToSO4Cover (v, v)).1 2 1 = w₂ ∧ (spin4ToSO4Cover (v, v)).1 3 1 = w₃ := by
  by_cases hneg : w₁ = -1
  · have hw23 : w₂ = 0 ∧ w₃ = 0 := ⟨by nlinarith, by nlinarith⟩; let x : E4 := WithLp.toLp 2 ![0, 0, 1, 0]
    let v : CompactSU 2 := s3ToSU2 ⟨x, mem_sphere_zero_iff_norm.mpr <| by rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_four]⟩
    have hx : mat2ToE4 v.1 = x := congrArg Subtype.val (su2EquivS3.right_inv _)
    obtain ⟨_, h11, h21, h31, _⟩ := spin4ToSO4Cover_diag_entries v
    exact ⟨v, by simp [h11, hx, x, hneg], by simp [h21, hx, x, hw23.1], by simp [h31, hx, x, hw23.2]⟩
  · have hpos : 0 < 1 + w₁ := lt_of_le_of_ne (by nlinarith) (fun h => hneg (by linarith))
    set a := Real.sqrt ((1 + w₁) / 2); have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha2 : a ^ 2 = (1 + w₁) / 2 := Real.sq_sqrt (by positivity); let x : E4 := WithLp.toLp 2 ![a, 0, -w₃ / (2 * a), w₂ / (2 * a)]
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, x]; field_simp [ha_pos.ne']; nlinarith [ha2, hw]
      nlinarith [norm_nonneg x]
    let v : CompactSU 2 := s3ToSU2 ⟨x, mem_sphere_zero_iff_norm.mpr hx_norm⟩
    have hx : mat2ToE4 v.1 = x := congrArg Subtype.val (su2EquivS3.right_inv _)
    obtain ⟨_, h11, h21, h31, _⟩ := spin4ToSO4Cover_diag_entries v
    exact ⟨v, by simp [h11, hx, x]; field_simp [ha_pos.ne']; nlinarith [ha2, hw],
      by simp [h21, hx, x]; field_simp [ha_pos.ne'], by simp [h31, hx, x]; field_simp [ha_pos.ne']⟩

private lemma so4_fix_e0_e1_eq_torus (P : CompactSO4)
    (hPcol0 : ∀ i : Fin 4, P.1 i 0 = (1 : Mat4R) i 0) (hPcol1 : ∀ i : Fin 4, P.1 i 1 = (1 : Mat4R) i 1) :
    ∃ φ : ℝ, P = so4Torus 0 φ := by
  have hPo : P.1 * P.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp P.2.1
  have hPo' : P.1ᵀ * P.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using P.2.1.1
  have hPc0 : P.1 0 0 = 1 ∧ P.1 1 0 = 0 ∧ P.1 2 0 = 0 ∧ P.1 3 0 = 0 := ⟨by simpa using hPcol0 0, by simpa using hPcol0 1, by simpa using hPcol0 2, by simpa using hPcol0 3⟩
  have hPc1 : P.1 0 1 = 0 ∧ P.1 1 1 = 1 ∧ P.1 2 1 = 0 ∧ P.1 3 1 = 0 := ⟨by simpa using hPcol1 0, by simpa using hPcol1 1, by simpa using hPcol1 2, by simpa using hPcol1 3⟩
  have hPr0 : P.1 0 2 = 0 ∧ P.1 0 3 = 0 := by
    have hr := congrFun (congrFun hPo 0) 0; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply_eq, ← sq, hPc0.1, hPc1.1] at hr; exact ⟨by nlinarith, by nlinarith⟩
  have hPr1 : P.1 1 2 = 0 ∧ P.1 1 3 = 0 := by
    have hr := congrFun (congrFun hPo 1) 1; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply_eq, ← sq, hPc0.2.1, hPc1.2.1] at hr; exact ⟨by nlinarith, by nlinarith⟩
  have hnorm2 : P.1 2 2 ^ 2 + P.1 3 2 ^ 2 = 1 := by
    have h := congrFun (congrFun hPo' 2) 2; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply_eq, ← sq, hPr0.1, hPr1.1] at h; linarith
  have hnorm3 : P.1 2 3 ^ 2 + P.1 3 3 ^ 2 = 1 := by
    have h := congrFun (congrFun hPo' 3) 3; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply_eq, ← sq, hPr0.2, hPr1.2] at h; linarith
  have hPdet : P.1 2 2 * P.1 3 3 - P.1 2 3 * P.1 3 2 = 1 := by
    have hd : P.1.det = 1 := P.2.2; rw [fin4_det_of_row0_23 hPr0.1 hPr0.2, hPc0.1, hPc1.1, hPc1.2.1, hPr1.1, hPr1.2] at hd; linarith
  have hPb : P.1 3 3 = P.1 2 2 ∧ P.1 2 3 = -P.1 3 2 :=
    ⟨by nlinarith [sq_nonneg (P.1 2 2 - P.1 3 3), sq_nonneg (P.1 2 3 + P.1 3 2)], by nlinarith [sq_nonneg (P.1 2 2 - P.1 3 3), sq_nonneg (P.1 2 3 + P.1 3 2)]⟩
  let z : ℂ := ⟨P.1 2 2, P.1 3 2⟩; have hz : ‖z‖ = 1 := by rw [Complex.norm_def, Complex.normSq_apply]; simp [z, ← sq, hnorm2]
  set φ := Complex.arg z
  have hcs : Real.cos φ = P.1 2 2 ∧ Real.sin φ = P.1 3 2 :=
    ⟨by simpa [φ, z, hz] using Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hz; norm_num at hz), by simpa [φ, z, hz] using Complex.sin_arg z⟩
  exact ⟨φ, by ext i j; fin_cases i <;> fin_cases j <;> simp [so4Torus, so4TorusMat, hPc0.1, hPc0.2.1,
    hPc0.2.2.1, hPc0.2.2.2, hPc1.1, hPc1.2.1, hPc1.2.2.1, hPc1.2.2.2, hPr0.1, hPr0.2, hPr1.1, hPr1.2, hcs.1, hcs.2, hPb.1, hPb.2]⟩

/-- `spin4ToSO4Cover : CompactSpin4 →* CompactSO4` is surjective. -/
theorem spin4ToSO4Cover_surjective : Function.Surjective spin4ToSO4Cover := by
  intro R
  have hR' : R.1ᵀ * R.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using R.2.1.1
  have hcol0_sq : R.1 0 0 ^ 2 + R.1 1 0 ^ 2 + R.1 2 0 ^ 2 + R.1 3 0 ^ 2 = 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, sq] using congrFun (congrFun hR' 0) 0
  let c : E4 := WithLp.toLp 2 (fun i => R.1 i 0)
  have hc_norm : ‖c‖ = 1 := by
    have hsq : ‖c‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simpa [c, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] using hcol0_sq
    nlinarith [norm_nonneg c]
  let u : CompactSU 2 := s3ToSU2 ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
  have hu_col : ∀ i : Fin 4, (spin4ToSO4Cover (u, 1)).1 i 0 = R.1 i 0 := fun i => by
    rw [spin4ToSO4Cover_apply, e4ToMat2_stdE4_0, inv_one, Matrix.mul_one]; change (mat2ToE4 (u.1 * 1)) i = R.1 i 0; rw [Matrix.mul_one]
    rw [show mat2ToE4 u.1 = c from congrArg Subtype.val (su2EquivS3.right_inv ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩)]
  let Q : CompactSO4 := (spin4ToSO4Cover (u, 1))⁻¹ * R
  have hQcol : ∀ i : Fin 4, Q.1 i 0 = (1 : Mat4R) i 0 := fun i => by
    have hmul : (spin4ToSO4Cover (u, 1))⁻¹.1 * (spin4ToSO4Cover (u, 1)).1 = 1 := (spin4ToSO4Cover (u, 1)).2.1.1
    simpa [Q, Matrix.mul_apply, Fin.sum_univ_four, hu_col] using congrFun (congrFun hmul i) 0
  have hQo : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp Q.2.1
  have hQo' : Q.1ᵀ * Q.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Q.2.1.1
  have hQ01 : Q.1 0 1 = 0 := by
    have hQ00 : Q.1 0 0 = 1 := by simpa using hQcol 0
    have hr := congrFun (congrFun hQo 0) 0; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply_eq, ← sq, hQ00, one_pow] at hr; nlinarith
  have hQcol1_sq : Q.1 1 1 ^ 2 + Q.1 2 1 ^ 2 + Q.1 3 1 ^ 2 = 1 := by
    have h := congrFun (congrFun hQo' 1) 1; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.one_apply_eq, ← sq, hQ01] at h; linarith
  obtain ⟨v, hv1, hv2, hv3⟩ := spin4ToSO4Cover_diag_exists_col1 (Q.1 1 1) (Q.1 2 1) (Q.1 3 1) hQcol1_sq
  have hv_col0 : ∀ i : Fin 4, (spin4ToSO4Cover (v, v)).1 i 0 = (1 : Mat4R) i 0 := fun i => by
    rw [spin4ToSO4Cover_apply, e4ToMat2_stdE4_0, Matrix.mul_one, show v.1 * v⁻¹.1 = 1 from v.2.1.2]; fin_cases i <;> simp [mat2ToE4, Matrix.one_apply]
  have hv_col1 : ∀ i : Fin 4, (spin4ToSO4Cover (v, v)).1 i 1 = Q.1 i 1 := fun i => by
    fin_cases i; · simpa [hQ01] using (spin4ToSO4Cover_diag_entries v).1
    · exact hv1
    · exact hv2
    · exact hv3
  let P : CompactSO4 := (spin4ToSO4Cover (v, v))⁻¹ * Q
  have hmulv : (spin4ToSO4Cover (v, v))⁻¹.1 * (spin4ToSO4Cover (v, v)).1 = 1 := (spin4ToSO4Cover (v, v)).2.1.1
  obtain ⟨φ, hPeq⟩ := so4_fix_e0_e1_eq_torus P
    (fun i => by simpa [P, Matrix.mul_apply, Fin.sum_univ_four, hQcol, hv_col0] using congrFun (congrFun hmulv i) 0)
    (fun i => by simpa [P, Matrix.mul_apply, Fin.sum_univ_four, hv_col1] using congrFun (congrFun hmulv i) 1)
  refine ⟨(u * v * su2Torus (φ / 2), v * su2Torus (φ / 2)), ?_⟩
  rw [show (u * v * su2Torus (φ / 2), v * su2Torus (φ / 2)) = (u, 1) * (v, v) * (su2Torus (φ / 2), su2Torus (φ / 2)) from Prod.ext rfl (by simp),
    map_mul, map_mul, spin4ToSO4Cover_torus, sub_self, add_halves, ← hPeq]; simp [P, Q]

/-- Maximal-torus conjugacy on `SO(4)`: every `R ∈ SO(4)` is conjugate to `so4Torus θ₁ θ₂`. -/
theorem so4_exists_conj_torus (R : CompactSO4) : ∃ (h : CompactSO4) (θ₁ θ₂ : ℝ), h * R * h⁻¹ = so4Torus θ₁ θ₂ := by
  obtain ⟨p, rfl⟩ := spin4ToSO4Cover_surjective R; obtain ⟨h, α, β, hh⟩ := spin4_exists_conj_torus p
  exact ⟨spin4ToSO4Cover h, α - β, α + β, by rw [← map_inv, ← map_mul, ← map_mul, hh, spin4ToSO4Cover_torus]⟩

/-! ### 3. Normalized `SO(4)` Haar Measure and Exact Rank-2 `D₂` Weyl Integration Formula -/

/-- Normalized bi-invariant Haar probability measure on `SO(4)` pushed forward from `Spin(4)`. -/
def so4HaarMeasure : Measure CompactSO4 := spin4HaarMeasure.map spin4ToSO4Cover
private lemma haar_map_surj {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [MeasurableSpace G] [MeasurableSpace H]
    [BorelSpace G] [BorelSpace H] (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    [Measure.IsMulRightInvariant μ] (φ : G →* H) (hφ : Continuous φ) (hsurj : Function.Surjective φ) :
    IsProbabilityMeasure (μ.map φ) ∧ Measure.IsMulLeftInvariant (μ.map φ) ∧ Measure.IsMulRightInvariant (μ.map φ) ∧ Measure.IsHaarMeasure (μ.map φ) := by
  have hprob : IsProbabilityMeasure (μ.map φ) := ⟨by rw [Measure.map_apply hφ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hL : Measure.IsMulLeftInvariant (μ.map φ) := ⟨fun h => by
    obtain ⟨g, rfl⟩ := hsurj h; rw [Measure.map_map (continuous_const_mul (φ g)).measurable hφ.measurable,
      show (fun x => φ g * x) ∘ (φ : G → H) = (φ : G → H) ∘ (fun x => g * x) from funext fun x => (map_mul φ g x).symm,
      ← Measure.map_map hφ.measurable (continuous_const_mul g).measurable, map_mul_left_eq_self]⟩
  have hR : Measure.IsMulRightInvariant (μ.map φ) := ⟨fun h => by
    obtain ⟨g, rfl⟩ := hsurj h; rw [Measure.map_map (continuous_mul_const (φ g)).measurable hφ.measurable,
      show (fun x => x * φ g) ∘ (φ : G → H) = (φ : G → H) ∘ (fun x => x * g) from funext fun x => (map_mul φ x g).symm,
      ← Measure.map_map hφ.measurable (continuous_mul_const g).measurable, map_mul_right_eq_self]⟩
  exact ⟨hprob, hL, hR, Measure.isHaarMeasure_of_isCompact_nonempty_interior (μ.map φ) Set.univ isCompact_univ (by simp [Set.univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])⟩
instance so4HaarMeasure_isProbability : IsProbabilityMeasure so4HaarMeasure := (haar_map_surj spin4HaarMeasure spin4ToSO4Cover continuous_spin4ToSO4Cover spin4ToSO4Cover_surjective).1
instance so4HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant so4HaarMeasure := (haar_map_surj spin4HaarMeasure spin4ToSO4Cover continuous_spin4ToSO4Cover spin4ToSO4Cover_surjective).2.1
instance so4HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant so4HaarMeasure := (haar_map_surj spin4HaarMeasure spin4ToSO4Cover continuous_spin4ToSO4Cover spin4ToSO4Cover_surjective).2.2.1
instance so4HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure so4HaarMeasure := (haar_map_surj spin4HaarMeasure spin4ToSO4Cover continuous_spin4ToSO4Cover spin4ToSO4Cover_surjective).2.2.2

/-- Every normalized Haar probability measure on `CompactSO4` equals `so4HaarMeasure`. -/
theorem so4HaarMeasure_unique (μ : Measure CompactSO4) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] : μ = so4HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ so4HaarMeasure

private lemma double_periodic_pm_change {G : ℝ → ℝ → ℂ} (hcont : Continuous fun p : ℝ × ℝ => G p.1 p.2)
    (hper1 : ∀ x y, G (x + 2 * Real.pi) y = G x y) (hper2 : ∀ x y, G x (y + 2 * Real.pi) = G x y) :
    ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), G (α - β) (α + β) =
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂ := by
  have hpi0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hswap : ∀ (K : ℝ → ℝ → ℂ), Continuous (fun p : ℝ × ℝ => K p.1 p.2) →
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), K x y = ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), K x y := fun K hK => by
    simp only [intervalIntegral.integral_of_le hpi0]; refine MeasureTheory.integral_integral_swap ?_; rw [Measure.prod_restrict]
    exact (hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hshift1 : ∀ β : ℝ, ∫ α in (0 : ℝ)..(2 * Real.pi), G (α - β) (α + β) = ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), G θ₁ (θ₁ + 2 * β) := fun β => by
    let ψ : ℝ → ℂ := fun θ₁ => G θ₁ (θ₁ + 2 * β)
    have hper : Function.Periodic ψ (2 * Real.pi) := fun θ₁ => by simp only [ψ, show θ₁ + 2 * Real.pi + 2 * β = (θ₁ + 2 * β) + 2 * Real.pi by ring, hper1, hper2]
    rw [intervalIntegral.integral_congr (fun α _ => show G (α - β) (α + β) = ψ (α - β) by simp only [ψ]; congr 1; ring),
      intervalIntegral.integral_comp_sub_right ψ β, zero_sub, sub_eq_add_neg, add_comm (2 * Real.pi) (-β)]; simpa using hper.intervalIntegral_add_eq (-β) 0
  have hinner2 : ∀ θ₁ : ℝ, ∫ β in (0 : ℝ)..(2 * Real.pi), G θ₁ (θ₁ + 2 * β) = ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂ := fun θ₁ => by
    let h : ℝ → ℂ := fun u => G θ₁ (θ₁ + u); have hh_cont : Continuous h := hcont.comp (continuous_const.prodMk (continuous_const.add continuous_id))
    have hh_per : Function.Periodic h (2 * Real.pi) := fun u => by simp only [h, show θ₁ + (u + 2 * Real.pi) = (θ₁ + u) + 2 * Real.pi by ring, hper2]
    have hmul := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ)) (f := h) two_ne_zero
    simp only [mul_zero, Complex.real_smul] at hmul
    have h4pi : ∫ u in (0 : ℝ)..(2 * (2 * Real.pi)), h u = 2 * ∫ u in (0 : ℝ)..(2 * Real.pi), h u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hh_cont.intervalIntegrable 0 (2 * Real.pi)) (hh_cont.intervalIntegrable (2 * Real.pi) (2 * (2 * Real.pi))),
        show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring, hh_per.intervalIntegral_add_eq (2 * Real.pi) 0, zero_add]; ring
    have hsub_u : ∫ u in (0 : ℝ)..(2 * Real.pi), h u = ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂ := by
      rw [show (∫ u in (0 : ℝ)..(2 * Real.pi), h u) = ∫ θ₂ in θ₁..(θ₁ + 2 * Real.pi), G θ₁ θ₂ by simp [h, intervalIntegral.integral_comp_add_left (fun θ₂ => G θ₁ θ₂) θ₁]]
      simpa using (show Function.Periodic (fun θ₂ => G θ₁ θ₂) (2 * Real.pi) from hper2 θ₁).intervalIntegral_add_eq θ₁ 0
    change ∫ β in (0 : ℝ)..(2 * Real.pi), h (2 * β) = _; rw [hmul, h4pi, hsub_u]; push_cast; ring
  rw [hswap (fun α β => G (α - β) (α + β)) (hcont.comp ((continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)))]
  simp_rw [hshift1]
  rw [hswap (fun β θ₁ => G θ₁ (θ₁ + 2 * β)) (hcont.comp (continuous_snd.prodMk (continuous_snd.add ((continuous_const (y := (2 : ℝ))).mul continuous_fst))))]
  exact intervalIntegral.integral_congr fun θ₁ _ => hinner2 θ₁

/-- Exact rank-2 `SO(4)` (`D₂`) Haar-measure Weyl integration formula on `[0, 2π]²` (`|W(D₂)| = 4`). -/
theorem so4_haar_weyl_integration_formula (μ : Measure CompactSO4) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] (f : CompactSO4 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ R, f R ∂μ = ((1 : ℂ) / (4 * (2 * Real.pi) ^ 2)) *
      ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        f (so4Torus θ₁ θ₂) * ((4 * (Real.cos θ₁ - Real.cos θ₂) ^ 2 : ℝ) : ℂ) := by
  rw [so4HaarMeasure_unique μ, so4HaarMeasure,
    integral_map continuous_spin4ToSO4Cover.measurable.aemeasurable hcont.aestronglyMeasurable,
    spin4_haar_weyl_integration_formula spin4HaarMeasure (fun p => f (spin4ToSO4Cover p))
      (hcont.comp continuous_spin4ToSO4Cover) (fun g h => by simp [map_mul, map_inv, hclass])]
  congr 1
  have hw_eq : ∀ α β : ℝ, ‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 *
      ‖Complex.exp ((β : ℂ) * Complex.I) - Complex.exp (-((β : ℂ) * Complex.I))‖ ^ 2 = 4 * (Real.cos (α - β) - Real.cos (α + β)) ^ 2 := fun α β => by
    have h1 : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ^ 2 = 4 * Real.sin θ ^ 2 := fun θ => by
      have hd : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) = ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [hd, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [h1 α, h1 β, Real.cos_sub, Real.cos_add]; ring
  let G : ℝ → ℝ → ℂ := fun θ₁ θ₂ => f (so4Torus θ₁ θ₂) * ((4 * (Real.cos θ₁ - Real.cos θ₂) ^ 2 : ℝ) : ℂ)
  rw [show ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), f (spin4ToSO4Cover (su2Torus α, su2Torus β)) *
        ((‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 *
          ‖Complex.exp ((β : ℂ) * Complex.I) - Complex.exp (-((β : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
      ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi), G (α - β) (α + β) from
    intervalIntegral.integral_congr fun α _ => intervalIntegral.integral_congr fun β _ => by simp only [G, spin4ToSO4Cover_torus, hw_eq α β]]
  exact double_periodic_pm_change ((hcont.comp continuous_so4Torus).mul (Complex.continuous_ofReal.comp (by fun_prop)))
    (fun x y => by simp only [G, so4Torus_periodic_left, Real.cos_add_two_pi])
    (fun x y => by simp only [G, so4Torus_periodic_right, Real.cos_add_two_pi])

/-- Normalization sanity check: the rank-2 `SO(4)` (`D₂`) Weyl weight integrates to `1` on `[0, 2π]²`. -/
theorem so4_haar_weyl_norm_one : ((1 : ℂ) / (4 * (2 * Real.pi) ^ 2)) *
    ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ((4 * (Real.cos θ₁ - Real.cos θ₂) ^ 2 : ℝ) : ℂ) = 1 := by
  have h := so4_haar_weyl_integration_formula so4HaarMeasure (fun _ => (1 : ℂ)) continuous_const (fun _ _ => rfl)
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, one_mul] at h; exact h.symm

/-- Root-product identity: `4 (cos θ₁ - cos θ₂)² = ‖e^{i(θ₁ - θ₂)} - 1‖² · ‖e^{i(θ₁ + θ₂)} - 1‖²` (`D₂` roots). -/
theorem so4_weyl_weight_eq_roots (θ₁ θ₂ : ℝ) : 4 * (Real.cos θ₁ - Real.cos θ₂) ^ 2 =
    ‖Complex.exp (Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ)) - 1‖ ^ 2 * ‖Complex.exp (Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ)) - 1‖ ^ 2 := by
  have hroot : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos t := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_comm Complex.I (t : ℂ)]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hroot (θ₁ - θ₂), hroot (θ₁ + θ₂), Real.cos_sub, Real.cos_add]; nlinarith [Real.sin_sq_add_cos_sq θ₁, Real.sin_sq_add_cos_sq θ₂]

/-! ### 4. Single-Valued `SO(4)` Characters and Haar-Measure Schur Orthogonality -/

private def so4Lift (R : CompactSO4) : CompactSpin4 := (spin4ToSO4Cover_surjective R).choose
private lemma spin4ToSO4Cover_so4Lift (R : CompactSO4) : spin4ToSO4Cover (so4Lift R) = R := (spin4ToSO4Cover_surjective R).choose_spec
lemma su2SpinGroupChar_negOne_mul (n : ℕ) (U : CompactSU 2) : su2SpinGroupChar n (su2NegOne * U) = (-1 : ℂ) ^ n * su2SpinGroupChar n U := by
  simp only [su2SpinGroupChar, groupChar, map_mul, su2SpinGroupRep_negOne]
  change LinearMap.trace ℂ (SU2SpinSpace n) ((((-1 : ℂ) ^ n) • LinearMap.id) ∘ₗ su2SpinGroupRep n U) = _
  rw [LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul]
lemma spin4Char_negOne_mul (nL nR : ℕ) (p : CompactSpin4) :
    spin4Char nL nR ((su2NegOne, su2NegOne) * p) = (-1 : ℂ) ^ (nL + nR) * spin4Char nL nR p := by
  simp only [spin4Char, Prod.fst_mul, Prod.snd_mul, su2SpinGroupChar_negOne_mul, pow_add]; ring
private lemma spin4Char_eq_of_spin4ToSO4Cover_eq {nL nR : ℕ} (hpar : nL % 2 = nR % 2)
    {p q : CompactSpin4} (h : spin4ToSO4Cover p = spin4ToSO4Cover q) : spin4Char nL nR p = spin4Char nL nR q := by
  rcases (spin4ToSO4Cover_ker_iff (p * q⁻¹)).mp (by rw [map_mul, map_inv, h, mul_inv_cancel]) with h1 | h1
  · rw [eq_of_mul_inv_eq_one h1]
  · rw [show p = (su2NegOne, su2NegOne) * q by rw [← h1]; simp, spin4Char_negOne_mul]
    obtain ⟨k, hk⟩ : ∃ k, nL + nR = 2 * k := ⟨(nL + nR) / 2, by omega⟩; rw [hk, pow_mul]; norm_num

/-- Character of the `(j_L, j_R) = (nL/2, nR/2)` representation on `SO(4)` (single-valued when `nL % 2 = nR % 2`). -/
def so4Char (nL nR : ℕ) (R : CompactSO4) : ℂ := spin4Char nL nR (so4Lift R)
lemma so4Char_spin4ToSO4Cover {nL nR : ℕ} (hpar : nL % 2 = nR % 2) (p : CompactSpin4) :
    so4Char nL nR (spin4ToSO4Cover p) = spin4Char nL nR p := spin4Char_eq_of_spin4ToSO4Cover_eq hpar (spin4ToSO4Cover_so4Lift _)
lemma so4Char_one {nL nR : ℕ} (hpar : nL % 2 = nR % 2) : so4Char nL nR 1 = ((nL + 1 : ℂ) * (nR + 1 : ℂ)) := by
  rw [← map_one spin4ToSO4Cover, so4Char_spin4ToSO4Cover hpar, spin4Char_one]
lemma so4Char_conj {nL nR : ℕ} (hpar : nL % 2 = nR % 2) (g h : CompactSO4) : so4Char nL nR (h * g * h⁻¹) = so4Char nL nR g := by
  obtain ⟨pg, rfl⟩ := spin4ToSO4Cover_surjective g; obtain ⟨ph, rfl⟩ := spin4ToSO4Cover_surjective h
  rw [← map_inv, ← map_mul, ← map_mul, so4Char_spin4ToSO4Cover hpar, so4Char_spin4ToSO4Cover hpar, spin4Char_conj]
lemma continuous_so4Char {nL nR : ℕ} (hpar : nL % 2 = nR % 2) : Continuous (so4Char nL nR) :=
  (continuous_spin4ToSO4Cover.isClosedMap.isQuotientMap continuous_spin4ToSO4Cover spin4ToSO4Cover_surjective).continuous_iff.mpr <| by
    simpa only [Function.comp_def, so4Char_spin4ToSO4Cover hpar] using continuous_spin4Char nL nR

/-- Spinor parity sanity check: left-handed Weyl spinor `(1, 0)` picks up `-1` on the kernel `(-1, -1)`. -/
theorem spin4_weyl_spinor_double_valued : spin4Char 1 0 (su2NegOne, su2NegOne) = -(spin4Char 1 0 1) ∧ spin4Char 1 0 1 = 2 := by
  have h1 : spin4Char 1 0 1 = 2 := by rw [spin4Char_one]; norm_num
  refine ⟨?_, h1⟩; have h := spin4Char_negOne_mul 1 0 1; rw [mul_one] at h; rw [h]; norm_num

/-- Haar-measure Schur character orthogonality on `SO(4)` for all single-valued irreps (`nL ≡ nR (mod 2)`). -/
theorem so4_haar_schur_character_orthogonality (μ : Measure CompactSO4) [Measure.IsHaarMeasure μ]
    [IsProbabilityMeasure μ] {nL nR nL' nR' : ℕ} (hpar : nL % 2 = nR % 2) (hpar' : nL' % 2 = nR' % 2) :
    ∫ R, star (so4Char nL nR R) * so4Char nL' nR' R ∂μ = if nL = nL' ∧ nR = nR' then (1 : ℂ) else 0 := by
  rw [so4HaarMeasure_unique μ, so4HaarMeasure,
    integral_map (f := fun R => star (so4Char nL nR R) * so4Char nL' nR' R) continuous_spin4ToSO4Cover.measurable.aemeasurable
      ((continuous_star.comp (continuous_so4Char hpar)).mul (continuous_so4Char hpar')).aestronglyMeasurable]
  simp_rw [so4Char_spin4ToSO4Cover hpar, so4Char_spin4ToSO4Cover hpar']
  exact spin4_haar_schur_character_orthogonality spin4HaarMeasure nL nR nL' nR'

/-! ### 5. Master Summary Theorem -/

/-- Master theorem bundling normalized bi-invariant Haar measures, Haar uniqueness, maximal-torus
conjugacy, the double cover `Spin(4) → SO(4)`, exact rank-2 Weyl integration formulas,
normalization checks, and Haar-measure Schur character orthogonality for `Spin(4)` and `SO(4)`. -/
theorem compact_spin4_so4_haar_weyl_master :
    (Measure.IsHaarMeasure spin4HaarMeasure ∧ Measure.IsMulRightInvariant spin4HaarMeasure ∧ IsProbabilityMeasure spin4HaarMeasure ∧
      (∀ (μ : Measure CompactSpin4) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = spin4HaarMeasure) ∧
      (∀ p : CompactSpin4, ∃ (h : CompactSpin4) (α β : ℝ), h * p * h⁻¹ = (su2Torus α, su2Torus β)) ∧
      (∀ (μ : Measure CompactSpin4) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (f : CompactSpin4 → ℂ),
        Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ p, f p ∂μ = ((1 : ℂ) / (4 * (2 * Real.pi) ^ 2)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
          f (su2Torus α, su2Torus β) * ((‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 *
            ‖Complex.exp ((β : ℂ) * Complex.I) - Complex.exp (-((β : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)) ∧
      (((1 : ℂ) / (4 * (2 * Real.pi) ^ 2)) * ∫ α in (0 : ℝ)..(2 * Real.pi), ∫ β in (0 : ℝ)..(2 * Real.pi),
        ((‖Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (-((α : ℂ) * Complex.I))‖ ^ 2 *
          ‖Complex.exp ((β : ℂ) * Complex.I) - Complex.exp (-((β : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) = 1) ∧
      (∀ (μ : Measure CompactSpin4) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (nL nR nL' nR' : ℕ),
        ∫ p, star (spin4Char nL nR p) * spin4Char nL' nR' p ∂μ = if nL = nL' ∧ nR = nR' then (1 : ℂ) else 0)) ∧
    (Function.Surjective spin4ToSO4Cover ∧ (∀ p : CompactSpin4, spin4ToSO4Cover p = 1 ↔ p = (1, 1) ∨ p = (su2NegOne, su2NegOne)) ∧
      Measure.IsHaarMeasure so4HaarMeasure ∧ Measure.IsMulRightInvariant so4HaarMeasure ∧ IsProbabilityMeasure so4HaarMeasure ∧
      (∀ (μ : Measure CompactSO4) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = so4HaarMeasure) ∧
      (∀ R : CompactSO4, ∃ (h : CompactSO4) (θ₁ θ₂ : ℝ), h * R * h⁻¹ = so4Torus θ₁ θ₂) ∧
      (∀ (μ : Measure CompactSO4) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (f : CompactSO4 → ℂ),
        Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ R, f R ∂μ = ((1 : ℂ) / (4 * (2 * Real.pi) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
          f (so4Torus θ₁ θ₂) * ((4 * (Real.cos θ₁ - Real.cos θ₂) ^ 2 : ℝ) : ℂ)) ∧
      (((1 : ℂ) / (4 * (2 * Real.pi) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi),
        ((4 * (Real.cos θ₁ - Real.cos θ₂) ^ 2 : ℝ) : ℂ) = 1) ∧
      (∀ (μ : Measure CompactSO4) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (nL nR nL' nR' : ℕ),
        nL % 2 = nR % 2 → nL' % 2 = nR' % 2 →
        ∫ R, star (so4Char nL nR R) * so4Char nL' nR' R ∂μ = if nL = nL' ∧ nR = nR' then (1 : ℂ) else 0)) :=
  ⟨⟨spin4HaarMeasure_isHaarMeasure, spin4HaarMeasure_isMulRightInvariant, spin4HaarMeasure_isProbability,
      fun μ _ _ => spin4HaarMeasure_unique μ, spin4_exists_conj_torus,
      fun μ _ _ f hc hcl => spin4_haar_weyl_integration_formula μ f hc hcl, spin4_haar_weyl_norm_one,
      fun μ _ _ nL nR nL' nR' => spin4_haar_schur_character_orthogonality μ nL nR nL' nR'⟩,
   ⟨spin4ToSO4Cover_surjective, spin4ToSO4Cover_ker_iff, so4HaarMeasure_isHaarMeasure, so4HaarMeasure_isMulRightInvariant,
      so4HaarMeasure_isProbability, fun μ _ _ => so4HaarMeasure_unique μ, so4_exists_conj_torus,
      fun μ _ _ f hc hcl => so4_haar_weyl_integration_formula μ f hc hcl, so4_haar_weyl_norm_one,
      fun μ _ _ _ _ _ _ h h' => so4_haar_schur_character_orthogonality μ h h'⟩⟩

end
end EverythingIsALie.CompactLie