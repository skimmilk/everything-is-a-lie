/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.GroupCharacters
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Genuine Haar-Measure Weyl Integration Formula for Compact `SU(2)`

Constructs the normalized bi-invariant Haar probability measure on `CompactSU 2` via
`CompactSU 2 ≃ₜ S³ ⊂ ℝ⁴` and `MeasureTheory.Measure.toSphere`, proves Mathlib's `IsHaarMeasure`,
`IsMulRightInvariant`, `IsProbabilityMeasure`, and Haar uniqueness, derives the Weyl integration
formula for continuous class functions, and deduces Haar-measure Schur character orthogonality.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal Pointwise
open MeasureTheory Metric Set
noncomputable section
private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := Metric.sphere (0 : E4) 1
private def mkMat2 (a b c d : ℂ) : Mat2 := Matrix.of ![![a, b], ![c, d]]
@[simp] private lemma mkMat2_00 (a b c d : ℂ) : mkMat2 a b c d 0 0 = a := rfl
@[simp] private lemma mkMat2_01 (a b c d : ℂ) : mkMat2 a b c d 0 1 = b := rfl
@[simp] private lemma mkMat2_10 (a b c d : ℂ) : mkMat2 a b c d 1 0 = c := rfl
@[simp] private lemma mkMat2_11 (a b c d : ℂ) : mkMat2 a b c d 1 1 = d := rfl

/-! ### 1. Topological / Borel Group Structure and `CompactSU 2 ≃ₜ S³` -/

instance instContinuousInvCompactSU (n : ℕ) : ContinuousInv (CompactSU n) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩
instance instIsTopologicalGroupCompactSU (n : ℕ) : IsTopologicalGroup (CompactSU n) where
instance instMeasurableSpaceCompactSU (n : ℕ) : MeasurableSpace (CompactSU n) := borel (CompactSU n)
instance instBorelSpaceCompactSU (n : ℕ) : BorelSpace (CompactSU n) := ⟨rfl⟩

/-- Coordinate map `Mat₂(ℂ) → ℝ⁴` extracting `(Re U₀₀, Im U₀₀, Re U₀₁, Im U₀₁)`. -/
def mat2ToE4 : Mat2 →ₗ[ℝ] E4 :=
  ⟨⟨fun M => WithLp.toLp 2 ![(M 0 0).re, (M 0 0).im, (M 0 1).re, (M 0 1).im],
    fun _ _ => by ext i; fin_cases i <;> simp [Matrix.add_apply]⟩,
    fun _ _ => by ext i; fin_cases i <;> simp [Matrix.smul_apply]⟩
/-- Quaternion embedding `ℝ⁴ → Mat₂(ℂ)` realizing `S³ ⊂ ℝ⁴` as `SU(2)`. -/
def e4ToMat2 : E4 →ₗ[ℝ] Mat2 :=
  ⟨⟨fun x => mkMat2 ⟨x 0, x 1⟩ ⟨x 2, x 3⟩ ⟨-x 2, x 3⟩ ⟨x 0, -x 1⟩,
    fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.add_apply] <;> ring⟩,
    fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Matrix.smul_apply]⟩
/-- Explicit coordinate map `CompactSU 2 → ℝ⁴`. -/
def su2ToR4 (U : CompactSU 2) : Fin 4 → ℝ := ![(U.1 0 0).re, (U.1 0 0).im, (U.1 0 1).re, (U.1 0 1).im]
private lemma e4_norm_sq (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
private lemma e4_norm_eq_one_iff (x : E4) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 :=
  ⟨fun h => by rw [← e4_norm_sq, h]; norm_num, fun h => by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [e4_norm_sq, h]
    nlinarith [norm_nonneg x]⟩
private lemma mat2ToE4_e4ToMat2 (x : E4) : mat2ToE4 (e4ToMat2 x) = x := by ext i; fin_cases i <;> simp [mat2ToE4, e4ToMat2]
private lemma su2_entries (U : CompactSU 2) :
    U.1 1 0 = -star (U.1 0 1) ∧ U.1 1 1 = star (U.1 0 0) ∧ ‖mat2ToE4 U.1‖ = 1 := by
  have hdet : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by simpa [Matrix.det_fin_two] using U.2.2
  let adj : Mat2 := mkMat2 (U.1 1 1) (-U.1 0 1) (-U.1 1 0) (U.1 0 0)
  have hadj : U.1 * adj = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adj, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hstar : star U.1 = adj := by rw [← Matrix.mul_one (star U.1), ← hadj, ← Matrix.mul_assoc, U.2.1.1, Matrix.one_mul]
  have h00 := congrArg Complex.re (show U.1 0 0 * star (U.1 0 0) + U.1 0 1 * star (U.1 0 1) = 1 by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] using congrFun (congrFun U.2.1.2 0) 0)
  simp [Complex.mul_re] at h00
  exact ⟨by have h := congrFun (congrFun hstar 1) 0; simp only [adj, Matrix.star_apply, mkMat2_10] at h; linear_combination h,
    by simpa [adj, Matrix.star_apply] using (congrFun (congrFun hstar 0) 0).symm,
    (e4_norm_eq_one_iff _).mpr (by simp [mat2ToE4]; linarith)⟩
private lemma e4ToMat2_mat2ToE4_of_su2 (U : CompactSU 2) : e4ToMat2 (mat2ToE4 U.1) = U.1 := by
  obtain ⟨h10, h11, _⟩ := su2_entries U
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [e4ToMat2, mat2ToE4, h10, h11]
private lemma e4ToMat2_mul_closed (p x : E4) :
    e4ToMat2 (mat2ToE4 (e4ToMat2 p * e4ToMat2 x)) = e4ToMat2 p * e4ToMat2 x := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [e4ToMat2, mat2ToE4, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
private lemma e4ToMat2_mem_su2 {x : E4} (hx : ‖x‖ = 1) : e4ToMat2 x ∈ CompactSU 2 := by
  have h1 := (e4_norm_eq_one_iff x).mp hx
  change e4ToMat2 x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by rw [Matrix.det_fin_two]; apply Complex.ext <;> simp [e4ToMat2] <;> nlinarith⟩
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [e4ToMat2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> nlinarith

/-- Inverse map `S³ → CompactSU 2`. -/
def s3ToSU2 (x : S3) : CompactSU 2 := ⟨e4ToMat2 x.1, e4ToMat2_mem_su2 (mem_sphere_zero_iff_norm.mp x.2)⟩
/-- Explicit homeomorphism `CompactSU 2 ≃ₜ S³ ⊂ ℝ⁴`. -/
def su2EquivS3 : CompactSU 2 ≃ₜ S3 where
  toFun U := ⟨mat2ToE4 U.1, mem_sphere_zero_iff_norm.mpr (su2_entries U).2.2⟩
  invFun := s3ToSU2
  left_inv U := Subtype.ext (e4ToMat2_mat2ToE4_of_su2 U)
  right_inv x := Subtype.ext (mat2ToE4_e4ToMat2 x.1)
  continuous_toFun := ((mat2ToE4.continuous_of_finiteDimensional).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((e4ToMat2.continuous_of_finiteDimensional).comp continuous_subtype_val).subtype_mk _

/-! ### 2. Orthogonal Left/Right `SU(2)` Actions and Bi-Invariant Haar Measure -/

private lemma norm_mat2ToE4_mul_e4 (p x : E4) : ‖mat2ToE4 (e4ToMat2 p * e4ToMat2 x)‖ = ‖p‖ * ‖x‖ := by
  have hsq : ‖mat2ToE4 (e4ToMat2 p * e4ToMat2 x)‖ ^ 2 = (‖p‖ * ‖x‖) ^ 2 := by
    rw [mul_pow, e4_norm_sq, e4_norm_sq, e4_norm_sq]; simp [mat2ToE4, e4ToMat2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  nlinarith [norm_nonneg (mat2ToE4 (e4ToMat2 p * e4ToMat2 x)), mul_nonneg (norm_nonneg p) (norm_nonneg x)]
/-- Left multiplication by `V ∈ SU(2)` as an orthogonal linear isometry `ℝ⁴ ≃ₗᵢ[ℝ] ℝ⁴`. -/
def su2LeftRot (V : CompactSU 2) : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := ⟨⟨⟨fun x => mat2ToE4 (V.1 * e4ToMat2 x), fun _ _ => by simp [Matrix.mul_add]⟩, fun _ _ => by simp⟩,
    fun x => mat2ToE4 (V⁻¹.1 * e4ToMat2 x),
    fun x => by dsimp only; rw [← e4ToMat2_mat2ToE4_of_su2 V, e4ToMat2_mul_closed, e4ToMat2_mat2ToE4_of_su2 V,
      ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul, mat2ToE4_e4ToMat2],
    fun x => by dsimp only; rw [← e4ToMat2_mat2ToE4_of_su2 V⁻¹, e4ToMat2_mul_closed, e4ToMat2_mat2ToE4_of_su2 V⁻¹,
      ← Matrix.mul_assoc, show V.1 * V⁻¹.1 = 1 from V.2.1.2, Matrix.one_mul, mat2ToE4_e4ToMat2]⟩
  norm_map' x := by change ‖mat2ToE4 (V.1 * e4ToMat2 x)‖ = ‖x‖; rw [← e4ToMat2_mat2ToE4_of_su2 V, norm_mat2ToE4_mul_e4, (su2_entries V).2.2, one_mul]
/-- Right multiplication by `V ∈ SU(2)` as an orthogonal linear isometry `ℝ⁴ ≃ₗᵢ[ℝ] ℝ⁴`. -/
def su2RightRot (V : CompactSU 2) : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := ⟨⟨⟨fun x => mat2ToE4 (e4ToMat2 x * V.1), fun _ _ => by simp [Matrix.add_mul]⟩, fun _ _ => by simp⟩,
    fun x => mat2ToE4 (e4ToMat2 x * V⁻¹.1),
    fun x => by dsimp only; rw [← e4ToMat2_mat2ToE4_of_su2 V, e4ToMat2_mul_closed, e4ToMat2_mat2ToE4_of_su2 V,
      Matrix.mul_assoc, show V.1 * V⁻¹.1 = 1 from V.2.1.2, Matrix.mul_one, mat2ToE4_e4ToMat2],
    fun x => by dsimp only; rw [← e4ToMat2_mat2ToE4_of_su2 V⁻¹, e4ToMat2_mul_closed, e4ToMat2_mat2ToE4_of_su2 V⁻¹,
      Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.mul_one, mat2ToE4_e4ToMat2]⟩
  norm_map' x := by change ‖mat2ToE4 (e4ToMat2 x * V.1)‖ = ‖x‖; rw [← e4ToMat2_mat2ToE4_of_su2 V, norm_mat2ToE4_mul_e4, (su2_entries V).2.2, mul_one]

private def sphereIso (L : E4 ≃ₗᵢ[ℝ] E4) (x : S3) : S3 :=
  ⟨L x.1, mem_sphere_zero_iff_norm.mpr (by rw [L.norm_map, mem_sphere_zero_iff_norm.mp x.2])⟩
private lemma toSphere_map_sphereIso (L : E4 ≃ₗᵢ[ℝ] E4) :
    Measure.map (sphereIso L) (volume : Measure E4).toSphere = (volume : Measure E4).toSphere := by
  have hLs : Measurable (sphereIso L) := ((L.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  ext s hs; rw [Measure.map_apply hLs hs, Measure.toSphere_apply' _ (hLs hs), Measure.toSphere_apply' _ hs]
  have hpre : Ioo (0 : ℝ) 1 • ((↑) '' (sphereIso L ⁻¹' s)) = L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext y; simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]; constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨r, hr, L x.1, ⟨sphereIso L x, hx, rfl⟩, (map_smul L r x.1).symm⟩
    · rintro ⟨r, hr, _, ⟨z, hz, rfl⟩, hy⟩; exact ⟨r, hr, L.symm z.1, ⟨sphereIso L.symm z, by simpa [sphereIso] using hz, rfl⟩,
        L.injective (by rw [map_smul, L.apply_symm_apply]; exact hy)⟩
  have hcone : Ioo (0 : ℝ) 1 • ((↑) '' s) = (Subtype.val ∘ (homeomorphUnitSphereProd E4).symm) '' (s ×ˢ Iio ⟨1, mem_Ioi.2 one_pos⟩) := by
    ext y; simp only [Set.mem_smul, Set.mem_image, Set.mem_prod, Set.mem_Iio, Set.mem_Ioo, Function.comp_apply]; constructor
    · rintro ⟨r, ⟨hr0, hr1⟩, _, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨(u, ⟨r, hr0⟩), ⟨hu, Subtype.mk_lt_mk.mpr hr1⟩, rfl⟩
    · rintro ⟨⟨u, ⟨r, hr0⟩⟩, ⟨hu, hr1⟩, rfl⟩; exact ⟨r, ⟨hr0, Subtype.mk_lt_mk.mp hr1⟩, u.1, ⟨u, hu, rfl⟩, rfl⟩
  rw [hpre, L.measurePreserving.measure_preimage (hcone ▸ (((MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comp
    (Homeomorph.measurableEmbedding (homeomorphUnitSphereProd E4).symm)).measurableSet_image.mpr (hs.prod measurableSet_Iio)).nullMeasurableSet)]

/-- Normalized bi-invariant Haar probability measure on `CompactSU 2` induced by `S³ ⊂ ℝ⁴`. -/
def su2HaarMeasure : Measure (CompactSU 2) :=
  ENNReal.ofReal (1 / (2 * Real.pi ^ 2)) • Measure.map su2EquivS3.symm (volume : Measure E4).toSphere
/-- `su2HaarMeasure` is a probability measure on `CompactSU 2`. -/
instance su2HaarMeasure_isProbability : IsProbabilityMeasure su2HaarMeasure := ⟨by
  have huniv : (volume : Measure E4).toSphere Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace, Fintype.card_fin,
      InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp) (0 : E4) 1]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.factorial_two, Nat.cast_ofNat]
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]; congr 1; ring
  simp only [su2HaarMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply su2EquivS3.symm.continuous.measurable MeasurableSet.univ, Set.preimage_univ, huniv]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2)),
    one_div_mul_cancel (by positivity : (2 * Real.pi ^ 2 : ℝ) ≠ 0), ENNReal.ofReal_one]⟩
private lemma su2HaarMeasure_map_of_iso {φ : CompactSU 2 → CompactSU 2} (hφ : Continuous φ)
    (L : E4 ≃ₗᵢ[ℝ] E4) (hcomp : φ ∘ su2EquivS3.symm = su2EquivS3.symm ∘ sphereIso L) :
    Measure.map φ su2HaarMeasure = su2HaarMeasure := by
  have hLm : Measurable (sphereIso L) := ((L.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  simp only [su2HaarMeasure, Measure.map_smul, Measure.map_map hφ.measurable su2EquivS3.symm.continuous.measurable, hcomp]
  rw [← Measure.map_map su2EquivS3.symm.continuous.measurable hLm, toSphere_map_sphereIso L]
/-- `su2HaarMeasure` is left-invariant under `CompactSU 2`. -/
instance su2HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant su2HaarMeasure :=
  ⟨fun V => su2HaarMeasure_map_of_iso (continuous_const_mul V) (su2LeftRot V) (funext fun x => Subtype.ext <| by
    change V.1 * e4ToMat2 x.1 = e4ToMat2 (mat2ToE4 (V.1 * e4ToMat2 x.1)); rw [← e4ToMat2_mat2ToE4_of_su2 V, e4ToMat2_mul_closed])⟩
/-- `su2HaarMeasure` is right-invariant under `CompactSU 2`. -/
instance su2HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant su2HaarMeasure :=
  ⟨fun V => su2HaarMeasure_map_of_iso (continuous_mul_const V) (su2RightRot V) (funext fun x => Subtype.ext <| by
    change e4ToMat2 x.1 * V.1 = e4ToMat2 (mat2ToE4 (e4ToMat2 x.1 * V.1)); rw [← e4ToMat2_mat2ToE4_of_su2 V, e4ToMat2_mul_closed])⟩
/-- `su2HaarMeasure` is a genuine Mathlib `Measure.IsHaarMeasure` on `CompactSU 2`. -/
instance su2HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure su2HaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior su2HaarMeasure Set.univ isCompact_univ
    (by simp [Set.univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])
/-- Every normalized Haar probability measure on `CompactSU 2` equals `su2HaarMeasure`. -/
theorem su2HaarMeasure_unique (μ : Measure (CompactSU 2))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = su2HaarMeasure :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ su2HaarMeasure

/-! ### 3. Conjugacy to the Maximal Torus `su2Torus` -/

private lemma continuous_su2Torus : Continuous su2Torus :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _
private lemma su2_conj_from_eigenvector (U : CompactSU 2) (θ : ℝ) (v₀ v₁ : ℂ)
    (hnorm : v₀.re ^ 2 + v₀.im ^ 2 + v₁.re ^ 2 + v₁.im ^ 2 = 1)
    (heig0 : U.1 0 0 * v₀ + U.1 0 1 * v₁ = Complex.exp ((θ : ℂ) * Complex.I) * v₀)
    (heig1 : U.1 1 0 * v₀ + U.1 1 1 * v₁ = Complex.exp ((θ : ℂ) * Complex.I) * v₁) :
    ∃ h : CompactSU 2, h * U * h⁻¹ = su2Torus θ := by
  let p : E4 := WithLp.toLp 2 ![v₀.re, v₀.im, -v₁.re, v₁.im]
  let P : CompactSU 2 := ⟨e4ToMat2 p, e4ToMat2_mem_su2 ((e4_norm_eq_one_iff p).mpr (by simp [p]; linarith))⟩
  have hP00 : P.1 0 0 = v₀ := Complex.ext rfl rfl
  have hP10 : P.1 1 0 = v₁ := Complex.ext (by simp [P, e4ToMat2, p]) (by simp [P, e4ToMat2, p])
  refine ⟨P⁻¹, ?_⟩; rw [inv_inv]; let D : CompactSU 2 := P⁻¹ * U * P
  have hUP : ∀ i : Fin 2, (U.1 * P.1) i 0 = Complex.exp ((θ : ℂ) * Complex.I) * P.1 i 0 := fun i => by
    fin_cases i
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP10] using heig0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP10] using heig1
  have hDmul : ∀ i : Fin 2, D.1 i 0 = Complex.exp ((θ : ℂ) * Complex.I) * (1 : Mat2) i 0 := fun i => by
    have hassoc : D.1 = P⁻¹.1 * (U.1 * P.1) := Matrix.mul_assoc P⁻¹.1 U.1 P.1
    rw [hassoc, ← show (P⁻¹.1 * P.1) i 0 = (1 : Mat2) i 0 by rw [show P⁻¹.1 * P.1 = 1 from P.2.1.1],
      Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hUP 0, hUP 1]; ring
  have hD00 : D.1 0 0 = Complex.exp ((θ : ℂ) * Complex.I) := by simpa using hDmul 0
  have hD10 : D.1 1 0 = 0 := by simpa using hDmul 1
  obtain ⟨hD10', hD11, _⟩ := su2_entries D
  have hD01 : D.1 0 1 = 0 := by rw [hD10'] at hD10; simpa using congrArg star (neg_eq_zero.mp hD10)
  have hD11' : D.1 1 1 = Complex.exp (-((θ : ℂ) * Complex.I)) := by rw [hD11, hD00, Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  ext i j; fin_cases i <;> fin_cases j <;> simp [D, su2Torus, hD00, hD10, hD01, hD11']

/-- Every element `U ∈ CompactSU 2` is conjugate in `CompactSU 2` to `su2Torus (arccos (Re U₀₀))`. -/
theorem su2_exists_conj_torus (U : CompactSU 2) :
    ∃ h : CompactSU 2, h * U * h⁻¹ = su2Torus (Real.arccos (U.1 0 0).re) := by
  obtain ⟨h10, h11, hnormE4⟩ := su2_entries U
  have hsum : (U.1 0 0).re ^ 2 + (U.1 0 0).im ^ 2 + (U.1 0 1).re ^ 2 + (U.1 0 1).im ^ 2 = 1 := by
    simpa [mat2ToE4] using (e4_norm_eq_one_iff _).mp hnormE4
  set c := (U.1 0 0).re; set y := (U.1 0 0).im; set b := U.1 0 1; set θ := Real.arccos c; set r := Real.sin θ
  have hcos : Real.cos θ = c := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin_sq : r ^ 2 = y ^ 2 + b.re ^ 2 + b.im ^ 2 := by have := Real.sin_sq_add_cos_sq θ; rw [hcos] at this; linarith
  have hsin_nn : 0 ≤ r := Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = ⟨c, r⟩ :=
    Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, hcos]) (by rw [Complex.exp_ofReal_mul_I_im])
  have hexp_neg : Complex.exp (-((θ : ℂ) * Complex.I)) = ⟨c, -r⟩ := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos]) (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg])
  by_cases hr : r = 0
  · obtain ⟨hy0, hbr0, hbi0⟩ : y = 0 ∧ b.re = 0 ∧ b.im = 0 := ⟨by nlinarith, by nlinarith, by nlinarith⟩
    refine ⟨1, ?_⟩; rw [one_mul, inv_one, mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [su2Torus, h10, h11, hexp, hexp_neg, hy0, hbr0, hbi0, hr, b, y, c]
  · have hr_pos : 0 < r := lt_of_le_of_ne hsin_nn (Ne.symm hr)
    by_cases hy : 0 ≤ y
    · set s := Real.sqrt (2 * r * (r + y)); have hs2 : s ^ 2 = 2 * r * (r + y) := Real.sq_sqrt (by positivity)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      exact su2_conj_from_eigenvector U θ ⟨(r + y) / s, 0⟩ ⟨b.im / s, b.re / s⟩ (by field_simp [hs_pos.ne']; nlinarith [hs2, hsin_sq])
        (by apply Complex.ext <;> simp [hexp, Complex.mul_re, Complex.mul_im, c, y, b] <;> field_simp [hs_pos.ne'] <;> nlinarith [hsin_sq])
        (by apply Complex.ext <;> simp [hexp, h10, h11, Complex.mul_re, Complex.mul_im, c, y, b] <;> field_simp [hs_pos.ne'] <;> nlinarith [hsin_sq])
    · have hy_neg : y < 0 := not_le.mp hy
      set s := Real.sqrt (2 * r * (r - y)); have hs2 : s ^ 2 = 2 * r * (r - y) := Real.sq_sqrt (by nlinarith)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
      exact su2_conj_from_eigenvector U θ ⟨b.im / s, -b.re / s⟩ ⟨(r - y) / s, 0⟩ (by field_simp [hs_pos.ne']; nlinarith [hs2, hsin_sq])
        (by apply Complex.ext <;> simp [hexp, Complex.mul_re, Complex.mul_im, c, y, b] <;> field_simp [hs_pos.ne'] <;> nlinarith [hsin_sq])
        (by apply Complex.ext <;> simp [hexp, h10, h11, Complex.mul_re, Complex.mul_im, c, y, b] <;> field_simp [hs_pos.ne'] <;> nlinarith [hsin_sq])

private lemma su2_weyl_conj_torus (θ : ℝ) : ∃ w : CompactSU 2, w * su2Torus θ * w⁻¹ = su2Torus (-θ) := by
  let w : CompactSU 2 := ⟨mkMat2 0 1 (-1) 0, by
    change mkMat2 0 1 (-1) 0 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply],
      by simp [Matrix.det_fin_two]⟩⟩
  exact ⟨w, by ext i j; fin_cases i <;> fin_cases j <;>
    simp [w, su2Torus, Matrix.mul_apply, Fin.sum_univ_two, ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star, Matrix.star_apply]⟩
private lemma classFn_eq_torus {f : CompactSU 2 → ℂ} (hf : ∀ g h, f (h * g * h⁻¹) = f g) (U : CompactSU 2) :
    f U = f (su2Torus (Real.arccos (U.1 0 0).re)) := by obtain ⟨h, hh⟩ := su2_exists_conj_torus U; rw [← hh, hf]
private lemma classFn_torus_neg {f : CompactSU 2 → ℂ} (hf : ∀ g h, f (h * g * h⁻¹) = f g) (θ : ℝ) :
    f (su2Torus (-θ)) = f (su2Torus θ) := by obtain ⟨w, hw⟩ := su2_weyl_conj_torus θ; rw [← hw, hf]
private lemma su2Torus_periodic (θ : ℝ) : su2Torus (θ + 2 * Real.pi) = su2Torus θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Torus]
  · rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · rw [add_mul, neg_add, Complex.exp_add, show Complex.exp (-(2 * Real.pi * Complex.I)) = 1 by
      rw [Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one], mul_one]
private lemma classFn_torus_arccos_cos {f : CompactSU 2 → ℂ} (hf : ∀ g h, f (h * g * h⁻¹) = f g)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) : f (su2Torus (Real.arccos (Real.cos θ))) = f (su2Torus θ) := by
  by_cases h0 : 0 ≤ θ
  · rw [Real.arccos_cos h0 hθ.2.le]
  · rw [← Real.cos_neg, Real.arccos_cos (by linarith) (by linarith [hθ.1]), classFn_torus_neg hf]

/-! ### 4. 4D Gaussian Reduction and Weyl Integration Formula -/

private def e4Gauss (f : CompactSU 2 → ℂ) (y : E4) : ℂ :=
  if hy : y = 0 then 0 else ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) *
    f (su2EquivS3.symm ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, hy])⟩)
private lemma integral_r3_exp_neg_sq_complex :
    ∫ r in Set.Ioi (0 : ℝ), ((r ^ 3 * Real.exp (-r ^ 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  have hreal : ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * Real.exp (-r ^ 2) = (1 / 2 : ℝ) := by
    rw [show ∫ r in Set.Ioi (0 : ℝ), r ^ 3 * Real.exp (-r ^ 2) = ∫ x in Set.Ioi (0 : ℝ), x ^ (3 : ℝ) * Real.exp (-x ^ (2 : ℝ)) from
        setIntegral_congr_fun measurableSet_Ioi fun _ _ => by norm_cast,
      integral_rpow_mul_exp_neg_rpow (p := 2) (q := 3) (by norm_num) (by norm_num),
      show ((3 : ℝ) + 1) / 2 = (2 : ℝ) by norm_num, show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]; norm_num
  exact (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ))) (f := fun r : ℝ => r ^ 3 * Real.exp (-r ^ 2))).trans (by rw [hreal])
private lemma e4_gaussian_eq_haar {f : CompactSU 2 → ℂ} (hcont : Continuous f) :
    ∫ y : E4, e4Gauss f y ∂volume = ((Real.pi ^ 2 : ℝ) : ℂ) * ∫ g, f g ∂su2HaarMeasure := by
  let F : S3 → ℂ := fun u => f (su2EquivS3.symm u)
  have hmp := (volume : Measure E4).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ E4 - 1 = 3 by simp [finrank_euclideanSpace]] at hmp
  have hrad : ∫ r : Set.Ioi (0 : ℝ), ((Real.exp (-(r : ℝ) ^ 2) : ℝ) : ℂ) ∂(Measure.volumeIoiPow 3) = ((1 / 2 : ℝ) : ℂ) := by
    simp only [Measure.volumeIoiPow, ENNReal.ofReal]
    rw [integral_withDensity_eq_integral_smul ((measurable_subtype_coe.pow_const 3).real_toNNReal),
      integral_subtype_comap measurableSet_Ioi (fun a : ℝ => Real.toNNReal (a ^ 3) • ((Real.exp (-a ^ 2) : ℝ) : ℂ)),
      setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le 3), Complex.real_smul, ← Complex.ofReal_mul],
      integral_r3_exp_neg_sq_complex]
  have hsph : ∫ u : S3, F u ∂(volume : Measure E4).toSphere = ((2 * Real.pi ^ 2 : ℝ) : ℂ) * ∫ g, f g ∂su2HaarMeasure := by
    rw [su2HaarMeasure, integral_smul_measure, integral_map su2EquivS3.symm.continuous.measurable.aemeasurable hcont.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_one_div_cancel (by positivity : (2 * Real.pi ^ 2 : ℝ) ≠ 0), Complex.ofReal_one, one_mul]
  calc ∫ y : E4, e4Gauss f y ∂volume
      = ∫ y : ({(0 : E4)}ᶜ : Set E4), e4Gauss f y.1 ∂((volume : Measure E4).comap (↑)) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl (e4Gauss f), restrict_compl_singleton]
    _ = ∫ p : S3 × Set.Ioi (0 : ℝ), F p.1 * ((Real.exp (-(p.2 : ℝ) ^ 2) : ℝ) : ℂ) ∂((volume : Measure E4).toSphere.prod (Measure.volumeIoiPow 3)) := by
          rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _)]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          have hy0 : y.1 ≠ 0 := y.2
          have hfst : (⟨‖y.1‖⁻¹ • y.1, mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, hy0])⟩ : S3) = (homeomorphUnitSphereProd E4 y).1 :=
            Subtype.ext (homeomorphUnitSphereProd_apply_fst_coe E4 y).symm
          change (if hy : y.1 = 0 then (0 : ℂ) else ((Real.exp (-‖y.1‖ ^ 2) : ℝ) : ℂ) * F ⟨‖y.1‖⁻¹ • y.1, _⟩) =
            F (homeomorphUnitSphereProd E4 y).1 * ((Real.exp (-((homeomorphUnitSphereProd E4 y).2 : ℝ) ^ 2) : ℝ) : ℂ)
          rw [dif_neg hy0, hfst, homeomorphUnitSphereProd_apply_snd_coe, mul_comm]
    _ = (∫ u : S3, F u ∂(volume : Measure E4).toSphere) * (∫ r : Set.Ioi (0 : ℝ), ((Real.exp (-(r : ℝ) ^ 2) : ℝ) : ℂ) ∂(Measure.volumeIoiPow 3)) :=
          integral_prod_mul F (fun r : Set.Ioi (0 : ℝ) => ((Real.exp (-(r : ℝ) ^ 2) : ℝ) : ℂ))
    _ = ((Real.pi ^ 2 : ℝ) : ℂ) * ∫ g, f g ∂su2HaarMeasure := by rw [hrad, hsph]; push_cast; ring
private def splitE4Equiv : E4 ≃ᵐ ℝ × E3 where
  toFun y := (y 0, WithLp.toLp 2 (fun i : Fin 3 => y i.succ))
  invFun xv := WithLp.toLp 2 (Fin.cons xv.1 xv.2)
  left_inv y := by ext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv xv := Prod.ext rfl (by ext i; rfl)
  measurable_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).measurable.prodMk <|
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp (measurable_pi_lambda _ fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i.succ).measurable)
  measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp (measurable_pi_lambda _ fun i =>
    Fin.cases measurable_fst (fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable.comp measurable_snd) i)
private lemma e4_gaussian_eq_2d {f : CompactSU 2 → ℂ} (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ y : E4, e4Gauss f y ∂volume = ((2 * Real.pi : ℝ) : ℂ) * ∫ p : ℝ × ℝ,
      ((p.2 ^ 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) * f (su2Torus (Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))) ∂volume := by
  let g : ℝ → ℂ := fun t => f (su2Torus (Real.arccos t))
  have hg_meas : Measurable g := (hcont.comp (continuous_su2Torus.comp Real.continuous_arccos)).measurable
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hg_bound : ∀ t, ‖g t‖ ≤ C := fun t => hC _ (Set.mem_univ _)
  let K : ℝ × E3 → ℂ := fun xv => ((Real.exp (-(xv.1 ^ 2 + ‖xv.2‖ ^ 2)) : ℝ) : ℂ) * g (xv.1 / Real.sqrt (xv.1 ^ 2 + ‖xv.2‖ ^ 2))
  let h2d : ℝ × ℝ → ℂ := fun p => ((p.2 ^ 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) * g (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
  have hHK : ∀ᵐ y : E4 ∂volume, e4Gauss f y = K (splitE4Equiv y) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E4))] with y hy
    have hy0 : y ≠ 0 := hy
    have hnorm_sq : ‖y‖ ^ 2 = (splitE4Equiv y).1 ^ 2 + ‖(splitE4Equiv y).2‖ ^ 2 := by
      rw [e4_norm_sq, EuclideanSpace.norm_sq_eq]; simp [splitE4Equiv, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; ring
    simp only [e4Gauss, dif_neg hy0, K, g]; rw [classFn_eq_torus hclass]; congr 2
    · rw [hnorm_sq]
    · congr 2; change ‖y‖⁻¹ * y 0 = _; rw [← Real.sqrt_sq (norm_nonneg y), hnorm_sq, div_eq_inv_mul]; rfl
  have hdom1 : Integrable (fun x : ℝ => C * Real.exp (-x ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq zero_lt_one).const_mul C).congr (Filter.Eventually.of_forall fun _ => by simp)
  have hK_int : Integrable K ((volume : Measure ℝ).prod (volume : Measure E3)) := by
    have hdom2 : Integrable (fun v : E3 => Real.exp (-‖v‖ ^ 2)) volume := by
      rw [integrable_fun_norm_addHaar (f := fun r : ℝ => Real.exp (-r ^ 2)) (volume : Measure E3)]
      simpa [finrank_euclideanSpace, smul_eq_mul] using integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 2) (by norm_num) (by norm_num)
    refine (hdom1.mul_prod hdom2).mono' ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      (Measurable.neg ((measurable_fst.pow_const 2).add ((measurable_norm.comp measurable_snd).pow_const 2))))).mul
      (hg_meas.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add
        ((measurable_norm.comp measurable_snd).pow_const 2)))))).aestronglyMeasurable (Filter.Eventually.of_forall fun xv => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, neg_add, Real.exp_add]
    have := mul_le_mul_of_nonneg_left (hg_bound (xv.1 / Real.sqrt (xv.1 ^ 2 + ‖xv.2‖ ^ 2)))
      (show 0 ≤ Real.exp (-xv.1 ^ 2) * Real.exp (-‖xv.2‖ ^ 2) by positivity); linarith
  have hmp : MeasurePreserving splitE4Equiv (volume : Measure E4) ((volume : Measure ℝ).prod (volume : Measure E3)) :=
    (((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 3))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0)).comp (PiLp.volume_preserving_ofLp (Fin 4))
  have hstep2 : ∀ x : ℝ, ∫ v : E3, K (x, v) ∂volume = ((4 * Real.pi : ℝ) : ℂ) * ∫ r in Set.Ioi (0 : ℝ), h2d (x, r) := fun x => by
    let φ : ℝ → ℂ := fun r => ((Real.exp (-(x ^ 2 + r ^ 2)) : ℝ) : ℂ) * g (x / Real.sqrt (x ^ 2 + r ^ 2))
    change ∫ v : E3, φ ‖v‖ ∂volume = _
    rw [integral_fun_norm_addHaar (volume : Measure E3) φ, finrank_euclideanSpace, Fintype.card_fin,
      show (volume : Measure E3).real (Metric.ball (0 : E3) 1) = 4 * Real.pi / 3 by
        rw [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]; ring,
      nsmul_eq_mul, Complex.real_smul, ← mul_assoc, show ((3 : ℕ) : ℂ) * ((4 * Real.pi / 3 : ℝ) : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp only [φ, h2d, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  have hh2d_int : Integrable h2d ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hdom2 : Integrable (fun r : ℝ => r ^ 2 * Real.exp (-r ^ 2)) volume :=
      (integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (s := 2) (by norm_num)).congr (Filter.Eventually.of_forall fun _ => by simp)
    refine (hdom1.mul_prod hdom2).mono' ((Complex.measurable_ofReal.comp ((measurable_snd.pow_const 2).mul
      (Real.measurable_exp.comp (Measurable.neg ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))))).mul
      (hg_meas.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp
        ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))))).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), neg_add, Real.exp_add]
    have := mul_le_mul_of_nonneg_left (hg_bound (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))
      (show 0 ≤ p.2 ^ 2 * (Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)) by positivity); linarith
  have hsym : ∀ᵐ x : ℝ ∂volume, (∫ r : ℝ, h2d (x, r)) = 2 * ∫ r in Set.Ioi (0 : ℝ), h2d (x, r) := by
    filter_upwards [hh2d_int.prod_right_ae] with x hx
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hx.integrableOn hx.integrableOn,
      show ∫ r in Set.Iic (0 : ℝ), h2d (x, r) = ∫ r in Set.Ioi (0 : ℝ), h2d (x, -r) by simpa using (integral_comp_neg_Ioi (0 : ℝ) (fun r => h2d (x, r))).symm]
    simp_rw [show ∀ r : ℝ, h2d (x, -r) = h2d (x, r) from fun r => by simp [h2d]]; ring
  change ∫ y : E4, e4Gauss f y ∂volume = ((2 * Real.pi : ℝ) : ℂ) * ∫ p : ℝ × ℝ, h2d p ∂volume
  rw [integral_congr_ae hHK, hmp.integral_comp' K, integral_prod K hK_int, Measure.volume_eq_prod, integral_prod h2d hh2d_int, integral_congr_ae hsym]
  simp_rw [hstep2]; rw [integral_const_mul, integral_const_mul, ← mul_assoc]
  congr 1; rw [show ((2 * Real.pi : ℝ) : ℂ) * 2 = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring]
private lemma integral_2d_eq_torus_neg_pi_pi {f : CompactSU 2 → ℂ} (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    (∫ p : ℝ × ℝ, ((p.2 ^ 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) *
      f (su2Torus (Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)))) ∂volume) =
      ((1 / 2 : ℝ) : ℂ) * ∫ θ in (-Real.pi)..Real.pi, f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
  let h2d : ℝ × ℝ → ℂ := fun p => ((p.2 ^ 2 * Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) * f (su2Torus (Real.arccos (p.1 / Real.sqrt (p.1 ^ 2 + p.2 ^ 2))))
  rw [← integral_comp_polarCoord_symm h2d]
  have hcongr : ∀ p ∈ polarCoord.target, p.1 • h2d (polarCoord.symm p) = ((p.1 ^ 3 * Real.exp (-p.1 ^ 2) : ℝ) : ℂ) * (f (su2Torus p.2) * ((Real.sin p.2 ^ 2 : ℝ) : ℂ)) := by
    rintro ⟨ρ, θ⟩ ⟨hρ : 0 < ρ, hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi⟩
    have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    simp only [h2d, polarCoord_symm_apply, hsq, Real.sqrt_sq hρ.le, mul_div_cancel_left₀ _ hρ.ne', classFn_torus_arccos_cos hclass hθ, Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, mul_comm (f (su2Torus θ)), ← mul_assoc, ← Complex.ofReal_mul]; congr 1; congr 1; ring
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (fun ρ : ℝ => ((ρ ^ 3 * Real.exp (-ρ ^ 2) : ℝ) : ℂ)) (fun θ : ℝ => f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)),
    integral_r3_exp_neg_sq_complex, intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi), setIntegral_congr_set Ioo_ae_eq_Ioc]
private lemma weyl_torus_neg_pi_pi {f : CompactSU 2 → ℂ} (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ θ in (-Real.pi)..Real.pi, f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) = 2 * ∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
  let φ : ℝ → ℂ := fun θ => f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)
  have hφ : Continuous φ := (hcont.comp continuous_su2Torus).mul (Complex.continuous_ofReal.comp (Real.continuous_sin.pow 2))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hφ.intervalIntegrable (-Real.pi) 0) (hφ.intervalIntegrable 0 Real.pi)]
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) φ
  simp only [show ∀ θ, φ (-θ) = φ θ from fun θ => by simp [φ, classFn_torus_neg hclass], neg_zero] at hneg; rw [← hneg]; ring

/-- **Genuine Haar-Measure Weyl Integration Formula on `[0, π]` for Compact `SU(2)`:**
`∫ g, f g ∂μ = (2 / π) ∫_0^π f(su2Torus θ) sin²(θ) dθ` for every normalized Haar measure `μ`. -/
theorem su2_haar_weyl_integration_zero_pi (μ : Measure (CompactSU 2))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactSU 2 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g, f g ∂μ = ((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) := by
  rw [su2HaarMeasure_unique μ]
  have hcomb := (e4_gaussian_eq_haar hcont).symm.trans (e4_gaussian_eq_2d hcont hclass)
  rw [integral_2d_eq_torus_neg_pi_pi hclass, weyl_torus_neg_pi_pi hcont hclass] at hcomb
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hpi)
  calc ((Real.pi : ℝ) : ℂ) ^ 2 * ∫ g, f g ∂su2HaarMeasure
      = ((Real.pi ^ 2 : ℝ) : ℂ) * ∫ g, f g ∂su2HaarMeasure := by push_cast; rfl
    _ = ((2 * Real.pi : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * (2 * ∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ))) := hcomb
    _ = ((Real.pi : ℝ) : ℂ) ^ 2 * (((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_ofNat,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; field_simp [hpi]

/-- **Genuine Haar-Measure Weyl Integration Formula on `[0, 2π]` for Compact `SU(2)`:**
`∫ g, f g ∂μ = (1 / (|W| · 2π)) ∫_0^{2π} f(su2Torus θ) · ‖e^{iθ} - e^{-iθ}‖² dθ` (`|W| = 2`). -/
theorem su2_haar_weyl_integration_formula (μ : Measure (CompactSU 2))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactSU 2 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g, f g ∂μ = ((1 : ℂ) / (2 * (2 * Real.pi))) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (su2Torus θ) * ((‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
  have hweyl_det : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ^ 2 = 4 * Real.sin θ ^ 2 := fun θ => by
    have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I)) = ((2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [hweyl_det]
  let φ : ℝ → ℂ := fun θ => f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ)
  have hφ_per : Function.Periodic φ (2 * Real.pi) := fun θ => by
    change f (su2Torus (θ + 2 * Real.pi)) * ((Real.sin (θ + 2 * Real.pi) ^ 2 : ℝ) : ℂ) = _; rw [su2Torus_periodic, Real.sin_add_two_pi]
  have h2pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ = 2 * ∫ θ in (0 : ℝ)..Real.pi, φ θ := by
    rw [← (by simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hφ_per.intervalIntegral_add_eq (-Real.pi) 0 :
      ∫ θ in (-Real.pi)..Real.pi, φ θ = ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ)]; exact weyl_torus_neg_pi_pi hcont hclass
  have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (su2Torus θ) * (((4 * Real.sin θ ^ 2 : ℝ) : ℂ))) = 4 * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun θ _ => by simp only [φ, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [su2_haar_weyl_integration_zero_pi μ f hcont hclass, hpull, h2pi]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change ((2 / Real.pi : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..Real.pi, φ θ = (1 : ℂ) / (2 * (2 * Real.pi)) * (4 * (2 * ∫ θ in (0 : ℝ)..Real.pi, φ θ))
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]; field_simp [hpi]; ring

/-! ### 5. Genuine Haar-Measure Schur Character Orthogonality for Compact `SU(2)` -/

/-- Spin-`n/2` complex group character on `CompactSU 2`. -/
def su2SpinGroupChar (n : ℕ) (U : CompactSU 2) : ℂ := groupChar (su2SpinGroupRep n) U
lemma su2SpinGroupChar_conj (n : ℕ) (g h : CompactSU 2) :
    su2SpinGroupChar n (h * g * h⁻¹) = su2SpinGroupChar n g := groupChar_conj (su2SpinGroupRep n) h g
lemma continuous_su2SpinGroupChar (n : ℕ) : Continuous (su2SpinGroupChar n) := by
  rw [show su2SpinGroupChar n = fun U => ∑ k : Fin (n + 1), Complex.exp (((n : ℤ) - 2 * (k : ℤ)) *
      ((Real.arccos ((mat2ToE4 U.1) 0) : ℝ) : ℂ) * Complex.I) from funext fun U => by
    rw [classFn_eq_torus (su2SpinGroupChar_conj n) U, su2SpinGroupChar, su2SpinGroupRep_char_torus]; rfl]
  have hre : Continuous (fun U : CompactSU 2 => (mat2ToE4 U.1) 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0).comp (mat2ToE4.continuous_of_finiteDimensional.comp continuous_subtype_val)
  exact continuous_finsetSum _ fun _ _ => Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_arccos.comp hre))).mul continuous_const)

/-- **Genuine Haar-Measure Schur Character Orthogonality for Compact `SU(2)`:**
for every `n₁, n₂ : ℕ` and any normalized Haar measure `μ`, `∫ g, χ_{n₁}(g) conj(χ_{n₂}(g)) ∂μ = δ_{n₁, n₂}`. -/
theorem su2_haar_schur_character_orthogonality (μ : Measure (CompactSU 2))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (n₁ n₂ : ℕ) :
    ∫ g, su2SpinGroupChar n₁ g * star (su2SpinGroupChar n₂ g) ∂μ = if n₁ = n₂ then (1 : ℂ) else 0 := by
  let f : CompactSU 2 → ℂ := fun g => su2SpinGroupChar n₁ g * star (su2SpinGroupChar n₂ g)
  rw [su2_haar_weyl_integration_zero_pi μ f
    ((continuous_su2SpinGroupChar n₁).mul (continuous_star.comp (continuous_su2SpinGroupChar n₂)))
    (fun g h => by simp [f, su2SpinGroupChar_conj])]
  simp_rw [show ∀ θ : ℝ, f (su2Torus θ) * ((Real.sin θ ^ 2 : ℝ) : ℂ) =
      ((su2SpinCharReal n₁ θ * su2SpinCharReal n₂ θ * Real.sin θ ^ 2 : ℝ) : ℂ) from fun θ => by
    simp only [f, su2SpinGroupChar, ← su2SpinCharReal_coe, Complex.star_def, Complex.conj_ofReal]; push_cast; rfl]
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_mul, su2_weyl_character_orthogonality n₁ n₂]
  split_ifs <;> simp

lemma char_suFundGroupRep_two_eq_spin1 (U : CompactSU 2) : groupChar (suFundGroupRep 2) U = su2SpinGroupChar 1 U := by
  rw [classFn_eq_torus (fun g h => groupChar_conj (suFundGroupRep 2) h g) U, classFn_eq_torus (su2SpinGroupChar_conj 1) U,
    char_suFundGroupRep, su2SpinGroupChar, su2SpinGroupRep_char_torus, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [su2Torus, Matrix.diag_apply, Matrix.diagonal_apply, ite_true, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
  congr 1 <;> (congr 1; push_cast; ring)

lemma char_suAdjGroupRep_two_eq_spin2 (U : CompactSU 2) : groupChar (suAdjGroupRep 2) U = su2SpinGroupChar 2 U := by
  rw [classFn_eq_torus (fun g h => groupChar_conj (suAdjGroupRep 2) h g) U, classFn_eq_torus (su2SpinGroupChar_conj 2) U,
    char_suAdjGroupRep two_ne_zero, su2SpinGroupChar, su2SpinGroupRep_char_torus]
  set θ : ℝ := Real.arccos (U.1 0 0).re; set z : ℂ := (θ : ℂ) * Complex.I
  have htr : (su2Torus θ).1.trace = Complex.exp z + Complex.exp (-z) := by simp [su2Torus, Matrix.trace, Fin.sum_univ_two, z]
  have hstar_tr : star (su2Torus θ).1.trace = Complex.exp (-z) + Complex.exp z := by
    rw [htr, Complex.star_def, map_add, ← Complex.exp_conj, ← Complex.exp_conj]; simp [z, Complex.conj_I]
  rw [hstar_tr, htr, Fin.sum_univ_three,
    show ((((2 : ℕ) : ℤ) - 2 * ((0 : Fin 3) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I = 2 * z by simp [z]; ring,
    show ((((2 : ℕ) : ℤ) - 2 * ((1 : Fin 3) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I = 0 by simp,
    show ((((2 : ℕ) : ℤ) - 2 * ((2 : Fin 3) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I = -(2 * z) by simp [z]; ring,
    Complex.exp_zero]
  rw [show (Complex.exp z + Complex.exp (-z)) * (Complex.exp (-z) + Complex.exp z) - 1 =
      Complex.exp z * Complex.exp z + Complex.exp (-z) * Complex.exp (-z) + 2 * (Complex.exp z * Complex.exp (-z)) - 1 by ring,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  rw [show z + z = 2 * z by ring, show -z + -z = -(2 * z) by ring, add_neg_cancel, Complex.exp_zero]; ring

/-- Concrete Haar-measure norm-1 orthogonality for `suFundGroupRep 2`. -/
theorem su2_haar_fund_char_orthogonality (μ : Measure (CompactSU 2)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    ∫ g, groupChar (suFundGroupRep 2) g * star (groupChar (suFundGroupRep 2) g) ∂μ = 1 := by
  simp_rw [char_suFundGroupRep_two_eq_spin1]; simpa using su2_haar_schur_character_orthogonality μ 1 1
/-- Concrete Haar-measure norm-1 orthogonality for `suAdjGroupRep 2`. -/
theorem su2_haar_adj_char_orthogonality (μ : Measure (CompactSU 2)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    ∫ g, groupChar (suAdjGroupRep 2) g * star (groupChar (suAdjGroupRep 2) g) ∂μ = 1 := by
  simp_rw [char_suAdjGroupRep_two_eq_spin2]; simpa using su2_haar_schur_character_orthogonality μ 2 2
/-- Concrete Haar-measure orthogonality between `suFundGroupRep 2` and `suAdjGroupRep 2`. -/
theorem su2_haar_fund_adj_char_orthogonality (μ : Measure (CompactSU 2)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    ∫ g, groupChar (suFundGroupRep 2) g * star (groupChar (suAdjGroupRep 2) g) ∂μ = 0 := by
  simp_rw [char_suFundGroupRep_two_eq_spin1, char_suAdjGroupRep_two_eq_spin2]
  simpa using su2_haar_schur_character_orthogonality μ 1 2

/-! ### 6. Master Summary Theorem -/

/-- Master summary of normalized bi-invariant Haar measure on `CompactSU 2`, Haar uniqueness, the
Haar-measure Weyl integration formula, and Haar-measure Schur character orthogonality. -/
theorem compact_su2_haar_weyl_integration_master :
    Measure.IsHaarMeasure su2HaarMeasure ∧ Measure.IsMulRightInvariant su2HaarMeasure ∧ IsProbabilityMeasure su2HaarMeasure ∧
    (∀ (μ : Measure (CompactSU 2)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = su2HaarMeasure) ∧
    (∀ (μ : Measure (CompactSU 2)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (f : CompactSU 2 → ℂ),
      Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ g, f g ∂μ = ((1 : ℂ) / (2 * (2 * Real.pi))) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (su2Torus θ) * ((‖Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ (μ : Measure (CompactSU 2)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] (n₁ n₂ : ℕ),
      ∫ g, su2SpinGroupChar n₁ g * star (su2SpinGroupChar n₂ g) ∂μ = if n₁ = n₂ then (1 : ℂ) else 0) ∧
    (∀ (μ : Measure (CompactSU 2)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ],
      (∫ g, groupChar (suFundGroupRep 2) g * star (groupChar (suFundGroupRep 2) g) ∂μ = 1) ∧
      (∫ g, groupChar (suAdjGroupRep 2) g * star (groupChar (suAdjGroupRep 2) g) ∂μ = 1) ∧
      (∫ g, groupChar (suFundGroupRep 2) g * star (groupChar (suAdjGroupRep 2) g) ∂μ = 0)) :=
  ⟨su2HaarMeasure_isHaarMeasure, su2HaarMeasure_isMulRightInvariant, su2HaarMeasure_isProbability,
    fun μ _ _ => su2HaarMeasure_unique μ, fun μ _ _ f hc hcl => su2_haar_weyl_integration_formula μ f hc hcl,
    fun μ _ _ n₁ n₂ => su2_haar_schur_character_orthogonality μ n₁ n₂,
    fun μ _ _ => ⟨su2_haar_fund_char_orthogonality μ, su2_haar_adj_char_orthogonality μ, su2_haar_fund_adj_char_orthogonality μ⟩⟩

end
end EverythingIsALie.CompactLie