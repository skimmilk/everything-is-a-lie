/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinFrameBundle
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothDoubleCoverLift
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinCircleClassification

/-!
# Algebraic Spin Ray Lift and Antipodal Involution on Unit Tangent Bundles

Constructs:
1. The smooth algebraic double-cover lift `spinScale a : S¹ → S¹` (`a > 0`) of the tangent-ray
   scaling `rayScale a (u₁, u₂) = normalize(a u₁, u₂)`, fixing both `(1/√2, -1/√2)` and
   `(1/√2, 1/√2)` and satisfying `spinScale a ∘ spinScale b = spinScale (a * b)`.
2. The canonical fiberwise antipodal diffeomorphism `antipodalUT` on `UnitTangentBundle2 W` and
   `SpinStructure2.negUT`, swapping `restrictLeft` and `restrictRight`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Algebraic Double-Cover Lift `spinScale` of Tangent-Ray Scaling -/

/-- Rescale the horizontal coordinate of a unit vector `u ∈ S¹` by `a` and renormalize. -/
def rayScale (a : ℝ) (u : SmoothSphere 1) : SmoothSphere 1 :=
  normalizeR2 (WithLp.toLp 2 ![a * u.1 0, u.1 1])

/-- Diagonal linear action `diag(c, ε)` normalized on `SmoothSphere 1`. -/
def diagRayAct (c ε : ℝ) (u : SmoothSphere 1) : SmoothSphere 1 :=
  normalizeR2 (WithLp.toLp 2 ![c * u.1 0, ε * u.1 1])

lemma diagRayAct_one_one (u : SmoothSphere 1) : diagRayAct 1 1 u = u := by
  have : WithLp.toLp 2 ![(1 : ℝ) * u.1 0, (1 : ℝ) * u.1 1] = u.1 := by
    ext i; fin_cases i <;> simp
  unfold diagRayAct; rw [this, normalizeR2_unit]

lemma diagRayAct_comp {c₁ c₂ ε₁ ε₂ : ℝ} (hc₂ : c₂ ≠ 0) (hε₂ : ε₂ ≠ 0) (u : SmoothSphere 1) :
    diagRayAct c₁ ε₁ (diagRayAct c₂ ε₂ u) = diagRayAct (c₁ * c₂) (ε₁ * ε₂) u := by
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![c₂ * u.1 0, ε₂ * u.1 1]
  have hv₂ : v₂ ≠ 0 := fun h0 ↦ by
    have hsq := sphere1_sq_sum u
    have h00 : c₂ * u.1 0 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    have h01 : ε₂ * u.1 1 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    have hu0 : u.1 0 = 0 := (mul_eq_zero.mp h00).resolve_left hc₂
    have hu1 : u.1 1 = 0 := (mul_eq_zero.mp h01).resolve_left hε₂
    rw [hu0, hu1] at hsq; norm_num at hsq
  unfold diagRayAct
  change normalizeR2 (WithLp.toLp 2 ![c₁ * (normalizeR2 v₂).1 0, ε₁ * (normalizeR2 v₂).1 1]) = _
  rw [normalizeR2_of_ne_zero hv₂]
  have heq : WithLp.toLp 2 ![c₁ * (‖v₂‖⁻¹ • v₂) 0, ε₁ * (‖v₂‖⁻¹ • v₂) 1] =
      ‖v₂‖⁻¹ • WithLp.toLp 2 ![(c₁ * c₂) * u.1 0, (ε₁ * ε₂) * u.1 1] := by
    ext i; fin_cases i <;> (simp [v₂]; ring)
  rw [heq]
  by_cases h12 : WithLp.toLp 2 ![(c₁ * c₂) * u.1 0, (ε₁ * ε₂) * u.1 1] = 0
  · simp [h12]
  · exact normalizeR2_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hv₂)) h12

lemma rayScale_one (u : SmoothSphere 1) : rayScale 1 u = u := by
  have : WithLp.toLp 2 ![(1 : ℝ) * u.1 0, u.1 1] = u.1 := by ext i; fin_cases i <;> simp
  unfold rayScale; rw [this, normalizeR2_unit]

lemma rayScale_eq_diagRayAct (a : ℝ) (u : SmoothSphere 1) : rayScale a u = diagRayAct a 1 u := by
  unfold rayScale diagRayAct; congr 1; ext i; fin_cases i <;> simp

lemma rayScale_mul {a b : ℝ} (hb : b ≠ 0) (u : SmoothSphere 1) :
    rayScale a (rayScale b u) = rayScale (a * b) u := by
  rw [rayScale_eq_diagRayAct, rayScale_eq_diagRayAct, rayScale_eq_diagRayAct,
    diagRayAct_comp hb one_ne_zero, mul_one]

private lemma spinScale_aux_pos {a : ℝ} (ha : 0 < a) (z : SmoothSphere 1) :
    let x := z.1 0; let y := z.1 1; let u1 := x ^ 2 - y ^ 2
    let R := √(a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2)
    0 < R ∧ 0 < R + a * u1 + 2 * y ^ 2 ∧ 0 < R - a * u1 + 2 * x ^ 2 ∧
      R ^ 2 = a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2 := by
  intro x y u1 R
  have hsq : x ^ 2 + y ^ 2 = 1 := sphere1_sq_sum z
  have hrad_pos : 0 < a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2 := by
    have hu : u1 ^ 2 + 4 * x ^ 2 * y ^ 2 = 1 := by
      calc u1 ^ 2 + 4 * x ^ 2 * y ^ 2 = (x ^ 2 + y ^ 2) ^ 2 := by dsimp [u1]; ring
        _ = 1 := by rw [hsq]; norm_num
    by_cases hxy : x * y = 0
    · have hu1 : u1 ^ 2 = 1 := by nlinarith [show 4 * x ^ 2 * y ^ 2 = 4 * (x * y) ^ 2 by ring, hxy]
      nlinarith [sq_pos_of_pos ha]
    · have h4 : 0 < 4 * x ^ 2 * y ^ 2 := by
        have := sq_pos_of_ne_zero hxy; nlinarith [show 4 * x ^ 2 * y ^ 2 = 4 * (x * y) ^ 2 by ring]
      nlinarith [sq_nonneg (a * u1)]
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
  have hR_sq : R ^ 2 = a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2 := Real.sq_sqrt hrad_pos.le
  have hR_ge : |a * u1| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (2 * x * y)])
  have hRa_ge : 0 ≤ R + a * u1 := by linarith [(abs_le.mp hR_ge).1]
  have hRs_ge : 0 ≤ R - a * u1 := by linarith [(abs_le.mp hR_ge).2]
  have hN_pos : 0 < R + a * u1 + 2 * y ^ 2 := by
    by_cases hy : y = 0
    · have hx2 : x ^ 2 = 1 := by rw [hy] at hsq; linarith
      have hu1 : u1 = 1 := by dsimp [u1]; rw [hy, hx2]; norm_num
      have hR_eq : R = a := by
        have : R ^ 2 = a ^ 2 := by rw [hR_sq, hu1, hy]; ring
        nlinarith [hR_pos, ha]
      rw [hR_eq, hu1, hy]; linarith
    · linarith [sq_pos_of_ne_zero hy]
  have hD_pos : 0 < R - a * u1 + 2 * x ^ 2 := by
    by_cases hx : x = 0
    · have hy2 : y ^ 2 = 1 := by rw [hx] at hsq; linarith
      have hu1 : u1 = -1 := by dsimp [u1]; rw [hx, hy2]; norm_num
      have hR_eq : R = a := by
        have : R ^ 2 = a ^ 2 := by rw [hR_sq, hu1, hx]; ring
        nlinarith [hR_pos, ha]
      rw [hR_eq, hu1, hx]; linarith
    · linarith [sq_pos_of_ne_zero hx]
  exact ⟨hR_pos, hN_pos, hD_pos, hR_sq⟩

/-- First coordinate factor `√(N / (R * D))` of `spinScale`. -/
private def spinScaleFX (a : ℝ) (z : SmoothSphere 1) : ℝ :=
  let x := z.1 0; let y := z.1 1; let u1 := x ^ 2 - y ^ 2
  let R := √(a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2)
  √((R + a * u1 + 2 * y ^ 2) / (R * (R - a * u1 + 2 * x ^ 2)))

/-- Second coordinate factor `√(D / (R * N))` of `spinScale`. -/
private def spinScaleFY (a : ℝ) (z : SmoothSphere 1) : ℝ :=
  let x := z.1 0; let y := z.1 1; let u1 := x ^ 2 - y ^ 2
  let R := √(a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2)
  √((R - a * u1 + 2 * x ^ 2) / (R * (R + a * u1 + 2 * y ^ 2)))

private lemma spinScaleFX_pos {a : ℝ} (ha : 0 < a) (z : SmoothSphere 1) : 0 < spinScaleFX a z := by
  obtain ⟨hR, hN, hD, _⟩ := spinScale_aux_pos ha z
  exact Real.sqrt_pos.mpr (div_pos hN (mul_pos hR hD))

private lemma spinScaleFY_pos {a : ℝ} (ha : 0 < a) (z : SmoothSphere 1) : 0 < spinScaleFY a z := by
  obtain ⟨hR, hN, hD, _⟩ := spinScale_aux_pos ha z
  exact Real.sqrt_pos.mpr (div_pos hD (mul_pos hR hN))

/-- Raw vector formula for the algebraic double-cover lift `spinScale` of `rayScale a` (`a > 0`). -/
def spinScaleVec (a : ℝ) (z : SmoothSphere 1) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.1 0 * spinScaleFX a z, z.1 1 * spinScaleFY a z]

lemma spinScaleVec_norm_sq {a : ℝ} (ha : 0 < a) (z : SmoothSphere 1) :
    (spinScaleVec a z 0) ^ 2 + (spinScaleVec a z 1) ^ 2 = 1 := by
  obtain ⟨hR, hN, hD, hRsq⟩ := spinScale_aux_pos ha z
  set x := z.1 0; set y := z.1 1; set u1 := x ^ 2 - y ^ 2
  set R := √(a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2)
  set N := R + a * u1 + 2 * y ^ 2; set D := R - a * u1 + 2 * x ^ 2
  have hX : (spinScaleVec a z 0) ^ 2 = (R + a * u1) / (2 * R) := by
    change (x * √(N / (R * D))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg hN.le (mul_pos hR hD).le)]
    have hId : (R + a * u1) * D = 2 * x ^ 2 * N := by
      have : (R + a * u1) * (R - a * u1) = 4 * x ^ 2 * y ^ 2 := by nlinarith [hRsq]
      dsimp [N, D]; nlinarith
    field_simp [hR.ne', hD.ne']; linarith
  have hY : (spinScaleVec a z 1) ^ 2 = (R - a * u1) / (2 * R) := by
    change (y * √(D / (R * N))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg hD.le (mul_pos hR hN).le)]
    have hId : (R - a * u1) * N = 2 * y ^ 2 * D := by
      have : (R - a * u1) * (R + a * u1) = 4 * x ^ 2 * y ^ 2 := by nlinarith [hRsq]
      dsimp [N, D]; nlinarith
    field_simp [hR.ne', hN.ne']; linarith
  rw [hX, hY]; field_simp [hR.ne']; ring

/-- Smooth algebraic double-cover lift `spinScale a : S¹ → S¹` of `rayScale a` for `a > 0`. -/
def spinScale (a : ℝ) (z : SmoothSphere 1) : SmoothSphere 1 :=
  normalizeR2 (spinScaleVec a z)

lemma spinScale_val {a : ℝ} (ha : 0 < a) (z : SmoothSphere 1) :
    (spinScale a z : EuclideanSpace ℝ (Fin 2)) = spinScaleVec a z := by
  have hsq := spinScaleVec_norm_sq ha z
  have hnorm : ‖spinScaleVec a z‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hsq]
  rw [spinScale, normalizeR2_of_ne_zero (fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm),
    hnorm, inv_one, one_smul]

lemma sqS1_spinScale {a : ℝ} (ha : 0 < a) (z : SmoothSphere 1) :
    sqS1 (spinScale a z) = rayScale a (sqS1 z) := by
  obtain ⟨hR, hN, hD, hRsq⟩ := spinScale_aux_pos ha z
  set x := z.1 0; set y := z.1 1; set u1 := x ^ 2 - y ^ 2
  set R := √(a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2)
  set N := R + a * u1 + 2 * y ^ 2; set D := R - a * u1 + 2 * x ^ 2
  have hX : (spinScale a z).1 0 ^ 2 = (R + a * u1) / (2 * R) := by
    rw [spinScale_val ha z]; change (x * √(N / (R * D))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg hN.le (mul_pos hR hD).le)]
    have : (R + a * u1) * D = 2 * x ^ 2 * N := by
      have : (R + a * u1) * (R - a * u1) = 4 * x ^ 2 * y ^ 2 := by nlinarith [hRsq]
      dsimp [N, D]; nlinarith
    field_simp [hR.ne', hD.ne']; linarith
  have hY : (spinScale a z).1 1 ^ 2 = (R - a * u1) / (2 * R) := by
    rw [spinScale_val ha z]; change (y * √(D / (R * N))) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg hD.le (mul_pos hR hN).le)]
    have : (R - a * u1) * N = 2 * y ^ 2 * D := by
      have : (R - a * u1) * (R + a * u1) = 4 * x ^ 2 * y ^ 2 := by nlinarith [hRsq]
      dsimp [N, D]; nlinarith
    field_simp [hR.ne', hN.ne']; linarith
  have hfg : √(N / (R * D)) * √(D / (R * N)) = R⁻¹ := by
    rw [← Real.sqrt_mul (div_nonneg hN.le (mul_pos hR hD).le)]
    have hmul : N / (R * D) * (D / (R * N)) = (R⁻¹) ^ 2 := by field_simp [hR.ne', hN.ne', hD.ne']
    rw [hmul, Real.sqrt_sq (inv_nonneg.mpr hR.le)]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a * (sqS1 z).1 0, (sqS1 z).1 1]
  have hv_norm : ‖v‖ = R := by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change √((a * (x ^ 2 - y ^ 2)) ^ 2 + (2 * x * y) ^ 2) = R
    congr 1; dsimp [u1]; ring
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; linarith
  apply Subtype.ext; ext i; fin_cases i
  · change (spinScale a z).1 0 ^ 2 - (spinScale a z).1 1 ^ 2 = (normalizeR2 v).1 0
    rw [hX, hY, normalizeR2_of_ne_zero hv_ne, PiLp.smul_apply, smul_eq_mul, hv_norm]
    change (R + a * u1) / (2 * R) - (R - a * u1) / (2 * R) = R⁻¹ * (a * u1)
    field_simp [hR.ne']; ring
  · change 2 * (spinScale a z).1 0 * (spinScale a z).1 1 = (normalizeR2 v).1 1
    rw [spinScale_val ha z, normalizeR2_of_ne_zero hv_ne, PiLp.smul_apply, smul_eq_mul, hv_norm]
    change 2 * (x * √(N / (R * D))) * (y * √(D / (R * N))) = R⁻¹ * (2 * x * y)
    calc 2 * (x * √(N / (R * D))) * (y * √(D / (R * N)))
        = 2 * x * y * (√(N / (R * D)) * √(D / (R * N))) := by ring
      _ = 2 * x * y * R⁻¹ := by rw [hfg]
      _ = R⁻¹ * (2 * x * y) := by ring

lemma spinScale_one (z : SmoothSphere 1) : spinScale 1 z = z := by
  have hsq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := sphere1_sq_sum z
  have hrad : (z.1 0 ^ 2 - z.1 1 ^ 2) ^ 2 + 4 * z.1 0 ^ 2 * z.1 1 ^ 2 = 1 := by
    nlinarith [show (z.1 0 ^ 2 - z.1 1 ^ 2) ^ 2 + 4 * z.1 0 ^ 2 * z.1 1 ^ 2 = (z.1 0 ^ 2 + z.1 1 ^ 2) ^ 2 by ring]
  have h1 : (1 : ℝ) + (z.1 0 ^ 2 - z.1 1 ^ 2) + 2 * z.1 1 ^ 2 = 2 := by linarith
  have h2 : (1 : ℝ) - (z.1 0 ^ 2 - z.1 1 ^ 2) + 2 * z.1 0 ^ 2 = 2 := by linarith
  apply Subtype.ext; rw [spinScale_val one_pos z]; ext i; fin_cases i <;>
    (simp [spinScaleVec, spinScaleFX, spinScaleFY, hrad, h1, h2])

lemma spinScale_neg {a : ℝ} (ha : 0 < a) (z : SmoothSphere 1) :
    spinScale a (-z) = -(spinScale a z) := by
  apply Subtype.ext; rw [spinScale_val ha (-z)]; change spinScaleVec a (-z) = -(spinScale a z).1
  rw [spinScale_val ha z]; ext i; fin_cases i <;> simp [spinScaleVec, spinScaleFX, spinScaleFY]

lemma spinScale_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : SmoothSphere 1) :
    spinScale a (spinScale b z) = spinScale (a * b) z := by
  have hsq : sqS1 (spinScale a (spinScale b z)) = sqS1 (spinScale (a * b) z) := by
    rw [sqS1_spinScale ha, sqS1_spinScale hb, rayScale_mul hb.ne', sqS1_spinScale (mul_pos ha hb)]
  rcases boundingSpinCircle.fiber_two (spinScale (a * b) z) (spinScale a (spinScale b z)) hsq.symm with h | h
  · exact h
  · exfalso
    have hneg : spinScale a (spinScale b z) = -(spinScale (a * b) z) := h
    have h0 : (spinScale a (spinScale b z)).1 0 = -((spinScale (a * b) z).1 0) :=
      congrArg (fun u : SmoothSphere 1 ↦ u.1 0) hneg
    have h1 : (spinScale a (spinScale b z)).1 1 = -((spinScale (a * b) z).1 1) :=
      congrArg (fun u : SmoothSphere 1 ↦ u.1 1) hneg
    rw [spinScale_val ha, spinScale_val (mul_pos ha hb)] at h0 h1
    have hfa := spinScaleFX_pos ha (spinScale b z); have hfb := spinScaleFX_pos hb z
    have hfab := spinScaleFX_pos (mul_pos ha hb) z
    have hga := spinScaleFY_pos ha (spinScale b z); have hgb := spinScaleFY_pos hb z
    have hgab := spinScaleFY_pos (mul_pos ha hb) z
    have hx0 : z.1 0 = 0 := by
      have h0' : (z.1 0 * spinScaleFX b z) * spinScaleFX a (spinScale b z) = -(z.1 0 * spinScaleFX (a * b) z) := by
        simpa [spinScaleVec, spinScale_val hb z] using h0
      have hsum : z.1 0 * (spinScaleFX b z * spinScaleFX a (spinScale b z) + spinScaleFX (a * b) z) = 0 := by linarith
      exact (mul_eq_zero.mp hsum).resolve_right (add_pos (mul_pos hfb hfa) hfab).ne'
    have hy0 : z.1 1 = 0 := by
      have h1' : (z.1 1 * spinScaleFY b z) * spinScaleFY a (spinScale b z) = -(z.1 1 * spinScaleFY (a * b) z) := by
        simpa [spinScaleVec, spinScale_val hb z] using h1
      have hsum : z.1 1 * (spinScaleFY b z * spinScaleFY a (spinScale b z) + spinScaleFY (a * b) z) = 0 := by linarith
      exact (mul_eq_zero.mp hsum).resolve_right (add_pos (mul_pos hgb hga) hgab).ne'
    have hsz := sphere1_sq_sum z; rw [hx0, hy0] at hsz; norm_num at hsz

/-- Outward spin basepoint `(1/√2, -1/√2) ∈ S¹`, projecting under `sqS1` to `(0, -1)`. -/
def spinOutwardPt : SmoothSphere 1 :=
  ⟨WithLp.toLp 2 ![1 / √2, -(1 / √2)], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]; norm_num⟩

/-- Inward spin basepoint `(1/√2, 1/√2) ∈ S¹`, projecting under `sqS1` to `(0, 1)`. -/
def spinInwardPt : SmoothSphere 1 :=
  ⟨WithLp.toLp 2 ![1 / √2, 1 / √2], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]; norm_num⟩

lemma sqS1_spinOutwardPt : sqS1 spinOutwardPt = normalizeR2 (WithLp.toLp 2 ![0, -1]) := by
  apply Subtype.ext
  have hnorm : ‖(WithLp.toLp 2 ![0, -1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  rw [normalizeR2_of_ne_zero (fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm),
    hnorm, inv_one, one_smul]
  ext i; fin_cases i
  · simp [sqS1, spinOutwardPt]
  · simp [sqS1, spinOutwardPt]; field_simp; exact (Real.sq_sqrt zero_le_two).symm

lemma sqS1_spinInwardPt : sqS1 spinInwardPt = normalizeR2 (WithLp.toLp 2 ![0, 1]) := by
  apply Subtype.ext
  have hnorm : ‖(WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
  rw [normalizeR2_of_ne_zero (fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm),
    hnorm, inv_one, one_smul]
  ext i; fin_cases i
  · simp [sqS1, spinInwardPt]
  · simp [sqS1, spinInwardPt]; field_simp; exact (Real.sq_sqrt zero_le_two).symm

lemma spinScale_outward {a : ℝ} (ha : 0 < a) : spinScale a spinOutwardPt = spinOutwardPt := by
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  apply Subtype.ext; rw [spinScale_val ha]; ext i; fin_cases i <;>
    simp [spinScaleVec, spinScaleFX, spinScaleFY, spinOutwardPt, Real.sq_sqrt zero_le_two, h4, mul_assoc]

lemma spinScale_inward {a : ℝ} (ha : 0 < a) : spinScale a spinInwardPt = spinInwardPt := by
  have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  apply Subtype.ext; rw [spinScale_val ha]; ext i; fin_cases i <;>
    simp [spinScaleVec, spinScaleFX, spinScaleFY, spinInwardPt, Real.sq_sqrt zero_le_two, h4, mul_assoc]

/-- `spinScale` is jointly `C^∞` on `(0, ∞) × S¹`. -/
lemma contMDiffOn_spinScale :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : ℝ × SmoothSphere 1 ↦ spinScale p.1 p.2) ({a : ℝ | 0 < a} ×ˢ univ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let S : Set (ℝ × SmoothSphere 1) := {a : ℝ | 0 < a} ×ˢ univ
  let raw : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦
    let a := q.1; let x := q.2.1; let y := q.2.2; let u1 := x ^ 2 - y ^ 2
    let R := √(a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2)
    let N := R + a * u1 + 2 * y ^ 2; let D := R - a * u1 + 2 * x ^ 2
    WithLp.toLp 2 ![x * √(N / (R * D)), y * √(D / (R * N))]
  let U : Set (ℝ × ℝ × ℝ) := {q | 0 < q.1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 = 1}
  have hpos : ∀ q ∈ U, let a := q.1; let x := q.2.1; let y := q.2.2; let u1 := x ^ 2 - y ^ 2
      let R := √(a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2)
      0 < R ∧ 0 < R + a * u1 + 2 * y ^ 2 ∧ 0 < R - a * u1 + 2 * x ^ 2 ∧
        R ^ 2 = a ^ 2 * u1 ^ 2 + 4 * x ^ 2 * y ^ 2 := fun q hq ↦ by
    let z : SmoothSphere 1 := ⟨WithLp.toLp 2 ![q.2.1, q.2.2], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hq.2]⟩
    exact spinScale_aux_pos hq.1 z
  have hraw : ContDiffOn ℝ ∞ raw U := by
    have ha : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.1) U := contDiff_fst.contDiffOn
    have hx : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.1) U := (contDiff_fst.comp contDiff_snd).contDiffOn
    have hy : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦ q.2.2) U := (contDiff_snd.comp contDiff_snd).contDiffOn
    have hu1 := (hx.pow 2).sub (hy.pow 2)
    have hrad := ((ha.pow 2).mul (hu1.pow 2)).add (((contDiffOn_const (c := (4 : ℝ))).mul (hx.pow 2)).mul (hy.pow 2))
    have hsqrt : ContDiffOn ℝ ∞ Real.sqrt {r : ℝ | r ≠ 0} :=
      fun _ hr ↦ (ContDiffAt.sqrt contDiffAt_id hr).contDiffWithinAt
    have hR := hsqrt.comp hrad fun q hq ↦ by obtain ⟨hR, _, _, hRsq⟩ := hpos q hq; change _ ≠ 0; nlinarith [hRsq, hR]
    have hN := (hR.add (ha.mul hu1)).add ((contDiffOn_const (c := (2 : ℝ))).mul (hy.pow 2))
    have hD := (hR.sub (ha.mul hu1)).add ((contDiffOn_const (c := (2 : ℝ))).mul (hx.pow 2))
    have hf := hsqrt.comp (hN.div (hR.mul hD) fun q hq ↦ by obtain ⟨hR, _, hD, _⟩ := hpos q hq; exact (mul_pos hR hD).ne')
      fun q hq ↦ by obtain ⟨hR, hN, hD, _⟩ := hpos q hq; exact (div_pos hN (mul_pos hR hD)).ne'
    have hg := hsqrt.comp (hD.div (hR.mul hN) fun q hq ↦ by obtain ⟨hR, hN, _, _⟩ := hpos q hq; exact (mul_pos hR hN).ne')
      fun q hq ↦ by obtain ⟨hR, hN, hD, _⟩ := hpos q hq; exact (div_pos hD (mul_pos hR hN)).ne'
    have htoLp : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (WithLp.toLp 2 ![q.1, q.2] : EuclideanSpace ℝ (Fin 2))) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ by
        fin_cases i <;> [exact contDiff_fst; exact contDiff_snd])
    exact htoLp.comp_contDiffOn ((hx.mul hf).prodMk (hy.mul hg))
  have hin_md : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞
      (fun p : ℝ × SmoothSphere 1 ↦ (p.1, (p.2.1 0 : ℝ), (p.2.1 1 : ℝ))) S := by
    have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun p : ℝ × SmoothSphere 1 ↦ (p.2 : EuclideanSpace ℝ (Fin 2))) S :=
      ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_snd).contMDiffOn
    exact contMDiff_fst.contMDiffOn.prodMk
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff.comp_contMDiffOn hv).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff.comp_contMDiffOn hv))
  have hraw_md : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ raw U :=
    contMDiffOn_iff.mpr ⟨hraw.continuousOn, fun _ _ ↦ by
      simp [extChartAt, chartAt_self_eq]; change ContDiffOn ℝ ∞ (raw ∘ id) (id ⁻¹' U); simpa using hraw⟩
  exact contMDiffOn_normalizeR2.comp (hraw_md.comp hin_md fun p hp ↦ ⟨hp.1, sphere1_sq_sum p.2⟩)
    fun p hp h0 ↦ by have hsq := spinScaleVec_norm_sq hp.1 p.2; rw [h0] at hsq; norm_num at hsq

/-! ### 2. `contMDiff_baseProj`, `antipodalUT`, and `SpinStructure2.negUT` -/

lemma normalizeR2_neg (v : EuclideanSpace ℝ (Fin 2)) (hv : v ≠ 0) :
    normalizeR2 (-v) = -(normalizeR2 v) := by
  apply Subtype.ext
  change (normalizeR2 (-v) : EuclideanSpace ℝ (Fin 2)) = -(normalizeR2 v : EuclideanSpace ℝ (Fin 2))
  rw [normalizeR2_of_ne_zero (neg_ne_zero.mpr hv), normalizeR2_of_ne_zero hv, norm_neg, smul_neg]

lemma actUnit_neg (L : E2 →L[ℝ] E2) (u : SmoothSphere 1) (hLu : L (e2ToR2.symm u.1) ≠ 0) :
    actUnit L (-u) = -(actUnit L u) := by
  have hv : e2ToR2 (L (e2ToR2.symm u.1)) ≠ 0 := fun h ↦ hLu (e2ToR2.injective (by simpa using h))
  unfold actUnit
  have h1 : e2ToR2 (L (e2ToR2.symm (-u).1)) = -(e2ToR2 (L (e2ToR2.symm u.1))) := by
    change e2ToR2 (L (e2ToR2.symm (-u.1))) = _; rw [map_neg, map_neg, map_neg]
  rw [h1, normalizeR2_neg _ hv]

namespace UnitTangentBundle2

variable {W : Type u} [TopologicalSpace W] [ChartedSpace H2 W] [IsManifold J2 ∞ W]

/-- The bundle projection `UnitTangentBundle2 W → W` is `C^∞`. -/
lemma contMDiff_baseProj : ContMDiff I_UT J2 ∞ (baseProj (W := W)) := by
  intro z₀
  let i := achart H2 z₀.proj; let u₀ : SmoothSphere 1 := z₀.2
  let fS := chartAt (EuclideanSpace ℝ (Fin 1)) u₀
  have hut_mem : utChart i fS ∈ atlas H_UT (UnitTangentBundle2 W) := ⟨i, fS, chart_mem_atlas _ u₀, rfl⟩
  have hmd : ContMDiffOn I_UT J2 ∞ (baseProj (W := W)) (utChart i fS).source := by
    refine (contMDiffOn_iff_of_mem_maximalAtlas' (f := baseProj (W := W)) (e := utChart i fS) (e' := i.1)
      (IsManifold.subset_maximalAtlas hut_mem) (IsManifold.subset_maximalAtlas i.2) subset_rfl
      fun z hz ↦ hz.1.1).mpr ?_
    refine ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn.congr ?_
    rintro _ ⟨z, hz, rfl⟩
    change J2 (i.1 (baseProj ((utChart i fS).symm (I_UT.symm (I_UT (utChart i fS z)))))) =
      ((I_UT (utChart i fS z)).1.1, (I_UT (utChart i fS z)).2)
    rw [I_UT.left_inv, (utChart i fS).left_inv hz]; rfl
  exact (hmd z₀ (mem_chart_source H_UT z₀)).contMDiffAt ((utChart i fS).open_source.mem_nhds (mem_chart_source H_UT z₀))

/-- Canonical fiberwise antipodal diffeomorphism `⟨w, u⟩ ↦ ⟨w, -u⟩` on `UnitTangentBundle2 W`. -/
def antipodalUT : Diffeomorph I_UT I_UT (UnitTangentBundle2 W) (UnitTangentBundle2 W) ∞ := by
  let toF : UnitTangentBundle2 W → UnitTangentBundle2 W := fun z ↦
    let u : SmoothSphere 1 := z.2; ⟨z.proj, (-u : SmoothSphere 1)⟩
  have hinv : ∀ z, toF (toF z) = z := fun z ↦ by
    cases z with | mk w u =>
      let u' : SmoothSphere 1 := u
      change (⟨w, -(-u')⟩ : UnitTangentBundle2 W) = ⟨w, u'⟩; simp
  have htriv : ∀ (i : atlas H2 W) (z : UnitTangentBundle2 W), z.proj ∈ i.1.source →
      ((unitTangentCore W).localTriv i (toF z)).2 = -(((unitTangentCore W).localTriv i z).2) := fun i z hz ↦ by
    let u : SmoothSphere 1 := z.2
    change actUnit _ (-u) = -(actUnit _ u)
    have hne : (tangentBundleCore J2 W).coordChange (achart H2 z.proj) i z.proj (e2ToR2.symm u.1) ≠ 0 :=
      fun h0 ↦ by
        have hback := (tangentBundleCore J2 W).coordChange_comp (achart H2 z.proj) i (achart H2 z.proj) z.proj
          ⟨⟨mem_chart_source H2 z.proj, hz⟩, mem_chart_source H2 z.proj⟩ (e2ToR2.symm u.1)
        rw [h0, map_zero, (tangentBundleCore J2 W).coordChange_self _ _ (mem_chart_source H2 z.proj)] at hback
        exact ne_zero_of_mem_unit_sphere u (e2ToR2.symm.injective (by simpa using hback.symm))
    exact actUnit_neg _ u hne
  have hmd : ContMDiff I_UT I_UT ∞ toF := fun z₀ ↦ by
    let i := achart H2 z₀.proj
    let u₀ : SmoothSphere 1 := ((unitTangentCore W).localTriv i z₀).2
    let f₁ := chartAt (EuclideanSpace ℝ (Fin 1)) u₀
    let f₂ := chartAt (EuclideanSpace ℝ (Fin 1)) (-u₀)
    have h1_mem : utChart i f₁ ∈ atlas H_UT (UnitTangentBundle2 W) := ⟨i, f₁, chart_mem_atlas _ u₀, rfl⟩
    have h2_mem : utChart i f₂ ∈ atlas H_UT (UnitTangentBundle2 W) := ⟨i, f₂, chart_mem_atlas _ (-u₀), rfl⟩
    let O : Set (UnitTangentBundle2 W) := (utChart i f₁).source ∩ toF ⁻¹' (utChart i f₂).source
    have hOo : IsOpen O := by
      have hsrc : O = ((unitTangentCore W).localTriv i).source ∩
          (fun z ↦ ((unitTangentCore W).localTriv i z).2) ⁻¹' (f₁.source ∩ (fun u : SmoothSphere 1 ↦ -u) ⁻¹' f₂.source) := by
        ext z; simp only [O, utChart, mem_inter_iff, mem_preimage, OpenPartialHomeomorph.trans_source,
          OpenPartialHomeomorph.prod_source, Homeomorph.toOpenPartialHomeomorph_source, mem_univ, and_true,
          FiberBundleCore.localTriv_apply]
        constructor
        · rintro ⟨⟨hz1, ⟨_, hz2⟩⟩, ⟨_, ⟨_, hz3⟩⟩⟩
          exact ⟨hz1, hz2, by change -(((unitTangentCore W).localTriv i z).2) ∈ f₂.source
                              rw [← htriv i z hz1]; exact hz3⟩
        · rintro ⟨hz1, hz2, hz3⟩
          exact ⟨⟨hz1, hz1, hz2⟩, ⟨hz1, hz1, by
            change ((unitTangentCore W).localTriv i (toF z)).2 ∈ f₂.source
            rw [htriv i z hz1]; exact hz3⟩⟩
      rw [hsrc]
      exact (continuous_snd.comp_continuousOn ((unitTangentCore W).localTriv i).continuousOn_toFun).isOpen_inter_preimage
        ((unitTangentCore W).localTriv i).open_source (f₁.open_source.inter (f₂.open_source.preimage continuous_neg))
    have hz₀O : z₀ ∈ O :=
      ⟨⟨⟨mem_chart_source H2 z₀.proj, mem_chart_source H2 z₀.proj, mem_chart_source _ u₀⟩, mem_univ _⟩,
       ⟨⟨mem_chart_source H2 z₀.proj, mem_chart_source H2 z₀.proj, by
          change ((unitTangentCore W).localTriv i (toF z₀)).2 ∈ f₂.source
          rw [htriv i z₀ (mem_chart_source H2 z₀.proj)]; exact mem_chart_source _ (-u₀)⟩, mem_univ _⟩⟩
    have hmd_on : ContMDiffOn I_UT I_UT ∞ toF O := by
      refine (contMDiffOn_iff_of_mem_maximalAtlas' (f := toF) (e := utChart i f₁) (e' := utChart i f₂)
        (IsManifold.subset_maximalAtlas h1_mem) (IsManifold.subset_maximalAtlas h2_mem)
        inter_subset_left (fun _ h ↦ h.2)).mpr ?_
      have hneg_cd : ContDiffOn ℝ ∞ (fun θ ↦ f₂ (-(f₁.symm θ)))
          (f₁.target ∩ f₁.symm ⁻¹' ((fun u : SmoothSphere 1 ↦ -u) ⁻¹' f₂.source)) :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (chart_mem_atlas _ (-u₀)))).comp
          ((antipodalSphereDiffeomorph 1).contMDiff.comp_contMDiffOn
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (chart_mem_atlas _ u₀))).mono
              inter_subset_left)) (fun _ h ↦ h.2))
      have hmaps : MapsTo (fun p : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × EuclideanSpace ℝ (Fin 1) ↦ p.1.2)
          ((utChart i f₁).extend I_UT '' O) (f₁.target ∩ f₁.symm ⁻¹' ((fun u : SmoothSphere 1 ↦ -u) ⁻¹' f₂.source)) := by
        rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
        have hz1' : ((unitTangentCore W).localTriv i z).2 ∈ f₁.source := hz1.1.2.2
        have hz2' : ((unitTangentCore W).localTriv i (toF z)).2 ∈ f₂.source := hz2.1.2.2
        refine ⟨f₁.map_source hz1', ?_⟩
        change -f₁.symm (f₁ ((unitTangentCore W).localTriv i z).2) ∈ f₂.source
        rw [f₁.left_inv hz1', ← htriv i z hz1.1.1]; exact hz2'
      refine (((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
        (hneg_cd.comp (contDiff_snd.comp contDiff_fst).contDiffOn hmaps)).prodMk contDiff_snd.contDiffOn).congr ?_
      rintro _ ⟨z, ⟨hz1, _⟩, rfl⟩
      have hz1' : ((unitTangentCore W).localTriv i z).2 ∈ f₁.source := hz1.1.2.2
      have hinv_z : ((utChart i f₁).extend I_UT).symm (I_UT (utChart i f₁ z)) = z :=
        (utChart i f₁).extend_left_inv (I := I_UT) hz1
      simp only [comp_apply, OpenPartialHomeomorph.extend_coe]
      rw [hinv_z]
      change I_UT (((i.1 z.proj).1, f₂ ((unitTangentCore W).localTriv i (toF z)).2), (i.1 z.proj).2) =
        (((J2 (i.1 z.proj)).1, f₂ (-f₁.symm (f₁ ((unitTangentCore W).localTriv i z).2))), (J2 (i.1 z.proj)).2)
      rw [htriv i z hz1.1.1, f₁.left_inv hz1']; rfl
    exact (hmd_on z₀ hz₀O).contMDiffAt (hOo.mem_nhds hz₀O)
  exact { toEquiv := ⟨toF, toF, hinv, hinv⟩, contMDiff_toFun := hmd, contMDiff_invFun := hmd }

@[simp] lemma antipodalUT_apply (w : W) (u : SmoothSphere 1) :
    antipodalUT (⟨w, u⟩ : UnitTangentBundle2 W) = ⟨w, -u⟩ := rfl

lemma antipodalUT_collarOutwardSection {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    (c : BoundaryCollar (𝓡 1) ∞ M W) (x : M) :
    antipodalUT (collarOutwardSection c x) = collarInwardSection c x := by
  change antipodalUT (⟨c.bdy x, actUnit (mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0))
    (normalizeR2 (e2ToR2 (0, (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))⟩ : UnitTangentBundle2 W) = _
  rw [antipodalUT_apply]; congr 1
  have hv : (0, (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ (0 : E2) := fun h ↦ by
    have := congrArg (fun p : E2 ↦ p.2 0) h; simp at this
  have hnegv : e2ToR2 (0, (-1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      -(e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
    rw [← map_neg]; congr 1; ext1 <;> simp
  have hne : e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ≠ 0 :=
    fun h ↦ hv (e2ToR2.injective (by simp at h))
  rw [hnegv, normalizeR2_neg _ hne]
  have hLinj : mfderiv J2 J2 (c.extendVal (c.bdy x)) (x, 0)
      (e2ToR2.symm (normalizeR2 (e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))).1) ≠ 0 := by
    let F := c.extendVal (c.bdy x); let G := c.extendSymmVal (x, 0)
    have hF : MDifferentiableAt J2 J2 F (x, 0) :=
      ((c.contMDiffOn_extendVal (c.bdy x)).contMDiffAt
        ((isOpen_collarDomain M).mem_nhds (mem_collarDomain_zero x))).mdifferentiableAt (by simp)
    have hG : MDifferentiableAt J2 J2 G (F (x, 0)) := by
      have hF0 : F (x, 0) = c.bdy x := c.extendVal_of_lt _ (mem_collarDomain_zero x)
      rw [hF0]
      exact ((c.contMDiffOn_extendSymmVal (x, 0)).contMDiffAt
        (c.isOpen_target.mem_nhds (c.bdy_mem_target x))).mdifferentiableAt (by simp)
    have hcomp : G ∘ F =ᶠ[𝓝 (x, (0 : EuclideanHalfSpace 1))] id := by
      filter_upwards [(isOpen_collarDomain M).mem_nhds (mem_collarDomain_zero x)] with p hp
      change c.extendSymmVal (x, 0) (c.extendVal (c.bdy x) p) = p
      rw [c.extendVal_of_lt _ hp, c.extendSymmVal_of_mem _ (c.val_mem_target ⟨p, hp⟩), c.symmVal_val]
    let v : TangentSpace J2 (x, (0 : EuclideanHalfSpace 1)) :=
      e2ToR2.symm (normalizeR2 (e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single 0 1))).1
    intro h0
    have h1 : mfderiv J2 J2 (G ∘ F) (x, 0) v = 0 := by
      rw [mfderiv_comp (x, 0) hG hF]; exact (congrArg (mfderiv J2 J2 G (F (x, 0))) h0).trans (map_zero _)
    have h2 : mfderiv J2 J2 (G ∘ F) (x, 0) = mfderiv J2 J2 id (x, 0) := hcomp.mfderiv_eq
    rw [h2, mfderiv_id] at h1
    have h1' : e2ToR2.symm (normalizeR2 (e2ToR2 (0, (1 : ℝ) • EuclideanSpace.single 0 1))).1 = (0 : E2) := h1
    exact ne_zero_of_mem_unit_sphere _ (e2ToR2.symm.injective (by simpa using h1'))
  rw [actUnit_neg _ _ hLinj, neg_neg]

lemma antipodalUT_collarInwardSection {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    (c : BoundaryCollar (𝓡 1) ∞ M W) (x : M) :
    antipodalUT (collarInwardSection c x) = collarOutwardSection c x := by
  rw [← antipodalUT_collarOutwardSection c x]; exact antipodalUT.symm_apply_apply _

end UnitTangentBundle2

namespace SpinStructure2

variable {W : Type u} [TopologicalSpace W] [T2Space W] [ChartedSpace H2 W] [IsManifold J2 ∞ W] [CompactSpace W]

/-- Pull back a 2-dimensional spin structure along the fiberwise antipodal involution `antipodalUT`. -/
def negUT (Q : SpinStructure2.{u} W) : SpinStructure2.{u} W where
  toCover := Q.toCover.pullback UnitTangentBundle2.antipodalUT.contMDiff
  fiber_connected w := by
    let φ : Q.toCover.proj ⁻¹' {z : UnitTangentBundle2 W | z.proj = w} →
        (Q.toCover.pullback UnitTangentBundle2.antipodalUT.contMDiff).Total :=
      fun q ↦ ⟨(UnitTangentBundle2.antipodalUT (Q.toCover.proj q.1), q.1),
        by change UnitTangentBundle2.antipodalUT (UnitTangentBundle2.antipodalUT _) = _; exact UnitTangentBundle2.antipodalUT.left_inv _⟩
    have hφ : Continuous φ := Continuous.subtype_mk
      ((UnitTangentBundle2.antipodalUT.continuous.comp (Q.toCover.continuous_proj.comp continuous_subtype_val)).prodMk
        continuous_subtype_val) _
    have himg : Set.range φ = (Q.toCover.pullback UnitTangentBundle2.antipodalUT.contMDiff).proj ⁻¹' {z | z.proj = w} := by
      ext p; constructor
      · rintro ⟨q, rfl⟩; exact q.2
      · intro hp
        have hq : Q.toCover.proj p.1.2 ∈ {z : UnitTangentBundle2 W | z.proj = w} := by
          rw [← p.2]; exact hp
        refine ⟨⟨p.1.2, hq⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
        change UnitTangentBundle2.antipodalUT (Q.toCover.proj p.1.2) = p.1.1
        rw [← p.2]; exact UnitTangentBundle2.antipodalUT.left_inv _
    rw [← himg, ← Set.image_univ]
    have : ConnectedSpace (Q.toCover.proj ⁻¹' {z : UnitTangentBundle2 W | z.proj = w}) :=
      isConnected_iff_connectedSpace.mp (Q.fiber_connected w)
    exact isConnected_univ.image φ hφ.continuousOn

/-- Restricting `Q.negUT` to a left collar recovers `Q.restrictRight`. -/
def restrictLeft_negUT_iso {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] [CompactSpace M]
    (Q : SpinStructure2.{u} W) (c : BoundaryCollar (𝓡 1) ∞ M W) :
    SpinStructure1Iso (Q.negUT.restrictLeft c) (Q.restrictRight c) := by
  let f : (Q.negUT.restrictLeft c).Total → (Q.restrictRight c).Total := fun p ↦
    ⟨(p.1.1, p.1.2.1.2), by
      have h1 : collarOutwardSection c p.1.1 = p.1.2.1.1 := p.2
      have h2 : UnitTangentBundle2.antipodalUT p.1.2.1.1 = Q.toCover.proj p.1.2.1.2 := p.1.2.2
      rw [← h2, ← h1, UnitTangentBundle2.antipodalUT_collarOutwardSection]⟩
  have hcont : Continuous f := by
    have h1 : Continuous (fun p : (Q.negUT.restrictLeft c).Total ↦ p.1) := continuous_subtype_val
    have h2 : Continuous (fun q : Q.negUT.toCover.Total ↦ q.1) := continuous_subtype_val
    exact Continuous.subtype_mk
      ((continuous_fst.comp h1).prodMk (continuous_snd.comp (h2.comp (continuous_snd.comp h1)))) _
  exact SmoothDoubleCover.isoOfContinuousMap (P₁ := Q.negUT.restrictLeft c) (P₂ := Q.restrictRight c) f hcont
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Restricting `Q.negUT` to a right collar recovers `Q.restrictLeft`. -/
def restrictRight_negUT_iso {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M] [CompactSpace M]
    (Q : SpinStructure2.{u} W) (c : BoundaryCollar (𝓡 1) ∞ M W) :
    SpinStructure1Iso (Q.negUT.restrictRight c) (Q.restrictLeft c) := by
  let f : (Q.negUT.restrictRight c).Total → (Q.restrictLeft c).Total := fun p ↦
    ⟨(p.1.1, p.1.2.1.2), by
      have h1 : collarInwardSection c p.1.1 = p.1.2.1.1 := p.2
      have h2 : UnitTangentBundle2.antipodalUT p.1.2.1.1 = Q.toCover.proj p.1.2.1.2 := p.1.2.2
      rw [← h2, ← h1, UnitTangentBundle2.antipodalUT_collarInwardSection]⟩
  have hcont : Continuous f := by
    have h1 : Continuous (fun p : (Q.negUT.restrictRight c).Total ↦ p.1) := continuous_subtype_val
    have h2 : Continuous (fun q : Q.negUT.toCover.Total ↦ q.1) := continuous_subtype_val
    exact Continuous.subtype_mk
      ((continuous_fst.comp h1).prodMk (continuous_snd.comp (h2.comp (continuous_snd.comp h1)))) _
  exact SmoothDoubleCover.isoOfContinuousMap (P₁ := Q.negUT.restrictRight c) (P₂ := Q.restrictLeft c) f hcont
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end SpinStructure2

end SymmetryPhysics.Topology.GeometricBordism
