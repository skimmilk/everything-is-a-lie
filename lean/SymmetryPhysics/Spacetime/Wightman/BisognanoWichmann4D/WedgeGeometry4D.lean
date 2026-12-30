/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalarFullCPT4D
import SymmetryPhysics.Spacetime.Wightman.FreeScalarReehSchliederCyclicity4D

/-!
# 4D Rindler Wedge Geometry, `(0, 1)`-Boosts, `π`-Rotation, and Antiunitary Wedge Conjugation `J`

Establishes the geometric and operator building blocks for the 4D Bisognano–Wichmann theorem on
the massive Klein–Gordon scalar field (`m > 0`) on `BosonicFockHilbert m`:

1. **Right and Left Rindler Wedges (`rightWedge`, `leftWedge`):**
   `W_R = {x ∈ ℝ⁴ | |x⁰| < x¹}` and `W_L = {x ∈ ℝ⁴ | |x⁰| < -x¹} = -W_R`, proved open,
   nonempty, and mutually spacelike separated (`rightWedge_leftWedge_spacelike`).
2. **`(0, 1)`-Boost Subgroup (`boost01SL2C`) and `x¹`-Axis `π`-Rotation (`rotX1PiSL2C`):**
   Explicit `SL(2, ℂ)` matrices for hyperbolic boosts `Λ₁(t)` in the `(x⁰, x¹)`-plane (preserving
   `W_R` and `W_L`) and the `π`-rotation `(x⁰, x¹, x², x³) ↦ (x⁰, x¹, -x², -x³)`, which commutes
   with `Λ₁(t)` and squares to `-1 ∈ SL(2, ℂ)` (acting trivially on scalar fields).
3. **One-Particle and Fock Antiunitary Wedge Conjugation (`wedgeConjOneParticle`, `wedgeConjFock`):**
   Constructs `j₁ = θ₁ ∘ u(rotX1Pi)` on `L²(H_m⁺)` and `J = Θ ∘ U(rotX1Pi)` on
   `BosonicFockHilbert m`, proving `J² = 1`, `J Ω = Ω`, `J U(Λ₁(t)) = U(Λ₁(t)) J`, and the exact
   field covariance law `J φ(f) J = φ(wedgeReflectTestFn f)` mapping `W_R` bijectively onto `W_L`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Matrix
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Matrix

noncomputable section

/-! ### Section 1: Right and Left Rindler Wedges -/

/-- Right Rindler wedge `W_R = {x ∈ ℝ⁴ | |x⁰| < x¹}` and left wedge `W_L = {x ∈ ℝ⁴ | |x⁰| < -x¹}`. -/
def rightWedge : Set Momentum := {x : Momentum | |x 0| < x 1}
def leftWedge : Set Momentum := {x : Momentum | |x 0| < -x 1}

lemma mem_rightWedge_iff {x : Momentum} : x ∈ rightWedge ↔ |x 0| < x 1 := Iff.rfl
lemma mem_leftWedge_iff {x : Momentum} : x ∈ leftWedge ↔ |x 0| < -x 1 := Iff.rfl
lemma mem_rightWedge_iff_lightcone {x : Momentum} :
    x ∈ rightWedge ↔ 0 < x 1 - x 0 ∧ 0 < x 1 + x 0 := by
  rw [mem_rightWedge_iff, abs_lt]; constructor <;> intro h <;> constructor <;> linarith
lemma isOpen_rightWedge : IsOpen rightWedge :=
  isOpen_lt (continuous_abs.comp (continuous_apply 0)) (continuous_apply 1)
lemma isOpen_leftWedge : IsOpen leftWedge :=
  isOpen_lt (continuous_abs.comp (continuous_apply 0)) (continuous_apply 1).neg
lemma rightWedge_nonempty : rightWedge.Nonempty := ⟨![0, 1, 0, 0], by simp [rightWedge]⟩
lemma leftWedge_nonempty : leftWedge.Nonempty := ⟨![0, -1, 0, 0], by simp [leftWedge]⟩
lemma leftWedge_eq_neg_rightWedge : leftWedge = -rightWedge := by
  ext x; simp [leftWedge, rightWedge]

/-- Every point of `W_R` is strictly spacelike separated from every point of `W_L`. -/
theorem rightWedge_leftWedge_spacelike {x y : Momentum}
    (hx : x ∈ rightWedge) (hy : y ∈ leftWedge) : minkowskiQuad (x - y) < 0 := by
  rw [mem_rightWedge_iff] at hx; rw [mem_leftWedge_iff] at hy
  have h1 : |x 0 - y 0| < x 1 - y 1 := by
    calc |x 0 - y 0| ≤ |x 0| + |y 0| := abs_sub (x 0) (y 0)
      _ < x 1 + -y 1 := add_lt_add hx hy
      _ = x 1 - y 1 := by ring
  have hsq : (x 0 - y 0) ^ 2 < (x 1 - y 1) ^ 2 := by
    rw [← sq_abs (x 0 - y 0), ← sq_abs (x 1 - y 1), abs_of_nonneg ((abs_nonneg _).trans h1.le)]
    exact sq_lt_sq' (by linarith [abs_nonneg (x 0 - y 0)]) h1
  unfold minkowskiQuad; simp only [Pi.sub_apply]
  linarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]

theorem spacelikeSeparated_of_wedges {f g : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) (hg : Function.support g ⊆ leftWedge) :
    SpacelikeSeparated f g := fun _ _ hx hy => by
  change minkNormSq _ < 0
  rw [show minkNormSq _ = minkowskiQuad _ from minkNormSq_eq _]
  exact rightWedge_leftWedge_spacelike (hf hx) (hg hy)

theorem spacelikeSeparated_of_wedges_symm {f g : TestFn4D}
    (hf : Function.support f ⊆ leftWedge) (hg : Function.support g ⊆ rightWedge) :
    SpacelikeSeparated f g := fun x y hx hy => by
  change minkNormSq (x - y) < 0
  rw [show minkNormSq (x - y) = minkowskiQuad (x - y) from minkNormSq_eq _,
    show minkowskiQuad (x - y) = minkowskiQuad (y - x) by unfold minkowskiQuad; simp only [Pi.sub_apply]; ring]
  exact rightWedge_leftWedge_spacelike (hg hy) (hf hx)

/-- Center `(0, 2, 0, 0)` of a closed ball of radius `1/2` lying strictly inside `W_R`. -/
def rightWedgeBaseCenter : Momentum := ![0, 2, 0, 0]

lemma closedBall_subset_rightWedge :
    Metric.closedBall rightWedgeBaseCenter (1 / 2 : ℝ) ⊆ rightWedge := by
  intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have h0 : |x 0| ≤ 1 / 2 := by
    simpa [rightWedgeBaseCenter, Real.norm_eq_abs] using (norm_le_pi_norm (x - rightWedgeBaseCenter) 0).trans hx
  have h1 : |x 1 - 2| ≤ 1 / 2 := by
    simpa [rightWedgeBaseCenter, Real.norm_eq_abs] using (norm_le_pi_norm (x - rightWedgeBaseCenter) 1).trans hx
  rw [mem_rightWedge_iff]; linarith [(abs_le.mp h1).1]

lemma ball_subset_rightWedge :
    Metric.ball rightWedgeBaseCenter (1 / 2 : ℝ) ⊆ rightWedge :=
  Metric.ball_subset_closedBall.trans closedBall_subset_rightWedge

/-! ### Section 2: `(0, 1)`-Boosts `boost01SL2C` and `x¹`-Axis `π`-Rotation `rotX1PiSL2C` -/

/-- Hyperbolic `(0, 1)`-boost matrix in `SL(2, ℂ)`. -/
def boost01SL2C (t : ℝ) : SL2C :=
  ⟨!![(Real.cosh (t / 2) : ℂ), (Real.sinh (t / 2) : ℂ);
      (Real.sinh (t / 2) : ℂ), (Real.cosh (t / 2) : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact_mod_cast (show Real.cosh (t / 2) * Real.cosh (t / 2) - Real.sinh (t / 2) * Real.sinh (t / 2) = 1 by
      nlinarith [Real.cosh_sq_sub_sinh_sq (t / 2)])⟩

lemma boost01SL2C_zero : boost01SL2C 0 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [boost01SL2C]

lemma boost01SL2C_add (s t : ℝ) : boost01SL2C (s + t) = boost01SL2C s * boost01SL2C t := by
  apply Subtype.ext
  change (boost01SL2C (s + t)).1 = (boost01SL2C s).1 * (boost01SL2C t).1
  have hc : Real.cosh ((s + t) / 2) = Real.cosh (s / 2) * Real.cosh (t / 2) +
      Real.sinh (s / 2) * Real.sinh (t / 2) := by rw [add_div, Real.cosh_add]
  have hs : Real.sinh ((s + t) / 2) = Real.sinh (s / 2) * Real.cosh (t / 2) +
      Real.cosh (s / 2) * Real.sinh (t / 2) := by rw [add_div, Real.sinh_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boost01SL2C, Matrix.mul_apply, Fin.sum_univ_two, hc, hs] <;> ring

lemma boost01SL2C_inv (t : ℝ) : (boost01SL2C t)⁻¹ = boost01SL2C (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← boost01SL2C_add, add_neg_cancel, boost01SL2C_zero]

/-- Explicit 4-vector action of `boost01SL2C t`:
`(x⁰, x¹, x², x³) ↦ (x⁰ cosh t + x¹ sinh t, x⁰ sinh t + x¹ cosh t, x², x³)`. -/
theorem sl2Act_boost01SL2C (t : ℝ) (x : Momentum) :
    sl2Act (boost01SL2C t) x =
      ![x 0 * Real.cosh t + x 1 * Real.sinh t,
        x 0 * Real.sinh t + x 1 * Real.cosh t, x 2, x 3] := by
  apply pauliMat_injective; rw [pauliMat_sl2Act]
  set c : ℝ := Real.cosh (t / 2); set s : ℝ := Real.sinh (t / 2)
  set C : ℝ := Real.cosh t; set S : ℝ := Real.sinh t
  have hc2 : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = (C : ℂ) := by
    exact_mod_cast (show c ^ 2 + s ^ 2 = C by
      have h := Real.cosh_two_mul (t / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h
      nlinarith [Real.cosh_sq_sub_sinh_sq (t / 2)])
  have hcs1 : (c : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cosh_sq_sub_sinh_sq (t / 2)
  have h2cs : 2 * (s : ℂ) * (c : ℂ) = (S : ℂ) := by
    exact_mod_cast (show 2 * s * c = S by
      have h := Real.sinh_two_mul (t / 2); rw [mul_div_cancel₀ _ two_ne_zero] at h; linarith)
  have hmat : (boost01SL2C t).1 = !![(c : ℂ), (s : ℂ); (s : ℂ), (c : ℂ)] := rfl
  rw [hmat]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  · linear_combination (x 0 : ℂ) * hc2 + (x 1 : ℂ) * h2cs + (x 3 : ℂ) * hcs1
  · linear_combination (x 0 : ℂ) * h2cs + (x 1 : ℂ) * hc2 - I * (x 2 : ℂ) * hcs1
  · linear_combination (x 0 : ℂ) * h2cs + (x 1 : ℂ) * hc2 + I * (x 2 : ℂ) * hcs1
  · linear_combination (x 0 : ℂ) * hc2 + (x 1 : ℂ) * h2cs - (x 3 : ℂ) * hcs1

lemma sl2Act_boost01SL2C_mem_rightWedge (t : ℝ) {x : Momentum} (hx : x ∈ rightWedge) :
    sl2Act (boost01SL2C t) x ∈ rightWedge := by
  rw [mem_rightWedge_iff_lightcone] at hx ⊢; rw [sl2Act_boost01SL2C]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : (x 0 * Real.sinh t + x 1 * Real.cosh t) - (x 0 * Real.cosh t + x 1 * Real.sinh t) =
      (x 1 - x 0) * Real.exp (-t) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  have h2 : (x 0 * Real.sinh t + x 1 * Real.cosh t) + (x 0 * Real.cosh t + x 1 * Real.sinh t) =
      (x 1 + x 0) * Real.exp t := by rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [h1, h2]; exact ⟨mul_pos hx.1 (Real.exp_pos _), mul_pos hx.2 (Real.exp_pos _)⟩

lemma sl2Act_boost01SL2C_mem_leftWedge (t : ℝ) {x : Momentum} (hx : x ∈ leftWedge) :
    sl2Act (boost01SL2C t) x ∈ leftWedge := by
  rw [leftWedge_eq_neg_rightWedge, Set.mem_neg] at hx ⊢
  rw [← sl2Act_neg]; exact sl2Act_boost01SL2C_mem_rightWedge t hx

/-- `SL(2, ℂ)` lift of the `π`-rotation around the `x¹`-axis: `i σ¹ = !![0, i; i, 0]`. -/
def rotX1PiSL2C : SL2C :=
  ⟨!![(0 : ℂ), I; I, 0], by rw [Matrix.det_fin_two]; simp⟩

lemma rotX1PiSL2C_sq : rotX1PiSL2C * rotX1PiSL2C = -1 := by
  apply Subtype.ext
  change rotX1PiSL2C.1 * rotX1PiSL2C.1 = (-1 : Matrix (Fin 2) (Fin 2) ℂ)
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotX1PiSL2C, Matrix.mul_apply, Fin.sum_univ_two]

lemma rotX1PiSL2C_inv : rotX1PiSL2C⁻¹ = -rotX1PiSL2C := by
  apply inv_eq_of_mul_eq_one_right
  have h : rotX1PiSL2C * (-rotX1PiSL2C) = -(rotX1PiSL2C * rotX1PiSL2C) := by
    apply Subtype.ext; change rotX1PiSL2C.1 * (-rotX1PiSL2C.1) = -(rotX1PiSL2C.1 * rotX1PiSL2C.1); simp
  rw [h, rotX1PiSL2C_sq, neg_neg]

lemma rotX1PiSL2C_comm_boost01SL2C (t : ℝ) :
    rotX1PiSL2C * boost01SL2C t = boost01SL2C t * rotX1PiSL2C := by
  apply Subtype.ext
  change rotX1PiSL2C.1 * (boost01SL2C t).1 = (boost01SL2C t).1 * rotX1PiSL2C.1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotX1PiSL2C, boost01SL2C, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Explicit 4-vector action of `rotX1PiSL2C`: `(x⁰, x¹, x², x³) ↦ (x⁰, x¹, -x², -x³)`. -/
theorem sl2Act_rotX1PiSL2C (x : Momentum) :
    sl2Act rotX1PiSL2C x = ![x 0, x 1, -x 2, -x 3] := by
  apply pauliMat_injective; rw [pauliMat_sl2Act]
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [rotX1PiSL2C, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]; ring_nf;
     try simp [Complex.I_sq, hI3]; try ring)

lemma rotX1PiSL2C_inv_eq_neg_mul : rotX1PiSL2C⁻¹ = (-1 : SL2C) * rotX1PiSL2C := by
  rw [rotX1PiSL2C_inv]; apply Subtype.ext
  change -rotX1PiSL2C.1 = (-1 : Matrix (Fin 2) (Fin 2) ℂ) * rotX1PiSL2C.1; simp

lemma sl2Act_rotX1PiSL2C_inv (x : Momentum) :
    sl2Act rotX1PiSL2C⁻¹ x = ![x 0, x 1, -x 2, -x 3] := by
  rw [rotX1PiSL2C_inv_eq_neg_mul, sl2Act_mul, sl2Act_neg_one, sl2Act_rotX1PiSL2C]

lemma boostSpatial_neg_one {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    boostSpatial hm (-1 : SL2C) q = q := by
  ext i; change (sl2Act (-1) (onShellFourMom hm q)) i.succ = q i
  rw [sl2Act_neg_one, onShellFourMom_succ]

lemma boostSpatial_rotX1PiSL2C {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    boostSpatial hm rotX1PiSL2C q = ![q 0, -q 1, -q 2] := by
  have h := sl2Act_rotX1PiSL2C (onShellFourMom hm q)
  ext i; fin_cases i
  · change (sl2Act rotX1PiSL2C (onShellFourMom hm q)) 1 = q 0; rw [h]; simp
  · change (sl2Act rotX1PiSL2C (onShellFourMom hm q)) 2 = -q 1; rw [h]; simp
  · change (sl2Act rotX1PiSL2C (onShellFourMom hm q)) 3 = -q 2; rw [h]; simp

lemma boostSpatial_rotX1PiSL2C_inv {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    boostSpatial hm rotX1PiSL2C⁻¹ q = ![q 0, -q 1, -q 2] := by
  rw [rotX1PiSL2C_inv_eq_neg_mul, boostSpatial_mul]
  change boostSpatial hm (-1) (boostSpatial hm rotX1PiSL2C q) = _
  rw [boostSpatial_neg_one, boostSpatial_rotX1PiSL2C]

lemma scalarOneParticleUnitary_neg_one {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    scalarOneParticleUnitary hm ⟨-1, 0⟩ ψ = ψ := by
  apply Lp.ext
  filter_upwards [scalarOneParticleUnitary_coeFn hm ⟨-1, 0⟩ ψ] with q hq
  rw [hq]
  have hinv : (-1 : SL2C)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  simp [hinv, boostSpatial_neg_one, minkDot_zero_left]

lemma bosonicFockPoincareRep_neg_one {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    bosonicFockPoincareRep hm ⟨-1, 0⟩ Ψ = Ψ := by
  refine lp.ext (funext fun n => Subtype.ext (Lp.ext ?_))
  filter_upwards [fockLpUnitary_coeFn hm n ⟨-1, 0⟩ (Ψ n).1] with q hq
  change fockLpUnitary hm n ⟨-1, 0⟩ (Ψ n).1 q = (Ψ n).1 q
  rw [hq]
  have hinv : (-1 : SL2C)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  have hpi : boostSpatialPi hm (-1 : SL2C) q = q := funext fun k => boostSpatial_neg_one hm (q k)
  change fockPhase hm 0 q * (Ψ n).1 (boostSpatialPi hm (-1 : SL2C)⁻¹ q) = (Ψ n).1 q
  rw [hinv, hpi]; simp [fockPhase, minkDot_zero_left]

/-! ### Section 3: Wedge Reflection on Spacetime and Test Functions -/

/-- Wedge spacetime reflection `j(x⁰, x¹, x², x³) = (-x⁰, -x¹, x², x³) = -(rotX1Pi · x)`. -/
def wedgeReflectVec (x : Momentum) : Momentum := ![-x 0, -x 1, x 2, x 3]
lemma wedgeReflectVec_eq (x : Momentum) : wedgeReflectVec x = -sl2Act rotX1PiSL2C x := by
  rw [sl2Act_rotX1PiSL2C]; ext μ; fin_cases μ <;> simp [wedgeReflectVec]
lemma wedgeReflectVec_involutive (x : Momentum) : wedgeReflectVec (wedgeReflectVec x) = x := by
  ext μ; fin_cases μ <;> simp [wedgeReflectVec]
lemma wedgeReflectVec_mem_leftWedge {x : Momentum} (hx : x ∈ rightWedge) :
    wedgeReflectVec x ∈ leftWedge := by
  rw [mem_leftWedge_iff, mem_rightWedge_iff] at *; simpa [wedgeReflectVec] using hx
lemma wedgeReflectVec_mem_rightWedge {x : Momentum} (hx : x ∈ leftWedge) :
    wedgeReflectVec x ∈ rightWedge := by
  rw [mem_leftWedge_iff, mem_rightWedge_iff] at *; simpa [wedgeReflectVec] using hx

/-- Antilinear wedge reflection on Schwartz test functions: `(j_* f)(x) = star (f(-x⁰, -x¹, x², x³))`. -/
def wedgeReflectTestFn (f : TestFn4D) : TestFn4D :=
  cptTestFn (poincareTestAct ⟨rotX1PiSL2C, 0⟩ f)
lemma wedgeReflectTestFn_apply (f : TestFn4D) (x : Momentum) :
    wedgeReflectTestFn f x = star (f (wedgeReflectVec x)) := by
  unfold wedgeReflectTestFn; rw [cptTestFn_apply, poincareTestAct_apply]
  congr 2; rw [sub_zero, sl2Act_neg, sl2Act_rotX1PiSL2C_inv]; ext μ; fin_cases μ <;> simp [wedgeReflectVec]
lemma wedgeReflectTestFn_involutive (f : TestFn4D) :
    wedgeReflectTestFn (wedgeReflectTestFn f) = f := by
  ext x; rw [wedgeReflectTestFn_apply, wedgeReflectTestFn_apply, wedgeReflectVec_involutive, star_star]
lemma wedgeReflectTestFn_conj (f : TestFn4D) :
    conjTestFn (wedgeReflectTestFn f) = wedgeReflectTestFn (conjTestFn f) := by
  ext x; simp [conjTestFn_apply, wedgeReflectTestFn_apply]
lemma wedgeReflectTestFn_real {f : TestFn4D} (hreal : conjTestFn f = f) :
    conjTestFn (wedgeReflectTestFn f) = wedgeReflectTestFn f := by
  rw [wedgeReflectTestFn_conj, hreal]
lemma support_wedgeReflectTestFn_subset_leftWedge {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) :
    Function.support (wedgeReflectTestFn f) ⊆ leftWedge := fun x hx => by
  have hfx : f (wedgeReflectVec x) ≠ 0 := fun h0 => hx (by rw [wedgeReflectTestFn_apply, h0, star_zero])
  simpa [wedgeReflectVec_involutive] using wedgeReflectVec_mem_leftWedge (hf hfx)
lemma support_wedgeReflectTestFn_subset_rightWedge {f : TestFn4D}
    (hf : Function.support f ⊆ leftWedge) :
    Function.support (wedgeReflectTestFn f) ⊆ rightWedge := fun x hx => by
  have hfx : f (wedgeReflectVec x) ≠ 0 := fun h0 => hx (by rw [wedgeReflectTestFn_apply, h0, star_zero])
  simpa [wedgeReflectVec_involutive] using wedgeReflectVec_mem_rightWedge (hf hfx)
lemma support_boost_testFn_rightWedge (t : ℝ) {f : TestFn4D}
    (hf : Function.support f ⊆ rightWedge) :
    Function.support (poincareTestAct ⟨boost01SL2C t, 0⟩ f) ⊆ rightWedge := fun x hx => by
  have hfx : f (sl2Act (boost01SL2C (-t)) x) ≠ 0 := by
    simpa [poincareTestAct_apply, sub_zero, boost01SL2C_inv] using hx
  simpa [← sl2Act_mul, ← boost01SL2C_add, boost01SL2C_zero, sl2Act_one] using
    sl2Act_boost01SL2C_mem_rightWedge t (hf hfx)

lemma support_boost_testFn_leftWedge (t : ℝ) {f : TestFn4D}
    (hf : Function.support f ⊆ leftWedge) :
    Function.support (poincareTestAct ⟨boost01SL2C t, 0⟩ f) ⊆ leftWedge := fun x hx => by
  have hfx : f (sl2Act (boost01SL2C (-t)) x) ≠ 0 := by
    simpa [poincareTestAct_apply, sub_zero, boost01SL2C_inv] using hx
  simpa [← sl2Act_mul, ← boost01SL2C_add, boost01SL2C_zero, sl2Act_one] using
    sl2Act_boost01SL2C_mem_leftWedge t (hf hfx)

/-! ### Section 4: One-Particle and Fock Boost Unitaries and Antiunitary Wedge Conjugation `J` -/

private lemma poincare_pure_mul (A B : SL2C) :
    (⟨A, 0⟩ : PoincareCover) * ⟨B, 0⟩ = ⟨A * B, 0⟩ := by
  cases A; cases B; refine PoincareCover.ext rfl ?_
  change (0 : Momentum) + sl2Act _ 0 = 0; rw [sl2Act_zero, add_zero]

private lemma poincare_pure_one : (⟨(1 : SL2C), 0⟩ : PoincareCover) = 1 := rfl

lemma scalarOneParticleUnitary_one {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    scalarOneParticleUnitary hm 1 ψ = ψ := by
  apply Lp.ext
  filter_upwards [scalarOneParticleUnitary_coeFn hm 1 ψ] with q hq
  rw [hq]; change Complex.exp (I * (minkDot 0 (onShellFourMom hm q) : ℂ)) * ψ (boostSpatial hm (1 : SL2C)⁻¹ q) = ψ q
  simp [minkDot_zero_left, inv_one, boostSpatial_one]

lemma scalarOneParticleUnitary_mul {m : ℝ} (hm : 0 < m) (g₁ g₂ : PoincareCover)
    (ψ : Lp ℂ 2 (onShellMeasure m)) :
    scalarOneParticleUnitary hm (g₁ * g₂) ψ =
      scalarOneParticleUnitary hm g₁ (scalarOneParticleUnitary hm g₂ ψ) := by
  apply Lp.ext
  filter_upwards [scalarOneParticleUnitary_coeFn hm (g₁ * g₂) ψ,
    scalarOneParticleUnitary_coeFn hm g₁ (scalarOneParticleUnitary hm g₂ ψ),
    (measurePreserving_boostSpatial hm g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
      (scalarOneParticleUnitary_coeFn hm g₂ ψ)] with q h12 h1 h2
  simp only [Function.comp_apply] at h2; rw [h12, h1, h2]
  have hbst : boostSpatial hm (g₁ * g₂).rot⁻¹ q =
      boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q) := by
    change boostSpatial hm (g₁.rot * g₂.rot)⁻¹ q = _; rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl
  have hph : Complex.exp (I * (minkDot (g₁ * g₂).trans (onShellFourMom hm q) : ℂ)) =
      Complex.exp (I * (minkDot g₁.trans (onShellFourMom hm q) : ℂ)) *
        Complex.exp (I * (minkDot g₂.trans (onShellFourMom hm (boostSpatial hm g₁.rot⁻¹ q)) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1
    have hsh : onShellFourMom hm (boostSpatial hm g₁.rot⁻¹ q) = sl2Act g₁.rot⁻¹ (onShellFourMom hm q) := by
      unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
    change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) (onShellFourMom hm q) : ℂ) = _
    rw [minkDot_add_left, minkDot_sl2Act_left, hsh]; push_cast; ring
  rw [hbst, hph, mul_assoc]

/-- One-particle unitary `(0, 1)`-boost `u(Λ₁(t))` on `L²(H_m⁺)`. -/
def boostOneParticle {m : ℝ} (hm : 0 < m) (t : ℝ) :
    Lp ℂ 2 (onShellMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (onShellMeasure m) where
  toLinearEquiv :=
    { toFun := scalarOneParticleUnitary hm ⟨boost01SL2C t, 0⟩
      invFun := scalarOneParticleUnitary hm ⟨boost01SL2C (-t), 0⟩
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun ψ => by
        rw [← scalarOneParticleUnitary_mul, poincare_pure_mul, ← boost01SL2C_add,
          neg_add_cancel, boost01SL2C_zero, poincare_pure_one, scalarOneParticleUnitary_one]
      right_inv := fun ψ => by
        rw [← scalarOneParticleUnitary_mul, poincare_pure_mul, ← boost01SL2C_add,
          add_neg_cancel, boost01SL2C_zero, poincare_pure_one, scalarOneParticleUnitary_one] }
  norm_map' := (scalarOneParticleUnitary hm ⟨boost01SL2C t, 0⟩).norm_map

lemma boostOneParticle_zero {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    boostOneParticle hm 0 ψ = ψ := by
  change scalarOneParticleUnitary hm ⟨boost01SL2C 0, 0⟩ ψ = ψ
  rw [boost01SL2C_zero, poincare_pure_one, scalarOneParticleUnitary_one]

lemma boostOneParticle_add {m : ℝ} (hm : 0 < m) (s t : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    boostOneParticle hm (s + t) ψ = boostOneParticle hm s (boostOneParticle hm t ψ) := by
  change scalarOneParticleUnitary hm ⟨boost01SL2C (s + t), 0⟩ ψ =
    scalarOneParticleUnitary hm ⟨boost01SL2C s, 0⟩ (scalarOneParticleUnitary hm ⟨boost01SL2C t, 0⟩ ψ)
  rw [boost01SL2C_add, ← poincare_pure_mul, scalarOneParticleUnitary_mul]

lemma boostOneParticle_symm {m : ℝ} (hm : 0 < m) (t : ℝ) :
    (boostOneParticle hm t).symm = boostOneParticle hm (-t) := by ext ψ; rfl

lemma boostOneParticle_posShellLp {m : ℝ} (hm : 0 < m) (t : ℝ) (f : TestFn4D) :
    boostOneParticle hm t (posShellLp hm (schwartzToFreeTestFn hm f)) =
      posShellLp hm (schwartzToFreeTestFn hm (poincareTestAct ⟨boost01SL2C t, 0⟩ f)) :=
  scalarOneParticleUnitary_posShellLp hm ⟨boost01SL2C t, 0⟩ f

private lemma wedgeConjOneParticle_inv_aux {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩
      (lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ))) = ψ := by
  apply Lp.ext
  filter_upwards [lpConj_coeFn (onShellMeasure m) _,
    scalarOneParticleUnitary_coeFn hm ⟨rotX1PiSL2C, 0⟩ _,
    (measurePreserving_boostSpatial hm rotX1PiSL2C⁻¹).quasiMeasurePreserving.ae_eq_comp
      (lpConj_coeFn (onShellMeasure m) _),
    (measurePreserving_boostSpatial hm rotX1PiSL2C⁻¹).quasiMeasurePreserving.ae_eq_comp
      (scalarOneParticleUnitary_coeFn hm ⟨rotX1PiSL2C, 0⟩ ψ)] with q h1 h2 h3 h4
  simp only [Function.comp_apply] at h3 h4; rw [h1, h2, h3, h4]
  have hbb : boostSpatial hm rotX1PiSL2C⁻¹ (boostSpatial hm rotX1PiSL2C⁻¹ q) = q := by
    rw [boostSpatial_rotX1PiSL2C_inv, boostSpatial_rotX1PiSL2C_inv]; ext i; fin_cases i <;> simp
  simp [minkDot_zero_left, hbb]

/-- One-particle antiunitary wedge conjugation `j₁ = θ₁ ∘ u(rotX1Pi)` on `L²(H_m⁺)`. -/
def wedgeConjOneParticle {m : ℝ} (hm : 0 < m) :
    Lp ℂ 2 (onShellMeasure m) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (onShellMeasure m) where
  toFun ψ := lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ)
  invFun ψ := lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ)
  map_add' ψ χ := by rw [map_add, map_add]
  map_smul' c ψ := by rw [map_smul, map_smulₛₗ]
  left_inv := wedgeConjOneParticle_inv_aux hm
  right_inv := wedgeConjOneParticle_inv_aux hm
  norm_map' ψ := by
    change ‖lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ)‖ = ‖ψ‖
    rw [(lpConj _).norm_map, (scalarOneParticleUnitary _ _).norm_map]

lemma wedgeConjOneParticle_coeFn {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    (wedgeConjOneParticle hm ψ : (Fin 3 → ℝ) → ℂ) =ᵐ[onShellMeasure m]
      fun q => star (ψ ![q 0, -q 1, -q 2]) := by
  filter_upwards [lpConj_coeFn (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ),
    scalarOneParticleUnitary_coeFn hm ⟨rotX1PiSL2C, 0⟩ ψ] with q h1 h2
  change lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ) q = _
  rw [h1, h2, boostSpatial_rotX1PiSL2C_inv]; simp [minkDot_zero_left]

lemma wedgeConjOneParticle_involutive {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m)) :
    wedgeConjOneParticle hm (wedgeConjOneParticle hm ψ) = ψ :=
  (wedgeConjOneParticle hm).left_inv ψ

lemma wedgeConjOneParticle_inner {m : ℝ} (hm : 0 < m) (ψ χ : Lp ℂ 2 (onShellMeasure m)) :
    ⟪wedgeConjOneParticle hm ψ, wedgeConjOneParticle hm χ⟫_ℂ = ⟪χ, ψ⟫_ℂ :=
  antiunitary_inner (wedgeConjOneParticle hm) ψ χ

lemma wedgeConjOneParticle_posShellLp {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    wedgeConjOneParticle hm (posShellLp hm (schwartzToFreeTestFn hm f)) =
      posShellLp hm (schwartzToFreeTestFn hm (wedgeReflectTestFn f)) := by
  change lpConj (onShellMeasure m)
      (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ (posShellLp hm (schwartzToFreeTestFn hm f))) = _
  rw [scalarOneParticleUnitary_posShellLp]
  set g : TestFn4D := poincareTestAct ⟨rotX1PiSL2C, 0⟩ f
  apply Lp.ext
  filter_upwards [lpConj_coeFn (onShellMeasure m) (posShellLp hm (schwartzToFreeTestFn hm g)),
    (schwartzToFreeTestFn hm g).mem_pos.coeFn_toLp,
    (schwartzToFreeTestFn hm (cptTestFn g)).mem_pos.coeFn_toLp] with q h1 h2 h3
  rw [h1]; unfold posShellLp wedgeReflectTestFn; rw [h2, h3]
  change star (fourier4D g (onShellFourMom hm q)) = fourier4D (cptTestFn g) (onShellFourMom hm q)
  unfold fourier4D
  rw [show star (∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * g x) =
      ∫ x : Momentum, star (Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * g x) by
    simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
      (φ := fun x : Momentum => Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * g x)).symm,
    ← MeasureTheory.integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
  rw [cptTestFn_apply, Complex.star_def, map_mul, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def]
  congr 2
  have hneg : minkDot (onShellFourMom hm q) (-x) = -minkDot (onShellFourMom hm q) x := by
    simp [minkDot]; ring
  rw [hneg]; push_cast; ring

lemma wedgeConjOneParticle_comm_boost {m : ℝ} (hm : 0 < m) (t : ℝ)
    (ψ : Lp ℂ 2 (onShellMeasure m)) :
    wedgeConjOneParticle hm (boostOneParticle hm t ψ) =
      boostOneParticle hm t (wedgeConjOneParticle hm ψ) := by
  have hlp (A : SL2C) (φ : Lp ℂ 2 (onShellMeasure m)) :
      lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨A, 0⟩ φ) =
        scalarOneParticleUnitary hm ⟨A, 0⟩ (lpConj (onShellMeasure m) φ) := by
    apply Lp.ext
    filter_upwards [lpConj_coeFn (onShellMeasure m) _, scalarOneParticleUnitary_coeFn hm ⟨A, 0⟩ φ,
      scalarOneParticleUnitary_coeFn hm ⟨A, 0⟩ (lpConj (onShellMeasure m) φ),
      (measurePreserving_boostSpatial hm A⁻¹).quasiMeasurePreserving.ae_eq_comp
        (lpConj_coeFn (onShellMeasure m) φ)] with q h1 h2 h3 h4
    simp only [Function.comp_apply] at h4; rw [h1, h2, h3, h4]; simp [minkDot_zero_left]
  change lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩
      (scalarOneParticleUnitary hm ⟨boost01SL2C t, 0⟩ ψ)) =
    scalarOneParticleUnitary hm ⟨boost01SL2C t, 0⟩
      (lpConj (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ))
  rw [← scalarOneParticleUnitary_mul, poincare_pure_mul, rotX1PiSL2C_comm_boost01SL2C,
    ← poincare_pure_mul, scalarOneParticleUnitary_mul, hlp]

private lemma bosonicFockPoincareRep_mul_apply {m : ℝ} (hm : 0 < m)
    (g₁ g₂ : PoincareCover) (Ψ : BosonicFockHilbert m) :
    bosonicFockPoincareRep hm g₁ (bosonicFockPoincareRep hm g₂ Ψ) =
      bosonicFockPoincareRep hm (g₁ * g₂) Ψ :=
  lp.ext (funext fun n => by simp only [bosonicFockPoincareRep_apply, map_mul]; rfl)
private lemma bosonicFockPoincareRep_one_apply {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    bosonicFockPoincareRep hm 1 Ψ = Ψ :=
  lp.ext (funext fun n => by simp only [map_one]; rfl)
private lemma bosonicFockPoincareRep_congr {m : ℝ} (hm : 0 < m) {g₁ g₂ : PoincareCover}
    (h : g₁ = g₂) (Ψ : BosonicFockHilbert m) :
    bosonicFockPoincareRep hm g₁ Ψ = bosonicFockPoincareRep hm g₂ Ψ := h ▸ rfl

/-- Full Fock-space unitary `(0, 1)`-boost `U(Λ₁(t))` on `BosonicFockHilbert m`. -/
def boostFock {m : ℝ} (hm : 0 < m) (t : ℝ) :
    BosonicFockHilbert m ≃ₗᵢ[ℂ] BosonicFockHilbert m where
  toFun Ψ := bosonicFockPoincareRep hm ⟨boost01SL2C t, 0⟩ Ψ
  invFun Ψ := bosonicFockPoincareRep hm ⟨boost01SL2C (-t), 0⟩ Ψ
  map_add' Ψ Φ := lp.ext (funext fun n => by simp [bosonicFockPoincareRep_apply])
  map_smul' c Ψ := lp.ext (funext fun n => by simp [bosonicFockPoincareRep_apply])
  left_inv Ψ := by
    have hg : (⟨boost01SL2C (-t), 0⟩ : PoincareCover) * ⟨boost01SL2C t, 0⟩ = 1 := by
      rw [poincare_pure_mul, ← boost01SL2C_add, neg_add_cancel, boost01SL2C_zero]; rfl
    exact (bosonicFockPoincareRep_mul_apply hm _ _ Ψ).trans
      ((bosonicFockPoincareRep_congr hm hg Ψ).trans (bosonicFockPoincareRep_one_apply hm Ψ))
  right_inv Ψ := by
    have hg : (⟨boost01SL2C t, 0⟩ : PoincareCover) * ⟨boost01SL2C (-t), 0⟩ = 1 := by
      rw [poincare_pure_mul, ← boost01SL2C_add, add_neg_cancel, boost01SL2C_zero]; rfl
    exact (bosonicFockPoincareRep_mul_apply hm _ _ Ψ).trans
      ((bosonicFockPoincareRep_congr hm hg Ψ).trans (bosonicFockPoincareRep_one_apply hm Ψ))
  norm_map' Ψ := (bosonicFockPoincareRep hm ⟨boost01SL2C t, 0⟩).norm_map Ψ

lemma boostFock_zero {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) : boostFock hm 0 Ψ = Ψ :=
  (bosonicFockPoincareRep_congr hm (by rw [boost01SL2C_zero]; rfl) Ψ).trans
    (bosonicFockPoincareRep_one_apply hm Ψ)
lemma boostFock_add {m : ℝ} (hm : 0 < m) (s t : ℝ) (Ψ : BosonicFockHilbert m) :
    boostFock hm (s + t) Ψ = boostFock hm s (boostFock hm t Ψ) :=
  (bosonicFockPoincareRep_congr hm (by rw [boost01SL2C_add, ← poincare_pure_mul]) Ψ).trans
    (bosonicFockPoincareRep_mul_apply hm _ _ Ψ).symm
lemma boostFock_vac {m : ℝ} (hm : 0 < m) (t : ℝ) :
    boostFock hm t (bosonicFockVac m) = bosonicFockVac m := bosonicFockVac_inv hm ⟨boost01SL2C t, 0⟩
lemma boostFock_mem_domain {m : ℝ} (hm : 0 < m) (t : ℝ) {Ψ : BosonicFockHilbert m}
    (hΨ : Ψ ∈ bosonicFockDomain m) : boostFock hm t Ψ ∈ bosonicFockDomain m :=
  bosonicFockDomain_poincare_inv hm ⟨boost01SL2C t, 0⟩ hΨ

private lemma wedgeConjFock_inv_aux {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    freeScalarCPT hm (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩
      (freeScalarCPT hm (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ))) = Ψ := by
  have hcov := freeScalarCPT_poincare_covariant hm 0 rotX1PiSL2C
    (freeScalarCPT hm (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ))
  have hneg0 : (⟨rotX1PiSL2C, -(0 : Momentum)⟩ : PoincareCover) = ⟨rotX1PiSL2C, 0⟩ := by rw [neg_zero]
  have h1 : bosonicFockPoincareRep hm ⟨rotX1PiSL2C, -0⟩
      (freeScalarCPT hm (freeScalarCPT hm (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ))) =
      bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ) :=
    (bosonicFockPoincareRep_congr hm hneg0 _).trans
      (congr_arg (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩) (freeScalarCPT_involutive hm _))
  have hg : (⟨rotX1PiSL2C, 0⟩ : PoincareCover) * ⟨rotX1PiSL2C, 0⟩ = ⟨-1, 0⟩ := by
    rw [poincare_pure_mul, rotX1PiSL2C_sq]
  exact hcov.trans (h1.trans ((bosonicFockPoincareRep_mul_apply hm _ _ Ψ).trans
    ((bosonicFockPoincareRep_congr hm hg Ψ).trans (bosonicFockPoincareRep_neg_one hm Ψ))))

/-- Full Fock-space antiunitary wedge conjugation `J = Θ ∘ U(rotX1Pi)` on `BosonicFockHilbert m`. -/
def wedgeConjFock {m : ℝ} (hm : 0 < m) :
    BosonicFockHilbert m ≃ₗᵢ⋆[ℂ] BosonicFockHilbert m where
  toFun Ψ := freeScalarCPT hm (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ)
  invFun Ψ := freeScalarCPT hm (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ)
  map_add' Ψ Φ := lp.ext (funext fun n => by simp [freeScalarCPT_apply, bosonicFockPoincareRep_apply])
  map_smul' c Ψ := lp.ext (funext fun n => by simp [freeScalarCPT_apply, bosonicFockPoincareRep_apply, map_smulₛₗ])
  left_inv := wedgeConjFock_inv_aux hm
  right_inv := wedgeConjFock_inv_aux hm
  norm_map' Ψ := by
    change ‖freeScalarCPT hm (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ)‖ = ‖Ψ‖
    rw [freeScalarCPT_norm hm, (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩).norm_map]

theorem wedgeConjFock_involutive {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    wedgeConjFock hm (wedgeConjFock hm Ψ) = Ψ := (wedgeConjFock hm).left_inv Ψ
theorem wedgeConjFock_inner {m : ℝ} (hm : 0 < m) (Ψ Φ : BosonicFockHilbert m) :
    ⟪wedgeConjFock hm Ψ, wedgeConjFock hm Φ⟫_ℂ = ⟪Φ, Ψ⟫_ℂ := antiunitary_inner (wedgeConjFock hm) Ψ Φ
theorem wedgeConjFock_vac {m : ℝ} (hm : 0 < m) :
    wedgeConjFock hm (bosonicFockVac m) = bosonicFockVac m := by
  change freeScalarCPT hm (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ (bosonicFockVac m)) = _
  rw [bosonicFockVac_inv, freeScalarCPT_vac]
theorem wedgeConjFock_mem_domain {m : ℝ} (hm : 0 < m) {Ψ : BosonicFockHilbert m}
    (hΨ : Ψ ∈ bosonicFockDomain m) : wedgeConjFock hm Ψ ∈ bosonicFockDomain m :=
  freeScalarCPT_mem_domain hm (bosonicFockDomain_poincare_inv hm ⟨rotX1PiSL2C, 0⟩ hΨ)
theorem wedgeConjFock_comm_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (Ψ : BosonicFockHilbert m) :
    wedgeConjFock hm (boostFock hm t Ψ) = boostFock hm t (wedgeConjFock hm Ψ) := by
  have hg : (⟨rotX1PiSL2C, 0⟩ : PoincareCover) * ⟨boost01SL2C t, 0⟩ =
      ⟨boost01SL2C t, 0⟩ * ⟨rotX1PiSL2C, 0⟩ := by
    rw [poincare_pure_mul, poincare_pure_mul, rotX1PiSL2C_comm_boost01SL2C]
  have h1 : bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ (bosonicFockPoincareRep hm ⟨boost01SL2C t, 0⟩ Ψ) =
      bosonicFockPoincareRep hm ⟨boost01SL2C t, 0⟩ (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ) :=
    (bosonicFockPoincareRep_mul_apply hm _ _ Ψ).trans
      ((bosonicFockPoincareRep_congr hm hg Ψ).trans (bosonicFockPoincareRep_mul_apply hm _ _ Ψ).symm)
  have h2 := congr_arg (freeScalarCPT hm) h1
  have h3 := freeScalarCPT_poincare_covariant hm 0 (boost01SL2C t) (bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ Ψ)
  rw [neg_zero] at h3
  exact h2.trans h3

/-- Exact field operator covariance under wedge conjugation `J = Θ U(rotX1Pi)`:
`J (φ(f) ψ) = φ(wedgeReflectTestFn f) (J ψ)` on the dense Fock domain. -/
theorem wedgeConjFock_domainOp {m : ℝ} (hm : 0 < m) (f : TestFn4D) (ψ : bosonicFockDomain m) :
    wedgeConjFock hm (freeScalarDomainOp hm f ψ : BosonicFockHilbert m) =
      (freeScalarDomainOp hm (wedgeReflectTestFn f)
        ⟨wedgeConjFock hm ψ.1, wedgeConjFock_mem_domain hm ψ.2⟩ : BosonicFockHilbert m) :=
  (congr_arg (freeScalarCPT hm) (freeScalarDomainOp_poincare_covariant hm ⟨rotX1PiSL2C, 0⟩ f ψ)).trans
    (freeScalarCPT_domainOp hm (poincareTestAct ⟨rotX1PiSL2C, 0⟩ f)
      ⟨bosonicFockPoincareRep hm ⟨rotX1PiSL2C, 0⟩ ψ.1, bosonicFockDomain_poincare_inv hm ⟨rotX1PiSL2C, 0⟩ ψ.2⟩)

/-- Exact field operator covariance under `(0, 1)`-boosts:
`U(Λ₁(t)) (φ(f) ψ) = φ(poincareTestAct ⟨boost01SL2C t, 0⟩ f) (U(Λ₁(t)) ψ)`. -/
theorem boostFock_domainOp {m : ℝ} (hm : 0 < m) (t : ℝ) (f : TestFn4D) (ψ : bosonicFockDomain m) :
    boostFock hm t (freeScalarDomainOp hm f ψ : BosonicFockHilbert m) =
      (freeScalarDomainOp hm (poincareTestAct ⟨boost01SL2C t, 0⟩ f)
        ⟨boostFock hm t ψ.1, boostFock_mem_domain hm t ψ.2⟩ : BosonicFockHilbert m) :=
  freeScalarDomainOp_poincare_covariant hm ⟨boost01SL2C t, 0⟩ f ψ

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
