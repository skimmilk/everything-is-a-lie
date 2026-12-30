/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.NonLiftingObstruction

/-!
# Smooth 4-Chart Atlas, Hopf Monopole Connections, and Non-Lifting Obstruction on `S² × S²`

This module constructs the geometric bundle data on the closed simply-connected Spin 4-manifold
`S² × S²`:

1. **Explicit Smooth 2-Chart Stereographic Atlas on `S²` and 4-Chart Atlas on `S² × S²`:**
   Constructs `stereogS2 : Fin 2 → ℝ → ℝ → (Fin 3 → ℝ)` covering `S² ⊂ ℝ³`, holomorphic
   orientation-preserving overlap transition `s2ChartTransition (x, y) = (x / r², -y / r²)`
   (`det J = 1 / r⁴ > 0`), and the induced 4-chart atlas `s2xs2ChartTransition` on `S² × S²`
   satisfying the exact triple-overlap cocycle identity.
2. **Smooth Dirac/Hopf Monopole Connections & Exact Chart-Overlap Gauge Compatibility:**
   Constructs the maximal-torus (abelian) Hopf monopole connections `soS2xS2Conn` (`SO(M)`),
   `so3S2xS2Conn` (`SO(3)`), and `psunS2xS2Conn` (`PSU(N)`) for arbitrary integer fluxes
   `(m₁, m₂) ∈ ℤ²`, proving `ContDiff ℝ 2`, exact Lie-algebra membership, exact scalar curvature
   `s2xs2ScalarCurv`, and exact transition compatibility on every chart overlap of `S² × S²`.
3. **Genuine Non-Lifting Obstruction on `S² × S²`:**
   Proves directly from the transition functions that the `SO(M)` (`M ≥ 3`) bundle lifts to
   `CompactSpin M` iff `2 ∣ m₁ ∧ 2 ∣ m₂`, and the `PSU(N)` (`N ≥ 2`) bundle lifts to `SU(N)` iff
   `N ∣ m₁ ∧ N ∣ m₂`.
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real MeasureTheory Filter Set SymmetryPhysics.CompactLie.Spin
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-! ### 1. Explicit 2-Chart Stereographic Atlas on `S²` and 4-Chart Atlas on `S² × S²` -/

/-- Stereographic parametrizations of `S² ⊂ ℝ³`: chart `0` covers `S² \ {(0, 0, -1)}` and
chart `1` covers `S² \ {(0, 0, 1)}`. -/
def stereogS2 (a : Fin 2) (x y : ℝ) : Fin 3 → ℝ :=
  if a = 0 then
    ![2 * x / (1 + x ^ 2 + y ^ 2), 2 * y / (1 + x ^ 2 + y ^ 2),
      (1 - x ^ 2 - y ^ 2) / (1 + x ^ 2 + y ^ 2)]
  else
    ![2 * x / (1 + x ^ 2 + y ^ 2), -2 * y / (1 + x ^ 2 + y ^ 2),
      (x ^ 2 + y ^ 2 - 1) / (1 + x ^ 2 + y ^ 2)]

/-- Holomorphic orientation-preserving chart transition `z ↦ 1 / z` on `ℝ² \ {0}`. -/
def s2ChartTransition (x y : ℝ) : ℝ × ℝ :=
  (x / (x ^ 2 + y ^ 2), -y / (x ^ 2 + y ^ 2))

/-- Exact `2 × 2` Jacobian matrix of `s2ChartTransition` on `ℝ² \ {0}`. -/
def s2ChartTransitionJac (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2, -(2 * x * y) / (x ^ 2 + y ^ 2) ^ 2;
     (2 * x * y) / (x ^ 2 + y ^ 2) ^ 2,      (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2]

/-- The 2-chart stereographic atlas maps into `S²`, covers all of `S²`, satisfies exact overlap
compatibility, involution, and has positive Jacobian determinant `1 / (x² + y²)² > 0`. -/
theorem s2_stereographic_atlas_properties :
    (∀ (a : Fin 2) (x y : ℝ),
      stereogS2 a x y 0 ^ 2 + stereogS2 a x y 1 ^ 2 + stereogS2 a x y 2 ^ 2 = 1) ∧
    (∀ p : Fin 3 → ℝ, p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 →
      ∃ (a : Fin 2) (x y : ℝ), stereogS2 a x y = p) ∧
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      stereogS2 1 (s2ChartTransition x y).1 (s2ChartTransition x y).2 = stereogS2 0 x y) ∧
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      s2ChartTransition (s2ChartTransition x y).1 (s2ChartTransition x y).2 = (x, y)) ∧
    (∀ x y : ℝ, (x, y) ≠ (0, 0) →
      (s2ChartTransitionJac x y).det = 1 / (x ^ 2 + y ^ 2) ^ 2 ∧
      0 < (s2ChartTransitionJac x y).det) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a x y
    have hD : 0 < 1 + x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
    fin_cases a <;> (simp only [stereogS2, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp [hD.ne']; ring)
  · intro p hp
    by_cases h : p 2 = -1
    · refine ⟨1, 0, 0, ?_⟩
      have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      ext i; fin_cases i <;> simp [stereogS2, h, h0, h1]
    · have hden : 1 + p 2 ≠ 0 := fun h0 => h (by linarith)
      refine ⟨0, p 0 / (1 + p 2), p 1 / (1 + p 2), ?_⟩
      have hsum : 1 + (p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2 = 2 / (1 + p 2) := by
        field_simp [hden]; nlinarith [hp]
      ext i; fin_cases i
      · change 2 * (p 0 / (1 + p 2)) / (1 + (p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2) = p 0
        rw [hsum]; field_simp [hden]
      · change 2 * (p 1 / (1 + p 2)) / (1 + (p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2) = p 1
        rw [hsum]; field_simp [hden]
      · change (1 - (p 0 / (1 + p 2)) ^ 2 - (p 1 / (1 + p 2)) ^ 2) /
            (1 + (p 0 / (1 + p 2)) ^ 2 + (p 1 / (1 + p 2)) ^ 2) = p 2
        rw [hsum]; field_simp [hden]; nlinarith [hp]
  · intro x y hne
    have hr : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne_zero hne
    have hD : 0 < 1 + x ^ 2 + y ^ 2 := by linarith
    have hu2 : (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2 = 1 / (x ^ 2 + y ^ 2) := by
      field_simp [hr.ne']
    have hden : 1 + (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2 =
        (1 + x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) := by
      rw [add_assoc, hu2]; field_simp [hr.ne']; ring
    ext i; fin_cases i
    · change 2 * (x / (x ^ 2 + y ^ 2)) /
          (1 + (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2) =
          2 * x / (1 + x ^ 2 + y ^ 2)
      rw [hden]; field_simp [hr.ne', hD.ne']
    · change -2 * (-y / (x ^ 2 + y ^ 2)) /
          (1 + (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2) =
          2 * y / (1 + x ^ 2 + y ^ 2)
      rw [hden]; field_simp [hr.ne', hD.ne']
    · change ((x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2 - 1) /
          (1 + (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2) =
          (1 - x ^ 2 - y ^ 2) / (1 + x ^ 2 + y ^ 2)
      rw [hden, hu2]; field_simp [hr.ne', hD.ne']; ring
  · intro x y hne
    have hr : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne_zero hne
    unfold s2ChartTransition
    have hu2 : (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2 = 1 / (x ^ 2 + y ^ 2) := by
      field_simp [hr.ne']
    ext <;> (dsimp only; rw [hu2]; field_simp [hr.ne'])
  · intro x y hne
    have hr : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne_zero hne
    have hdet : (s2ChartTransitionJac x y).det = 1 / (x ^ 2 + y ^ 2) ^ 2 := by
      unfold s2ChartTransitionJac
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hr.ne']; ring
    exact ⟨hdet, by rw [hdet]; positivity⟩

/-- 4-chart transition map `φ_{ba}` on `S² × S²` (`a, b : Fin 2 × Fin 2`). -/
def s2xs2ChartTransition (b a : Fin 2 × Fin 2) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![if b.1 = a.1 then x 0 else (s2ChartTransition (x 0) (x 1)).1,
    if b.1 = a.1 then x 1 else (s2ChartTransition (x 0) (x 1)).2,
    if b.2 = a.2 then x 2 else (s2ChartTransition (x 2) (x 3)).1,
    if b.2 = a.2 then x 3 else (s2ChartTransition (x 2) (x 3)).2]

/-- Overlap domain condition for chart transition `a → b` on `S² × S²`. -/
def s2xs2InOverlap (b a : Fin 2 × Fin 2) (x : Fin 4 → ℝ) : Prop :=
  (b.1 ≠ a.1 → (x 0, x 1) ≠ (0, 0)) ∧ (b.2 ≠ a.2 → (x 2, x 3) ≠ (0, 0))

/-- Exact `4 × 4` block-diagonal Jacobian matrix of `s2xs2ChartTransition b a`. -/
def s2xs2TransitionJac (b a : Fin 2 × Fin 2) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  mkBlockDiag (m := 2) (le_refl 4) 0 fun blk =>
    if blk.1 = 0 then
      if b.1 = a.1 then 1 else s2ChartTransitionJac (x 0) (x 1)
    else
      if b.2 = a.2 then 1 else s2ChartTransitionJac (x 2) (x 3)

/-- Exact triple-overlap cocycle identity `φ_{cb}(φ_{ba}(x)) = φ_{ca}(x)` on `S² × S²`. -/
theorem s2xs2ChartTransition_cocycle (c b a : Fin 2 × Fin 2) (x : Fin 4 → ℝ)
    (h1 : (x 0, x 1) ≠ (0, 0)) (h2 : (x 2, x 3) ≠ (0, 0)) :
    s2xs2ChartTransition c b (s2xs2ChartTransition b a x) = s2xs2ChartTransition c a x := by
  have hinv1 := s2_stereographic_atlas_properties.2.2.2.1 (x 0) (x 1) h1
  have hinv2 := s2_stereographic_atlas_properties.2.2.2.1 (x 2) (x 3) h2
  rcases c with ⟨c1, c2⟩; rcases b with ⟨b1, b2⟩; rcases a with ⟨a1, a2⟩
  fin_cases c1 <;> fin_cases c2 <;> fin_cases b1 <;> fin_cases b2 <;>
    fin_cases a1 <;> fin_cases a2 <;>
    (ext i; fin_cases i <;>
      simp [s2xs2ChartTransition, congrArg Prod.fst hinv1, congrArg Prod.snd hinv1,
        congrArg Prod.fst hinv2, congrArg Prod.snd hinv2])

/-! ### 2. Smooth Hopf Monopole 1-Form, Curvature, and Chart-Overlap Gauge Law -/

/-- First component `-y / (1 + x² + y²)` of the Dirac/Hopf monopole 1-form on `S²`. -/
def hopfAlpha0 (x y : ℝ) : ℝ := -y / (1 + x ^ 2 + y ^ 2)

/-- Second component `x / (1 + x² + y²)` of the Dirac/Hopf monopole 1-form on `S²`. -/
def hopfAlpha1 (x y : ℝ) : ℝ := x / (1 + x ^ 2 + y ^ 2)

/-- Exact 2D pullback of the Hopf monopole 1-form along `s2ChartTransition`:
`φ^* α = α - dθ`, where `dθ = (-y / r²) dx + (x / r²) dy`. -/
theorem hopfAlpha_pullback_eq {x y : ℝ} (hne : (x, y) ≠ (0, 0)) :
    let u := (s2ChartTransition x y).1
    let v := (s2ChartTransition x y).2
    let J := s2ChartTransitionJac x y
    (J 0 0 * hopfAlpha0 u v + J 1 0 * hopfAlpha1 u v =
      hopfAlpha0 x y - (-y / (x ^ 2 + y ^ 2))) ∧
    (J 0 1 * hopfAlpha0 u v + J 1 1 * hopfAlpha1 u v =
      hopfAlpha1 x y - (x / (x ^ 2 + y ^ 2))) := by
  have hr : 0 < x ^ 2 + y ^ 2 := sq_add_sq_pos_of_ne_zero hne
  have hD : 0 < 1 + x ^ 2 + y ^ 2 := by linarith
  have hden : 1 + (x / (x ^ 2 + y ^ 2)) ^ 2 + (-y / (x ^ 2 + y ^ 2)) ^ 2 =
      (1 + x ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) := by
    field_simp [hr.ne']; ring
  constructor <;>
    (dsimp only [s2ChartTransition, s2ChartTransitionJac, hopfAlpha0, hopfAlpha1]
     simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one]
     rw [hden]; field_simp [hr.ne', hD.ne']; ring)

/-- Scalar Hopf monopole connection 1-form on `S² × S²` with magnetic fluxes `(m₁, m₂) ∈ ℤ²`. -/
def s2xs2ScalarConn (m₁ m₂ : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  match ν with
  | 0 => (m₁ : ℝ) * hopfAlpha0 (x 0) (x 1)
  | 1 => (m₁ : ℝ) * hopfAlpha1 (x 0) (x 1)
  | 2 => (m₂ : ℝ) * hopfAlpha0 (x 2) (x 3)
  | 3 => (m₂ : ℝ) * hopfAlpha1 (x 2) (x 3)

lemma contDiff_two_s2xs2ScalarConn (m₁ m₂ : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (s2xs2ScalarConn m₁ m₂ ν) := by
  have hden01 : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => 1 + x 0 ^ 2 + x 1 ^ 2) :=
    (contDiff_const.add ((contDiff_apply ℝ ℝ 0).pow 2)).add ((contDiff_apply ℝ ℝ 1).pow 2)
  have hden23 : ContDiff ℝ 2 (fun x : Fin 4 → ℝ => 1 + x 2 ^ 2 + x 3 ^ 2) :=
    (contDiff_const.add ((contDiff_apply ℝ ℝ 2).pow 2)).add ((contDiff_apply ℝ ℝ 3).pow 2)
  have hne01 : ∀ x : Fin 4 → ℝ, 1 + x 0 ^ 2 + x 1 ^ 2 ≠ 0 := fun x =>
    (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)] : 0 < 1 + x 0 ^ 2 + x 1 ^ 2).ne'
  have hne23 : ∀ x : Fin 4 → ℝ, 1 + x 2 ^ 2 + x 3 ^ 2 ≠ 0 := fun x =>
    (by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)] : 0 < 1 + x 2 ^ 2 + x 3 ^ 2).ne'
  fin_cases ν
  · exact contDiff_const.mul ((contDiff_apply ℝ ℝ 1).neg.div hden01 hne01)
  · exact contDiff_const.mul ((contDiff_apply ℝ ℝ 0).div hden01 hne01)
  · exact contDiff_const.mul ((contDiff_apply ℝ ℝ 3).neg.div hden23 hne23)
  · exact contDiff_const.mul ((contDiff_apply ℝ ℝ 2).div hden23 hne23)

private lemma partialDeriv4_eq_deriv_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 4 → ℝ) → E} (hf : ContDiff ℝ 1 f) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv4 f μ x = deriv (fun t : ℝ => f (Function.update x μ (x μ + t))) 0 := by
  have hline : HasDerivAt (fun t : ℝ => Function.update x μ (x μ + t))
      (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ)) 0 := by
    have heq : (fun t : ℝ => Function.update x μ (x μ + t)) =
        fun t => x + t • Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ) := by
      funext t; ext ρ; by_cases h : ρ = μ
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    rw [heq]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (Function.update x μ (x μ + 0)) := by
    simpa using (hf.differentiable (by norm_num) x).hasFDerivAt
  exact (hfx.comp_hasDerivAt 0 hline).deriv.symm

/-- Exact scalar curvature 2-form `ω_{μν} = ∂_μ α_ν - ∂_ν α_μ` of `s2xs2ScalarConn m₁ m₂`. -/
def s2xs2ScalarCurv (m₁ m₂ : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  match μ, ν with
  | 0, 1 => 2 * (m₁ : ℝ) / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2
  | 1, 0 => -(2 * (m₁ : ℝ) / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2)
  | 2, 3 => 2 * (m₂ : ℝ) / (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2
  | 3, 2 => -(2 * (m₂ : ℝ) / (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2)
  | _, _ => 0

lemma s2xs2ScalarConn_curv (m₁ m₂ : ℤ) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv4 (s2xs2ScalarConn m₁ m₂ ν) μ x -
      partialDeriv4 (s2xs2ScalarConn m₁ m₂ μ) ν x =
    s2xs2ScalarCurv m₁ m₂ μ ν x := by
  have hD01 : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hD23 : 0 < 1 + x 2 ^ 2 + x 3 ^ 2 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hlin : ∀ a : ℝ, HasDerivAt (fun t : ℝ => a + t) 1 0 := fun a => by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a
  have hsq : ∀ a : ℝ, HasDerivAt (fun t : ℝ => (a + t) ^ 2) (2 * a) 0 := fun a => by
    have h := (hlin a).fun_pow 2; simpa [pow_one] using h
  have hd_self : ∀ a b : ℝ, 0 < 1 + a ^ 2 + b ^ 2 →
      HasDerivAt (fun t : ℝ => (a + t) / (1 + (a + t) ^ 2 + b ^ 2))
        ((1 - a ^ 2 + b ^ 2) / (1 + a ^ 2 + b ^ 2) ^ 2) 0 := fun a b hpos => by
    have hden : HasDerivAt (fun t : ℝ => 1 + (a + t) ^ 2 + b ^ 2) (2 * a) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hsq a)).fun_add
        (hasDerivAt_const (0 : ℝ) (b ^ 2))
    have hq := (hlin a).fun_div hden (by simpa using hpos.ne')
    refine hq.congr_deriv ?_; field_simp [hpos.ne']; ring
  have hpd : ∀ α β, partialDeriv4 (s2xs2ScalarConn m₁ m₂ β) α x =
      deriv (fun t : ℝ => s2xs2ScalarConn m₁ m₂ β (Function.update x α (x α + t))) 0 := fun α β =>
    partialDeriv4_eq_deriv_update ((contDiff_two_s2xs2ScalarConn m₁ m₂ β).of_le (by norm_num)) α x
  rw [hpd μ ν, hpd ν μ]
  have h01 : deriv (fun t : ℝ => s2xs2ScalarConn m₁ m₂ 1 (Function.update x 0 (x 0 + t))) 0 =
      (m₁ : ℝ) * ((1 - x 0 ^ 2 + x 1 ^ 2) / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2) := by
    have h : (fun t : ℝ => s2xs2ScalarConn m₁ m₂ 1 (Function.update x 0 (x 0 + t))) =
        fun t => (m₁ : ℝ) * ((x 0 + t) / (1 + (x 0 + t) ^ 2 + x 1 ^ 2)) := by
      funext t; simp [s2xs2ScalarConn, hopfAlpha1]
    rw [h]; exact ((hd_self (x 0) (x 1) hD01).const_mul (m₁ : ℝ)).deriv
  have h10 : deriv (fun t : ℝ => s2xs2ScalarConn m₁ m₂ 0 (Function.update x 1 (x 1 + t))) 0 =
      -(m₁ : ℝ) * ((1 - x 1 ^ 2 + x 0 ^ 2) / (1 + x 0 ^ 2 + x 1 ^ 2) ^ 2) := by
    have hD01' : 0 < 1 + x 1 ^ 2 + x 0 ^ 2 := by linarith
    have h : (fun t : ℝ => s2xs2ScalarConn m₁ m₂ 0 (Function.update x 1 (x 1 + t))) =
        fun t => -((m₁ : ℝ) * ((x 1 + t) / (1 + (x 1 + t) ^ 2 + x 0 ^ 2))) := by
      funext t; simp only [s2xs2ScalarConn, hopfAlpha0, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1)]
      rw [show 1 + x 0 ^ 2 + (x 1 + t) ^ 2 = 1 + (x 1 + t) ^ 2 + x 0 ^ 2 by ring]; ring
    rw [h]
    have hd := (((hd_self (x 1) (x 0) hD01').const_mul (m₁ : ℝ)).fun_neg).deriv
    rw [hd]; field_simp [hD01.ne', hD01'.ne']; ring
  have h23 : deriv (fun t : ℝ => s2xs2ScalarConn m₁ m₂ 3 (Function.update x 2 (x 2 + t))) 0 =
      (m₂ : ℝ) * ((1 - x 2 ^ 2 + x 3 ^ 2) / (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2) := by
    have h : (fun t : ℝ => s2xs2ScalarConn m₁ m₂ 3 (Function.update x 2 (x 2 + t))) =
        fun t => (m₂ : ℝ) * ((x 2 + t) / (1 + (x 2 + t) ^ 2 + x 3 ^ 2)) := by
      funext t; simp [s2xs2ScalarConn, hopfAlpha1]
    rw [h]; exact ((hd_self (x 2) (x 3) hD23).const_mul (m₂ : ℝ)).deriv
  have h32 : deriv (fun t : ℝ => s2xs2ScalarConn m₁ m₂ 2 (Function.update x 3 (x 3 + t))) 0 =
      -(m₂ : ℝ) * ((1 - x 3 ^ 2 + x 2 ^ 2) / (1 + x 2 ^ 2 + x 3 ^ 2) ^ 2) := by
    have hD23' : 0 < 1 + x 3 ^ 2 + x 2 ^ 2 := by linarith
    have h : (fun t : ℝ => s2xs2ScalarConn m₁ m₂ 2 (Function.update x 3 (x 3 + t))) =
        fun t => -((m₂ : ℝ) * ((x 3 + t) / (1 + (x 3 + t) ^ 2 + x 2 ^ 2))) := by
      funext t; simp only [s2xs2ScalarConn, hopfAlpha0, Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
      rw [show 1 + x 2 ^ 2 + (x 3 + t) ^ 2 = 1 + (x 3 + t) ^ 2 + x 2 ^ 2 by ring]; ring
    rw [h]
    have hd := (((hd_self (x 3) (x 2) hD23').const_mul (m₂ : ℝ)).fun_neg).deriv
    rw [hd]; field_simp [hD23.ne', hD23'.ne']; ring
  match μ, ν with
  | 0, 0 => simp [s2xs2ScalarCurv]
  | 0, 1 => rw [h01, h10]; simp only [s2xs2ScalarCurv]; field_simp [hD01.ne']; ring
  | 0, 2 => simp [s2xs2ScalarConn, hopfAlpha0, s2xs2ScalarCurv]
  | 0, 3 => simp [s2xs2ScalarConn, hopfAlpha0, hopfAlpha1, s2xs2ScalarCurv]
  | 1, 0 => rw [h10, h01]; simp only [s2xs2ScalarCurv]; field_simp [hD01.ne']; ring
  | 1, 1 => simp [s2xs2ScalarCurv]
  | 1, 2 => simp [s2xs2ScalarConn, hopfAlpha0, hopfAlpha1, s2xs2ScalarCurv]
  | 1, 3 => simp [s2xs2ScalarConn, hopfAlpha1, s2xs2ScalarCurv]
  | 2, 0 => simp [s2xs2ScalarConn, hopfAlpha0, s2xs2ScalarCurv]
  | 2, 1 => simp [s2xs2ScalarConn, hopfAlpha0, hopfAlpha1, s2xs2ScalarCurv]
  | 2, 2 => simp [s2xs2ScalarCurv]
  | 2, 3 => rw [h23, h32]; simp only [s2xs2ScalarCurv]; field_simp [hD23.ne']; ring
  | 3, 0 => simp [s2xs2ScalarConn, hopfAlpha0, hopfAlpha1, s2xs2ScalarCurv]
  | 3, 1 => simp [s2xs2ScalarConn, hopfAlpha1, s2xs2ScalarCurv]
  | 3, 2 => rw [h32, h23]; simp only [s2xs2ScalarCurv]; field_simp [hD23.ne']; ring
  | 3, 3 => simp [s2xs2ScalarCurv]

/-! ### 3. Smooth `SO(M)` and `PSU(N)` Connections, Transition Compatibility, & Non-Lifting -/

/-- Abelian maximal-torus Hopf monopole `𝔰𝔬(M)` connection (`2 ≤ M`) on `S² × S²`. -/
def soS2xS2Conn {M : ℕ} (hM : 2 * 1 ≤ M) (m₁ m₂ : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  s2xs2ScalarConn m₁ m₂ ν x • soBlockGen hM 0

/-- Abelian Hopf monopole `𝔰𝔬(3)` connection on `S² × S²`. -/
def so3S2xS2Conn (m₁ m₂ : ℤ) : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
  soS2xS2Conn (by omega : 2 * 1 ≤ 3) m₁ m₂

/-- Abelian maximal-torus Hopf monopole skew-Hermitian `𝔰𝔲(N)` connection on `S² × S²`. -/
def psunS2xS2Conn (N : ℕ) (m₁ m₂ : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (((s2xs2ScalarConn m₁ m₂ ν x : ℂ) * I) / (N : ℂ)) • fundCocharacter N

lemma contDiff_two_soS2xS2Conn {M : ℕ} (hM : 2 * 1 ≤ M) (m₁ m₂ : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (soS2xS2Conn hM m₁ m₂ ν) :=
  (contDiff_two_s2xs2ScalarConn m₁ m₂ ν).smul contDiff_const

lemma contDiff_two_psunS2xS2Conn (N : ℕ) (m₁ m₂ : ℤ) (ν : Fin 4) :
    ContDiff ℝ 2 (psunS2xS2Conn N m₁ m₂ ν) :=
  (((Complex.ofRealCLM.contDiff.comp (contDiff_two_s2xs2ScalarConn m₁ m₂ ν)).mul
    contDiff_const).div_const _).smul contDiff_const

lemma soS2xS2Conn_skew {M : ℕ} (hM : 2 * 1 ≤ M) (m₁ m₂ : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    (soS2xS2Conn hM m₁ m₂ ν x)ᵀ = -soS2xS2Conn hM m₁ m₂ ν x := by
  unfold soS2xS2Conn; rw [Matrix.transpose_smul, soBlockGen_transpose, smul_neg]

lemma psunS2xS2Conn_mem_su {N : ℕ} (hN : 1 ≤ N) (m₁ m₂ : ℤ) (ν : Fin 4) (x : Fin 4 → ℝ) :
    (psunS2xS2Conn N m₁ m₂ ν x)ᴴ = -psunS2xS2Conn N m₁ m₂ ν x ∧
    Matrix.trace (psunS2xS2Conn N m₁ m₂ ν x) = 0 := by
  have hH : (fundCocharacter N)ᴴ = fundCocharacter N := by
    unfold fundCocharacter; rw [Matrix.diagonal_conjTranspose]
    congr 1; funext i; simp
  unfold psunS2xS2Conn
  constructor
  · rw [Matrix.conjTranspose_smul, hH, ← neg_smul]
    congr 1; simp [div_eq_mul_inv]
  · rw [Matrix.trace_smul, fundCocharacter_trace hN, smul_zero]

/-- Exact pullback of `s2xs2ScalarConn` along `s2xs2ChartTransition b a`. -/
theorem s2xs2ScalarConn_overlap_compat (m₁ m₂ : ℤ) (b a : Fin 2 × Fin 2) (ν : Fin 4)
    (x : Fin 4 → ℝ) (hov : s2xs2InOverlap b a x) :
    (∑ μ : Fin 4, s2xs2TransitionJac b a x μ ν *
        s2xs2ScalarConn m₁ m₂ μ (s2xs2ChartTransition b a x)) =
      s2xs2ScalarConn m₁ m₂ ν x -
        match ν with
        | 0 => if b.1 = a.1 then 0 else -((m₁ : ℝ) * x 1 / (x 0 ^ 2 + x 1 ^ 2))
        | 1 => if b.1 = a.1 then 0 else (m₁ : ℝ) * x 0 / (x 0 ^ 2 + x 1 ^ 2)
        | 2 => if b.2 = a.2 then 0 else -((m₂ : ℝ) * x 3 / (x 2 ^ 2 + x 3 ^ 2))
        | 3 => if b.2 = a.2 then 0 else (m₂ : ℝ) * x 2 / (x 2 ^ 2 + x 3 ^ 2) := by
  have hJ : ∀ μ : Fin 4, s2xs2TransitionJac b a x μ ν =
      if μ.1 / 2 = ν.1 / 2 then
        (if μ.1 / 2 = 0 then (if b.1 = a.1 then (1 : Matrix (Fin 2) (Fin 2) ℝ)
            else s2ChartTransitionJac (x 0) (x 1))
          else (if b.2 = a.2 then 1 else s2ChartTransitionJac (x 2) (x 3)))
          ⟨μ.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨ν.1 % 2, Nat.mod_lt _ (by omega)⟩
      else 0 := fun μ => by
    unfold s2xs2TransitionJac mkBlockDiag
    rw [dif_pos (show μ.1 / 2 < 2 by omega)]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  rw [Fin.sum_univ_four]
  match ν with
  | 0 =>
    by_cases h1 : b.1 = a.1
    · simp [h1, s2xs2ChartTransition, s2xs2ScalarConn, s2xs2TransitionJac, mkBlockDiag]
    · have hpb := (hopfAlpha_pullback_eq (hov.1 h1)).1
      have h00 : s2xs2TransitionJac b a x 0 0 = s2ChartTransitionJac (x 0) (x 1) 0 0 := by
        simp [hJ, h1]
      have h10 : s2xs2TransitionJac b a x 1 0 = s2ChartTransitionJac (x 0) (x 1) 1 0 := by
        simp [hJ, h1]
      have h20 : s2xs2TransitionJac b a x 2 0 = 0 := by simp [hJ]
      have h30 : s2xs2TransitionJac b a x 3 0 = 0 := by simp [hJ]
      rw [h00, h10, h20, h30]
      simp only [zero_mul, add_zero, s2xs2ScalarConn, s2xs2ChartTransition, h1, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (m₁ : ℝ) * hpb
  | 1 =>
    by_cases h1 : b.1 = a.1
    · simp [h1, s2xs2ChartTransition, s2xs2ScalarConn, s2xs2TransitionJac, mkBlockDiag]
    · have hpb := (hopfAlpha_pullback_eq (hov.1 h1)).2
      have h01 : s2xs2TransitionJac b a x 0 1 = s2ChartTransitionJac (x 0) (x 1) 0 1 := by
        simp [hJ, h1]
      have h11 : s2xs2TransitionJac b a x 1 1 = s2ChartTransitionJac (x 0) (x 1) 1 1 := by
        simp [hJ, h1]
      have h21 : s2xs2TransitionJac b a x 2 1 = 0 := by simp [hJ]
      have h31 : s2xs2TransitionJac b a x 3 1 = 0 := by simp [hJ]
      rw [h01, h11, h21, h31]
      simp only [zero_mul, add_zero, s2xs2ScalarConn, s2xs2ChartTransition, h1, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (m₁ : ℝ) * hpb
  | 2 =>
    by_cases h2 : b.2 = a.2
    · simp [h2, s2xs2ChartTransition, s2xs2ScalarConn, s2xs2TransitionJac, mkBlockDiag]
    · have hpb := (hopfAlpha_pullback_eq (hov.2 h2)).1
      have h02 : s2xs2TransitionJac b a x 0 2 = 0 := by simp [hJ]
      have h12 : s2xs2TransitionJac b a x 1 2 = 0 := by simp [hJ]
      have h22 : s2xs2TransitionJac b a x 2 2 = s2ChartTransitionJac (x 2) (x 3) 0 0 := by
        simp [hJ, h2]
      have h32 : s2xs2TransitionJac b a x 3 2 = s2ChartTransitionJac (x 2) (x 3) 1 0 := by
        simp [hJ, h2]
      rw [h02, h12, h22, h32]
      simp only [zero_mul, zero_add, s2xs2ScalarConn, s2xs2ChartTransition, h2, ↓reduceIte,
        Matrix.cons_val]
      linear_combination (m₂ : ℝ) * hpb
  | 3 =>
    by_cases h2 : b.2 = a.2
    · simp [h2, s2xs2ChartTransition, s2xs2ScalarConn, s2xs2TransitionJac, mkBlockDiag]
    · have hpb := (hopfAlpha_pullback_eq (hov.2 h2)).2
      have h03 : s2xs2TransitionJac b a x 0 3 = 0 := by simp [hJ]
      have h13 : s2xs2TransitionJac b a x 1 3 = 0 := by simp [hJ]
      have h23 : s2xs2TransitionJac b a x 2 3 = s2ChartTransitionJac (x 2) (x 3) 0 1 := by
        simp [hJ, h2]
      have h33 : s2xs2TransitionJac b a x 3 3 = s2ChartTransitionJac (x 2) (x 3) 1 1 := by
        simp [hJ, h2]
      rw [h03, h13, h23, h33]
      simp only [zero_mul, zero_add, s2xs2ScalarConn, s2xs2ChartTransition, h2, ↓reduceIte,
        Matrix.cons_val]
      linear_combination (m₂ : ℝ) * hpb

/-- Exact `SO(M)` and `PU(N)` chart-overlap gauge-transformation compatibility on `S² × S²`. -/
theorem s2xs2_gauge_transition_compat {M N : ℕ} (hM : 2 * 1 ≤ M) (_hN : 1 ≤ N)
    (m₁ m₂ : ℤ) (b a : Fin 2 × Fin 2) (ν : Fin 4) (x : Fin 4 → ℝ)
    (hov : s2xs2InOverlap b a x) :
    let dθ : ℝ := match ν with
      | 0 => if b.1 = a.1 then 0 else -((m₁ : ℝ) * x 1 / (x 0 ^ 2 + x 1 ^ 2))
      | 1 => if b.1 = a.1 then 0 else (m₁ : ℝ) * x 0 / (x 0 ^ 2 + x 1 ^ 2)
      | 2 => if b.2 = a.2 then 0 else -((m₂ : ℝ) * x 3 / (x 2 ^ 2 + x 3 ^ 2))
      | 3 => if b.2 = a.2 then 0 else (m₂ : ℝ) * x 2 / (x 2 ^ 2 + x 3 ^ 2)
    (∑ μ : Fin 4, s2xs2TransitionJac b a x μ ν •
        soS2xS2Conn hM m₁ m₂ μ (s2xs2ChartTransition b a x)) =
      soS2xS2Conn hM m₁ m₂ ν x - dθ • soBlockGen hM 0 ∧
    (∑ μ : Fin 4, (s2xs2TransitionJac b a x μ ν : ℂ) •
        psunS2xS2Conn N m₁ m₂ μ (s2xs2ChartTransition b a x)) =
      psunS2xS2Conn N m₁ m₂ ν x - (((dθ : ℂ) * I) / (N : ℂ)) • fundCocharacter N := by
  intro dθ
  have hsc := s2xs2ScalarConn_overlap_compat m₁ m₂ b a ν x hov
  constructor
  · unfold soS2xS2Conn; simp_rw [smul_smul, ← Finset.sum_smul, hsc, sub_smul]; rfl
  · unfold psunS2xS2Conn
    simp_rw [smul_smul, ← Finset.sum_smul]
    rw [← sub_smul]; congr 1
    have hsum : (∑ μ : Fin 4, (s2xs2TransitionJac b a x μ ν : ℂ) *
        ((s2xs2ScalarConn m₁ m₂ μ (s2xs2ChartTransition b a x) : ℂ) * I / (N : ℂ))) =
        ((∑ μ : Fin 4, s2xs2TransitionJac b a x μ ν *
          s2xs2ScalarConn m₁ m₂ μ (s2xs2ChartTransition b a x) : ℝ) : ℂ) * I / (N : ℂ) := by
      push_cast; rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum, hsc]; push_cast; ring

/-- **Genuine Non-Lifting Theorem on `S² × S²`:**
- `SO(M)` (`M ≥ 3`) lifts to `CompactSpin M` on both `S²` factors **iff `2 ∣ m₁ ∧ 2 ∣ m₂`**.
- `PSU(N)` (`N ≥ 2`) lifts to `SU(N)` on both `S²` factors **iff `N ∣ m₁ ∧ N ∣ m₂`**. -/
theorem s2xs2_nonlifting_obstruction {M N : ℕ} (hM : 3 ≤ M) (hN : 2 ≤ N) (m₁ m₂ : ℤ) :
    ((∃ s₁ s₂ : ℝ × ℝ → CompactSpin M,
      (∀ φ : Cl M →ₗ[ℝ] ℝ, ContinuousOn (fun z => φ (s₁ z).1.val) {z | z ≠ 0}) ∧
      (∀ φ : Cl M →ₗ[ℝ] ℝ, ContinuousOn (fun z => φ (s₂ z).1.val) {z | z ≠ 0}) ∧
      (∀ z, z ≠ 0 → (spinCoverHom M (s₁ z)).1.1 =
        soSphereTransition (by omega : 2 * 1 ≤ M) m₁ z.1 z.2) ∧
      (∀ z, z ≠ 0 → (spinCoverHom M (s₂ z)).1.1 =
        soSphereTransition (by omega : 2 * 1 ≤ M) m₂ z.1 z.2)) ↔
      (2 : ℤ) ∣ m₁ ∧ (2 : ℤ) ∣ m₂) ∧
    ((∃ g₁ g₂ : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ,
      ContinuousOn g₁ {z | z ≠ 0} ∧ ContinuousOn g₂ {z | z ≠ 0} ∧
      (∀ z, z ≠ 0 → g₁ z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
      (∀ z, z ≠ 0 → g₂ z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
      (∀ z, z ≠ 0 → ∀ X, g₁ z * X * (g₁ z)ᴴ =
        puSphereTransition N m₁ z.1 z.2 * X * (puSphereTransition N m₁ z.1 z.2)ᴴ) ∧
      (∀ z, z ≠ 0 → ∀ X, g₂ z * X * (g₂ z)ᴴ =
        puSphereTransition N m₂ z.1 z.2 * X * (puSphereTransition N m₂ z.1 z.2)ᴴ)) ↔
      (N : ℤ) ∣ m₁ ∧ (N : ℤ) ∣ m₂) := by
  constructor
  · rw [← soSphereTransition_lifts_to_Spin_iff hM m₁, ← soSphereTransition_lifts_to_Spin_iff hM m₂]
    exact ⟨fun ⟨s₁, s₂, h1, h2, h3, h4⟩ => ⟨⟨s₁, h1, h3⟩, ⟨s₂, h2, h4⟩⟩,
      fun ⟨⟨s₁, h1, h3⟩, ⟨s₂, h2, h4⟩⟩ => ⟨s₁, s₂, h1, h2, h3, h4⟩⟩
  · rw [← puSphereTransition_lifts_to_SU_iff hN m₁, ← puSphereTransition_lifts_to_SU_iff hN m₂]
    exact ⟨fun ⟨g₁, g₂, h1, h2, h3, h4, h5, h6⟩ => ⟨⟨g₁, h1, h3, h5⟩, ⟨g₂, h2, h4, h6⟩⟩,
      fun ⟨⟨g₁, h1, h3, h5⟩, ⟨g₂, h2, h4, h6⟩⟩ => ⟨g₁, g₂, h1, h2, h3, h4, h5, h6⟩⟩

/-- Directional derivative of a scalar-valued function times a constant matrix. -/
lemma partialDeriv4_smul_mat {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {f : (Fin 4 → ℝ) → 𝕜} {M : Matrix (Fin N) (Fin N) 𝕜} {x : Fin 4 → ℝ}
    (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    partialDeriv4 (fun y => f y • M) μ x = partialDeriv4 f μ x • M := by
  let L : 𝕜 →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun c => c • M
        map_add' := fun a b => add_smul a b M
        map_smul' := fun r a => smul_assoc r a M }
  have h : HasFDerivAt (fun y => f y • M) (L.comp (fderiv ℝ f x)) x :=
    L.hasFDerivAt.comp x hf.hasFDerivAt
  have hf_eq : fderiv ℝ (fun y => f y • M) x = L.comp (fderiv ℝ f x) := h.fderiv
  unfold partialDeriv4
  exact congrArg (fun T => T (Pi.single μ 1)) hf_eq

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
