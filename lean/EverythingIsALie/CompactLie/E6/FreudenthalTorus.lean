/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.FreudenthalBase
import EverythingIsALie.CompactLie.F4.JordanGroup
import EverythingIsALie.CompactLie.E6.TorusOrthogonality

/-!
# Concrete `CompactE6` Center Generator, Outer Automorphism, and Rank-6 Maximal Torus

Builds on `CompactE6FreudenthalBase` to construct:
1. Concrete order-3 central generator `e6CenterGen = ω • I₂₇` (`det = 1`) and proof that
   `e6ChargeConj` inverts `e6CenterGen` and is therefore a genuine outer automorphism of `CompactE6`.
2. Commuting 2D diagonal phase torus `e6PhaseTorus` and rank-6 maximal torus
   `e6Torus : ℝ → ℝ → (Fin 4 → ℝ) → CompactE6` (`det = 1`) hitting the full `ℤ₃` center and
   matching `CompactE6.e6Char27` and `CompactE6.e6Char27Bar` identically via an explicit linear
   angle bijection `e6TorusToAngle` / `e6AngleToTorus`.
-/

namespace EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
noncomputable section

/-! ### 1. Cube Root of Unity `ω`, Central Generator `e6CenterGen`, and Outer Automorphism -/

def phaseC (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
lemma phaseC_zero : phaseC 0 = 1 := by simp [phaseC]
lemma phaseC_add (a b : ℝ) : phaseC (a + b) = phaseC a * phaseC b := by simp only [phaseC, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma phaseC_neg (a : ℝ) : phaseC (-a) = star (phaseC a) := by
  simp only [phaseC, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  congr 1; ring
lemma phaseC_mul_star (a : ℝ) : phaseC a * star (phaseC a) = 1 := by rw [← phaseC_neg, ← phaseC_add, add_neg_cancel, phaseC_zero]
lemma phaseC_add_neg (a : ℝ) : phaseC a + phaseC (-a) = 2 * (Real.cos a : ℂ) := by
  apply Complex.ext
  · simp only [phaseC, Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]; ring
  · simp only [phaseC, Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]; ring
lemma phaseC_two_pi_mul (k : ℤ) : phaseC (2 * Real.pi * k) = 1 := by
  simp only [phaseC]; rw [show ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

def omega3 : ℂ := phaseC (2 * Real.pi / 3)
lemma omega3_pow_three : omega3 ^ 3 = 1 := by
  simp only [omega3, phaseC, ← Complex.exp_nat_mul]
  rw [show ((3 : ℕ) : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
lemma omega3_mul_star : omega3 * star omega3 = 1 := phaseC_mul_star _
lemma omega3_star : star omega3 = omega3 ^ 2 := by
  have hne : omega3 ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (by rw [omega3_mul_star, show omega3 * omega3 ^ 2 = omega3 ^ 3 by ring, omega3_pow_three])
lemma omega3_im : omega3.im = Real.sqrt 3 / 2 := by
  simp only [omega3, phaseC, Complex.exp_ofReal_mul_I_im]
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
lemma omega3_ne_one : omega3 ≠ 1 := fun h => by
  have hi := congrArg Complex.im h; rw [omega3_im, Complex.one_im] at hi
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  linarith
lemma omega3_sq_ne_one : omega3 ^ 2 ≠ 1 := fun h => omega3_ne_one <| by
  have hst := congrArg star h; rw [← omega3_star, star_star, star_one] at hst; exact hst
lemma omega3_ne_sq : omega3 ≠ omega3 ^ 2 := fun h => omega3_ne_one <|
  (mul_left_cancel₀ (show omega3 ≠ 0 from Complex.exp_ne_zero _) (show omega3 * 1 = omega3 * omega3 by rw [mul_one, ← sq]; exact h)).symm
lemma eq_one_or_omega3_or_sq {c : ℂ} (hc : c ^ 3 = 1) : c = 1 ∨ c = omega3 ∨ c = omega3 ^ 2 := by
  have hsum : 1 + omega3 + omega3 ^ 2 = 0 :=
    (mul_eq_zero.mp (by linear_combination omega3_pow_three : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0)).resolve_left (sub_ne_zero.mpr omega3_ne_one)
  have hfac : (c - 1) * (c - omega3) * (c - omega3 ^ 2) = 0 := by
    calc (c - 1) * (c - omega3) * (c - omega3 ^ 2)
        = (c ^ 3 - 1) - (1 + omega3 + omega3 ^ 2) * c ^ 2 + (1 + omega3 + omega3 ^ 2) * omega3 * c - (omega3 ^ 3 - 1) := by ring
      _ = 0 := by rw [hc, hsum, omega3_pow_three]; ring
  rcases mul_eq_zero.mp hfac with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/-- Order-3 central generator `e6CenterGen = ω • I₂₇ ∈ Z(CompactE6)` (`det = 1`). -/
def e6CenterGen : CompactE6 :=
  ⟨⟨omega3 • (1 : Mat27C), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, omega3_mul_star, one_smul]⟩,
   fun X => by rw [Matrix.smul_mulVec, Matrix.one_mulVec, albertDetC_smul, omega3_pow_three, one_mul]⟩

theorem e6CenterGen_mem_center : e6CenterGen ∈ Subgroup.center CompactE6 :=
  Subgroup.mem_center_iff.mpr fun g => Subtype.ext <| Subtype.ext <| by
    change g.1.1 * (omega3 • (1 : Mat27C)) = (omega3 • (1 : Mat27C)) * g.1.1; simp
theorem e6CenterGen_pow_val (n : ℕ) : (e6CenterGen ^ n).1.1 = (omega3 ^ n) • (1 : Mat27C) := by
  induction n with
  | zero => simp
  | succ k ih =>
    change (e6CenterGen ^ k).1.1 * e6CenterGen.1.1 = _
    rw [ih]; change (omega3 ^ k • (1 : Mat27C)) * (omega3 • (1 : Mat27C)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, pow_succ]
theorem e6CenterGen_pow_three : e6CenterGen ^ 3 = 1 := Subtype.ext <| Subtype.ext <| by rw [e6CenterGen_pow_val, omega3_pow_three, one_smul]; rfl
theorem e6CenterGen_ne_one : e6CenterGen ≠ 1 := fun h => omega3_ne_one <| by
  simpa [e6CenterGen] using congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) h) 0) 0
theorem e6CenterGen_sq_ne_one : e6CenterGen ^ 2 ≠ 1 := fun h => omega3_sq_ne_one <| by
  have h0 := congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) h) 0) 0; rw [e6CenterGen_pow_val] at h0; simpa using h0
theorem e6CenterGen_det : e6CenterGen.1.1.det = 1 := by
  change (omega3 • (1 : Mat27C)).det = 1
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, show (27 : ℕ) = 3 * 9 by rfl, pow_mul, omega3_pow_three, one_pow]
theorem e6ChargeConj_centerGen : e6ChargeConj e6CenterGen = e6CenterGen ^ 2 := Subtype.ext <| Subtype.ext <| by
  rw [e6CenterGen_pow_val]; ext i j
  change star ((omega3 • (1 : Mat27C)) i j) = ((omega3 ^ 2) • (1 : Mat27C)) i j
  by_cases h : i = j <;> simp [h, omega3_star]
theorem e6ChargeConj_is_outer (h : CompactE6) : e6ChargeConj ≠ MulAut.conj h := fun heq => by
  have h1 := congrArg (fun φ : CompactE6 ≃* CompactE6 => φ e6CenterGen) heq
  rw [e6ChargeConj_centerGen, MulAut.conj_apply, Subgroup.mem_center_iff.mp e6CenterGen_mem_center h, mul_inv_cancel_right] at h1
  have h0 := congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) h1) 0) 0
  rw [e6CenterGen_pow_val] at h0; exact omega3_ne_sq (by simpa [e6CenterGen] using h0.symm)

/-! ### 2. 2D Phase Torus `e6PhaseTorus`, Rank-6 Torus `e6Torus`, `det = 1`, and Exact `e6Char27` Match -/

lemma blockAlbertMat_map_ofReal (D : Matrix (Fin 3) (Fin 3) ℝ) (M₁ M₂ M₃ : Mat8R) :
    (blockAlbertMat D M₁ M₂ M₃).map Complex.ofReal =
      blockAlbertMatC (D.map Complex.ofReal) (M₁.map Complex.ofReal) (M₂.map Complex.ofReal) (M₃.map Complex.ofReal) := by
  ext i j; simp only [Matrix.map_apply, blockAlbertMat, blockAlbertMatC, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases albertEquiv.symm i with a | (a | (a | a)) <;> rcases albertEquiv.symm j with b | (b | (b | b)) <;> simp

def e6PhaseMat (α₁ α₂ : ℝ) : Mat27C :=
  blockAlbertMatC (Matrix.diagonal ![phaseC (2 * α₁), phaseC (2 * α₂), phaseC (-2 * (α₁ + α₂))])
    (phaseC (-α₁) • 1) (phaseC (-α₂) • 1) (phaseC (α₁ + α₂) • 1)

private lemma e6PhaseMat_unit (α₁ α₂ : ℝ) : e6PhaseMat α₁ α₂ ∈ Matrix.unitaryGroup (Fin 27) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, e6PhaseMat, blockAlbertMatC_conjTranspose, blockAlbertMatC_mul]
  have hD : Matrix.diagonal ![phaseC (2 * α₁), phaseC (2 * α₂), phaseC (-2 * (α₁ + α₂))] *
      (Matrix.diagonal ![phaseC (2 * α₁), phaseC (2 * α₂), phaseC (-2 * (α₁ + α₂))])ᴴ = 1 := by
    have hpc (t : ℝ) : phaseC t * (starRingEnd ℂ) (phaseC t) = 1 := phaseC_mul_star t
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hpc]
  have hS (t : ℝ) : (phaseC t • (1 : Mat8C)) * (phaseC t • (1 : Mat8C))ᴴ = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, phaseC_mul_star, one_smul]
  rw [hD, hS, hS, hS, blockAlbertMatC_one]

def e6PhaseTorus (α₁ α₂ : ℝ) : CompactE6 :=
  ⟨⟨e6PhaseMat α₁ α₂, e6PhaseMat_unit α₁ α₂⟩, fun X => by
    rw [albertDetC_eq_blocks, albertDetC_eq_blocks]
    have hact := toAlbertC_blockAlbertMatC_mulVec (Matrix.diagonal ![phaseC (2 * α₁), phaseC (2 * α₂), phaseC (-2 * (α₁ + α₂))])
      (phaseC (-α₁) • 1) (phaseC (-α₂) • 1) (phaseC (α₁ + α₂) • 1) X
    have h0 : (toAlbertC (e6PhaseMat α₁ α₂ *ᵥ X)).1 0 = phaseC (2 * α₁) * (toAlbertC X).1 0 := by simpa [e6PhaseMat, Matrix.mulVec_diagonal] using congrFun (congrArg Prod.fst hact) 0
    have h1 : (toAlbertC (e6PhaseMat α₁ α₂ *ᵥ X)).1 1 = phaseC (2 * α₂) * (toAlbertC X).1 1 := by simpa [e6PhaseMat, Matrix.mulVec_diagonal] using congrFun (congrArg Prod.fst hact) 1
    have h2 : (toAlbertC (e6PhaseMat α₁ α₂ *ᵥ X)).1 2 = phaseC (-2 * (α₁ + α₂)) * (toAlbertC X).1 2 := by simpa [e6PhaseMat, Matrix.mulVec_diagonal] using congrFun (congrArg Prod.fst hact) 2
    have hx1 : (toAlbertC (e6PhaseMat α₁ α₂ *ᵥ X)).2.1 = phaseC (-α₁) • (toAlbertC X).2.1 := by simpa [e6PhaseMat, Matrix.smul_mulVec] using congrArg (fun p : AlbertC => p.2.1) hact
    have hx2 : (toAlbertC (e6PhaseMat α₁ α₂ *ᵥ X)).2.2.1 = phaseC (-α₂) • (toAlbertC X).2.2.1 := by simpa [e6PhaseMat, Matrix.smul_mulVec] using congrArg (fun p : AlbertC => p.2.2.1) hact
    have hx3 : (toAlbertC (e6PhaseMat α₁ α₂ *ᵥ X)).2.2.2 = phaseC (α₁ + α₂) • (toAlbertC X).2.2.2 := by simpa [e6PhaseMat, Matrix.smul_mulVec] using congrArg (fun p : AlbertC => p.2.2.2) hact
    rw [h0, h1, h2, hx1, hx2, hx3, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
      octMulC_smul_left, octMulC_smul_right, octConjC_smul, octConjC_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    have hsum0 {a b c : ℝ} (h : a + b + c = 0) : phaseC a * phaseC b * phaseC c = 1 := by rw [← phaseC_add, ← phaseC_add, h, phaseC_zero]
    linear_combination (toAlbertC X).1 0 * (toAlbertC X).1 1 * (toAlbertC X).1 2 * hsum0 (by ring : 2 * α₁ + 2 * α₂ + -2 * (α₁ + α₂) = 0) -
      ((1 : ℂ) / 2) * (toAlbertC X).1 0 * ((toAlbertC X).2.1 ⬝ᵥ (toAlbertC X).2.1) * hsum0 (by ring : 2 * α₁ + -α₁ + -α₁ = 0) -
      ((1 : ℂ) / 2) * (toAlbertC X).1 1 * ((toAlbertC X).2.2.1 ⬝ᵥ (toAlbertC X).2.2.1) * hsum0 (by ring : 2 * α₂ + -α₂ + -α₂ = 0) -
      ((1 : ℂ) / 2) * (toAlbertC X).1 2 * ((toAlbertC X).2.2.2 ⬝ᵥ (toAlbertC X).2.2.2) * hsum0 (by ring : -2 * (α₁ + α₂) + (α₁ + α₂) + (α₁ + α₂) = 0) +
      ((Real.sqrt 2 : ℂ) / 2) * ((toAlbertC X).2.1 ⬝ᵥ octConjC (octMulC (toAlbertC X).2.2.1 (toAlbertC X).2.2.2)) * hsum0 (by ring : -α₁ + -α₂ + (α₁ + α₂) = 0)⟩

lemma e6PhaseTorus_zero : e6PhaseTorus 0 0 = 1 := Subtype.ext <| Subtype.ext <| by
  change e6PhaseMat 0 0 = 1; unfold e6PhaseMat
  have hD : Matrix.diagonal ![phaseC (2 * 0), phaseC (2 * 0), phaseC (-2 * (0 + 0))] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [phaseC_zero]
  rw [hD]; simp only [neg_zero, add_zero, phaseC_zero, one_smul]; exact blockAlbertMatC_one

lemma e6PhaseTorus_add (α₁ α₂ β₁ β₂ : ℝ) : e6PhaseTorus (α₁ + β₁) (α₂ + β₂) = e6PhaseTorus α₁ α₂ * e6PhaseTorus β₁ β₂ :=
  Subtype.ext <| Subtype.ext <| by
    change e6PhaseMat (α₁ + β₁) (α₂ + β₂) = e6PhaseMat α₁ α₂ * e6PhaseMat β₁ β₂
    rw [e6PhaseMat, e6PhaseMat, e6PhaseMat, blockAlbertMatC_mul, Matrix.diagonal_mul_diagonal]
    congr 1
    · ext i j; by_cases h : i = j <;> [subst h; simp [h]]; fin_cases i <;> (simp [← phaseC_add]; congr 1; ring)
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, ← phaseC_add]; congr 2; ring
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, ← phaseC_add]; congr 2; ring
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, ← phaseC_add]; congr 2; ring

theorem e6PhaseTorus_det (α₁ α₂ : ℝ) : (e6PhaseTorus α₁ α₂).1.1.det = 1 := by
  change (e6PhaseMat α₁ α₂).det = 1
  rw [e6PhaseMat, blockAlbertMatC_det, Matrix.det_diagonal, Matrix.det_smul, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one]
  have hD : phaseC (2 * α₁) * phaseC (2 * α₂) * phaseC (-2 * (α₁ + α₂)) = 1 := by rw [← phaseC_add, ← phaseC_add, show 2 * α₁ + 2 * α₂ + -2 * (α₁ + α₂) = 0 by ring, phaseC_zero]
  have hO : phaseC (-α₁) * phaseC (-α₂) * phaseC (α₁ + α₂) = 1 := by rw [← phaseC_add, ← phaseC_add, show -α₁ + -α₂ + (α₁ + α₂) = 0 by ring, phaseC_zero]
  rw [hD, one_mul, show phaseC (-α₁) ^ 8 * phaseC (-α₂) ^ 8 * phaseC (α₁ + α₂) ^ 8 = (phaseC (-α₁) * phaseC (-α₂) * phaseC (α₁ + α₂)) ^ 8 by ring, hO, one_pow]

lemma f4Torus_e6Mat (θ : Fin 4 → ℝ) :
    (f4ToE6 (f4Torus θ)).1.1 = blockAlbertMatC 1 ((rot8Mat (f4Ang1 θ)).map Complex.ofReal)
      ((rot8Mat (f4Ang2 θ)).map Complex.ofReal) ((rot8Mat (f4Ang3 θ)).map Complex.ofReal) := by
  change (blockAlbertMat 1 (rot8Mat (f4Ang1 θ)) (rot8Mat (f4Ang2 θ)) (rot8Mat (f4Ang3 θ))).map Complex.ofReal = _
  rw [blockAlbertMat_map_ofReal]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem e6PhaseTorus_comm_f4Torus (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    e6PhaseTorus α₁ α₂ * f4ToE6 (f4Torus θ) = f4ToE6 (f4Torus θ) * e6PhaseTorus α₁ α₂ :=
  Subtype.ext <| Subtype.ext <| by
    change e6PhaseMat α₁ α₂ * (f4ToE6 (f4Torus θ)).1.1 = (f4ToE6 (f4Torus θ)).1.1 * e6PhaseMat α₁ α₂
    rw [e6PhaseMat, f4Torus_e6Mat, blockAlbertMatC_mul, blockAlbertMatC_mul]; simp

/-- Concrete rank-6 maximal torus `e6Torus : ℝ → ℝ → (Fin 4 → ℝ) → CompactE6` (`T² × T⁴_{F₄} ⊂ CompactE6`). -/
def e6Torus (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) : CompactE6 := e6PhaseTorus α₁ α₂ * f4ToE6 (f4Torus θ)

def e6TorusHom : Multiplicative (ℝ × ℝ × (Fin 4 → ℝ)) →* CompactE6 where
  toFun x := let p := Multiplicative.toAdd x; e6Torus p.1 p.2.1 p.2.2
  map_one' := by change e6PhaseTorus 0 0 * f4ToE6 (f4Torus 0) = 1; rw [e6PhaseTorus_zero, f4Torus_zero, map_one, mul_one]
  map_mul' x y := by
    let p := Multiplicative.toAdd x; let q := Multiplicative.toAdd y
    change e6PhaseTorus (p.1 + q.1) (p.2.1 + q.2.1) * f4ToE6 (f4Torus (p.2.2 + q.2.2)) =
      (e6PhaseTorus p.1 p.2.1 * f4ToE6 (f4Torus p.2.2)) * (e6PhaseTorus q.1 q.2.1 * f4ToE6 (f4Torus q.2.2))
    rw [e6PhaseTorus_add, f4Torus_add, map_mul, mul_assoc, ← mul_assoc (e6PhaseTorus q.1 q.2.1),
      e6PhaseTorus_comm_f4Torus q.1 q.2.1 p.2.2, mul_assoc, ← mul_assoc]

theorem e6Torus_hits_center :
    e6Torus (2 * Real.pi / 3) (2 * Real.pi / 3) 0 = e6CenterGen ^ 2 ∧
    e6Torus (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0 = e6CenterGen := by
  have h2 : phaseC (2 * (2 * Real.pi / 3)) = omega3 ^ 2 := by
    rw [show 2 * (2 * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi / 3 by ring, phaseC_add, ← sq]; rfl
  have hm : phaseC (-(2 * Real.pi / 3)) = omega3 ^ 2 := by rw [phaseC_neg]; exact omega3_star
  have hm4 : phaseC (-2 * (2 * Real.pi / 3 + 2 * Real.pi / 3)) = omega3 ^ 2 := by
    have h := phaseC_add (-2 * (2 * Real.pi / 3 + 2 * Real.pi / 3)) (2 * Real.pi * (2 : ℤ))
    rw [phaseC_two_pi_mul 2, mul_one] at h
    rw [← h, show -2 * (2 * Real.pi / 3 + 2 * Real.pi / 3) + 2 * Real.pi * (2 : ℤ) = 2 * (2 * Real.pi / 3) by push_cast; ring, h2]
  have hp2 : e6Torus (2 * Real.pi / 3) (2 * Real.pi / 3) 0 = e6CenterGen ^ 2 := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albertC_ext <| by
    change toAlbertC ((e6PhaseTorus (2 * Real.pi / 3) (2 * Real.pi / 3) * f4ToE6 (f4Torus 0)).1.1 *ᵥ Pi.single j 1) = _
    rw [f4Torus_zero, map_one, mul_one, e6CenterGen_pow_val, Matrix.smul_mulVec, Matrix.one_mulVec, toAlbertC_smul]
    change toAlbertC (e6PhaseMat (2 * Real.pi / 3) (2 * Real.pi / 3) *ᵥ Pi.single j 1) = _
    rw [e6PhaseMat, toAlbertC_blockAlbertMatC_mulVec, h2, hm, hm4, show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 2 * (2 * Real.pi / 3) by ring, h2]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp [Matrix.mulVec_diagonal]) (by simp [Matrix.smul_mulVec])
  refine ⟨hp2, ?_⟩
  have hinv : e6Torus (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0 * e6CenterGen ^ 2 = 1 := by
    rw [← hp2]; simp only [e6Torus, f4Torus_zero, map_one, mul_one, ← e6PhaseTorus_add, neg_add_cancel, e6PhaseTorus_zero]
  calc e6Torus (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0
      = e6Torus (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0 * e6CenterGen ^ 3 := by rw [e6CenterGen_pow_three, mul_one]
    _ = (e6Torus (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0 * e6CenterGen ^ 2) * e6CenterGen := by rw [pow_succ, mul_assoc]
    _ = e6CenterGen := by rw [hinv, one_mul]

private def e8Equiv : (Fin 2 ⊕ (Fin 2 ⊕ (Fin 2 ⊕ Fin 2))) ≃ Fin 8 where
  toFun
    | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr (Sum.inl i) => ⟨2 + i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl i)) => ⟨4 + i.1, by omega⟩ | Sum.inr (Sum.inr (Sum.inr i)) => ⟨6 + i.1, by omega⟩
  invFun := ![Sum.inl 0, Sum.inl 1, Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1),
    Sum.inr (Sum.inr (Sum.inl 0)), Sum.inr (Sum.inr (Sum.inl 1)), Sum.inr (Sum.inr (Sum.inr 0)), Sum.inr (Sum.inr (Sum.inr 1))]
  left_inv s := by rcases s with i | i | i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma rot8Mat_det (a : Fin 4 → ℝ) : (rot8Mat a).det = 1 := by
  let rotTwo (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := ![![Real.cos t, -Real.sin t], ![Real.sin t, Real.cos t]]
  have hrotTwo (t : ℝ) : (rotTwo t).det = 1 := by rw [Matrix.det_fin_two]; simp [rotTwo]; nlinarith [Real.sin_sq_add_cos_sq t]
  have hEq : rot8Mat a = Matrix.reindex e8Equiv e8Equiv
      (Matrix.fromBlocks (rotTwo (a 0)) 0 0 (Matrix.fromBlocks (rotTwo (a 1)) 0 0 (Matrix.fromBlocks (rotTwo (a 2)) 0 0 (rotTwo (a 3))))) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot8Mat, ofC4, toC4, rotTwo, e8Equiv, Matrix.fromBlocks, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hEq, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, hrotTwo, hrotTwo, hrotTwo, hrotTwo]; ring

theorem f4Torus_e6_det (θ : Fin 4 → ℝ) : (f4ToE6 (f4Torus θ)).1.1.det = 1 := by
  have hd (a : Fin 4 → ℝ) : ((rot8Mat a).map Complex.ofReal).det = 1 := by
    change (Complex.ofRealHom.mapMatrix (rot8Mat a)).det = 1
    rw [← RingHom.map_det Complex.ofRealHom, rot8Mat_det]; simp
  rw [f4Torus_e6Mat, blockAlbertMatC_det, Matrix.det_one, hd, hd, hd]; ring
theorem e6Torus_det (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) : (e6Torus α₁ α₂ θ).1.1.det = 1 := by
  change ((e6PhaseTorus α₁ α₂).1.1 * (f4ToE6 (f4Torus θ)).1.1).det = 1
  rw [Matrix.det_mul, e6PhaseTorus_det, f4Torus_e6_det, mul_one]

/-- Exact 27-term character of `e6Torus α₁ α₂ θ` on `J₃(𝕆)_ℂ`. -/
theorem e6Torus_trace_27 (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    (e6Torus α₁ α₂ θ).1.1.trace =
      phaseC (2 * α₁) + phaseC (2 * α₂) + phaseC (-2 * (α₁ + α₂)) +
      phaseC (-α₁) * ∑ k : Fin 4, (phaseC (f4Ang1 θ k) + phaseC (-f4Ang1 θ k)) +
      phaseC (-α₂) * ∑ k : Fin 4, (phaseC (f4Ang2 θ k) + phaseC (-f4Ang2 θ k)) +
      phaseC (α₁ + α₂) * ∑ k : Fin 4, (phaseC (f4Ang3 θ k) + phaseC (-f4Ang3 θ k)) := by
  change (e6PhaseMat α₁ α₂ * (f4ToE6 (f4Torus θ)).1.1).trace = _
  rw [e6PhaseMat, f4Torus_e6Mat, blockAlbertMatC_mul, blockAlbertMatC_trace, Matrix.mul_one, Matrix.trace_diagonal,
    Fin.sum_univ_three, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  have htr8 (a : Fin 4 → ℝ) : ((rot8Mat a).map Complex.ofReal).trace = ∑ k : Fin 4, (phaseC (a k) + phaseC (-a k)) := by
    have htrR : (rot8Mat a).trace = 2 * Real.cos (a 0) + 2 * Real.cos (a 1) + 2 * Real.cos (a 2) + 2 * Real.cos (a 3) := by
      simp [Matrix.trace, Matrix.diag_apply, rot8Mat, ofC4, toC4, Fin.sum_univ_succ, Complex.exp_ofReal_mul_I_re]; ring
    have hmc : ((rot8Mat a).map Complex.ofReal).trace = ((rot8Mat a).trace : ℂ) := by simp [Matrix.trace, Matrix.diag_apply]
    rw [hmc, htrR, Fin.sum_univ_four]; simp only [phaseC_add_neg]; push_cast; ring
  rw [htr8, htr8, htr8]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul]

/-- Explicit invertible linear bijection between `(α₁, α₂, θ)` and the 6 `CompactE6.e6Char27` angles `φ`. -/
def e6TorusToAngle (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![2 * α₁, θ 0 + α₁ - α₂, -θ 0 + θ 1 + θ 2 + θ 3 + 2 * α₁ - α₂,
    θ 2 + θ 3 + 2 * α₁ - 2 * α₂, θ 3 + α₁ - 2 * α₂, -2 * α₂]
def e6AngleToTorus (φ : Fin 6 → ℝ) : ℝ × ℝ × (Fin 4 → ℝ) :=
  (φ 0 / 2, -(φ 5 / 2), ![φ 1 - φ 0 / 2 - φ 5 / 2, φ 1 + φ 2 - φ 3 - φ 0 / 2, φ 3 - φ 4 - φ 0 / 2, φ 4 - φ 5 - φ 0 / 2])

theorem e6TorusToAngle_e6AngleToTorus (φ : Fin 6 → ℝ) : let p := e6AngleToTorus φ; e6TorusToAngle p.1 p.2.1 p.2.2 = φ := by
  ext i; fin_cases i <;> (simp [e6TorusToAngle, e6AngleToTorus]; ring)

private lemma torusChar_e6TorusToAngle (c : Fin 6 → ℤ) (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    torusChar 6 c (e6TorusToAngle α₁ α₂ θ) =
      phaseC (((e6ToU c 0 : ℝ) * (2 * θ 0 - θ 1 - θ 2 - θ 3) + (e6ToU c 1 : ℝ) * θ 1 +
        (e6ToU c 2 : ℝ) * θ 2 + (e6ToU c 3 : ℝ) * θ 3 - (e6ToU c 4 : ℝ) * (α₁ + 2 * α₂) + (e6ToU c 5 : ℝ) * α₁) / 2) := by
  simp only [torusChar, Fin.prod_univ_six, ← Complex.exp_add, phaseC]
  congr 1; simp only [e6TorusToAngle, e6ToU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

/-- **Exact Character Match (`27` and `27̄`):** the trace of `e6Torus α₁ α₂ θ` matches `CompactE6.e6Char27`
identically, and `e6ChargeConj` swaps it to `CompactE6.e6Char27Bar`. -/
theorem e6Torus_trace_eq_e6Char27 (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    (e6Torus α₁ α₂ θ).1.1.trace = e6Char27 (e6TorusToAngle α₁ α₂ θ) := by
  rw [e6Char27, e6Weights27, List.sum_toFinset _ e6Weights27List_nodup, List.map_congr_left fun c _ => torusChar_e6TorusToAngle c α₁ α₂ θ]
  have hUlist : e6Weights27List.map e6ToU =
      [![0, 0, 0, 0, 0, 4], ![2, 0, 0, 0, 0, -2], ![-2, 0, 0, 0, 0, -2], ![0, 2, 0, 0, 0, -2], ![0, -2, 0, 0, 0, -2],
       ![0, 0, 2, 0, 0, -2], ![0, 0, -2, 0, 0, -2], ![0, 0, 0, 2, 0, -2], ![0, 0, 0, -2, 0, -2], ![0, 0, 0, 0, 2, -2], ![0, 0, 0, 0, -2, -2],
       ![-1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, -1, 1], ![1, 1, 1, -1, 1, 1], ![-1, 1, 1, -1, -1, 1], ![1, 1, -1, 1, 1, 1], ![-1, 1, -1, 1, -1, 1],
       ![-1, 1, -1, -1, 1, 1], ![1, 1, -1, -1, -1, 1], ![1, -1, 1, 1, 1, 1], ![-1, -1, 1, 1, -1, 1], ![-1, -1, 1, -1, 1, 1], ![1, -1, 1, -1, -1, 1],
       ![-1, -1, -1, 1, 1, 1], ![1, -1, -1, 1, -1, 1], ![1, -1, -1, -1, 1, 1], ![-1, -1, -1, -1, -1, 1]] := by decide
  let f (u : Fin 6 → ℤ) : ℂ := phaseC (((u 0 : ℝ) * (2 * θ 0 - θ 1 - θ 2 - θ 3) + (u 1 : ℝ) * θ 1 +
    (u 2 : ℝ) * θ 2 + (u 3 : ℝ) * θ 3 - (u 4 : ℝ) * (α₁ + 2 * α₂) + (u 5 : ℝ) * α₁) / 2)
  change _ = (e6Weights27List.map (f ∘ e6ToU)).sum
  rw [← List.map_map, hUlist, e6Torus_trace_27, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [f4Ang1, f4Ang2, f4Ang3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_add, ← phaseC_add]
  simp only [f, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hp {a b : ℝ} (h : a = b) : phaseC a = phaseC b := congrArg phaseC h
  push_cast
  rw [
    hp (by ring : -α₁ + (2 * θ 0 - θ 1 - θ 2 - θ 3) = (2 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + 0 * θ 2 + 0 * θ 3 - 0 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -α₁ + -(2 * θ 0 - θ 1 - θ 2 - θ 3) = (-2 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + 0 * θ 2 + 0 * θ 3 - 0 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -α₁ + θ 1 = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 2 * θ 1 + 0 * θ 2 + 0 * θ 3 - 0 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -α₁ + -θ 1 = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -2 * θ 1 + 0 * θ 2 + 0 * θ 3 - 0 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -α₁ + θ 2 = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + 2 * θ 2 + 0 * θ 3 - 0 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -α₁ + -θ 2 = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + -2 * θ 2 + 0 * θ 3 - 0 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -α₁ + θ 3 = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + 0 * θ 2 + 2 * θ 3 - 0 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -α₁ + -θ 3 = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + 0 * θ 2 + -2 * θ 3 - 0 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : 2 * α₁ = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + 0 * θ 2 + 0 * θ 3 - 0 * (α₁ + 2 * α₂) + 4 * α₁) / 2),
    hp (by ring : 2 * α₂ = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + 0 * θ 2 + 0 * θ 3 - -2 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -2 * α₁ + -2 * α₂ = (0 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 0 * θ 1 + 0 * θ 2 + 0 * θ 3 - 2 * (α₁ + 2 * α₂) + -2 * α₁) / 2),
    hp (by ring : -α₂ + (-θ 0 + θ 1 + θ 2 + θ 3) = (-1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 1 * θ 1 + 1 * θ 2 + 1 * θ 3 - 1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : -α₂ + -(-θ 0 + θ 1 + θ 2 + θ 3) = (1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -1 * θ 1 + -1 * θ 2 + -1 * θ 3 - 1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : -α₂ + (θ 1 - θ 0) = (-1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 1 * θ 1 + -1 * θ 2 + -1 * θ 3 - 1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : -α₂ + -(θ 1 - θ 0) = (1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -1 * θ 1 + 1 * θ 2 + 1 * θ 3 - 1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : -α₂ + (θ 2 - θ 0) = (-1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -1 * θ 1 + 1 * θ 2 + -1 * θ 3 - 1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : -α₂ + -(θ 2 - θ 0) = (1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 1 * θ 1 + -1 * θ 2 + 1 * θ 3 - 1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : -α₂ + (θ 3 - θ 0) = (-1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -1 * θ 1 + -1 * θ 2 + 1 * θ 3 - 1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : -α₂ + -(θ 3 - θ 0) = (1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 1 * θ 1 + 1 * θ 2 + -1 * θ 3 - 1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : α₁ + α₂ + -θ 0 = (-1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -1 * θ 1 + -1 * θ 2 + -1 * θ 3 - -1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : α₁ + α₂ + - -θ 0 = (1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 1 * θ 1 + 1 * θ 2 + 1 * θ 3 - -1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : α₁ + α₂ + (θ 0 - θ 2 - θ 3) = (1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 1 * θ 1 + -1 * θ 2 + -1 * θ 3 - -1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : α₁ + α₂ + -(θ 0 - θ 2 - θ 3) = (-1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -1 * θ 1 + 1 * θ 2 + 1 * θ 3 - -1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : α₁ + α₂ + (θ 0 - θ 1 - θ 3) = (1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -1 * θ 1 + 1 * θ 2 + -1 * θ 3 - -1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : α₁ + α₂ + -(θ 0 - θ 1 - θ 3) = (-1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 1 * θ 1 + -1 * θ 2 + 1 * θ 3 - -1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : α₁ + α₂ + (θ 0 - θ 1 - θ 2) = (1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + -1 * θ 1 + -1 * θ 2 + 1 * θ 3 - -1 * (α₁ + 2 * α₂) + 1 * α₁) / 2),
    hp (by ring : α₁ + α₂ + -(θ 0 - θ 1 - θ 2) = (-1 * (2 * θ 0 - θ 1 - θ 2 - θ 3) + 1 * θ 1 + 1 * θ 2 + -1 * θ 3 - -1 * (α₁ + 2 * α₂) + 1 * α₁) / 2)]; abel

theorem e6Torus_chargeConj_trace_eq_e6Char27Bar (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    (e6ChargeConj (e6Torus α₁ α₂ θ)).1.1.trace = e6Char27Bar (e6TorusToAngle α₁ α₂ θ) := by
  rw [e6ChargeConj_trace, e6Torus_trace_eq_e6Char27, (e6_chargeConj_outer_aut.2.2.2.2.2.2 _).2.1]
theorem e6Torus_angle_trace_eq_e6Char27 (φ : Fin 6 → ℝ) : let p := e6AngleToTorus φ; (e6Torus p.1 p.2.1 p.2.2).1.1.trace = e6Char27 φ := by
  dsimp only; rw [e6Torus_trace_eq_e6Char27, e6TorusToAngle_e6AngleToTorus]

end
end EverythingIsALie.CompactLie.E6Group
