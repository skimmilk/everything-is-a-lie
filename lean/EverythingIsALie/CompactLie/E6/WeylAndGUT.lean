/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.SubgroupsGUT

/-!
# Concrete 51,840-Element Weyl Group `W(E₆) ⊂ N_{E₆}(T⁶)` and Master GUT Summary

Realizes the entire `51,840`-element Weyl group `W(E₆)` concretely inside the normalizer
`N_{CompactE6}(T⁶)` of the rank-6 maximal torus `e6TorusAngle`:

1. Exact torus identification
   `e6TorusV v = su3CubedToE6 (su3Diag (e6TriA v), su3Diag (e6TriB v), su3Diag (e6TriC v))`,
   showing that the rank-6 maximal torus of `CompactE6` coincides with the diagonal `T² × T² × T²`
   torus of `SU(3)³ / ℤ₃`.
2. Concrete `CompactE6` normalizers for all six simple reflections `e6SimpleRefl (i : Fin 6)`:
   - `e6SimpleRefl 0, 3, 4` and the `D₅` generators `e6Sw04G`, `e6Sw04NegG` arise from
     `S₃ × S₃ × S₃ ⊂ SU(3)³ / ℤ₃`,
   - `e6SimpleRefl 5` (`e6Swap34`) is a monomial unitary map on `TriC` swapping `v₃ ↔ v₄`,
   - `e6SimpleRefl 1, 2` follow by conjugation inside `W(D₅)`.
3. Full closure over `W(D₅)` (`1,920` elements) and all `27` cosets `W(E₆) / W(D₅)` (`1 + 16 + 10`)
   proving `compactE6_realizes_all_weyl` (`51,840` elements), `e6_classFn_weyl_invariant`,
   `e6_char27_realized_weyl_invariant`, and `compact_e6_weyl_and_gut_master`.
-/

namespace EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6Group
noncomputable section

/-! ### 1. Exact Torus Identification `T⁶(E₆) = T² × T² × T² ⊂ SU(3)³ / ℤ₃` -/

/-- Diagonal `SU(3)` torus element `su3Diag a = diag(e^{i a₀}, e^{i a₁}, e^{i a₂})` for `a₀ + a₁ + a₂ = 0`. -/
def su3Diag (a : Fin 3 → ℝ) (hsum : a 0 + a 1 + a 2 = 0) : CompactSU 3 :=
  ⟨Matrix.diagonal (fun k => phaseC (a k)),
    ⟨by change Matrix.diagonal (fun k => phaseC (a k)) ∈ Matrix.unitaryGroup (Fin 3) ℂ
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        ext i j; by_cases h : i = j
        · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, phaseC_mul_star]
        · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h],
     by change (Matrix.diagonal (fun k => phaseC (a k))).det = 1
        rw [Matrix.det_diagonal, Fin.prod_univ_three, ← phaseC_add, ← phaseC_add, hsum, phaseC_zero]⟩⟩

/-- Exact `SU(3)³` diagonal torus angles `(e6TriA v, e6TriB v, e6TriC v)` matching `e6TorusV v`. -/
def e6TriA (v : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![(v 0 + v 1 + v 2 + v 3 + v 4 + 3 * v 5) / 3 - (v 0 + v 4) / 3,
    -(v 0 + v 1 + v 2 + v 3 + v 4 + 3 * v 5) / 6 - (v 0 + v 4) / 3,
    -(v 0 + v 1 + v 2 + v 3 + v 4 + 3 * v 5) / 6 + 2 * (v 0 + v 4) / 3]
def e6TriB (v : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![e6TriA v 0 - 2 * v 5, e6TriA v 0 - (v 0 + v 1 + v 2 + v 3 - v 4 + v 5) / 2, e6TriA v 0 - (-v 0 + v 1 + v 2 + v 3 + v 4 + v 5) / 2]
def e6TriC (v : Fin 6 → ℝ) : Fin 3 → ℝ := ![e6TriB v 0 + v 5 - v 1, e6TriB v 0 + v 5 - v 2, e6TriB v 0 + v 5 - v 3]

lemma e6TriA_sum (v : Fin 6 → ℝ) : e6TriA v 0 + e6TriA v 1 + e6TriA v 2 = 0 := by simp [e6TriA]; ring
lemma e6TriB_sum (v : Fin 6 → ℝ) : e6TriB v 0 + e6TriB v 1 + e6TriB v 2 = 0 := by simp [e6TriB, e6TriA]; ring
lemma e6TriC_sum (v : Fin 6 → ℝ) : e6TriC v 0 + e6TriC v 1 + e6TriC v 2 = 0 := by simp [e6TriC, e6TriB, e6TriA]; ring

private lemma diag_mul_conj_apply (a b : Fin 3 → ℝ) (M : Mat3C) (i j : Fin 3) :
    (Matrix.diagonal (fun k => phaseC (a k)) * M * (Matrix.diagonal (fun k => phaseC (b k)))ᴴ) i j =
      phaseC (a i - b j) * M i j := by
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply, ← phaseC_neg, sub_eq_add_neg, phaseC_add]; ring

private lemma rot8Mat_split (ang : Fin 4 → ℝ) (x : OctC) :
    let y : OctC := (rot8Mat ang).map Complex.ofReal *ᵥ x
    octP y = phaseC (ang 0) * octP x ∧ octQ y = phaseC (-ang 0) * octQ x ∧
    (∀ k : Fin 3, octU y k = phaseC (ang k.succ) * octU x k) ∧
    (∀ k : Fin 3, octV y k = phaseC (-ang k.succ) * octV x k) := by
  have hcos (t : ℝ) : (Real.cos t : ℂ) = (phaseC t + phaseC (-t)) / 2 := by rw [phaseC_add_neg]; ring
  have hsin (t : ℝ) : (Real.sin t : ℂ) = (phaseC t - phaseC (-t)) / (2 * Complex.I) := by
    have h1 : phaseC t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
      simp [phaseC, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have h2 : phaseC (-t) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
      rw [phaseC_neg, h1]; simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [h1, h2]; field_simp [Complex.I_ne_zero]; ring
  have hpair (a b : Fin 8) (t : ℝ)
      (ha : ((rot8Mat ang).map Complex.ofReal *ᵥ x) a = (Real.cos t : ℂ) * x a - (Real.sin t : ℂ) * x b)
      (hb : ((rot8Mat ang).map Complex.ofReal *ᵥ x) b = (Real.sin t : ℂ) * x a + (Real.cos t : ℂ) * x b) :
      invSqrt2C * (((rot8Mat ang).map Complex.ofReal *ᵥ x) a + Complex.I * ((rot8Mat ang).map Complex.ofReal *ᵥ x) b) =
        phaseC t * (invSqrt2C * (x a + Complex.I * x b)) ∧
      invSqrt2C * (((rot8Mat ang).map Complex.ofReal *ᵥ x) a - Complex.I * ((rot8Mat ang).map Complex.ofReal *ᵥ x) b) =
        phaseC (-t) * (invSqrt2C * (x a - Complex.I * x b)) := by
    rw [ha, hb, hcos, hsin]; constructor <;> (field_simp [Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring)
  have h01 := hpair 0 1 (ang 0)
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring)
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])
  have h23 := hpair 2 3 (ang 1)
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring)
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])
  have h45 := hpair 4 5 (ang 2)
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring)
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])
  have h67 := hpair 6 7 (ang 3)
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring)
    (by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im])
  exact ⟨h01.1, h01.2, fun k => by fin_cases k; exact h23.1; exact h45.1; exact h67.1,
    fun k => by fin_cases k; exact h23.2; exact h45.2; exact h67.2⟩

/-- **Exact Torus Identity (`T⁶(E₆) = T² × T² × T² ⊂ SU(3)³ / ℤ₃`):** `e6TorusV v` equals
`su3CubedToE6` of the three diagonal `SU(3)` matrices `su3Diag (e6TriA v), su3Diag (e6TriB v), su3Diag (e6TriC v)`. -/
theorem e6TorusV_eq_su3Cubed (v : Fin 6 → ℝ) :
    e6TorusV v = su3CubedToE6 (su3Diag (e6TriA v) (e6TriA_sum v),
      su3Diag (e6TriB v) (e6TriB_sum v), su3Diag (e6TriC v) (e6TriC_sum v)) := by
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun idx => ?_
  have hL : albertToTri ((e6TorusV v).1.1 *ᵥ Pi.single idx 1) =
      albertToTri ((su3CubedToE6 (su3Diag (e6TriA v) (e6TriA_sum v),
        su3Diag (e6TriB v) (e6TriB_sum v), su3Diag (e6TriC v) (e6TriC_sum v))).1.1 *ᵥ Pi.single idx 1) := by
    set X : Vec27C := Pi.single idx 1
    change albertToTri ((e6PhaseMat (v 5) (-(v 4 + v 5) / 2) * (f4ToE6 (f4Torus (f4SO8ToTorus ![v 0, v 1, v 2, v 3]))).1.1) *ᵥ X) =
      albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ X)
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert,
      e6PhaseMat, f4Torus_e6Mat, blockAlbertMatC_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul]
    have hact := toAlbertC_blockAlbertMatC_mulVec
      (Matrix.diagonal ![phaseC (2 * v 5), phaseC (2 * (-(v 4 + v 5) / 2)), phaseC (-2 * (v 5 + -(v 4 + v 5) / 2))])
      (phaseC (-v 5) • (rot8Mat (f4Ang1 (f4SO8ToTorus ![v 0, v 1, v 2, v 3]))).map Complex.ofReal)
      (phaseC (-(-(v 4 + v 5) / 2)) • (rot8Mat (f4Ang2 (f4SO8ToTorus ![v 0, v 1, v 2, v 3]))).map Complex.ofReal)
      (phaseC (v 5 + -(v 4 + v 5) / 2) • (rot8Mat (f4Ang3 (f4SO8ToTorus ![v 0, v 1, v 2, v 3]))).map Complex.ofReal) X
    have h1 := rot8Mat_split (f4Ang1 (f4SO8ToTorus ![v 0, v 1, v 2, v 3])) (toAlbertC X).2.1
    have h2 := rot8Mat_split (f4Ang2 (f4SO8ToTorus ![v 0, v 1, v 2, v 3])) (toAlbertC X).2.2.1
    have h3 := rot8Mat_split (f4Ang3 (f4SO8ToTorus ![v 0, v 1, v 2, v 3])) (toAlbertC X).2.2.2
    have hps (c : ℂ) (u : OctC) : octP (c • u) = c * octP u := by simp [octP]; ring
    have hqs (c : ℂ) (u : OctC) : octQ (c • u) = c * octQ u := by simp [octQ]; ring
    have hus (c : ℂ) (u : OctC) (k : Fin 3) : octU (c • u) k = c * octU u k := by fin_cases k <;> (simp [octU]; ring)
    have hvs (c : ℂ) (u : OctC) (k : Fin 3) : octV (c • u) k = c * octV u k := by fin_cases k <;> (simp [octV]; ring)
    have hp {x y : ℝ} (h : x = y) : phaseC x = phaseC y := congrArg phaseC h
    refine Prod.ext (by ext i j; simp only [su3CubedTri, su3Diag, diag_mul_conj_apply]; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, albertToTri, hact, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Matrix.mulVec_diagonal, Matrix.smul_mulVec, hps, hqs, h1.1, h1.2.1, h2.1, h2.2.1,
          h3.1, h3.2.1, ← mul_assoc, ← phaseC_add];
         congr 1; exact hp (by simp [e6TriA, e6TriB, f4Ang1, f4Ang2, f4Ang3, f4SO8ToTorus]; try ring)))
      (Prod.ext (by ext i j; simp only [su3CubedTri, su3Diag, diag_mul_conj_apply]; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, albertToTri, hact, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_mulVec, hus, h1.2.2.1, h2.2.2.1, h3.2.2.1, ← mul_assoc, ← phaseC_add, mul_neg];
           congr 2; exact hp (by simp [e6TriA, e6TriB, e6TriC, f4Ang1, f4Ang2, f4Ang3, f4SO8ToTorus]; try ring)))
        (by ext i j; simp only [su3CubedTri, su3Diag, diag_mul_conj_apply]; fin_cases i <;> fin_cases j <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, albertToTri, hact, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Matrix.smul_mulVec, hvs, h1.2.2.2, h2.2.2.2, h3.2.2.2, ← mul_assoc, ← phaseC_add, mul_neg];
           congr 2; exact hp (by simp [e6TriA, e6TriB, e6TriC, f4Ang1, f4Ang2, f4Ang3, f4SO8ToTorus]; try ring))))
  have hR := congrArg triToAlbert hL; rwa [triToAlbert_albertToTri, triToAlbert_albertToTri] at hR

/-! ### 2. Concrete Simple Reflections `e6SimpleRefl (i : Fin 6)` and `e6RealizedWeyl` -/

/-- Subgroup of `E6Weyl` realized by concrete conjugators `g : CompactE6` normalizing `e6TorusAngle`. -/
def e6RealizedWeyl : Subgroup E6Weyl where
  carrier := { w | ∃ g : CompactE6, ∀ φ : Fin 6 → ℝ, g * e6TorusAngle φ * g⁻¹ = e6TorusAngle (e6WeylAngleAct w φ) }
  one_mem' := ⟨1, fun φ => by simp [e6WeylAngleAct_one]⟩
  mul_mem' {w₁ w₂} := fun ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₁ * g₂, fun φ => by
    calc (g₁ * g₂) * e6TorusAngle φ * (g₁ * g₂)⁻¹ = g₁ * (g₂ * e6TorusAngle φ * g₂⁻¹) * g₁⁻¹ := by group
      _ = e6TorusAngle (e6WeylAngleAct (w₁ * w₂) φ) := by rw [h₂ φ, h₁, e6WeylAngleAct_mul]⟩
  inv_mem' {w} := fun ⟨g, h⟩ => ⟨g⁻¹, fun φ => by
    have h1 := h (e6WeylAngleAct w⁻¹ φ); rw [← e6WeylAngleAct_mul, mul_inv_cancel, e6WeylAngleAct_one] at h1; rw [← h1, inv_inv]; group⟩

private lemma conj_e6TorusV_to_angle {g : CompactE6} {w : E6Weyl}
    (hv : ∀ v : Fin 6 → ℝ, g * e6TorusV v * g⁻¹ = e6TorusV (e6AngleToV (e6WeylAngleAct w (e6VToAngle v)))) :
    ∀ φ : Fin 6 → ℝ, g * e6TorusAngle φ * g⁻¹ = e6TorusAngle (e6WeylAngleAct w φ) := fun φ => by
  rw [e6TorusAngle_eq_e6TorusV φ, hv (e6AngleToV φ), e6VToAngle_e6AngleToV, ← e6TorusAngle_eq_e6TorusV]

/-- Concrete `SU(3)` transposition matrices (`det = 1`) swapping pairs of diagonal torus phases. -/
private def mkSU3Sw (M : Mat3C) (hu : M * Mᴴ = 1) (hd : M.det = 1) : CompactSU 3 :=
  ⟨M, ⟨by change M ∈ Matrix.unitaryGroup (Fin 3) ℂ; rwa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose], hd⟩⟩
private def su3Sw01 : CompactSU 3 := mkSU3Sw (Matrix.of ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]])
  (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three])
  (by rw [Matrix.det_fin_three]; simp)
private def su3Sw12 : CompactSU 3 := mkSU3Sw (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]])
  (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three])
  (by rw [Matrix.det_fin_three]; simp)
private def su3Sw02 : CompactSU 3 := mkSU3Sw (Matrix.of ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]])
  (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three])
  (by rw [Matrix.det_fin_three]; simp)

private lemma su3Sw01_conj (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) :
    su3Sw01 * su3Diag a ha * su3Sw01⁻¹ = su3Diag ![a 1, a 0, a 2] (by simp; linarith) := Subtype.ext <| by
  change su3Sw01.1 * Matrix.diagonal _ * su3Sw01.1ᴴ = Matrix.diagonal _
  ext i j; fin_cases i <;> fin_cases j <;> simp [su3Sw01, mkSU3Sw, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
private lemma su3Sw12_conj (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) :
    su3Sw12 * su3Diag a ha * su3Sw12⁻¹ = su3Diag ![a 0, a 2, a 1] (by simp; linarith) := Subtype.ext <| by
  change su3Sw12.1 * Matrix.diagonal _ * su3Sw12.1ᴴ = Matrix.diagonal _
  ext i j; fin_cases i <;> fin_cases j <;> simp [su3Sw12, mkSU3Sw, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
private lemma su3Sw02_conj (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) :
    su3Sw02 * su3Diag a ha * su3Sw02⁻¹ = su3Diag ![a 2, a 1, a 0] (by simp; linarith) := Subtype.ext <| by
  change su3Sw02.1 * Matrix.diagonal _ * su3Sw02.1ᴴ = Matrix.diagonal _
  ext i j; fin_cases i <;> fin_cases j <;> simp [su3Sw02, mkSU3Sw, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

private lemma su3Diag_eq {a b : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) (h : a = b) :
    su3Diag a ha = su3Diag b hb := Subtype.ext <| by subst h; rfl
private lemma su3Diag_one {a b : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) (h : a = b) :
    (1 : CompactSU 3) * su3Diag a ha * 1⁻¹ = su3Diag b hb := by simp [su3Diag_eq ha hb h]

/-- Monomial unitary `Spin(10)` map on `TriC` realizing `e6Refl 5` (swapping `v 3 ↔ v 4`). -/
def swap34Tri (M : TriC) : TriC :=
  let A := M.1; let B := M.2.1; let C := M.2.2
  (Matrix.of ![![A 0 0, Complex.I * C 2 1, A 0 2], ![A 1 0, -Complex.I * C 2 0, A 1 2], ![Complex.I * B 2 2, A 2 1, -Complex.I * B 0 2]],
   Matrix.of ![![B 0 0, B 0 1, -Complex.I * A 2 2], ![-Complex.I * C 1 2, Complex.I * C 0 2, B 1 2], ![B 2 0, B 2 1, Complex.I * A 2 0]],
   Matrix.of ![![C 0 0, C 0 1, Complex.I * B 1 1], ![C 1 0, C 1 1, -Complex.I * B 1 0], ![-Complex.I * A 1 1, Complex.I * A 0 1, C 2 2]])

private lemma swap34Tri_add (M N : TriC) : swap34Tri (M + N) = swap34Tri M + swap34Tri N :=
  Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))
    (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))
      (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring)))
private lemma swap34Tri_smul (c : ℂ) (M : TriC) : swap34Tri (c • M) = c • swap34Tri M :=
  Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))
    (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))
      (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring)))

private lemma swap34Tri_cubic (M : TriC) :
    let N := swap34Tri M
    N.1.det + N.2.1.det + N.2.2.det - (N.1 * N.2.1 * N.2.2).trace =
      M.1.det + M.2.1.det + M.2.2.det - (M.1 * M.2.1 * M.2.2).trace := by
  simp [swap34Tri, Matrix.det_fin_three, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Concrete `CompactE6` unitary element `e6Swap34` realizing `e6Refl 5` (`v₃ ↔ v₄`). -/
def e6Swap34 : CompactE6 :=
  ⟨⟨triEndMat swap34Tri, triEndMat_mem_unitary swap34Tri swap34Tri_add swap34Tri_smul fun M => by
      have htr (A : Mat3C) : (Aᴴ * A).trace = ∑ i : Fin 3, ∑ j : Fin 3, star (A i j) * A i j := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]; exact Finset.sum_comm
      rw [htr, htr, htr, htr, htr, htr]; simp [swap34Tri, Fin.sum_univ_three, Complex.conj_I]
      ring_nf; simp only [Complex.I_sq]; ring⟩,
   fun X => by
     have h1 := albertDetC_eq_triCubic (triEndMat swap34Tri *ᵥ X); have h2 := albertDetC_eq_triCubic X; dsimp only at h1 h2
     rw [h1, h2, triEndMat_mulVec _ swap34Tri_add swap34Tri_smul, albertToTri_triToAlbert]
     exact swap34Tri_cubic (albertToTri X)⟩

private lemma swap34Tri_torus (v : Fin 6 → ℝ) (M : TriC) :
    let v' : Fin 6 → ℝ := ![v 0, v 1, v 2, v 4, v 3, v 5]
    swap34Tri (su3CubedTri (su3Diag (e6TriA v) (e6TriA_sum v)) (su3Diag (e6TriB v) (e6TriB_sum v)) (su3Diag (e6TriC v) (e6TriC_sum v)) M) =
      su3CubedTri (su3Diag (e6TriA v') (e6TriA_sum v')) (su3Diag (e6TriB v') (e6TriB_sum v')) (su3Diag (e6TriC v') (e6TriC_sum v')) (swap34Tri M) := by
  have hp1 {x y : ℝ} {z : ℂ} (h : x = y) : phaseC x * z = phaseC y * z := by rw [h]
  have hpm {x y : ℝ} {c z : ℂ} (h : x = y) : c * (phaseC x * z) = phaseC y * (c * z) := by rw [h]; ring
  refine Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, swap34Tri, su3CubedTri, su3Diag, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, diag_mul_conj_apply];
       first | exact hp1 (by dsimp only [e6TriC, e6TriB, e6TriA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
             | exact hpm (by dsimp only [e6TriC, e6TriB, e6TriA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)))
    (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, swap34Tri, su3CubedTri, su3Diag, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, diag_mul_conj_apply];
         first | exact hp1 (by dsimp only [e6TriC, e6TriB, e6TriA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
               | exact hpm (by dsimp only [e6TriC, e6TriB, e6TriA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)))
      (by ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, swap34Tri, su3CubedTri, su3Diag, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, diag_mul_conj_apply];
         first | exact hp1 (by dsimp only [e6TriC, e6TriB, e6TriA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
               | exact hpm (by dsimp only [e6TriC, e6TriB, e6TriA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring))))

private lemma e6Swap34_conj_e6TorusV (v : Fin 6 → ℝ) :
    e6Swap34 * e6TorusV v * e6Swap34⁻¹ = e6TorusV ![v 0, v 1, v 2, v 4, v 3, v 5] := by
  rw [mul_inv_eq_iff_eq_mul]; refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun idx => ?_
  have hEq : albertToTri ((e6Swap34 * e6TorusV v).1.1 *ᵥ Pi.single idx 1) =
      albertToTri ((e6TorusV ![v 0, v 1, v 2, v 4, v 3, v 5] * e6Swap34).1.1 *ᵥ Pi.single idx 1) := by
    rw [e6TorusV_eq_su3Cubed v, e6TorusV_eq_su3Cubed ![v 0, v 1, v 2, v 4, v 3, v 5]]
    change albertToTri ((triEndMat swap34Tri * triEndMat (su3CubedTri _ _ _)) *ᵥ Pi.single idx 1) =
      albertToTri ((triEndMat (su3CubedTri _ _ _) * triEndMat swap34Tri) *ᵥ Pi.single idx 1)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      triEndMat_mulVec _ swap34Tri_add swap34Tri_smul, triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _),
      triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), triEndMat_mulVec _ swap34Tri_add swap34Tri_smul,
      albertToTri_triToAlbert, albertToTri_triToAlbert, albertToTri_triToAlbert, albertToTri_triToAlbert]
    exact swap34Tri_torus v (albertToTri (Pi.single idx 1))
  have hR := congrArg triToAlbert hEq; rwa [triToAlbert_albertToTri, triToAlbert_albertToTri] at hR

private lemma su3CubedToE6_conj_e6TorusV (P₁ P₂ P₃ : CompactSU 3) (v v' : Fin 6 → ℝ)
    (hA : P₁ * su3Diag (e6TriA v) (e6TriA_sum v) * P₁⁻¹ = su3Diag (e6TriA v') (e6TriA_sum v'))
    (hB : P₂ * su3Diag (e6TriB v) (e6TriB_sum v) * P₂⁻¹ = su3Diag (e6TriB v') (e6TriB_sum v'))
    (hC : P₃ * su3Diag (e6TriC v) (e6TriC_sum v) * P₃⁻¹ = su3Diag (e6TriC v') (e6TriC_sum v')) :
    su3CubedToE6 (P₁, P₂, P₃) * e6TorusV v * (su3CubedToE6 (P₁, P₂, P₃))⁻¹ = e6TorusV v' := by
  rw [e6TorusV_eq_su3Cubed v, e6TorusV_eq_su3Cubed v', ← map_inv, ← map_mul, ← map_mul]
  exact congrArg su3CubedToE6 (Prod.ext hA (Prod.ext hB hC))

/-- The six concrete `CompactE6` simple reflections `e6SimpleRefl (i : Fin 6)` and auxiliary `D₅` swaps. -/
private def e6Sw04G : CompactE6 := su3CubedToE6 (1, su3Sw12, 1)
private def e6Sw04NegG : CompactE6 := su3CubedToE6 (su3Sw12, 1, 1)
private def e6Sw01G : CompactE6 :=
  su3CubedToE6 (1, 1, su3Sw01) * (su3CubedToE6 (1, 1, su3Sw12) * (e6Swap34 * e6Sw04G * e6Swap34⁻¹) *
    (su3CubedToE6 (1, 1, su3Sw12))⁻¹) * (su3CubedToE6 (1, 1, su3Sw01))⁻¹
private def e6Sw14G : CompactE6 :=
  su3CubedToE6 (1, 1, su3Sw01) * su3CubedToE6 (1, 1, su3Sw12) * e6Swap34 *
    (su3CubedToE6 (1, 1, su3Sw12))⁻¹ * (su3CubedToE6 (1, 1, su3Sw01))⁻¹

def e6SimpleRefl : Fin 6 → CompactE6
  | 0 => su3CubedToE6 (1, su3Sw02, 1)
  | 1 => (e6Sw14G * (e6Sw04G * e6Sw04NegG) * e6Sw14G⁻¹) * e6Sw01G
  | 2 => e6Sw01G
  | 3 => su3CubedToE6 (1, 1, su3Sw01)
  | 4 => su3CubedToE6 (1, 1, su3Sw12)
  | 5 => e6Swap34

private lemma even_false5 : Even (Finset.univ.filter fun _ : Fin 5 => false = true).card := by decide
private def espSwap (a b : Fin 5) : EvenSignedPerm 5 := ⟨(Equiv.swap a b, fun _ => false), even_false5⟩
private def espFlip0 (k : Fin 4) : EvenSignedPerm 5 := ⟨(1, fun m => decide (m = 0 ∨ m = k.succ)), by fin_cases k <;> decide⟩

private lemma e6Stab_mem_of_v {g : CompactE6} (s : EvenSignedPerm 5)
    (hv : ∀ v : Fin 6 → ℝ, g * e6TorusV v * g⁻¹ =
      e6TorusV (Fin.lastCases (v 5) (fun k => (if s.1.2 k then (-1 : ℝ) else 1) * v (s.1.1.symm k).castSucc))) :
    ∀ φ : Fin 6 → ℝ, g * e6TorusAngle φ * g⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Stab s) φ) :=
  conj_e6TorusV_to_angle fun v => by rw [hv v, e6AngleToV_stab, e6AngleToV_e6VToAngle]

private lemma e6Refl_eq_stab :
    e6Refl 1 = e6Stab (espFlip0 0) * e6Stab (espSwap 0 1) ∧ e6Refl 2 = e6Stab (espSwap 0 1) ∧
    e6Refl 3 = e6Stab (espSwap 1 2) ∧ e6Refl 4 = e6Stab (espSwap 2 3) ∧ e6Refl 5 = e6Stab (espSwap 3 4) := by decide

private lemma e6Sw04G_conj (φ : Fin 6 → ℝ) :
    e6Sw04G * e6TorusAngle φ * e6Sw04G⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Stab (espSwap 0 4)) φ) :=
  e6Stab_mem_of_v (espSwap 0 4) (fun v => by
    rw [show Fin.lastCases (v 5) (fun k => (if (espSwap 0 4).1.2 k then (-1 : ℝ) else 1) * v ((espSwap 0 4).1.1.symm k).castSucc) =
        ![v 4, v 1, v 2, v 3, v 0, v 5] from funext fun i => Fin.lastCases rfl (fun k => by simp only [Fin.lastCases_castSucc]; fin_cases k <;> simp [espSwap, Equiv.swap_apply_def]) i]
    exact su3CubedToE6_conj_e6TorusV 1 su3Sw12 1 v _
      (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriA]; ring)))
      (by rw [su3Sw12_conj]; exact su3Diag_eq _ _ (by ext k; fin_cases k <;> (simp [e6TriB, e6TriA]; ring)))
      (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA]; ring)))) φ

private lemma e6Sw04NegG_conj (φ : Fin 6 → ℝ) :
    e6Sw04NegG * e6TorusAngle φ * e6Sw04NegG⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Stab (espFlip0 3) * e6Stab (espSwap 0 4)) φ) := by
  rw [show e6Stab (espFlip0 3) * e6Stab (espSwap 0 4) = e6Stab ⟨(Equiv.swap 0 4, fun k => decide (k = 0 ∨ k = 4)), by decide⟩ by decide]
  exact e6Stab_mem_of_v _ (fun v => by
    rw [show Fin.lastCases (v 5) (fun k => (if decide (k = 0 ∨ k = 4) then (-1 : ℝ) else 1) * v ((Equiv.swap (0 : Fin 5) 4).symm k).castSucc) =
        ![-v 4, v 1, v 2, v 3, -v 0, v 5] from funext fun i => Fin.lastCases rfl (fun k => by simp only [Fin.lastCases_castSucc]; fin_cases k <;> simp [Equiv.swap_apply_def]) i]
    exact su3CubedToE6_conj_e6TorusV su3Sw12 1 1 v _
      (by rw [su3Sw12_conj]; exact su3Diag_eq _ _ (by ext k; fin_cases k <;> (simp [e6TriA]; ring)))
      (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriB, e6TriA]; ring)))
      (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA]; ring)))) φ

/-- **All six simple reflections `e6Refl 0, …, e6Refl 5` are realized concretely by `e6SimpleRefl`.** -/
theorem e6SimpleRefl_conj (i : Fin 6) (φ : Fin 6 → ℝ) :
    e6SimpleRefl i * e6TorusAngle φ * (e6SimpleRefl i)⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Refl i) φ) := by
  have h3 (ψ : Fin 6 → ℝ) : e6SimpleRefl 3 * e6TorusAngle ψ * (e6SimpleRefl 3)⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Refl 3) ψ) := by
    rw [e6Refl_eq_stab.2.2.1]; exact e6Stab_mem_of_v (espSwap 1 2) (fun v => by
      rw [show Fin.lastCases (v 5) (fun k => (if (espSwap 1 2).1.2 k then (-1 : ℝ) else 1) * v ((espSwap 1 2).1.1.symm k).castSucc) =
          ![v 0, v 2, v 1, v 3, v 4, v 5] from funext fun i => Fin.lastCases rfl (fun k => by simp only [Fin.lastCases_castSucc]; fin_cases k <;> simp [espSwap, Equiv.swap_apply_def]) i]
      exact su3CubedToE6_conj_e6TorusV 1 1 su3Sw01 v _
        (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriA]; ring)))
        (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriB, e6TriA]; ring)))
        (by rw [su3Sw01_conj]; exact su3Diag_eq _ _ (by ext k; fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA]; ring)))) ψ
  have h4 (ψ : Fin 6 → ℝ) : e6SimpleRefl 4 * e6TorusAngle ψ * (e6SimpleRefl 4)⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Refl 4) ψ) := by
    rw [e6Refl_eq_stab.2.2.2.1]; exact e6Stab_mem_of_v (espSwap 2 3) (fun v => by
      rw [show Fin.lastCases (v 5) (fun k => (if (espSwap 2 3).1.2 k then (-1 : ℝ) else 1) * v ((espSwap 2 3).1.1.symm k).castSucc) =
          ![v 0, v 1, v 3, v 2, v 4, v 5] from funext fun i => Fin.lastCases rfl (fun k => by simp only [Fin.lastCases_castSucc]; fin_cases k <;> simp [espSwap, Equiv.swap_apply_def]) i]
      exact su3CubedToE6_conj_e6TorusV 1 1 su3Sw12 v _
        (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriA]; ring)))
        (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriB, e6TriA]; ring)))
        (by rw [su3Sw12_conj]; exact su3Diag_eq _ _ (by ext k; fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA]; ring)))) ψ
  have h5 (ψ : Fin 6 → ℝ) : e6SimpleRefl 5 * e6TorusAngle ψ * (e6SimpleRefl 5)⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Refl 5) ψ) := by
    rw [e6Refl_eq_stab.2.2.2.2]; exact e6Stab_mem_of_v (espSwap 3 4) (fun v => by
      rw [show Fin.lastCases (v 5) (fun k => (if (espSwap 3 4).1.2 k then (-1 : ℝ) else 1) * v ((espSwap 3 4).1.1.symm k).castSucc) =
          ![v 0, v 1, v 2, v 4, v 3, v 5] from funext fun i => Fin.lastCases rfl (fun k => by simp only [Fin.lastCases_castSucc]; fin_cases k <;> simp [espSwap, Equiv.swap_apply_def]) i]
      exact e6Swap34_conj_e6TorusV v) ψ
  have hconj {g₁ g₂ : CompactE6} {w₁ w₂ : E6Weyl}
      (hg₁ : ∀ ψ, g₁ * e6TorusAngle ψ * g₁⁻¹ = e6TorusAngle (e6WeylAngleAct w₁ ψ))
      (hg₂ : ∀ ψ, g₂ * e6TorusAngle ψ * g₂⁻¹ = e6TorusAngle (e6WeylAngleAct w₂ ψ)) :
      ∀ ψ, (g₁ * g₂) * e6TorusAngle ψ * (g₁ * g₂)⁻¹ = e6TorusAngle (e6WeylAngleAct (w₁ * w₂) ψ) := fun ψ => by
    calc (g₁ * g₂) * e6TorusAngle ψ * (g₁ * g₂)⁻¹ = g₁ * (g₂ * e6TorusAngle ψ * g₂⁻¹) * g₁⁻¹ := by group
      _ = e6TorusAngle (e6WeylAngleAct (w₁ * w₂) ψ) := by rw [hg₂ ψ, hg₁, e6WeylAngleAct_mul]
  have hinv {g : CompactE6} {w : E6Weyl} (hg : ∀ ψ, g * e6TorusAngle ψ * g⁻¹ = e6TorusAngle (e6WeylAngleAct w ψ)) :
      ∀ ψ, g⁻¹ * e6TorusAngle ψ * (g⁻¹)⁻¹ = e6TorusAngle (e6WeylAngleAct w⁻¹ ψ) := fun ψ => by
    have h := hg (e6WeylAngleAct w⁻¹ ψ); rw [← e6WeylAngleAct_mul, mul_inv_cancel, e6WeylAngleAct_one] at h; rw [← h, inv_inv]; group
  have h01 := hconj (hconj h3 (hconj (hconj h4 (hconj (hconj h5 e6Sw04G_conj) (hinv h5))) (hinv h4))) (hinv h3)
  have h2 (ψ : Fin 6 → ℝ) : e6SimpleRefl 2 * e6TorusAngle ψ * (e6SimpleRefl 2)⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Refl 2) ψ) := by
    have hw : e6Refl 3 * (e6Refl 4 * (e6Refl 5 * e6Stab (espSwap 0 4) * e6Refl 5) * e6Refl 4) * e6Refl 3 = e6Refl 2 := by decide
    have h1 := h01 ψ; simp only [e6Refl_inv, hw] at h1; exact h1
  match i with
  | 0 => exact conj_e6TorusV_to_angle (fun v => by
      rw [e6AngleToV_refl0_v]
      exact su3CubedToE6_conj_e6TorusV 1 su3Sw02 1 v _
        (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriA]; ring)))
        (by rw [su3Sw02_conj]; exact su3Diag_eq _ _ (by ext k; fin_cases k <;> (simp [e6TriB, e6TriA]; ring)))
        (su3Diag_one _ _ (by ext k; fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA]; ring)))) φ
  | 1 =>
    have h14 := hconj (hconj (hconj (hconj h3 h4) h5) (hinv h4)) (hinv h3)
    have h1 := hconj (hconj (hconj h14 (hconj e6Sw04G_conj e6Sw04NegG_conj)) (hinv h14)) h2
    have hw14_inv : (e6Refl 3 * e6Refl 4 * e6Refl 5 * e6Refl 4 * e6Refl 3)⁻¹ = e6Refl 3 * e6Refl 4 * e6Refl 5 * e6Refl 4 * e6Refl 3 :=
      inv_eq_of_mul_eq_one_right (by decide)
    have hw : (e6Refl 3 * e6Refl 4 * e6Refl 5 * e6Refl 4 * e6Refl 3 *
        (e6Stab (espSwap 0 4) * (e6Stab (espFlip0 3) * e6Stab (espSwap 0 4))) *
        (e6Refl 3 * e6Refl 4 * e6Refl 5 * e6Refl 4 * e6Refl 3)) * e6Refl 2 = e6Refl 1 := by decide
    have h1' := h1 φ; simp only [e6Refl_inv, hw14_inv, hw] at h1'; exact h1'
  | 2 => exact h2 φ
  | 3 => exact h3 φ
  | 4 => exact h4 φ
  | 5 => exact h5 φ

/-! ### 3. Full 51,840-Element Realization `compactE6_realizes_all_weyl`, Class-Function Invariance, and Master Theorem -/

private lemma e6Stab_id : e6Stab ⟨(1, fun _ => false), even_false5⟩ = 1 :=
  E6Weyl.ext <| Matrix.ext_of_mulVec_single fun j => e6ToU_injective <| by
    change e6ToU (e6StabMat _ *ᵥ Pi.single j 1) = e6ToU ((1 : Matrix (Fin 6) (Fin 6) ℤ) *ᵥ Pi.single j 1)
    rw [e6ToU_stabMat, Matrix.one_mulVec]
    ext i; refine Fin.lastCases rfl (fun k => by simp [e6UStabAct, show (1 : Equiv.Perm (Fin 5)).symm k = k from rfl]) i

private lemma e6Stab_comp (a b c : EvenSignedPerm 5)
    (hσ : a.1.1 = b.1.1 * c.1.1) (hε : ∀ k, a.1.2 k = xor (b.1.2 k) (c.1.2 (b.1.1.symm k))) :
    e6Stab a = e6Stab b * e6Stab c :=
  E6Weyl.ext <| Matrix.ext_of_mulVec_single fun j => e6ToU_injective <| by
    change e6ToU (e6StabMat a *ᵥ Pi.single j 1) = e6ToU ((e6StabMat b * e6StabMat c) *ᵥ Pi.single j 1)
    rw [← Matrix.mulVec_mulVec, e6ToU_stabMat, e6ToU_stabMat, e6ToU_stabMat]
    ext i; refine Fin.lastCases rfl (fun k => ?_) i
    simp only [e6UStabAct, Fin.lastCases_castSucc, hσ, hε, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    cases b.1.2 k <;> cases c.1.2 (b.1.1.symm k) <;> simp

private lemma e6Stab_flip0_eq (k : Fin 4) :
    e6Stab (espFlip0 k) = e6Stab (espSwap 1 k.succ) * e6Stab (espFlip0 0) * e6Stab (espSwap 1 k.succ) := by
  fin_cases k <;> decide

/-- Every element of the `1,920`-element `W(D₅)` stabilizer lies in `e6RealizedWeyl`. -/
theorem e6Stab_mem_e6RealizedWeyl (s : EvenSignedPerm 5) : e6Stab s ∈ e6RealizedWeyl := by
  have hr (i : Fin 6) : e6Refl i ∈ e6RealizedWeyl := ⟨e6SimpleRefl i, e6SimpleRefl_conj i⟩
  have hsw01 : e6Stab (espSwap 0 1) ∈ e6RealizedWeyl := by rw [← e6Refl_eq_stab.2.1]; exact hr 2
  have hsw12 : e6Stab (espSwap 1 2) ∈ e6RealizedWeyl := by rw [← e6Refl_eq_stab.2.2.1]; exact hr 3
  have hsw23 : e6Stab (espSwap 2 3) ∈ e6RealizedWeyl := by rw [← e6Refl_eq_stab.2.2.2.1]; exact hr 4
  have hsw34 : e6Stab (espSwap 3 4) ∈ e6RealizedWeyl := by rw [← e6Refl_eq_stab.2.2.2.2]; exact hr 5
  have hsw02 : e6Stab (espSwap 0 2) ∈ e6RealizedWeyl := by
    rw [show e6Stab (espSwap 0 2) = e6Stab (espSwap 1 2) * e6Stab (espSwap 0 1) * e6Stab (espSwap 1 2) by decide]; exact mul_mem (mul_mem hsw12 hsw01) hsw12
  have hsw03 : e6Stab (espSwap 0 3) ∈ e6RealizedWeyl := by
    rw [show e6Stab (espSwap 0 3) = e6Stab (espSwap 2 3) * e6Stab (espSwap 0 2) * e6Stab (espSwap 2 3) by decide]; exact mul_mem (mul_mem hsw23 hsw02) hsw23
  have hsw04 : e6Stab (espSwap 0 4) ∈ e6RealizedWeyl := ⟨e6Sw04G, e6Sw04G_conj⟩
  have hsw13 : e6Stab (espSwap 1 3) ∈ e6RealizedWeyl := by
    rw [show e6Stab (espSwap 1 3) = e6Stab (espSwap 2 3) * e6Stab (espSwap 1 2) * e6Stab (espSwap 2 3) by decide]; exact mul_mem (mul_mem hsw23 hsw12) hsw23
  have hsw14 : e6Stab (espSwap 1 4) ∈ e6RealizedWeyl := by
    rw [show e6Stab (espSwap 1 4) = e6Stab (espSwap 3 4) * e6Stab (espSwap 1 3) * e6Stab (espSwap 3 4) by decide]; exact mul_mem (mul_mem hsw34 hsw13) hsw34
  have hsw24 : e6Stab (espSwap 2 4) ∈ e6RealizedWeyl := by
    rw [show e6Stab (espSwap 2 4) = e6Stab (espSwap 3 4) * e6Stab (espSwap 2 3) * e6Stab (espSwap 3 4) by decide]; exact mul_mem (mul_mem hsw34 hsw23) hsw34
  have hrefl (a : Fin 5) : e6Stab (espSwap a a) ∈ e6RealizedWeyl := by
    rw [show espSwap a a = ⟨(1, fun _ => false), even_false5⟩ from Subtype.ext (Prod.ext (Equiv.swap_self a) rfl), e6Stab_id]; exact one_mem _
  have hsym {a b : Fin 5} (h : e6Stab (espSwap a b) ∈ e6RealizedWeyl) : e6Stab (espSwap b a) ∈ e6RealizedWeyl := by
    rwa [show espSwap b a = espSwap a b from Subtype.ext (Prod.ext (Equiv.swap_comm b a) rfl)]
  have hswap (a b : Fin 5) : e6Stab (espSwap a b) ∈ e6RealizedWeyl := by
    fin_cases a <;> fin_cases b <;>
      [ exact hrefl 0; exact hsw01; exact hsw02; exact hsw03; exact hsw04; exact hsym hsw01; exact hrefl 1; exact hsw12; exact hsw13; exact hsw14;
        exact hsym hsw02; exact hsym hsw12; exact hrefl 2; exact hsw23; exact hsw24; exact hsym hsw03; exact hsym hsw13; exact hsym hsw23; exact hrefl 3; exact hsw34;
        exact hsym hsw04; exact hsym hsw14; exact hsym hsw24; exact hsym hsw34; exact hrefl 4 ]
  have hperm (σ : Equiv.Perm (Fin 5)) : e6Stab ⟨(σ, fun _ => false), even_false5⟩ ∈ e6RealizedWeyl := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => rw [e6Stab_id]; exact one_mem _
    | swap_mul f x y _ ih =>
      rw [e6Stab_comp ⟨(Equiv.swap x y * f, fun _ => false), even_false5⟩ (espSwap x y) ⟨(f, fun _ => false), even_false5⟩ rfl (fun _ => rfl)]
      exact mul_mem (hswap x y) ih
  have hf01 : e6Stab (espFlip0 0) ∈ e6RealizedWeyl := by
    rw [show e6Stab (espFlip0 0) = e6Refl 1 * e6Refl 2 by decide]; exact mul_mem (hr 1) (hr 2)
  have hf0 (k : Fin 4) : e6Stab (espFlip0 k) ∈ e6RealizedWeyl := by
    rw [e6Stab_flip0_eq k]; exact mul_mem (mul_mem (hswap 1 k.succ) hf01) (hswap 1 k.succ)
  rcases s with ⟨⟨σ, ε⟩, hε⟩
  rw [e6Stab_comp ⟨(σ, ε), hε⟩ ⟨(1, ε), hε⟩ ⟨(σ, fun _ => false), even_false5⟩ (by simp) (fun _ => by simp)]
  refine mul_mem ?_ (hperm σ)
  let gF (k : Fin 4) : E6Weyl := if ε k.succ then e6Stab (espFlip0 k) else 1
  have hgF (k : Fin 4) : gF k ∈ e6RealizedWeyl := by dsimp only [gF]; split_ifs; exact hf0 k; exact one_mem _
  have hpar : ε 0 = xor (xor (ε 1) (ε 2)) (xor (ε 3) (ε 4)) := by
    rw [Finset.card_filter, Fin.sum_univ_five] at hε
    cases h0 : ε 0 <;> cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;> cases h4 : ε 4 <;>
      simp [h0, h1, h2, h3, h4] at hε ⊢ <;> exact absurd hε (by decide)
  have hact (k : Fin 4) (c : Fin 6 → ℤ) : e6ToU ((gF k) • c) =
      Fin.lastCases (e6ToU c 5) (fun m => (if ε k.succ && (m == 0 || m == k.succ) then -1 else 1) * e6ToU c m.castSucc) := by
    dsimp only [gF]; split_ifs with hk
    · change e6ToU (e6StabMat (espFlip0 k) *ᵥ c) = _; rw [e6ToU_stabMat]
      ext i; refine Fin.lastCases rfl (fun m => by simp [e6UStabAct, espFlip0, hk, show (1 : Equiv.Perm (Fin 5)).symm m = m from rfl]) i
    · rw [one_smul]; ext i; refine Fin.lastCases rfl (fun m => by simp [hk]) i
  have hprod : e6Stab ⟨(1, ε), hε⟩ = gF 0 * gF 1 * gF 2 * gF 3 := by
    apply E6Weyl.ext; apply Matrix.ext_of_mulVec_single; intro j; apply e6ToU_injective
    change e6ToU (e6StabMat ⟨(1, ε), hε⟩ *ᵥ Pi.single j 1) = e6ToU ((gF 0 * gF 1 * gF 2 * gF 3) • Pi.single j 1)
    rw [e6ToU_stabMat, mul_smul, mul_smul, mul_smul, hact 0, hact 1, hact 2, hact 3]
    ext i; refine Fin.lastCases rfl (fun m => ?_) i
    simp only [e6UStabAct, Fin.lastCases_castSucc, show (1 : Equiv.Perm (Fin 5)).symm m = m from rfl]
    fin_cases m <;> (cases h1 : ε 1 <;> cases h2 : ε 2 <;> cases h3 : ε 3 <;> cases h4 : ε 4 <;> simp [hpar, h1, h2, h3, h4])
  rw [hprod]; exact mul_mem (mul_mem (mul_mem (hgF 0) (hgF 1)) (hgF 2)) (hgF 3)

private def e6TenStab (j : Fin 5) (b : Bool) : EvenSignedPerm 5 :=
  ⟨(Equiv.swap (0 : Fin 5) j, if b then fun _ => false else fun k => decide (k = j ∨ k = if j = 0 then 1 else 0)),
   by fin_cases j <;> cases b <;> decide⟩
private lemma e6TenStab_act (j : Fin 5) (b : Bool) : e6UStabAct (e6TenStab j b) ![-2, 0, 0, 0, 0, -2] = e6TenU j b := by
  ext i; fin_cases j <;> cases b <;> fin_cases i <;> decide

/-- **Every element `w ∈ W(E₆)` (all `51,840`) is realized by a concrete conjugator `g ∈ CompactE6`.** -/
theorem e6RealizedWeyl_eq_top : e6RealizedWeyl = ⊤ := by
  rw [eq_top_iff]; intro M _
  have hmem := e6Weyl_mem_weights27 M (List.mem_toFinset.mpr (by decide) : e6Omega0 ∈ e6Weights27)
  have hcases : ∀ x ∈ e6Weights27List, e6ToU x = ![0, 0, 0, 0, 0, 4] ∨
      (e6ToU x 5 = 1 ∧ ∀ k : Fin 5, e6ToU x k.castSucc = -1 ∨ e6ToU x k.castSucc = 1) ∨ (∃ j b, e6ToU x = e6TenU j b) := by decide
  have hr0 : e6Refl 0 ∈ e6RealizedWeyl := ⟨e6SimpleRefl 0, e6SimpleRefl_conj 0⟩
  rcases hcases _ (List.mem_toFinset.mp hmem) with h4 | ⟨h1, hpm⟩ | ⟨j, b, hj⟩
  · obtain ⟨w, rfl⟩ := e6Weyl_eq_stab_of_fix_omega0 (e6ToU_injective (h4.trans (by decide)))
    exact e6Stab_mem_e6RealizedWeyl w
  · let f : Fin 4 → Bool := fun j => decide (e6ToU (M • e6Omega0) j.succ.castSucc = -1)
    let oddBit : Bool := decide (Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card)
    let s : EvenSignedPerm 5 := ⟨(1, Fin.cons oddBit f), by
      have hc : (Finset.univ.filter fun i : Fin 5 => (Fin.cons oddBit f : Fin 5 → Bool) i = true).card =
          (if oddBit = true then 1 else 0) + (Finset.univ.filter fun j : Fin 4 => f j = true).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; rfl
      rw [hc]; by_cases ho : Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card
      · rw [show oddBit = true from decide_eq_true ho, if_pos rfl]; exact Odd.add_odd odd_one ho
      · rw [show oddBit = false from decide_eq_false ho]; simpa using Nat.not_odd_iff_even.mp ho⟩
    let C : E6Weyl := e6Stab s * e6Refl 0
    have hCo : C • e6Omega0 = M • e6Omega0 := e6ToU_injective <| by
      have hs0 : e6ToU ((e6Refl 0) • e6Omega0) = ![-1, 1, 1, 1, 1, 1] := by decide
      have hCu : e6ToU (C • e6Omega0) = e6UStabAct s ![-1, 1, 1, 1, 1, 1] := by
        simp only [C, mul_smul]; change e6ToU (e6StabMat s *ᵥ _) = _; rw [e6ToU_stabMat, hs0]
      have hrest (j : Fin 4) : e6ToU (C • e6Omega0) j.succ.castSucc = e6ToU (M • e6Omega0) j.succ.castSucc := by
        rw [hCu]; dsimp only [s]; simp only [e6UStabAct, Fin.lastCases_castSucc, Fin.cons_succ]
        have h1j : (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) ((1 : Equiv.Perm (Fin 5)).symm j.succ).castSucc = 1 := by fin_cases j <;> rfl
        rw [h1j, mul_one]; rcases hpm j.succ with hp | hp
        · rw [if_pos (by simp only [f, decide_eq_true_eq]; exact hp), hp]
        · rw [if_neg (by simp only [f, decide_eq_true_eq]; omega), hp]
      have h5 : e6ToU (C • e6Omega0) 5 = 1 := by rw [hCu]; rfl
      have h0 : e6ToU (C • e6Omega0) 0 = e6ToU (M • e6Omega0) 0 := by
        obtain ⟨q1, hq1⟩ := (isE6U_e6ToU (C • e6Omega0)).2; obtain ⟨q2, hq2⟩ := (isE6U_e6ToU (M • e6Omega0)).2
        have h0c : e6ToU (C • e6Omega0) 0 = -1 ∨ e6ToU (C • e6Omega0) 0 = 1 := by
          change e6ToU (C • e6Omega0) (0 : Fin 5).castSucc = -1 ∨ e6ToU (C • e6Omega0) (0 : Fin 5).castSucc = 1
          rw [hCu]; dsimp only [s]; simp only [e6UStabAct, Fin.lastCases_castSucc, Fin.cons_zero]
          have h10 : (![-1, 1, 1, 1, 1, 1] : Fin 6 → ℤ) ((1 : Equiv.Perm (Fin 5)).symm 0).castSucc = -1 := rfl
          rw [h10]; by_cases ho : oddBit = true <;> simp [ho]
        have hpm0 : e6ToU (M • e6Omega0) 0 = -1 ∨ e6ToU (M • e6Omega0) 0 = 1 := hpm 0
        have e1 : e6ToU (C • e6Omega0) 1 = e6ToU (M • e6Omega0) 1 := hrest 0
        have e2 : e6ToU (C • e6Omega0) 2 = e6ToU (M • e6Omega0) 2 := hrest 1
        have e3 : e6ToU (C • e6Omega0) 3 = e6ToU (M • e6Omega0) 3 := hrest 2
        have e4 : e6ToU (C • e6Omega0) 4 = e6ToU (M • e6Omega0) 4 := hrest 3
        rw [e1, e2, e3, e4, h5] at hq1; rw [h1] at hq2
        rcases h0c with ha | ha <;> rcases hpm0 with hb | hb <;> omega
      ext i; fin_cases i; exact h0; exact hrest 0; exact hrest 1; exact hrest 2; exact hrest 3; exact h5.trans h1.symm
    obtain ⟨w, hw⟩ := e6Weyl_eq_stab_of_fix_omega0 (N := C⁻¹ * M) (by rw [mul_smul, ← hCo, inv_smul_smul])
    rw [show M = C * e6Stab w by rw [← hw, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (e6Stab_mem_e6RealizedWeyl s) hr0) (e6Stab_mem_e6RealizedWeyl w)
  · let sFlip4 : EvenSignedPerm 5 := ⟨(1, ![false, true, true, true, true]), by decide⟩
    let g10 : E6Weyl := e6Refl 0 * e6Stab sFlip4 * e6Refl 0
    let C : E6Weyl := e6Stab (e6TenStab j b) * g10
    have hCo : C • e6Omega0 = M • e6Omega0 := e6ToU_injective <| by
      have hg : e6ToU (g10 • e6Omega0) = ![-2, 0, 0, 0, 0, -2] := by decide
      rw [hj]; simp only [C, mul_smul]; change e6ToU (e6StabMat (e6TenStab j b) *ᵥ _) = _; rw [e6ToU_stabMat, hg, e6TenStab_act]
    obtain ⟨w, hw⟩ := e6Weyl_eq_stab_of_fix_omega0 (N := C⁻¹ * M) (by rw [mul_smul, ← hCo, inv_smul_smul])
    rw [show M = C * e6Stab w by rw [← hw, mul_inv_cancel_left]]
    exact mul_mem (mul_mem (e6Stab_mem_e6RealizedWeyl (e6TenStab j b)) (mul_mem (mul_mem hr0 (e6Stab_mem_e6RealizedWeyl sFlip4)) hr0))
      (e6Stab_mem_e6RealizedWeyl w)

theorem compactE6_realizes_all_weyl (w : E6Weyl) :
    ∃ g : CompactE6, ∀ φ : Fin 6 → ℝ, g * e6TorusAngle φ * g⁻¹ = e6TorusAngle (e6WeylAngleAct w φ) := by
  have h : w ∈ e6RealizedWeyl := by rw [e6RealizedWeyl_eq_top]; trivial
  exact h

/-- **Consequence:** every conjugation-invariant class function `f : CompactE6 → ℂ` is invariant
under all `51,840` elements of `W(E₆)` on `T⁶`. -/
theorem e6_classFn_weyl_invariant (f : CompactE6 → ℂ) (hf : ∀ g h : CompactE6, f (g * h * g⁻¹) = f h)
    (w : E6Weyl) (φ : Fin 6 → ℝ) :
    f (e6TorusAngle (e6WeylAngleAct w φ)) = f (e6TorusAngle φ) := by
  obtain ⟨g, hg⟩ := compactE6_realizes_all_weyl w
  rw [← hg φ, hf g (e6TorusAngle φ)]

/-- **Concrete Check:** `e6Char27` is invariant under all `51,840` concrete Weyl elements in `CompactE6`. -/
theorem e6_char27_realized_weyl_invariant (w : E6Weyl) (φ : Fin 6 → ℝ) :
    e6Char27 (e6WeylAngleAct w φ) = e6Char27 φ := by
  have htr : ∀ g h : CompactE6, (g * h * g⁻¹).1.1.trace = h.1.1.trace := fun g h => by
    change (g.1.1 * h.1.1 * (g.1⁻¹).1).trace = h.1.1.trace
    rw [unit_inv_val g.1, Matrix.trace_mul_cycle, unit_h_mul g.1, Matrix.one_mul]
  have h := e6_classFn_weyl_invariant (fun g : CompactE6 => g.1.1.trace) htr w φ
  simpa only [e6TorusAngle, e6Torus_angle_trace_eq_e6Char27] using h

/-- **Master Summary Theorem (`CompactE6` Weyl Group `51,840`, `Spin(10) × U(1)`, and `SU(3)³ / ℤ₃`).** -/
theorem compact_e6_weyl_and_gut_master :
    (Fintype.card E6Weyl = 51840 ∧
      (∀ i : Fin 6, ∀ φ : Fin 6 → ℝ, e6SimpleRefl i * e6TorusAngle φ * (e6SimpleRefl i)⁻¹ = e6TorusAngle (e6WeylAngleAct (e6Refl i) φ)) ∧
      (∀ w : E6Weyl, ∃ g : CompactE6, ∀ φ : Fin 6 → ℝ, g * e6TorusAngle φ * g⁻¹ = e6TorusAngle (e6WeylAngleAct w φ)) ∧
      (∀ (f : CompactE6 → ℂ), (∀ g h, f (g * h * g⁻¹) = f h) → ∀ w φ, f (e6TorusAngle (e6WeylAngleAct w φ)) = f (e6TorusAngle φ)) ∧
      (∀ w : E6Weyl, ∀ φ : Fin 6 → ℝ, e6Char27 (e6WeylAngleAct w φ) = e6Char27 φ)) ∧
    ((∀ φ : ℝ, (e6U1X φ).1.1.trace = phaseC (4 * φ) + 10 * phaseC (-2 * φ) + 16 * phaseC φ) ∧
      (e6U1X (Real.pi / 2) ∈ E6Spin10Subgroup ∧ e6U1X (Real.pi / 2) ^ 4 = 1 ∧
        e6U1X (Real.pi / 2) ^ 2 ≠ 1 ∧ e6U1X (Real.pi / 2) ^ 2 = f4ToE6 f4Sigma1) ∧
      e6U1X (2 * Real.pi / 3) = e6CenterGen ∧
      (∀ g : E6Spin10Subgroup, g.1.1.1.trace = (e6Spin10ToU1 g).1.trace + (e6Spin10ToU10 g).1.trace + (e6Spin10ToU16 g).1.trace) ∧
      (∀ g : f4StabE0, (f4ToE6 g.1).1.1 *ᵥ albertEC 0 = albertEC 0 ∧ f4ToE6 g.1 ∈ E6Spin10Subgroup) ∧
      (∀ (θ : Fin 5 → ℝ) (φ : ℝ), (e6Spin10Torus θ * e6U1X φ).1.1.trace =
        phaseC (4 * φ) + phaseC (-2 * φ) * (∑ j : Fin 5, 2 * (Real.cos (θ j) : ℂ)) +
        phaseC φ * (∑ ε ∈ spin10EvenSigns, phaseC ((∑ j : Fin 5, (if ε j then (-1 : ℝ) else 1) * θ j) / 2)))) ∧
    ((∀ X : Vec27C, let (A, B, C) := albertToTri X; albertDetC X = A.det + B.det + C.det - (A * B * C).trace) ∧
      Nat.card su3CubedToE6.ker = 3 ∧
      su3CubedToE6 (omega3SU3, 1, omega3SU3 ^ 2) = e6CenterGen ∧
      (∀ U₁ U₂ U₃ : CompactSU 3, (su3CubedToE6 (U₁, U₂, U₃)).1.1.trace =
        U₁.1.trace * star U₂.1.trace + star U₁.1.trace * U₃.1.trace + U₂.1.trace * star U₃.1.trace)) :=
  ⟨⟨card_e6Weyl, e6SimpleRefl_conj, compactE6_realizes_all_weyl, e6_classFn_weyl_invariant, e6_char27_realized_weyl_invariant⟩,
   ⟨e6U1X_trace_branching, ⟨e6U1X_pi_div_two_props.1, e6U1X_pi_div_two_props.2.2.1, e6U1X_pi_div_two_props.2.2.2.1, e6U1X_pi_div_two_props.2.2.2.2⟩,
    e6U1X_two_pi_div_three, e6Spin10_trace_branching, f4StabE0_mem_e6Spin10, e6Spin10Torus_trace_branching⟩,
   ⟨albertDetC_eq_triCubic, su3CubedToE6_ker_card, su3CubedToE6_centerGen, su3CubedToE6_trace_branching⟩⟩

end
end EverythingIsALie.CompactLie.E6GUT
