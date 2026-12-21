/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.WeylRealization

/-!
# Maximal Centralizer Subgroups `(Spin(12) × SU(2)) / ℤ₂` & `SU(8) / ℤ₂` and Master Summary

Builds on `CompactE7WeylRealization` (which provides the `2,903,040`-element `W(E₇)` realization
and exact `(E₆ × U(1)) / ℤ₃` centralizer) to establish:

1. **`(Spin(12) × SU(2)) / ℤ₂` Centralizer & Torus Branching:** concrete non-central order-2
   torus involution `e7Spin12SU2Inv = e7SeventhRefl ^ 2 ∈ T⁷` (`g² = 1`, `g ∉ Z(CompactE7)`,
   trace `+8`), centralizer `E7Spin12SU2Subgroup` with concrete unitary block homomorphisms into
   `U(24) × U(32)`, full `T⁷` inclusion, exact `56 = (12, 2) ⊕ (32, 1)` torus character branching,
   and exact `ℤ₂` quotient kernel witness.
2. **`SU(8) / ℤ₂` Torus Branching (`56 = 28 ⊕ 28̄`):** concrete rank-7 `SU(8)` torus embedding
   `e7SU8Torus` in `T⁷` with exact `56 = 28 ⊕ 28̄` trace branching, exact `ℤ₂` kernel witness
   (`-I₈ ↦ 1`), and `Z(E₇)` witness (`i I₈ ↦ -I₅₆`).
3. Master summary theorem `compact_e7_weyl_and_subgroups_master`.
-/

namespace EverythingIsALie.CompactLie.E7Weyl
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
noncomputable section

/-! ### 1. Concrete `(Spin(12) × SU(2)) / ℤ₂` Involution, Centralizer, and Torus Branching -/

private lemma phaseC_int_pi (k : ℤ) : phaseC (k * Real.pi) = (-1 : ℂ) ^ k := by
  simp only [phaseC, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_int_mul_pi,
    Real.sin_int_mul_pi, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]

private lemma rot8Mat_int_pi (a : Fin 4 → ℝ) (k : Fin 4 → ℤ) (s : ℂ)
    (ha : ∀ i, a i = k i * Real.pi) (hs : ∀ i, (-1 : ℂ) ^ k i = s) :
    (rot8Mat a).map Complex.ofReal = s • (1 : Mat8C) := by
  have hcos (i : Fin 4) : (Real.cos (a i) : ℂ) = s := by
    rw [ha i, Real.cos_int_mul_pi]; simpa [Complex.ofReal_zpow] using hs i
  have hsin (i : Fin 4) : (Real.sin (a i) : ℂ) = 0 := by rw [ha i]; exact_mod_cast Real.sin_int_mul_pi (k i)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hcos, hsin]

private lemma e7Torus_eq_scalar (s a₁ a₂ : ℝ) (θ : Fin 4 → ℝ) (c : ℂ) (hc : star c = c)
    (hα : phaseC (-3 * s) = c) (ha0 : phaseC (s + 2 * a₁) = c) (ha1 : phaseC (s + 2 * a₂) = c)
    (ha2 : phaseC (s - 2 * (a₁ + a₂)) = c)
    (hr1 : ∃ r₁ : ℂ, (rot8Mat (f4Ang1 θ)).map Complex.ofReal = r₁ • 1 ∧ phaseC (s - a₁) * r₁ = c ∧ star r₁ = r₁)
    (hr2 : ∃ r₂ : ℂ, (rot8Mat (f4Ang2 θ)).map Complex.ofReal = r₂ • 1 ∧ phaseC (s - a₂) * r₂ = c ∧ star r₂ = r₂)
    (hr3 : ∃ r₃ : ℂ, (rot8Mat (f4Ang3 θ)).map Complex.ofReal = r₃ • 1 ∧ phaseC (s + a₁ + a₂) * r₃ = c ∧ star r₃ = r₃) :
    (e7Torus s a₁ a₂ θ).1.1 = c • (1 : Mat56C) := by
  obtain ⟨r₁, hR1, hx1, hs1⟩ := hr1; obtain ⟨r₂, hR2, hx2, hs2⟩ := hr2; obtain ⟨r₃, hR3, hx3, hs3⟩ := hr3
  have hconj (t : ℝ) (r : ℂ) (hr : star r = r) (h : phaseC t * r = c) : phaseC (-t) * r = c := by
    have h1 := congrArg star h; rw [star_mul', ← phaseC_neg, hr, hc] at h1; exact h1
  have hconj1 (t : ℝ) (h : phaseC t = c) : phaseC (-t) = c := by
    have h1 := congrArg star h; rwa [← phaseC_neg, hc] at h1
  exact Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    rw [toFreud56_e7Torus_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, toFreud56_smul, hR1, hR2, hR3]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, hα, ha0, ha1, ha2, hx1, hx2, hx3]
    have hβ : phaseC (3 * s) = c := by rw [show (3 : ℝ) * s = -(-3 * s) by ring]; exact hconj1 _ hα
    have hb0 : phaseC (-s - 2 * a₁) = c := by rw [show -s - 2 * a₁ = -(s + 2 * a₁) by ring]; exact hconj1 _ ha0
    have hb1 : phaseC (-s - 2 * a₂) = c := by rw [show -s - 2 * a₂ = -(s + 2 * a₂) by ring]; exact hconj1 _ ha1
    have hb2 : phaseC (-s + 2 * (a₁ + a₂)) = c := by rw [show -s + 2 * (a₁ + a₂) = -(s - 2 * (a₁ + a₂)) by ring]; exact hconj1 _ ha2
    have hy1 : phaseC (-s + a₁) * r₁ = c := by rw [show -s + a₁ = -(s - a₁) by ring]; exact hconj _ r₁ hs1 hx1
    have hy2 : phaseC (-s + a₂) * r₂ = c := by rw [show -s + a₂ = -(s - a₂) by ring]; exact hconj _ r₂ hs2 hx2
    have hy3 : phaseC (-s - a₁ - a₂) * r₃ = c := by rw [show -s - a₁ - a₂ = -(s + a₁ + a₂) by ring]; exact hconj _ r₃ hs3 hx3
    rw [hβ, hb0, hb1, hb2, hy1, hy2, hy3]
    refine Prod.ext rfl (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) rfl))
    · rw [toAlbertC_ofAlbertC, toAlbertC_smul]; exact Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl
    · rw [toAlbertC_ofAlbertC, toAlbertC_smul]; exact Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl

/-- Concrete non-central order-2 torus involution `e7Spin12SU2Inv = e7SeventhRefl ^ 2 ∈ T⁷`
with `-1` on `24 = (12, 2)` and `+1` on `32 = (32, 1)` (trace `+8`). -/
def e7Spin12SU2Inv : CompactE7 := e7SeventhRefl ^ 2

theorem e7Spin12SU2Inv_diag :
    e7Spin12SU2Inv.1.1 = Matrix.diagonal (fun i : Fin 56 => if isSpin12Blk24 i then (-1 : ℂ) else 1) := by
  rw [e7Spin12SU2Inv, pow_two]; exact e7SeventhReflMat_sq

theorem e7Spin12SU2Inv_eq_torus :
    e7Spin12SU2Inv = e7Torus Real.pi Real.pi 0 0 ∧
    e7Spin12SU2Inv = e7TorusAngle ![0, 0, 0, 0, 0, 0, Real.pi] := by
  have hpi (r : ℝ) (k : ℤ) (c : ℂ) (hr : r = k * Real.pi) (hc : (-1 : ℂ) ^ k = c) : phaseC r = c := by rw [hr, phaseC_int_pi, hc]
  have hEq1 : e7Spin12SU2Inv = e7Torus Real.pi Real.pi 0 0 := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    rw [e7Spin12SU2Inv_diag, toFreud56_e7Torus_mulVec]
    rw [rot8Mat_int_pi (f4Ang1 0) 0 1 (fun i => by fin_cases i <;> simp [f4Ang1]) (fun _ => by simp),
      rot8Mat_int_pi (f4Ang2 0) 0 1 (fun i => by fin_cases i <;> simp [f4Ang2]) (fun _ => by simp),
      rot8Mat_int_pi (f4Ang3 0) 0 1 (fun i => by fin_cases i <;> simp [f4Ang3]) (fun _ => by simp)]
    simp only [one_smul, Matrix.one_mulVec]
    rw [hpi (-3 * Real.pi) (-3) (-1) (by push_cast; ring) (by norm_num),
      hpi (3 * Real.pi) 3 (-1) (by push_cast; ring) (by norm_num),
      hpi (Real.pi + 2 * Real.pi) 3 (-1) (by push_cast; ring) (by norm_num),
      hpi (Real.pi + 2 * 0) 1 (-1) (by push_cast; ring) (by norm_num),
      hpi (Real.pi - 2 * (Real.pi + 0)) (-1) (-1) (by push_cast; ring) (by norm_num),
      hpi (Real.pi - Real.pi) 0 1 (by push_cast; ring) (by norm_num),
      hpi (Real.pi - 0) 1 (-1) (by push_cast; ring) (by norm_num),
      hpi (Real.pi + Real.pi + 0) 2 1 (by push_cast; ring) (by norm_num),
      hpi (-Real.pi - 2 * Real.pi) (-3) (-1) (by push_cast; ring) (by norm_num),
      hpi (-Real.pi - 2 * 0) (-1) (-1) (by push_cast; ring) (by norm_num),
      hpi (-Real.pi + 2 * (Real.pi + 0)) 1 (-1) (by push_cast; ring) (by norm_num),
      hpi (-Real.pi + Real.pi) 0 1 (by push_cast; ring) (by norm_num),
      hpi (-Real.pi + 0) (-1) (-1) (by push_cast; ring) (by norm_num),
      hpi (-Real.pi - Real.pi - 0) (-2) 1 (by push_cast; ring) (by norm_num)]
    simp only [one_smul, neg_one_smul, neg_one_mul]
    have h1 (idx : Fin 56) (h : isSpin12Blk24 idx = true) :
        (Matrix.diagonal (fun i : Fin 56 => if isSpin12Blk24 i then (-1 : ℂ) else 1) *ᵥ (Pi.single j (1 : ℂ) : Vec56C)) idx = -((Pi.single j (1 : ℂ) : Vec56C) idx) := by
      rw [Matrix.mulVec_diagonal, h]; simp
    have h0 (idx : Fin 56) (h : isSpin12Blk24 idx = false) :
        (Matrix.diagonal (fun i : Fin 56 => if isSpin12Blk24 i then (-1 : ℂ) else 1) *ᵥ (Pi.single j (1 : ℂ) : Vec56C)) idx = (Pi.single j (1 : ℂ) : Vec56C) idx := by
      rw [Matrix.mulVec_diagonal, h]; simp
    refine Prod.ext (by simp only [toFreud56, freudEquiv, Equiv.coe_fn_mk]; exact h1 0 (by decide))
      (Prod.ext (albertC_ext ?_) (Prod.ext (albertC_ext ?_) (by simp only [toFreud56, freudEquiv, Equiv.coe_fn_mk]; exact h1 55 (by decide))))
    · rw [toAlbertC_ofAlbertC]
      refine Prod.ext (funext fun k => by fin_cases k <;> (simp only [toFreud56, toAlbertC, freudEquiv, albertEquiv, Equiv.coe_fn_mk]; exact h1 _ (by decide)))
        (Prod.ext (funext fun i => by fin_cases i <;> (simp only [toFreud56, toAlbertC, freudEquiv, albertEquiv, Equiv.coe_fn_mk]; exact h0 _ (by decide)))
          (Prod.ext (funext fun i => by fin_cases i <;> (simp only [toFreud56, toAlbertC, freudEquiv, albertEquiv, Equiv.coe_fn_mk, Pi.neg_apply]; exact h1 _ (by decide)))
            (funext fun i => by fin_cases i <;> (simp only [toFreud56, toAlbertC, freudEquiv, albertEquiv, Equiv.coe_fn_mk]; exact h0 _ (by decide)))))
    · rw [toAlbertC_ofAlbertC]
      refine Prod.ext (funext fun k => by fin_cases k <;> (simp only [toFreud56, toAlbertC, freudEquiv, albertEquiv, Equiv.coe_fn_mk]; exact h1 _ (by decide)))
        (Prod.ext (funext fun i => by fin_cases i <;> (simp only [toFreud56, toAlbertC, freudEquiv, albertEquiv, Equiv.coe_fn_mk]; exact h0 _ (by decide)))
          (Prod.ext (funext fun i => by fin_cases i <;> (simp only [toFreud56, toAlbertC, freudEquiv, albertEquiv, Equiv.coe_fn_mk, Pi.neg_apply]; exact h1 _ (by decide)))
            (funext fun i => by fin_cases i <;> (simp only [toFreud56, toAlbertC, freudEquiv, albertEquiv, Equiv.coe_fn_mk]; exact h0 _ (by decide)))))
  refine ⟨hEq1, hEq1.trans ?_⟩
  have hA : e7AngleToTorus ![0, 0, 0, 0, 0, 0, Real.pi] = (-(Real.pi / 3), -(Real.pi / 3), 2 * Real.pi / 3, 0) :=
    Prod.ext (by simp [e7AngleToTorus]) (Prod.ext (by simp [e7AngleToTorus, e6AngleToTorus]; ring)
      (Prod.ext (by simp [e7AngleToTorus, e6AngleToTorus]; ring) (funext fun k => by fin_cases k <;> (simp [e7AngleToTorus, e6AngleToTorus]; ring))))
  have hdiff : e7Torus (4 * Real.pi / 3) (4 * Real.pi / 3) (-(2 * Real.pi / 3)) 0 = 1 := Subtype.ext <| Subtype.ext <| by
    rw [show (1 : CompactE7).1.1 = (1 : ℂ) • (1 : Mat56C) by simp]
    exact e7Torus_eq_scalar _ _ _ _ 1 (by simp)
      (hpi _ (-4) 1 (by push_cast; ring) (by norm_num)) (hpi _ 4 1 (by push_cast; ring) (by norm_num))
      (hpi _ 0 1 (by push_cast; ring) (by norm_num)) (hpi _ 0 1 (by push_cast; ring) (by norm_num))
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang1]) (fun _ => by simp), by rw [hpi _ 0 1 (by push_cast; ring) (by norm_num), mul_one], by simp⟩
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang2]) (fun _ => by simp), by rw [hpi _ 2 1 (by push_cast; ring) (by norm_num), mul_one], by simp⟩
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang3]) (fun _ => by simp), by rw [hpi _ 2 1 (by push_cast; ring) (by norm_num), mul_one], by simp⟩
  have hmul := e7TorusHom.map_mul (Multiplicative.ofAdd (4 * Real.pi / 3, 4 * Real.pi / 3, -(2 * Real.pi / 3), (0 : Fin 4 → ℝ)))
    (Multiplicative.ofAdd (-(Real.pi / 3), -(Real.pi / 3), 2 * Real.pi / 3, (0 : Fin 4 → ℝ)))
  change e7Torus (4 * Real.pi / 3 + -(Real.pi / 3)) (4 * Real.pi / 3 + -(Real.pi / 3)) (-(2 * Real.pi / 3) + 2 * Real.pi / 3) (0 + 0) =
    e7Torus (4 * Real.pi / 3) (4 * Real.pi / 3) (-(2 * Real.pi / 3)) 0 * e7Torus (-(Real.pi / 3)) (-(Real.pi / 3)) (2 * Real.pi / 3) 0 at hmul
  rw [hdiff, one_mul, show 4 * Real.pi / 3 + -(Real.pi / 3) = Real.pi by ring, show -(2 * Real.pi / 3) + 2 * Real.pi / 3 = 0 by ring, add_zero] at hmul
  unfold e7TorusAngle; rw [hA]; exact hmul

theorem e7Spin12SU2Inv_props :
    e7Spin12SU2Inv ^ 2 = 1 ∧ e7Spin12SU2Inv ≠ 1 ∧ e7Spin12SU2Inv ≠ CompactE7Group.e7NegOne ∧
    e7Spin12SU2Inv ∉ Subgroup.center CompactE7 ∧ e7Spin12SU2Inv.1.1.trace = 8 ∧
    (Finset.univ.filter fun i : Fin 56 => isSpin12Blk24 i = true).card = 24 ∧
    (Finset.univ.filter fun i : Fin 56 => isSpin12Blk24 i = false).card = 32 := by
  have hsq : e7Spin12SU2Inv ^ 2 = 1 := Subtype.ext <| Subtype.ext <| by
    rw [pow_two]; change e7Spin12SU2Inv.1.1 * e7Spin12SU2Inv.1.1 = 1
    rw [e7Spin12SU2Inv_diag, Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; cases isSpin12Blk24 i <;> simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hne1 : e7Spin12SU2Inv ≠ 1 := fun h => by
    have h0 := congrFun (congrFun (congrArg (fun f : CompactE7 => f.1.1) h) 0) 0
    rw [e7Spin12SU2Inv_diag] at h0; simp [isSpin12Blk24] at h0; norm_num at h0
  have hnem1 : e7Spin12SU2Inv ≠ CompactE7Group.e7NegOne := fun h => by
    have h4 := congrFun (congrFun (congrArg (fun f : CompactE7 => f.1.1) h) 4) 4
    rw [e7Spin12SU2Inv_diag] at h4; change (if isSpin12Blk24 4 then (-1 : ℂ) else 1) = (-(1 : Mat56C)) 4 4 at h4
    simp [isSpin12Blk24] at h4; norm_num at h4
  have hc24 : (Finset.univ.filter fun i : Fin 56 => isSpin12Blk24 i = true).card = 24 := by decide
  have hc32 : (Finset.univ.filter fun i : Fin 56 => isSpin12Blk24 i = false).card = 32 := by decide
  have htr : e7Spin12SU2Inv.1.1.trace = 8 := by
    rw [e7Spin12SU2Inv_diag, Matrix.trace_diagonal,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 56 => isSpin12Blk24 i = true)]
    have hL : ∑ i ∈ Finset.univ.filter (fun i : Fin 56 => isSpin12Blk24 i = true), (if isSpin12Blk24 i = true then (-1 : ℂ) else 1) = -24 := by
      rw [Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2, Finset.sum_const, hc24]; norm_num
    have hR : ∑ i ∈ Finset.univ.filter (fun i : Fin 56 => ¬isSpin12Blk24 i = true), (if isSpin12Blk24 i = true then (-1 : ℂ) else 1) = 32 := by
      rw [Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2, Finset.sum_const,
        show (Finset.univ.filter fun i : Fin 56 => ¬isSpin12Blk24 i = true) = Finset.univ.filter (fun i : Fin 56 => isSpin12Blk24 i = false) by ext i; simp, hc32]
      norm_num
    rw [hL, hR]; norm_num
  exact ⟨hsq, hne1, hnem1, fun hc => (compactE7_center_eq_pair e7Spin12SU2Inv hc).elim hne1 hnem1, htr, hc24, hc32⟩

/-- Exact centralizer subgroup `(Spin(12) × SU(2)) / ℤ₂ ⊂ CompactE7` of `e7Spin12SU2Inv`. -/
def E7Spin12SU2Subgroup : Subgroup CompactE7 where
  carrier := { g | g * e7Spin12SU2Inv = e7Spin12SU2Inv * g }
  one_mem' := by simp
  mul_mem' {a b} ha hb := show (a * b) * _ = _ * (a * b) by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  inv_mem' {a} ha := show a⁻¹ * _ = _ * a⁻¹ by have h := congrArg (fun x => a⁻¹ * x * a⁻¹) ha.symm; simpa [mul_assoc] using h

lemma e7Spin12SU2_entry_zero (g : E7Spin12SU2Subgroup) {i j : Fin 56} (h : isSpin12Blk24 i ≠ isSpin12Blk24 j) :
    g.1.1.1 i j = 0 := by
  have hc := congrFun (congrFun (congrArg (fun f : CompactE7 => f.1.1) g.2) i) j
  change (g.1.1.1 * e7Spin12SU2Inv.1.1) i j = (e7Spin12SU2Inv.1.1 * g.1.1.1) i j at hc
  rw [e7Spin12SU2Inv_diag, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
  cases hi : isSpin12Blk24 i <;> cases hj : isSpin12Blk24 j <;> simp [hi, hj] at h hc
  · exact (mul_eq_zero.mp (by linear_combination -hc : (2 : ℂ) * g.1.1.1 i j = 0)).resolve_left (by norm_num)
  · exact (mul_eq_zero.mp (by linear_combination hc : (2 : ℂ) * g.1.1.1 i j = 0)).resolve_left (by norm_num)

private def e7Blk24List : List (Fin 56) := (List.finRange 56).filter fun i => isSpin12Blk24 i
private def e7Blk32List : List (Fin 56) := (List.finRange 56).filter fun i => !isSpin12Blk24 i
def e7Blk24Idx (i : Fin 24) : Fin 56 := e7Blk24List.get ⟨i.1, by rw [show e7Blk24List.length = 24 by decide]; exact i.2⟩
def e7Blk32Idx (i : Fin 32) : Fin 56 := e7Blk32List.get ⟨i.1, by rw [show e7Blk32List.length = 32 by decide]; exact i.2⟩

private lemma e7Blk24Idx_inj : Function.Injective e7Blk24Idx := by decide
private lemma e7Blk32Idx_inj : Function.Injective e7Blk32Idx := by decide
private lemma e7Blk24Idx_true (i : Fin 24) : isSpin12Blk24 (e7Blk24Idx i) = true := by revert i; decide
private lemma e7Blk32Idx_false (i : Fin 32) : isSpin12Blk24 (e7Blk32Idx i) = false := by revert i; decide
private lemma e7Blk24_cover (k : Fin 56) (hk : isSpin12Blk24 k = true) : ∃ i : Fin 24, e7Blk24Idx i = k := by revert k hk; decide
private lemma e7Blk32_cover (k : Fin 56) (hk : isSpin12Blk24 k = false) : ∃ i : Fin 32, e7Blk32Idx i = k := by revert k hk; decide

private lemma sum_e7Blk24 (g : E7Spin12SU2Subgroup) (i : Fin 24) (f : Fin 56 → ℂ) :
    ∑ k : Fin 56, g.1.1.1 (e7Blk24Idx i) k * f k = ∑ k : Fin 24, g.1.1.1 (e7Blk24Idx i) (e7Blk24Idx k) * f (e7Blk24Idx k) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e7Blk24Idx Finset.univ))]
  · exact Finset.sum_image fun _ _ _ _ h => e7Blk24Idx_inj h
  · intro k _ hk
    have hfalse : isSpin12Blk24 k = false := by
      cases h : isSpin12Blk24 k; rfl
      obtain ⟨m, hm⟩ := e7Blk24_cover k h; exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm⟩) hk
    rw [e7Spin12SU2_entry_zero g (by rw [e7Blk24Idx_true, hfalse]; decide), zero_mul]

private lemma sum_e7Blk32 (g : E7Spin12SU2Subgroup) (i : Fin 32) (f : Fin 56 → ℂ) :
    ∑ k : Fin 56, g.1.1.1 (e7Blk32Idx i) k * f k = ∑ k : Fin 32, g.1.1.1 (e7Blk32Idx i) (e7Blk32Idx k) * f (e7Blk32Idx k) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e7Blk32Idx Finset.univ))]
  · exact Finset.sum_image fun _ _ _ _ h => e7Blk32Idx_inj h
  · intro k _ hk
    have htrue : isSpin12Blk24 k = true := by
      cases h : isSpin12Blk24 k
      · obtain ⟨m, hm⟩ := e7Blk32_cover k h; exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hm⟩) hk
      · rfl
    rw [e7Spin12SU2_entry_zero g (by rw [e7Blk32Idx_false, htrue]; decide), zero_mul]

/-- Concrete block-diagonal unitary homomorphisms `E7Spin12SU2Subgroup →* U(24) × U(32)` (`(12, 2) ⊕ (32, 1)`). -/
def e7Spin12ToU24 : E7Spin12SU2Subgroup →* Matrix.unitaryGroup (Fin 24) ℂ where
  toFun g := ⟨Matrix.of fun i j => g.1.1.1 (e7Blk24Idx i) (e7Blk24Idx j), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    have hij := congrFun (congrFun (unit56_mul_h g.1.1) (e7Blk24Idx i)) (e7Blk24Idx j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] at hij ⊢
    rw [sum_e7Blk24 g i] at hij; simpa [e7Blk24Idx_inj.eq_iff] using hij⟩
  map_one' := Subtype.ext <| by ext i j; simp [Matrix.one_apply, e7Blk24Idx_inj.eq_iff]
  map_mul' g h := Subtype.ext <| by ext i j; change (g.1.1.1 * h.1.1.1) (e7Blk24Idx i) (e7Blk24Idx j) = _; rw [Matrix.mul_apply, sum_e7Blk24 g i]; rfl

def e7Spin12ToU32 : E7Spin12SU2Subgroup →* Matrix.unitaryGroup (Fin 32) ℂ where
  toFun g := ⟨Matrix.of fun i j => g.1.1.1 (e7Blk32Idx i) (e7Blk32Idx j), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    have hij := congrFun (congrFun (unit56_mul_h g.1.1) (e7Blk32Idx i)) (e7Blk32Idx j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] at hij ⊢
    rw [sum_e7Blk32 g i] at hij; simpa [e7Blk32Idx_inj.eq_iff] using hij⟩
  map_one' := Subtype.ext <| by ext i j; simp [Matrix.one_apply, e7Blk32Idx_inj.eq_iff]
  map_mul' g h := Subtype.ext <| by ext i j; change (g.1.1.1 * h.1.1.1) (e7Blk32Idx i) (e7Blk32Idx j) = _; rw [Matrix.mul_apply, sum_e7Blk32 g i]; rfl

theorem e7Spin12SU2_trace_branching (g : E7Spin12SU2Subgroup) :
    g.1.1.1.trace = (e7Spin12ToU24 g).1.trace + (e7Spin12ToU32 g).1.trace := by
  have he : Function.Bijective (fun s : Fin 24 ⊕ Fin 32 => Sum.elim e7Blk24Idx e7Blk32Idx s) := ⟨by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (e7Blk24Idx_inj h)
    · exfalso; have h1 := congrArg isSpin12Blk24 h; simp only [Sum.elim_inl, Sum.elim_inr, e7Blk24Idx_true, e7Blk32Idx_false] at h1; exact Bool.noConfusion h1
    · exfalso; have h1 := congrArg isSpin12Blk24 h; simp only [Sum.elim_inl, Sum.elim_inr, e7Blk32Idx_false, e7Blk24Idx_true] at h1; exact Bool.noConfusion h1
    · exact congrArg Sum.inr (e7Blk32Idx_inj h),
    fun k => by
      cases hk : isSpin12Blk24 k
      · obtain ⟨i, hi⟩ := e7Blk32_cover k hk; exact ⟨Sum.inr i, hi⟩
      · obtain ⟨i, hi⟩ := e7Blk24_cover k hk; exact ⟨Sum.inl i, hi⟩⟩
  let eqv : Fin 24 ⊕ Fin 32 ≃ Fin 56 := Equiv.ofBijective _ he
  change ∑ idx : Fin 56, g.1.1.1 idx idx = _
  rw [← Equiv.sum_comp eqv]; simp only [Fintype.sum_sum_type, eqv, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr]; rfl

/-- `E7Spin12SU2Subgroup` contains the entire rank-7 maximal torus `T⁷` and the non-torus reflection `e7SeventhRefl`. -/
theorem e7TorusAngle_mem_e7Spin12SU2 (ψ : Fin 7 → ℝ) : e7TorusAngle ψ ∈ E7Spin12SU2Subgroup := by
  change e7TorusAngle ψ * e7Spin12SU2Inv = e7Spin12SU2Inv * e7TorusAngle ψ
  rw [e7Spin12SU2Inv_eq_torus.1]; unfold e7TorusAngle; dsimp only
  set p := e7AngleToTorus ψ
  have h1 := e7TorusHom.map_mul (Multiplicative.ofAdd p) (Multiplicative.ofAdd (Real.pi, Real.pi, (0 : ℝ), (0 : Fin 4 → ℝ)))
  have h2 := e7TorusHom.map_mul (Multiplicative.ofAdd (Real.pi, Real.pi, (0 : ℝ), (0 : Fin 4 → ℝ))) (Multiplicative.ofAdd p)
  change e7Torus (p.1 + Real.pi) (p.2.1 + Real.pi) (p.2.2.1 + 0) (p.2.2.2 + 0) = e7Torus p.1 p.2.1 p.2.2.1 p.2.2.2 * e7Torus Real.pi Real.pi 0 0 at h1
  change e7Torus (Real.pi + p.1) (Real.pi + p.2.1) (0 + p.2.2.1) (0 + p.2.2.2) = e7Torus Real.pi Real.pi 0 0 * e7Torus p.1 p.2.1 p.2.2.1 p.2.2.2 at h2
  rw [← h1, ← h2, add_comm p.1, add_comm p.2.1, add_zero, zero_add, add_zero, zero_add]

theorem e7SeventhRefl_mem_e7Spin12SU2 : e7SeventhRefl ∈ E7Spin12SU2Subgroup := by
  change e7SeventhRefl * e7SeventhRefl ^ 2 = e7SeventhRefl ^ 2 * e7SeventhRefl; rw [pow_two]; group

/-- Concrete `(Spin(12) × SU(2)) / ℤ₂` rank-7 maximal torus inside `CompactE7`. -/
def e7Spin12SU2Torus (η : Fin 6 → ℝ) (τ : ℝ) : CompactE7 :=
  e7Torus ((η 5 - τ) / 3) ((3 * η 4 - η 5 - 2 * τ) / 6) ((η 5 + 2 * τ) / 3)
    ![(η 0 - η 1 - η 2 - η 3) / 2, (η 0 + η 1 - η 2 - η 3) / 2,
      (η 0 - η 1 + η 2 - η 3) / 2, (η 0 - η 1 - η 2 + η 3) / 2]

def spin12OddSigns : Finset (Fin 6 → Bool) :=
  Finset.univ.filter fun ε => Odd (Finset.univ.filter fun j : Fin 6 => ε j = true).card

private def spin12OddList : List (Fin 6 → Bool) :=
  [![false, false, false, false, false, true], ![false, false, false, false, true, false],
   ![false, false, false, true, false, false], ![false, false, false, true, true, true],
   ![false, false, true, false, false, false], ![false, false, true, false, true, true],
   ![false, false, true, true, false, true], ![false, false, true, true, true, false],
   ![false, true, false, false, false, false], ![false, true, false, false, true, true],
   ![false, true, false, true, false, true], ![false, true, false, true, true, false],
   ![false, true, true, false, false, true], ![false, true, true, false, true, false],
   ![false, true, true, true, false, false], ![false, true, true, true, true, true],
   ![true, false, false, false, false, false], ![true, false, false, false, true, true],
   ![true, false, false, true, false, true], ![true, false, false, true, true, false],
   ![true, false, true, false, false, true], ![true, false, true, false, true, false],
   ![true, false, true, true, false, false], ![true, false, true, true, true, true],
   ![true, true, false, false, false, true], ![true, true, false, false, true, false],
   ![true, true, false, true, false, false], ![true, true, false, true, true, true],
   ![true, true, true, false, false, false], ![true, true, true, false, true, true],
   ![true, true, true, true, false, true], ![true, true, true, true, true, false]]

private lemma spin12OddSigns_eq : spin12OddSigns = spin12OddList.toFinset := by decide
lemma card_spin12OddSigns : spin12OddSigns.card = 32 := by decide

/-- **Exact `(Spin(12) × SU(2)) / ℤ₂` Torus Character Branching (`56 = (12, 2) ⊕ (32, 1)`).** -/
theorem e7Spin12SU2Torus_trace_branching (η : Fin 6 → ℝ) (τ : ℝ) :
    (e7Spin12SU2Torus η τ).1.1.trace =
      2 * (Real.cos τ : ℂ) * (∑ j : Fin 6, 2 * (Real.cos (η j) : ℂ)) +
      ∑ ε ∈ spin12OddSigns, phaseC ((∑ j : Fin 6, (if ε j then (-1 : ℝ) else 1) * η j) / 2) := by
  have hcos : 2 * (Real.cos τ : ℂ) * (∑ j : Fin 6, 2 * (Real.cos (η j) : ℂ)) =
      ∑ j : Fin 6, (phaseC (τ + η j) + phaseC (τ - η j) + phaseC (-τ + η j) + phaseC (-τ - η j)) := by
    rw [← phaseC_add_neg τ, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← phaseC_add_neg (η j)]; simp only [add_mul, mul_add, ← phaseC_add, sub_eq_add_neg]; ring
  rw [hcos, spin12OddSigns_eq, List.sum_toFinset _ (by decide), e7Spin12SU2Torus, e7Torus_trace_56,
    e6ChargeConj_trace, e6Torus_trace_27]
  simp only [spin12OddList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    star_add, ← phaseC_neg, Fin.sum_univ_four, Fin.sum_univ_six,
    f4Ang1, f4Ang2, f4Ang3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, mul_add, ← phaseC_add]
  have hp {x y : ℝ} (h : x = y) : phaseC x = phaseC y := congrArg phaseC h
  rw [
    hp (by ring : -3 * ((η 5 - τ) / 3) = τ - η 5), hp (by ring : 3 * ((η 5 - τ) / 3) = -τ + η 5),
    hp (by ring : (η 5 - τ) / 3 + 2 * ((3 * η 4 - η 5 - 2 * τ) / 6) = -τ + η 4), hp (by ring : (η 5 - τ) / 3 + 2 * ((η 5 + 2 * τ) / 3) = τ + η 5),
    hp (by ring : (η 5 - τ) / 3 + (-2 * ((3 * η 4 - η 5 - 2 * τ) / 6) + -2 * ((η 5 + 2 * τ) / 3)) = -τ - η 4),
    hp (by ring : -((η 5 - τ) / 3) + -(2 * ((3 * η 4 - η 5 - 2 * τ) / 6)) = τ - η 4), hp (by ring : -((η 5 - τ) / 3) + -(2 * ((η 5 + 2 * τ) / 3)) = -τ - η 5),
    hp (by ring : -((η 5 - τ) / 3) + -(-2 * ((3 * η 4 - η 5 - 2 * τ) / 6) + -2 * ((η 5 + 2 * τ) / 3)) = τ + η 4),
    hp (by ring : (η 5 - τ) / 3 + (-((η 5 + 2 * τ) / 3) + (-((η 0 - η 1 - η 2 - η 3) / 2) + (η 0 + η 1 - η 2 - η 3) / 2 + (η 0 - η 1 + η 2 - η 3) / 2 + (η 0 - η 1 - η 2 + η 3) / 2)) = -τ + η 0),
    hp (by ring : (η 5 - τ) / 3 + (-((η 5 + 2 * τ) / 3) + -(-((η 0 - η 1 - η 2 - η 3) / 2) + (η 0 + η 1 - η 2 - η 3) / 2 + (η 0 - η 1 + η 2 - η 3) / 2 + (η 0 - η 1 - η 2 + η 3) / 2)) = -τ - η 0),
    hp (by ring : (η 5 - τ) / 3 + (-((η 5 + 2 * τ) / 3) + ((η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = -τ + η 1),
    hp (by ring : (η 5 - τ) / 3 + (-((η 5 + 2 * τ) / 3) + -((η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = -τ - η 1),
    hp (by ring : (η 5 - τ) / 3 + (-((η 5 + 2 * τ) / 3) + ((η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = -τ + η 2),
    hp (by ring : (η 5 - τ) / 3 + (-((η 5 + 2 * τ) / 3) + -((η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = -τ - η 2),
    hp (by ring : (η 5 - τ) / 3 + (-((η 5 + 2 * τ) / 3) + ((η 0 - η 1 - η 2 + η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = -τ + η 3),
    hp (by ring : (η 5 - τ) / 3 + (-((η 5 + 2 * τ) / 3) + -((η 0 - η 1 - η 2 + η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = -τ - η 3),
    hp (by ring : -((η 5 - τ) / 3) + -(-((η 5 + 2 * τ) / 3) + (-((η 0 - η 1 - η 2 - η 3) / 2) + (η 0 + η 1 - η 2 - η 3) / 2 + (η 0 - η 1 + η 2 - η 3) / 2 + (η 0 - η 1 - η 2 + η 3) / 2)) = τ - η 0),
    hp (by ring : -((η 5 - τ) / 3) + -(-((η 5 + 2 * τ) / 3) + -(-((η 0 - η 1 - η 2 - η 3) / 2) + (η 0 + η 1 - η 2 - η 3) / 2 + (η 0 - η 1 + η 2 - η 3) / 2 + (η 0 - η 1 - η 2 + η 3) / 2)) = τ + η 0),
    hp (by ring : -((η 5 - τ) / 3) + -(-((η 5 + 2 * τ) / 3) + ((η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = τ - η 1),
    hp (by ring : -((η 5 - τ) / 3) + -(-((η 5 + 2 * τ) / 3) + -((η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = τ + η 1),
    hp (by ring : -((η 5 - τ) / 3) + -(-((η 5 + 2 * τ) / 3) + ((η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = τ - η 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((η 5 + 2 * τ) / 3) + -((η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = τ + η 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((η 5 + 2 * τ) / 3) + ((η 0 - η 1 - η 2 + η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = τ - η 3),
    hp (by ring : -((η 5 - τ) / 3) + -(-((η 5 + 2 * τ) / 3) + -((η 0 - η 1 - η 2 + η 3) / 2 - (η 0 - η 1 - η 2 - η 3) / 2)) = τ + η 3),
    hp (by ring : (η 5 - τ) / 3 + (-((3 * η 4 - η 5 - 2 * τ) / 6) + (2 * ((η 0 - η 1 - η 2 - η 3) / 2) - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (-η 0 + -η 1 + -η 2 + -η 3 + -η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + (-((3 * η 4 - η 5 - 2 * τ) / 6) + -(2 * ((η 0 - η 1 - η 2 - η 3) / 2) - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (η 0 + η 1 + η 2 + η 3 + -η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + (-((3 * η 4 - η 5 - 2 * τ) / 6) + (η 0 + η 1 - η 2 - η 3) / 2) = (η 0 + η 1 + -η 2 + -η 3 + -η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + (-((3 * η 4 - η 5 - 2 * τ) / 6) + -((η 0 + η 1 - η 2 - η 3) / 2)) = (-η 0 + -η 1 + η 2 + η 3 + -η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + (-((3 * η 4 - η 5 - 2 * τ) / 6) + (η 0 - η 1 + η 2 - η 3) / 2) = (η 0 + -η 1 + η 2 + -η 3 + -η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + (-((3 * η 4 - η 5 - 2 * τ) / 6) + -((η 0 - η 1 + η 2 - η 3) / 2)) = (-η 0 + η 1 + -η 2 + η 3 + -η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + (-((3 * η 4 - η 5 - 2 * τ) / 6) + (η 0 - η 1 - η 2 + η 3) / 2) = (η 0 + -η 1 + -η 2 + η 3 + -η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + (-((3 * η 4 - η 5 - 2 * τ) / 6) + -((η 0 - η 1 - η 2 + η 3) / 2)) = (-η 0 + η 1 + η 2 + -η 3 + -η 4 + η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((3 * η 4 - η 5 - 2 * τ) / 6) + (2 * ((η 0 - η 1 - η 2 - η 3) / 2) - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (η 0 + η 1 + η 2 + η 3 + η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((3 * η 4 - η 5 - 2 * τ) / 6) + -(2 * ((η 0 - η 1 - η 2 - η 3) / 2) - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (-η 0 + -η 1 + -η 2 + -η 3 + η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((3 * η 4 - η 5 - 2 * τ) / 6) + (η 0 + η 1 - η 2 - η 3) / 2) = (-η 0 + -η 1 + η 2 + η 3 + η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((3 * η 4 - η 5 - 2 * τ) / 6) + -((η 0 + η 1 - η 2 - η 3) / 2)) = (η 0 + η 1 + -η 2 + -η 3 + η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((3 * η 4 - η 5 - 2 * τ) / 6) + (η 0 - η 1 + η 2 - η 3) / 2) = (-η 0 + η 1 + -η 2 + η 3 + η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((3 * η 4 - η 5 - 2 * τ) / 6) + -((η 0 - η 1 + η 2 - η 3) / 2)) = (η 0 + -η 1 + η 2 + -η 3 + η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((3 * η 4 - η 5 - 2 * τ) / 6) + (η 0 - η 1 - η 2 + η 3) / 2) = (-η 0 + η 1 + η 2 + -η 3 + η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -(-((3 * η 4 - η 5 - 2 * τ) / 6) + -((η 0 - η 1 - η 2 + η 3) / 2)) = (η 0 + -η 1 + -η 2 + η 3 + η 4 + -η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + ((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + -((η 0 - η 1 - η 2 - η 3) / 2)) = (-η 0 + η 1 + η 2 + η 3 + η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + ((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + - -((η 0 - η 1 - η 2 - η 3) / 2)) = (η 0 + -η 1 + -η 2 + -η 3 + η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + ((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + ((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (-η 0 + η 1 + -η 2 + -η 3 + η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + ((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + -((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (η 0 + -η 1 + η 2 + η 3 + η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + ((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + ((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (-η 0 + -η 1 + η 2 + -η 3 + η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + ((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + -((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (η 0 + η 1 + -η 2 + η 3 + η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + ((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + ((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2)) = (-η 0 + -η 1 + -η 2 + η 3 + η 4 + η 5) / 2),
    hp (by ring : (η 5 - τ) / 3 + ((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + -((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2)) = (η 0 + η 1 + η 2 + -η 3 + η 4 + η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + -((η 0 - η 1 - η 2 - η 3) / 2)) = (η 0 + -η 1 + -η 2 + -η 3 + -η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + - -((η 0 - η 1 - η 2 - η 3) / 2)) = (-η 0 + η 1 + η 2 + η 3 + -η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + ((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (η 0 + -η 1 + η 2 + η 3 + -η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + -((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (-η 0 + η 1 + -η 2 + -η 3 + -η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + ((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (η 0 + η 1 + -η 2 + η 3 + -η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + -((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 - η 2 + η 3) / 2)) = (-η 0 + -η 1 + η 2 + -η 3 + -η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + ((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2)) = (η 0 + η 1 + η 2 + -η 3 + -η 4 + -η 5) / 2),
    hp (by ring : -((η 5 - τ) / 3) + -((3 * η 4 - η 5 - 2 * τ) / 6 + (η 5 + 2 * τ) / 3 + -((η 0 - η 1 - η 2 - η 3) / 2 - (η 0 + η 1 - η 2 - η 3) / 2 - (η 0 - η 1 + η 2 - η 3) / 2)) = (-η 0 + -η 1 + -η 2 + η 3 + -η 4 + -η 5) / 2)]; abel

/-- Exact `(Spin(12) × SU(2)) / ℤ₂` global witnesses: involution, `ℤ₂` kernel, and `Z(E₇)`. -/
theorem e7Spin12SU2Torus_global_witnesses :
    e7Spin12SU2Torus 0 Real.pi = e7Spin12SU2Inv ∧
    e7Spin12SU2Torus ![Real.pi, Real.pi, Real.pi, Real.pi, Real.pi, Real.pi] Real.pi = 1 ∧
    e7Spin12SU2Torus ![0, 0, 0, 0, 2 * Real.pi, 0] Real.pi = CompactE7Group.e7NegOne := by
  have hp (r : ℝ) (k : ℤ) (c : ℂ) (hr : r = k * Real.pi) (hc : (-1 : ℂ) ^ k = c) : phaseC r = c := by rw [hr, phaseC_int_pi, hc]
  refine ⟨?_, Subtype.ext <| Subtype.ext ?_, Subtype.ext <| Subtype.ext ?_⟩
  · rw [e7Spin12SU2Inv_eq_torus.2]; unfold e7Spin12SU2Torus e7TorusAngle
    have hA : e7AngleToTorus ![0, 0, 0, 0, 0, 0, Real.pi] = (-(Real.pi / 3), -(Real.pi / 3), 2 * Real.pi / 3, 0) :=
      Prod.ext (by simp [e7AngleToTorus]) (Prod.ext (by simp [e7AngleToTorus, e6AngleToTorus]; ring)
        (Prod.ext (by simp [e7AngleToTorus, e6AngleToTorus]; ring) (funext fun k => by fin_cases k <;> (simp [e7AngleToTorus, e6AngleToTorus]; ring))))
    rw [hA]; congr 1
    · simp; ring
    · simp; ring
    · simp
    · ext k; fin_cases k <;> simp
  · rw [show (1 : CompactE7).1.1 = (1 : ℂ) • (1 : Mat56C) by simp]
    unfold e7Spin12SU2Torus; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact e7Torus_eq_scalar _ _ _ _ 1 (by simp)
      (hp _ 0 1 (by push_cast; ring) (by norm_num)) (hp _ 0 1 (by push_cast; ring) (by norm_num))
      (hp _ 2 1 (by push_cast; ring) (by norm_num)) (hp _ (-2) 1 (by push_cast; ring) (by norm_num))
      ⟨1, rot8Mat_int_pi _ ![-2, 0, 0, 0] 1 (fun i => by fin_cases i <;> (simp [f4Ang1]; try ring)) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ 0 1 (by push_cast; ring) (by norm_num), mul_one], by simp⟩
      ⟨-1, rot8Mat_int_pi _ ![1, 1, 1, 1] (-1) (fun i => by fin_cases i <;> (simp [f4Ang2]; ring)) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ (-1) (-1) (by push_cast; ring) (by norm_num)]; ring, by simp⟩
      ⟨-1, rot8Mat_int_pi _ ![1, -1, -1, -1] (-1) (fun i => by fin_cases i <;> (simp [f4Ang3]; ring)) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ 1 (-1) (by push_cast; ring) (by norm_num)]; ring, by simp⟩
  · rw [show CompactE7Group.e7NegOne.1.1 = (-1 : ℂ) • (1 : Mat56C) by change -(1 : Mat56C) = _; simp]
    unfold e7Spin12SU2Torus; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact e7Torus_eq_scalar _ _ _ _ (-1) (by simp)
      (hp _ 1 (-1) (by push_cast; ring) (by norm_num)) (hp _ 1 (-1) (by push_cast; ring) (by norm_num))
      (hp _ 1 (-1) (by push_cast; ring) (by norm_num)) (hp _ (-3) (-1) (by push_cast; ring) (by norm_num))
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang1]) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ (-1) (-1) (by push_cast; ring) (by norm_num), mul_one], by simp⟩
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang2]) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ (-1) (-1) (by push_cast; ring) (by norm_num), mul_one], by simp⟩
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang3]) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ 1 (-1) (by push_cast; ring) (by norm_num), mul_one], by simp⟩

/-! ### 2. Concrete `SU(8) / ℤ₂` Torus Branching (`56 = 28 ⊕ 28̄`) on `T⁷` -/

/-- Rank-7 `SU(8) / ℤ₂` maximal torus inside `CompactE7` (`∑ lam = 0`), branching as `56 = 28 ⊕ 28̄`. -/
def e7SU8Torus (lam : Fin 8 → ℝ) : CompactE7 :=
  let t := (lam 6 + lam 7) / 2
  e7Spin12SU2Torus ![-(lam 0 + t), lam 1 + t, lam 2 + t, lam 3 + t, lam 4 + t, lam 5 + t] ((lam 6 - lam 7) / 2)

def su8Pairs28 : Finset (Fin 8 × Fin 8) := Finset.univ.filter fun p => p.1 < p.2
lemma card_su8Pairs28 : su8Pairs28.card = 28 := by decide

/-- **Exact `SU(8) / ℤ₂` Torus Character Branching (`56 = 28 ⊕ 28̄`):** `Tr₅₆ = ∑_{i < j} 2 cos(λ_i + λ_j)`. -/
theorem e7SU8Torus_trace_branching (lam : Fin 8 → ℝ) (hsum : ∑ i : Fin 8, lam i = 0) :
    (e7SU8Torus lam).1.1.trace = ∑ p ∈ su8Pairs28, 2 * (Real.cos (lam p.1 + lam p.2) : ℂ) := by
  have hs8 : lam 0 + lam 1 + lam 2 + lam 3 + lam 4 + lam 5 + lam 6 + lam 7 = 0 := by simpa [Fin.sum_univ_eight] using hsum
  have hpairs : su8Pairs28 =
      ((0, 1) :: (0, 2) :: (0, 3) :: (0, 4) :: (0, 5) :: (0, 6) :: (0, 7) :: (1, 2) :: (1, 3) :: (1, 4) ::
       (1, 5) :: (1, 6) :: (1, 7) :: (2, 3) :: (2, 4) :: (2, 5) :: (2, 6) :: (2, 7) :: (3, 4) :: (3, 5) ::
       (3, 6) :: (3, 7) :: (4, 5) :: (4, 6) :: (4, 7) :: (5, 6) :: (5, 7) :: (6, 7) :: []).toFinset := by decide
  rw [e7SU8Torus, e7Spin12SU2Torus_trace_branching, hpairs, List.sum_toFinset _ (by decide),
    spin12OddSigns_eq, List.sum_toFinset _ (by decide)]
  have hcos (η : Fin 6 → ℝ) (τ : ℝ) : 2 * (Real.cos τ : ℂ) * (∑ j : Fin 6, 2 * (Real.cos (η j) : ℂ)) =
      ∑ j : Fin 6, (phaseC (τ + η j) + phaseC (τ + -(η j)) + phaseC (-τ + η j) + phaseC (-τ + -(η j))) := by
    rw [← phaseC_add_neg τ, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← phaseC_add_neg (η j)]; simp only [add_mul, mul_add, ← phaseC_add]; ring
  rw [hcos]
  simp only [spin12OddList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte,
    one_mul, neg_one_mul, ← phaseC_add_neg]
  have hp {x y : ℝ} (h : x = y) : phaseC x = phaseC y := congrArg phaseC h
  rw [
    hp (by linarith : (lam 6 - lam 7) / 2 + -(lam 0 + (lam 6 + lam 7) / 2) = -(lam 0 + lam 7)),
    hp (by linarith : (lam 6 - lam 7) / 2 + - -(lam 0 + (lam 6 + lam 7) / 2) = lam 0 + lam 6),
    hp (by linarith : -((lam 6 - lam 7) / 2) + -(lam 0 + (lam 6 + lam 7) / 2) = -(lam 0 + lam 6)),
    hp (by linarith : -((lam 6 - lam 7) / 2) + - -(lam 0 + (lam 6 + lam 7) / 2) = lam 0 + lam 7),
    hp (by linarith : (lam 6 - lam 7) / 2 + (lam 1 + (lam 6 + lam 7) / 2) = lam 1 + lam 6),
    hp (by linarith : (lam 6 - lam 7) / 2 + -(lam 1 + (lam 6 + lam 7) / 2) = -(lam 1 + lam 7)),
    hp (by linarith : -((lam 6 - lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) = lam 1 + lam 7),
    hp (by linarith : -((lam 6 - lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) = -(lam 1 + lam 6)),
    hp (by linarith : (lam 6 - lam 7) / 2 + (lam 2 + (lam 6 + lam 7) / 2) = lam 2 + lam 6),
    hp (by linarith : (lam 6 - lam 7) / 2 + -(lam 2 + (lam 6 + lam 7) / 2) = -(lam 2 + lam 7)),
    hp (by linarith : -((lam 6 - lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) = lam 2 + lam 7),
    hp (by linarith : -((lam 6 - lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) = -(lam 2 + lam 6)),
    hp (by linarith : (lam 6 - lam 7) / 2 + (lam 3 + (lam 6 + lam 7) / 2) = lam 3 + lam 6),
    hp (by linarith : (lam 6 - lam 7) / 2 + -(lam 3 + (lam 6 + lam 7) / 2) = -(lam 3 + lam 7)),
    hp (by linarith : -((lam 6 - lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) = lam 3 + lam 7),
    hp (by linarith : -((lam 6 - lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) = -(lam 3 + lam 6)),
    hp (by linarith : (lam 6 - lam 7) / 2 + (lam 4 + (lam 6 + lam 7) / 2) = lam 4 + lam 6),
    hp (by linarith : (lam 6 - lam 7) / 2 + -(lam 4 + (lam 6 + lam 7) / 2) = -(lam 4 + lam 7)),
    hp (by linarith : -((lam 6 - lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) = lam 4 + lam 7),
    hp (by linarith : -((lam 6 - lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) = -(lam 4 + lam 6)),
    hp (by linarith : (lam 6 - lam 7) / 2 + (lam 5 + (lam 6 + lam 7) / 2) = lam 5 + lam 6),
    hp (by linarith : (lam 6 - lam 7) / 2 + -(lam 5 + (lam 6 + lam 7) / 2) = -(lam 5 + lam 7)),
    hp (by linarith : -((lam 6 - lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2) = lam 5 + lam 7),
    hp (by linarith : -((lam 6 - lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2) = -(lam 5 + lam 6))]
  rw [
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 0 + lam 5)),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 0 + lam 4)),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 0 + lam 3)),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 1 + lam 2),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 0 + lam 2)),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 1 + lam 3),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 1 + lam 4),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 1 + lam 5),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 0 + lam 1)),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 2 + lam 3),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 2 + lam 4),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 2 + lam 5),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 3 + lam 4),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 3 + lam 5),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 4 + lam 5),
    hp (by linarith : (-(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 6 + lam 7)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 6 + lam 7),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 4 + lam 5)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 3 + lam 5)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 3 + lam 4)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 2 + lam 5)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 2 + lam 4)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 2 + lam 3)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + (lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 0 + lam 1),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 1 + lam 5)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 1 + lam 4)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 1 + lam 3)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + (lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 0 + lam 2),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = -(lam 1 + lam 2)),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + (lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 0 + lam 3),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + (lam 4 + (lam 6 + lam 7) / 2) + -(lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 0 + lam 4),
    hp (by linarith : (- -(lam 0 + (lam 6 + lam 7) / 2) + -(lam 1 + (lam 6 + lam 7) / 2) + -(lam 2 + (lam 6 + lam 7) / 2) + -(lam 3 + (lam 6 + lam 7) / 2) + -(lam 4 + (lam 6 + lam 7) / 2) + (lam 5 + (lam 6 + lam 7) / 2)) / 2 = lam 0 + lam 5)]; abel

/-- Exact `SU(8) / ℤ₂` global witnesses: `-I₈` lies in the `ℤ₂` kernel and `i I₈` maps to `e7NegOne`. -/
theorem e7SU8Torus_global_witnesses :
    e7SU8Torus ![Real.pi, Real.pi, Real.pi, Real.pi, -Real.pi, -Real.pi, -Real.pi, -Real.pi] = 1 ∧
    e7SU8Torus ![Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, -(3 * Real.pi / 2), -(3 * Real.pi / 2)] =
      CompactE7Group.e7NegOne := by
  have hp (r : ℝ) (k : ℤ) (c : ℂ) (hr : r = k * Real.pi) (hc : (-1 : ℂ) ^ k = c) : phaseC r = c := by rw [hr, phaseC_int_pi, hc]
  refine ⟨Subtype.ext <| Subtype.ext ?_, Subtype.ext <| Subtype.ext ?_⟩
  · rw [show (1 : CompactE7).1.1 = (1 : ℂ) • (1 : Mat56C) by simp]
    unfold e7SU8Torus e7Spin12SU2Torus; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact e7Torus_eq_scalar _ _ _ _ 1 (by simp)
      (hp _ 2 1 (by push_cast; ring) (by norm_num)) (hp _ (-2) 1 (by push_cast; ring) (by norm_num))
      (hp _ (-2) 1 (by push_cast; ring) (by norm_num)) (hp _ 2 1 (by push_cast; ring) (by norm_num))
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang1]) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ 0 1 (by push_cast; ring) (by norm_num), mul_one], by simp⟩
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang2]) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ 0 1 (by push_cast; ring) (by norm_num), mul_one], by simp⟩
      ⟨1, rot8Mat_int_pi _ 0 1 (fun i => by fin_cases i <;> simp [f4Ang3]) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ (-2) 1 (by push_cast; ring) (by norm_num), mul_one], by simp⟩
  · rw [show CompactE7Group.e7NegOne.1.1 = (-1 : ℂ) • (1 : Mat56C) by change -(1 : Mat56C) = _; simp]
    unfold e7SU8Torus e7Spin12SU2Torus; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact e7Torus_eq_scalar _ _ _ _ (-1) (by simp)
      (hp _ 1 (-1) (by push_cast; ring) (by norm_num)) (hp _ (-1) (-1) (by push_cast; ring) (by norm_num))
      (hp _ (-1) (-1) (by push_cast; ring) (by norm_num)) (hp _ 1 (-1) (by push_cast; ring) (by norm_num))
      ⟨-1, rot8Mat_int_pi _ ![1, 1, 1, 1] (-1) (fun i => by fin_cases i <;> (simp [f4Ang1]; ring)) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ 0 1 (by push_cast; ring) (by norm_num)]; ring, by simp⟩
      ⟨-1, rot8Mat_int_pi _ ![1, -1, -1, -1] (-1) (fun i => by fin_cases i <;> (simp [f4Ang2]; ring)) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ 0 1 (by push_cast; ring) (by norm_num)]; ring, by simp⟩
      ⟨1, rot8Mat_int_pi _ ![-2, 0, 0, 0] 1 (fun i => by fin_cases i <;> (simp [f4Ang3]; try ring)) (fun i => by fin_cases i <;> norm_num),
        by rw [hp _ (-1) (-1) (by push_cast; ring) (by norm_num), mul_one], by simp⟩

/-! ### 3. Master Summary Theorem (`W(E₇)` Realization & Maximal Subgroups in `CompactE7`) -/

/-- **Master Summary Theorem (`CompactE7` Weyl Group `2,903,040` and Maximal Subgroups
`(E₆ × U(1))/ℤ₃`, `(Spin(12) × SU(2))/ℤ₂`, `SU(8)/ℤ₂`).** -/
theorem compact_e7_weyl_and_subgroups_master :
    (Fintype.card E7Weyl = 2903040 ∧
      (∀ i : Fin 7, ∀ ψ : Fin 7 → ℝ, e7SimpleRefl i * e7TorusAngle ψ * (e7SimpleRefl i)⁻¹ = e7TorusAngle (e7WeylAngleAct (e7Refl i) ψ)) ∧
      (∀ w : E7Weyl, ∃ g : CompactE7, ∀ ψ : Fin 7 → ℝ, g * e7TorusAngle ψ * g⁻¹ = e7TorusAngle (e7WeylAngleAct w ψ)) ∧
      (∀ w₁ w₂ : E7Weyl, (∀ ψ, e7TorusAngle (e7WeylAngleAct w₁ ψ) = e7TorusAngle (e7WeylAngleAct w₂ ψ)) → w₁ = w₂) ∧
      (∀ ψ : Fin 7 → ℝ, e7FlipJ * e7TorusAngle ψ * e7FlipJ⁻¹ = e7TorusAngle (e7WeylAngleAct e7FlipJWeyl ψ)) ∧
      (∀ ψ : Fin 7 → ℝ, e7NegOneWeylElem * e7TorusAngle ψ * e7NegOneWeylElem⁻¹ = e7TorusAngle (e7WeylAngleAct CompactE7.e7NegOne ψ)) ∧
      (∀ (f : CompactE7 → ℂ), (∀ g h, f (g * h * g⁻¹) = f h) → ∀ w ψ, f (e7TorusAngle (e7WeylAngleAct w ψ)) = f (e7TorusAngle ψ)) ∧
      (∀ w : E7Weyl, ∀ ψ : Fin 7 → ℝ, e7Char56 (e7WeylAngleAct w ψ) = e7Char56 ψ)) ∧
    (Nat.card e6U1ToE7.ker = 3 ∧ E7E6U1Centralizer = e6U1ToE7.range ∧
      (∀ g : CompactE6, ∀ z : unitary ℂ, (e6U1ToE7 (g, z)).1.1.trace =
        star z.1 ^ 3 + z.1 * g.1.1.trace + star z.1 * star g.1.1.trace + z.1 ^ 3)) ∧
    (e7Spin12SU2Inv = e7TorusAngle ![0, 0, 0, 0, 0, 0, Real.pi] ∧
      e7Spin12SU2Inv ^ 2 = 1 ∧ e7Spin12SU2Inv ∉ Subgroup.center CompactE7 ∧ e7Spin12SU2Inv.1.1.trace = 8 ∧
      (∀ g : E7Spin12SU2Subgroup, g.1.1.1.trace = (e7Spin12ToU24 g).1.trace + (e7Spin12ToU32 g).1.trace) ∧
      (∀ ψ : Fin 7 → ℝ, e7TorusAngle ψ ∈ E7Spin12SU2Subgroup) ∧ e7SeventhRefl ∈ E7Spin12SU2Subgroup ∧
      (∀ (η : Fin 6 → ℝ) (τ : ℝ), (e7Spin12SU2Torus η τ).1.1.trace =
        2 * (Real.cos τ : ℂ) * (∑ j : Fin 6, 2 * (Real.cos (η j) : ℂ)) +
        ∑ ε ∈ spin12OddSigns, phaseC ((∑ j : Fin 6, (if ε j then (-1 : ℝ) else 1) * η j) / 2)) ∧
      e7Spin12SU2Torus ![Real.pi, Real.pi, Real.pi, Real.pi, Real.pi, Real.pi] Real.pi = 1) ∧
    ((∀ (lam : Fin 8 → ℝ), (∑ i : Fin 8, lam i = 0) →
        (e7SU8Torus lam).1.1.trace = ∑ p ∈ su8Pairs28, 2 * (Real.cos (lam p.1 + lam p.2) : ℂ)) ∧
      e7SU8Torus ![Real.pi, Real.pi, Real.pi, Real.pi, -Real.pi, -Real.pi, -Real.pi, -Real.pi] = 1 ∧
      e7SU8Torus ![Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, Real.pi / 2, -(3 * Real.pi / 2), -(3 * Real.pi / 2)] =
        CompactE7Group.e7NegOne) :=
  ⟨⟨card_e7Weyl, e7SimpleRefl_conj, compactE7_realizes_all_weyl, e7Weyl_action_faithful_on_e7Torus,
    e7FlipJ_conj_e7TorusAngle, e7NegOneWeylElem_conj, e7_classFn_weyl_invariant, e7_char56_realized_weyl_invariant⟩,
   ⟨e6U1ToE7_ker_card, e7E6U1Centralizer_eq_range, e6U1ToE7_trace_branching⟩,
   ⟨e7Spin12SU2Inv_eq_torus.2, e7Spin12SU2Inv_props.1, e7Spin12SU2Inv_props.2.2.2.1, e7Spin12SU2Inv_props.2.2.2.2.1,
    e7Spin12SU2_trace_branching, e7TorusAngle_mem_e7Spin12SU2, e7SeventhRefl_mem_e7Spin12SU2,
    e7Spin12SU2Torus_trace_branching, e7Spin12SU2Torus_global_witnesses.2.1⟩,
   ⟨e7SU8Torus_trace_branching, e7SU8Torus_global_witnesses.1, e7SU8Torus_global_witnesses.2⟩⟩

end
end EverythingIsALie.CompactLie.E7Weyl
