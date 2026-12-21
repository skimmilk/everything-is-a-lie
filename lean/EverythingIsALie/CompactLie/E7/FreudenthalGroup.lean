/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.FreudenthalTorus
import EverythingIsALie.CompactLie.E6.FreudenthalGroup

/-!
# Concrete Compact Exceptional Lie Group `E₇ ⊂ USp(56)`: Exact `ℤ₂` Center and Master Summary

Builds on `CompactE7FreudenthalBase` and `CompactE7FreudenthalTorus` to establish:
1. Elementary proof of the exact center classification `compactE7_center_eq_pair` (`Z(E₇) = {1, -1}`)
   via `u1ToE7 (π/4)`, cube-root reduction to `compactE6_center_eq_powers`, the inner Weyl flip
   `e7FlipJ`, `freudSymp`, and `freudQuartic`, together with the exact isomorphism
   `compactE7_center_equiv_zmod2 : Subgroup.center CompactE7 ≃* Multiplicative (ZMod 2)`.
2. Concrete non-vacuity witnesses (`compactE7_nonvacuity`) and the master summary theorem
   `compact_e7_freudenthal_group_master`.
-/

namespace EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E7
noncomputable section

/-! ### 1. Exact Center `Subgroup.center CompactE7 ≃* Multiplicative (ZMod 2)` -/

/-- **Exact Center Classification:** every central element of `CompactE7` is `1` or `e7NegOne = -I₅₆`. -/
theorem compactE7_center_eq_pair (z : CompactE7) (hz : z ∈ Subgroup.center CompactE7) :
    z = 1 ∨ z = e7NegOne := by
  have hcomm (h : CompactE7) (v : Vec56C) : z.1.1 *ᵥ (h.1.1 *ᵥ v) = h.1.1 *ᵥ (z.1.1 *ᵥ v) := by
    have hc := congrArg (fun f : CompactE7 => f.1.1 *ᵥ v) (Subgroup.mem_center_iff.mp hz h).symm
    change (z.1.1 * h.1.1) *ᵥ v = (h.1.1 * z.1.1) *ᵥ v at hc
    rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hc
  -- 1. Commuting with `u1ToE7 (π / 4)` separates the four blocks `(α, X, Y, β)`.
  let q1 := phaseC (Real.pi / 4); let qm1 := phaseC (-(Real.pi / 4))
  let q3 := phaseC (3 * (Real.pi / 4)); let qm3 := phaseC (-3 * (Real.pi / 4))
  have hq1_re : q1.re = Real.sqrt 2 / 2 := by simp only [q1, phaseC, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  have hq1_im : q1.im = Real.sqrt 2 / 2 := by simp only [q1, phaseC, Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
  have hqm1_re : qm1.re = Real.sqrt 2 / 2 := by simp only [qm1, phaseC, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four]
  have hqm1_im : qm1.im = -(Real.sqrt 2 / 2) := by simp only [qm1, phaseC, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four]
  have hq3_re : q3.re = -(Real.sqrt 2 / 2) := by
    simp only [q3, phaseC, Complex.exp_ofReal_mul_I_re]
    rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hq3_im : q3.im = Real.sqrt 2 / 2 := by
    simp only [q3, phaseC, Complex.exp_ofReal_mul_I_im]
    rw [show 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hqm3_re : qm3.re = -(Real.sqrt 2 / 2) := by
    rw [show qm3 = star q3 by simp only [qm3, q3, ← phaseC_neg]; congr 1; ring]; simpa using hq3_re
  have hqm3_im : qm3.im = -(Real.sqrt 2 / 2) := by
    rw [show qm3 = star q3 by simp only [qm3, q3, ← phaseC_neg]; congr 1; ring]; simpa using hq3_im
  have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have hne_m3_1 : qm3 ≠ q1 := fun h => by have := congrArg Complex.re h; linarith
  have hne_m3_m1 : qm3 ≠ qm1 := fun h => by have := congrArg Complex.re h; linarith
  have hne_m3_3 : qm3 ≠ q3 := fun h => by have := congrArg Complex.im h; linarith
  have hne_1_m1 : q1 ≠ qm1 := fun h => by have := congrArg Complex.im h; linarith
  have hne_1_3 : q1 ≠ q3 := fun h => by have := congrArg Complex.re h; linarith
  have hne_m1_3 : qm1 ≠ q3 := fun h => by have := congrArg Complex.re h; linarith
  have hkill {a b x : ℂ} (hne : a ≠ b) (h : a * x = b * x) : x = 0 :=
    (mul_eq_zero.mp (by linear_combination h : (a - b) * x = 0)).resolve_left (sub_ne_zero.mpr hne)
  have hU4 (v : Vec56C) : toFreud56 ((u1ToE7 (Real.pi / 4)).1.1 *ᵥ v) =
      (qm3 * (toFreud56 v).1, q1 • (toFreud56 v).2.1, qm1 • (toFreud56 v).2.2.1, q3 * (toFreud56 v).2.2.2) := by
    change toFreud56 (u1E7Mat (Real.pi / 4) *ᵥ v) = _
    simp [u1E7Mat, toFreud56_blockFreud56_mulVec, Matrix.smul_mulVec, q1, qm1, q3, qm3]
  set lA : ℂ := (toFreud56 (z.1.1 *ᵥ ofFreud56 (1, 0, 0, 0))).1
  set lB : ℂ := (toFreud56 (z.1.1 *ᵥ ofFreud56 (0, 0, 0, 1))).2.2.2
  let Z_X : Mat27C := Matrix.of fun i j => (toFreud56 (z.1.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1 i
  let Z_Y : Mat27C := Matrix.of fun i j => (toFreud56 (z.1.1 *ᵥ ofFreud56 (0, 0, Pi.single j 1, 0))).2.2.1 i
  have hz_α : z.1.1 *ᵥ ofFreud56 (1, 0, 0, 0) = ofFreud56 (lA, 0, 0, 0) := by
    have hc := congrArg toFreud56 (hcomm (u1ToE7 (Real.pi / 4)) (ofFreud56 (1, 0, 0, 0)))
    have hv : (u1ToE7 (Real.pi / 4)).1.1 *ᵥ ofFreud56 (1, 0, 0, 0) = qm3 • ofFreud56 (1, 0, 0, 0) := freud56_ext <| by
      rw [hU4, toFreud56_smul, toFreud56_ofFreud56]; simp
    rw [hv, Matrix.mulVec_smul, toFreud56_smul, hU4] at hc
    apply freud56_ext; rw [toFreud56_ofFreud56]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
    · exact hkill hne_m3_1 (by simpa using congrFun (congrArg (fun p : Freud56 => p.2.1) hc) i)
    · exact hkill hne_m3_m1 (by simpa using congrFun (congrArg (fun p : Freud56 => p.2.2.1) hc) i)
    · exact hkill hne_m3_3 (by simpa using congrArg (fun p : Freud56 => p.2.2.2) hc)
  have hz_β : z.1.1 *ᵥ ofFreud56 (0, 0, 0, 1) = ofFreud56 (0, 0, 0, lB) := by
    have hc := congrArg toFreud56 (hcomm (u1ToE7 (Real.pi / 4)) (ofFreud56 (0, 0, 0, 1)))
    have hv : (u1ToE7 (Real.pi / 4)).1.1 *ᵥ ofFreud56 (0, 0, 0, 1) = q3 • ofFreud56 (0, 0, 0, 1) := freud56_ext <| by
      rw [hU4, toFreud56_smul, toFreud56_ofFreud56]; simp
    rw [hv, Matrix.mulVec_smul, toFreud56_smul, hU4] at hc
    apply freud56_ext; rw [toFreud56_ofFreud56]
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl))
    · exact hkill hne_m3_3.symm (by simpa using congrArg Prod.fst hc)
    · exact hkill hne_1_3.symm (by simpa using congrFun (congrArg (fun p : Freud56 => p.2.1) hc) i)
    · exact hkill hne_m1_3.symm (by simpa using congrFun (congrArg (fun p : Freud56 => p.2.2.1) hc) i)
  have hz_Xs (j : Fin 27) : z.1.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0) = ofFreud56 (0, Z_X *ᵥ Pi.single j 1, 0, 0) := by
    have hc := congrArg toFreud56 (hcomm (u1ToE7 (Real.pi / 4)) (ofFreud56 (0, Pi.single j 1, 0, 0)))
    have hv : (u1ToE7 (Real.pi / 4)).1.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0) = q1 • ofFreud56 (0, Pi.single j 1, 0, 0) := freud56_ext <| by
      rw [hU4, toFreud56_smul, toFreud56_ofFreud56]; simp
    rw [hv, Matrix.mulVec_smul, toFreud56_smul, hU4] at hc
    apply freud56_ext; rw [toFreud56_ofFreud56]
    refine Prod.ext ?_ (Prod.ext (funext fun i => by simp [Z_X, Matrix.mulVec_single]) (Prod.ext (funext fun i => ?_) ?_))
    · exact hkill hne_m3_1.symm (by simpa using congrArg Prod.fst hc)
    · exact hkill hne_1_m1 (by simpa using congrFun (congrArg (fun p : Freud56 => p.2.2.1) hc) i)
    · exact hkill hne_1_3 (by simpa using congrArg (fun p : Freud56 => p.2.2.2) hc)
  have hz_Ys (j : Fin 27) : z.1.1 *ᵥ ofFreud56 (0, 0, Pi.single j 1, 0) = ofFreud56 (0, 0, Z_Y *ᵥ Pi.single j 1, 0) := by
    have hc := congrArg toFreud56 (hcomm (u1ToE7 (Real.pi / 4)) (ofFreud56 (0, 0, Pi.single j 1, 0)))
    have hv : (u1ToE7 (Real.pi / 4)).1.1 *ᵥ ofFreud56 (0, 0, Pi.single j 1, 0) = qm1 • ofFreud56 (0, 0, Pi.single j 1, 0) := freud56_ext <| by
      rw [hU4, toFreud56_smul, toFreud56_ofFreud56]; simp
    rw [hv, Matrix.mulVec_smul, toFreud56_smul, hU4] at hc
    apply freud56_ext; rw [toFreud56_ofFreud56]
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => by simp [Z_Y, Matrix.mulVec_single]) ?_))
    · exact hkill hne_m3_m1.symm (by simpa using congrArg Prod.fst hc)
    · exact hkill hne_1_m1.symm (by simpa using congrFun (congrArg (fun p : Freud56 => p.2.1) hc) i)
    · exact hkill hne_m1_3 (by simpa using congrArg (fun p : Freud56 => p.2.2.2) hc)
  have hz_block : z.1.1 = blockFreud56 lA Z_X Z_Y lB := Matrix.ext_of_mulVec_single fun idx => by
    have hsingle (s : Unit ⊕ (Fin 27 ⊕ (Fin 27 ⊕ Unit))) :
        z.1.1 *ᵥ Pi.single (freudEquiv s) (1 : ℂ) = blockFreud56 lA Z_X Z_Y lB *ᵥ Pi.single (freudEquiv s) 1 := by
      have hbas : (Pi.single (freudEquiv s) (1 : ℂ) : Vec56C) = match s with
          | Sum.inl () => ofFreud56 (1, 0, 0, 0)
          | Sum.inr (Sum.inl j) => ofFreud56 (0, Pi.single j 1, 0, 0)
          | Sum.inr (Sum.inr (Sum.inl j)) => ofFreud56 (0, 0, Pi.single j 1, 0)
          | Sum.inr (Sum.inr (Sum.inr ())) => ofFreud56 (0, 0, 0, 1) := by
        rcases s with ⟨⟩ | j | j | ⟨⟩ <;>
          exact freud56_ext (by
            simp only [toFreud56_ofFreud56]
            exact Prod.ext (by simp [toFreud56, Pi.single_apply])
              (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply])
                (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (by simp [toFreud56, Pi.single_apply]))))
      rw [hbas]; rcases s with ⟨⟩ | j | j | ⟨⟩
      · rw [hz_α]; exact freud56_ext (by simp [toFreud56_blockFreud56_mulVec])
      · rw [hz_Xs j]; exact freud56_ext (by simp [toFreud56_blockFreud56_mulVec])
      · rw [hz_Ys j]; exact freud56_ext (by simp [toFreud56_blockFreud56_mulVec])
      · rw [hz_β]; exact freud56_ext (by simp [toFreud56_blockFreud56_mulVec])
    simpa using hsingle (freudEquiv.symm idx)
  -- 2. Unitarity of `z` gives `|lA| = 1` and `Z_X ∈ U(27)`; `freudQuartic` + cube root `μ` puts `μ • Z_X ∈ Z(CompactE6)`.
  have hunit_block : blockFreud56 (lA * star lA) (Z_X * Z_Xᴴ) (Z_Y * Z_Yᴴ) (lB * star lB) = 1 := by
    rw [← blockFreud56_mul, ← blockFreud56_conjTranspose, ← hz_block]; exact unit56_mul_h z.1
  have hlA_u : lA * star lA = 1 := by
    have h := congrArg (fun M : Mat56C => (toFreud56 (M *ᵥ ofFreud56 (1, 0, 0, 0))).1) hunit_block
    simpa [toFreud56_blockFreud56_mulVec] using h
  have hZX_u : Z_X ∈ Matrix.unitaryGroup (Fin 27) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact Matrix.ext_of_mulVec_single fun j => by
      have h := congrArg (fun M : Mat56C => (toFreud56 (M *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1) hunit_block
      rw [Matrix.one_mulVec]; simpa [toFreud56_blockFreud56_mulVec] using h
  have hqX (X : Vec27C) : lA * albertDetC (Z_X *ᵥ X) = albertDetC X := by
    have h := z.2.2 (ofFreud56 (1, X, 0, 0))
    rw [hz_block] at h
    have hd0 : albertDetC 0 = 0 := by simpa using albertDetC_smul 0 0
    simp only [freudQuartic, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_one, mul_zero,
      Matrix.mulVec_zero, dotProduct_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      hd0, albertSharpC_zero, add_zero] at h
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination h)
  have hnorm_lA : ‖lA‖ = 1 := by
    have hns : Complex.normSq lA = 1 := by
      have hre := congrArg Complex.re hlA_u
      rw [Complex.star_def, Complex.mul_conj] at hre; simpa using hre
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have h2 : lA.re ^ 2 + lA.im ^ 2 = 1 := by simpa [Complex.normSq_apply, sq] using hns
    rw [h2, Real.sqrt_one]
  let μ : ℂ := phaseC (Complex.arg lA / 3)
  have hμ3 : μ ^ 3 = lA := by
    have hph : phaseC (Complex.arg lA) = lA := by
      have h := Complex.norm_mul_exp_arg_mul_I lA
      rw [hnorm_lA, Complex.ofReal_one, one_mul] at h; exact h
    calc μ ^ 3 = phaseC (Complex.arg lA / 3 + (Complex.arg lA / 3 + Complex.arg lA / 3)) := by
          rw [phaseC_add, phaseC_add]; ring
      _ = phaseC (Complex.arg lA) := by congr 1; ring
      _ = lA := hph
  have hμu : μ * star μ = 1 := phaseC_mul_star _
  let W : CompactE6 :=
    ⟨⟨μ • Z_X, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hμu, one_smul]
      exact Matrix.mem_unitaryGroup_iff.mp hZX_u⟩,
     fun X => by rw [Matrix.smul_mulVec, albertDetC_smul, hμ3, hqX]⟩
  have hW_center : W ∈ Subgroup.center CompactE6 := Subgroup.mem_center_iff.mpr fun g =>
    Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
      have hc := congrArg (fun v : Vec56C => (toFreud56 v).2.1) (hcomm (e6ToE7 g) (ofFreud56 (0, Pi.single j 1, 0, 0)))
      change (toFreud56 (z.1.1 *ᵥ (blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0)))).2.1 =
        (toFreud56 (blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1 *ᵥ (z.1.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0)))).2.1 at hc
      rw [hz_block, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec,
        toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56] at hc
      dsimp only at hc
      change (g.1.1 * (μ • Z_X)) *ᵥ Pi.single j 1 = ((μ • Z_X) * g.1.1) *ᵥ Pi.single j 1
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hc]
  obtain ⟨w, hw⟩ : ∃ w : ℂ, W.1.1 = w • (1 : Mat27C) := by
    rcases compactE6_center_eq_powers W hW_center with h | h | h
    · exact ⟨1, by rw [h]; simp⟩
    · exact ⟨omega3, by rw [h]; rfl⟩
    · exact ⟨omega3 ^ 2, by rw [h, e6CenterGen_pow_val]⟩
  set c_X : ℂ := star μ * w
  have hZX_eq : Z_X = c_X • (1 : Mat27C) := by
    have h1 : star μ • W.1.1 = Z_X := by change star μ • (μ • Z_X) = Z_X; rw [smul_smul, mul_comm, hμu, one_smul]
    rw [← h1, hw, smul_smul]
  -- 3. Commuting with `e7FlipJ` equates `lB = lA` and `Z_Y = Z_X = c_X • 1`.
  have hl_eq : lA = lB := by
    have hc := congrArg (fun v : Vec56C => (toFreud56 v).2.2.2) (hcomm e7FlipJ (ofFreud56 (1, 0, 0, 0)))
    rw [hz_block] at hc
    change (toFreud56 (blockFreud56 lA Z_X Z_Y lB *ᵥ (e7FlipJ.1.1 *ᵥ ofFreud56 (1, 0, 0, 0)))).2.2.2 =
      (toFreud56 (e7FlipJ.1.1 *ᵥ (blockFreud56 lA Z_X Z_Y lB *ᵥ ofFreud56 (1, 0, 0, 0)))).2.2.2 at hc
    have hJ (v : Vec56C) : toFreud56 (e7FlipJ.1.1 *ᵥ v) = (-(toFreud56 v).2.2.2, -(toFreud56 v).2.2.1, (toFreud56 v).2.1, (toFreud56 v).1) :=
      toFreud56_e7FlipJ_mulVec v
    simp only [toFreud56_blockFreud56_mulVec, hJ, toFreud56_ofFreud56, mul_one] at hc
    exact hc.symm
  have hZY_eq : Z_Y = c_X • (1 : Mat27C) := Matrix.ext_of_mulVec_single fun j => by
    have hc := congrArg (fun v : Vec56C => (toFreud56 v).2.2.1) (hcomm e7FlipJ (ofFreud56 (0, Pi.single j 1, 0, 0)))
    rw [hz_block] at hc
    have hJ (v : Vec56C) : toFreud56 (e7FlipJ.1.1 *ᵥ v) = (-(toFreud56 v).2.2.2, -(toFreud56 v).2.2.1, (toFreud56 v).2.1, (toFreud56 v).1) :=
      toFreud56_e7FlipJ_mulVec v
    simp only [toFreud56_blockFreud56_mulVec, hJ, toFreud56_ofFreud56, hZX_eq] at hc
    exact hc
  -- 4. `freudSymp` forces `lA² = 1` and `c_X² = 1`; `freudQuartic` forces `lA * c_X³ = 1`, hence `c_X = lA = ±1`.
  have hl2 : lA ^ 2 = 1 := by
    have hs := z.2.1 (ofFreud56 (1, 0, 0, 0)) (ofFreud56 (0, 0, 0, 1))
    rw [hz_block, ← hl_eq] at hs
    simp only [freudSymp, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_one, mul_zero,
      Matrix.mulVec_zero, dotProduct_zero, sub_zero, add_zero] at hs
    linear_combination hs
  have hc2 : c_X ^ 2 = 1 := by
    have hs := z.2.1 (ofFreud56 (0, Pi.single 0 1, 0, 0)) (ofFreud56 (0, 0, Pi.single 0 1, 0))
    rw [hz_block, hZX_eq, hZY_eq] at hs
    simp only [freudSymp, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_zero, sub_zero, zero_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_zero, dotProduct_single,
      Pi.smul_apply, Pi.single_eq_same, mul_one, smul_eq_mul] at hs
    linear_combination hs
  have hlc3 : lA * c_X ^ 3 = 1 := by
    have h := hqX albertOneC
    rw [hZX_eq, Matrix.smul_mulVec, Matrix.one_mulVec, albertDetC_smul, albertDetC_one, mul_one] at h
    exact h
  have hc_eq_l : c_X = lA := by
    have hlc : lA * c_X = 1 := by
      calc lA * c_X = lA * c_X * 1 := (mul_one _).symm
        _ = lA * c_X * c_X ^ 2 := by rw [hc2]
        _ = lA * c_X ^ 3 := by ring
        _ = 1 := hlc3
    calc c_X = 1 * c_X := (one_mul _).symm
      _ = lA ^ 2 * c_X := by rw [hl2]
      _ = lA * (lA * c_X) := by ring
      _ = lA := by rw [hlc, mul_one]
  have hpm : lA = 1 ∨ lA = -1 := by
    rcases mul_eq_zero.mp (by linear_combination hl2 : (lA - 1) * (lA + 1) = 0) with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases hpm with h | h
  · left; apply Subtype.ext; apply Subtype.ext
    rw [hz_block, ← hl_eq, hZX_eq, hZY_eq, hc_eq_l, h, one_smul]; exact blockFreud56_one
  · right; apply Subtype.ext; apply Subtype.ext
    rw [hz_block, ← hl_eq, hZX_eq, hZY_eq, hc_eq_l, h]
    exact Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
      rw [toFreud56_blockFreud56_mulVec]
      change _ = toFreud56 (-(1 : Mat56C) *ᵥ Pi.single j 1)
      rw [Matrix.neg_mulVec, Matrix.one_mulVec, toFreud56_neg]
      simp [Matrix.neg_mulVec, Matrix.one_mulVec]

/-- **Exact Center Isomorphism `Subgroup.center CompactE7 ≃* Multiplicative (ZMod 2)`.** -/
def compactE7_center_equiv_zmod2 : Subgroup.center CompactE7 ≃* Multiplicative (ZMod 2) :=
  let s : Subgroup.center CompactE7 := ⟨e7NegOne, e7NegOne_mem_center⟩
  have hs2 : s ^ 2 = 1 := Subtype.ext e7NegOne_sq
  let hom : Multiplicative (ZMod 2) →* Subgroup.center CompactE7 :=
    { toFun := fun x => s ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change s ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) = s ^ (Multiplicative.toAdd x).val * s ^ (Multiplicative.toAdd y).val
        rw [← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 2
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hs2, one_pow, one_mul] }
  (MulEquiv.ofBijective hom ⟨fun x y h => by
    have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
      have hx := (Multiplicative.toAdd x).val_lt; have hy := (Multiplicative.toAdd y).val_lt
      interval_cases ha : (Multiplicative.toAdd x).val <;> interval_cases hb : (Multiplicative.toAdd y).val
      · rfl
      · exfalso; exact e7NegOne_ne_one (by simpa [hom, s, ha, hb] using congrArg Subtype.val h.symm)
      · exfalso; exact e7NegOne_ne_one (by simpa [hom, s, ha, hb] using congrArg Subtype.val h)
      · rfl
    exact Multiplicative.toAdd.injective (ZMod.val_injective 2 hval),
    fun z => by
      rcases compactE7_center_eq_pair z.1 z.2 with h | h
      · exact ⟨Multiplicative.ofAdd (0 : ZMod 2), Subtype.ext (by simp [hom, h])⟩
      · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), Subtype.ext (by change e7NegOne ^ (1 : ZMod 2).val = z.1; rw [show (1 : ZMod 2).val = 1 from rfl, pow_one, h])⟩⟩).symm

/-! ### 2. Non-Vacuity Witnesses and Master Summary Theorem -/

theorem compactE7_nonvacuity :
    e7FlipJ ≠ 1 ∧ u1ToE7 (Real.pi / 4) ≠ 1 ∧
    e7FlipJ ∉ Subgroup.center CompactE7 ∧ u1ToE7 (Real.pi / 4) ∉ Subgroup.center CompactE7 ∧
    ∃ g h : CompactE7, g * h ≠ h * g := by
  have hnc : e7FlipJ * u1ToE7 (Real.pi / 4) ≠ u1ToE7 (Real.pi / 4) * e7FlipJ := fun heq => by
    have hc : e7FlipJ * u1ToE7 (Real.pi / 4) * e7FlipJ⁻¹ = u1ToE7 (Real.pi / 4) := by
      rw [heq, mul_inv_cancel_right]
    rw [e7FlipJ_conj_u1] at hc
    have h0 := congrArg (fun f : CompactE7 => (toFreud56 (f.1.1 *ᵥ ofFreud56 (0, Pi.single 0 1, 0, 0))).2.1 0) hc
    change (toFreud56 (u1E7Mat (-(Real.pi / 4)) *ᵥ ofFreud56 (0, Pi.single 0 1, 0, 0))).2.1 0 =
      (toFreud56 (u1E7Mat (Real.pi / 4) *ᵥ ofFreud56 (0, Pi.single 0 1, 0, 0))).2.1 0 at h0
    simp only [u1E7Mat, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h0
    have him := congrArg Complex.im h0
    simp only [phaseC, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four] at him
    have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    linarith
  exact ⟨fun h => hnc (by rw [h, one_mul, mul_one]),
    fun h => hnc (by rw [h, one_mul, mul_one]),
    fun hc => hnc (Subgroup.mem_center_iff.mp hc (u1ToE7 (Real.pi / 4))).symm,
    fun hc => hnc (Subgroup.mem_center_iff.mp hc e7FlipJ),
    e7FlipJ, u1ToE7 (Real.pi / 4), hnc⟩

/-- Master summary theorem for the concrete compact exceptional Lie group `CompactE7 ⊂ USp(56)`
preserving the Freudenthal symplectic form `ω₅₆` and quartic invariant `I₄` on `ℂ⁵⁶`. -/
theorem compact_e7_freudenthal_group_master :
    ((∀ X : Vec27C, albertMulC X (albertSharpC X) = albertDetC X • albertOneC) ∧
      (∀ X : Vec27C, albertSharpC (albertSharpC X) = albertDetC X • X) ∧
      (∀ v w : Vec56C, freudSymp w v = -freudSymp v w) ∧
      (∀ (c : ℂ) (v : Vec56C), freudQuartic (c • v) = c ^ 4 * freudQuartic v) ∧
      freudQuartic (ofFreud56 (1, albertOneC, 0, 0)) = 4) ∧
    (IsClosed (CompactE7 : Set (Matrix.unitaryGroup (Fin 56) ℂ)) ∧
      Measure.IsHaarMeasure e7HaarMeasure ∧ Measure.IsMulRightInvariant e7HaarMeasure ∧ IsProbabilityMeasure e7HaarMeasure ∧
      (∀ (μ : Measure CompactE7) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = e7HaarMeasure)) ∧
    (Function.Injective e6ToE7 ∧ (∀ φ g, u1ToE7 φ * e6ToE7 g = e6ToE7 g * u1ToE7 φ) ∧
      u1ToE7 (2 * Real.pi / 3) = e6ToE7 e6CenterGen ∧
      e7FlipJ ^ 2 = e7NegOne ∧ e7FlipJ.1.1.det = 1 ∧
      (∀ φ, e7FlipJ * u1ToE7 φ * e7FlipJ⁻¹ = u1ToE7 (-φ)) ∧
      (∀ g, e7FlipJ * e6ToE7 g * e7FlipJ⁻¹ = e6ToE7 (e6ChargeConj g))) ∧
    ((∀ s α₁ α₂ θ, (e7Torus s α₁ α₂ θ).1.1.det = 1) ∧
      (∀ s α₁ α₂ θ, (e7Torus s α₁ α₂ θ).1.1.trace = e7Char56 (e7TorusToAngle s α₁ α₂ θ)) ∧
      (∀ ψ : Fin 7 → ℝ, let p := e7AngleToTorus ψ; (e7Torus p.1 p.2.1 p.2.2.1 p.2.2.2).1.1.trace = e7Char56 ψ) ∧
      e7Torus Real.pi 0 0 0 = e7NegOne) ∧
    (Nonempty (Subgroup.center CompactE7 ≃* Multiplicative (ZMod 2)) ∧ e7NegOne.1.1.det = 1 ∧
      ∃ g h : CompactE7, g * h ≠ h * g) :=
  ⟨⟨albertMulC_albertSharpC, albertSharpC_albertSharpC, freudSymp_skew, freudQuartic_smul, freudQuartic_witnesses.2.1⟩,
   ⟨isClosed_compactE7, e7HaarMeasure_isHaarMeasure, e7HaarMeasure_isMulRightInvariant, e7HaarMeasure_isProbability,
     fun μ _ _ => e7HaarMeasure_unique μ⟩,
   ⟨e6ToE7_injective, u1ToE7_comm_e6ToE7, u1ToE7_eq_e6ToE7_centerGen, e7FlipJ_sq, e7FlipJ_det, e7FlipJ_conj_u1, e7FlipJ_conj_e6⟩,
   ⟨e7Torus_det, e7Torus_trace_eq_e7Char56, e7Torus_angle_trace_eq_e7Char56, e7Torus_hits_negOne⟩,
   ⟨⟨compactE7_center_equiv_zmod2⟩, e7NegOne_det, compactE7_nonvacuity.2.2.2.2⟩⟩

end
end EverythingIsALie.CompactLie.E7Group
