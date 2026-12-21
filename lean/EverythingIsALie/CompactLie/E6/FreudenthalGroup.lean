/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.FreudenthalTorus

/-!
# Concrete Compact Exceptional Lie Group `E₆ ⊂ U(27)`: Exact `ℤ₃` Center and Master Summary

Builds on `CompactE6FreudenthalBase` and `CompactE6FreudenthalTorus` to establish:
1. Elementary proof of the exact center classification `compactE6_center_eq_powers` and
   isomorphism `compactE6_center_equiv_zmod3 : Subgroup.center CompactE6 ≃* Multiplicative (ZMod 3)`.
2. Concrete non-vacuity witnesses (`compactE6_nonvacuity`) and the master summary theorem
   `compact_e6_freudenthal_group_master`.
-/

namespace EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
noncomputable section

/-! ### 1. Exact Center `Subgroup.center CompactE6 ≃* Multiplicative (ZMod 3)` -/

private lemma g2_fix_zero_real {v : Vec7R} (hv : ∀ h : CompactG2, h.1.1 *ᵥ v = v) : v = 0 := by
  by_contra hne
  have hpos : 0 < dotProduct v v := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 7, v k ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  let r : ℝ := Real.sqrt (dotProduct v v); let u : Vec7R := r⁻¹ • v
  have hu : dotProduct u u = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      show r⁻¹ * (r⁻¹ * dotProduct v v) = dotProduct v v / r ^ 2 by ring, Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
  obtain ⟨h1, hh1⟩ := compactG2_transitive_sphere6 u hu; obtain ⟨h2, hh2⟩ := compactG2_transitive_sphere6 (-u) (by simpa using hu)
  have hact : (h2 * h1⁻¹).1.1 *ᵥ u = -u := by
    change (h2.1.1 * (h1.1⁻¹).1) *ᵥ u = -u
    have hT : (h1.1⁻¹).1 = h1.1.1ᵀ := by change star h1.1.1 = h1.1.1ᵀ; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hT]; conv_lhs => rw [← hh1]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, orth_t_mul h1.1, Matrix.mul_one, hh2]
  have hfu : (h2 * h1⁻¹).1.1 *ᵥ u = u := by change (h2 * h1⁻¹).1.1 *ᵥ (r⁻¹ • v) = r⁻¹ • v; rw [Matrix.mulVec_smul, hv]
  rw [hfu] at hact
  have hu0 : u = 0 := funext fun i => by have := congrFun hact i; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith
  rw [hu0, dotProduct_zero] at hu; norm_num at hu

private lemma g2Torus_fix_e0_real {v : Vec7R} (hv : (g2Torus (Real.pi / 2) (Real.pi / 2)).1.1 *ᵥ v = v) : v = v 0 • e0 := by
  have ht_diag : su3TorusDiag (Real.pi / 2) (Real.pi / 2) = ![Complex.I, Complex.I, -1] := funext fun k => by
    fin_cases k
    · simp [su3TorusDiag, Complex.exp_mul_I]
    · simp [su3TorusDiag, Complex.exp_mul_I]
    · change Complex.exp (-(((Real.pi / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -1
      rw [show -(((Real.pi / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have hrc := congrArg toRC3 hv; change toRC3 (su3ToG2Mat (su3Torus (Real.pi / 2) (Real.pi / 2)).1 *ᵥ v) = toRC3 v at hrc
  rw [toRC3_su3ToG2Mat_mulVec] at hrc; have h2 := congrArg Prod.snd hrc
  have hz : (toRC3 v).2 = 0 := funext fun k => by
    have hk := congrFun h2 k; simp only [su3Torus, ht_diag, Matrix.mulVec_diagonal] at hk
    fin_cases k <;> (have hr := congrArg Complex.re hk; have hi := congrArg Complex.im hk; exact Complex.ext (by simp at hr hi ⊢; linarith) (by simp at hr hi ⊢; linarith))
  rw [← ofRC3_toRC3 v, show toRC3 v = (v 0, 0) from Prod.ext rfl hz]; funext k; fin_cases k <;> simp [ofRC3, e0, basis7]

/-- Any `ℂ`-linear map on `OctC` commuting with `CompactG2` and a rotation `rot8Mat a` (`a 0 = π/2`) is scalar. -/
private lemma oct_comm_scalar (M : OctC → OctC) (hsmul : ∀ (a : ℂ) (u : OctC), M (a • u) = a • M u)
    (hg2 : ∀ (h : CompactG2) (u : OctC), M ((g2OctMat h).map Complex.ofReal *ᵥ u) = (g2OctMat h).map Complex.ofReal *ᵥ M u)
    {a : Fin 4 → ℝ} (ha0 : a 0 = Real.pi / 2)
    (hrot : M ((rot8Mat a).map Complex.ofReal *ᵥ octOneC) = (rot8Mat a).map Complex.ofReal *ᵥ M octOneC) :
    ∀ i : Fin 8, M (Pi.single i 1) = (M octOneC 0) • Pi.single i 1 := by
  have hreal_g2 (h : CompactG2) (v : OctC) : octImC ((g2OctMat h).map Complex.ofReal *ᵥ v) = h.1.1.map Complex.ofReal *ᵥ octImC v :=
    funext fun k => by simp [octImC, g2OctMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hre_g2 (h : CompactG2) (v : OctC) : octReC ((g2OctMat h).map Complex.ofReal *ᵥ v) = octReC v := by
    simp [octReC, g2OctMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hkill {x y z : ℂ} (hne : x ≠ y) (h : x * z = y * z) : z = 0 :=
    (mul_eq_zero.mp (by linear_combination h : (x - y) * z = 0)).resolve_left (sub_ne_zero.mpr hne)
  set d : ℂ := M octOneC 0
  have hM1 : M octOneC = d • octOneC := by
    have hv (h : CompactG2) : h.1.1.map Complex.ofReal *ᵥ octImC (M octOneC) = octImC (M octOneC) := by
      have hc := congrArg octImC (hg2 h octOneC)
      have hone : (g2OctMat h).map Complex.ofReal *ᵥ octOneC = octOneC :=
        octExtC (by simp [hre_g2]) (by rw [hreal_g2, show octImC octOneC = 0 from funext fun i => by simp [octImC, octOneC], Matrix.mulVec_zero])
      rw [hone, hreal_g2] at hc; exact hc.symm
    have hre0 : (fun i : Fin 7 => (octImC (M octOneC) i).re) = 0 := g2_fix_zero_real fun h => funext fun k => by simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun (hv h) k)
    have him0 : (fun i : Fin 7 => (octImC (M octOneC) i).im) = 0 := g2_fix_zero_real fun h => funext fun k => by simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun (hv h) k)
    exact octExtC (by simp [octReC, octOneC, d]) (funext fun i => Complex.ext
      (by rw [show (octImC (d • octOneC) i).re = 0 by simp [octImC, octOneC]]; exact congrFun hre0 i)
      (by rw [show (octImC (d • octOneC) i).im = 0 by simp [octImC, octOneC]]; exact congrFun him0 i))
  let e0C : Vec7C := fun i => (e0 i : ℂ)
  set μ : ℂ := octImC (M (mkOctC 0 e0C)) 0
  have hMe1 : M (mkOctC 0 e0C) = mkOctC 0 (μ • e0C) := by
    have hre0 : octReC (M (mkOctC 0 e0C)) = 0 := by
      obtain ⟨hneg, hhneg⟩ := compactG2_transitive_sphere6 (-e0) (by simp [e0, basis7, dotProduct_single])
      have hact : (g2OctMat hneg).map Complex.ofReal *ᵥ mkOctC 0 e0C = (-1 : ℂ) • mkOctC 0 e0C :=
        octExtC (by rw [hre_g2]; simp [octReC]) <| by
          rw [hreal_g2, octImC_mkOctC]; funext i
          have hsum : ∑ j : Fin 7, (hneg.1.1 i j : ℂ) * (e0 j : ℂ) = ((∑ j : Fin 7, hneg.1.1 i j * e0 j : ℝ) : ℂ) := by push_cast; rfl
          change ∑ j : Fin 7, (hneg.1.1 i j : ℂ) * (e0 j : ℂ) = (-1 : ℂ) * (e0 i : ℂ)
          rw [hsum, show (∑ j : Fin 7, hneg.1.1 i j * e0 j) = -e0 i from congrFun hhneg i]; push_cast; ring
      have hc := congrArg octReC (hg2 hneg (mkOctC 0 e0C))
      rw [hact, hsmul, hre_g2] at hc; exact hkill (by norm_num : (-1 : ℂ) ≠ 1) (by simpa [octReC] using hc)
    have ht_fix : (g2Torus (Real.pi / 2) (Real.pi / 2)).1.1.map Complex.ofReal *ᵥ octImC (M (mkOctC 0 e0C)) = octImC (M (mkOctC 0 e0C)) := by
      have hc := congrArg octImC (hg2 (g2Torus (Real.pi / 2) (Real.pi / 2)) (mkOctC 0 e0C))
      have he : (g2OctMat (g2Torus (Real.pi / 2) (Real.pi / 2))).map Complex.ofReal *ᵥ mkOctC 0 e0C = mkOctC 0 e0C :=
        octExtC (by rw [hre_g2]) <| by
          rw [hreal_g2, octImC_mkOctC]; funext i
          have hsum : ∑ j : Fin 7, ((g2Torus (Real.pi / 2) (Real.pi / 2)).1.1 i j : ℂ) * (e0 j : ℂ) =
              ((∑ j : Fin 7, (g2Torus (Real.pi / 2) (Real.pi / 2)).1.1 i j * e0 j : ℝ) : ℂ) := by push_cast; rfl
          change ∑ j : Fin 7, ((g2Torus (Real.pi / 2) (Real.pi / 2)).1.1 i j : ℂ) * (e0 j : ℂ) = (e0 i : ℂ)
          rw [hsum, show (∑ j : Fin 7, (g2Torus (Real.pi / 2) (Real.pi / 2)).1.1 i j * e0 j) = e0 i from
            congrFun (su3ToG2_fix_e0 (su3Torus (Real.pi / 2) (Real.pi / 2))) i]
      rw [he, hreal_g2] at hc; exact hc.symm
    have hr := g2Torus_fix_e0_real (v := fun i => (octImC (M (mkOctC 0 e0C)) i).re) (funext fun k => by simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun ht_fix k))
    have hi := g2Torus_fix_e0_real (v := fun i => (octImC (M (mkOctC 0 e0C)) i).im) (funext fun k => by simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun ht_fix k))
    exact octExtC hre0 (funext fun i => Complex.ext (by simpa [μ, e0C] using congrFun hr i) (by simpa [μ, e0C] using congrFun hi i))
  have hMim (v : Vec7R) (hv : dotProduct v v = 1) : M (mkOctC 0 fun i => (v i : ℂ)) = mkOctC 0 (μ • fun i => (v i : ℂ)) := by
    obtain ⟨h, hh⟩ := compactG2_transitive_sphere6 v hv
    have hm : (g2OctMat h).map Complex.ofReal *ᵥ mkOctC 0 e0C = mkOctC 0 fun i => (v i : ℂ) :=
      octExtC (by rw [hre_g2]; rfl) <| by
        rw [hreal_g2, octImC_mkOctC]; funext i
        have hsum : ∑ j : Fin 7, (h.1.1 i j : ℂ) * (e0 j : ℂ) = ((∑ j : Fin 7, h.1.1 i j * e0 j : ℝ) : ℂ) := by push_cast; rfl
        change ∑ j : Fin 7, (h.1.1 i j : ℂ) * (e0 j : ℂ) = (v i : ℂ); rw [hsum, show (∑ j : Fin 7, h.1.1 i j * e0 j) = v i from congrFun hh i]
    have hc := hg2 h (mkOctC 0 e0C)
    rw [hm, hMe1, show mkOctC 0 (μ • e0C) = μ • mkOctC 0 e0C from octExtC (by simp [octReC]) (funext fun _ => rfl), Matrix.mulVec_smul, hm] at hc
    rw [hc]; exact octExtC (by simp [octReC]) (funext fun _ => rfl)
  have hd_eq_μ : d = μ := by
    have hrot0 : rot8Mat a *ᵥ octOne = mkOct 0 e0 := toC4_injective <| by
      rw [toC4_rot8Mat_mulVec]; funext k; fin_cases k
      · apply Complex.ext <;> simp [ha0, toC4, octOne, mkOct, e0, basis7, Complex.exp_mul_I]
      · apply Complex.ext <;> (simp [toC4, octOne, mkOct, e0, basis7]; rfl)
      · apply Complex.ext <;> (simp [toC4, octOne, mkOct, e0, basis7]; rfl)
      · apply Complex.ext <;> (simp [toC4, octOne, mkOct, e0, basis7]; rfl)
    have hrot0C : (rot8Mat a).map Complex.ofReal *ᵥ octOneC = mkOctC 0 e0C := funext fun i => by
      have hsum : ((rot8Mat a).map Complex.ofReal *ᵥ octOneC) i = (((rot8Mat a) *ᵥ octOne) i : ℂ) := by
        simp [Matrix.mulVec, dotProduct, octOne, octOneC, Fin.sum_univ_eight]
      rw [hsum, hrot0]; refine Fin.cases (by simp [mkOct, mkOctC]) (fun k => by simp [mkOct, mkOctC, e0C]) i
    rw [hrot0C, hMe1, hM1, Matrix.mulVec_smul, hrot0C] at hrot
    simpa [mkOctC, e0C, e0, basis7] using (congrFun hrot 1).symm
  intro i; refine Fin.cases hM1 (fun k => ?_) i
  have hk : (Pi.single k.succ (1 : ℂ) : OctC) = mkOctC 0 fun j => (basis7 k j : ℂ) :=
    octExtC (by simp [octReC]) (funext fun j => by simp [octImC, basis7, Pi.single_apply]; by_cases h : j = k <;> simp [h])
  rw [hk, hMim (basis7 k) (by simp [basis7, dotProduct_single]), ← hd_eq_μ]
  exact octExtC (by simp [octReC]) (funext fun _ => rfl)

/-- **Exact Center Classification:** every central element of `CompactE6` is a power of `e6CenterGen`. -/
theorem compactE6_center_eq_powers (z : CompactE6) (hz : z ∈ Subgroup.center CompactE6) :
    z = 1 ∨ z = e6CenterGen ∨ z = e6CenterGen ^ 2 := by
  have hcomm (h : CompactE6) (X : Vec27C) : z.1.1 *ᵥ (h.1.1 *ᵥ X) = h.1.1 *ᵥ (z.1.1 *ᵥ X) := by
    have hc := congrArg (fun f : CompactE6 => f.1.1 *ᵥ X) (Subgroup.mem_center_iff.mp hz h).symm
    change (z.1.1 * h.1.1) *ᵥ X = (h.1.1 * z.1.1) *ᵥ X at hc; rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hc
  -- 1. Commuting with `e6PhaseTorus (π/2) 0` and `e6PhaseTorus 0 (π/2)` separates all six blocks.
  have hp1 : phaseC (Real.pi / 2) = Complex.I := by simp [phaseC, Complex.exp_mul_I]
  have hm1 : phaseC (-(Real.pi / 2)) = -Complex.I := by rw [phaseC_neg, hp1]; simp
  have h2 : phaseC (2 * (Real.pi / 2)) = -1 := by rw [show 2 * (Real.pi / 2) = Real.pi by ring]; simp [phaseC, Complex.exp_pi_mul_I]
  have hP1 (X : Vec27C) : toAlbertC ((e6PhaseTorus (Real.pi / 2) 0).1.1 *ᵥ X) =
      (![-(toAlbertC X).1 0, (toAlbertC X).1 1, -(toAlbertC X).1 2], (-Complex.I) • (toAlbertC X).2.1, (toAlbertC X).2.2.1, Complex.I • (toAlbertC X).2.2.2) := by
    change toAlbertC (e6PhaseMat (Real.pi / 2) 0 *ᵥ X) = _; rw [e6PhaseMat, toAlbertC_blockAlbertMatC_mulVec]
    rw [show -2 * (Real.pi / 2 + 0) = -Real.pi by ring, phaseC_neg, show phaseC Real.pi = -1 by simp [phaseC, Complex.exp_pi_mul_I]]
    simp only [h2, hp1, hm1, phaseC_zero, mul_zero, add_zero, neg_zero, one_smul, star_neg, star_one, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp [Matrix.mulVec_diagonal]) rfl
  have hP2 (X : Vec27C) : toAlbertC ((e6PhaseTorus 0 (Real.pi / 2)).1.1 *ᵥ X) =
      (![(toAlbertC X).1 0, -(toAlbertC X).1 1, -(toAlbertC X).1 2], (toAlbertC X).2.1, (-Complex.I) • (toAlbertC X).2.2.1, Complex.I • (toAlbertC X).2.2.2) := by
    change toAlbertC (e6PhaseMat 0 (Real.pi / 2) *ᵥ X) = _; rw [e6PhaseMat, toAlbertC_blockAlbertMatC_mulVec]
    rw [show -2 * (0 + Real.pi / 2) = -Real.pi by ring, phaseC_neg, show phaseC Real.pi = -1 by simp [phaseC, Complex.exp_pi_mul_I]]
    simp only [h2, hp1, hm1, phaseC_zero, mul_zero, zero_add, neg_zero, one_smul, star_neg, star_one, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp [Matrix.mulVec_diagonal]) rfl
  have hkill {a b x : ℂ} (hne : a ≠ b) (h : a * x = b * x) : x = 0 :=
    (mul_eq_zero.mp (by linear_combination h : (a - b) * x = 0)).resolve_left (sub_ne_zero.mpr hne)
  have hI1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hI2 : (-1 : ℂ) ≠ -Complex.I := fun h => by have := congrArg Complex.im h; simp at this
  have hI3 : (-1 : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.im h; simp at this
  have hI4 : (1 : ℂ) ≠ -Complex.I := fun h => by have := congrArg Complex.im h; simp at this
  have hI5 : (1 : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.im h; simp at this
  have hI6 : (-Complex.I : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.im h; simp at this; norm_num at this
  set c : ℂ := (toAlbertC (z.1.1 *ᵥ albertEC 0)).1 0
  have hzE0 : z.1.1 *ᵥ albertEC 0 = c • albertEC 0 := by
    have h1 := congrArg toAlbertC (hcomm (e6PhaseTorus (Real.pi / 2) 0) (albertEC 0))
    have h2' := congrArg toAlbertC (hcomm (e6PhaseTorus 0 (Real.pi / 2)) (albertEC 0))
    have hE1 : (e6PhaseTorus (Real.pi / 2) 0).1.1 *ᵥ albertEC 0 = (-1 : ℂ) • albertEC 0 := albertC_ext <| by
      rw [hP1, toAlbertC_smul, albertEC, toAlbertC_ofAlbertC]; exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
    have hE2 : (e6PhaseTorus 0 (Real.pi / 2)).1.1 *ᵥ albertEC 0 = albertEC 0 := albertC_ext <| by
      rw [hP2, albertEC, toAlbertC_ofAlbertC]; exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
    rw [hE1, Matrix.mulVec_smul, toAlbertC_smul, hP1] at h1; rw [hE2, hP2] at h2'
    apply albertC_ext; conv_rhs => rw [toAlbertC_smul, albertEC, toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
    · fin_cases k
      · simp [c]
      · simpa using hkill hI1 (by simpa using congrFun (congrArg Prod.fst h1) 1)
      · simpa using hkill hI1.symm (by simpa using congrFun (congrArg Prod.fst h2') 2)
    · simpa using hkill hI2 (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.1) h1) i)
    · simpa using hkill hI1 (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.2.1) h1) i)
    · simpa using hkill hI3 (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.2.2) h1) i)
  let g1 (u : OctC) : OctC := (toAlbertC (z.1.1 *ᵥ albertOff1C u)).2.1
  let g2 (u : OctC) : OctC := (toAlbertC (z.1.1 *ᵥ albertOff2C u)).2.2.1
  let g3 (u : OctC) : OctC := (toAlbertC (z.1.1 *ᵥ albertOff3C u)).2.2.2
  have hzg1 (u : OctC) : z.1.1 *ᵥ albertOff1C u = albertOff1C (g1 u) := by
    have h1 := congrArg toAlbertC (hcomm (e6PhaseTorus (Real.pi / 2) 0) (albertOff1C u))
    rw [show (e6PhaseTorus (Real.pi / 2) 0).1.1 *ᵥ albertOff1C u = (-Complex.I) • albertOff1C u from albertC_ext (by
      rw [hP1, toAlbertC_smul, albertOff1C, toAlbertC_ofAlbertC]; exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)),
      Matrix.mulVec_smul, toAlbertC_smul, hP1] at h1
    apply albertC_ext; conv_rhs => rw [albertOff1C, toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
    · fin_cases k
      · exact hkill hI2.symm (by simpa using congrFun (congrArg Prod.fst h1) 0)
      · exact hkill hI4.symm (by simpa using congrFun (congrArg Prod.fst h1) 1)
      · exact hkill hI2.symm (by simpa using congrFun (congrArg Prod.fst h1) 2)
    · exact hkill hI4.symm (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.2.1) h1) i)
    · exact hkill hI6 (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.2.2) h1) i)
  have hzg2 (u : OctC) : z.1.1 *ᵥ albertOff2C u = albertOff2C (g2 u) := by
    have h2' := congrArg toAlbertC (hcomm (e6PhaseTorus 0 (Real.pi / 2)) (albertOff2C u))
    rw [show (e6PhaseTorus 0 (Real.pi / 2)).1.1 *ᵥ albertOff2C u = (-Complex.I) • albertOff2C u from albertC_ext (by
      rw [hP2, toAlbertC_smul, albertOff2C, toAlbertC_ofAlbertC]; exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)),
      Matrix.mulVec_smul, toAlbertC_smul, hP2] at h2'
    apply albertC_ext; conv_rhs => rw [albertOff2C, toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun i => ?_)))
    · fin_cases k
      · exact hkill hI4.symm (by simpa using congrFun (congrArg Prod.fst h2') 0)
      · exact hkill hI2.symm (by simpa using congrFun (congrArg Prod.fst h2') 1)
      · exact hkill hI2.symm (by simpa using congrFun (congrArg Prod.fst h2') 2)
    · exact hkill hI4.symm (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.1) h2') i)
    · exact hkill hI6 (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.2.2) h2') i)
  have hzg3 (u : OctC) : z.1.1 *ᵥ albertOff3C u = albertOff3C (g3 u) := by
    have h1 := congrArg toAlbertC (hcomm (e6PhaseTorus (Real.pi / 2) 0) (albertOff3C u))
    rw [show (e6PhaseTorus (Real.pi / 2) 0).1.1 *ᵥ albertOff3C u = Complex.I • albertOff3C u from albertC_ext (by
      rw [hP1, toAlbertC_smul, albertOff3C, toAlbertC_ofAlbertC]; exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)),
      Matrix.mulVec_smul, toAlbertC_smul, hP1] at h1
    apply albertC_ext; conv_rhs => rw [albertOff3C, toAlbertC_ofAlbertC]
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl))
    · fin_cases k
      · exact hkill hI3.symm (by simpa using congrFun (congrArg Prod.fst h1) 0)
      · exact hkill hI5.symm (by simpa using congrFun (congrArg Prod.fst h1) 1)
      · exact hkill hI3.symm (by simpa using congrFun (congrArg Prod.fst h1) 2)
    · exact hkill hI6.symm (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.1) h1) i)
    · exact hkill hI5.symm (by simpa using congrFun (congrArg (fun p : AlbertC => p.2.2.1) h1) i)
  -- 2. `g2ToF4` + `f4Torus` make each octonion block scalar (`d₁, d₂, d₃`).
  have hg2mat (h : CompactG2) : (f4ToE6 (g2ToF4 h)).1.1 =
      blockAlbertMatC 1 ((g2OctMat h).map Complex.ofReal) ((g2OctMat h).map Complex.ofReal) ((g2OctMat h).map Complex.ofReal) := by
    change (blockAlbertMat 1 (g2OctMat h) (g2OctMat h) (g2OctMat h)).map Complex.ofReal = _
    rw [blockAlbertMat_map_ofReal]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  set d₁ : ℂ := g1 octOneC 0; set d₂ : ℂ := g2 octOneC 0; set d₃ : ℂ := g3 octOneC 0
  have hz_off1 (i : Fin 8) : z.1.1 *ᵥ albertOff1C (Pi.single i 1) = d₁ • albertOff1C (Pi.single i 1) := by
    have hb := oct_comm_scalar g1 (fun a u => by
        change (toAlbertC (z.1.1 *ᵥ albertOff1C (a • u))).2.1 = _
        rw [show albertOff1C (a • u) = a • albertOff1C u from albertC_ext (by simp [albertOff1C, toAlbertC_smul]), Matrix.mulVec_smul, toAlbertC_smul])
      (fun h u => by
        have hact (w : OctC) : (f4ToE6 (g2ToF4 h)).1.1 *ᵥ albertOff1C w = albertOff1C ((g2OctMat h).map Complex.ofReal *ᵥ w) :=
          albertC_ext (by rw [hg2mat, toAlbertC_blockAlbertMatC_mulVec]; simp [albertOff1C])
        have hc := congrArg (fun X => (toAlbertC X).2.1) (hcomm (f4ToE6 (g2ToF4 h)) (albertOff1C u))
        rw [hact, hzg1, hzg1, hact] at hc; simpa [albertOff1C] using hc)
      (a := f4Ang1 ![Real.pi / 4, 0, 0, 0]) (by simp [f4Ang1]; ring) (by
        have hact (w : OctC) : (f4ToE6 (f4Torus ![Real.pi / 4, 0, 0, 0])).1.1 *ᵥ albertOff1C w = albertOff1C ((rot8Mat (f4Ang1 ![Real.pi / 4, 0, 0, 0])).map Complex.ofReal *ᵥ w) :=
          albertC_ext (by rw [f4Torus_e6Mat, toAlbertC_blockAlbertMatC_mulVec]; simp [albertOff1C])
        have hc := congrArg (fun X => (toAlbertC X).2.1) (hcomm (f4ToE6 (f4Torus ![Real.pi / 4, 0, 0, 0])) (albertOff1C octOneC))
        rw [hact, hzg1, hzg1, hact] at hc; simpa [albertOff1C] using hc) i
    rw [hzg1, hb]; exact albertC_ext (by simp [albertOff1C, toAlbertC_smul, d₁])
  have hz_off2 (i : Fin 8) : z.1.1 *ᵥ albertOff2C (Pi.single i 1) = d₂ • albertOff2C (Pi.single i 1) := by
    have hb := oct_comm_scalar g2 (fun a u => by
        change (toAlbertC (z.1.1 *ᵥ albertOff2C (a • u))).2.2.1 = _
        rw [show albertOff2C (a • u) = a • albertOff2C u from albertC_ext (by simp [albertOff2C, toAlbertC_smul]), Matrix.mulVec_smul, toAlbertC_smul])
      (fun h u => by
        have hact (w : OctC) : (f4ToE6 (g2ToF4 h)).1.1 *ᵥ albertOff2C w = albertOff2C ((g2OctMat h).map Complex.ofReal *ᵥ w) :=
          albertC_ext (by rw [hg2mat, toAlbertC_blockAlbertMatC_mulVec]; simp [albertOff2C])
        have hc := congrArg (fun X => (toAlbertC X).2.2.1) (hcomm (f4ToE6 (g2ToF4 h)) (albertOff2C u))
        rw [hact, hzg2, hzg2, hact] at hc; simpa [albertOff2C] using hc)
      (a := f4Ang2 ![-(Real.pi / 2), 0, 0, 0]) (by simp [f4Ang2]) (by
        have hact (w : OctC) : (f4ToE6 (f4Torus ![-(Real.pi / 2), 0, 0, 0])).1.1 *ᵥ albertOff2C w = albertOff2C ((rot8Mat (f4Ang2 ![-(Real.pi / 2), 0, 0, 0])).map Complex.ofReal *ᵥ w) :=
          albertC_ext (by rw [f4Torus_e6Mat, toAlbertC_blockAlbertMatC_mulVec]; simp [albertOff2C])
        have hc := congrArg (fun X => (toAlbertC X).2.2.1) (hcomm (f4ToE6 (f4Torus ![-(Real.pi / 2), 0, 0, 0])) (albertOff2C octOneC))
        rw [hact, hzg2, hzg2, hact] at hc; simpa [albertOff2C] using hc) i
    rw [hzg2, hb]; exact albertC_ext (by simp [albertOff2C, toAlbertC_smul, d₂])
  have hz_off3 (i : Fin 8) : z.1.1 *ᵥ albertOff3C (Pi.single i 1) = d₃ • albertOff3C (Pi.single i 1) := by
    have hb := oct_comm_scalar g3 (fun a u => by
        change (toAlbertC (z.1.1 *ᵥ albertOff3C (a • u))).2.2.2 = _
        rw [show albertOff3C (a • u) = a • albertOff3C u from albertC_ext (by simp [albertOff3C, toAlbertC_smul]), Matrix.mulVec_smul, toAlbertC_smul])
      (fun h u => by
        have hact (w : OctC) : (f4ToE6 (g2ToF4 h)).1.1 *ᵥ albertOff3C w = albertOff3C ((g2OctMat h).map Complex.ofReal *ᵥ w) :=
          albertC_ext (by rw [hg2mat, toAlbertC_blockAlbertMatC_mulVec]; simp [albertOff3C])
        have hc := congrArg (fun X => (toAlbertC X).2.2.2) (hcomm (f4ToE6 (g2ToF4 h)) (albertOff3C u))
        rw [hact, hzg3, hzg3, hact] at hc; simpa [albertOff3C] using hc)
      (a := f4Ang3 ![-(Real.pi / 2), 0, 0, 0]) (by simp [f4Ang3]) (by
        have hact (w : OctC) : (f4ToE6 (f4Torus ![-(Real.pi / 2), 0, 0, 0])).1.1 *ᵥ albertOff3C w = albertOff3C ((rot8Mat (f4Ang3 ![-(Real.pi / 2), 0, 0, 0])).map Complex.ofReal *ᵥ w) :=
          albertC_ext (by rw [f4Torus_e6Mat, toAlbertC_blockAlbertMatC_mulVec]; simp [albertOff3C])
        have hc := congrArg (fun X => (toAlbertC X).2.2.2) (hcomm (f4ToE6 (f4Torus ![-(Real.pi / 2), 0, 0, 0])) (albertOff3C octOneC))
        rw [hact, hzg3, hzg3, hact] at hc; simpa [albertOff3C] using hc) i
    rw [hzg3, hb]; exact albertC_ext (by simp [albertOff3C, toAlbertC_smul, d₃])
  -- 3. `s3ToF4` equates `E_k` scalars to `c` and equates `d₁ = d₂ = d₃`; `albertDetC` forces `c = d₁` and `c³ = 1`.
  have hE_real (j : Fin 3) : vecOfReal (albertE j) = albertEC j := albertC_ext <| by
    rw [albertEC, toAlbertC_ofAlbertC]
    exact Prod.ext (funext fun m => by fin_cases j <;> fin_cases m <;> simp [toAlbertC, vecOfReal, albertE, ofAlbert])
      (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertE, ofAlbert])
        (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertE, ofAlbert]) (funext fun _ => by simp [toAlbertC, vecOfReal, albertE, ofAlbert])))
  have hs3E (π : Equiv.Perm (Fin 3)) (k : Fin 3) : (f4ToE6 (s3ToF4 π)).1.1 *ᵥ albertEC k = albertEC (π k) := by
    rw [← hE_real k, ← hE_real (π k)]; change (s3ToF4 π).1.1.map Complex.ofReal *ᵥ _ = _; rw [realMat_mulVec_ofReal, s3ToF4_albertE]
  have hzE (k : Fin 3) : z.1.1 *ᵥ albertEC k = c • albertEC k := by
    have h := hcomm (f4ToE6 (s3ToF4 (Equiv.swap 0 k))) (albertEC 0); rw [hs3E, hzE0, Matrix.mulVec_smul, hs3E] at h; simpa using h
  have hO1_one : vecOfReal (albertOff1 octOne) = albertOff1C octOneC := albertC_ext <| by
    rw [albertOff1C, toAlbertC_ofAlbertC]
    exact Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff1, ofAlbert])
      (Prod.ext (funext fun i => by fin_cases i <;> simp [toAlbertC, vecOfReal, albertOff1, ofAlbert, octOne, octOneC])
        (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff1, ofAlbert]) (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff1, ofAlbert])))
  have hz_off2_all (u : OctC) : z.1.1 *ᵥ albertOff2C u = d₂ • albertOff2C u := by
    have hu : albertOff2C u = ∑ i : Fin 8, u i • albertOff2C (Pi.single i 1) := albertC_ext <| by
      have hs : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Vec27C), toAlbertC (∑ i ∈ s, f i) =
          (∑ i ∈ s, (toAlbertC (f i)).1, ∑ i ∈ s, (toAlbertC (f i)).2.1, ∑ i ∈ s, (toAlbertC (f i)).2.2.1, ∑ i ∈ s, (toAlbertC (f i)).2.2.2) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => intro _; rfl
        | insert a t ha ih => intro f; rw [Finset.sum_insert ha, toAlbertC_add, ih]; simp [Finset.sum_insert ha]
      rw [hs]; simp only [toAlbertC_smul, albertOff2C, toAlbertC_ofAlbertC, smul_zero, Finset.sum_const_zero]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j => by simp [Finset.sum_apply, Pi.single_apply]) rfl))
    rw [hu, Matrix.mulVec_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, hz_off2 i, smul_comm]
  have hz_off3_all (u : OctC) : z.1.1 *ᵥ albertOff3C u = d₃ • albertOff3C u := by
    have hu : albertOff3C u = ∑ i : Fin 8, u i • albertOff3C (Pi.single i 1) := albertC_ext <| by
      have hs : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Vec27C), toAlbertC (∑ i ∈ s, f i) =
          (∑ i ∈ s, (toAlbertC (f i)).1, ∑ i ∈ s, (toAlbertC (f i)).2.1, ∑ i ∈ s, (toAlbertC (f i)).2.2.1, ∑ i ∈ s, (toAlbertC (f i)).2.2.2) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => intro _; rfl
        | insert a t ha ih => intro f; rw [Finset.sum_insert ha, toAlbertC_add, ih]; simp [Finset.sum_insert ha]
      rw [hs]; simp only [toAlbertC_smul, albertOff3C, toAlbertC_ofAlbertC, smul_zero, Finset.sum_const_zero]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun j => by simp [Finset.sum_apply, Pi.single_apply])))
    rw [hu, Matrix.mulVec_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, hz_off3 i, smul_comm]
  have hd12 : d₁ = d₂ := by
    let g := s3ToF4 (Equiv.swap 0 1); let w : Vec27R := g.1.1 *ᵥ albertOff1 octOne
    have hm1 : albertMul (albertE 1) w = 0 := by
      have h0 : albertMul (albertE 0) (albertOff1 octOne) = 0 := albert_ext <| by
        simp only [albertMul, albertE, albertOff1, toAlbert_ofAlbert, show toAlbert (0 : Vec27R) = (0, 0, 0, 0) from rfl]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
      have := g.2 (albertE 0) (albertOff1 octOne); rw [h0, Matrix.mulVec_zero, s3ToF4_albertE] at this; exact this.symm
    have hm0 : albertMul (albertE 0) w = ((1 / 2 : ℝ)) • w := by
      have h1 : albertMul (albertE 1) (albertOff1 octOne) = ((1 / 2 : ℝ)) • albertOff1 octOne := albert_ext <| by
        simp only [albertMul, albertE, albertOff1, toAlbert_ofAlbert, toAlbert_smul]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
      have := g.2 (albertE 1) (albertOff1 octOne); rw [h1, Matrix.mulVec_smul, s3ToF4_albertE] at this; exact this.symm
    have hw_eq : w = albertOff2 (toAlbert w).2.2.1 := albert_ext <| by
      have ha1 := congrArg (fun X => (toAlbert X).1 1) hm1; have hu1 := congrArg (fun X => (toAlbert X).2.1) hm1; have hu3 := congrArg (fun X => (toAlbert X).2.2.2) hm1
      have ha0 := congrArg (fun X => (toAlbert X).1 0) hm0; have ha2 := congrArg (fun X => (toAlbert X).1 2) hm0
      simp only [albertMul, albertE, toAlbert_ofAlbert, toAlbert_smul, show toAlbert (0 : Vec27R) = (0, 0, 0, 0) from rfl,
        Pi.single_apply, Fin.isValue, zero_add, add_zero, zero_mul, one_mul, zero_dotProduct,
        zero_div, zero_smul, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at ha1 hu1 hu3 ha0 ha2
      rw [albertOff2, toAlbert_ofAlbert]
      refine Prod.ext (funext fun k => by fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at ha0 ha1 ha2 ⊢; linarith))
        (Prod.ext (funext fun i => by have := congrFun hu1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linarith)
          (Prod.ext rfl (funext fun i => by have := congrFun hu3 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linarith)))
    have hwnz : (toAlbert w).2.2.1 ≠ 0 := fun hz0 => by
      have hd := orth_dot g.1 (albertOff1 octOne) (albertOff1 octOne)
      have h1 : dotProduct (albertOff1 octOne) (albertOff1 octOne) = 1 := by rw [dotProduct_eq_albert]; simp [albertOff1, octOne, dotProduct_single]
      rw [h1, show g.1.1 *ᵥ albertOff1 octOne = w from rfl, hw_eq, hz0] at hd
      rw [show albertOff2 0 = 0 from albert_ext (by simp [albertOff2]; rfl), dotProduct_zero] at hd; norm_num at hd
    have hgw : (f4ToE6 g).1.1 *ᵥ albertOff1C octOneC = albertOff2C (fun i => ((toAlbert w).2.2.1 i : ℂ)) := by
      rw [← hO1_one]; change g.1.1.map Complex.ofReal *ᵥ _ = _; rw [realMat_mulVec_ofReal, show g.1.1 *ᵥ albertOff1 octOne = w from rfl, hw_eq]
      exact albertC_ext (by
        rw [albertOff2C, toAlbertC_ofAlbertC]
        exact Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff2, ofAlbert])
          (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff2, ofAlbert])
            (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff2, ofAlbert]) (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff2, ofAlbert]))))
    have hc := hcomm (f4ToE6 g) (albertOff1C octOneC)
    rw [hgw, hz_off2_all, show octOneC = Pi.single 0 1 from rfl, hz_off1 0, Matrix.mulVec_smul, show (Pi.single 0 1 : OctC) = octOneC from rfl, hgw] at hc
    obtain ⟨k, hk⟩ : ∃ k : Fin 8, (toAlbert w).2.2.1 k ≠ 0 := by by_contra hall; push Not at hall; exact hwnz (funext hall)
    have hck := congrArg (fun X => (toAlbertC X).2.2.1 k) hc
    simp only [toAlbertC_smul, albertOff2C, toAlbertC_ofAlbertC, Pi.smul_apply, smul_eq_mul] at hck
    exact (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hk) hck).symm
  have hd13 : d₁ = d₃ := by
    let g := s3ToF4 (Equiv.swap 0 2); let w : Vec27R := g.1.1 *ᵥ albertOff1 octOne
    have hm2 : albertMul (albertE 2) w = 0 := by
      have h0 : albertMul (albertE 0) (albertOff1 octOne) = 0 := albert_ext <| by
        simp only [albertMul, albertE, albertOff1, toAlbert_ofAlbert, show toAlbert (0 : Vec27R) = (0, 0, 0, 0) from rfl]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
      have := g.2 (albertE 0) (albertOff1 octOne); rw [h0, Matrix.mulVec_zero, s3ToF4_albertE] at this; exact this.symm
    have hm0 : albertMul (albertE 0) w = ((1 / 2 : ℝ)) • w := by
      have h2' : albertMul (albertE 2) (albertOff1 octOne) = ((1 / 2 : ℝ)) • albertOff1 octOne := albert_ext <| by
        simp only [albertMul, albertE, albertOff1, toAlbert_ofAlbert, toAlbert_smul]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
      have := g.2 (albertE 2) (albertOff1 octOne); rw [h2', Matrix.mulVec_smul, s3ToF4_albertE] at this; exact this.symm
    have hw_eq : w = albertOff3 (toAlbert w).2.2.2 := albert_ext <| by
      have ha2 := congrArg (fun X => (toAlbert X).1 2) hm2; have hu1 := congrArg (fun X => (toAlbert X).2.1) hm2; have hu2 := congrArg (fun X => (toAlbert X).2.2.1) hm2
      have ha0 := congrArg (fun X => (toAlbert X).1 0) hm0; have ha1 := congrArg (fun X => (toAlbert X).1 1) hm0
      simp only [albertMul, albertE, toAlbert_ofAlbert, toAlbert_smul, show toAlbert (0 : Vec27R) = (0, 0, 0, 0) from rfl,
        Pi.single_apply, Fin.isValue, zero_add, add_zero, zero_mul, one_mul, zero_dotProduct,
        zero_div, zero_smul, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] at ha2 hu1 hu2 ha0 ha1
      rw [albertOff3, toAlbert_ofAlbert]
      refine Prod.ext (funext fun k => by fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at ha0 ha1 ha2 ⊢; linarith))
        (Prod.ext (funext fun i => by have := congrFun hu1 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linarith)
          (Prod.ext (funext fun i => by have := congrFun hu2 i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linarith) rfl))
    have hwnz : (toAlbert w).2.2.2 ≠ 0 := fun hz0 => by
      have hd := orth_dot g.1 (albertOff1 octOne) (albertOff1 octOne)
      have h1 : dotProduct (albertOff1 octOne) (albertOff1 octOne) = 1 := by rw [dotProduct_eq_albert]; simp [albertOff1, octOne, dotProduct_single]
      rw [h1, show g.1.1 *ᵥ albertOff1 octOne = w from rfl, hw_eq, hz0] at hd
      rw [show albertOff3 0 = 0 from albert_ext (by simp [albertOff3]; rfl), dotProduct_zero] at hd; norm_num at hd
    have hgw : (f4ToE6 g).1.1 *ᵥ albertOff1C octOneC = albertOff3C (fun i => ((toAlbert w).2.2.2 i : ℂ)) := by
      rw [← hO1_one]; change g.1.1.map Complex.ofReal *ᵥ _ = _; rw [realMat_mulVec_ofReal, show g.1.1 *ᵥ albertOff1 octOne = w from rfl, hw_eq]
      exact albertC_ext (by
        rw [albertOff3C, toAlbertC_ofAlbertC]
        exact Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff3, ofAlbert])
          (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff3, ofAlbert])
            (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff3, ofAlbert]) (funext fun _ => by simp [toAlbertC, vecOfReal, albertOff3, ofAlbert]))))
    have hc := hcomm (f4ToE6 g) (albertOff1C octOneC)
    rw [hgw, hz_off3_all, show octOneC = Pi.single 0 1 from rfl, hz_off1 0, Matrix.mulVec_smul, show (Pi.single 0 1 : OctC) = octOneC from rfl, hgw] at hc
    obtain ⟨k, hk⟩ : ∃ k : Fin 8, (toAlbert w).2.2.2 k ≠ 0 := by by_contra hall; push Not at hall; exact hwnz (funext hall)
    have hck := congrArg (fun X => (toAlbertC X).2.2.2 k) hc
    simp only [toAlbertC_smul, albertOff3C, toAlbertC_ofAlbertC, Pi.smul_apply, smul_eq_mul] at hck
    exact (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hk) hck).symm
  have hc3 : c ^ 3 = 1 := by
    have hsum : albertOneC = albertEC 0 + albertEC 1 + albertEC 2 := albertC_ext <|
      Prod.ext (funext fun k => by fin_cases k <;> simp [albertOneC, albertEC, toAlbertC_add]) (by simp [albertOneC, albertEC, toAlbertC_add])
    have h1 : z.1.1 *ᵥ albertOneC = c • albertOneC := by rw [hsum, Matrix.mulVec_add, Matrix.mulVec_add, hzE 0, hzE 1, hzE 2, smul_add, smul_add]
    have hd := z.2 albertOneC; rw [h1, albertDetC_smul, albertDetC_one, mul_one] at hd; exact hd
  have hcd2 : c * d₁ ^ 2 = 1 := by
    let X2 : Vec27C := albertEC 0 + albertOff1C octOneC
    have hact : z.1.1 *ᵥ X2 = c • albertEC 0 + d₁ • albertOff1C octOneC := by rw [Matrix.mulVec_add, hzE 0, show octOneC = Pi.single 0 1 from rfl, hz_off1 0]
    have hd := z.2 X2; rw [hact, albertDetC_eq_blocks, albertDetC_eq_blocks] at hd
    have h00 : octConjC (octMulC 0 0) = 0 := octExtC (by simp [octConjC, octMulC, octReC, octImC, dotProduct]) (funext fun i => by simp [octConjC, octMulC, octReC, octImC, octCrossC])
    simp only [X2, toAlbertC_add, toAlbertC_smul, albertEC, albertOff1C, toAlbertC_ofAlbertC, smul_zero, zero_add, add_zero,
      h00, dotProduct_zero, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul,
      show dotProduct octOneC octOneC = 1 by simp [octOneC, dotProduct_single], Fin.isValue, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)] at hd
    linear_combination -2 * hd
  have hd3 : d₁ ^ 3 = 1 := by
    let X3 : Vec27C := albertOff1C octOneC + albertOff2C octOneC + albertOff3C octOneC
    have hact : z.1.1 *ᵥ X3 = d₁ • X3 := by
      simp only [X3, Matrix.mulVec_add, show octOneC = Pi.single 0 1 from rfl, hz_off1 0, hz_off2 0, hz_off3 0, ← hd12, ← hd13, smul_add]
    have hval : albertDetC X3 = (Real.sqrt 2 : ℂ) / 2 := by
      rw [albertDetC_eq_blocks]; simp only [X3, toAlbertC_add, albertOff1C, albertOff2C, albertOff3C, toAlbertC_ofAlbertC, zero_add, add_zero,
        Pi.zero_apply, mul_zero, sub_zero, octMulC_one_left, octConjC_one, show dotProduct octOneC octOneC = 1 by simp [octOneC, dotProduct_single], mul_one]
    have hd := z.2 X3; rw [hact, albertDetC_smul, hval] at hd
    have hne : ((Real.sqrt 2 : ℂ) / 2) ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) two_ne_zero
    exact mul_right_cancel₀ hne (by simpa [one_mul] using hd)
  have hcd : d₁ = c := by
    calc d₁ = 1 * d₁ := (one_mul d₁).symm
      _ = (c * d₁ ^ 2) * d₁ := by rw [hcd2]
      _ = c * d₁ ^ 3 := by ring
      _ = c := by rw [hd3, mul_one]
  have hzMat : z.1.1 = c • (1 : Mat27C) := Matrix.ext_of_mulVec_single fun idx => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsingle (s : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8))) : z.1.1 *ᵥ Pi.single (albertEquiv s) (1 : ℂ) = c • Pi.single (albertEquiv s) 1 := by
      have hbas : (Pi.single (albertEquiv s) (1 : ℂ) : Vec27C) = match s with
          | Sum.inl k => albertEC k | Sum.inr (Sum.inl i) => albertOff1C (Pi.single i 1)
          | Sum.inr (Sum.inr (Sum.inl i)) => albertOff2C (Pi.single i 1) | Sum.inr (Sum.inr (Sum.inr i)) => albertOff3C (Pi.single i 1) := by
        rcases s with k | i | i | i <;>
          exact albertC_ext (by
            simp only [albertEC, albertOff1C, albertOff2C, albertOff3C, toAlbertC_ofAlbertC]
            exact Prod.ext (funext fun _ => by simp [toAlbertC, Pi.single_apply])
              (Prod.ext (funext fun _ => by simp [toAlbertC, Pi.single_apply])
                (Prod.ext (funext fun _ => by simp [toAlbertC, Pi.single_apply]) (funext fun _ => by simp [toAlbertC, Pi.single_apply]))))
      rw [hbas]; rcases s with k | i | i | i
      · exact hzE k
      · rw [hz_off1 i, hcd]
      · rw [hz_off2 i, ← hd12, hcd]
      · rw [hz_off3 i, ← hd13, hcd]
    simpa using hsingle (albertEquiv.symm idx)
  rcases eq_one_or_omega3_or_sq hc3 with hc | hc | hc
  · exact Or.inl (Subtype.ext <| Subtype.ext <| by rw [hzMat, hc, one_smul]; rfl)
  · exact Or.inr (Or.inl (Subtype.ext <| Subtype.ext <| by rw [hzMat, hc]; rfl))
  · exact Or.inr (Or.inr (Subtype.ext <| Subtype.ext <| by rw [e6CenterGen_pow_val, hzMat, hc]))

/-- **Exact Center Isomorphism `Subgroup.center CompactE6 ≃* Multiplicative (ZMod 3)`.** -/
def compactE6_center_equiv_zmod3 : Subgroup.center CompactE6 ≃* Multiplicative (ZMod 3) :=
  let w : Subgroup.center CompactE6 := ⟨e6CenterGen, e6CenterGen_mem_center⟩
  have hw3 : w ^ 3 = 1 := Subtype.ext e6CenterGen_pow_three
  let hom : Multiplicative (ZMod 3) →* Subgroup.center CompactE6 :=
    { toFun := fun x => w ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y => by
        change w ^ ((Multiplicative.toAdd x + Multiplicative.toAdd y).val) = w ^ (Multiplicative.toAdd x).val * w ^ (Multiplicative.toAdd y).val
        rw [← pow_add, ZMod.val_add]
        have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 3
        conv_rhs => rw [← hdiv, pow_add, pow_mul, hw3, one_pow, one_mul] }
  (MulEquiv.ofBijective hom ⟨fun x y h => by
    have hval : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
      have h0 := congrFun (congrFun (congrArg (fun z : Subgroup.center CompactE6 => z.1.1.1) h) 0) 0
      change ((e6CenterGen ^ (Multiplicative.toAdd x).val).1.1 0 0) = ((e6CenterGen ^ (Multiplicative.toAdd y).val).1.1 0 0) at h0
      rw [e6CenterGen_pow_val, e6CenterGen_pow_val] at h0; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h0
      have hx := (Multiplicative.toAdd x).val_lt; have hy := (Multiplicative.toAdd y).val_lt
      interval_cases ha : (Multiplicative.toAdd x).val <;> interval_cases hb : (Multiplicative.toAdd y).val <;>
        simp only [pow_zero, pow_one] at h0
      · rfl
      · exact absurd h0.symm omega3_ne_one
      · exact absurd h0.symm omega3_sq_ne_one
      · exact absurd h0 omega3_ne_one
      · rfl
      · exact absurd h0 omega3_ne_sq
      · exact absurd h0 omega3_sq_ne_one
      · exact absurd h0.symm omega3_ne_sq
      · rfl
    exact Multiplicative.toAdd.injective (ZMod.val_injective 3 hval),
    fun z => by
      rcases compactE6_center_eq_powers z.1 z.2 with h | h | h
      · exact ⟨Multiplicative.ofAdd (0 : ZMod 3), Subtype.ext (by simp [hom, h])⟩
      · exact ⟨Multiplicative.ofAdd (1 : ZMod 3), Subtype.ext (by change e6CenterGen ^ (1 : ZMod 3).val = z.1; rw [show (1 : ZMod 3).val = 1 from rfl, pow_one, h])⟩
      · exact ⟨Multiplicative.ofAdd (2 : ZMod 3), Subtype.ext (by change e6CenterGen ^ (2 : ZMod 3).val = z.1; rw [show (2 : ZMod 3).val = 2 from rfl, h])⟩⟩).symm

/-! ### 2. Non-Vacuity Witnesses and Master Summary Theorem -/

theorem compactE6_nonvacuity :
    e6PhaseTorus (Real.pi / 2) 0 ≠ 1 ∧ f4ToE6 (f4Torus ![Real.pi, 0, 0, 0]) ≠ 1 ∧
    f4ToE6 (f4Torus ![Real.pi, 0, 0, 0]) ∉ Subgroup.center CompactE6 ∧ ∃ g h : CompactE6, g * h ≠ h * g := by
  have hp : e6PhaseTorus (Real.pi / 2) 0 ≠ 1 := fun h => by
    have h0 := congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) h) 0) 0
    change phaseC (2 * (Real.pi / 2)) = 1 at h0
    rw [show 2 * (Real.pi / 2) = Real.pi by ring] at h0; simp [phaseC, Complex.exp_pi_mul_I] at h0; norm_num at h0
  have hf : f4ToE6 (f4Torus ![Real.pi, 0, 0, 0]) ≠ 1 := fun h =>
    compactF4_nonvacuity.1 (f4ToE6_injective (h.trans (map_one f4ToE6).symm))
  have hnc : f4ToE6 (f4Torus ![Real.pi, 0, 0, 0]) ∉ Subgroup.center CompactE6 := fun hc => by
    have hfix : e6ChargeConj (f4ToE6 (f4Torus ![Real.pi, 0, 0, 0])) = f4ToE6 (f4Torus ![Real.pi, 0, 0, 0]) :=
      (e6ChargeConj_fix_iff_mem_range_f4ToE6 _).mpr ⟨_, rfl⟩
    rcases compactE6_center_eq_powers _ hc with h | h | h
    · exact hf h
    · rw [h, e6ChargeConj_centerGen] at hfix
      have h0 := congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) hfix.symm) 0) 0
      rw [e6CenterGen_pow_val] at h0; exact omega3_ne_sq (by simpa [e6CenterGen] using h0)
    · rw [h, map_pow, e6ChargeConj_centerGen, ← pow_mul, show (2 * 2 : ℕ) = 3 + 1 by rfl, pow_add, e6CenterGen_pow_three, one_mul, pow_one] at hfix
      have h0 := congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) hfix) 0) 0
      rw [e6CenterGen_pow_val] at h0; exact omega3_ne_sq (by simpa [e6CenterGen] using h0)
  obtain ⟨g, h, hgh⟩ := compactF4_nonvacuity.2.2.2
  exact ⟨hp, hf, hnc, f4ToE6 g, f4ToE6 h, fun heq => hgh (f4ToE6_injective (by rwa [map_mul, map_mul]))⟩

/-- Master summary theorem for the concrete compact exceptional Lie group `CompactE6 ⊂ U(27)`
preserving the Freudenthal cubic determinant on `J₃(𝕆)_ℂ`. -/
theorem compact_e6_freudenthal_group_master :
    ((∀ (c : ℂ) (X : Vec27C), albertDetC (c • X) = c ^ 3 * albertDetC X) ∧ albertDetC albertOneC = 1) ∧
    (IsClosed (CompactE6 : Set (Matrix.unitaryGroup (Fin 27) ℂ)) ∧
      Measure.IsHaarMeasure e6HaarMeasure ∧ Measure.IsMulRightInvariant e6HaarMeasure ∧ IsProbabilityMeasure e6HaarMeasure ∧
      (∀ (μ : Measure CompactE6) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = e6HaarMeasure)) ∧
    (Function.Injective f4ToE6 ∧ (∀ g : CompactE6, e6ChargeConj (e6ChargeConj g) = g) ∧
      (∀ g : CompactE6, (e6ChargeConj g).1.1.trace = star g.1.1.trace) ∧
      (∀ g : CompactE6, e6ChargeConj g = g ↔ g ∈ Set.range f4ToE6) ∧
      (∀ h : CompactE6, e6ChargeConj ≠ MulAut.conj h)) ∧
    ((∀ α₁ α₂ θ, (e6Torus α₁ α₂ θ).1.1.det = 1) ∧
      (∀ α₁ α₂ θ, (e6Torus α₁ α₂ θ).1.1.trace = e6Char27 (e6TorusToAngle α₁ α₂ θ)) ∧
      (∀ α₁ α₂ θ, (e6ChargeConj (e6Torus α₁ α₂ θ)).1.1.trace = e6Char27Bar (e6TorusToAngle α₁ α₂ θ)) ∧
      (∀ φ : Fin 6 → ℝ, let p := e6AngleToTorus φ; (e6Torus p.1 p.2.1 p.2.2).1.1.trace = e6Char27 φ) ∧
      e6Torus (2 * Real.pi / 3) (2 * Real.pi / 3) 0 = e6CenterGen ^ 2) ∧
    (Nonempty (Subgroup.center CompactE6 ≃* Multiplicative (ZMod 3)) ∧ e6CenterGen.1.1.det = 1 ∧
      ∃ g h : CompactE6, g * h ≠ h * g) :=
  ⟨⟨albertDetC_smul, albertDetC_one⟩,
   ⟨isClosed_compactE6, e6HaarMeasure_isHaarMeasure, e6HaarMeasure_isMulRightInvariant, e6HaarMeasure_isProbability,
     fun μ _ _ => e6HaarMeasure_unique μ⟩,
   ⟨f4ToE6_injective, e6ChargeConj_involutive, e6ChargeConj_trace, e6ChargeConj_fix_iff_mem_range_f4ToE6, e6ChargeConj_is_outer⟩,
   ⟨e6Torus_det, e6Torus_trace_eq_e6Char27, e6Torus_chargeConj_trace_eq_e6Char27Bar, e6Torus_angle_trace_eq_e6Char27, e6Torus_hits_center.1⟩,
   ⟨⟨compactE6_center_equiv_zmod3⟩, e6CenterGen_det, compactE6_nonvacuity.2.2.2⟩⟩

end
end EverythingIsALie.CompactLie.E6Group
