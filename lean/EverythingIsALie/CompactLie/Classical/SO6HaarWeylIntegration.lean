/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.Spin6SU4
import EverythingIsALie.CompactLie.Classical.SUNHaarWeylIntegration

/-!
# Rank-3 Compact `SO(6) = SU(4)/ℤ₂` Haar-Measure Weyl Integration and Character Orthogonality

Proves `spin6ToSO6_surjective` via closed-form Clifford bivector lifts of `SO(6)` 2-plane rotations
and Givens column elimination, constructs the unique bi-invariant Mathlib Haar probability measure
`so6HaarMeasure` on `CompactSO6`, establishes the rank-3 Haar-measure Weyl integration formula
(both via `suNWeylIntegral 4` and on the 3-angle `SO(6)` maximal torus with `D₃` Weyl density
`64 (cos α₁ - cos α₂)² (cos α₁ - cos α₃)² (cos α₂ - cos α₃)² / 24`), and proves exact Haar-measure
Schur character orthogonality and matrix-trace character integrals for `1`, `6`, and `15`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators Topology
open MeasureTheory
noncomputable section

private abbrev Mat4C := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Mat6R' := Matrix (Fin 6) (Fin 6) ℝ
private abbrev eSkew (p : Fin 6) : Mat4C := skew4Mat (Pi.single p (1 : ℝ))

/-! ### 1. Clifford Bivector Lifts, Givens Factorization, and Surjectivity of `spin6ToSO6` -/

private lemma skew4Mat_conjTranspose_transpose (x : Fin 6 → ℝ) : (skew4Mat x)ᴴᵀ = -(skew4Mat x)ᴴ := by
  ext i j; have h := congrFun (congrFun (skew4Mat_transpose x) j) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; simp [Matrix.transpose_apply, Matrix.conjTranspose_apply, h]
private lemma skew4Mat_conjTranspose_mul_self (x : Fin 6 → ℝ) :
    (skew4Mat x)ᴴ * skew4Mat x = ((dotProduct x x : ℝ) : ℂ) • (1 : Mat4C) := by
  ext i j; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_four]
  simp_rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> (simp [skew4Mat, dotProduct, Fin.sum_univ_six]; ring_nf; try (simp [Complex.I_sq]; ring))
private lemma skew4Mat_mul_conjTranspose_self (x : Fin 6 → ℝ) :
    skew4Mat x * (skew4Mat x)ᴴ = ((dotProduct x x : ℝ) : ℂ) • (1 : Mat4C) := by
  have hT := congrArg Matrix.transpose (skew4Mat_conjTranspose_mul_self x)
  rwa [Matrix.transpose_mul, skew4Mat_transpose, skew4Mat_conjTranspose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_smul, Matrix.transpose_one] at hT
private lemma skew4Mat_anti {x y : Fin 6 → ℝ} (hxy : dotProduct x y = 0) :
    (skew4Mat x)ᴴ * skew4Mat y = -((skew4Mat y)ᴴ * skew4Mat x) ∧ skew4Mat x * (skew4Mat y)ᴴ = -(skew4Mat y * (skew4Mat x)ᴴ) := by
  have h1 : (skew4Mat x)ᴴ * skew4Mat y = -((skew4Mat y)ᴴ * skew4Mat x) := by
    have hyx : dotProduct y x = 0 := by rw [dotProduct_comm]; exact hxy
    have hdot : dotProduct (x + y) (x + y) = dotProduct x x + dotProduct y y := by simp [dotProduct, add_mul, mul_add, Finset.sum_add_distrib] at hxy hyx ⊢; linarith
    have h := skew4Mat_conjTranspose_mul_self (x + y)
    rw [skew4Mat_add, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, skew4Mat_conjTranspose_mul_self x, skew4Mat_conjTranspose_mul_self y, hdot, Complex.ofReal_add, add_smul] at h
    ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.add_apply] at hij; simp only [Matrix.neg_apply]; linear_combination hij
  refine ⟨h1, ?_⟩; have hT := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_mul, skew4Mat_transpose, skew4Mat_transpose, skew4Mat_conjTranspose_transpose, skew4Mat_conjTranspose_transpose,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at hT; exact neg_eq_iff_eq_neg.mp hT.symm
private lemma eSkew_unit (p : Fin 6) : (eSkew p)ᴴ * eSkew p = 1 ∧ eSkew p * (eSkew p)ᴴ = 1 := by
  have h1 : dotProduct (Pi.single p (1 : ℝ)) (Pi.single p (1 : ℝ)) = 1 := by simp [dotProduct, Pi.single_apply]
  exact ⟨by simpa [h1] using skew4Mat_conjTranspose_mul_self (Pi.single p (1 : ℝ)), by simpa [h1] using skew4Mat_mul_conjTranspose_self (Pi.single p (1 : ℝ))⟩
private lemma eSkew_anti {p q : Fin 6} (hpq : p ≠ q) :
    (eSkew p)ᴴ * eSkew q = -((eSkew q)ᴴ * eSkew p) ∧ eSkew p * (eSkew q)ᴴ = -(eSkew q * (eSkew p)ᴴ) :=
  skew4Mat_anti (by simp [dotProduct, Pi.single_apply, Finset.sum_ite_eq', hpq.symm])
private def su4PlaneBiv (p q : Fin 6) : Mat4C := eSkew q * (eSkew p)ᴴ
private def su4PlaneRotMat (p q : Fin 6) (θ : ℝ) : Mat4C := (Real.cos (θ / 2) : ℂ) • (1 : Mat4C) + (Real.sin (θ / 2) : ℂ) • su4PlaneBiv p q
private lemma su4PlaneBiv_props {p q : Fin 6} (hpq : p ≠ q) :
    (su4PlaneBiv p q)ᴴ = -su4PlaneBiv p q ∧ su4PlaneBiv p q * su4PlaneBiv p q = -1 ∧ (su4PlaneBiv p q)ᵀ = (eSkew p)ᴴ * eSkew q :=
  ⟨by rw [su4PlaneBiv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; exact (eSkew_anti hpq).2,
   by unfold su4PlaneBiv; calc _ = eSkew q * ((eSkew p)ᴴ * eSkew q) * (eSkew p)ᴴ := by simp [Matrix.mul_assoc]
        _ = -(eSkew q * (eSkew q)ᴴ) * (eSkew p * (eSkew p)ᴴ) := by rw [(eSkew_anti hpq).1]; simp [Matrix.mul_assoc]
        _ = -1 := by rw [(eSkew_unit q).2, (eSkew_unit p).2]; simp,
   by rw [su4PlaneBiv, Matrix.transpose_mul, skew4Mat_conjTranspose_transpose, skew4Mat_transpose]; simp⟩
private lemma su4PlaneRotMat_conj_basis {p q : Fin 6} (hpq : p ≠ q) (θ : ℝ) (r : Fin 6) :
    su4PlaneRotMat p q θ * eSkew r * (su4PlaneRotMat p q θ)ᵀ =
      if r = p then skew4Mat (Real.cos θ • Pi.single p (1 : ℝ) + Real.sin θ • Pi.single q (1 : ℝ))
      else if r = q then skew4Mat ((-Real.sin θ) • Pi.single p (1 : ℝ) + Real.cos θ • Pi.single q (1 : ℝ)) else eSkew r := by
  obtain ⟨_, hA2, hAT⟩ := su4PlaneBiv_props hpq
  have hcos : (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = (Real.cos θ : ℂ) := by
    have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq (θ / 2)] : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ)
  have hsin : 2 * (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = (Real.sin θ : ℂ) := by
    have h := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; exact_mod_cast (by linarith : 2 * Real.cos (θ / 2) * Real.sin (θ / 2) = Real.sin θ)
  have hcs1 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [show su4PlaneRotMat p q θ * eSkew r * (su4PlaneRotMat p q θ)ᵀ = ((Real.cos (θ / 2) : ℂ) ^ 2) • eSkew r +
      ((Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) • (su4PlaneBiv p q * eSkew r + eSkew r * (su4PlaneBiv p q)ᵀ) + ((Real.sin (θ / 2) : ℂ) ^ 2) • (su4PlaneBiv p q * eSkew r * (su4PlaneBiv p q)ᵀ) by
    ext i j; simp only [su4PlaneRotMat, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
  by_cases hrp : r = p
  · rw [hrp, if_pos rfl]; have h1 : su4PlaneBiv p q * eSkew p = eSkew q := by rw [su4PlaneBiv, Matrix.mul_assoc, (eSkew_unit p).1, Matrix.mul_one]
    rw [show su4PlaneBiv p q * eSkew p * (su4PlaneBiv p q)ᵀ = -eSkew p by rw [h1, hAT, (eSkew_anti hpq).1, Matrix.mul_neg, ← Matrix.mul_assoc, (eSkew_unit q).2, Matrix.one_mul],
      h1, show eSkew p * (su4PlaneBiv p q)ᵀ = eSkew q by rw [hAT, ← Matrix.mul_assoc, (eSkew_unit p).2, Matrix.one_mul], skew4Mat_add, skew4Mat_smul, skew4Mat_smul, ← hcos, ← hsin]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
  · by_cases hrq : r = q
    · rw [if_neg hrp, hrq, if_pos rfl]; have h1 : su4PlaneBiv p q * eSkew q = -eSkew p := by rw [su4PlaneBiv, Matrix.mul_assoc, (eSkew_anti hpq).1, Matrix.mul_neg, ← Matrix.mul_assoc, (eSkew_unit q).2, Matrix.one_mul]
      rw [show su4PlaneBiv p q * eSkew q * (su4PlaneBiv p q)ᵀ = -eSkew q by rw [h1, Matrix.neg_mul, hAT, ← Matrix.mul_assoc, (eSkew_unit p).2, Matrix.one_mul],
        h1, show eSkew q * (su4PlaneBiv p q)ᵀ = -eSkew p by rw [hAT, (eSkew_anti hpq).1, Matrix.mul_neg, ← Matrix.mul_assoc, (eSkew_unit q).2, Matrix.one_mul], skew4Mat_add, skew4Mat_smul, skew4Mat_smul, Complex.ofReal_neg, ← hcos, ← hsin]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
    · rw [if_neg hrp, if_neg hrq]
      have h1 : su4PlaneBiv p q * eSkew r = -(eSkew r * (su4PlaneBiv p q)ᵀ) := by
        calc eSkew q * (eSkew p)ᴴ * eSkew r = eSkew q * ((eSkew p)ᴴ * eSkew r) := by rw [Matrix.mul_assoc]
          _ = -(eSkew q * (eSkew r)ᴴ) * eSkew p := by rw [(eSkew_anti (Ne.symm hrp)).1]; simp [Matrix.mul_assoc]
          _ = eSkew r * ((eSkew q)ᴴ * eSkew p) := by rw [(eSkew_anti (Ne.symm hrq)).2]; simp [Matrix.mul_assoc]
          _ = -(eSkew r * (su4PlaneBiv p q)ᵀ) := by rw [(eSkew_anti hpq.symm).1, hAT]; simp
      rw [show su4PlaneBiv p q * eSkew r * (su4PlaneBiv p q)ᵀ = eSkew r by rw [h1, Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, hA2, Matrix.transpose_neg, Matrix.transpose_one]; simp,
        h1, neg_add_cancel, smul_zero, add_zero, ← add_smul, hcs1, one_smul]

/-- Closed-form `SU(4)` lift of the elementary `SO(6)` 2-plane rotation in the `(p, q)` plane. -/
def su4PlaneRot (p q : Fin 6) (hpq : p ≠ q) (θ : ℝ) : CompactSU 4 :=
  ⟨su4PlaneRotMat p q θ, ⟨Matrix.mem_unitaryGroup_iff.mpr (by
    obtain ⟨hAh, hA2, _⟩ := su4PlaneBiv_props hpq
    rw [show star (su4PlaneRotMat p q θ) = (Real.cos (θ / 2) : ℂ) • (1 : Mat4C) - (Real.sin (θ / 2) : ℂ) • su4PlaneBiv p q by
      rw [Matrix.star_eq_conjTranspose, su4PlaneRotMat, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hAh]; simp only [Complex.star_def, Complex.conj_ofReal, smul_neg, sub_eq_add_neg], su4PlaneRotMat]
    have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    ext i j; simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hA2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    linear_combination (1 : Mat4C) i j * hcs), by
    have hconj := pfaff4_conj (su4PlaneRotMat p q θ) (eSkew p) (skew4Mat_transpose _)
    rw [su4PlaneRotMat_conj_basis hpq θ p, if_pos rfl, pfaff4_skew4Mat, pfaff4_skew4Mat] at hconj
    have h1 : (∑ i : Fin 6, (Pi.single p (1 : ℝ) : Fin 6 → ℝ) i ^ 2) = (1 : ℝ) := by simp [Pi.single_apply]
    have h2 : (∑ i : Fin 6, (Real.cos θ • (Pi.single p (1 : ℝ) : Fin 6 → ℝ) + Real.sin θ • (Pi.single q (1 : ℝ) : Fin 6 → ℝ)) i ^ 2) = (1 : ℝ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc _ = ∑ i : Fin 6, (Real.cos θ ^ 2 * (Pi.single p (1 : ℝ) : Fin 6 → ℝ) i ^ 2 + Real.sin θ ^ 2 * (Pi.single q (1 : ℝ) : Fin 6 → ℝ) i ^ 2) := Finset.sum_congr rfl fun i _ => by
            have hdot : (Real.cos θ * (Pi.single p (1 : ℝ) : Fin 6 → ℝ) i) * (Real.sin θ * (Pi.single q (1 : ℝ) : Fin 6 → ℝ) i) = 0 := by by_cases hip : i = p <;> simp [Pi.single_apply, hip, hpq]
            linear_combination 2 * hdot
        _ = 1 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; simp [Pi.single_apply, Real.cos_sq_add_sin_sq]
    rw [h1, h2, Complex.ofReal_one, mul_one] at hconj; exact hconj.symm⟩⟩

private lemma spin6Mat_su4PlaneRot_mul {p q : Fin 6} (hpq : p ≠ q) (θ : ℝ) (M : Mat6R') (i j : Fin 6) :
    (spin6Mat (su4PlaneRot p q hpq θ) * M) i j = if i = p then Real.cos θ * M p j - Real.sin θ * M q j else if i = q then Real.sin θ * M p j + Real.cos θ * M q j else M i j := by
  have happly (r : Fin 6) : spin6Mat (su4PlaneRot p q hpq θ) i r =
      if r = p then Real.cos θ * (Pi.single p (1 : ℝ) : Fin 6 → ℝ) i + Real.sin θ * (Pi.single q (1 : ℝ) : Fin 6 → ℝ) i
      else if r = q then (-Real.sin θ) * (Pi.single p (1 : ℝ) : Fin 6 → ℝ) i + Real.cos θ * (Pi.single q (1 : ℝ) : Fin 6 → ℝ) i else (Pi.single r (1 : ℝ) : Fin 6 → ℝ) i := by
    have h := congrFun (LinearMap.toMatrix'_mulVec (spin6Action (su4PlaneRot p q hpq θ)) (Pi.single r (1 : ℝ))) i
    rw [show spin6Mat (su4PlaneRot p q hpq θ) i r = unskew4 (su4PlaneRotMat p q θ * eSkew r * (su4PlaneRotMat p q θ)ᵀ) i by simp [spin6Mat, Matrix.mulVec_single, spin6Action, su4PlaneRot] at h ⊢, su4PlaneRotMat_conj_basis hpq θ r]
    split_ifs <;> simp [unskew4_skew4Mat]
  rw [Matrix.mul_apply]; simp_rw [happly]; by_cases hip : i = p
  · rw [hip, if_pos rfl, Finset.sum_eq_add p q hpq (fun r _ ⟨hrp, hrq⟩ => by simp [hrp, hrq, Ne.symm hrp]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]; simp [hpq, hpq.symm]; ring
  · by_cases hiq : i = q
    · rw [if_neg hip, hiq, if_pos rfl, Finset.sum_eq_add p q hpq (fun r _ ⟨hrp, hrq⟩ => by simp [hrp, hrq, Ne.symm hrq]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]; simp [hpq.symm]
    · rw [if_neg hip, if_neg hiq, Finset.sum_eq_single i]
      · simp [hip, hiq]
      · intro r _ hri; split_ifs <;> simp [hip, hiq, hri.symm]
      · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_givens_angle (a b : ℝ) : ∃ θ : ℝ, Real.sin θ * a + Real.cos θ * b = 0 ∧ 0 ≤ Real.cos θ * a - Real.sin θ * b := by
  by_cases h0 : a = 0 ∧ b = 0
  · exact ⟨0, by simp [h0.1, h0.2], by simp [h0.1, h0.2]⟩
  · let z : ℂ := (a : ℂ) - (b : ℂ) * Complex.I
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr fun h => h0 ⟨by simpa [z] using congrArg Complex.re h, by have hi := congrArg Complex.im h; simp [z] at hi; exact hi⟩
    have hre : ‖z‖ * Real.cos z.arg = a := by simp [z, Complex.norm_mul_cos_arg];
    have him : ‖z‖ * Real.sin z.arg = -b := by simp [z, Complex.norm_mul_sin_arg]
    exact ⟨z.arg, (mul_eq_zero.mp (show ‖z‖ * (Real.sin z.arg * a + Real.cos z.arg * b) = 0 by linear_combination a * him + b * hre)).resolve_left hn.ne',
      nonneg_of_mul_nonneg_right (by rw [show ‖z‖ * (Real.cos z.arg * a - Real.sin z.arg * b) = a ^ 2 + b ^ 2 by linear_combination a * hre - b * him]; positivity) hn⟩

private lemma so6_row_of_col_fixed (R : CompactSO6) (c : Fin 6) (hc : ∀ i : Fin 6, R.1.1 i c = if i = c then 1 else 0) (j : Fin 6) : R.1.1 c j = if c = j then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp R.1.2) c) j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single c] at h
  · simpa [Matrix.transpose_apply, hc c] using h
  · intro i _ hic; simp [Matrix.transpose_apply, hc i, hic]
  · intro h'; exact absurd (Finset.mem_univ c) h'

private lemma so6_col_zero_below (k : Fin 6) (R : CompactSO6) (hprev : ∀ c : Fin 6, c.1 < k.1 → ∀ i : Fin 6, R.1.1 i c = if i = c then 1 else 0) :
    ∀ m : ℕ, k.1 + 1 ≤ m → m ≤ 6 → ∃ U : CompactSU 4, (∀ c : Fin 6, c.1 < k.1 → ∀ i : Fin 6, (spin6ToSO6 U * R).1.1 i c = if i = c then 1 else 0) ∧
      (∀ j : Fin 6, k.1 < j.1 → j.1 < m → (spin6ToSO6 U * R).1.1 j k = 0) ∧ (k.1 + 1 < m → 0 ≤ (spin6ToSO6 U * R).1.1 k k) := by
  intro m hm_lo hm_hi; induction m with
  | zero => omega
  | succ n ih =>
    by_cases hbase : n = k.1
    · exact ⟨1, by simpa using hprev, fun j hj1 hj2 => by omega, fun h => by omega⟩
    · obtain ⟨U, hUprev, hUzero, _⟩ := ih (by omega) (by omega); set Q₁ : CompactSO6 := spin6ToSO6 U * R; let q : Fin 6 := ⟨n, by omega⟩
      have hkq : k ≠ q := fun h => hbase (congrArg Fin.val h).symm; obtain ⟨θ, hzero, hnn⟩ := exists_givens_angle (Q₁.1.1 k k) (Q₁.1.1 q k)
      have hmul (i j : Fin 6) : (spin6ToSO6 (su4PlaneRot k q hkq θ * U) * R).1.1 i j = (spin6Mat (su4PlaneRot k q hkq θ) * Q₁.1.1) i j := by rw [map_mul, mul_assoc]; rfl
      refine ⟨su4PlaneRot k q hkq θ * U, ?_, ?_, fun _ => by rw [hmul, spin6Mat_su4PlaneRot_mul hkq θ Q₁.1.1 k k, if_pos rfl]; exact hnn⟩
      · intro c hc i; rw [hmul, spin6Mat_su4PlaneRot_mul hkq θ Q₁.1.1 i c]
        have hkc : Q₁.1.1 k c = 0 := by rw [hUprev c hc k, if_neg (fun h => by have := congrArg Fin.val h; omega)]
        have hqc : Q₁.1.1 q c = 0 := by rw [hUprev c hc q, if_neg (fun h => by have := congrArg Fin.val h; change n = c.1 at this; omega)]
        by_cases hik : i = k
        · subst hik; rw [if_pos rfl, hkc, hqc, if_neg (fun h => by have := congrArg Fin.val h; omega)]; ring
        · by_cases hiq : i = q
          · subst hiq; rw [if_neg hik, if_pos rfl, hkc, hqc, if_neg (fun h => by have := congrArg Fin.val h; change n = c.1 at this; omega)]; ring
          · rw [if_neg hik, if_neg hiq]; exact hUprev c hc i
      · intro j hj1 hj2; rw [hmul, spin6Mat_su4PlaneRot_mul hkq θ Q₁.1.1 j k]; by_cases hjq : j = q
        · subst hjq; rw [if_neg hkq.symm, if_pos rfl]; exact hzero
        · rw [if_neg (fun h => by have := congrArg Fin.val h; omega), if_neg hjq]; exact hUzero j hj1 (by have : j.1 ≠ n := fun h => hjq (Fin.ext h); omega)

/-- **Surjectivity of `Spin(6) = SU(4) → SO(6)`:** every `R ∈ CompactSO6` lifts to `CompactSU 4`. -/
theorem spin6ToSO6_surjective : Function.Surjective spin6ToSO6 := by
  intro R
  have hcol : ∀ m : ℕ, m ≤ 5 → ∃ U : CompactSU 4, ∀ c : Fin 6, c.1 < m → ∀ i : Fin 6, (spin6ToSO6 U * R).1.1 i c = if i = c then 1 else 0 := by
    intro m hm; induction m with
    | zero => exact ⟨1, fun c hc => by omega⟩
    | succ k ih =>
      obtain ⟨U, hU⟩ := ih (by omega); set Q₁ : CompactSO6 := spin6ToSO6 U * R; let kf : Fin 6 := ⟨k, by omega⟩
      obtain ⟨V, hVprev, hVzero, hVnn⟩ := so6_col_zero_below kf Q₁ hU 6 (by change k + 1 ≤ 6; omega) (le_refl 6)
      refine ⟨V * U, fun c hc i => ?_⟩; rw [map_mul, mul_assoc]; by_cases hck : c.1 < k
      · exact hVprev c hck i
      · have hceq : c = kf := Fin.ext (by change c.1 = k; omega); subst hceq
        have hzero_ne (j : Fin 6) (hjk : j ≠ kf) : (spin6ToSO6 V * Q₁).1.1 j kf = 0 := by
          rcases lt_or_gt_of_ne (fun h : j.1 = kf.1 => hjk (Fin.ext h)) with hlt | hgt
          · rw [so6_row_of_col_fixed (spin6ToSO6 V * Q₁) j (hVprev j hlt) kf, if_neg hjk]
          · exact hVzero j hgt j.isLt
        have hnorm : ((spin6ToSO6 V * Q₁).1.1 kf kf) ^ 2 = 1 := by
          have ho := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp (spin6ToSO6 V * Q₁).1.2) kf) kf
          rw [Matrix.mul_apply, Matrix.one_apply, if_pos rfl, Finset.sum_eq_single kf] at ho
          · simpa [sq, Matrix.transpose_apply] using ho
          · intro j _ hjk; simp [Matrix.transpose_apply, hzero_ne j hjk]
          · intro h'; exact absurd (Finset.mem_univ kf) h'
        have hdiag1 : (spin6ToSO6 V * Q₁).1.1 kf kf = 1 := by have hnn' := hVnn (by change k + 1 < 6; omega); rcases sq_eq_one_iff.mp hnorm with h1 | hm1 <;> [exact h1; linarith]
        by_cases hik : i = kf <;> [(subst hik; simpa using hdiag1); (rw [if_neg hik]; exact hzero_ne i hik)]
  obtain ⟨U, hU⟩ := hcol 5 (le_refl 5); set Q' : CompactSO6 := spin6ToSO6 U * R
  have hdiag : Q'.1.1 = Matrix.diagonal fun i : Fin 6 => if i.1 < 5 then (1 : ℝ) else Q'.1.1 5 5 := by
    ext i j; by_cases hj : j.1 < 5
    · rw [hU j hj i, Matrix.diagonal_apply]; by_cases hij : i = j <;> [(subst hij; simp [hj]); simp [hij]]
    · have hj5 : j = 5 := Fin.ext (by omega); subst hj5; by_cases hi : i.1 < 5
      · rw [so6_row_of_col_fixed Q' i (hU i hi) 5, Matrix.diagonal_apply]; have hi5 : i ≠ 5 := fun h => by rw [h] at hi; exact absurd hi (by decide)
        rw [if_neg hi5, if_neg hi5]
      · have hi5 : i = 5 := Fin.ext (by omega); subst hi5; simp
  have hdet := Q'.2; rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_six] at hdet
  have hd5 : Q'.1.1 5 5 = 1 := by
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).1 = 3 from rfl, show (4 : Fin 6).1 = 4 from rfl, show (5 : Fin 6).1 = 5 from rfl,
      show (0 : ℕ) < 5 by decide, show (1 : ℕ) < 5 by decide, show (2 : ℕ) < 5 by decide, show (3 : ℕ) < 5 by decide, show (4 : ℕ) < 5 by decide, show ¬((5 : ℕ) < 5) by decide, ↓reduceIte, one_mul] at hdet; exact hdet
  have hQ'1 : Q' = 1 := Subtype.ext (Subtype.ext (by change Q'.1.1 = 1; rw [hdiag, hd5]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]))
  exact ⟨U⁻¹, by rw [map_inv, ← mul_one (spin6ToSO6 U)⁻¹, ← show spin6ToSO6 U * R = 1 from hQ'1, ← mul_assoc, inv_mul_cancel, one_mul]⟩

/-- `spin6ToSO6 : CompactSU 4 →* CompactSO6` is continuous. -/
theorem continuous_spin6ToSO6 : Continuous spin6ToSO6 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j => ?_) _) _
  have hentry (a b : Fin 4) : Continuous (fun U : CompactSU 4 => (U.1 * eSkew j * U.1ᵀ) a b) := by
    have hU (r c : Fin 4) : Continuous (fun U : CompactSU 4 => U.1 r c) := (continuous_apply c).comp ((continuous_apply r).comp continuous_subtype_val)
    simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact continuous_finsetSum _ fun k _ => (continuous_finsetSum _ fun l _ => (hU a l).mul continuous_const).mul (hU b k)
  rw [show (fun U : CompactSU 4 => spin6Mat U i j) = fun U => unskew4 (U.1 * eSkew j * U.1ᵀ) i from funext fun U => by
    have h := congrFun (LinearMap.toMatrix'_mulVec (spin6Action U) (Pi.single j (1 : ℝ))) i; simp [spin6Mat, spin6Action, Matrix.mulVec_single] at h ⊢]
  fin_cases i <;> dsimp only [unskew4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
    first | exact Complex.continuous_re.comp (hentry _ _) | exact Complex.continuous_im.comp (hentry _ _)

/-! ### 2. Unique Bi-Invariant Mathlib Haar Probability Measure on `CompactSO6` -/

private lemma continuous_so6Val : Continuous (fun R : CompactSO6 => R.1.1) := continuous_subtype_val.comp continuous_subtype_val
private lemma continuous_so6Trace : Continuous (fun R : CompactSO6 => (R.1.1.trace : ℂ)) :=
  Complex.continuous_ofReal.comp <| continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp continuous_so6Val)
instance (priority := low) instIsTopologicalGroupCompactSO6 : IsTopologicalGroup CompactSO6 where
  continuous_mul := Continuous.subtype_mk (Continuous.subtype_mk ((continuous_so6Val.comp continuous_fst).mul (continuous_so6Val.comp continuous_snd)) _) _
  continuous_inv := Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp ((continuous_apply j).comp continuous_so6Val)) _) _
instance instMeasurableSpaceCompactSO6 : MeasurableSpace CompactSO6 := borel CompactSO6
instance instBorelSpaceCompactSO6 : BorelSpace CompactSO6 := ⟨rfl⟩
/-- `CompactSO6` is compact (continuous image of compact `CompactSU 4` under `spin6ToSO6`). -/
instance compactSO6_compactSpace : CompactSpace CompactSO6 := ⟨by rw [← spin6ToSO6_surjective.range_eq]; exact isCompact_range continuous_spin6ToSO6⟩
/-- Normalized bi-invariant Haar probability measure on `CompactSO6`, pushed forward from `SU(4)`. -/
def so6HaarMeasure : Measure CompactSO6 := (suNHaarMeasure 4).map spin6ToSO6
instance so6HaarMeasure_isProbability : IsProbabilityMeasure so6HaarMeasure := Measure.isProbabilityMeasure_map continuous_spin6ToSO6.aemeasurable
instance so6HaarMeasure_isMulLeftInvariant : Measure.IsMulLeftInvariant so6HaarMeasure := ⟨fun R => by
  obtain ⟨U, rfl⟩ := spin6ToSO6_surjective R
  rw [so6HaarMeasure, Measure.map_map (continuous_const_mul _).measurable continuous_spin6ToSO6.measurable,
    show (fun S : CompactSO6 => spin6ToSO6 U * S) ∘ spin6ToSO6 = spin6ToSO6 ∘ (fun V : CompactSU 4 => U * V) from funext fun V => (map_mul spin6ToSO6 U V).symm,
    ← Measure.map_map continuous_spin6ToSO6.measurable (continuous_const_mul U).measurable, map_mul_left_eq_self]⟩
instance so6HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant so6HaarMeasure := ⟨fun R => by
  obtain ⟨U, rfl⟩ := spin6ToSO6_surjective R
  rw [so6HaarMeasure, Measure.map_map (continuous_mul_const _).measurable continuous_spin6ToSO6.measurable,
    show (fun S : CompactSO6 => S * spin6ToSO6 U) ∘ spin6ToSO6 = spin6ToSO6 ∘ (fun V : CompactSU 4 => V * U) from funext fun V => (map_mul spin6ToSO6 V U).symm,
    ← Measure.map_map continuous_spin6ToSO6.measurable (continuous_mul_const U).measurable, map_mul_right_eq_self]⟩
instance so6HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure so6HaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior so6HaarMeasure Set.univ isCompact_univ (by simp [Set.univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])
/-- Uniqueness of normalized Haar probability measure on `CompactSO6`. -/
theorem so6HaarMeasure_unique (μ : Measure CompactSO6) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = so6HaarMeasure :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ so6HaarMeasure

/-! ### 3. Rank-3 `SO(6)` Maximal Torus, `D₃` Weyl Density, and Haar-Measure Weyl Integration -/

private lemma suNTorusDiag4_eq (θ : Fin 3 → ℝ) (i : Fin 4) : suNTorusDiag 4 θ i = Complex.exp ((suNAngle 4 θ i : ℂ) * Complex.I) := by
  change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle 4 θ i : ℂ) * Complex.I) = _; simp
private lemma prod_fin4_lt {α : Type*} [CommMonoid α] (f : Fin 4 → Fin 4 → α) :
    (∏ i : Fin 4, ∏ j ∈ Finset.univ.filter (i < ·), f i j) = f 0 1 * f 0 2 * f 0 3 * f 1 2 * f 1 3 * f 2 3 := by
  rw [Fin.prod_univ_four, show Finset.univ.filter ((0 : Fin 4) < ·) = {1, 2, 3} by decide, show Finset.univ.filter ((1 : Fin 4) < ·) = {2, 3} by decide,
    show Finset.univ.filter ((2 : Fin 4) < ·) = {3} by decide, show Finset.univ.filter ((3 : Fin 4) < ·) = ∅ by decide]; simp [mul_assoc]
/-- Standard 3-block `2 × 2` rotation matrix in `SO(6)` with eigenangles `(α₁, α₂, α₃)`. -/
def so6TorusMat (α₁ α₂ α₃ : ℝ) : Mat6R' :=
  ![![Real.cos α₁, -Real.sin α₁, 0, 0, 0, 0], ![Real.sin α₁, Real.cos α₁, 0, 0, 0, 0], ![0, 0, Real.cos α₂, -Real.sin α₂, 0, 0],
    ![0, 0, Real.sin α₂, Real.cos α₂, 0, 0], ![0, 0, 0, 0, Real.cos α₃, -Real.sin α₃], ![0, 0, 0, 0, Real.sin α₃, Real.cos α₃]]
private lemma spin6Mat_suNTorus_eq (θ : Fin 3 → ℝ) : spin6Mat (suNTorus 4 θ) = so6TorusMat (θ 0 + θ 1) (θ 0 + θ 2) (-(θ 1 + θ 2)) := by
  ext i j
  have hcol : spin6Mat (suNTorus 4 θ) i j = unskew4 ((suNTorus 4 θ).1 * eSkew j * (suNTorus 4 θ).1ᵀ) i := by
    have h := congrFun (LinearMap.toMatrix'_mulVec (spin6Action (suNTorus 4 θ)) (Pi.single j (1 : ℝ))) i; simp [spin6Mat, spin6Action, Matrix.mulVec_single] at h ⊢
  have hdiag (a b : Fin 4) : ((suNTorus 4 θ).1 * eSkew j * (suNTorus 4 θ).1ᵀ) a b = Complex.exp (((suNAngle 4 θ a + suNAngle 4 θ b : ℝ) : ℂ) * Complex.I) * eSkew j a b := by
    change (Matrix.diagonal (suNTorusDiag 4 θ) * eSkew j * (Matrix.diagonal (suNTorusDiag 4 θ))ᵀ) a b = _
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]; simp only [suNTorusDiag4_eq, Complex.ofReal_add]; rw [mul_right_comm, ← Complex.exp_add]; congr 2; ring
  have ha01 : suNAngle 4 θ 0 + suNAngle 4 θ 1 = θ 0 + θ 1 := by simp [suNAngle]
  have ha02 : suNAngle 4 θ 0 + suNAngle 4 θ 2 = θ 0 + θ 2 := by simp [suNAngle]
  have ha03 : suNAngle 4 θ 0 + suNAngle 4 θ 3 = -(θ 1 + θ 2) := by simp [suNAngle, Fin.sum_univ_three]; ring
  rw [hcol]; fin_cases i <;> dsimp [unskew4] <;> rw [hdiag]
  all_goals first | rw [ha01] | rw [ha02] | rw [ha03]
  all_goals fin_cases j <;> simp [eSkew, skew4Mat, so6TorusMat, Complex.exp_mul_I, -Complex.ofReal_add, -Complex.ofReal_neg, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
private lemma spin6Mat_suNTorus_hit (α₁ α₂ α₃ : ℝ) : ∃ θ : Fin 3 → ℝ, spin6Mat (suNTorus 4 θ) = so6TorusMat α₁ α₂ α₃ :=
  ⟨![(α₁ + α₂ + α₃) / 2, (α₁ - α₂ - α₃) / 2, (-α₁ + α₂ - α₃) / 2], by rw [spin6Mat_suNTorus_eq]; congr 1 <;> simp <;> ring⟩
/-- Rank-3 maximal torus `T³ ⊂ CompactSO6` parameterized by three rotation angles `(α₁, α₂, α₃)`. -/
def so6Torus (α₁ α₂ α₃ : ℝ) : CompactSO6 :=
  ⟨⟨so6TorusMat α₁ α₂ α₃, by obtain ⟨θ, hθ⟩ := spin6Mat_suNTorus_hit α₁ α₂ α₃; rw [← hθ]; exact (spin6ToSO6 (suNTorus 4 θ)).1.2⟩,
   by obtain ⟨θ, hθ⟩ := spin6Mat_suNTorus_hit α₁ α₂ α₃; change (so6TorusMat α₁ α₂ α₃).det = 1; rw [← hθ]; exact (spin6ToSO6 (suNTorus 4 θ)).2⟩
/-- Exact double-cover torus map: `spin6ToSO6 (suNTorus 4 θ) = so6Torus (θ₀ + θ₁, θ₀ + θ₂, -(θ₁ + θ₂))`. -/
theorem spin6ToSO6_suNTorus (θ : Fin 3 → ℝ) : spin6ToSO6 (suNTorus 4 θ) = so6Torus (θ 0 + θ 1) (θ 0 + θ 2) (-(θ 1 + θ 2)) := Subtype.ext (Subtype.ext (spin6Mat_suNTorus_eq θ))
/-- The `D₃` Weyl density `|Δ_{D₃}(α₁, α₂, α₃)|² = 64 (cos α₁ - cos α₂)² (cos α₁ - cos α₃)² (cos α₂ - cos α₃)²`. -/
def so6WeylDensity (α₁ α₂ α₃ : ℝ) : ℝ := 64 * (Real.cos α₁ - Real.cos α₂) ^ 2 * (Real.cos α₁ - Real.cos α₃) ^ 2 * (Real.cos α₂ - Real.cos α₃) ^ 2
/-- Exact match between the `A₃ = SU(4)` and `D₃ = SO(6)` Weyl densities under the double-cover torus map. -/
theorem suNWeylDensity_four_eq_so6WeylDensity (θ : Fin 3 → ℝ) : suNWeylDensity 4 θ = so6WeylDensity (θ 0 + θ 1) (θ 0 + θ 2) (-(θ 1 + θ 2)) := by
  have hnorm (a b : ℝ) : ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ^ 2 = 2 * (1 - Real.cos (a - b)) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I, Complex.exp_mul_I, Real.cos_sub]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    linear_combination Real.cos_sq_add_sin_sq a + Real.cos_sq_add_sin_sq b
  have hpair (x y : ℝ) : 4 * (1 - Real.cos (x - y)) * (1 - Real.cos (x + y)) = 4 * (Real.cos x - Real.cos y) ^ 2 := by
    rw [Real.cos_sub, Real.cos_add]; linear_combination -4 * Real.sin y ^ 2 * Real.sin_sq x - 4 * (1 - Real.cos x ^ 2) * Real.sin_sq y
  rw [suNWeylDensity, suNWeylDenom_eq_vandermonde, prod_fin4_lt]; simp only [norm_mul, mul_pow, suNTorusDiag4_eq, hnorm]
  set α₁ := θ 0 + θ 1; set α₂ := θ 0 + θ 2; set α₃ := -(θ 1 + θ 2)
  rw [show suNAngle 4 θ 0 - suNAngle 4 θ 1 = α₂ + α₃ by simp [suNAngle, α₂, α₃]; ring, show suNAngle 4 θ 0 - suNAngle 4 θ 2 = α₁ + α₃ by simp [suNAngle, α₁, α₃]; ring,
    show suNAngle 4 θ 0 - suNAngle 4 θ 3 = α₁ + α₂ by simp [suNAngle, Fin.sum_univ_three, α₁, α₂]; ring, show suNAngle 4 θ 1 - suNAngle 4 θ 2 = α₁ - α₂ by simp [suNAngle, α₁, α₂],
    show suNAngle 4 θ 1 - suNAngle 4 θ 3 = α₁ - α₃ by simp [suNAngle, Fin.sum_univ_three, α₁, α₃]; ring, show suNAngle 4 θ 2 - suNAngle 4 θ 3 = α₂ - α₃ by simp [suNAngle, Fin.sum_univ_three, α₂, α₃]; ring, so6WeylDensity]
  calc _ = (4 * (1 - Real.cos (α₁ - α₂)) * (1 - Real.cos (α₁ + α₂))) * (4 * (1 - Real.cos (α₁ - α₃)) * (1 - Real.cos (α₁ + α₃))) * (4 * (1 - Real.cos (α₂ - α₃)) * (1 - Real.cos (α₂ + α₃))) := by ring
    _ = _ := by rw [hpair α₁ α₂, hpair α₁ α₃, hpair α₂ α₃]; ring

/-- **Rank-3 `SO(6)` Haar-Measure Weyl Integration Formula (pullback form).** -/
theorem compactSO6_haar_weyl_integration (f : CompactSO6 → ℂ) (hcont : Continuous f) (hclass : ∀ R S : CompactSO6, f (R * S * R⁻¹) = f S) :
    ∫ R : CompactSO6, f R ∂so6HaarMeasure = suNWeylIntegral 4 (fun θ => f (spin6ToSO6 (suNTorus 4 θ))) := by
  rw [so6HaarMeasure, integral_map continuous_spin6ToSO6.aemeasurable hcont.aestronglyMeasurable]
  exact compactSUN_haar_weyl_integration (by norm_num : 2 ≤ 4) (fun U => f (spin6ToSO6 U)) (hcont.comp continuous_spin6ToSO6) fun V U => by simpa [map_mul, map_inv] using hclass (spin6ToSO6 V) (spin6ToSO6 U)
/-- Rank-3 `SO(6)` Weyl integration formula for any normalized Haar probability measure `μ`. -/
theorem compactSO6_haar_weyl_integration_measure (μ : Measure CompactSO6) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactSO6 → ℂ) (hcont : Continuous f) (hclass : ∀ R S : CompactSO6, f (R * S * R⁻¹) = f S) :
    ∫ R : CompactSO6, f R ∂μ = suNWeylIntegral 4 (fun θ => f (spin6ToSO6 (suNTorus 4 θ))) := by rw [so6HaarMeasure_unique μ]; exact compactSO6_haar_weyl_integration f hcont hclass

private lemma integral_swap_2pi {F : ℝ → ℝ → ℂ} (hF : Continuous (Function.uncurry F)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), F x y) = ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), F x y := by
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact MeasureTheory.integral_integral_swap <| by rw [Measure.prod_restrict]; exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
private lemma torusIntegral3_doubleCover_change_of_vars (G : ℝ → ℝ → ℝ → ℂ) (hcont : Continuous (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2))
    (hp1 : ∀ b c, Function.Periodic (fun a => G a b c) (2 * Real.pi)) (hp2 : ∀ a c, Function.Periodic (fun b => G a b c) (2 * Real.pi)) (hp3 : ∀ a b, Function.Periodic (fun c => G a b c) (2 * Real.pi)) :
    torusIntegral 3 (fun θ => G (θ 0 + θ 1) (θ 0 + θ 2) (-(θ 1 + θ 2))) = ∫ α₁ in (0 : ℝ)..(2 * Real.pi), ∫ α₂ in (0 : ℝ)..(2 * Real.pi), ∫ α₃ in (0 : ℝ)..(2 * Real.pi), G α₁ α₂ α₃ := by
  rw [show torusIntegral 3 (fun θ => G (θ 0 + θ 1) (θ 0 + θ 2) (-(θ 1 + θ 2))) = ∫ t₀ in (0 : ℝ)..(2 * Real.pi), ∫ t₁ in (0 : ℝ)..(2 * Real.pi), ∫ t₂ in (0 : ℝ)..(2 * Real.pi), G (t₀ + t₁) (t₀ + t₂) (-(t₁ + t₂)) from by simp only [torusIntegral]; rfl]
  have hstep1 (t₀ t₁ : ℝ) : ∫ t₂ in (0 : ℝ)..(2 * Real.pi), G (t₀ + t₁) (t₀ + t₂) (-(t₁ + t₂)) = ∫ α₃ in (0 : ℝ)..(2 * Real.pi), G (t₀ + t₁) (t₀ - t₁ - α₃) α₃ := by
    let g : ℝ → ℂ := fun u => G (t₀ + t₁) (t₀ - t₁ - u) u
    have hper : Function.Periodic g (2 * Real.pi) := fun u => by
      dsimp only [g]; rw [show G (t₀ + t₁) (t₀ - t₁ - (u + 2 * Real.pi)) (u + 2 * Real.pi) = G (t₀ + t₁) (t₀ - t₁ - (u + 2 * Real.pi)) u from hp3 _ _ u,
        show t₀ - t₁ - (u + 2 * Real.pi) = t₀ - t₁ - u - 2 * Real.pi by ring, ← show G (t₀ + t₁) (t₀ - t₁ - u - 2 * Real.pi + 2 * Real.pi) u = G (t₀ + t₁) (t₀ - t₁ - u - 2 * Real.pi) u from hp2 _ u _]; congr 1; ring
    simp_rw [show ∀ t₂ : ℝ, G (t₀ + t₁) (t₀ + t₂) (-(t₁ + t₂)) = g (-t₁ - t₂) from fun t₂ => by dsimp only [g]; congr 1 <;> ring]
    rw [intervalIntegral.integral_comp_sub_left g (-t₁)]; simpa [sub_add_cancel] using hper.intervalIntegral_add_eq (-t₁ - 2 * Real.pi) 0
  have hstep2 (t₀ α₃ : ℝ) : ∫ t₁ in (0 : ℝ)..(2 * Real.pi), G (t₀ + t₁) (t₀ - t₁ - α₃) α₃ = ∫ α₁ in (0 : ℝ)..(2 * Real.pi), G α₁ (2 * t₀ - α₁ - α₃) α₃ := by
    let g : ℝ → ℂ := fun a => G a (2 * t₀ - a - α₃) α₃
    have hper : Function.Periodic g (2 * Real.pi) := fun a => by
      dsimp only [g]; rw [show G (a + 2 * Real.pi) (2 * t₀ - (a + 2 * Real.pi) - α₃) α₃ = G a (2 * t₀ - (a + 2 * Real.pi) - α₃) α₃ from hp1 _ α₃ a,
        show 2 * t₀ - (a + 2 * Real.pi) - α₃ = 2 * t₀ - a - α₃ - 2 * Real.pi by ring, ← show G a (2 * t₀ - a - α₃ - 2 * Real.pi + 2 * Real.pi) α₃ = G a (2 * t₀ - a - α₃ - 2 * Real.pi) α₃ from hp2 a α₃ _]; congr 1; ring
    simp_rw [show ∀ t₁ : ℝ, G (t₀ + t₁) (t₀ - t₁ - α₃) α₃ = g (t₁ + t₀) from fun t₁ => by dsimp only [g]; congr 1 <;> ring]
    rw [intervalIntegral.integral_comp_add_right g t₀]; simpa [add_comm] using hper.intervalIntegral_add_eq t₀ 0
  have hstep3 (α₃ α₁ : ℝ) : ∫ t₀ in (0 : ℝ)..(2 * Real.pi), G α₁ (2 * t₀ - α₁ - α₃) α₃ = ∫ α₂ in (0 : ℝ)..(2 * Real.pi), G α₁ α₂ α₃ := by
    let g : ℝ → ℂ := fun x => G α₁ x α₃; have hgc : Continuous g := hcont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hsub := intervalIntegral.integral_comp_mul_sub (f := g) (a := (0 : ℝ)) (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num) (α₁ + α₃); simp only [mul_zero, zero_sub, inv_eq_one_div, Complex.real_smul] at hsub
    simp_rw [show ∀ t₀ : ℝ, G α₁ (2 * t₀ - α₁ - α₃) α₃ = g (2 * t₀ - (α₁ + α₃)) from fun t₀ => by dsimp only [g]; congr 1; ring]
    rw [hsub, (intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable (μ := volume) (-(α₁ + α₃)) (2 * Real.pi - (α₁ + α₃))) (hgc.intervalIntegrable (μ := volume) (2 * Real.pi - (α₁ + α₃)) (2 * (2 * Real.pi) - (α₁ + α₃)))).symm,
      show ∫ x in (-(α₁ + α₃))..(2 * Real.pi - (α₁ + α₃)), g x = ∫ x in (0 : ℝ)..(2 * Real.pi), g x by simpa [sub_eq_add_neg, add_comm] using (hp2 α₁ α₃).intervalIntegral_add_eq (-(α₁ + α₃)) 0,
      show ∫ x in (2 * Real.pi - (α₁ + α₃))..(2 * (2 * Real.pi) - (α₁ + α₃)), g x = ∫ x in (0 : ℝ)..(2 * Real.pi), g x by simpa [show (2 * Real.pi - (α₁ + α₃)) + 2 * Real.pi = 2 * (2 * Real.pi) - (α₁ + α₃) by ring] using (hp2 α₁ α₃).intervalIntegral_add_eq (2 * Real.pi - (α₁ + α₃)) 0]
    push_cast; ring
  simp_rw [hstep1, fun t₀ => integral_swap_2pi (F := fun t₁ α₃ => G (t₀ + t₁) (t₀ - t₁ - α₃) α₃) (by fun_prop), hstep2]
  rw [integral_swap_2pi (F := fun t₀ α₃ => ∫ α₁ in (0 : ℝ)..(2 * Real.pi), G α₁ (2 * t₀ - α₁ - α₃) α₃) (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun (p : ℝ × ℝ) α₁ => G α₁ (2 * p.1 - α₁ - p.2) p.2) (by fun_prop) 0 (2 * Real.pi))]
  simp_rw [fun α₃ => integral_swap_2pi (F := fun t₀ α₁ => G α₁ (2 * t₀ - α₁ - α₃) α₃) (by fun_prop), hstep3]
  rw [integral_swap_2pi (F := fun α₃ α₁ => ∫ α₂ in (0 : ℝ)..(2 * Real.pi), G α₁ α₂ α₃) (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun (p : ℝ × ℝ) α₂ => G p.2 α₂ p.1) (by fun_prop) 0 (2 * Real.pi))]
  exact intervalIntegral.integral_congr fun α₁ _ => integral_swap_2pi (F := fun α₃ α₂ => G α₁ α₂ α₃) (by fun_prop)

/-- **Rank-3 `SO(6)` Haar-Measure Weyl Integration Formula (3-angle `D₃` torus form).** -/
theorem compactSO6_haar_weyl_integration_torus (f : CompactSO6 → ℂ) (hcont : Continuous f) (hclass : ∀ R S : CompactSO6, f (R * S * R⁻¹) = f S) :
    ∫ R : CompactSO6, f R ∂so6HaarMeasure = ((1 : ℂ) / (24 * (2 * Real.pi : ℂ) ^ 3)) *
      ∫ α₁ in (0 : ℝ)..(2 * Real.pi), ∫ α₂ in (0 : ℝ)..(2 * Real.pi), ∫ α₃ in (0 : ℝ)..(2 * Real.pi), f (so6Torus α₁ α₂ α₃) * ((so6WeylDensity α₁ α₂ α₃ : ℝ) : ℂ) := by
  rw [compactSO6_haar_weyl_integration f hcont hclass, suNWeylIntegral]; simp_rw [spin6ToSO6_suNTorus, suNWeylDensity_four_eq_so6WeylDensity]
  rw [show ((Nat.factorial 4 : ℂ) * (2 * Real.pi : ℂ) ^ (4 - 1)) = 24 * (2 * Real.pi : ℂ) ^ 3 by norm_num [Nat.factorial]]; congr 1
  have htor_c : Continuous (fun p : ℝ × ℝ × ℝ => so6Torus p.1 p.2.1 p.2.2) := Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j => by
    change Continuous (fun p : ℝ × ℝ × ℝ => so6TorusMat p.1 p.2.1 p.2.2 i j); fin_cases i <;> fin_cases j <;> simp [so6TorusMat] <;> fun_prop) _) _
  let G : ℝ → ℝ → ℝ → ℂ := fun a b c => f (so6Torus a b c) * ((so6WeylDensity a b c : ℝ) : ℂ)
  have hper (a b c : ℝ) : so6Torus (a + 2 * Real.pi) b c = so6Torus a b c ∧ so6Torus a (b + 2 * Real.pi) c = so6Torus a b c ∧ so6Torus a b (c + 2 * Real.pi) = so6Torus a b c := by
    refine ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_)⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [so6Torus, so6TorusMat, Real.cos_add_two_pi, Real.sin_add_two_pi])
  exact torusIntegral3_doubleCover_change_of_vars G ((hcont.comp htor_c).mul (Complex.continuous_ofReal.comp (by unfold so6WeylDensity; fun_prop)))
    (fun b c a => by dsimp only [G]; rw [(hper a b c).1]; simp [so6WeylDensity, Real.cos_add_two_pi])
    (fun a c b => by dsimp only [G]; rw [(hper a b c).2.1]; simp [so6WeylDensity, Real.cos_add_two_pi])
    (fun a b c => by dsimp only [G]; rw [(hper a b c).2.2]; simp [so6WeylDensity, Real.cos_add_two_pi])

/-! ### 4. Single-Valued `SO(6)` Schur Class Functions, Character Orthogonality, and Sanity Checks -/

private lemma su4_class_eq_zero_of_weylDenom_mul {g : CompactSU 4 → ℂ} (hg : Continuous g)
    (hclass : ∀ V U : CompactSU 4, g (V * U * V⁻¹) = g U) (h0 : ∀ θ : Fin 3 → ℝ, suNWeylDenom 4 θ * g (suNTorus 4 θ) = 0) (U : CompactSU 4) : g U = 0 := by
  have h1 := compactSUN_haar_weyl_integration (by norm_num : 2 ≤ 4) (fun X => ((‖g X‖ ^ 2 : ℝ) : ℂ)) (Complex.continuous_ofReal.comp ((continuous_norm.comp hg).pow 2)) (fun V X => by rw [hclass])
  rw [show suNWeylIntegral 4 (fun θ => ((‖g (suNTorus 4 θ)‖ ^ 2 : ℝ) : ℂ)) = 0 by
    have hpt (θ : Fin 3 → ℝ) : ((‖g (suNTorus 4 θ)‖ ^ 2 : ℝ) : ℂ) * ((suNWeylDensity 4 θ : ℝ) : ℂ) = 0 := by
      have hn : ‖suNWeylDenom 4 θ‖ * ‖g (suNTorus 4 θ)‖ = 0 := by rw [← norm_mul, h0 θ, norm_zero]
      exact_mod_cast (show ‖g (suNTorus 4 θ)‖ ^ 2 * ‖suNWeylDenom 4 θ‖ ^ 2 = 0 by rw [← mul_pow, mul_comm, hn]; norm_num)
    unfold suNWeylIntegral; simp_rw [hpt]; simp [torusIntegral_zero_fun]] at h1
  have hint_c : Integrable (fun X : CompactSU 4 => ((‖g X‖ ^ 2 : ℝ) : ℂ)) (suNHaarMeasure 4) := (Complex.continuous_ofReal.comp ((continuous_norm.comp hg).pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : ∫ X : CompactSU 4, ‖g X‖ ^ 2 ∂(suNHaarMeasure 4) = 0 := by have := congrArg (RCLike.re (K := ℂ)) h1; rw [← integral_re hint_c] at this; simpa [RCLike.re, ← Complex.ofReal_pow] using this
  have hae : (fun X : CompactSU 4 => ‖g X‖ ^ 2) =ᵐ[suNHaarMeasure 4] 0 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (((continuous_norm.comp hg).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hre
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun ((((continuous_norm.comp hg).pow 2).ae_eq_iff_eq (suNHaarMeasure 4) continuous_const).mp hae) U))

/-- Every `SU(4)` Schur class function with even box sum is invariant under `-I₄`. -/
theorem suNSchurClassFn_su4NegOne_mul (lam : Fin 4 → ℕ) (heven : (∑ i : Fin 4, lam i) % 2 = 0) (U : CompactSU 4) :
    suNSchurClassFn 4 (by norm_num) lam (su4NegOne * U) = suNSchurClassFn 4 (by norm_num) lam U := by
  have hcent (V X : CompactSU 4) : V * (su4NegOne * X) * V⁻¹ = su4NegOne * (V * X * V⁻¹) := by ext i j; simp [su4NegOne, Matrix.mul_assoc]
  have hdiag_neg (φ : Fin 3 → ℝ) (i : Fin 4) : suNTorusDiag 4 (fun k => φ k + Real.pi) i = -suNTorusDiag 4 φ i := by
    rw [suNTorusDiag4_eq, suNTorusDiag4_eq]; by_cases hi : i.1 < 3
    · simp [suNAngle, hi, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    · simp only [suNAngle, hi, ↓reduceDIte]; rw [Fin.sum_univ_three, Fin.sum_univ_three, show -(φ 0 + Real.pi + (φ 1 + Real.pi) + (φ 2 + Real.pi)) = -(φ 0 + φ 1 + φ 2) + (-(3 * Real.pi)) by ring,
        Complex.ofReal_add, add_mul, Complex.exp_add, show ((-(3 * Real.pi) : ℝ) : ℂ) * Complex.I = -((3 : ℕ) * (Real.pi * Complex.I)) by push_cast; ring, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]; norm_num
  have htor_neg (φ : Fin 3 → ℝ) : su4NegOne * suNTorus 4 φ = suNTorus 4 (fun k => φ k + Real.pi) := by
    ext i j; change ((-1 : Mat4C) * Matrix.diagonal (suNTorusDiag 4 φ)) i j = Matrix.diagonal (suNTorusDiag 4 (fun k => φ k + Real.pi)) i j
    rw [Matrix.neg_mul, Matrix.one_mul]; by_cases hij : i = j <;> [(subst hij; simp [hdiag_neg]); simp [Matrix.diagonal_apply_ne _ hij]]
  refine sub_eq_zero.mp (su4_class_eq_zero_of_weylDenom_mul (g := fun X => suNSchurClassFn 4 (by norm_num) lam (su4NegOne * X) - suNSchurClassFn 4 (by norm_num) lam X)
    (((continuous_suNSchurClassFn (by norm_num) lam).comp (continuous_const.mul continuous_id)).sub (continuous_suNSchurClassFn (by norm_num) lam))
    (fun V X => by rw [← hcent V X, suNSchurClassFn_conj, suNSchurClassFn_conj]) (fun φ => ?_) U)
  rw [mul_sub, htor_neg, suNWeylDenom_mul_suNSchurClassFn (by norm_num) lam φ,
    ← show suNWeylDenom 4 (fun k => φ k + Real.pi) = suNWeylDenom 4 φ by rw [suNWeylDenom_eq_vandermonde, suNWeylDenom_eq_vandermonde, prod_fin4_lt, prod_fin4_lt]; simp_rw [hdiag_neg]; ring,
    suNWeylDenom_mul_suNSchurClassFn (by norm_num) lam (fun k => φ k + Real.pi),
    show suNWeylAlt 4 (fun i : Fin 4 => lam i + (4 - 1 - i.1)) (fun k => φ k + Real.pi) = suNWeylAlt 4 (fun i : Fin 4 => lam i + (4 - 1 - i.1)) φ by
      unfold suNWeylAlt; refine Finset.sum_congr rfl fun σ _ => ?_; congr 1
      have hfac (i : Fin 4) : Complex.exp ((((lam (σ i) + (4 - 1 - (σ i).1) : ℕ) : ℤ) : ℂ) * (suNAngle 4 (fun k => φ k + Real.pi) i : ℂ) * Complex.I) =
          (-1 : ℂ) ^ (lam (σ i) + (4 - 1 - (σ i).1)) * Complex.exp ((((lam (σ i) + (4 - 1 - (σ i).1) : ℕ) : ℤ) : ℂ) * (suNAngle 4 φ i : ℂ) * Complex.I) := by
        have hd : Complex.exp ((suNAngle 4 (fun k => φ k + Real.pi) i : ℂ) * Complex.I) = (-1 : ℂ) * Complex.exp ((suNAngle 4 φ i : ℂ) * Complex.I) := by simpa [suNTorusDiag4_eq] using hdiag_neg φ i
        calc _ = (Complex.exp ((suNAngle 4 (fun k => φ k + Real.pi) i : ℂ) * Complex.I)) ^ (lam (σ i) + (4 - 1 - (σ i).1)) := by rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
          _ = _ := by rw [hd, mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ i : Fin 4, (lam (σ i) + (4 - 1 - (σ i).1)) = (∑ i : Fin 4, lam i) + 6 := by rw [Equiv.sum_comp σ (fun i : Fin 4 => lam i + (4 - 1 - i.1)), Finset.sum_add_distrib]; congr 1
      rw [(show Even (∑ i : Fin 4, (lam (σ i) + (4 - 1 - (σ i).1))) from ⟨(∑ i : Fin 4, lam i) / 2 + 3, by omega⟩).neg_one_pow, one_mul], sub_self]

/-- Single-valued `SO(6)` Schur class function descended from an `SU(4)` partition with even box sum. -/
def so6SchurClassFn (lam : Fin 4 → ℕ) (R : CompactSO6) : ℂ := suNSchurClassFn 4 (by norm_num) lam (Classical.choose (spin6ToSO6_surjective R))
/-- Pullback of `so6SchurClassFn` along `spin6ToSO6` equals `suNSchurClassFn 4` for even box sum. -/
theorem so6SchurClassFn_spin6ToSO6 (lam : Fin 4 → ℕ) (heven : (∑ i : Fin 4, lam i) % 2 = 0) (U : CompactSU 4) :
    so6SchurClassFn lam (spin6ToSO6 U) = suNSchurClassFn 4 (by norm_num) lam U := by
  unfold so6SchurClassFn; set U' := Classical.choose (spin6ToSO6_surjective (spin6ToSO6 U))
  have hker : spin6ToSO6 (U' * U⁻¹) = 1 := by rw [map_mul, map_inv, Classical.choose_spec (spin6ToSO6_surjective (spin6ToSO6 U)), mul_inv_cancel]
  rcases (spin6ToSO6_ker_iff (U' * U⁻¹)).mp hker with h1 | hneg
  · rw [eq_of_mul_inv_eq_one h1]
  · rw [show U' = su4NegOne * U by rw [← hneg, mul_assoc, inv_mul_cancel, mul_one], suNSchurClassFn_su4NegOne_mul lam heven U]
/-- Conjugation invariance of `so6SchurClassFn` for even box sum. -/
theorem so6SchurClassFn_conj (lam : Fin 4 → ℕ) (heven : (∑ i : Fin 4, lam i) % 2 = 0) (R S : CompactSO6) : so6SchurClassFn lam (R * S * R⁻¹) = so6SchurClassFn lam S := by
  obtain ⟨U, rfl⟩ := spin6ToSO6_surjective R; obtain ⟨V, rfl⟩ := spin6ToSO6_surjective S
  rw [← map_inv, ← map_mul, ← map_mul, so6SchurClassFn_spin6ToSO6 lam heven, so6SchurClassFn_spin6ToSO6 lam heven, suNSchurClassFn_conj]
/-- Continuity of `so6SchurClassFn` for even box sum (via the quotient topology of `spin6ToSO6`). -/
theorem continuous_so6SchurClassFn (lam : Fin 4 → ℕ) (heven : (∑ i : Fin 4, lam i) % 2 = 0) : Continuous (so6SchurClassFn lam) := by
  rw [(continuous_spin6ToSO6.isClosedMap.isQuotientMap continuous_spin6ToSO6 spin6ToSO6_surjective).continuous_iff,
    show so6SchurClassFn lam ∘ spin6ToSO6 = suNSchurClassFn 4 (by norm_num) lam from funext (so6SchurClassFn_spin6ToSO6 lam heven)]; exact continuous_suNSchurClassFn (by norm_num) lam

/-- **Exact `SO(6)` Haar-Measure Schur Character Orthogonality:**
`∫ R, star (so6SchurClassFn lam R) * so6SchurClassFn mu R ∂so6HaarMeasure = δ_{lam, mu}`. -/
theorem compactSO6_haar_schur_orthogonality (lam mu : Fin 4 → ℕ)
    (hlam : Antitone lam ∧ lam 3 = 0) (hlam_even : (∑ i : Fin 4, lam i) % 2 = 0) (hmu : Antitone mu ∧ mu 3 = 0) (hmu_even : (∑ i : Fin 4, mu i) % 2 = 0) :
    ∫ R : CompactSO6, star (so6SchurClassFn lam R) * so6SchurClassFn mu R ∂so6HaarMeasure = if lam = mu then (1 : ℂ) else 0 := by
  have hcont : Continuous (fun R : CompactSO6 => star (so6SchurClassFn lam R) * so6SchurClassFn mu R) :=
    (continuous_star.comp (continuous_so6SchurClassFn lam hlam_even)).mul (continuous_so6SchurClassFn mu hmu_even)
  rw [so6HaarMeasure, integral_map continuous_spin6ToSO6.aemeasurable hcont.aestronglyMeasurable]
  simp_rw [so6SchurClassFn_spin6ToSO6 lam hlam_even, so6SchurClassFn_spin6ToSO6 mu hmu_even]; exact compactSUN_haar_schur_orthogonality (by norm_num : 2 ≤ 4) lam mu hlam hmu

private lemma trace_spin6ToSO6_conj (V X : CompactSU 4) : ((spin6ToSO6 (V * X * V⁻¹)).1.1.trace : ℂ) = ((spin6ToSO6 X).1.1.trace : ℂ) := by
  rw [map_mul, map_mul, map_inv]; change (((spin6ToSO6 V).1.1 * (spin6ToSO6 X).1.1 * (spin6ToSO6 V)⁻¹.1.1).trace : ℂ) = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show (spin6ToSO6 V)⁻¹.1.1 * (spin6ToSO6 V).1.1 = 1 from (Matrix.mem_orthogonalGroup_iff' _ _).mp (spin6ToSO6 V).1.2, Matrix.one_mul]
private lemma suNSchurClassFn_vec6 (U : CompactSU 4) : suNSchurClassFn 4 (by norm_num) ![1, 1, 0, 0] U = ((spin6ToSO6 U).1.1.trace : ℂ) := by
  refine sub_eq_zero.mp (su4_class_eq_zero_of_weylDenom_mul (g := fun X => suNSchurClassFn 4 (by norm_num) ![1, 1, 0, 0] X - ((spin6ToSO6 X).1.1.trace : ℂ))
    ((continuous_suNSchurClassFn (by norm_num) _).sub (continuous_so6Trace.comp continuous_spin6ToSO6)) (fun V X => by rw [suNSchurClassFn_conj, trace_spin6ToSO6_conj]) (fun φ => ?_) U)
  rw [mul_sub, suNWeylDenom_mul_suNSchurClassFn (by norm_num) ![1, 1, 0, 0] φ, spin6ToSO6_trace_eq,
    show (((suNTorus 4 φ).1.trace) ^ 2 - ((suNTorus 4 φ).1 * (suNTorus 4 φ).1).trace) / 2 = suNTorusDiag 4 φ 0 * suNTorusDiag 4 φ 1 + suNTorusDiag 4 φ 0 * suNTorusDiag 4 φ 2 +
      suNTorusDiag 4 φ 0 * suNTorusDiag 4 φ 3 + suNTorusDiag 4 φ 1 * suNTorusDiag 4 φ 2 + suNTorusDiag 4 φ 1 * suNTorusDiag 4 φ 3 + suNTorusDiag 4 φ 2 * suNTorusDiag 4 φ 3 by
      simp only [suNTorus, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Fin.sum_univ_four]; ring,
    show suNWeylAlt 4 (fun i : Fin 4 => ![1, 1, 0, 0] i + (4 - 1 - i.1)) φ = (Matrix.of fun i j : Fin 4 => suNTorusDiag 4 φ i ^ (![1, 1, 0, 0] j + (4 - 1 - j.1))).det by
      rw [← Matrix.det_transpose, Matrix.det_apply']; unfold suNWeylAlt; refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1; refine Finset.prod_congr rfl fun i _ => ?_; simp only [suNTorusDiag4_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
    suNWeylDenom_eq_vandermonde, prod_fin4_lt, Matrix.det_succ_row_zero]; simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]; ring
private lemma spin6ToSO6_adjoint_char_eq (U : CompactSU 4) :
    (((spin6ToSO6 U).1.1.trace : ℂ) ^ 2 - (((spin6ToSO6 U).1.1 * (spin6ToSO6 U).1.1).trace : ℂ)) / 2 = ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1 := by
  obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus (by norm_num : 2 ≤ 4) U
  have hconj_tr (X : CompactSU 4) : (V * X * V⁻¹).1.trace = X.1.trace := by change (V.1 * X.1 * V⁻¹.1).trace = X.1.trace; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]
  rw [show (spin6ToSO6 U).1.1 * (spin6ToSO6 U).1.1 = (spin6ToSO6 (U * U)).1.1 by rw [map_mul]; rfl, ← trace_spin6ToSO6_conj V U, ← trace_spin6ToSO6_conj V (U * U), ← hconj_tr U,
    show V * (U * U) * V⁻¹ = (suNTorus 4 θ) * (suNTorus 4 θ) by rw [← hV]; group, hV, spin6ToSO6_trace_eq (suNTorus 4 θ), spin6ToSO6_trace_eq (suNTorus 4 θ * suNTorus 4 θ)]
  set z0 := suNTorusDiag 4 θ 0; set z1 := suNTorusDiag 4 θ 1; set z2 := suNTorusDiag 4 θ 2; set z3 := suNTorusDiag 4 θ 3
  have hz_norm (i : Fin 4) : star (suNTorusDiag 4 θ i) * suNTorusDiag 4 θ i = 1 := by rw [Complex.star_def, mul_comm, Complex.mul_conj', show ‖suNTorusDiag 4 θ i‖ = 1 by rw [suNTorusDiag4_eq]; exact Complex.norm_exp_ofReal_mul_I _]; simp
  have hz_prod : z0 * z1 * z2 * z3 = 1 := by
    simp only [z0, z1, z2, z3, suNTorusDiag4_eq, ← Complex.exp_add]
    rw [show (suNAngle 4 θ 0 : ℂ) * Complex.I + (suNAngle 4 θ 1 : ℂ) * Complex.I + (suNAngle 4 θ 2 : ℂ) * Complex.I + (suNAngle 4 θ 3 : ℂ) * Complex.I = 0 by simp [suNAngle, Fin.sum_univ_three]; ring, Complex.exp_zero]
  have htr1 : (suNTorus 4 θ).1.trace = z0 + z1 + z2 + z3 := by simp [suNTorus, Matrix.trace, Fin.sum_univ_four, z0, z1, z2, z3]
  have htr2 : ((suNTorus 4 θ).1 * (suNTorus 4 θ).1).trace = z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := by simp [suNTorus, Matrix.diagonal_mul_diagonal, Matrix.trace, Fin.sum_univ_four, sq, z0, z1, z2, z3]
  have htr2' : (suNTorus 4 θ * suNTorus 4 θ).1.trace = z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := htr2
  have htr4 : (((suNTorus 4 θ * suNTorus 4 θ).1) * ((suNTorus 4 θ * suNTorus 4 θ).1)).trace = z0 ^ 4 + z1 ^ 4 + z2 ^ 4 + z3 ^ 4 := by
    change (((suNTorus 4 θ).1 * (suNTorus 4 θ).1) * ((suNTorus 4 θ).1 * (suNTorus 4 θ).1)).trace = _
    simp only [suNTorus, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Fin.sum_univ_four, z0, z1, z2, z3]; ring
  rw [show ((‖(suNTorus 4 θ).1.trace‖ ^ 2 : ℝ) : ℂ) = (z0 + z1 + z2 + z3) * (star z0 + star z1 + star z2 + star z3) by rw [htr1, Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def, map_add, map_add, map_add],
    htr1, htr2, htr2', htr4, show star z0 = z1 * z2 * z3 by linear_combination (z1 * z2 * z3) * hz_norm 0 - star z0 * hz_prod,
    show star z1 = z0 * z2 * z3 by linear_combination (z0 * z2 * z3) * hz_norm 1 - star z1 * hz_prod,
    show star z2 = z0 * z1 * z3 by linear_combination (z0 * z1 * z3) * hz_norm 2 - star z2 * hz_prod,
    show star z3 = z0 * z1 * z2 by linear_combination (z0 * z1 * z2) * hz_norm 3 - star z3 * hz_prod]; linear_combination -hz_prod
private lemma vec6_dom : Antitone (![1, 1, 0, 0] : Fin 4 → ℕ) ∧ (![1, 1, 0, 0] : Fin 4 → ℕ) 3 = 0 := ⟨fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all, rfl⟩

/-- Normalization check: `∫ R, 1 ∂so6HaarMeasure = 1`. -/
theorem so6_haar_integral_one : ∫ _ : CompactSO6, (1 : ℂ) ∂so6HaarMeasure = 1 := by rw [integral_const, probReal_univ, one_smul]
/-- Vector `6` character integral on `SO(6)`: `∫ R, Tr R ∂so6HaarMeasure = 0`. -/
theorem so6_haar_integral_trace : ∫ R : CompactSO6, (R.1.1.trace : ℂ) ∂so6HaarMeasure = 0 := by
  rw [so6HaarMeasure, integral_map continuous_spin6ToSO6.aemeasurable continuous_so6Trace.aestronglyMeasurable]; simp_rw [← suNSchurClassFn_vec6]
  rw [suN_haar_integral_schurClassFn (by norm_num : 2 ≤ 4) ![1, 1, 0, 0] vec6_dom, if_neg (fun h => by have := congrFun h 0; simp at this)]
/-- Vector `6` `L²`-norm on `SO(6)`: `∫ R, (Tr R)² ∂so6HaarMeasure = 1`. -/
theorem so6_haar_integral_trace_sq : ∫ R : CompactSO6, ((R.1.1.trace : ℂ) ^ 2) ∂so6HaarMeasure = 1 := by
  have hev : (∑ i : Fin 4, (![1, 1, 0, 0] : Fin 4 → ℕ) i) % 2 = 0 := by decide
  rw [show (fun R : CompactSO6 => ((R.1.1.trace : ℂ) ^ 2)) = fun R => star (so6SchurClassFn ![1, 1, 0, 0] R) * so6SchurClassFn ![1, 1, 0, 0] R from funext fun R => by
    obtain ⟨U, rfl⟩ := spin6ToSO6_surjective R; rw [so6SchurClassFn_spin6ToSO6 _ hev, suNSchurClassFn_vec6, Complex.star_def, Complex.conj_ofReal, sq],
    compactSO6_haar_schur_orthogonality _ _ vec6_dom hev vec6_dom hev]; simp
/-- Adjoint `15` character integral on `SO(6)`: `∫ R, ((Tr R)² - Tr(R²)) / 2 ∂so6HaarMeasure = 0`. -/
theorem so6_haar_integral_adjoint_char : ∫ R : CompactSO6, (((R.1.1.trace : ℂ) ^ 2 - ((R.1.1 * R.1.1).trace : ℂ)) / 2) ∂so6HaarMeasure = 0 := by
  have hcont : Continuous (fun R : CompactSO6 => (((R.1.1.trace : ℂ) ^ 2 - ((R.1.1 * R.1.1).trace : ℂ)) / 2)) :=
    ((continuous_so6Trace.pow 2).sub (Complex.continuous_ofReal.comp <| continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp (continuous_so6Val.mul continuous_so6Val)))).div_const 2
  rw [so6HaarMeasure, integral_map continuous_spin6ToSO6.aemeasurable hcont.aestronglyMeasurable]; simp_rw [spin6ToSO6_adjoint_char_eq]; exact suN_haar_integral_adjoint_char (by norm_num : 2 ≤ 4)

/-- **Master Theorem for Rank-3 Compact `SO(6) = SU(4)/ℤ₂` Haar-Measure Weyl Integration and Character Orthogonality.** -/
theorem compact_so6_haar_weyl_integration_master :
    Function.Surjective spin6ToSO6 ∧
    (∀ μ : Measure CompactSO6, [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = so6HaarMeasure) ∧
    (∀ (f : CompactSO6 → ℂ), Continuous f → (∀ R S : CompactSO6, f (R * S * R⁻¹) = f S) →
      ∫ R : CompactSO6, f R ∂so6HaarMeasure = suNWeylIntegral 4 (fun θ => f (spin6ToSO6 (suNTorus 4 θ))) ∧
      ∫ R : CompactSO6, f R ∂so6HaarMeasure = ((1 : ℂ) / (24 * (2 * Real.pi : ℂ) ^ 3)) *
        ∫ α₁ in (0 : ℝ)..(2 * Real.pi), ∫ α₂ in (0 : ℝ)..(2 * Real.pi), ∫ α₃ in (0 : ℝ)..(2 * Real.pi), f (so6Torus α₁ α₂ α₃) * ((so6WeylDensity α₁ α₂ α₃ : ℝ) : ℂ)) ∧
    (∀ (lam mu : Fin 4 → ℕ), (Antitone lam ∧ lam 3 = 0) → (∑ i : Fin 4, lam i) % 2 = 0 → (Antitone mu ∧ mu 3 = 0) → (∑ i : Fin 4, mu i) % 2 = 0 →
      ∫ R : CompactSO6, star (so6SchurClassFn lam R) * so6SchurClassFn mu R ∂so6HaarMeasure = if lam = mu then (1 : ℂ) else 0) ∧
    (∫ _ : CompactSO6, (1 : ℂ) ∂so6HaarMeasure = 1) ∧ (∫ R : CompactSO6, (R.1.1.trace : ℂ) ∂so6HaarMeasure = 0) ∧
    (∫ R : CompactSO6, ((R.1.1.trace : ℂ) ^ 2) ∂so6HaarMeasure = 1) ∧
    (∫ R : CompactSO6, (((R.1.1.trace : ℂ) ^ 2 - ((R.1.1 * R.1.1).trace : ℂ)) / 2) ∂so6HaarMeasure = 0) :=
  ⟨spin6ToSO6_surjective, fun μ _ _ => so6HaarMeasure_unique μ, fun f hc hcl => ⟨compactSO6_haar_weyl_integration f hc hcl, compactSO6_haar_weyl_integration_torus f hc hcl⟩,
   compactSO6_haar_schur_orthogonality, so6_haar_integral_one, so6_haar_integral_trace, so6_haar_integral_trace_sq, so6_haar_integral_adjoint_char⟩

end
end EverythingIsALie.CompactLie