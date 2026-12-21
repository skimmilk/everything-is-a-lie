/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.WeylDenom
import EverythingIsALie.CompactLie.E7.SeventhRefl

/-!
# All-Weight `E₇` Weyl Character Ring, 7D Torus Orthonormality, Weyl Dimension Formula, and Steinberg Ring

Builds on `CompactE7WeylDenom` and `CompactE7SeventhRefl` to establish:
1. Well-founded construction of all dominant-weight `E₇` Weyl characters `e7WeylCharPoly λ` in
   `ℤ[P(E₇)]` and `e7WeylChar λ : (Fin 7 → ℝ) → ℂ` (continuous, `2π`-periodic, `W(E₇)`-invariant,
   **strictly real-valued** via `-1 ∈ W(E₇)`, and with exact `ℤ₂`-center eigenvalue
   `e7WeylChar λ (θ + e7CenterAngle) = (-1)^{parity(λ)} e7WeylChar λ θ`).
2. **Universal all-weight 7D torus Weyl orthonormality** (`e7_all_dominant_torus_orthogonality`):
   `(1 / (2903040 * (2π)^7)) * ∫_{T⁷} star(χ_λ) χ_μ |Δ_{E₇}|² = δ_{λ, μ}`.
3. **All-weight Weyl dimension formula** `e7WeylChar λ 0 = ∏_{α ∈ Φ⁺} ⟨α, λ + ρ⟩ / ⟨α, ρ⟩`.
4. **Steinberg polynomial generation** (`ℤ[P(E₇)]^{W(E₇)} = ℤ[χ_{ϖ₀}, …, χ_{ϖ₆}]`) and unital
   real & complex subalgebra closure of the character span.
-/

namespace EverythingIsALie.CompactLie.E7Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group EverythingIsALie.CompactLie.E7Weyl
noncomputable section

/-! ### 1. All-Dominant-Weight `E₇` Weyl Characters, Reality, `ℤ₂` Center Sign, and 7D Orthonormality -/

def e7Orbit (c : Fin 7 → ℤ) : Finset (Fin 7 → ℤ) := e7WeylSet.image (fun w : E7Weyl => w • c)
def e7OrbitSum (c : Fin 7 → ℤ) : E7Alg := ∑ μ ∈ e7Orbit c, AddMonoidAlgebra.single μ 1

/-- Explicit `T⁷` angle representative of the nontrivial `ℤ₂` center element `e7NegOne = -I₅₆`. -/
def e7CenterAngle : Fin 7 → ℝ := ![0, Real.pi, 0, 0, Real.pi, 0, Real.pi]

private lemma e7Alg_eq_sum_single (p : E7Alg) : p = ∑ c ∈ p.coeff.support, AddMonoidAlgebra.single c (p.coeff c) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
  by_cases hx : x ∈ p.coeff.support
  · rw [Finset.sum_eq_single x (fun b _ hb => Finsupp.single_eq_of_ne (Ne.symm hb)) (fun h => (h hx).elim), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun b hb => Finsupp.single_eq_of_ne (fun h : x = b => hx (h ▸ hb)), Finsupp.notMem_support_iff.mp hx]

private lemma e7Alg_mul_coeff (p q : E7Alg) (z : Fin 7 → ℤ) :
    (p * q).coeff z = ∑ x ∈ p.coeff.support, ∑ y ∈ q.coeff.support, if x + y = z then p.coeff x * q.coeff y else 0 := by
  rw [AddMonoidAlgebra.coeff_mul]; rfl

private lemma e7Alg_support_nonempty {p : E7Alg} (hp : p ≠ 0) : p.coeff.support.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hp (AddMonoidAlgebra.ext (Finsupp.ext fun c => Finsupp.notMem_support_iff.mp (by rw [h]; exact Finset.notMem_empty c)))

lemma e7AlgAct_orbitSum (w : E7Weyl) (c : Fin 7 → ℤ) : e7AlgAct w (e7OrbitSum c) = e7OrbitSum c := by
  rw [e7OrbitSum, map_sum]; simp_rw [e7AlgAct_single]
  refine Finset.sum_bij (fun μ _ => w • μ)
    (fun μ hμ => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ
      rw [← mul_smul]; exact Finset.mem_image.mpr ⟨w * u, mem_e7WeylSet _, rfl⟩)
    (fun _ _ _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h)
    (fun ν hν => ⟨w⁻¹ • ν, by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hν
      rw [← mul_smul]; exact Finset.mem_image.mpr ⟨w⁻¹ * u, mem_e7WeylSet _, rfl⟩, smul_inv_smul w ν⟩)
    (fun _ _ => rfl)

private lemma e7AlgDenom_mul_orbitSum (c : Fin 7 → ℤ) :
    e7AlgDenom * e7OrbitSum c = ∑ μ ∈ e7Orbit c, e7AlgAlt (e7Rho + μ) := by
  rw [e7AlgDenom, e7AlgAlt, Finset.sum_mul]
  have hstep (w : E7Weyl) : (e7WeylSign w : ℤ) • AddMonoidAlgebra.single (w • e7Rho) (1 : ℤ) * e7OrbitSum c =
      ∑ μ ∈ e7Orbit c, (e7WeylSign w : ℤ) • AddMonoidAlgebra.single (w • (e7Rho + μ)) 1 := by
    have hbij : e7OrbitSum c = ∑ μ ∈ e7Orbit c, AddMonoidAlgebra.single (w • μ) 1 := by
      have h1 := (e7AlgAct_orbitSum w c).symm; conv_rhs at h1 => rw [e7OrbitSum, map_sum]
      simpa [e7AlgAct_single] using h1
    rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, show w • (e7Rho + μ) = w • e7Rho + w • μ from Matrix.mulVec_add w.val e7Rho μ]
  simp_rw [hstep]; rw [Finset.sum_comm]; rfl

private lemma e7_shifted_norm_lt {lam : Fin 7 → ℕ} {μ : Fin 7 → ℤ}
    (hμ : μ ∈ (e7Orbit (e7DomWeight lam)).erase (e7DomWeight lam)) (w : E7Weyl) (ν : Fin 7 → ℕ)
    (hw : w • (e7Rho + μ) = e7Rho + e7DomWeight ν) :
    (e7NormSq (e7Rho + e7DomWeight ν)).toNat < (e7NormSq (e7Rho + e7DomWeight lam)).toNat := by
  obtain ⟨hμ_ne, hμ_orb⟩ := Finset.mem_erase.mp hμ; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ_orb
  have hdom : e7IsDom (e7DomWeight lam) := fun i => Int.natCast_nonneg (lam i)
  have hht : e7Height (u • e7DomWeight lam) < e7Height (e7DomWeight lam) := (e7_dom_strict_max_height hdom u).resolve_left hμ_ne
  have hsq : e7NormSq (e7Rho + e7DomWeight ν) = e7NormSq (e7Rho + u • e7DomWeight lam) := by rw [← hw, e7NormSq_smul]
  have hnn := e7NormSq_nonneg (e7Rho + e7DomWeight ν)
  rw [hsq, e7NormSq_rho_add, e7NormSq_smul] at hnn
  rw [hsq, e7NormSq_rho_add, e7NormSq_rho_add, e7NormSq_smul]; omega

open Classical in
/-- **Well-founded algebraic construction of ALL dominant-weight `E₇` Weyl characters in `ℤ[P(E₇)]`.** -/
def e7WeylCharPoly : (Fin 7 → ℕ) → E7Alg :=
  WellFounded.fix (InvImage.wf (fun lam : Fin 7 → ℕ => (e7NormSq (e7Rho + e7DomWeight lam)).toNat) Nat.lt_wfRel.wf) fun lam rec =>
    e7OrbitSum (e7DomWeight lam) -
      ((e7Orbit (e7DomWeight lam)).erase (e7DomWeight lam)).attach.sum fun ⟨μ, hμ⟩ =>
        if h : ∃ (w : E7Weyl) (ν : Fin 7 → ℕ), w • (e7Rho + μ) = e7Rho + e7DomWeight ν then
          (e7WeylSign h.choose : ℤ) • rec h.choose_spec.choose (e7_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec)
        else 0

open Classical in
private lemma e7WeylCharPoly_eq (lam : Fin 7 → ℕ) :
    e7WeylCharPoly lam = e7OrbitSum (e7DomWeight lam) -
      ((e7Orbit (e7DomWeight lam)).erase (e7DomWeight lam)).attach.sum fun ⟨μ, _⟩ =>
        if h : ∃ (w : E7Weyl) (ν : Fin 7 → ℕ), w • (e7Rho + μ) = e7Rho + e7DomWeight ν then
          (e7WeylSign h.choose : ℤ) • e7WeylCharPoly h.choose_spec.choose
        else 0 :=
  WellFounded.fix_eq _ _ lam

open Classical in
theorem e7AlgAct_weylCharPoly (w : E7Weyl) (lam : Fin 7 → ℕ) :
    e7AlgAct w (e7WeylCharPoly lam) = e7WeylCharPoly lam := by
  refine WellFounded.induction (C := fun lam : Fin 7 → ℕ => e7AlgAct w (e7WeylCharPoly lam) = e7WeylCharPoly lam)
    (InvImage.wf (fun lam : Fin 7 → ℕ => (e7NormSq (e7Rho + e7DomWeight lam)).toNat) Nat.lt_wfRel.wf) lam fun lam ih => ?_
  rw [e7WeylCharPoly_eq, map_sub, e7AlgAct_orbitSum, map_sum]
  apply congrArg (e7OrbitSum (e7DomWeight lam) - ·)
  refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ => ?_
  dsimp only; split_ifs with h
  · rw [e7AlgAct_smul, ih h.choose_spec.choose (e7_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec)]
  · exact map_zero _

theorem e7AlgDenom_mul_weylCharPoly (lam : Fin 7 → ℕ) :
    e7AlgDenom * e7WeylCharPoly lam = e7AlgAlt (e7Rho + e7DomWeight lam) := by
  classical
  refine WellFounded.induction (C := fun lam : Fin 7 → ℕ => e7AlgDenom * e7WeylCharPoly lam = e7AlgAlt (e7Rho + e7DomWeight lam))
    (InvImage.wf (fun lam : Fin 7 → ℕ => (e7NormSq (e7Rho + e7DomWeight lam)).toNat) Nat.lt_wfRel.wf) lam fun lam ih => ?_
  rw [e7WeylCharPoly_eq, mul_sub, e7AlgDenom_mul_orbitSum]
  have hmem : e7DomWeight lam ∈ e7Orbit (e7DomWeight lam) :=
    Finset.mem_image.mpr ⟨1, mem_e7WeylSet 1, one_smul _ _⟩
  rw [← Finset.add_sum_erase _ _ hmem, Finset.mul_sum]
  have htail : ∑ μ ∈ (e7Orbit (e7DomWeight lam)).erase (e7DomWeight lam), e7AlgAlt (e7Rho + μ) =
      ∑ x ∈ ((e7Orbit (e7DomWeight lam)).erase (e7DomWeight lam)).attach,
        e7AlgDenom * (if h : ∃ (w : E7Weyl) (ν : Fin 7 → ℕ), w • (e7Rho + x.1) = e7Rho + e7DomWeight ν then
          (e7WeylSign h.choose : ℤ) • e7WeylCharPoly h.choose_spec.choose else 0) := by
    rw [← Finset.sum_attach ((e7Orbit (e7DomWeight lam)).erase (e7DomWeight lam)) (fun μ => e7AlgAlt (e7Rho + μ))]
    refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ => ?_
    split_ifs with h
    · rw [mul_smul_comm, ih h.choose_spec.choose (e7_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec), ← h.choose_spec.choose_spec, e7AlgAlt_smul, smul_smul, e7_sign_sq, one_smul]
    · rw [mul_zero]; obtain ⟨w, hw_dom⟩ := e7_exists_dom_in_orbit (e7Rho + μ)
      have hnotst : ¬ e7CompactWeylData.IsStrictDom (w • (e7Rho + μ)) := fun hst => by obtain ⟨ν, hν⟩ := (e7_strictDom_iff_exists_domWeight _).mp hst; exact h ⟨w, ν, hν⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin 7, (w • (e7Rho + μ)) i = 0 := by
        by_contra hall; push Not at hall
        exact hnotst fun i => by simpa [e7CompactWeylData, e7SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have h0 : e7AlgAlt (w • (e7Rho + μ)) = 0 := e7AlgAlt_eq_zero_of_odd_fix (w := e7Refl i) (by rw [e7Refl_mulVec, hi, zero_smul, sub_zero]) (e7Refl_sign i)
      rw [e7AlgAlt_smul] at h0; have h1 := congrArg ((e7WeylSign w : ℤ) • ·) h0; rw [smul_smul, e7_sign_sq, one_smul, smul_zero] at h1; exact h1
  rw [htail, add_sub_cancel_right]

/-- **All-dominant-weight `E₇` Weyl character** `e7WeylChar λ : (Fin 7 → ℝ) → ℂ`. -/
def e7WeylChar (lam : Fin 7 → ℕ) (θ : Fin 7 → ℝ) : ℂ := e7AlgEval θ (e7WeylCharPoly lam)
def e7WeylCharRe (lam : Fin 7 → ℕ) (θ : Fin 7 → ℝ) : ℝ := (e7WeylChar lam θ).re

lemma e7AlgEval_eq_sum (p : E7Alg) (θ : Fin 7 → ℝ) : e7AlgEval θ p = ∑ c ∈ p.coeff.support, (p.coeff c : ℂ) * torusChar 7 c θ := by
  conv_lhs => rw [e7Alg_eq_sum_single p]; rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => e7AlgEval_single θ c (p.coeff c)
lemma continuous_e7AlgEval (p : E7Alg) : Continuous (fun θ : Fin 7 → ℝ => e7AlgEval θ p) := by
  simp_rw [e7AlgEval_eq_sum]; exact continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_torusChar 7 c)

lemma torusChar_e7WeylAngleAct (w : E7Weyl) (c : Fin 7 → ℤ) (θ : Fin 7 → ℝ) :
    torusChar 7 c (e7WeylAngleAct w θ) = torusChar 7 (w⁻¹ • c) θ := by
  have htc (m : Fin 7 → ℤ) (φ : Fin 7 → ℝ) : torusChar 7 m φ = Complex.exp ((((∑ i : Fin 7, (m i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_seven, Fin.sum_univ_seven, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [htc, htc]; congr 2; congr 1
  change (fun i => (c i : ℝ)) ⬝ᵥ ((w⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ θ) = (fun i => ((w⁻¹.val *ᵥ c) i : ℝ)) ⬝ᵥ θ
  rw [Matrix.dotProduct_mulVec]; congr 1; funext i
  change ∑ j, (c j : ℝ) * (w⁻¹.val i j : ℝ) = ((∑ j, w⁻¹.val i j * c j : ℤ) : ℝ)
  simp only [Int.cast_sum, Int.cast_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma e7AlgEval_act (w : E7Weyl) (p : E7Alg) (θ : Fin 7 → ℝ) :
    e7AlgEval (e7WeylAngleAct w θ) p = e7AlgEval θ (e7AlgAct w⁻¹ p) := by
  have h1 : e7AlgEval θ (e7AlgAct w⁻¹ p) = ∑ c ∈ p.coeff.support, (p.coeff c : ℂ) * torusChar 7 (w⁻¹ • c) θ := by
    conv_lhs => rw [e7Alg_eq_sum_single p, map_sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [e7AlgAct_single, e7AlgEval_single]
  rw [e7AlgEval_eq_sum, h1]; exact Finset.sum_congr rfl fun c _ => by rw [torusChar_e7WeylAngleAct]

lemma e7AlgEval_neg (p : E7Alg) (θ : Fin 7 → ℝ) : e7AlgEval θ (e7AlgNeg p) = star (e7AlgEval θ p) := by
  conv_lhs => rw [e7Alg_eq_sum_single p, map_sum, map_sum]
  rw [e7AlgEval_eq_sum, star_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [e7AlgNeg_single, e7AlgEval_single, star_mul', star_intCast, star_torusChar, mul_comm]

lemma torusChar_add_e7CenterAngle (c : Fin 7 → ℤ) (θ : Fin 7 → ℝ) :
    torusChar 7 c (θ + e7CenterAngle) = (-1 : ℂ) ^ (e7CenterCharge c).val * torusChar 7 c θ := by
  have htc (φ : Fin 7 → ℝ) : torusChar 7 c φ = Complex.exp ((((∑ i : Fin 7, (c i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_seven, Fin.sum_univ_seven, ← Complex.exp_add]; congr 1; push_cast; ring
  have hshift : ∑ i : Fin 7, (c i : ℝ) * e7CenterAngle i = ((c 1 + c 4 + c 6 : ℤ) : ℝ) * Real.pi := by
    simp only [Fin.sum_univ_seven, e7CenterAngle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  have hmod : ((c 1 + c 4 + c 6 - ((e7CenterCharge c).val : ℤ) : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sub]; change e7CenterCharge c - (((e7CenterCharge c).val : ℤ) : ZMod 2) = 0; simp
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hmod
  have hlin : (c 1 + c 4 + c 6 : ℤ) = ((e7CenterCharge c).val : ℤ) + 2 * q := by omega
  have hexp : Complex.exp ((((∑ i : Fin 7, (c i : ℝ) * e7CenterAngle i : ℝ) : ℂ)) * Complex.I) = (-1 : ℂ) ^ (e7CenterCharge c).val := by
    rw [hshift, hlin]
    rw [show ((((↑(e7CenterCharge c).val + 2 * q : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I =
        ((e7CenterCharge c).val : ℂ) * ((Real.pi : ℂ) * Complex.I) + (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [htc, htc, show ∑ i : Fin 7, (c i : ℝ) * (θ + e7CenterAngle) i =
      (∑ i : Fin 7, (c i : ℝ) * e7CenterAngle i) + (∑ i : Fin 7, (c i : ℝ) * θ i) by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring,
    Complex.ofReal_add, add_mul, Complex.exp_add, hexp]

lemma e7WeylAlt_add_e7CenterAngle (s : Fin 7 → ℤ) (θ : Fin 7 → ℝ) :
    e7WeylAlt s (θ + e7CenterAngle) = (-1 : ℂ) ^ (e7CenterCharge s).val * e7WeylAlt s θ := by
  rw [e7WeylAlt, e7WeylAlt, weylAlt, weylAlt, ← sum_e7FrozenUniv, ← sum_e7FrozenUniv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : e7CenterCharge (w • s) = e7CenterCharge s := e7Weyl_center_mulVec w s
  change ((e7WeylSign w : ℤ) : ℂ) * torusChar 7 (w • s) (θ + e7CenterAngle) =
    (-1 : ℂ) ^ (e7CenterCharge s).val * (((e7WeylSign w : ℤ) : ℂ) * torusChar 7 (w • s) θ)
  rw [torusChar_add_e7CenterAngle, hc]; ring

/-- Because `-1 ∈ W(E₇)` has determinant `-1` (rank `7` is odd), `e7WeylDenom` is purely imaginary. -/
theorem e7WeylDenom_star (θ : Fin 7 → ℝ) : star (e7WeylDenom θ) = -e7WeylDenom θ := by
  rw [show e7WeylDenom θ = e7AlgEval θ e7AlgDenom from (e7AlgEval_algAlt e7Rho θ).symm,
    ← e7AlgEval_neg, e7AlgDenom, e7AlgNeg_algAlt, ← e7NegOne_smul e7Rho, e7AlgAlt_smul, e7NegOne_sign,
    Units.val_neg, Units.val_one, neg_one_zsmul, map_neg]

/-- Fundamental properties of ALL dominant-weight `E₇` Weyl characters: continuity, `2π`-periodicity,
`W(E₇)`-invariance, **strict reality** (`star χ = χ`, `im χ = 0`), exact `ℤ₂`-center eigenvalue,
and Weyl character quotient identity. -/
theorem e7WeylChar_props (lam : Fin 7 → ℕ) :
    Continuous (e7WeylChar lam) ∧
    (∀ (k : Fin 7 → ℤ) (θ : Fin 7 → ℝ), e7WeylChar lam (fun i => θ i + 2 * Real.pi * k i) = e7WeylChar lam θ) ∧
    (∀ (w : E7Weyl) (θ : Fin 7 → ℝ), e7WeylChar lam (e7WeylAngleAct w θ) = e7WeylChar lam θ) ∧
    (∀ θ : Fin 7 → ℝ, star (e7WeylChar lam θ) = e7WeylChar lam θ) ∧
    (∀ θ : Fin 7 → ℝ, e7WeylChar lam (θ + e7CenterAngle) = (-1 : ℂ) ^ (e7CenterCharge (e7DomWeight lam)).val * e7WeylChar lam θ) ∧
    (∀ θ : Fin 7 → ℝ, e7WeylChar lam θ * e7WeylDenom θ = e7WeylAlt (e7Rho + e7DomWeight lam) θ) := by
  have hper (c k : Fin 7 → ℤ) (θ : Fin 7 → ℝ) : torusChar 7 c (fun i => θ i + 2 * Real.pi * k i) = torusChar 7 c θ := by
    unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (c i : ℂ) * (((θ i + 2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) * Complex.I = (c i : ℂ) * (θ i : ℂ) * Complex.I + ((c i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have hmul (ν : Fin 7 → ℕ) (θ : Fin 7 → ℝ) : e7WeylChar ν θ * e7WeylDenom θ = e7WeylAlt (e7Rho + e7DomWeight ν) θ := by
    rw [mul_comm, e7WeylChar, show e7WeylDenom θ = e7AlgEval θ e7AlgDenom from (e7AlgEval_algAlt e7Rho θ).symm,
      ← map_mul, e7AlgDenom_mul_weylCharPoly, e7AlgEval_algAlt]
  have hreal (θ : Fin 7 → ℝ) : star (e7WeylChar lam θ) = e7WeylChar lam θ :=
    eq_of_e7WeylDenom_mul_eq (f := fun φ => star (e7WeylChar lam φ)) (g := e7WeylChar lam)
      (continuous_star.comp (continuous_e7AlgEval _)) (continuous_e7AlgEval _) (fun φ => by
      have hd : e7WeylDenom φ = -star (e7WeylDenom φ) := by rw [e7WeylDenom_star, neg_neg]
      rw [mul_comm (e7WeylDenom φ) (e7WeylChar lam φ), hmul, hd, neg_mul, ← star_mul',
        mul_comm (e7WeylDenom φ) (e7WeylChar lam φ), hmul,
        ← e7AlgEval_algAlt (e7Rho + e7DomWeight lam) φ, ← e7AlgEval_neg, e7AlgNeg_algAlt,
        ← e7NegOne_smul (e7Rho + e7DomWeight lam), e7AlgAlt_smul, e7NegOne_sign,
        Units.val_neg, Units.val_one, neg_one_zsmul, map_neg, neg_neg, e7AlgEval_algAlt]) θ
  have hcent (θ : Fin 7 → ℝ) :
      e7WeylChar lam (θ + e7CenterAngle) = (-1 : ℂ) ^ (e7CenterCharge (e7DomWeight lam)).val * e7WeylChar lam θ :=
    eq_of_e7WeylDenom_mul_eq (f := fun φ => e7WeylChar lam (φ + e7CenterAngle))
      (g := fun φ => (-1 : ℂ) ^ (e7CenterCharge (e7DomWeight lam)).val * e7WeylChar lam φ)
      ((continuous_e7AlgEval _).comp (continuous_id.add continuous_const))
      (continuous_const.mul (continuous_e7AlgEval _)) (fun φ => by
      have hd : e7WeylDenom (φ + e7CenterAngle) = -e7WeylDenom φ := by
        change e7WeylAlt e7Rho (φ + e7CenterAngle) = -e7WeylAlt e7Rho φ
        rw [e7WeylAlt_add_e7CenterAngle, show e7CenterCharge e7Rho = 1 by decide, show (1 : ZMod 2).val = 1 by decide]; simp
      have hsign (a : ZMod 2) : (-1 : ℂ) ^ (1 + a).val = -((-1 : ℂ) ^ a.val) := by
        rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl
        · rw [show (1 + 0 : ZMod 2).val = 1 by decide, show (0 : ZMod 2).val = 0 by decide]; norm_num
        · rw [show (1 + 1 : ZMod 2).val = 0 by decide, show (1 : ZMod 2).val = 1 by decide]; norm_num
      have h1 : (-e7WeylDenom φ) * e7WeylChar lam (φ + e7CenterAngle) =
          (-e7WeylDenom φ) * ((-1 : ℂ) ^ (e7CenterCharge (e7DomWeight lam)).val * e7WeylChar lam φ) := by
        rw [← hd, mul_comm (e7WeylDenom (φ + e7CenterAngle)), hmul, e7WeylAlt_add_e7CenterAngle,
          map_add, show e7CenterCharge e7Rho = 1 by decide, hsign, hd, ← hmul]; ring
      linear_combination -h1) θ
  exact ⟨continuous_e7AlgEval _, fun k θ => by simp only [e7WeylChar, e7AlgEval_eq_sum, hper],
    fun w θ => by rw [e7WeylChar, e7AlgEval_act, e7AlgAct_weylCharPoly]; rfl, hreal, hcent, hmul lam⟩

theorem e7WeylChar_im_zero (lam : Fin 7 → ℕ) (θ : Fin 7 → ℝ) : (e7WeylChar lam θ).im = 0 := by
  have h := congrArg Complex.im ((e7WeylChar_props lam).2.2.2.1 θ); simp at h; linarith

theorem e7WeylChar_eq_ofReal_re (lam : Fin 7 → ℕ) (θ : Fin 7 → ℝ) :
    e7WeylChar lam θ = (e7WeylCharRe lam θ : ℂ) :=
  Complex.ext rfl (e7WeylChar_im_zero lam θ)

/-- **Universal All-Dominant-Weight 7D Torus Weyl Character Orthonormality (`|W(E₇)| = 2,903,040`)**
for ALL `lam, mu : Fin 7 → ℕ`. -/
theorem e7_all_dominant_torus_orthogonality (lam mu : Fin 7 → ℕ) :
    ((1 : ℂ) / ((2903040 : ℂ) * (2 * Real.pi : ℂ) ^ 7)) *
      torusIntegral 7 (fun θ => star (e7WeylChar lam θ) * e7WeylChar mu θ * ((‖e7WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      if lam = mu then 1 else 0 := by
  have h := compact_weylInner_orthogonality e7CompactWeylData (e7_rho_add_domWeight_strictDom mu) (e7_rho_add_domWeight_strictDom lam)
    (fun θ => by rw [mul_comm]; exact (e7WeylChar_props mu).2.2.2.2.2 θ)
    (fun θ => by rw [mul_comm]; exact (e7WeylChar_props lam).2.2.2.2.2 θ)
  rw [weylInner, show Fintype.card e7CompactWeylData.W = 2903040 from card_e7Weyl] at h
  have hiff : e7Rho + e7DomWeight mu = e7Rho + e7DomWeight lam ↔ lam = mu :=
    ⟨fun heq => (e7DomWeight_injective (add_left_cancel heq)).symm, fun heq => by rw [heq]⟩
  have hfun : (fun θ => star (e7WeylChar lam θ) * e7WeylChar mu θ * ((‖e7WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      fun θ => e7WeylChar mu θ * star (e7WeylChar lam θ) * ((‖e7WeylDenom θ‖ ^ 2 : ℝ) : ℂ) :=
    funext fun θ => by ring
  have hcast : ((2903040 : ℕ) : ℂ) = (2903040 : ℂ) := by norm_num
  rw [hfun]; rw [hcast] at h; rw [h]; by_cases hlm : lam = mu <;> simp [hlm, hiff]

/-! ### 2. All-Weight Weyl Dimension Formula -/

/-- **All-Weight `E₇` Weyl Dimension Formula:** `χ_λ(0) = ∏_{α ∈ Φ⁺} ⟨α, λ + ρ⟩ / ⟨α, ρ⟩` for EVERY `λ : Fin 7 → ℕ`. -/
theorem e7WeylChar_zero_mul_denom_prod (lam : Fin 7 → ℕ) :
    e7WeylChar lam 0 * (∏ α ∈ e7PosRoots, (e7Height α : ℂ)) =
      ∏ α ∈ e7PosRoots, ((e7Inner α (e7Rho + e7DomWeight lam) : ℤ) : ℂ) := by
  let s := e7Rho + e7DomWeight lam
  let vR : Fin 7 → ℝ := fun i => ((e7Gram *ᵥ e7Rho) i : ℝ)
  let vS : Fin 7 → ℝ := fun i => ((e7Gram *ᵥ s) i : ℝ)
  have hdotG (a b : Fin 7 → ℤ) : ∑ i : Fin 7, (a i : ℝ) * ((e7Gram *ᵥ b) i : ℝ) = ((e7Inner a b : ℤ) : ℝ) := by
    exact_mod_cast (rfl : a ⬝ᵥ (e7Gram *ᵥ b) = e7Inner a b)
  have hsym (t : ℝ) : e7WeylAlt s (t • vR) = e7WeylDenom (t • vS) := by
    rw [e7WeylAlt, e7WeylDenom, weylAlt, weylAlt]
    refine e7Fintype_sum_equiv_of (Equiv.inv E7Weyl) _ _ fun w => ?_
    have hinv : (e7WeylSign w⁻¹ : ℤ) = (e7WeylSign w : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e7WeylSign w) with h | h <;> simp [h]
    have htc (m : Fin 7 → ℤ) (φ : Fin 7 → ℝ) : torusChar 7 m φ = Complex.exp ((((∑ i : Fin 7, (m i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
      simp only [torusChar, Fin.prod_univ_seven, Fin.sum_univ_seven, ← Complex.exp_add]; congr 1; push_cast; ring
    change ((e7WeylSign w : ℤ) : ℂ) * torusChar 7 (w • s) (t • vR) = ((e7WeylSign w⁻¹ : ℤ) : ℂ) * torusChar 7 (w⁻¹ • e7Rho) (t • vS)
    rw [hinv, htc, htc]; congr 3; congr 1
    have h1 : ∑ i : Fin 7, ((w • s) i : ℝ) * (t * vR i) = t * ((e7Inner (w • s) e7Rho : ℤ) : ℝ) := by simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have h2 : ∑ i : Fin 7, ((w⁻¹ • e7Rho) i : ℝ) * (t * vS i) = t * ((e7Inner (w⁻¹ • e7Rho) s : ℤ) : ℝ) := by simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have h3 : e7Inner (w • s) e7Rho = e7Inner (w⁻¹ • e7Rho) s := by
      have h' := e7Inner_smul w s (w⁻¹ • e7Rho); rw [smul_inv_smul] at h'; rw [h', e7Inner_comm]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [h1, h2, h3]
  have hlim_sin (c : ℝ) : Filter.Tendsto (fun t : ℝ => (Real.sin (c * t) / t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds (c : ℂ)) := by
    have hd : HasDerivAt (fun t : ℝ => Real.sin (c * t)) c 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
    have ht : Filter.Tendsto (fun t : ℝ => Real.sin (c * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds c) := by simpa [zero_add, div_eq_inv_mul] using hd.tendsto_slope_zero
    simpa [Function.comp_def, Complex.ofReal_div] using (Complex.continuous_ofReal.tendsto c).comp ht
  have hprod_lim (a : Fin 7 → ℤ) : Filter.Tendsto (fun t : ℝ => ∏ α ∈ e7PosRoots, ((Real.sin ((((e7Inner α a : ℤ) : ℝ) / 2) * t) / t : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (∏ α ∈ e7PosRoots, (((e7Inner α a : ℤ) : ℂ) / 2))) :=
    tendsto_finsetProd e7PosRoots fun α _ => by simpa [Complex.ofReal_div] using hlim_sin (((e7Inner α a : ℤ) : ℝ) / 2)
  have hc0 : Filter.Tendsto (fun t : ℝ => e7WeylChar lam (t • vR)) (nhdsWithin 0 {0}ᶜ) (nhds (e7WeylChar lam 0)) := by
    have hcont : Continuous (fun t : ℝ => e7WeylChar lam (t • vR)) := (e7WeylChar_props lam).1.comp (continuous_id.smul continuous_const)
    simpa only [zero_smul] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hL := hc0.mul (hprod_lim e7Rho)
  have heq_fn : Set.EqOn (fun t : ℝ => e7WeylChar lam (t • vR) * ∏ α ∈ e7PosRoots, ((Real.sin ((((e7Inner α e7Rho : ℤ) : ℝ) / 2) * t) / t : ℂ)))
      (fun t : ℝ => ∏ α ∈ e7PosRoots, ((Real.sin ((((e7Inner α s : ℤ) : ℝ) / 2) * t) / t : ℂ))) ({0}ᶜ) := by
    intro t _
    have hmul := (e7WeylChar_props lam).2.2.2.2.2 (t • vR); rw [hsym t, e7_weylDenom_eq_trig, e7_weylDenom_eq_trig] at hmul
    have harg (b α : Fin 7 → ℤ) : (∑ i : Fin 7, (α i : ℝ) * ((t • fun k => ((e7Gram *ᵥ b) k : ℝ)) i)) / 2 = (((e7Inner α b : ℤ) : ℝ) / 2) * t := by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]; ring
    dsimp only [vR, vS] at hmul; simp_rw [harg] at hmul
    have hdiv (b : Fin 7 → ℤ) : (∏ α ∈ e7PosRoots, (Real.sin ((((e7Inner α b : ℤ) : ℝ) / 2) * t) : ℂ)) / (t : ℂ) ^ 63 =
        ∏ α ∈ e7PosRoots, ((Real.sin ((((e7Inner α b : ℤ) : ℝ) / 2) * t) / t : ℂ)) := by rw [Finset.prod_div_distrib, Finset.prod_const, e7_root_and_weight_cards.2.1]
    have hpre : (-(2 ^ 63 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    have h2 : e7WeylChar lam (t • vR) * (∏ α ∈ e7PosRoots, (Real.sin ((((e7Inner α e7Rho : ℤ) : ℝ) / 2) * t) : ℂ)) =
        ∏ α ∈ e7PosRoots, (Real.sin ((((e7Inner α s : ℤ) : ℝ) / 2) * t) : ℂ) := by
      refine mul_left_cancel₀ hpre ?_
      rw [← mul_assoc, mul_comm (-(2 ^ 63 : ℂ) * Complex.I), mul_assoc]; exact hmul
    dsimp only; rw [← hdiv e7Rho, ← hdiv s, ← mul_div_assoc, h2]
  have huniq := tendsto_nhds_unique (hL.congr' (Filter.eventually_of_mem self_mem_nhdsWithin heq_fn)) (hprod_lim s)
  simp_rw [Finset.prod_div_distrib, Finset.prod_const, e7_root_and_weight_cards.2.1] at huniq
  have hres := congrArg (· * (2 : ℂ) ^ 63) huniq
  simp only [mul_div_assoc', div_mul_cancel₀ _ (by norm_num : ((2 : ℂ) ^ 63) ≠ 0)] at hres; exact hres

theorem e7WeylChar_zero_eq_of_div (lam : Fin 7 → ℕ) (d : ℕ)
    (hd : (e7PosRootsList.map fun α => e7Inner α (e7Rho + e7DomWeight lam)).prod =
      (d : ℤ) * (e7PosRootsList.map fun α => e7Height α).prod) :
    e7WeylChar lam 0 = (d : ℂ) := by
  have h := e7WeylChar_zero_mul_denom_prod lam
  have hpos : (∏ α ∈ e7PosRoots, (e7Height α : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α hα => Int.cast_ne_zero.mpr (ne_of_gt (e7_posRoots_height_pos α hα))
  have hfin : ∏ α ∈ e7PosRoots, e7Inner α (e7Rho + e7DomWeight lam) = (d : ℤ) * ∏ α ∈ e7PosRoots, e7Height α := by
    rw [e7PosRoots, List.prod_toFinset _ e7PosRootsList_nodup, List.prod_toFinset _ e7PosRootsList_nodup]; exact hd
  have hnum : (∏ α ∈ e7PosRoots, ((e7Inner α (e7Rho + e7DomWeight lam) : ℤ) : ℂ)) = (d : ℂ) * ∏ α ∈ e7PosRoots, (e7Height α : ℂ) := by
    exact_mod_cast hfin
  rw [hnum] at h; exact mul_right_cancel₀ hpos h

theorem e7WeylChar_triv (θ : Fin 7 → ℝ) : e7WeylChar ![0, 0, 0, 0, 0, 0, 0] θ = 1 :=
  eq_of_e7WeylDenom_mul_eq (e7WeylChar_props _).1 continuous_const (fun x => by
    rw [mul_comm, (e7WeylChar_props _).2.2.2.2.2, show e7Rho + e7DomWeight ![0, 0, 0, 0, 0, 0, 0] = e7Rho by decide, mul_one]; rfl) θ

/-! ### 3. Steinberg Polynomial Generation (`ℤ[P(E₇)]^{W(E₇)} = ℤ[χ_{ϖ₀}, …, χ_{ϖ₆}]`) & Subalgebra Closure -/

def e7HasLeading (p : E7Alg) (μ : Fin 7 → ℤ) : Prop :=
  p.coeff μ = 1 ∧ ∀ c, p.coeff c ≠ 0 → c = μ ∨ e7Height c < e7Height μ

private lemma e7HasLeading_one : e7HasLeading 1 0 :=
  ⟨by simp [AddMonoidAlgebra.one_def], fun c hc => Or.inl (by by_contra hne; exact hc (by rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]))⟩

private lemma e7HasLeading_mul {p q : E7Alg} {a b : Fin 7 → ℤ} (hp : e7HasLeading p a) (hq : e7HasLeading q b) :
    e7HasLeading (p * q) (a + b) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [e7Alg_mul_coeff]
    have ha : a ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hp.1]; decide)
    have hb : b ∈ q.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hq.1]; decide)
    rw [Finset.sum_eq_single a (fun x hx hxa => Finset.sum_eq_zero fun y hy => if_neg fun hxy => by
        have h1 := (hp.2 x (Finsupp.mem_support_iff.mp hx)).resolve_left hxa
        have h2 : e7Height y ≤ e7Height b := by rcases hq.2 y (Finsupp.mem_support_iff.mp hy) with rfl | hlt; exact le_rfl; exact le_of_lt hlt
        have h3 := congrArg e7Height hxy; rw [e7Height_add, e7Height_add] at h3; omega) (fun h => (h ha).elim),
      Finset.sum_eq_single b (fun y _ hyb => if_neg fun hxy => hyb (add_left_cancel hxy)) (fun h => (h hb).elim), if_pos rfl, hp.1, hq.1, mul_one]
  · rw [e7Alg_mul_coeff] at hz
    have hex : ∃ x ∈ p.coeff.support, ∃ y ∈ q.coeff.support, x + y = z := by
      by_contra hall; push Not at hall; exact hz (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hall x hx y hy))
    obtain ⟨x, hx, y, hy, rfl⟩ := hex
    rcases hp.2 x (Finsupp.mem_support_iff.mp hx) with rfl | h1 <;> rcases hq.2 y (Finsupp.mem_support_iff.mp hy) with rfl | h2 <;>
      first | exact Or.inl rfl | exact Or.inr (by rw [e7Height_add, e7Height_add]; omega)

private lemma e7HasLeading_pow {p : E7Alg} {a : Fin 7 → ℤ} (hp : e7HasLeading p a) (n : ℕ) : e7HasLeading (p ^ n) ((n : ℤ) • a) := by
  induction n with
  | zero => simpa using e7HasLeading_one
  | succ k ih => rw [pow_succ, show ((k + 1 : ℕ) : ℤ) • a = (k : ℤ) • a + a by push_cast; rw [add_smul, one_smul]]; exact e7HasLeading_mul ih hp

private lemma e7AlgAlt_hasLeading {s : Fin 7 → ℤ} (hs : e7CompactWeylData.IsStrictDom s) : e7HasLeading (e7AlgAlt s) s := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [e7AlgAlt_coeff, Finset.sum_eq_single (1 : E7Weyl) (fun w _ hw => by
      have hne : w • s ≠ s := fun h => hw (e7_chamber_disjoint s s hs hs w h).2
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero])
      (fun hn => (hn (mem_e7WeylSet 1)).elim),
      one_smul, map_one, Units.val_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · rw [e7AlgAlt_coeff] at hc
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hwc : w • s = c := by by_contra hne; exact hw (by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero])
    rw [← hwc]; exact e7_dom_strict_max_height (fun i => le_of_lt (by simpa [e7CompactWeylData, e7SimpleCoroots] using hs i)) w

/-- Every `e7WeylCharPoly λ` has unique highest-height leading term `e7DomWeight λ` with coefficient `1`. -/
theorem e7WeylCharPoly_hasLeading (lam : Fin 7 → ℕ) : e7HasLeading (e7WeylCharPoly lam) (e7DomWeight lam) := by
  have hD : e7HasLeading e7AlgDenom e7Rho := e7AlgAlt_hasLeading (by simpa [e7DomWeight_zero] using e7_rho_add_domWeight_strictDom 0)
  have hA := e7AlgAlt_hasLeading (e7_rho_add_domWeight_strictDom lam); set P := e7WeylCharPoly lam
  have hmul : e7AlgDenom * P = e7AlgAlt (e7Rho + e7DomWeight lam) := e7AlgDenom_mul_weylCharPoly lam
  have hneP : P.coeff.support.Nonempty := e7Alg_support_nonempty fun h0 => by
    rw [h0, mul_zero] at hmul; have := congrArg (fun q : E7Alg => q.coeff (e7Rho + e7DomWeight lam)) hmul; rw [hA.1] at this; simp at this
  obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image P.coeff.support e7Height hneP
  have htop_eq (y : Fin 7 → ℤ) (hy : y ∈ P.coeff.support) (hym : e7Height y = e7Height y₀) : (e7AlgDenom * P).coeff (e7Rho + y) = P.coeff y := by
    rw [e7Alg_mul_coeff]; have hR : e7Rho ∈ e7AlgDenom.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hD.1]; decide)
    rw [Finset.sum_eq_single e7Rho (fun x hx hxr => Finset.sum_eq_zero fun y' hy' => if_neg fun hxy => by
        have h1 := (hD.2 x (Finsupp.mem_support_iff.mp hx)).resolve_left hxr; have h2 := hmax y' hy'
        have h3 := congrArg e7Height hxy; rw [e7Height_add, e7Height_add] at h3; omega) (fun h => (h hR).elim),
      Finset.sum_eq_single y (fun y' _ hyy => if_neg fun hxy => hyy (add_left_cancel hxy)) (fun h => (h hy).elim), if_pos rfl, hD.1, one_mul]
  have hM_le : e7Height y₀ ≤ e7Height (e7DomWeight lam) := by
    have hne' : (e7AlgAlt (e7Rho + e7DomWeight lam)).coeff (e7Rho + y₀) ≠ 0 := by rw [← hmul, htop_eq y₀ hy₀ rfl]; exact Finsupp.mem_support_iff.mp hy₀
    rcases hA.2 _ hne' with heq | hlt
    · rw [add_left_cancel heq]
    · rw [e7Height_add, e7Height_add] at hlt; omega
  have hM_ge : e7Height (e7DomWeight lam) ≤ e7Height y₀ := by
    have hne' : (e7AlgDenom * P).coeff (e7Rho + e7DomWeight lam) ≠ 0 := by rw [hmul, hA.1]; decide
    rw [e7Alg_mul_coeff] at hne'
    have hex : ∃ x ∈ e7AlgDenom.coeff.support, ∃ y ∈ P.coeff.support, x + y = e7Rho + e7DomWeight lam := by
      by_contra hall; push Not at hall; exact hne' (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hall x hx y hy))
    obtain ⟨x, hx, y, hy, hxy⟩ := hex
    have h1 : e7Height x ≤ e7Height e7Rho := by rcases hD.2 x (Finsupp.mem_support_iff.mp hx) with rfl | hlt; exact le_rfl; exact le_of_lt hlt
    have h2 := hmax y hy; have h3 := congrArg e7Height hxy; rw [e7Height_add, e7Height_add] at h3; omega
  have hMeq : e7Height y₀ = e7Height (e7DomWeight lam) := le_antisymm hM_le hM_ge
  have huniq (y : Fin 7 → ℤ) (hy : y ∈ P.coeff.support) (hym : e7Height y = e7Height (e7DomWeight lam)) : y = e7DomWeight lam := by
    have hne' : (e7AlgAlt (e7Rho + e7DomWeight lam)).coeff (e7Rho + y) ≠ 0 := by rw [← hmul, htop_eq y hy (hym.trans hMeq.symm)]; exact Finsupp.mem_support_iff.mp hy
    rcases hA.2 _ hne' with heq | hlt
    · exact add_left_cancel heq
    · rw [e7Height_add, e7Height_add, hym] at hlt; omega
  refine ⟨by rw [← huniq y₀ hy₀ hMeq, ← htop_eq y₀ hy₀ rfl, huniq y₀ hy₀ hMeq, hmul, hA.1], fun c hc => ?_⟩
  have hle := hmax c (Finsupp.mem_support_iff.mpr hc); rw [hMeq] at hle
  by_cases he : e7Height c = e7Height (e7DomWeight lam)
  · exact Or.inl (huniq c (Finsupp.mem_support_iff.mpr hc) he)
  · exact Or.inr (lt_of_le_of_ne hle he)

def e7FundCharPoly (i : Fin 7) : E7Alg := e7WeylCharPoly (Pi.single i 1)
def e7FundMonomial (lam : Fin 7 → ℕ) : E7Alg := ∏ i : Fin 7, e7FundCharPoly i ^ lam i

private lemma e7_max_isDom_of_weylInv {p : E7Alg} (hp : ∀ w : E7Weyl, e7AlgAct w p = p) {ν : Fin 7 → ℤ}
    (hν : ν ∈ p.coeff.support) (hmax : ∀ c ∈ p.coeff.support, e7Height c ≤ e7Height ν) : e7IsDom ν := fun i => by
  by_contra hlt; push Not at hlt
  have hsm : e7Refl i • ν ∈ p.coeff.support := Finsupp.mem_support_iff.mpr <| by
    have h1 := congrArg (fun q : E7Alg => q.coeff (e7Refl i • ν)) (hp (e7Refl i))
    rw [e7AlgAct_coeff, e7Refl_inv, ← mul_smul, e7Refl_mul_self', one_smul] at h1
    rw [← h1]; exact Finsupp.mem_support_iff.mp hν
  have := hmax _ hsm; rw [e7Height_refl_smul] at this; omega

private lemma e7_weylInv_decomp_gen {S : AddSubgroup E7Alg}
    (hG : ∀ lam : Fin 7 → ℕ, ∃ g ∈ S, (∀ w, e7AlgAct w g = g) ∧ e7HasLeading g (e7DomWeight lam))
    {p : E7Alg} (hinv : ∀ w : E7Weyl, e7AlgAct w p = p) : p ∈ S := by
  have hmeasure : ∀ (m : ℕ × ℕ) (p : E7Alg), (∀ w : E7Weyl, e7AlgAct w p = p) →
      (∀ c ∈ p.coeff.support, e7Height c ≤ (m.1 : ℤ)) → (p.coeff.support.filter fun c => e7Height c = (m.1 : ℤ)).card ≤ m.2 → p ∈ S := fun m =>
    WellFounded.induction (C := fun m : ℕ × ℕ => ∀ p : E7Alg, (∀ w : E7Weyl, e7AlgAct w p = p) →
      (∀ c ∈ p.coeff.support, e7Height c ≤ (m.1 : ℤ)) → (p.coeff.support.filter fun c => e7Height c = (m.1 : ℤ)).card ≤ m.2 → p ∈ S)
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) m fun ⟨M, K⟩ ih p hp hle hcard => by
      by_cases hp0 : p = 0; · rw [hp0]; exact S.zero_mem
      obtain ⟨ν, hν, hν_max⟩ := Finset.exists_max_image p.coeff.support e7Height (e7Alg_support_nonempty hp0)
      have hν_dom := e7_max_isDom_of_weylInv hp hν hν_max
      have hν_nn : 0 ≤ e7Height ν := e7Height_nonneg_of_isDom hν_dom
      let lam : Fin 7 → ℕ := fun i => (ν i).toNat
      obtain ⟨g, hgS, hg_inv, hg_lead⟩ := hG lam; rw [← e7_eq_domWeight_of_isDom hν_dom] at hg_lead
      let p' : E7Alg := p - (p.coeff ν) • g
      have hp'_c (c : Fin 7 → ℤ) : p'.coeff c = p.coeff c - p.coeff ν * g.coeff c := by
        simp only [p', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hp'_inv (w : E7Weyl) : e7AlgAct w p' = p' := by simp only [p', map_sub, e7AlgAct_smul, hp w, hg_inv w]
      have hp'_sub : p'.coeff.support ⊆ p.coeff.support ∪ g.coeff.support := fun c hc => by
        by_contra hnot; simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_ne_iff] at hnot
        exact (Finsupp.mem_support_iff.mp hc) (by rw [hp'_c, hnot.1, hnot.2, mul_zero, sub_zero])
      have hν_not : ν ∉ p'.coeff.support := Finsupp.notMem_support_iff.mpr (by rw [hp'_c, hg_lead.1, mul_one, sub_self])
      have hle_M : e7Height ν ≤ (M : ℤ) := hle ν hν
      by_cases hltM : e7Height ν < (M : ℤ)
      · have hp'_mem := ih ((e7Height ν).toNat, p'.coeff.support.card) (Prod.Lex.left _ _ (show (e7Height ν).toNat < M by omega)) p' hp'_inv (fun c hc => by
          dsimp only; rcases Finset.mem_union.mp (hp'_sub hc) with h1 | h2
          · have := hν_max c h1; omega
          · rcases hg_lead.2 c (Finsupp.mem_support_iff.mp h2) with rfl | hlt <;> omega) (Finset.card_le_card (Finset.filter_subset _ _))
        rw [show p = p' + (p.coeff ν) • g by simp [p']]; exact S.add_mem hp'_mem (zsmul_mem hgS _)
      · have heqM : e7Height ν = (M : ℤ) := le_antisymm hle_M (not_lt.mp hltM)
        have hssub : (p'.coeff.support.filter fun c => e7Height c = (M : ℤ)) ⊂ (p.coeff.support.filter fun c => e7Height c = (M : ℤ)) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc => ?_, fun heq => hν_not (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨hν, heqM⟩)).1⟩
          obtain ⟨hc', hht⟩ := Finset.mem_filter.mp hc; have hne_ν : c ≠ ν := fun h => hν_not (h ▸ hc')
          have hg0 : g.coeff c = 0 := by by_contra hne; rcases hg_lead.2 c hne with he | hlt; exact hne_ν he; omega
          exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun hp0' => (Finsupp.mem_support_iff.mp hc') (by rw [hp'_c, hp0', hg0, mul_zero, sub_zero]), hht⟩
        have hp'_mem := ih (M, (p'.coeff.support.filter fun c => e7Height c = (M : ℤ)).card) (Prod.Lex.right _ (lt_of_lt_of_le (Finset.card_lt_card hssub) hcard)) p' hp'_inv (fun c hc => by
          dsimp only; rcases Finset.mem_union.mp (hp'_sub hc) with h1 | h2
          · exact hle c h1
          · rcases hg_lead.2 c (Finsupp.mem_support_iff.mp h2) with rfl | hlt <;> omega) le_rfl
        rw [show p = p' + (p.coeff ν) • g by simp [p']]; exact S.add_mem hp'_mem (zsmul_mem hgS _)
  by_cases hp0 : p = 0; · rw [hp0]; exact S.zero_mem
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image p.coeff.support e7Height (e7Alg_support_nonempty hp0)
  have hnn : 0 ≤ e7Height c₀ := e7Height_nonneg_of_isDom (e7_max_isDom_of_weylInv hinv hc₀ hmax)
  exact hmeasure ((e7Height c₀).toNat, p.coeff.support.card) p hinv (fun c hc => by have := hmax c hc; omega) (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Steinberg Polynomial Generation Theorem for `E₇`:**
`ℤ[P(E₇)]^{W(E₇)} = ℤ[χ_{ϖ₀}, χ_{ϖ₁}, χ_{ϖ₂}, χ_{ϖ₃}, χ_{ϖ₄}, χ_{ϖ₅}, χ_{ϖ₆}]`
(`133, 912, 8645, 365750, 27664, 1539, 56`). -/
theorem e7_weylInv_mem_fund_subring {p : E7Alg} (hinv : ∀ w : E7Weyl, e7AlgAct w p = p) :
    p ∈ Subring.closure (Set.range e7FundCharPoly) := by
  let R := Subring.closure (Set.range e7FundCharPoly)
  refine e7_weylInv_decomp_gen (S := R.toAddSubgroup) (fun lam => ⟨e7FundMonomial lam, ?_, ?_, ?_⟩) hinv
  · change e7FundMonomial lam ∈ R; exact prod_mem fun i _ => pow_mem (Subring.subset_closure (show e7FundCharPoly i ∈ Set.range e7FundCharPoly from ⟨i, rfl⟩)) (lam i)
  · intro w; rw [e7FundMonomial, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, e7FundCharPoly, e7AlgAct_weylCharPoly]
  · have hlead (i : Fin 7) : e7HasLeading (e7FundCharPoly i ^ lam i) ((lam i : ℤ) • e7FundWeight i) := by
      have h0 : e7DomWeight (Pi.single i 1) = e7FundWeight i := by ext j; by_cases h : j = i <;> simp [e7DomWeight, e7FundWeight, h]
      simpa [e7FundCharPoly, h0] using e7HasLeading_pow (e7WeylCharPoly_hasLeading (Pi.single i 1)) (lam i)
    rw [e7FundMonomial, e7DomWeight_eq_sum, Fin.prod_univ_seven, Fin.sum_univ_seven]
    exact e7HasLeading_mul (e7HasLeading_mul (e7HasLeading_mul (e7HasLeading_mul (e7HasLeading_mul (e7HasLeading_mul (hlead 0) (hlead 1)) (hlead 2)) (hlead 3)) (hlead 4)) (hlead 5)) (hlead 6)

theorem e7_weylInv_mem_char_span {p : E7Alg} (hinv : ∀ w : E7Weyl, e7AlgAct w p = p) :
    p ∈ AddSubgroup.closure (Set.range e7WeylCharPoly) :=
  e7_weylInv_decomp_gen (S := AddSubgroup.closure (Set.range e7WeylCharPoly))
    (fun lam => ⟨e7WeylCharPoly lam, AddSubgroup.subset_closure ⟨lam, rfl⟩, fun w => e7AlgAct_weylCharPoly w lam, e7WeylCharPoly_hasLeading lam⟩) hinv

/-- Both the real `ℝ`-span of `{e7WeylCharRe lam}` and the complex `ℂ`-span of `{e7WeylChar lam}`
are unital subalgebras closed under pointwise multiplication (and `star`). -/
theorem e7WeylChar_span_subalgebra_props :
    ((fun _ : Fin 7 → ℝ => (1 : ℝ)) ∈ Submodule.span ℝ (Set.range e7WeylCharRe)) ∧
    (∀ lam mu : Fin 7 → ℕ, (fun θ : Fin 7 → ℝ => e7WeylCharRe lam θ * e7WeylCharRe mu θ) ∈ Submodule.span ℝ (Set.range e7WeylCharRe)) ∧
    ((fun _ : Fin 7 → ℝ => (1 : ℂ)) ∈ Submodule.span ℂ (Set.range e7WeylChar)) ∧
    (∀ lam mu : Fin 7 → ℕ, (fun θ : Fin 7 → ℝ => e7WeylChar lam θ * e7WeylChar mu θ) ∈ Submodule.span ℂ (Set.range e7WeylChar)) ∧
    (∀ lam : Fin 7 → ℕ, (fun θ : Fin 7 → ℝ => star (e7WeylChar lam θ)) ∈ Submodule.span ℂ (Set.range e7WeylChar)) := by
  have heval_spanC : ∀ q ∈ AddSubgroup.closure (Set.range e7WeylCharPoly),
      (fun θ : Fin 7 → ℝ => e7AlgEval θ q) ∈ Submodule.span ℂ (Set.range e7WeylChar) := fun q hq =>
    AddSubgroup.closure_induction (p := fun q _ => (fun θ => e7AlgEval θ q) ∈ Submodule.span ℂ (Set.range e7WeylChar))
      (by rintro _ ⟨ν, rfl⟩; exact Submodule.subset_span ⟨ν, rfl⟩)
      (by simp only [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by simp only [map_add]; exact Submodule.add_mem _ ha hb)
      (fun _ _ ha => by simp only [map_neg]; exact Submodule.neg_mem _ ha) hq
  have heval_spanR : ∀ q ∈ AddSubgroup.closure (Set.range e7WeylCharPoly),
      (fun θ : Fin 7 → ℝ => (e7AlgEval θ q).re) ∈ Submodule.span ℝ (Set.range e7WeylCharRe) := fun q hq =>
    AddSubgroup.closure_induction (p := fun q _ => (fun θ => (e7AlgEval θ q).re) ∈ Submodule.span ℝ (Set.range e7WeylCharRe))
      (by rintro _ ⟨ν, rfl⟩; exact Submodule.subset_span ⟨ν, rfl⟩)
      (by simp only [map_zero, Complex.zero_re]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by simp only [map_add, Complex.add_re]; exact Submodule.add_mem _ ha hb)
      (fun _ _ ha => by simp only [map_neg, Complex.neg_re]; exact Submodule.neg_mem _ ha) hq
  refine ⟨?_, fun lam mu => ?_, ?_, fun lam mu => ?_, fun lam => ?_⟩
  · rw [show (fun _ : Fin 7 → ℝ => (1 : ℝ)) = e7WeylCharRe ![0, 0, 0, 0, 0, 0, 0] from funext fun θ => by simp [e7WeylCharRe, e7WeylChar_triv]]
    exact Submodule.subset_span ⟨![0, 0, 0, 0, 0, 0, 0], rfl⟩
  · have hinv (w : E7Weyl) : e7AlgAct w (e7WeylCharPoly lam * e7WeylCharPoly mu) = e7WeylCharPoly lam * e7WeylCharPoly mu := by
      rw [map_mul, e7AlgAct_weylCharPoly, e7AlgAct_weylCharPoly]
    have heq : (fun θ : Fin 7 → ℝ => e7WeylCharRe lam θ * e7WeylCharRe mu θ) = fun θ => (e7AlgEval θ (e7WeylCharPoly lam * e7WeylCharPoly mu)).re :=
      funext fun θ => by
        rw [map_mul]; change e7WeylCharRe lam θ * e7WeylCharRe mu θ = (e7WeylChar lam θ * e7WeylChar mu θ).re
        rw [Complex.mul_re, e7WeylChar_im_zero lam θ, e7WeylChar_im_zero mu θ]; simp [e7WeylCharRe]
    rw [heq]; exact heval_spanR _ (e7_weylInv_mem_char_span hinv)
  · rw [show (fun _ : Fin 7 → ℝ => (1 : ℂ)) = e7WeylChar ![0, 0, 0, 0, 0, 0, 0] from funext fun θ => (e7WeylChar_triv θ).symm]
    exact Submodule.subset_span ⟨![0, 0, 0, 0, 0, 0, 0], rfl⟩
  · have hinv (w : E7Weyl) : e7AlgAct w (e7WeylCharPoly lam * e7WeylCharPoly mu) = e7WeylCharPoly lam * e7WeylCharPoly mu := by
      rw [map_mul, e7AlgAct_weylCharPoly, e7AlgAct_weylCharPoly]
    have heq : (fun θ : Fin 7 → ℝ => e7WeylChar lam θ * e7WeylChar mu θ) = fun θ => e7AlgEval θ (e7WeylCharPoly lam * e7WeylCharPoly mu) :=
      funext fun θ => by rw [map_mul]; rfl
    rw [heq]; exact heval_spanC _ (e7_weylInv_mem_char_span hinv)
  · rw [show (fun θ : Fin 7 → ℝ => star (e7WeylChar lam θ)) = e7WeylChar lam from funext fun θ => (e7WeylChar_props lam).2.2.2.1 θ]
    exact Submodule.subset_span ⟨lam, rfl⟩

end
end EverythingIsALie.CompactLie.E7Chars
