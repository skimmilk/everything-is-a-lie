/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.WeylDenom
import EverythingIsALie.CompactLie.E6.Spin10U1

/-!
# All-Weight `E₆` Weyl Character Ring, 6D Torus Orthonormality, Weyl Dimension Formula, and Steinberg Ring

Builds on `CompactE6WeylDenom` and `CompactE6Spin10U1` to establish:
1. Well-founded construction of all dominant-weight `E₆` Weyl characters `e6WeylCharPoly λ` in
   `ℤ[P(E₆)]` and `e6WeylChar λ : (Fin 6 → ℝ) → ℂ` (continuous, `2π`-periodic, `W(E₆)`-invariant,
   with exact charge conjugation `e6WeylChar (e6ConjWt λ) θ = star (e6WeylChar λ θ)` and exact
   `ℤ₃`-center triality eigenvalue `e6WeylChar λ (θ + e6CenterAngle) = ω^{triality(λ)} e6WeylChar λ θ`).
2. **Universal all-weight 6D torus Weyl orthonormality** (`e6_all_dominant_torus_orthogonality`):
   `(1 / (51840 * (2π)^6)) * ∫_{T⁶} star(χ_λ) χ_μ |Δ_{E₆}|² = δ_{λ, μ}`.
3. **All-weight Weyl dimension formula** `e6WeylChar λ 0 = ∏_{α ∈ Φ⁺} ⟨α, λ + ρ⟩ / ⟨α, ρ⟩`.
4. **Steinberg polynomial generation** (`ℤ[P(E₆)]^{W(E₆)} = ℤ[χ₂₇, χ₇₈, χ₃₅₁, χ₂₉₂₅, χ₃₅₁̄, χ₂₇̄]`)
   and unital `*`-subalgebra closure of the `ℂ`-span of `{e6WeylChar λ}`.
-/

namespace EverythingIsALie.CompactLie.E6Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. All-Dominant-Weight `E₆` Weyl Characters, Conjugation, `ℤ₃` Triality, and 6D Orthonormality -/

def e6Orbit (c : Fin 6 → ℤ) : Finset (Fin 6 → ℤ) := e6WeylSet.image (fun w : E6Weyl => w • c)
def e6OrbitSum (c : Fin 6 → ℤ) : E6Alg := ∑ μ ∈ e6Orbit c, AddMonoidAlgebra.single μ 1

/-- Explicit `T⁶` angle representative of the `ℤ₃` center generator `e6CenterGen`. -/
def e6CenterAngle : Fin 6 → ℝ :=
  ![2 * Real.pi / 3, 0, -(2 * Real.pi / 3), 0, 2 * Real.pi / 3, -(2 * Real.pi / 3)]

private lemma e6Alg_eq_sum_single (p : E6Alg) : p = ∑ c ∈ p.coeff.support, AddMonoidAlgebra.single c (p.coeff c) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
  by_cases hx : x ∈ p.coeff.support
  · rw [Finset.sum_eq_single x (fun b _ hb => Finsupp.single_eq_of_ne (Ne.symm hb)) (fun h => (h hx).elim), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun b hb => Finsupp.single_eq_of_ne (fun h : x = b => hx (h ▸ hb)), Finsupp.notMem_support_iff.mp hx]

private lemma e6Alg_mul_coeff (p q : E6Alg) (z : Fin 6 → ℤ) :
    (p * q).coeff z = ∑ x ∈ p.coeff.support, ∑ y ∈ q.coeff.support, if x + y = z then p.coeff x * q.coeff y else 0 := by
  rw [AddMonoidAlgebra.coeff_mul]; rfl

private lemma e6Alg_support_nonempty {p : E6Alg} (hp : p ≠ 0) : p.coeff.support.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hp (AddMonoidAlgebra.ext (Finsupp.ext fun c => Finsupp.notMem_support_iff.mp (by rw [h]; exact Finset.notMem_empty c)))

lemma e6AlgAct_orbitSum (w : E6Weyl) (c : Fin 6 → ℤ) : e6AlgAct w (e6OrbitSum c) = e6OrbitSum c := by
  rw [e6OrbitSum, map_sum]; simp_rw [e6AlgAct_single]
  refine Finset.sum_bij (fun μ _ => w • μ)
    (fun μ hμ => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ
      rw [← mul_smul]; exact Finset.mem_image.mpr ⟨w * u, mem_e6WeylSet _, rfl⟩)
    (fun _ _ _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h)
    (fun ν hν => ⟨w⁻¹ • ν, by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hν
      rw [← mul_smul]; exact Finset.mem_image.mpr ⟨w⁻¹ * u, mem_e6WeylSet _, rfl⟩, smul_inv_smul w ν⟩)
    (fun _ _ => rfl)

private lemma e6AlgDenom_mul_orbitSum (c : Fin 6 → ℤ) :
    e6AlgDenom * e6OrbitSum c = ∑ μ ∈ e6Orbit c, e6AlgAlt (e6Rho + μ) := by
  rw [e6AlgDenom, e6AlgAlt, Finset.sum_mul]
  have hstep (w : E6Weyl) : (e6WeylSign w : ℤ) • AddMonoidAlgebra.single (w • e6Rho) (1 : ℤ) * e6OrbitSum c =
      ∑ μ ∈ e6Orbit c, (e6WeylSign w : ℤ) • AddMonoidAlgebra.single (w • (e6Rho + μ)) 1 := by
    have hbij : e6OrbitSum c = ∑ μ ∈ e6Orbit c, AddMonoidAlgebra.single (w • μ) 1 := by
      have h1 := (e6AlgAct_orbitSum w c).symm; conv_rhs at h1 => rw [e6OrbitSum, map_sum]
      simpa [e6AlgAct_single] using h1
    rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, show w • (e6Rho + μ) = w • e6Rho + w • μ from Matrix.mulVec_add w.val e6Rho μ]
  simp_rw [hstep]; rw [Finset.sum_comm]; rfl

private lemma e6_shifted_norm_lt {lam : Fin 6 → ℕ} {μ : Fin 6 → ℤ}
    (hμ : μ ∈ (e6Orbit (e6DomWeight lam)).erase (e6DomWeight lam)) (w : E6Weyl) (ν : Fin 6 → ℕ)
    (hw : w • (e6Rho + μ) = e6Rho + e6DomWeight ν) :
    (e6NormSq (e6Rho + e6DomWeight ν)).toNat < (e6NormSq (e6Rho + e6DomWeight lam)).toNat := by
  obtain ⟨hμ_ne, hμ_orb⟩ := Finset.mem_erase.mp hμ; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ_orb
  have hdom : e6IsDom (e6DomWeight lam) := fun i => Int.natCast_nonneg (lam i)
  have hht : e6Height (u • e6DomWeight lam) < e6Height (e6DomWeight lam) := (e6_dom_strict_max_height hdom u).resolve_left hμ_ne
  have hsq : e6NormSq (e6Rho + e6DomWeight ν) = e6NormSq (e6Rho + u • e6DomWeight lam) := by rw [← hw, e6NormSq_smul]
  have hnn := e6NormSq_nonneg (e6Rho + e6DomWeight ν)
  rw [hsq, e6NormSq_rho_add, e6NormSq_smul] at hnn
  rw [hsq, e6NormSq_rho_add, e6NormSq_rho_add, e6NormSq_smul]; omega

open Classical in
/-- **Well-founded algebraic construction of ALL dominant-weight `E₆` Weyl characters in `ℤ[P(E₆)]`.** -/
def e6WeylCharPoly : (Fin 6 → ℕ) → E6Alg :=
  WellFounded.fix (InvImage.wf (fun lam : Fin 6 → ℕ => (e6NormSq (e6Rho + e6DomWeight lam)).toNat) Nat.lt_wfRel.wf) fun lam rec =>
    e6OrbitSum (e6DomWeight lam) -
      ((e6Orbit (e6DomWeight lam)).erase (e6DomWeight lam)).attach.sum fun ⟨μ, hμ⟩ =>
        if h : ∃ (w : E6Weyl) (ν : Fin 6 → ℕ), w • (e6Rho + μ) = e6Rho + e6DomWeight ν then
          (e6WeylSign h.choose : ℤ) • rec h.choose_spec.choose (e6_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec)
        else 0

open Classical in
private lemma e6WeylCharPoly_eq (lam : Fin 6 → ℕ) :
    e6WeylCharPoly lam = e6OrbitSum (e6DomWeight lam) -
      ((e6Orbit (e6DomWeight lam)).erase (e6DomWeight lam)).attach.sum fun ⟨μ, _⟩ =>
        if h : ∃ (w : E6Weyl) (ν : Fin 6 → ℕ), w • (e6Rho + μ) = e6Rho + e6DomWeight ν then
          (e6WeylSign h.choose : ℤ) • e6WeylCharPoly h.choose_spec.choose
        else 0 :=
  WellFounded.fix_eq _ _ lam

open Classical in
theorem e6AlgAct_weylCharPoly (w : E6Weyl) (lam : Fin 6 → ℕ) :
    e6AlgAct w (e6WeylCharPoly lam) = e6WeylCharPoly lam := by
  refine WellFounded.induction (C := fun lam : Fin 6 → ℕ => e6AlgAct w (e6WeylCharPoly lam) = e6WeylCharPoly lam)
    (InvImage.wf (fun lam : Fin 6 → ℕ => (e6NormSq (e6Rho + e6DomWeight lam)).toNat) Nat.lt_wfRel.wf) lam fun lam ih => ?_
  rw [e6WeylCharPoly_eq, map_sub, e6AlgAct_orbitSum, map_sum]
  apply congrArg (e6OrbitSum (e6DomWeight lam) - ·)
  refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ => ?_
  dsimp only; split_ifs with h
  · rw [e6AlgAct_smul, ih h.choose_spec.choose (e6_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec)]
  · exact map_zero _

theorem e6AlgDenom_mul_weylCharPoly (lam : Fin 6 → ℕ) :
    e6AlgDenom * e6WeylCharPoly lam = e6AlgAlt (e6Rho + e6DomWeight lam) := by
  classical
  refine WellFounded.induction (C := fun lam : Fin 6 → ℕ => e6AlgDenom * e6WeylCharPoly lam = e6AlgAlt (e6Rho + e6DomWeight lam))
    (InvImage.wf (fun lam : Fin 6 → ℕ => (e6NormSq (e6Rho + e6DomWeight lam)).toNat) Nat.lt_wfRel.wf) lam fun lam ih => ?_
  rw [e6WeylCharPoly_eq, mul_sub, e6AlgDenom_mul_orbitSum]
  have hmem : e6DomWeight lam ∈ e6Orbit (e6DomWeight lam) :=
    Finset.mem_image.mpr ⟨1, mem_e6WeylSet 1, one_smul _ _⟩
  rw [← Finset.add_sum_erase _ _ hmem, Finset.mul_sum]
  have htail : ∑ μ ∈ (e6Orbit (e6DomWeight lam)).erase (e6DomWeight lam), e6AlgAlt (e6Rho + μ) =
      ∑ x ∈ ((e6Orbit (e6DomWeight lam)).erase (e6DomWeight lam)).attach,
        e6AlgDenom * (if h : ∃ (w : E6Weyl) (ν : Fin 6 → ℕ), w • (e6Rho + x.1) = e6Rho + e6DomWeight ν then
          (e6WeylSign h.choose : ℤ) • e6WeylCharPoly h.choose_spec.choose else 0) := by
    rw [← Finset.sum_attach ((e6Orbit (e6DomWeight lam)).erase (e6DomWeight lam)) (fun μ => e6AlgAlt (e6Rho + μ))]
    refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ => ?_
    split_ifs with h
    · rw [mul_smul_comm, ih h.choose_spec.choose (e6_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec), ← h.choose_spec.choose_spec, e6AlgAlt_smul, smul_smul, e6_sign_sq, one_smul]
    · rw [mul_zero]; obtain ⟨w, hw_dom⟩ := e6_exists_dom_in_orbit (e6Rho + μ)
      have hnotst : ¬ e6CompactWeylData.IsStrictDom (w • (e6Rho + μ)) := fun hst => by obtain ⟨ν, hν⟩ := (e6_strictDom_iff_exists_domWeight _).mp hst; exact h ⟨w, ν, hν⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin 6, (w • (e6Rho + μ)) i = 0 := by
        by_contra hall; push Not at hall
        exact hnotst fun i => by simpa [e6CompactWeylData, e6SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have h0 : e6AlgAlt (w • (e6Rho + μ)) = 0 := e6AlgAlt_eq_zero_of_odd_fix (w := e6Refl i) (by rw [e6Refl_mulVec, hi, zero_smul, sub_zero]) (e6Refl_sign i)
      rw [e6AlgAlt_smul] at h0; have h1 := congrArg ((e6WeylSign w : ℤ) • ·) h0; rw [smul_smul, e6_sign_sq, one_smul, smul_zero] at h1; exact h1
  rw [htail, add_sub_cancel_right]

/-- **All-dominant-weight `E₆` Weyl character** `e6WeylChar λ : (Fin 6 → ℝ) → ℂ`. -/
def e6WeylChar (lam : Fin 6 → ℕ) (θ : Fin 6 → ℝ) : ℂ := e6AlgEval θ (e6WeylCharPoly lam)

lemma e6AlgEval_eq_sum (p : E6Alg) (θ : Fin 6 → ℝ) : e6AlgEval θ p = ∑ c ∈ p.coeff.support, (p.coeff c : ℂ) * torusChar 6 c θ := by
  conv_lhs => rw [e6Alg_eq_sum_single p]; rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => e6AlgEval_single θ c (p.coeff c)
lemma continuous_e6AlgEval (p : E6Alg) : Continuous (fun θ : Fin 6 → ℝ => e6AlgEval θ p) := by
  simp_rw [e6AlgEval_eq_sum]; exact continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_torusChar 6 c)

lemma torusChar_e6WeylAngleAct (w : E6Weyl) (c : Fin 6 → ℤ) (θ : Fin 6 → ℝ) :
    torusChar 6 c (e6WeylAngleAct w θ) = torusChar 6 (w⁻¹ • c) θ := by
  have htc (m : Fin 6 → ℤ) (φ : Fin 6 → ℝ) : torusChar 6 m φ = Complex.exp ((((∑ i : Fin 6, (m i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [htc, htc]; congr 2; congr 1
  change (fun i => (c i : ℝ)) ⬝ᵥ ((w⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ θ) = (fun i => ((w⁻¹.val *ᵥ c) i : ℝ)) ⬝ᵥ θ
  rw [Matrix.dotProduct_mulVec]; congr 1; funext i
  change ∑ j, (c j : ℝ) * (w⁻¹.val i j : ℝ) = ((∑ j, w⁻¹.val i j * c j : ℤ) : ℝ)
  simp only [Int.cast_sum, Int.cast_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma e6AlgEval_act (w : E6Weyl) (p : E6Alg) (θ : Fin 6 → ℝ) :
    e6AlgEval (e6WeylAngleAct w θ) p = e6AlgEval θ (e6AlgAct w⁻¹ p) := by
  have h1 : e6AlgEval θ (e6AlgAct w⁻¹ p) = ∑ c ∈ p.coeff.support, (p.coeff c : ℂ) * torusChar 6 (w⁻¹ • c) θ := by
    conv_lhs => rw [e6Alg_eq_sum_single p, map_sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [e6AlgAct_single, e6AlgEval_single]
  rw [e6AlgEval_eq_sum, h1]; exact Finset.sum_congr rfl fun c _ => by rw [torusChar_e6WeylAngleAct]

lemma e6AlgEval_neg (p : E6Alg) (θ : Fin 6 → ℝ) : e6AlgEval θ (e6AlgNeg p) = star (e6AlgEval θ p) := by
  conv_lhs => rw [e6Alg_eq_sum_single p, map_sum, map_sum]
  rw [e6AlgEval_eq_sum, star_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [e6AlgNeg_single, e6AlgEval_single, star_mul', star_intCast, star_torusChar, mul_comm]

lemma torusChar_add_e6CenterAngle (c : Fin 6 → ℤ) (θ : Fin 6 → ℝ) :
    torusChar 6 c (θ + e6CenterAngle) = omega3 ^ (e6CenterCharge c).val * torusChar 6 c θ := by
  have htc (φ : Fin 6 → ℝ) : torusChar 6 c φ = Complex.exp ((((∑ i : Fin 6, (c i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]; congr 1; push_cast; ring
  have hshift : ∑ i : Fin 6, (c i : ℝ) * e6CenterAngle i = ((c 0 - c 2 + c 4 - c 5 : ℤ) : ℝ) * (2 * Real.pi / 3) := by
    simp only [Fin.sum_univ_six, e6CenterAngle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  have hmod : ((c 0 - c 2 + c 4 - c 5 - ((e6CenterCharge c).val : ℤ) : ℤ) : ZMod 3) = 0 := by
    rw [Int.cast_sub]; change e6CenterCharge c - (((e6CenterCharge c).val : ℤ) : ZMod 3) = 0; simp
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hmod
  have hlin : (c 0 - c 2 + c 4 - c 5 : ℤ) = ((e6CenterCharge c).val : ℤ) + 3 * q := by omega
  have hexp : Complex.exp ((((∑ i : Fin 6, (c i : ℝ) * e6CenterAngle i : ℝ) : ℂ)) * Complex.I) = omega3 ^ (e6CenterCharge c).val := by
    rw [hshift, hlin]; simp only [omega3, phaseC, ← Complex.exp_nat_mul]
    rw [show ((((↑(e6CenterCharge c).val + 3 * q : ℤ) : ℝ) * (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I =
        ((e6CenterCharge c).val : ℂ) * (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) + (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  rw [htc, htc, show ∑ i : Fin 6, (c i : ℝ) * (θ + e6CenterAngle) i =
      (∑ i : Fin 6, (c i : ℝ) * e6CenterAngle i) + (∑ i : Fin 6, (c i : ℝ) * θ i) by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring,
    Complex.ofReal_add, add_mul, Complex.exp_add, hexp]

lemma e6WeylAlt_add_e6CenterAngle (s : Fin 6 → ℤ) (θ : Fin 6 → ℝ) :
    e6WeylAlt s (θ + e6CenterAngle) = omega3 ^ (e6CenterCharge s).val * e6WeylAlt s θ := by
  rw [e6WeylAlt, e6WeylAlt, weylAlt, weylAlt, ← sum_frozenUniv, ← sum_frozenUniv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : e6CenterCharge (w • s) = e6CenterCharge s := e6Weyl_center_mulVec w s
  change ((e6WeylSign w : ℤ) : ℂ) * torusChar 6 (w • s) (θ + e6CenterAngle) =
    omega3 ^ (e6CenterCharge s).val * (((e6WeylSign w : ℤ) : ℂ) * torusChar 6 (w • s) θ)
  rw [torusChar_add_e6CenterAngle, hc]; ring

theorem e6WeylDenom_star (θ : Fin 6 → ℝ) : star (e6WeylDenom θ) = e6WeylDenom θ := by
  rw [show e6WeylDenom θ = e6AlgEval θ e6AlgDenom from (e6AlgEval_algAlt e6Rho θ).symm,
    ← e6AlgEval_neg, e6AlgDenom, e6AlgNeg_algAlt, ← e6W0_smul_rho, e6AlgAlt_smul, e6W0_sign, Units.val_one, one_zsmul]

theorem e6WeylChar_props (lam : Fin 6 → ℕ) :
    Continuous (e6WeylChar lam) ∧
    (∀ (k : Fin 6 → ℤ) (θ : Fin 6 → ℝ), e6WeylChar lam (fun i => θ i + 2 * Real.pi * k i) = e6WeylChar lam θ) ∧
    (∀ (w : E6Weyl) (θ : Fin 6 → ℝ), e6WeylChar lam (e6WeylAngleAct w θ) = e6WeylChar lam θ) ∧
    (∀ θ : Fin 6 → ℝ, e6WeylChar (e6ConjWt lam) θ = star (e6WeylChar lam θ)) ∧
    (∀ θ : Fin 6 → ℝ, e6WeylChar lam (θ + e6CenterAngle) = omega3 ^ (e6CenterCharge (e6DomWeight lam)).val * e6WeylChar lam θ) ∧
    (∀ θ : Fin 6 → ℝ, e6WeylChar lam θ * e6WeylDenom θ = e6WeylAlt (e6Rho + e6DomWeight lam) θ) := by
  have hper (c k : Fin 6 → ℤ) (θ : Fin 6 → ℝ) : torusChar 6 c (fun i => θ i + 2 * Real.pi * k i) = torusChar 6 c θ := by
    unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (c i : ℂ) * (((θ i + 2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) * Complex.I = (c i : ℂ) * (θ i : ℂ) * Complex.I + ((c i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  have hmul (ν : Fin 6 → ℕ) (θ : Fin 6 → ℝ) : e6WeylChar ν θ * e6WeylDenom θ = e6WeylAlt (e6Rho + e6DomWeight ν) θ := by
    rw [mul_comm, e6WeylChar, show e6WeylDenom θ = e6AlgEval θ e6AlgDenom from (e6AlgEval_algAlt e6Rho θ).symm,
      ← map_mul, e6AlgDenom_mul_weylCharPoly, e6AlgEval_algAlt]
  have hconj (θ : Fin 6 → ℝ) : e6WeylChar (e6ConjWt lam) θ = star (e6WeylChar lam θ) :=
    eq_of_e6WeylDenom_mul_eq (f := e6WeylChar (e6ConjWt lam)) (g := fun φ => star (e6WeylChar lam φ))
      (continuous_e6AlgEval _) (continuous_star.comp (continuous_e6AlgEval _)) (fun φ => by
      rw [mul_comm, hmul, ← e6WeylDenom_star φ, ← star_mul', mul_comm (e6WeylDenom φ) (e6WeylChar lam φ), hmul,
        ← e6AlgEval_algAlt (e6Rho + e6DomWeight lam) φ, ← e6AlgEval_neg, e6AlgNeg_algAlt,
        show -(e6Rho + e6DomWeight lam) = e6W0 • (e6Rho + e6DomWeight (e6ConjWt lam)) by
          change -(e6Rho + e6DomWeight lam) = e6W0.val *ᵥ (e6Rho + e6DomWeight (e6ConjWt lam))
          rw [Matrix.mulVec_add]; change _ = e6W0 • e6Rho + e6W0 • e6DomWeight (e6ConjWt lam)
          rw [e6W0_smul_rho, e6W0_smul_conjWt]; abel,
        e6AlgAlt_smul, e6W0_sign, Units.val_one, one_zsmul, e6AlgEval_algAlt]) θ
  have htri (θ : Fin 6 → ℝ) : e6WeylChar lam (θ + e6CenterAngle) = omega3 ^ (e6CenterCharge (e6DomWeight lam)).val * e6WeylChar lam θ :=
    eq_of_e6WeylDenom_mul_eq (f := fun φ => e6WeylChar lam (φ + e6CenterAngle))
      (g := fun φ => omega3 ^ (e6CenterCharge (e6DomWeight lam)).val * e6WeylChar lam φ)
      ((continuous_e6AlgEval _).comp (continuous_id.add continuous_const))
      (continuous_const.mul (continuous_e6AlgEval _)) (fun φ => by
      have hd : e6WeylDenom (φ + e6CenterAngle) = e6WeylDenom φ := by
        change e6WeylAlt e6Rho (φ + e6CenterAngle) = e6WeylAlt e6Rho φ
        rw [e6WeylAlt_add_e6CenterAngle, show e6CenterCharge e6Rho = 0 by decide]; simp
      rw [← hd, mul_comm (e6WeylDenom (φ + e6CenterAngle)), hmul, e6WeylAlt_add_e6CenterAngle,
        map_add, show e6CenterCharge e6Rho = 0 by decide, zero_add, hd, ← mul_assoc, mul_comm (e6WeylDenom φ), mul_assoc,
        mul_comm (e6WeylDenom φ), hmul]) θ
  exact ⟨continuous_e6AlgEval _, fun k θ => by simp only [e6WeylChar, e6AlgEval_eq_sum, hper],
    fun w θ => by rw [e6WeylChar, e6AlgEval_act, e6AlgAct_weylCharPoly]; rfl, hconj, htri, hmul lam⟩

/-- **Universal All-Dominant-Weight 6D Torus Weyl Character Orthonormality (`|W(E₆)| = 51,840`)**
for ALL `lam, mu : Fin 6 → ℕ`. -/
theorem e6_all_dominant_torus_orthogonality (lam mu : Fin 6 → ℕ) :
    ((1 : ℂ) / ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6)) *
      torusIntegral 6 (fun θ => star (e6WeylChar lam θ) * e6WeylChar mu θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      if lam = mu then 1 else 0 := by
  have h := compact_weylInner_orthogonality e6CompactWeylData (e6_rho_add_domWeight_strictDom mu) (e6_rho_add_domWeight_strictDom lam)
    (fun θ => by rw [mul_comm]; exact (e6WeylChar_props mu).2.2.2.2.2 θ)
    (fun θ => by rw [mul_comm]; exact (e6WeylChar_props lam).2.2.2.2.2 θ)
  rw [weylInner, show Fintype.card e6CompactWeylData.W = 51840 from card_e6Weyl] at h
  have hiff : e6Rho + e6DomWeight mu = e6Rho + e6DomWeight lam ↔ lam = mu :=
    ⟨fun heq => (e6DomWeight_injective (add_left_cancel heq)).symm, fun heq => by rw [heq]⟩
  have hfun : (fun θ => star (e6WeylChar lam θ) * e6WeylChar mu θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      fun θ => e6WeylChar mu θ * star (e6WeylChar lam θ) * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ) :=
    funext fun θ => by ring
  have hcast : ((51840 : ℕ) : ℂ) = (51840 : ℂ) := by norm_num
  rw [hfun]; rw [hcast] at h; rw [h]; by_cases hlm : lam = mu <;> simp [hlm, hiff]

/-! ### 2. All-Weight Weyl Dimension Formula -/

/-- **All-Weight `E₆` Weyl Dimension Formula:** `χ_λ(0) = ∏_{α ∈ Φ⁺} ⟨α, λ + ρ⟩ / ⟨α, ρ⟩` for EVERY `λ : Fin 6 → ℕ`. -/
theorem e6WeylChar_zero_mul_denom_prod (lam : Fin 6 → ℕ) :
    e6WeylChar lam 0 * (∏ α ∈ e6PosRoots, (e6Height α : ℂ)) =
      ∏ α ∈ e6PosRoots, ((e6Inner α (e6Rho + e6DomWeight lam) : ℤ) : ℂ) := by
  let s := e6Rho + e6DomWeight lam
  let vR : Fin 6 → ℝ := fun i => ((e6Gram *ᵥ e6Rho) i : ℝ)
  let vS : Fin 6 → ℝ := fun i => ((e6Gram *ᵥ s) i : ℝ)
  have hdotG (a b : Fin 6 → ℤ) : ∑ i : Fin 6, (a i : ℝ) * ((e6Gram *ᵥ b) i : ℝ) = ((e6Inner a b : ℤ) : ℝ) := by
    exact_mod_cast (rfl : a ⬝ᵥ (e6Gram *ᵥ b) = e6Inner a b)
  have hsym (t : ℝ) : e6WeylAlt s (t • vR) = e6WeylDenom (t • vS) := by
    rw [e6WeylAlt, e6WeylDenom, weylAlt, weylAlt]
    refine fintype_sum_equiv_of (Equiv.inv E6Weyl) _ _ fun w => ?_
    have hinv : (e6WeylSign w⁻¹ : ℤ) = (e6WeylSign w : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e6WeylSign w) with h | h <;> simp [h]
    have htc (m : Fin 6 → ℤ) (φ : Fin 6 → ℝ) : torusChar 6 m φ = Complex.exp ((((∑ i : Fin 6, (m i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
      simp only [torusChar, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]; congr 1; push_cast; ring
    change ((e6WeylSign w : ℤ) : ℂ) * torusChar 6 (w • s) (t • vR) = ((e6WeylSign w⁻¹ : ℤ) : ℂ) * torusChar 6 (w⁻¹ • e6Rho) (t • vS)
    rw [hinv, htc, htc]; congr 3; congr 1
    have h1 : ∑ i : Fin 6, ((w • s) i : ℝ) * (t * vR i) = t * ((e6Inner (w • s) e6Rho : ℤ) : ℝ) := by simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have h2 : ∑ i : Fin 6, ((w⁻¹ • e6Rho) i : ℝ) * (t * vS i) = t * ((e6Inner (w⁻¹ • e6Rho) s : ℤ) : ℝ) := by simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have h3 : e6Inner (w • s) e6Rho = e6Inner (w⁻¹ • e6Rho) s := by
      have h' := e6Inner_smul w s (w⁻¹ • e6Rho); rw [smul_inv_smul] at h'; rw [h', e6Inner_comm]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [h1, h2, h3]
  have hlim_sin (c : ℝ) : Filter.Tendsto (fun t : ℝ => (Real.sin (c * t) / t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds (c : ℂ)) := by
    have hd : HasDerivAt (fun t : ℝ => Real.sin (c * t)) c 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
    have ht : Filter.Tendsto (fun t : ℝ => Real.sin (c * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds c) := by simpa [zero_add, div_eq_inv_mul] using hd.tendsto_slope_zero
    simpa [Function.comp_def, Complex.ofReal_div] using (Complex.continuous_ofReal.tendsto c).comp ht
  have hprod_lim (a : Fin 6 → ℤ) : Filter.Tendsto (fun t : ℝ => ∏ α ∈ e6PosRoots, ((Real.sin ((((e6Inner α a : ℤ) : ℝ) / 2) * t) / t : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (∏ α ∈ e6PosRoots, (((e6Inner α a : ℤ) : ℂ) / 2))) :=
    tendsto_finsetProd e6PosRoots fun α _ => by simpa [Complex.ofReal_div] using hlim_sin (((e6Inner α a : ℤ) : ℝ) / 2)
  have hc0 : Filter.Tendsto (fun t : ℝ => e6WeylChar lam (t • vR)) (nhdsWithin 0 {0}ᶜ) (nhds (e6WeylChar lam 0)) := by
    have hcont : Continuous (fun t : ℝ => e6WeylChar lam (t • vR)) := (e6WeylChar_props lam).1.comp (continuous_id.smul continuous_const)
    simpa only [zero_smul] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hL := hc0.mul (hprod_lim e6Rho)
  have heq_fn : Set.EqOn (fun t : ℝ => e6WeylChar lam (t • vR) * ∏ α ∈ e6PosRoots, ((Real.sin ((((e6Inner α e6Rho : ℤ) : ℝ) / 2) * t) / t : ℂ)))
      (fun t : ℝ => ∏ α ∈ e6PosRoots, ((Real.sin ((((e6Inner α s : ℤ) : ℝ) / 2) * t) / t : ℂ))) ({0}ᶜ) := by
    intro t _
    have hmul := (e6WeylChar_props lam).2.2.2.2.2 (t • vR); rw [hsym t, e6_weylDenom_eq_trig, e6_weylDenom_eq_trig] at hmul
    have harg (b α : Fin 6 → ℤ) : (∑ i : Fin 6, (α i : ℝ) * ((t • fun k => ((e6Gram *ᵥ b) k : ℝ)) i)) / 2 = (((e6Inner α b : ℤ) : ℝ) / 2) * t := by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]; ring
    dsimp only [vR, vS] at hmul; simp_rw [harg] at hmul
    have hdiv (b : Fin 6 → ℤ) : (∏ α ∈ e6PosRoots, (Real.sin ((((e6Inner α b : ℤ) : ℝ) / 2) * t) : ℂ)) / (t : ℂ) ^ 36 =
        ∏ α ∈ e6PosRoots, ((Real.sin ((((e6Inner α b : ℤ) : ℝ) / 2) * t) / t : ℂ)) := by rw [Finset.prod_div_distrib, Finset.prod_const, e6_root_and_weight_cards.2.1]
    have h2 : e6WeylChar lam (t • vR) * (∏ α ∈ e6PosRoots, (Real.sin ((((e6Inner α e6Rho : ℤ) : ℝ) / 2) * t) : ℂ)) =
        ∏ α ∈ e6PosRoots, (Real.sin ((((e6Inner α s : ℤ) : ℝ) / 2) * t) : ℂ) := by
      refine mul_left_cancel₀ (by norm_num : ((2 : ℂ) ^ 36) ≠ 0) ?_
      rw [← mul_assoc, mul_comm ((2 : ℂ) ^ 36), mul_assoc]; exact hmul
    dsimp only; rw [← hdiv e6Rho, ← hdiv s, ← mul_div_assoc, h2]
  have huniq := tendsto_nhds_unique (hL.congr' (Filter.eventually_of_mem self_mem_nhdsWithin heq_fn)) (hprod_lim s)
  simp_rw [Finset.prod_div_distrib, Finset.prod_const, e6_root_and_weight_cards.2.1] at huniq
  have hres := congrArg (· * (2 : ℂ) ^ 36) huniq
  simp only [mul_div_assoc', div_mul_cancel₀ _ (by norm_num : ((2 : ℂ) ^ 36) ≠ 0)] at hres; exact hres

theorem e6WeylChar_zero_eq_of_div (lam : Fin 6 → ℕ) (d : ℕ)
    (hd : (e6PosRootsList.map fun α => e6Inner α (e6Rho + e6DomWeight lam)).prod =
      (d : ℤ) * (e6PosRootsList.map fun α => e6Height α).prod) :
    e6WeylChar lam 0 = (d : ℂ) := by
  have h := e6WeylChar_zero_mul_denom_prod lam
  have hnd : e6PosRootsList.Nodup := e6RootsList_nodup.filter _
  have hpos : (∏ α ∈ e6PosRoots, (e6Height α : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α hα => Int.cast_ne_zero.mpr (ne_of_gt (e6_posRoots_height_pos α hα))
  have hfin : ∏ α ∈ e6PosRoots, e6Inner α (e6Rho + e6DomWeight lam) = (d : ℤ) * ∏ α ∈ e6PosRoots, e6Height α := by
    rw [e6PosRoots, List.prod_toFinset _ hnd, List.prod_toFinset _ hnd]; exact hd
  have hnum : (∏ α ∈ e6PosRoots, ((e6Inner α (e6Rho + e6DomWeight lam) : ℤ) : ℂ)) = (d : ℂ) * ∏ α ∈ e6PosRoots, (e6Height α : ℂ) := by
    exact_mod_cast hfin
  rw [hnum] at h; exact mul_right_cancel₀ hpos h

theorem e6WeylChar_triv (θ : Fin 6 → ℝ) : e6WeylChar ![0, 0, 0, 0, 0, 0] θ = 1 :=
  eq_of_e6WeylDenom_mul_eq (e6WeylChar_props _).1 continuous_const (fun x => by
    rw [mul_comm, (e6WeylChar_props _).2.2.2.2.2, show e6Rho + e6DomWeight ![0, 0, 0, 0, 0, 0] = e6Rho by decide, mul_one]; rfl) θ

/-! ### 3. Steinberg Polynomial Generation (`ℤ[P(E₆)]^{W(E₆)} = ℤ[χ₂₇, χ₇₈, χ₃₅₁, χ₂₉₂₅, χ₃₅₁̄, χ₂₇̄]`) & `*`-Subalgebra -/

def e6HasLeading (p : E6Alg) (μ : Fin 6 → ℤ) : Prop :=
  p.coeff μ = 1 ∧ ∀ c, p.coeff c ≠ 0 → c = μ ∨ e6Height c < e6Height μ

private lemma e6HasLeading_one : e6HasLeading 1 0 :=
  ⟨by simp [AddMonoidAlgebra.one_def], fun c hc => Or.inl (by by_contra hne; exact hc (by rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]))⟩

private lemma e6HasLeading_mul {p q : E6Alg} {a b : Fin 6 → ℤ} (hp : e6HasLeading p a) (hq : e6HasLeading q b) :
    e6HasLeading (p * q) (a + b) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [e6Alg_mul_coeff]
    have ha : a ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hp.1]; decide)
    have hb : b ∈ q.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hq.1]; decide)
    rw [Finset.sum_eq_single a (fun x hx hxa => Finset.sum_eq_zero fun y hy => if_neg fun hxy => by
        have h1 := (hp.2 x (Finsupp.mem_support_iff.mp hx)).resolve_left hxa
        have h2 : e6Height y ≤ e6Height b := by rcases hq.2 y (Finsupp.mem_support_iff.mp hy) with rfl | hlt; exact le_rfl; exact le_of_lt hlt
        have h3 := congrArg e6Height hxy; rw [e6Height_add, e6Height_add] at h3; omega) (fun h => (h ha).elim),
      Finset.sum_eq_single b (fun y _ hyb => if_neg fun hxy => hyb (add_left_cancel hxy)) (fun h => (h hb).elim), if_pos rfl, hp.1, hq.1, mul_one]
  · rw [e6Alg_mul_coeff] at hz
    have hex : ∃ x ∈ p.coeff.support, ∃ y ∈ q.coeff.support, x + y = z := by
      by_contra hall; push Not at hall; exact hz (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hall x hx y hy))
    obtain ⟨x, hx, y, hy, rfl⟩ := hex
    rcases hp.2 x (Finsupp.mem_support_iff.mp hx) with rfl | h1 <;> rcases hq.2 y (Finsupp.mem_support_iff.mp hy) with rfl | h2 <;>
      first | exact Or.inl rfl | exact Or.inr (by rw [e6Height_add, e6Height_add]; omega)

private lemma e6HasLeading_pow {p : E6Alg} {a : Fin 6 → ℤ} (hp : e6HasLeading p a) (n : ℕ) : e6HasLeading (p ^ n) ((n : ℤ) • a) := by
  induction n with
  | zero => simpa using e6HasLeading_one
  | succ k ih => rw [pow_succ, show ((k + 1 : ℕ) : ℤ) • a = (k : ℤ) • a + a by push_cast; rw [add_smul, one_smul]]; exact e6HasLeading_mul ih hp

private lemma e6AlgAlt_hasLeading {s : Fin 6 → ℤ} (hs : e6CompactWeylData.IsStrictDom s) : e6HasLeading (e6AlgAlt s) s := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [e6AlgAlt_coeff, Finset.sum_eq_single (1 : E6Weyl) (fun w _ hw => by
      have hne : w • s ≠ s := fun h => hw (e6_chamber_disjoint s s hs hs w h).2
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero])
      (fun hn => (hn (mem_e6WeylSet 1)).elim),
      one_smul, map_one, Units.val_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · rw [e6AlgAlt_coeff] at hc
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hwc : w • s = c := by by_contra hne; exact hw (by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero])
    rw [← hwc]; exact e6_dom_strict_max_height (fun i => le_of_lt (by simpa [e6CompactWeylData, e6SimpleCoroots] using hs i)) w

/-- Every `e6WeylCharPoly λ` has unique highest-height leading term `e6DomWeight λ` with coefficient `1`. -/
theorem e6WeylCharPoly_hasLeading (lam : Fin 6 → ℕ) : e6HasLeading (e6WeylCharPoly lam) (e6DomWeight lam) := by
  have hD : e6HasLeading e6AlgDenom e6Rho := e6AlgAlt_hasLeading (by simpa [e6DomWeight_zero] using e6_rho_add_domWeight_strictDom 0)
  have hA := e6AlgAlt_hasLeading (e6_rho_add_domWeight_strictDom lam); set P := e6WeylCharPoly lam
  have hmul : e6AlgDenom * P = e6AlgAlt (e6Rho + e6DomWeight lam) := e6AlgDenom_mul_weylCharPoly lam
  have hneP : P.coeff.support.Nonempty := e6Alg_support_nonempty fun h0 => by
    rw [h0, mul_zero] at hmul; have := congrArg (fun q : E6Alg => q.coeff (e6Rho + e6DomWeight lam)) hmul; rw [hA.1] at this; simp at this
  obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image P.coeff.support e6Height hneP
  have htop_eq (y : Fin 6 → ℤ) (hy : y ∈ P.coeff.support) (hym : e6Height y = e6Height y₀) : (e6AlgDenom * P).coeff (e6Rho + y) = P.coeff y := by
    rw [e6Alg_mul_coeff]; have hR : e6Rho ∈ e6AlgDenom.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hD.1]; decide)
    rw [Finset.sum_eq_single e6Rho (fun x hx hxr => Finset.sum_eq_zero fun y' hy' => if_neg fun hxy => by
        have h1 := (hD.2 x (Finsupp.mem_support_iff.mp hx)).resolve_left hxr; have h2 := hmax y' hy'
        have h3 := congrArg e6Height hxy; rw [e6Height_add, e6Height_add] at h3; omega) (fun h => (h hR).elim),
      Finset.sum_eq_single y (fun y' _ hyy => if_neg fun hxy => hyy (add_left_cancel hxy)) (fun h => (h hy).elim), if_pos rfl, hD.1, one_mul]
  have hM_le : e6Height y₀ ≤ e6Height (e6DomWeight lam) := by
    have hne' : (e6AlgAlt (e6Rho + e6DomWeight lam)).coeff (e6Rho + y₀) ≠ 0 := by rw [← hmul, htop_eq y₀ hy₀ rfl]; exact Finsupp.mem_support_iff.mp hy₀
    rcases hA.2 _ hne' with heq | hlt
    · rw [add_left_cancel heq]
    · rw [e6Height_add, e6Height_add] at hlt; omega
  have hM_ge : e6Height (e6DomWeight lam) ≤ e6Height y₀ := by
    have hne' : (e6AlgDenom * P).coeff (e6Rho + e6DomWeight lam) ≠ 0 := by rw [hmul, hA.1]; decide
    rw [e6Alg_mul_coeff] at hne'
    have hex : ∃ x ∈ e6AlgDenom.coeff.support, ∃ y ∈ P.coeff.support, x + y = e6Rho + e6DomWeight lam := by
      by_contra hall; push Not at hall; exact hne' (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hall x hx y hy))
    obtain ⟨x, hx, y, hy, hxy⟩ := hex
    have h1 : e6Height x ≤ e6Height e6Rho := by rcases hD.2 x (Finsupp.mem_support_iff.mp hx) with rfl | hlt; exact le_rfl; exact le_of_lt hlt
    have h2 := hmax y hy; have h3 := congrArg e6Height hxy; rw [e6Height_add, e6Height_add] at h3; omega
  have hMeq : e6Height y₀ = e6Height (e6DomWeight lam) := le_antisymm hM_le hM_ge
  have huniq (y : Fin 6 → ℤ) (hy : y ∈ P.coeff.support) (hym : e6Height y = e6Height (e6DomWeight lam)) : y = e6DomWeight lam := by
    have hne' : (e6AlgAlt (e6Rho + e6DomWeight lam)).coeff (e6Rho + y) ≠ 0 := by rw [← hmul, htop_eq y hy (hym.trans hMeq.symm)]; exact Finsupp.mem_support_iff.mp hy
    rcases hA.2 _ hne' with heq | hlt
    · exact add_left_cancel heq
    · rw [e6Height_add, e6Height_add, hym] at hlt; omega
  refine ⟨by rw [← huniq y₀ hy₀ hMeq, ← htop_eq y₀ hy₀ rfl, huniq y₀ hy₀ hMeq, hmul, hA.1], fun c hc => ?_⟩
  have hle := hmax c (Finsupp.mem_support_iff.mpr hc); rw [hMeq] at hle
  by_cases he : e6Height c = e6Height (e6DomWeight lam)
  · exact Or.inl (huniq c (Finsupp.mem_support_iff.mpr hc) he)
  · exact Or.inr (lt_of_le_of_ne hle he)

def e6FundCharPoly (i : Fin 6) : E6Alg := e6WeylCharPoly (Pi.single i 1)
def e6FundMonomial (lam : Fin 6 → ℕ) : E6Alg := ∏ i : Fin 6, e6FundCharPoly i ^ lam i

private lemma e6_max_isDom_of_weylInv {p : E6Alg} (hp : ∀ w : E6Weyl, e6AlgAct w p = p) {ν : Fin 6 → ℤ}
    (hν : ν ∈ p.coeff.support) (hmax : ∀ c ∈ p.coeff.support, e6Height c ≤ e6Height ν) : e6IsDom ν := fun i => by
  by_contra hlt; push Not at hlt
  have hsm : e6Refl i • ν ∈ p.coeff.support := Finsupp.mem_support_iff.mpr <| by
    have h1 := congrArg (fun q : E6Alg => q.coeff (e6Refl i • ν)) (hp (e6Refl i))
    rw [e6AlgAct_coeff, show (e6Refl i)⁻¹ = e6Refl i from inv_eq_of_mul_eq_one_left (e6Refl_mul_self' i), ← mul_smul, e6Refl_mul_self', one_smul] at h1
    rw [← h1]; exact Finsupp.mem_support_iff.mp hν
  have := hmax _ hsm; rw [e6Height_refl_smul] at this; omega

private lemma e6_weylInv_decomp_gen {S : AddSubgroup E6Alg}
    (hG : ∀ lam : Fin 6 → ℕ, ∃ g ∈ S, (∀ w, e6AlgAct w g = g) ∧ e6HasLeading g (e6DomWeight lam))
    {p : E6Alg} (hinv : ∀ w : E6Weyl, e6AlgAct w p = p) : p ∈ S := by
  have hmeasure : ∀ (m : ℕ × ℕ) (p : E6Alg), (∀ w : E6Weyl, e6AlgAct w p = p) →
      (∀ c ∈ p.coeff.support, e6Height c ≤ (m.1 : ℤ)) → (p.coeff.support.filter fun c => e6Height c = (m.1 : ℤ)).card ≤ m.2 → p ∈ S := fun m =>
    WellFounded.induction (C := fun m : ℕ × ℕ => ∀ p : E6Alg, (∀ w : E6Weyl, e6AlgAct w p = p) →
      (∀ c ∈ p.coeff.support, e6Height c ≤ (m.1 : ℤ)) → (p.coeff.support.filter fun c => e6Height c = (m.1 : ℤ)).card ≤ m.2 → p ∈ S)
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) m fun ⟨M, K⟩ ih p hp hle hcard => by
      by_cases hp0 : p = 0; · rw [hp0]; exact S.zero_mem
      obtain ⟨ν, hν, hν_max⟩ := Finset.exists_max_image p.coeff.support e6Height (e6Alg_support_nonempty hp0)
      have hν_dom := e6_max_isDom_of_weylInv hp hν hν_max
      have hν_nn : 0 ≤ e6Height ν := e6Height_nonneg_of_isDom hν_dom
      let lam : Fin 6 → ℕ := fun i => (ν i).toNat
      obtain ⟨g, hgS, hg_inv, hg_lead⟩ := hG lam; rw [← e6_eq_domWeight_of_isDom hν_dom] at hg_lead
      let p' : E6Alg := p - (p.coeff ν) • g
      have hp'_c (c : Fin 6 → ℤ) : p'.coeff c = p.coeff c - p.coeff ν * g.coeff c := by
        simp only [p', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hp'_inv (w : E6Weyl) : e6AlgAct w p' = p' := by simp only [p', map_sub, e6AlgAct_smul, hp w, hg_inv w]
      have hp'_sub : p'.coeff.support ⊆ p.coeff.support ∪ g.coeff.support := fun c hc => by
        by_contra hnot; simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_ne_iff] at hnot
        exact (Finsupp.mem_support_iff.mp hc) (by rw [hp'_c, hnot.1, hnot.2, mul_zero, sub_zero])
      have hν_not : ν ∉ p'.coeff.support := Finsupp.notMem_support_iff.mpr (by rw [hp'_c, hg_lead.1, mul_one, sub_self])
      have hle_M : e6Height ν ≤ (M : ℤ) := hle ν hν
      by_cases hltM : e6Height ν < (M : ℤ)
      · have hp'_mem := ih ((e6Height ν).toNat, p'.coeff.support.card) (Prod.Lex.left _ _ (show (e6Height ν).toNat < M by omega)) p' hp'_inv (fun c hc => by
          dsimp only; rcases Finset.mem_union.mp (hp'_sub hc) with h1 | h2
          · have := hν_max c h1; omega
          · rcases hg_lead.2 c (Finsupp.mem_support_iff.mp h2) with rfl | hlt <;> omega) (Finset.card_le_card (Finset.filter_subset _ _))
        rw [show p = p' + (p.coeff ν) • g by simp [p']]; exact S.add_mem hp'_mem (zsmul_mem hgS _)
      · have heqM : e6Height ν = (M : ℤ) := le_antisymm hle_M (not_lt.mp hltM)
        have hssub : (p'.coeff.support.filter fun c => e6Height c = (M : ℤ)) ⊂ (p.coeff.support.filter fun c => e6Height c = (M : ℤ)) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc => ?_, fun heq => hν_not (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨hν, heqM⟩)).1⟩
          obtain ⟨hc', hht⟩ := Finset.mem_filter.mp hc; have hne_ν : c ≠ ν := fun h => hν_not (h ▸ hc')
          have hg0 : g.coeff c = 0 := by by_contra hne; rcases hg_lead.2 c hne with he | hlt; exact hne_ν he; omega
          exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun hp0' => (Finsupp.mem_support_iff.mp hc') (by rw [hp'_c, hp0', hg0, mul_zero, sub_zero]), hht⟩
        have hp'_mem := ih (M, (p'.coeff.support.filter fun c => e6Height c = (M : ℤ)).card) (Prod.Lex.right _ (lt_of_lt_of_le (Finset.card_lt_card hssub) hcard)) p' hp'_inv (fun c hc => by
          dsimp only; rcases Finset.mem_union.mp (hp'_sub hc) with h1 | h2
          · exact hle c h1
          · rcases hg_lead.2 c (Finsupp.mem_support_iff.mp h2) with rfl | hlt <;> omega) le_rfl
        rw [show p = p' + (p.coeff ν) • g by simp [p']]; exact S.add_mem hp'_mem (zsmul_mem hgS _)
  by_cases hp0 : p = 0; · rw [hp0]; exact S.zero_mem
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image p.coeff.support e6Height (e6Alg_support_nonempty hp0)
  have hnn : 0 ≤ e6Height c₀ := e6Height_nonneg_of_isDom (e6_max_isDom_of_weylInv hinv hc₀ hmax)
  exact hmeasure ((e6Height c₀).toNat, p.coeff.support.card) p hinv (fun c hc => by have := hmax c hc; omega) (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Steinberg Polynomial Generation Theorem for `E₆`:**
`ℤ[P(E₆)]^{W(E₆)} = ℤ[χ_{ϖ₁}, χ_{ϖ₂}, χ_{ϖ₃}, χ_{ϖ₄}, χ_{ϖ₅}, χ_{ϖ₆}]` (`27, 78, 351, 2925, 351̄, 27̄`). -/
theorem e6_weylInv_mem_fund_subring {p : E6Alg} (hinv : ∀ w : E6Weyl, e6AlgAct w p = p) :
    p ∈ Subring.closure (Set.range e6FundCharPoly) := by
  let R := Subring.closure (Set.range e6FundCharPoly)
  refine e6_weylInv_decomp_gen (S := R.toAddSubgroup) (fun lam => ⟨e6FundMonomial lam, ?_, ?_, ?_⟩) hinv
  · change e6FundMonomial lam ∈ R; exact prod_mem fun i _ => pow_mem (Subring.subset_closure (show e6FundCharPoly i ∈ Set.range e6FundCharPoly from ⟨i, rfl⟩)) (lam i)
  · intro w; rw [e6FundMonomial, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, e6FundCharPoly, e6AlgAct_weylCharPoly]
  · have hlead (i : Fin 6) : e6HasLeading (e6FundCharPoly i ^ lam i) ((lam i : ℤ) • e6FundWeight i) := by
      have h0 : e6DomWeight (Pi.single i 1) = e6FundWeight i := by ext j; by_cases h : j = i <;> simp [e6DomWeight, e6FundWeight, h]
      simpa [e6FundCharPoly, h0] using e6HasLeading_pow (e6WeylCharPoly_hasLeading (Pi.single i 1)) (lam i)
    rw [e6FundMonomial, e6DomWeight_eq_sum, Fin.prod_univ_six, Fin.sum_univ_six]
    exact e6HasLeading_mul (e6HasLeading_mul (e6HasLeading_mul (e6HasLeading_mul (e6HasLeading_mul (hlead 0) (hlead 1)) (hlead 2)) (hlead 3)) (hlead 4)) (hlead 5)

theorem e6_weylInv_mem_char_span {p : E6Alg} (hinv : ∀ w : E6Weyl, e6AlgAct w p = p) :
    p ∈ AddSubgroup.closure (Set.range e6WeylCharPoly) :=
  e6_weylInv_decomp_gen (S := AddSubgroup.closure (Set.range e6WeylCharPoly))
    (fun lam => ⟨e6WeylCharPoly lam, AddSubgroup.subset_closure ⟨lam, rfl⟩, fun w => e6AlgAct_weylCharPoly w lam, e6WeylCharPoly_hasLeading lam⟩) hinv

/-- The `ℂ`-linear span of `{e6WeylChar lam | lam : Fin 6 → ℕ}` is a unital `*`-subalgebra of `(Fin 6 → ℝ) → ℂ`,
closed under `1`, pointwise multiplication, and complex conjugation `star`. -/
theorem e6WeylChar_span_starSubalgebra_props :
    ((fun _ : Fin 6 → ℝ => (1 : ℂ)) ∈ Submodule.span ℂ (Set.range e6WeylChar)) ∧
    (∀ lam mu : Fin 6 → ℕ, (fun θ : Fin 6 → ℝ => e6WeylChar lam θ * e6WeylChar mu θ) ∈ Submodule.span ℂ (Set.range e6WeylChar)) ∧
    (∀ lam : Fin 6 → ℕ, (fun θ : Fin 6 → ℝ => star (e6WeylChar lam θ)) ∈ Submodule.span ℂ (Set.range e6WeylChar)) := by
  have heval_span : ∀ q ∈ AddSubgroup.closure (Set.range e6WeylCharPoly),
      (fun θ : Fin 6 → ℝ => e6AlgEval θ q) ∈ Submodule.span ℂ (Set.range e6WeylChar) := fun q hq =>
    AddSubgroup.closure_induction (p := fun q _ => (fun θ => e6AlgEval θ q) ∈ Submodule.span ℂ (Set.range e6WeylChar))
      (by rintro _ ⟨ν, rfl⟩; exact Submodule.subset_span ⟨ν, rfl⟩)
      (by simp only [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by simp only [map_add]; exact Submodule.add_mem _ ha hb)
      (fun a _ ha => by simp only [map_neg]; exact Submodule.neg_mem _ ha) hq
  refine ⟨?_, fun lam mu => ?_, fun lam => ?_⟩
  · rw [show (fun _ : Fin 6 → ℝ => (1 : ℂ)) = e6WeylChar ![0, 0, 0, 0, 0, 0] from funext fun θ => (e6WeylChar_triv θ).symm]
    exact Submodule.subset_span ⟨![0, 0, 0, 0, 0, 0], rfl⟩
  · have hinv (w : E6Weyl) : e6AlgAct w (e6WeylCharPoly lam * e6WeylCharPoly mu) = e6WeylCharPoly lam * e6WeylCharPoly mu := by
      rw [map_mul, e6AlgAct_weylCharPoly, e6AlgAct_weylCharPoly]
    have heq : (fun θ : Fin 6 → ℝ => e6WeylChar lam θ * e6WeylChar mu θ) = fun θ => e6AlgEval θ (e6WeylCharPoly lam * e6WeylCharPoly mu) :=
      funext fun θ => by rw [map_mul]; rfl
    rw [heq]; exact heval_span _ (e6_weylInv_mem_char_span hinv)
  · rw [show (fun θ : Fin 6 → ℝ => star (e6WeylChar lam θ)) = e6WeylChar (e6ConjWt lam) from funext fun θ => ((e6WeylChar_props lam).2.2.2.1 θ).symm]
    exact Submodule.subset_span ⟨e6ConjWt lam, rfl⟩

end
end EverythingIsALie.CompactLie.E6Chars
