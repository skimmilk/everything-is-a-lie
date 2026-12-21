/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.WeylDenom

/-!
# All-Weight `E₈` Weyl Character Ring, 8D Torus Orthonormality, Weyl Dimension Formula, and Steinberg Ring

Builds on `CompactE8WeylDenom` to establish:
1. Well-founded construction of all dominant-weight `E₈` Weyl characters `e8WeylCharPoly λ` in
   `ℤ[P(E₈)]` and `e8WeylChar λ : (Fin 8 → ℝ) → ℂ` (continuous, `2π`-periodic, strictly real-valued
   via `-1 ∈ W(E₈)`, `W(E₈)`-invariant) satisfying `e8WeylChar λ θ * e8WeylDenom θ = e8WeylAlt (e8Rho + e8DomWeight λ) θ`.
2. **Universal all-weight 8D torus Weyl orthonormality** (`e8_all_dominant_torus_orthogonality`):
   `(1 / (696729600 * (2π)^8)) * ∫_{T⁸} star(χ_λ) χ_μ |Δ_{E₈}|² = δ_{λ, μ}`.
3. **All-weight Weyl dimension formula** `e8WeylChar λ 0 = ∏_{α ∈ Φ⁺} ⟨α, λ + ρ⟩ / ⟨α, ρ⟩`,
   exact dimensions (`1, 248, 3875, 27000, 30380, 147250`), exact adjoint match
   `e8WeylChar e8AdjFundWt θ = e8Char248 θ`, and exact tensor identity
   `χ_{248}² = 1 + χ_{248} + χ_{3875} + χ_{27000} + χ_{30380}`.
4. **Steinberg polynomial generation** (`ℤ[P(E₈)]^{W(E₈)} = ℤ[χ_{ϖ₀}, …, χ_{ϖ₇}]`) and real
   subalgebra closure of the character span on `T⁸`.
-/

namespace EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E7
open EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Group
noncomputable section

/-! ### 1. All-Dominant-Weight `E₈` Weyl Characters, Reality, and 8D Torus Orthonormality -/

def e8Orbit (c : Fin 8 → ℤ) : Finset (Fin 8 → ℤ) := e8WeylSet.image (fun w : E8Weyl => w • c)
def e8OrbitSum (c : Fin 8 → ℤ) : E8Alg := ∑ μ ∈ e8Orbit c, AddMonoidAlgebra.single μ 1

private lemma e8Alg_eq_sum_single (p : E8Alg) : p = ∑ c ∈ p.coeff.support, AddMonoidAlgebra.single c (p.coeff c) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply]
  by_cases hx : x ∈ p.coeff.support
  · rw [Finset.sum_eq_single x (fun b _ hb => Finsupp.single_eq_of_ne (Ne.symm hb)) (fun h => (h hx).elim), Finsupp.single_eq_same]
  · rw [Finset.sum_eq_zero fun b hb => Finsupp.single_eq_of_ne (fun h : x = b => hx (h ▸ hb)), Finsupp.notMem_support_iff.mp hx]

private lemma e8Alg_mul_coeff (p q : E8Alg) (z : Fin 8 → ℤ) :
    (p * q).coeff z = ∑ x ∈ p.coeff.support, ∑ y ∈ q.coeff.support, if x + y = z then p.coeff x * q.coeff y else 0 := by
  rw [AddMonoidAlgebra.coeff_mul]; rfl

private lemma e8Alg_support_nonempty {p : E8Alg} (hp : p ≠ 0) : p.coeff.support.Nonempty := by
  by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
  exact hp (AddMonoidAlgebra.ext (Finsupp.ext fun c => Finsupp.notMem_support_iff.mp (by rw [h]; exact Finset.notMem_empty c)))

lemma e8AlgAct_orbitSum (w : E8Weyl) (c : Fin 8 → ℤ) : e8AlgAct w (e8OrbitSum c) = e8OrbitSum c := by
  rw [e8OrbitSum, map_sum]; simp_rw [e8AlgAct_single]
  refine Finset.sum_bij (fun μ _ => w • μ)
    (fun μ hμ => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ
      rw [← mul_smul]; exact Finset.mem_image.mpr ⟨w * u, mem_e8WeylSet _, rfl⟩)
    (fun _ _ _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h)
    (fun ν hν => ⟨w⁻¹ • ν, by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hν
      rw [← mul_smul]; exact Finset.mem_image.mpr ⟨w⁻¹ * u, mem_e8WeylSet _, rfl⟩, smul_inv_smul w ν⟩)
    (fun _ _ => rfl)

private lemma e8AlgDenom_mul_orbitSum (c : Fin 8 → ℤ) :
    e8AlgDenom * e8OrbitSum c = ∑ μ ∈ e8Orbit c, e8AlgAlt (e8Rho + μ) := by
  rw [e8AlgDenom, e8AlgAlt, Finset.sum_mul]
  have hstep (w : E8Weyl) : (e8WeylSign w : ℤ) • AddMonoidAlgebra.single (w • e8Rho) (1 : ℤ) * e8OrbitSum c =
      ∑ μ ∈ e8Orbit c, (e8WeylSign w : ℤ) • AddMonoidAlgebra.single (w • (e8Rho + μ)) 1 := by
    have hbij : e8OrbitSum c = ∑ μ ∈ e8Orbit c, AddMonoidAlgebra.single (w • μ) 1 := by
      have h1 := (e8AlgAct_orbitSum w c).symm; conv_rhs at h1 => rw [e8OrbitSum, map_sum]
      simpa [e8AlgAct_single] using h1
    rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul,
      show w • (e8Rho + μ) = w • e8Rho + w • μ from Matrix.mulVec_add w.val e8Rho μ]
  simp_rw [hstep]; rw [Finset.sum_comm]; rfl

private lemma e8_shifted_norm_lt {lam : Fin 8 → ℕ} {μ : Fin 8 → ℤ}
    (hμ : μ ∈ (e8Orbit (e8DomWeight lam)).erase (e8DomWeight lam)) (w : E8Weyl) (ν : Fin 8 → ℕ)
    (hw : w • (e8Rho + μ) = e8Rho + e8DomWeight ν) :
    (e8NormSq (e8Rho + e8DomWeight ν)).toNat < (e8NormSq (e8Rho + e8DomWeight lam)).toNat := by
  obtain ⟨hμ_ne, hμ_orb⟩ := Finset.mem_erase.mp hμ; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hμ_orb
  have hdom : e8IsDom (e8DomWeight lam) := fun i => Int.natCast_nonneg (lam i)
  have hht : e8Height (u • e8DomWeight lam) < e8Height (e8DomWeight lam) := (e8_dom_strict_max_height hdom u).resolve_left hμ_ne
  have hsq : e8NormSq (e8Rho + e8DomWeight ν) = e8NormSq (e8Rho + u • e8DomWeight lam) := by rw [← hw, e8NormSq_smul]
  have hnn := e8NormSq_nonneg (e8Rho + e8DomWeight ν)
  rw [hsq, e8NormSq_rho_add, e8NormSq_smul] at hnn
  rw [hsq, e8NormSq_rho_add, e8NormSq_rho_add, e8NormSq_smul]; omega

open Classical in
/-- **Well-founded algebraic construction of ALL dominant-weight `E₈` Weyl characters in `ℤ[P(E₈)]`.** -/
def e8WeylCharPoly : (Fin 8 → ℕ) → E8Alg :=
  WellFounded.fix (InvImage.wf (fun lam : Fin 8 → ℕ => (e8NormSq (e8Rho + e8DomWeight lam)).toNat) Nat.lt_wfRel.wf) fun lam rec =>
    e8OrbitSum (e8DomWeight lam) -
      ((e8Orbit (e8DomWeight lam)).erase (e8DomWeight lam)).attach.sum fun ⟨μ, hμ⟩ =>
        if h : ∃ (w : E8Weyl) (ν : Fin 8 → ℕ), w • (e8Rho + μ) = e8Rho + e8DomWeight ν then
          (e8WeylSign h.choose : ℤ) • rec h.choose_spec.choose (e8_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec)
        else 0

open Classical in
private lemma e8WeylCharPoly_eq (lam : Fin 8 → ℕ) :
    e8WeylCharPoly lam = e8OrbitSum (e8DomWeight lam) -
      ((e8Orbit (e8DomWeight lam)).erase (e8DomWeight lam)).attach.sum fun ⟨μ, _⟩ =>
        if h : ∃ (w : E8Weyl) (ν : Fin 8 → ℕ), w • (e8Rho + μ) = e8Rho + e8DomWeight ν then
          (e8WeylSign h.choose : ℤ) • e8WeylCharPoly h.choose_spec.choose
        else 0 :=
  WellFounded.fix_eq _ _ lam

open Classical in
theorem e8AlgAct_weylCharPoly (w : E8Weyl) (lam : Fin 8 → ℕ) :
    e8AlgAct w (e8WeylCharPoly lam) = e8WeylCharPoly lam := by
  refine WellFounded.induction (C := fun lam : Fin 8 → ℕ => e8AlgAct w (e8WeylCharPoly lam) = e8WeylCharPoly lam)
    (InvImage.wf (fun lam : Fin 8 → ℕ => (e8NormSq (e8Rho + e8DomWeight lam)).toNat) Nat.lt_wfRel.wf) lam fun lam ih => ?_
  rw [e8WeylCharPoly_eq, map_sub, e8AlgAct_orbitSum, map_sum]
  apply congrArg (e8OrbitSum (e8DomWeight lam) - ·)
  refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ => ?_
  dsimp only; split_ifs with h
  · rw [e8AlgAct_smul, ih h.choose_spec.choose (e8_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec)]
  · exact map_zero _

theorem e8AlgDenom_mul_weylCharPoly (lam : Fin 8 → ℕ) :
    e8AlgDenom * e8WeylCharPoly lam = e8AlgAlt (e8Rho + e8DomWeight lam) := by
  classical
  refine WellFounded.induction (C := fun lam : Fin 8 → ℕ => e8AlgDenom * e8WeylCharPoly lam = e8AlgAlt (e8Rho + e8DomWeight lam))
    (InvImage.wf (fun lam : Fin 8 → ℕ => (e8NormSq (e8Rho + e8DomWeight lam)).toNat) Nat.lt_wfRel.wf) lam fun lam ih => ?_
  rw [e8WeylCharPoly_eq, mul_sub, e8AlgDenom_mul_orbitSum]
  have hmem : e8DomWeight lam ∈ e8Orbit (e8DomWeight lam) :=
    Finset.mem_image.mpr ⟨1, mem_e8WeylSet 1, one_smul _ _⟩
  rw [← Finset.add_sum_erase _ _ hmem, Finset.mul_sum]
  have htail : ∑ μ ∈ (e8Orbit (e8DomWeight lam)).erase (e8DomWeight lam), e8AlgAlt (e8Rho + μ) =
      ∑ x ∈ ((e8Orbit (e8DomWeight lam)).erase (e8DomWeight lam)).attach,
        e8AlgDenom * (if h : ∃ (w : E8Weyl) (ν : Fin 8 → ℕ), w • (e8Rho + x.1) = e8Rho + e8DomWeight ν then
          (e8WeylSign h.choose : ℤ) • e8WeylCharPoly h.choose_spec.choose else 0) := by
    rw [← Finset.sum_attach ((e8Orbit (e8DomWeight lam)).erase (e8DomWeight lam)) (fun μ => e8AlgAlt (e8Rho + μ))]
    refine Finset.sum_congr rfl fun ⟨μ, hμ⟩ _ => ?_
    split_ifs with h
    · rw [mul_smul_comm, ih h.choose_spec.choose (e8_shifted_norm_lt hμ h.choose h.choose_spec.choose h.choose_spec.choose_spec),
        ← h.choose_spec.choose_spec, e8AlgAlt_smul, smul_smul, e8_sign_sq, one_smul]
    · rw [mul_zero]; obtain ⟨w, hw_dom⟩ := e8_exists_dom_in_orbit (e8Rho + μ)
      have hnotst : ¬ e8CompactWeylData.IsStrictDom (w • (e8Rho + μ)) := fun hst => by
        obtain ⟨ν, hν⟩ := (e8_strictDom_iff_exists_domWeight _).mp hst; exact h ⟨w, ν, hν⟩
      obtain ⟨i, hi⟩ : ∃ i : Fin 8, (w • (e8Rho + μ)) i = 0 := by
        by_contra hall; push Not at hall
        exact hnotst fun i => by simpa [e8CompactWeylData, e8SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have h0 : e8AlgAlt (w • (e8Rho + μ)) = 0 :=
        e8AlgAlt_eq_zero_of_odd_fix (w := e8Refl i) (by rw [e8Refl_mulVec, hi, zero_smul, sub_zero]) (e8Refl_sign i)
      rw [e8AlgAlt_smul] at h0; have h1 := congrArg ((e8WeylSign w : ℤ) • ·) h0
      rw [smul_smul, e8_sign_sq, one_smul, smul_zero] at h1; exact h1
  rw [htail, add_sub_cancel_right]

/-- **All-dominant-weight `E₈` Weyl character** `e8WeylChar λ : (Fin 8 → ℝ) → ℂ`. -/
def e8WeylChar (lam : Fin 8 → ℕ) (θ : Fin 8 → ℝ) : ℂ := e8AlgEval θ (e8WeylCharPoly lam)

lemma e8AlgEval_eq_sum (p : E8Alg) (θ : Fin 8 → ℝ) : e8AlgEval θ p = ∑ c ∈ p.coeff.support, (p.coeff c : ℂ) * torusChar 8 c θ := by
  conv_lhs => rw [e8Alg_eq_sum_single p]; rw [map_sum]
  exact Finset.sum_congr rfl fun c _ => e8AlgEval_single θ c (p.coeff c)
lemma continuous_e8AlgEval (p : E8Alg) : Continuous (fun θ : Fin 8 → ℝ => e8AlgEval θ p) := by
  simp_rw [e8AlgEval_eq_sum]; exact continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_torusChar 8 c)

lemma torusChar_e8WeylAngleAct (w : E8Weyl) (c : Fin 8 → ℤ) (θ : Fin 8 → ℝ) :
    torusChar 8 c (e8WeylAngleAct w θ) = torusChar 8 (w⁻¹ • c) θ := by
  have htc (m : Fin 8 → ℤ) (φ : Fin 8 → ℝ) : torusChar 8 m φ = Complex.exp ((((∑ i : Fin 8, (m i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_eight, Fin.sum_univ_eight, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [htc, htc]; congr 2; congr 1
  change (fun i => (c i : ℝ)) ⬝ᵥ ((w⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ θ) = (fun i => ((w⁻¹.val *ᵥ c) i : ℝ)) ⬝ᵥ θ
  rw [Matrix.dotProduct_mulVec]; congr 1; funext i
  change ∑ j, (c j : ℝ) * (w⁻¹.val i j : ℝ) = ((∑ j, w⁻¹.val i j * c j : ℤ) : ℝ)
  simp only [Int.cast_sum, Int.cast_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma e8AlgEval_act (w : E8Weyl) (p : E8Alg) (θ : Fin 8 → ℝ) :
    e8AlgEval (e8WeylAngleAct w θ) p = e8AlgEval θ (e8AlgAct w⁻¹ p) := by
  have h1 : e8AlgEval θ (e8AlgAct w⁻¹ p) = ∑ c ∈ p.coeff.support, (p.coeff c : ℂ) * torusChar 8 (w⁻¹ • c) θ := by
    conv_lhs => rw [e8Alg_eq_sum_single p, map_sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [e8AlgAct_single, e8AlgEval_single]
  rw [e8AlgEval_eq_sum, h1]; exact Finset.sum_congr rfl fun c _ => by rw [torusChar_e8WeylAngleAct]

theorem e8WeylChar_props (lam : Fin 8 → ℕ) :
    Continuous (e8WeylChar lam) ∧
    (∀ (k : Fin 8 → ℤ) (θ : Fin 8 → ℝ), e8WeylChar lam (fun i => θ i + 2 * Real.pi * k i) = e8WeylChar lam θ) ∧
    (∀ θ : Fin 8 → ℝ, star (e8WeylChar lam θ) = e8WeylChar lam θ) ∧
    (∀ (w : E8Weyl) (θ : Fin 8 → ℝ), e8WeylChar lam (e8WeylAngleAct w θ) = e8WeylChar lam θ) ∧
    (∀ θ : Fin 8 → ℝ, e8WeylChar lam θ * e8WeylDenom θ = e8WeylAlt (e8Rho + e8DomWeight lam) θ) := by
  have hper (c k : Fin 8 → ℤ) (θ : Fin 8 → ℝ) : torusChar 8 c (fun i => θ i + 2 * Real.pi * k i) = torusChar 8 c θ := by
    unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (c i : ℂ) * (((θ i + 2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) * Complex.I =
        (c i : ℂ) * (θ i : ℂ) * Complex.I + ((c i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
  refine ⟨continuous_e8AlgEval _, fun k θ => by simp only [e8WeylChar, e8AlgEval_eq_sum, hper], fun θ => ?_,
    fun w θ => by rw [e8WeylChar, e8AlgEval_act, e8AlgAct_weylCharPoly]; rfl,
    fun θ => by
      rw [mul_comm, e8WeylChar, show e8WeylDenom θ = e8AlgEval θ e8AlgDenom from (e8AlgEval_algAlt e8Rho θ).symm,
        ← map_mul, e8AlgDenom_mul_weylCharPoly, e8AlgEval_algAlt]⟩
  have hneg : e8AlgEval θ (e8AlgAct e8NegOne (e8WeylCharPoly lam)) = star (e8WeylChar lam θ) := by
    conv_lhs => rw [e8Alg_eq_sum_single (e8WeylCharPoly lam), map_sum, map_sum]
    rw [e8WeylChar, e8AlgEval_eq_sum, star_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [e8AlgAct_single, e8NegOne_smul, e8AlgEval_single, star_mul', star_intCast, star_torusChar, mul_comm]
  rw [← hneg, e8AlgAct_weylCharPoly]; rfl

/-- Real-valuedness of every `E₈` character (consequence of `-1 ∈ W(E₈)`). -/
def e8RealChar (lam : Fin 8 → ℕ) (θ : Fin 8 → ℝ) : ℝ := (e8WeylChar lam θ).re

theorem e8WeylChar_im_eq_zero (lam : Fin 8 → ℕ) (θ : Fin 8 → ℝ) : (e8WeylChar lam θ).im = 0 := by
  have hst := (e8WeylChar_props lam).2.2.1 θ
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

theorem e8RealChar_eq_complex (lam : Fin 8 → ℕ) (θ : Fin 8 → ℝ) : (e8RealChar lam θ : ℂ) = e8WeylChar lam θ :=
  Complex.ext rfl (by simp [e8WeylChar_im_eq_zero])

/-- **Universal All-Dominant-Weight 8D Torus Weyl Character Orthonormality (`|W(E₈)| = 696,729,600`)**
for ALL `lam, mu : Fin 8 → ℕ`. -/
theorem e8_all_dominant_torus_orthogonality (lam mu : Fin 8 → ℕ) :
    ((1 : ℂ) / ((696729600 : ℂ) * (2 * Real.pi : ℂ) ^ 8)) *
      torusIntegral 8 (fun θ => star (e8WeylChar lam θ) * e8WeylChar mu θ * ((‖e8WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      if lam = mu then 1 else 0 := by
  have h := compact_weylInner_orthogonality e8CompactWeylData (e8_rho_add_domWeight_strictDom mu) (e8_rho_add_domWeight_strictDom lam)
    (fun θ => by rw [mul_comm]; exact (e8WeylChar_props mu).2.2.2.2 θ)
    (fun θ => by rw [mul_comm]; exact (e8WeylChar_props lam).2.2.2.2 θ)
  rw [weylInner, show Fintype.card e8CompactWeylData.W = 696729600 from card_e8Weyl] at h
  have hiff : e8Rho + e8DomWeight mu = e8Rho + e8DomWeight lam ↔ lam = mu :=
    ⟨fun heq => (e8DomWeight_injective (add_left_cancel heq)).symm, fun heq => by rw [heq]⟩
  rw [show ((696729600 : ℕ) : ℂ) = (696729600 : ℂ) by norm_num] at h
  rw [show (fun θ => star (e8WeylChar lam θ) * e8WeylChar mu θ * ((‖e8WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      (fun θ => e8WeylChar mu θ * star (e8WeylChar lam θ) * ((‖e8WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) from
        funext fun θ => by rw [mul_comm (star (e8WeylChar lam θ))]]
  rw [h, if_congr hiff rfl rfl]

/-! ### 2. All-Weight Weyl Dimension Formula, Exact Adjoint Match, and `248 ⊗ 248` Identity -/

/-- **All-Weight `E₈` Weyl Dimension Formula:** `χ_λ(0) = ∏_{α ∈ Φ⁺} ⟨α, λ + ρ⟩ / ⟨α, ρ⟩` for EVERY `λ : Fin 8 → ℕ`. -/
theorem e8WeylChar_zero_mul_denom_prod (lam : Fin 8 → ℕ) :
    e8WeylChar lam 0 * (∏ α ∈ e8PosRoots, (e8Height α : ℂ)) =
      ∏ α ∈ e8PosRoots, ((e8Inner α (e8Rho + e8DomWeight lam) : ℤ) : ℂ) := by
  let s := e8Rho + e8DomWeight lam
  let vR : Fin 8 → ℝ := fun i => ((e8Gram *ᵥ e8Rho) i : ℝ)
  let vS : Fin 8 → ℝ := fun i => ((e8Gram *ᵥ s) i : ℝ)
  have hdotG (a b : Fin 8 → ℤ) : ∑ i : Fin 8, (a i : ℝ) * ((e8Gram *ᵥ b) i : ℝ) = ((e8Inner a b : ℤ) : ℝ) := by
    exact_mod_cast (rfl : a ⬝ᵥ (e8Gram *ᵥ b) = e8Inner a b)
  have hsym (t : ℝ) : e8WeylAlt s (t • vR) = e8WeylDenom (t • vS) := by
    rw [e8WeylAlt, e8WeylDenom, weylAlt, weylAlt]
    refine e8Fintype_sum_equiv_of (Equiv.inv E8Weyl) _ _ fun w => ?_
    have hinv : (e8WeylSign w⁻¹ : ℤ) = (e8WeylSign w : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (e8WeylSign w) with h | h <;> simp [h]
    have htc (m : Fin 8 → ℤ) (φ : Fin 8 → ℝ) : torusChar 8 m φ = Complex.exp ((((∑ i : Fin 8, (m i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
      simp only [torusChar, Fin.prod_univ_eight, Fin.sum_univ_eight, ← Complex.exp_add]; congr 1; push_cast; ring
    change ((e8WeylSign w : ℤ) : ℂ) * torusChar 8 (w • s) (t • vR) = ((e8WeylSign w⁻¹ : ℤ) : ℂ) * torusChar 8 (w⁻¹ • e8Rho) (t • vS)
    rw [hinv, htc, htc]; congr 3; congr 1
    have h1 : ∑ i : Fin 8, ((w • s) i : ℝ) * (t * vR i) = t * ((e8Inner (w • s) e8Rho : ℤ) : ℝ) := by
      simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have h2 : ∑ i : Fin 8, ((w⁻¹ • e8Rho) i : ℝ) * (t * vS i) = t * ((e8Inner (w⁻¹ • e8Rho) s : ℤ) : ℝ) := by
      simp_rw [← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have h3 : e8Inner (w • s) e8Rho = e8Inner (w⁻¹ • e8Rho) s := by
      have h' := e8Inner_smul w s (w⁻¹ • e8Rho); rw [smul_inv_smul] at h'; rw [h', e8Inner_comm]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [h1, h2, h3]
  have hlim_sin (c : ℝ) : Filter.Tendsto (fun t : ℝ => (Real.sin (c * t) / t : ℂ)) (nhdsWithin 0 {0}ᶜ) (nhds (c : ℂ)) := by
    have hd : HasDerivAt (fun t : ℝ => Real.sin (c * t)) c 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).sin
    have ht : Filter.Tendsto (fun t : ℝ => Real.sin (c * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds c) := by
      simpa [zero_add, div_eq_inv_mul] using hd.tendsto_slope_zero
    simpa [Function.comp_def, Complex.ofReal_div] using (Complex.continuous_ofReal.tendsto c).comp ht
  have hprod_lim (a : Fin 8 → ℤ) : Filter.Tendsto (fun t : ℝ => ∏ α ∈ e8PosRoots, ((Real.sin ((((e8Inner α a : ℤ) : ℝ) / 2) * t) / t : ℂ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (∏ α ∈ e8PosRoots, (((e8Inner α a : ℤ) : ℂ) / 2))) :=
    tendsto_finsetProd e8PosRoots fun α _ => by simpa [Complex.ofReal_div] using hlim_sin (((e8Inner α a : ℤ) : ℝ) / 2)
  have hc0 : Filter.Tendsto (fun t : ℝ => e8WeylChar lam (t • vR)) (nhdsWithin 0 {0}ᶜ) (nhds (e8WeylChar lam 0)) := by
    have hcont : Continuous (fun t : ℝ => e8WeylChar lam (t • vR)) := (e8WeylChar_props lam).1.comp (continuous_id.smul continuous_const)
    simpa only [zero_smul] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hL := hc0.mul (hprod_lim e8Rho)
  have h2ne : ((2 : ℂ) ^ 120) ≠ 0 := pow_ne_zero 120 two_ne_zero
  have heq_fn : Set.EqOn (fun t : ℝ => e8WeylChar lam (t • vR) * ∏ α ∈ e8PosRoots, ((Real.sin ((((e8Inner α e8Rho : ℤ) : ℝ) / 2) * t) / t : ℂ)))
      (fun t : ℝ => ∏ α ∈ e8PosRoots, ((Real.sin ((((e8Inner α s : ℤ) : ℝ) / 2) * t) / t : ℂ))) ({0}ᶜ) := by
    intro t _
    have hmul := (e8WeylChar_props lam).2.2.2.2 (t • vR); rw [hsym t, e8_weylDenom_eq_trig, e8_weylDenom_eq_trig] at hmul
    have harg (b α : Fin 8 → ℤ) : (∑ i : Fin 8, (α i : ℝ) * ((t • fun k => ((e8Gram *ᵥ b) k : ℝ)) i)) / 2 = (((e8Inner α b : ℤ) : ℝ) / 2) * t := by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]; ring
    dsimp only [vR, vS] at hmul; simp_rw [harg] at hmul
    have hdiv (b : Fin 8 → ℤ) : (∏ α ∈ e8PosRoots, (Real.sin ((((e8Inner α b : ℤ) : ℝ) / 2) * t) : ℂ)) / (t : ℂ) ^ 120 =
        ∏ α ∈ e8PosRoots, ((Real.sin ((((e8Inner α b : ℤ) : ℝ) / 2) * t) / t : ℂ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, card_e8PosRoots]
    have h2 : e8WeylChar lam (t • vR) * (∏ α ∈ e8PosRoots, (Real.sin ((((e8Inner α e8Rho : ℤ) : ℝ) / 2) * t) : ℂ)) =
        ∏ α ∈ e8PosRoots, (Real.sin ((((e8Inner α s : ℤ) : ℝ) / 2) * t) : ℂ) := by
      refine mul_left_cancel₀ h2ne ?_
      rw [← mul_assoc, mul_comm ((2 : ℂ) ^ 120), mul_assoc]; exact hmul
    dsimp only; rw [← hdiv e8Rho, ← hdiv s, ← mul_div_assoc, h2]
  have huniq := tendsto_nhds_unique (hL.congr' (Filter.eventually_of_mem self_mem_nhdsWithin heq_fn)) (hprod_lim s)
  simp_rw [Finset.prod_div_distrib, Finset.prod_const, card_e8PosRoots] at huniq
  have hres := congrArg (· * (2 : ℂ) ^ 120) huniq
  simp only [mul_div_assoc', div_mul_cancel₀ _ h2ne] at hres; exact hres

/-- Fast split-product helper for exact `E₈` Weyl dimensions (avoiding monolithic 120-element reduction). -/
def e8SplitPosProd (s : Fin 8 → ℤ) : ℤ :=
  e8Inner e8Omega7 s *
  (e7Weights56List.map fun μ => e8Inner (e8FromE7Q μ 1) s).prod *
  ((e6PosRootsList.map fun a => e8Inner (e8FromE7Q (e7FromE6Q a 0) 0) s).prod *
   (e6Weights27List.map fun x => e8Inner (e8FromE7Q (e7FromE6Q x 2) 0) s).prod)

lemma e8_prod_posRoots_eq_split (s : Fin 8 → ℤ) :
    (∏ α ∈ e8PosRoots, e8Inner α s) = e8SplitPosProd s := by
  rw [e8PosRoots, List.prod_toFinset _ e8PosRootsList_nodup]
  simp only [e8PosRootsList, e8RootsP1List, e7PosRootsList, e7RootsP2List, e8SplitPosProd,
    List.map_append, List.prod_append, List.map_map, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; rfl

theorem e8WeylChar_zero_eq_of_split (lam : Fin 8 → ℕ) (d : ℕ)
    (hd : e8SplitPosProd (e8Rho + e8DomWeight lam) = (d : ℤ) * e8SplitPosProd e8Rho) :
    e8WeylChar lam 0 = (d : ℂ) := by
  have h := e8WeylChar_zero_mul_denom_prod lam
  have hpos : (∏ α ∈ e8PosRoots, (e8Height α : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α hα => Int.cast_ne_zero.mpr (ne_of_gt (e8_posRoots_height_pos α hα))
  have hfin : ∏ α ∈ e8PosRoots, e8Inner α (e8Rho + e8DomWeight lam) = (d : ℤ) * ∏ α ∈ e8PosRoots, e8Height α := by
    rw [e8_prod_posRoots_eq_split, show (∏ α ∈ e8PosRoots, e8Height α) = e8SplitPosProd e8Rho from e8_prod_posRoots_eq_split e8Rho]
    exact hd
  have hnum : (∏ α ∈ e8PosRoots, ((e8Inner α (e8Rho + e8DomWeight lam) : ℤ) : ℂ)) = (d : ℂ) * ∏ α ∈ e8PosRoots, (e8Height α : ℂ) := by
    exact_mod_cast hfin
  rw [hnum] at h; exact mul_right_cancel₀ hpos h

theorem e8WeylChar_triv (θ : Fin 8 → ℝ) : e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 0] θ = 1 :=
  eq_of_e8WeylDenom_mul_eq (e8WeylChar_props _).1 continuous_const (fun x => by
    rw [mul_comm, (e8WeylChar_props _).2.2.2.2, show e8Rho + e8DomWeight ![0, 0, 0, 0, 0, 0, 0, 0] = e8Rho by decide, mul_one]; rfl) θ

theorem e8WeylChar_adj_eq_e8Char248 (θ : Fin 8 → ℝ) : e8WeylChar e8AdjFundWt θ = e8Char248 θ :=
  eq_of_e8WeylDenom_mul_eq (f := e8WeylChar e8AdjFundWt) (g := e8Char248) (e8WeylChar_props _).1
    (continuous_const.add (continuous_finsetSum _ fun c _ => continuous_torusChar 8 c)) (fun x => by
    rw [mul_comm, (e8WeylChar_props _).2.2.2.2, show e8Rho + e8DomWeight e8AdjFundWt = e8Shift248 by decide,
      (e8_weylAlt_identities x).2.1]; rfl) θ

/-- Exact `E₈` tensor-square identity `χ_{248}² = 1 + χ_{248} + χ_{3875} + χ_{27000} + χ_{30380}`
and exact Weyl dimensions (`1, 248, 3875, 27000, 30380, 147250`). -/
theorem e8_char248_sq_and_dims (θ : Fin 8 → ℝ) :
    (e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 0] 0 = 1 ∧
      e8WeylChar e8AdjFundWt 0 = 248 ∧
      e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] 0 = 3875 ∧
      e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] 0 = 27000 ∧
      e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] 0 = 30380 ∧
      e8WeylChar ![0, 1, 0, 0, 0, 0, 0, 0] 0 = 147250) ∧
    (e8Char248 θ ^ 2 = 1 + e8Char248 θ + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ +
      e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ) := by
  have hC248 : Continuous e8Char248 := continuous_const.add (continuous_finsetSum _ fun c _ => continuous_torusChar 8 c)
  have hsq : e8Char248 θ ^ 2 = 1 + e8Char248 θ + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ +
      e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ :=
    eq_of_e8WeylDenom_mul_eq (f := fun x => e8Char248 x ^ 2)
      (g := fun x => 1 + e8Char248 x + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] x +
        e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] x + e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] x) (hC248.pow 2)
      ((((continuous_const.add hC248).add (e8WeylChar_props _).1).add (e8WeylChar_props _).1).add (e8WeylChar_props _).1)
      (fun x => by
        rw [sq, (e8_weylAlt_identities x).2.2, mul_add, mul_add, mul_add, mul_add, mul_one,
          (e8_weylAlt_identities x).2.1,
          mul_comm (e8WeylDenom x) (e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] x), (e8WeylChar_props _).2.2.2.2,
          show e8Rho + e8DomWeight ![1, 0, 0, 0, 0, 0, 0, 0] = e8Shift3875 by decide,
          mul_comm (e8WeylDenom x) (e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] x), (e8WeylChar_props _).2.2.2.2,
          show e8Rho + e8DomWeight ![0, 0, 0, 0, 0, 0, 0, 2] = e8Shift27000 by decide,
          mul_comm (e8WeylDenom x) (e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] x), (e8WeylChar_props _).2.2.2.2,
          show e8Rho + e8DomWeight ![0, 0, 0, 0, 0, 0, 1, 0] = e8Shift30380 by decide]; rfl) θ
  refine ⟨⟨e8WeylChar_triv 0, by rw [e8WeylChar_adj_eq_e8Char248, e8_char_dims_and_weylDims.1.2],
    e8WeylChar_zero_eq_of_split ![1, 0, 0, 0, 0, 0, 0, 0] 3875 (by decide),
    e8WeylChar_zero_eq_of_split ![0, 0, 0, 0, 0, 0, 0, 2] 27000 (by decide),
    e8WeylChar_zero_eq_of_split ![0, 0, 0, 0, 0, 0, 1, 0] 30380 (by decide),
    e8WeylChar_zero_eq_of_split ![0, 1, 0, 0, 0, 0, 0, 0] 147250 (by decide)⟩, hsq⟩

/-! ### 3. Steinberg Polynomial Generation (`ℤ[P(E₈)]^{W(E₈)} = ℤ[χ_{ϖ₀}, …, χ_{ϖ₇}]`) & Real Subalgebra -/

def e8HasLeading (p : E8Alg) (μ : Fin 8 → ℤ) : Prop :=
  p.coeff μ = 1 ∧ ∀ c, p.coeff c ≠ 0 → c = μ ∨ e8Height c < e8Height μ

private lemma e8HasLeading_one : e8HasLeading 1 0 :=
  ⟨by simp [AddMonoidAlgebra.one_def], fun c hc => Or.inl (by by_contra hne; exact hc (by rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]))⟩

private lemma e8HasLeading_mul {p q : E8Alg} {a b : Fin 8 → ℤ} (hp : e8HasLeading p a) (hq : e8HasLeading q b) :
    e8HasLeading (p * q) (a + b) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [e8Alg_mul_coeff]
    have ha : a ∈ p.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hp.1]; decide)
    have hb : b ∈ q.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hq.1]; decide)
    rw [Finset.sum_eq_single a (fun x hx hxa => Finset.sum_eq_zero fun y hy => if_neg fun hxy => by
        have h1 := (hp.2 x (Finsupp.mem_support_iff.mp hx)).resolve_left hxa
        have h2 : e8Height y ≤ e8Height b := by rcases hq.2 y (Finsupp.mem_support_iff.mp hy) with rfl | hlt; exact le_rfl; exact le_of_lt hlt
        have h3 := congrArg e8Height hxy; rw [e8Height_add, e8Height_add] at h3; omega) (fun h => (h ha).elim),
      Finset.sum_eq_single b (fun y _ hyb => if_neg fun hxy => hyb (add_left_cancel hxy)) (fun h => (h hb).elim), if_pos rfl, hp.1, hq.1, mul_one]
  · rw [e8Alg_mul_coeff] at hz
    have hex : ∃ x ∈ p.coeff.support, ∃ y ∈ q.coeff.support, x + y = z := by
      by_contra hall; push Not at hall; exact hz (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hall x hx y hy))
    obtain ⟨x, hx, y, hy, rfl⟩ := hex
    rcases hp.2 x (Finsupp.mem_support_iff.mp hx) with rfl | h1 <;> rcases hq.2 y (Finsupp.mem_support_iff.mp hy) with rfl | h2 <;>
      first | exact Or.inl rfl | exact Or.inr (by rw [e8Height_add, e8Height_add]; omega)

private lemma e8HasLeading_pow {p : E8Alg} {a : Fin 8 → ℤ} (hp : e8HasLeading p a) (n : ℕ) : e8HasLeading (p ^ n) ((n : ℤ) • a) := by
  induction n with
  | zero => simpa using e8HasLeading_one
  | succ k ih => rw [pow_succ, show ((k + 1 : ℕ) : ℤ) • a = (k : ℤ) • a + a by push_cast; rw [add_smul, one_smul]]; exact e8HasLeading_mul ih hp

private lemma e8AlgAlt_hasLeading {s : Fin 8 → ℤ} (hs : e8CompactWeylData.IsStrictDom s) : e8HasLeading (e8AlgAlt s) s := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [e8AlgAlt_coeff, Finset.sum_eq_single (1 : E8Weyl) (fun w _ hw => by
      have hne : w • s ≠ s := fun h => hw (e8_chamber_disjoint s s hs hs w h).2
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero])
      (fun hn => (hn (mem_e8WeylSet 1)).elim),
      one_smul, map_one, Units.val_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · rw [e8AlgAlt_coeff] at hc
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hwc : w • s = c := by by_contra hne; exact hw (by rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hne), mul_zero])
    rw [← hwc]; exact e8_dom_strict_max_height (fun i => le_of_lt (by simpa [e8CompactWeylData, e8SimpleCoroots] using hs i)) w

/-- Every `e8WeylCharPoly λ` has unique highest-height leading term `e8DomWeight λ` with coefficient `1`. -/
theorem e8WeylCharPoly_hasLeading (lam : Fin 8 → ℕ) : e8HasLeading (e8WeylCharPoly lam) (e8DomWeight lam) := by
  have hD : e8HasLeading e8AlgDenom e8Rho := e8AlgAlt_hasLeading (by simpa [e8DomWeight_zero] using e8_rho_add_domWeight_strictDom 0)
  have hA := e8AlgAlt_hasLeading (e8_rho_add_domWeight_strictDom lam); set P := e8WeylCharPoly lam
  have hmul : e8AlgDenom * P = e8AlgAlt (e8Rho + e8DomWeight lam) := e8AlgDenom_mul_weylCharPoly lam
  have hneP : P.coeff.support.Nonempty := e8Alg_support_nonempty fun h0 => by
    rw [h0, mul_zero] at hmul; have := congrArg (fun q : E8Alg => q.coeff (e8Rho + e8DomWeight lam)) hmul; rw [hA.1] at this; simp at this
  obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image P.coeff.support e8Height hneP
  have htop_eq (y : Fin 8 → ℤ) (hy : y ∈ P.coeff.support) (hym : e8Height y = e8Height y₀) : (e8AlgDenom * P).coeff (e8Rho + y) = P.coeff y := by
    rw [e8Alg_mul_coeff]; have hR : e8Rho ∈ e8AlgDenom.coeff.support := Finsupp.mem_support_iff.mpr (by rw [hD.1]; decide)
    rw [Finset.sum_eq_single e8Rho (fun x hx hxr => Finset.sum_eq_zero fun y' hy' => if_neg fun hxy => by
        have h1 := (hD.2 x (Finsupp.mem_support_iff.mp hx)).resolve_left hxr; have h2 := hmax y' hy'
        have h3 := congrArg e8Height hxy; rw [e8Height_add, e8Height_add] at h3; omega) (fun h => (h hR).elim),
      Finset.sum_eq_single y (fun y' _ hyy => if_neg fun hxy => hyy (add_left_cancel hxy)) (fun h => (h hy).elim), if_pos rfl, hD.1, one_mul]
  have hM_le : e8Height y₀ ≤ e8Height (e8DomWeight lam) := by
    have hne' : (e8AlgAlt (e8Rho + e8DomWeight lam)).coeff (e8Rho + y₀) ≠ 0 := by rw [← hmul, htop_eq y₀ hy₀ rfl]; exact Finsupp.mem_support_iff.mp hy₀
    rcases hA.2 _ hne' with heq | hlt
    · rw [add_left_cancel heq]
    · rw [e8Height_add, e8Height_add] at hlt; omega
  have hM_ge : e8Height (e8DomWeight lam) ≤ e8Height y₀ := by
    have hne' : (e8AlgDenom * P).coeff (e8Rho + e8DomWeight lam) ≠ 0 := by rw [hmul, hA.1]; decide
    rw [e8Alg_mul_coeff] at hne'
    have hex : ∃ x ∈ e8AlgDenom.coeff.support, ∃ y ∈ P.coeff.support, x + y = e8Rho + e8DomWeight lam := by
      by_contra hall; push Not at hall; exact hne' (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hall x hx y hy))
    obtain ⟨x, hx, y, hy, hxy⟩ := hex
    have h1 : e8Height x ≤ e8Height e8Rho := by rcases hD.2 x (Finsupp.mem_support_iff.mp hx) with rfl | hlt; exact le_rfl; exact le_of_lt hlt
    have h2 := hmax y hy; have h3 := congrArg e8Height hxy; rw [e8Height_add, e8Height_add] at h3; omega
  have hMeq : e8Height y₀ = e8Height (e8DomWeight lam) := le_antisymm hM_le hM_ge
  have huniq (y : Fin 8 → ℤ) (hy : y ∈ P.coeff.support) (hym : e8Height y = e8Height (e8DomWeight lam)) : y = e8DomWeight lam := by
    have hne' : (e8AlgAlt (e8Rho + e8DomWeight lam)).coeff (e8Rho + y) ≠ 0 := by rw [← hmul, htop_eq y hy (hym.trans hMeq.symm)]; exact Finsupp.mem_support_iff.mp hy
    rcases hA.2 _ hne' with heq | hlt
    · exact add_left_cancel heq
    · rw [e8Height_add, e8Height_add, hym] at hlt; omega
  refine ⟨by rw [← huniq y₀ hy₀ hMeq, ← htop_eq y₀ hy₀ rfl, huniq y₀ hy₀ hMeq, hmul, hA.1], fun c hc => ?_⟩
  have hle := hmax c (Finsupp.mem_support_iff.mpr hc); rw [hMeq] at hle
  by_cases he : e8Height c = e8Height (e8DomWeight lam)
  · exact Or.inl (huniq c (Finsupp.mem_support_iff.mpr hc) he)
  · exact Or.inr (lt_of_le_of_ne hle he)

def e8FundCharPoly (i : Fin 8) : E8Alg := e8WeylCharPoly (Pi.single i 1)
def e8FundMonomial (lam : Fin 8 → ℕ) : E8Alg := ∏ i : Fin 8, e8FundCharPoly i ^ lam i

private lemma e8_max_isDom_of_weylInv {p : E8Alg} (hp : ∀ w : E8Weyl, e8AlgAct w p = p) {ν : Fin 8 → ℤ}
    (hν : ν ∈ p.coeff.support) (hmax : ∀ c ∈ p.coeff.support, e8Height c ≤ e8Height ν) : e8IsDom ν := fun i => by
  by_contra hlt; push Not at hlt
  have hsm : e8Refl i • ν ∈ p.coeff.support := Finsupp.mem_support_iff.mpr <| by
    have h1 := congrArg (fun q : E8Alg => q.coeff (e8Refl i • ν)) (hp (e8Refl i))
    rw [e8AlgAct_coeff, e8Refl_inv', ← mul_smul, e8Refl_mul_self, one_smul] at h1
    rw [← h1]; exact Finsupp.mem_support_iff.mp hν
  have := hmax _ hsm; rw [e8Height_refl_smul] at this; omega

private lemma e8_weylInv_decomp_gen {S : AddSubgroup E8Alg}
    (hG : ∀ lam : Fin 8 → ℕ, ∃ g ∈ S, (∀ w, e8AlgAct w g = g) ∧ e8HasLeading g (e8DomWeight lam))
    {p : E8Alg} (hinv : ∀ w : E8Weyl, e8AlgAct w p = p) : p ∈ S := by
  have hmeasure : ∀ (m : ℕ × ℕ) (p : E8Alg), (∀ w : E8Weyl, e8AlgAct w p = p) →
      (∀ c ∈ p.coeff.support, e8Height c ≤ (m.1 : ℤ)) → (p.coeff.support.filter fun c => e8Height c = (m.1 : ℤ)).card ≤ m.2 → p ∈ S := fun m =>
    WellFounded.induction (C := fun m : ℕ × ℕ => ∀ p : E8Alg, (∀ w : E8Weyl, e8AlgAct w p = p) →
      (∀ c ∈ p.coeff.support, e8Height c ≤ (m.1 : ℤ)) → (p.coeff.support.filter fun c => e8Height c = (m.1 : ℤ)).card ≤ m.2 → p ∈ S)
      (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) m fun ⟨M, K⟩ ih p hp hle hcard => by
      by_cases hp0 : p = 0; · rw [hp0]; exact S.zero_mem
      obtain ⟨ν, hν, hν_max⟩ := Finset.exists_max_image p.coeff.support e8Height (e8Alg_support_nonempty hp0)
      have hν_dom := e8_max_isDom_of_weylInv hp hν hν_max
      have hν_nn : 0 ≤ e8Height ν := e8Height_nonneg_of_isDom hν_dom
      let lam : Fin 8 → ℕ := fun i => (ν i).toNat
      obtain ⟨g, hgS, hg_inv, hg_lead⟩ := hG lam; rw [← e8_eq_domWeight_of_isDom hν_dom] at hg_lead
      let p' : E8Alg := p - (p.coeff ν) • g
      have hp'_c (c : Fin 8 → ℤ) : p'.coeff c = p.coeff c - p.coeff ν * g.coeff c := by
        simp only [p', AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have hp'_inv (w : E8Weyl) : e8AlgAct w p' = p' := by simp only [p', map_sub, e8AlgAct_smul, hp w, hg_inv w]
      have hp'_sub : p'.coeff.support ⊆ p.coeff.support ∪ g.coeff.support := fun c hc => by
        by_contra hnot; simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_ne_iff] at hnot
        exact (Finsupp.mem_support_iff.mp hc) (by rw [hp'_c, hnot.1, hnot.2, mul_zero, sub_zero])
      have hν_not : ν ∉ p'.coeff.support := Finsupp.notMem_support_iff.mpr (by rw [hp'_c, hg_lead.1, mul_one, sub_self])
      have hle_M : e8Height ν ≤ (M : ℤ) := hle ν hν
      by_cases hltM : e8Height ν < (M : ℤ)
      · have hp'_mem := ih ((e8Height ν).toNat, p'.coeff.support.card) (Prod.Lex.left _ _ (show (e8Height ν).toNat < M by omega)) p' hp'_inv (fun c hc => by
          dsimp only; rcases Finset.mem_union.mp (hp'_sub hc) with h1 | h2
          · have := hν_max c h1; omega
          · rcases hg_lead.2 c (Finsupp.mem_support_iff.mp h2) with rfl | hlt <;> omega) (Finset.card_le_card (Finset.filter_subset _ _))
        rw [show p = p' + (p.coeff ν) • g by simp [p']]; exact S.add_mem hp'_mem (zsmul_mem hgS _)
      · have heqM : e8Height ν = (M : ℤ) := le_antisymm hle_M (not_lt.mp hltM)
        have hssub : (p'.coeff.support.filter fun c => e8Height c = (M : ℤ)) ⊂ (p.coeff.support.filter fun c => e8Height c = (M : ℤ)) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc => ?_, fun heq => hν_not (Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨hν, heqM⟩)).1⟩
          obtain ⟨hc', hht⟩ := Finset.mem_filter.mp hc; have hne_ν : c ≠ ν := fun h => hν_not (h ▸ hc')
          have hg0 : g.coeff c = 0 := by by_contra hne; rcases hg_lead.2 c hne with he | hlt; exact hne_ν he; omega
          exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr fun hp0' => (Finsupp.mem_support_iff.mp hc') (by rw [hp'_c, hp0', hg0, mul_zero, sub_zero]), hht⟩
        have hp'_mem := ih (M, (p'.coeff.support.filter fun c => e8Height c = (M : ℤ)).card) (Prod.Lex.right _ (lt_of_lt_of_le (Finset.card_lt_card hssub) hcard)) p' hp'_inv (fun c hc => by
          dsimp only; rcases Finset.mem_union.mp (hp'_sub hc) with h1 | h2
          · exact hle c h1
          · rcases hg_lead.2 c (Finsupp.mem_support_iff.mp h2) with rfl | hlt <;> omega) le_rfl
        rw [show p = p' + (p.coeff ν) • g by simp [p']]; exact S.add_mem hp'_mem (zsmul_mem hgS _)
  by_cases hp0 : p = 0; · rw [hp0]; exact S.zero_mem
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image p.coeff.support e8Height (e8Alg_support_nonempty hp0)
  have hnn : 0 ≤ e8Height c₀ := e8Height_nonneg_of_isDom (e8_max_isDom_of_weylInv hinv hc₀ hmax)
  exact hmeasure ((e8Height c₀).toNat, p.coeff.support.card) p hinv (fun c hc => by have := hmax c hc; omega) (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Steinberg Polynomial Generation Theorem for `E₈`:**
`ℤ[P(E₈)]^{W(E₈)} = ℤ[χ_{ϖ₀}, χ_{ϖ₁}, χ_{ϖ₂}, χ_{ϖ₃}, χ_{ϖ₄}, χ_{ϖ₅}, χ_{ϖ₆}, χ_{ϖ₇}]`. -/
theorem e8_weylInv_mem_fund_subring {p : E8Alg} (hinv : ∀ w : E8Weyl, e8AlgAct w p = p) :
    p ∈ Subring.closure (Set.range e8FundCharPoly) := by
  let R := Subring.closure (Set.range e8FundCharPoly)
  refine e8_weylInv_decomp_gen (S := R.toAddSubgroup) (fun lam => ⟨e8FundMonomial lam, ?_, ?_, ?_⟩) hinv
  · change e8FundMonomial lam ∈ R
    exact prod_mem fun i _ => pow_mem (Subring.subset_closure (show e8FundCharPoly i ∈ Set.range e8FundCharPoly from ⟨i, rfl⟩)) (lam i)
  · intro w; rw [e8FundMonomial, map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, e8FundCharPoly, e8AlgAct_weylCharPoly]
  · have hlead (i : Fin 8) : e8HasLeading (e8FundCharPoly i ^ lam i) ((lam i : ℤ) • e8FundWeight i) := by
      have h0 : e8DomWeight (Pi.single i 1) = e8FundWeight i := by ext j; by_cases h : j = i <;> simp [e8DomWeight, e8FundWeight, h]
      simpa [e8FundCharPoly, h0] using e8HasLeading_pow (e8WeylCharPoly_hasLeading (Pi.single i 1)) (lam i)
    rw [e8FundMonomial, e8DomWeight_eq_sum, Fin.prod_univ_eight, Fin.sum_univ_eight]
    exact e8HasLeading_mul (e8HasLeading_mul (e8HasLeading_mul (e8HasLeading_mul
      (e8HasLeading_mul (e8HasLeading_mul (e8HasLeading_mul (hlead 0) (hlead 1)) (hlead 2)) (hlead 3)) (hlead 4)) (hlead 5)) (hlead 6)) (hlead 7)

theorem e8_weylInv_mem_char_span {p : E8Alg} (hinv : ∀ w : E8Weyl, e8AlgAct w p = p) :
    p ∈ AddSubgroup.closure (Set.range e8WeylCharPoly) :=
  e8_weylInv_decomp_gen (S := AddSubgroup.closure (Set.range e8WeylCharPoly))
    (fun lam => ⟨e8WeylCharPoly lam, AddSubgroup.subset_closure ⟨lam, rfl⟩, fun w => e8AlgAct_weylCharPoly w lam, e8WeylCharPoly_hasLeading lam⟩) hinv

/-- The `ℝ`-linear span of `{e8RealChar lam}` is closed under pointwise multiplication and forms a real `Subalgebra ℝ`. -/
theorem e8RealChar_mul_mem_span (lam mu : Fin 8 → ℕ) :
    (fun θ : Fin 8 → ℝ => e8RealChar lam θ * e8RealChar mu θ) ∈ Submodule.span ℝ (Set.range e8RealChar) := by
  have hinv (w : E8Weyl) : e8AlgAct w (e8WeylCharPoly lam * e8WeylCharPoly mu) = e8WeylCharPoly lam * e8WeylCharPoly mu := by
    rw [map_mul, e8AlgAct_weylCharPoly, e8AlgAct_weylCharPoly]
  have heval_span : ∀ q ∈ AddSubgroup.closure (Set.range e8WeylCharPoly),
      (fun θ : Fin 8 → ℝ => (e8AlgEval θ q).re) ∈ Submodule.span ℝ (Set.range e8RealChar) := fun q hq =>
    AddSubgroup.closure_induction (p := fun q _ => (fun θ => (e8AlgEval θ q).re) ∈ Submodule.span ℝ (Set.range e8RealChar))
      (by rintro _ ⟨ν, rfl⟩; exact Submodule.subset_span ⟨ν, rfl⟩)
      (by simp only [map_zero, Complex.zero_re]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by simp only [map_add, Complex.add_re]; exact Submodule.add_mem _ ha hb)
      (fun a _ ha => by simp only [map_neg, Complex.neg_re]; exact Submodule.neg_mem _ ha) hq
  have heq : (fun θ : Fin 8 → ℝ => e8RealChar lam θ * e8RealChar mu θ) = fun θ => (e8AlgEval θ (e8WeylCharPoly lam * e8WeylCharPoly mu)).re :=
    funext fun θ => by
      rw [map_mul]; change e8RealChar lam θ * e8RealChar mu θ = (e8WeylChar lam θ * e8WeylChar mu θ).re
      rw [← e8RealChar_eq_complex lam θ, ← e8RealChar_eq_complex mu θ, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [heq]; exact heval_span _ (e8_weylInv_mem_char_span hinv)

/-- The real character span as a unital `Subalgebra ℝ` of `(Fin 8 → ℝ) → ℝ`. -/
def e8RealCharSubalgebra : Subalgebra ℝ ((Fin 8 → ℝ) → ℝ) where
  carrier := Submodule.span ℝ (Set.range e8RealChar)
  mul_mem' {x y} hx hy := Submodule.span_induction (p := fun x _ => x * y ∈ Submodule.span ℝ (Set.range e8RealChar))
    (by
      rintro _ ⟨lam, rfl⟩
      exact Submodule.span_induction (p := fun y _ => e8RealChar lam * y ∈ Submodule.span ℝ (Set.range e8RealChar))
        (by rintro _ ⟨mu, rfl⟩; exact e8RealChar_mul_mem_span lam mu)
        (by simp) (fun _ _ _ _ ha hb => by rw [mul_add]; exact Submodule.add_mem _ ha hb)
        (fun a _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ a ha) hy)
    (by simp) (fun _ _ _ _ ha hb => by rw [add_mul]; exact Submodule.add_mem _ ha hb)
    (fun a _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a ha) hx
  one_mem' := by
    rw [show (1 : (Fin 8 → ℝ) → ℝ) = e8RealChar ![0, 0, 0, 0, 0, 0, 0, 0] from funext fun θ => by
      simp [e8RealChar, e8WeylChar_triv]]
    exact Submodule.subset_span ⟨![0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
  add_mem' hx hy := Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    rw [show algebraMap ℝ ((Fin 8 → ℝ) → ℝ) r = r • e8RealChar ![0, 0, 0, 0, 0, 0, 0, 0] from funext fun θ => by
      simp [e8RealChar, e8WeylChar_triv]]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨![0, 0, 0, 0, 0, 0, 0, 0], rfl⟩)

end
end EverythingIsALie.CompactLie.E8Chars
