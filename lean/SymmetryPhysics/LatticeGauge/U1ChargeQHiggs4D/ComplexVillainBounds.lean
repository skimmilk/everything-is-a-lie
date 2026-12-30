/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.U1ChargeQHiggsModel
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.PolydiscAnalyticity

/-!
# Complex Normalized Villain Weight & Plaquette Perturbation Bounds

Constructs the complex normalized Villain heat-kernel weight `hatVillainC` and normalized plaquette
perturbation `etaVillainC` on the open right half-plane `{β : ℂ | 0 < β.re}`:

1. **Holomorphicity & Continuity (`differentiableOn_hatVillainC`, `continuousOn_hatVillainC`):**
   `hatVillainC β u := ∑'_{k : ℤ} exp(-k² / (2β)) * u1Char k u` is holomorphic in `β`, jointly
   continuous in `(β, u)`, and agrees with `(hatVillainR β u : ℂ)` for real `β > 0`.
2. **Small-`β` Uniform Bound (`norm_etaVillainC_smallBeta`):**
   Whenever `0 < β.re` and `exp(-invRe β / 2) ≤ 1 / 8`, `1 / 2 < (hatVillainC β 0).re`,
   `hatVillainC β 0 ∈ Complex.slitPlane`, and `‖etaVillainC β u‖ ≤ 10 * exp(-invRe β / 2)` for all `u`.
3. **Higgs-Wedge Angle-Weighted Bound (`norm_etaVillainC_higgsWedge`):**
   Whenever `0 < β.re` and `1 / 2 < (hatVillainC β 0).re`,
   `‖etaVillainC β u‖ ≤ 4 * villainTailBound (invRe β) * (1 - u1Cos u)` for all `u`, where
   `villainTailBound t := 4 / (t * (1 - exp(-t / 4)))`.
4. **Elementary Plaquette Angle Inequality (`one_sub_cos_plaq_le`):**
   `1 - u1Cos (a₁ + a₂ - a₃ - a₄) ≤ 4 * ∑_i (1 - u1Cos a_i)`.
-/

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open scoped Real ENNReal BigOperators
open MeasureTheory Filter Complex Metric Set
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

noncomputable section

/-! ### 1. Elementary Real Inequalities (`invRe`, `villainTailBound`, `1 - cos`) -/

/-- Real part of `β⁻¹`: `invRe β = β.re / ‖β‖²`. -/
def invRe (β : ℂ) : ℝ := β.re / ‖β‖ ^ 2

lemma invRe_eq_re_inv (β : ℂ) : invRe β = (β⁻¹).re := by
  unfold invRe; rw [Complex.inv_re, Complex.normSq_eq_norm_sq]

lemma invRe_pos {β : ℂ} (hβ : 0 < β.re) : 0 < invRe β := by
  have hne : β ≠ 0 := fun h => by subst h; simp at hβ
  exact div_pos hβ (sq_pos_of_pos (norm_pos_iff.mpr hne))

lemma invRe_ofReal {β : ℝ} (hβ : 0 < β) : invRe (β : ℂ) = 1 / β := by
  unfold invRe; rw [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]; field_simp [hβ.ne']

@[fun_prop] lemma continuousOn_invRe : ContinuousOn invRe {β : ℂ | 0 < β.re} := fun β hβ => by
  have hβ' : 0 < β.re := hβ
  have hne : β ≠ 0 := fun h => by subst h; simp at hβ'
  exact (Complex.continuous_re.continuousAt.div (continuous_norm.continuousAt.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))).continuousWithinAt

lemma re_neg_sq_div_two (β : ℂ) (k : ℤ) :
    (-((k : ℂ) ^ 2) / (2 * β)).re = -((k : ℝ) ^ 2 * invRe β / 2) := by
  have hEq : -((k : ℂ) ^ 2) / (2 * β) = ((-(k : ℝ) ^ 2 / 2 : ℝ) : ℂ) * β⁻¹ := by push_cast; ring
  rw [hEq, Complex.re_ofReal_mul, ← invRe_eq_re_inv]; ring

lemma re_neg_sq_div_two_nat (β : ℂ) (k : ℕ) :
    (-((k : ℂ) ^ 2) / (2 * β)).re = -((k : ℝ) ^ 2 * invRe β / 2) := by
  simpa using re_neg_sq_div_two β (k : ℤ)

/-- Explicit continuous upper bound `4 / (t * (1 - exp(-t/4)))` for `∑_{k ≥ 1} k² exp(-k² t / 2)`. -/
def villainTailBound (t : ℝ) : ℝ := 4 / (t * (1 - Real.exp (-t / 4)))

lemma villainTailBound_pos {t : ℝ} (ht : 0 < t) : 0 < villainTailBound t := by
  unfold villainTailBound
  have h1 : Real.exp (-t / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact div_pos (by norm_num) (mul_pos ht (sub_pos.mpr h1))

@[fun_prop] lemma continuousOn_villainTailBound : ContinuousOn villainTailBound {t : ℝ | 0 < t} := fun t ht => by
  have ht' : 0 < t := ht
  have h1 : 1 - Real.exp (-t / 4) ≠ 0 := (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -t / 4 < 0))).ne'
  exact (continuousAt_const.div (continuousAt_id.mul (continuousAt_const.sub
    (Real.continuous_exp.continuousAt.comp (continuousAt_id.neg.div_const 4))))
    (mul_ne_zero (ne_of_gt ht') h1)).continuousWithinAt

lemma abs_sin_nat_mul_le (k : ℕ) (θ : ℝ) : |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ ≤ |Real.sin ((k : ℝ) * θ)| + |Real.sin θ| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
            (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
      _ ≤ ((k : ℝ) + 1) * |Real.sin θ| := by linarith

lemma one_sub_cos_nat_mul_le (k : ℕ) (θ : ℝ) : 1 - Real.cos ((k : ℝ) * θ) ≤ (k : ℝ) ^ 2 * (1 - Real.cos θ) := by
  have hHalf : ∀ x : ℝ, 1 - Real.cos x = 2 * (Real.sin (x / 2)) ^ 2 := fun x => by
    have := Real.cos_two_mul (x / 2); have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this; linarith
  rw [hHalf ((k : ℝ) * θ), hHalf θ, show (k : ℝ) * θ / 2 = (k : ℝ) * (θ / 2) by ring]
  have hSq : (Real.sin ((k : ℝ) * (θ / 2))) ^ 2 ≤ ((k : ℝ) * Real.sin (θ / 2)) ^ 2 := by
    rw [← sq_abs (Real.sin ((k : ℝ) * (θ / 2))), ← sq_abs ((k : ℝ) * Real.sin (θ / 2))]
    have hR : |(k : ℝ) * Real.sin (θ / 2)| = (k : ℝ) * |Real.sin (θ / 2)| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    rw [hR]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_nat_mul_le k (θ / 2)) 2
  nlinarith

lemma one_sub_cos_four_angle_le (t₁ t₂ t₃ t₄ : ℝ) :
    1 - Real.cos (t₁ + t₂ - t₃ - t₄) ≤
      4 * ((1 - Real.cos t₁) + (1 - Real.cos t₂) + (1 - Real.cos t₃) + (1 - Real.cos t₄)) := by
  have hHalf : ∀ x : ℝ, 1 - Real.cos x = 2 * (Real.sin (x / 2)) ^ 2 := fun x => by
    have := Real.cos_two_mul (x / 2); have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this; linarith
  have hAdd : ∀ a b : ℝ, |Real.sin (a + b)| ≤ |Real.sin a| + |Real.sin b| := fun a b => by
    rw [Real.sin_add]
    calc |Real.sin a * Real.cos b + Real.cos a * Real.sin b|
        ≤ |Real.sin a * Real.cos b| + |Real.cos a * Real.sin b| := abs_add_le _ _
      _ ≤ |Real.sin a| + |Real.sin b| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
            (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  have hSum : |Real.sin ((t₁ + t₂ - t₃ - t₄) / 2)| ≤
      |Real.sin (t₁ / 2)| + |Real.sin (t₂ / 2)| + |Real.sin (t₃ / 2)| + |Real.sin (t₄ / 2)| := by
    have hEq : (t₁ + t₂ - t₃ - t₄) / 2 = ((t₁ / 2 + t₂ / 2) + (-(t₃ / 2))) + (-(t₄ / 2)) := by ring
    rw [hEq]
    have h1 := hAdd ((t₁ / 2 + t₂ / 2) + -(t₃ / 2)) (-(t₄ / 2))
    have h2 := hAdd (t₁ / 2 + t₂ / 2) (-(t₃ / 2))
    have h3 := hAdd (t₁ / 2) (t₂ / 2)
    rw [Real.sin_neg, abs_neg] at h1 h2
    linarith
  have h1 : (Real.sin ((t₁ + t₂ - t₃ - t₄) / 2)) ^ 2 ≤
      (|Real.sin (t₁ / 2)| + |Real.sin (t₂ / 2)| + |Real.sin (t₃ / 2)| + |Real.sin (t₄ / 2)|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hSum 2
  have hCS : ∀ a b c d : ℝ, (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := fun a b c d => by
    have hnn : 0 ≤ (a - b) ^ 2 + (a - c) ^ 2 + (a - d) ^ 2 + (b - c) ^ 2 + (b - d) ^ 2 + (c - d) ^ 2 := by positivity
    linarith
  have h2 := hCS |Real.sin (t₁ / 2)| |Real.sin (t₂ / 2)| |Real.sin (t₃ / 2)| |Real.sin (t₄ / 2)|
  rw [sq_abs, sq_abs, sq_abs, sq_abs] at h2
  rw [hHalf (t₁ + t₂ - t₃ - t₄), hHalf t₁, hHalf t₂, hHalf t₃, hHalf t₄]; linarith

lemma one_sub_cos_plaq_le (a₁ a₂ a₃ a₄ : U1) :
    1 - u1Cos (a₁ + a₂ - a₃ - a₄) ≤
      4 * ((1 - u1Cos a₁) + (1 - u1Cos a₂) + (1 - u1Cos a₃) + (1 - u1Cos a₄)) := by
  induction a₁ using QuotientAddGroup.induction_on with | H t₁ =>
  induction a₂ using QuotientAddGroup.induction_on with | H t₂ =>
  induction a₃ using QuotientAddGroup.induction_on with | H t₃ =>
  induction a₄ using QuotientAddGroup.induction_on with | H t₄ =>
  change 1 - u1Cos ((t₁ + t₂ - t₃ - t₄ : ℝ) : U1) ≤ _
  simp_rw [u1Cos_coe]; exact one_sub_cos_four_angle_le t₁ t₂ t₃ t₄

/-! ### 2. Complex Normalized Villain Weight `hatVillainC` & Perturbation `etaVillainC` -/

/-- Complex normalized Villain heat-kernel weight `∑'_{k : ℤ} exp(-k² / (2β)) * u1Char k u`
on the open right half-plane `{β : ℂ | 0 < β.re}`. -/
def hatVillainC (β : ℂ) (u : U1) : ℂ :=
  ∑' k : ℤ, Complex.exp (-((k : ℂ) ^ 2) / (2 * β)) * u1Char k u

/-- Complex normalized plaquette perturbation `hatVillainC β u / hatVillainC β 0 - 1`. -/
def etaVillainC (β : ℂ) (u : U1) : ℂ := hatVillainC β u / hatVillainC β 0 - 1

/-- Real normalized plaquette perturbation `hatVillainR β u / hatVillainR β 0 - 1`. -/
def etaVillainR (β : ℝ) (u : U1) : ℝ := hatVillainR β u / hatVillainR β 0 - 1

lemma hatVillainC_ofReal {β : ℝ} (hβ : 0 < β) (u : U1) :
    hatVillainC (β : ℂ) u = (hatVillainR β u : ℂ) :=
  (hatVillainR_fourier_expansion hβ u).symm

lemma etaVillainC_ofReal {β : ℝ} (hβ : 0 < β) (u : U1) :
    etaVillainC (β : ℂ) u = (etaVillainR β u : ℂ) := by
  unfold etaVillainC etaVillainR; rw [hatVillainC_ofReal hβ, hatVillainC_ofReal hβ]; push_cast; rfl

lemma summable_geom_exp_int {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℤ => Real.exp (-((k : ℝ) ^ 2 * t / 2))) :=
  (summable_exp_neg_sq_div (div_pos one_pos ht)).congr fun k => by congr 1; field_simp [ht.ne']

lemma norm_hatVillainC_term (β : ℂ) (u : U1) (k : ℤ) :
    ‖Complex.exp (-((k : ℂ) ^ 2) / (2 * β)) * u1Char k u‖ = Real.exp (-((k : ℝ) ^ 2 * invRe β / 2)) := by
  rw [norm_mul, norm_u1Char, mul_one, Complex.norm_exp, re_neg_sq_div_two]

lemma summable_hatVillainC {β : ℂ} (hβ : 0 < β.re) (u : U1) :
    Summable (fun k : ℤ => Complex.exp (-((k : ℂ) ^ 2) / (2 * β)) * u1Char k u) :=
  Summable.of_norm ((summable_geom_exp_int (invRe_pos hβ)).congr fun k => (norm_hatVillainC_term β u k).symm)

private lemma tsum_int_eq_zero_add_pos_add_neg {f : ℤ → ℂ} (hf : Summable f) :
    ∑' k : ℤ, f k = f 0 + (∑' k : ℕ, f ((k + 1 : ℕ) : ℤ)) + (∑' k : ℕ, f (-((k + 1 : ℕ) : ℤ))) := by
  rw [hf.tsum_eq_add_tsum_ite (0 : ℤ), add_assoc (f 0)]
  congr 1
  let S : Set ℤ := {z : ℤ | z ≠ 0}
  let e : ℕ ⊕ ℕ ≃ S :=
    { toFun := fun s => match s with
        | Sum.inl k => ⟨((k + 1 : ℕ) : ℤ), by change ((k + 1 : ℕ) : ℤ) ≠ 0; omega⟩
        | Sum.inr k => ⟨-((k + 1 : ℕ) : ℤ), by change -((k + 1 : ℕ) : ℤ) ≠ 0; omega⟩
      invFun := fun z =>
        if 0 < z.1 then Sum.inl (z.1.toNat - 1) else Sum.inr ((-z.1).toNat - 1)
      left_inv := fun s => by
        cases s with
        | inl k => dsimp only; rw [if_pos (by omega)]; simp
        | inr k => dsimp only; rw [if_neg (by omega)]; simp
      right_inv := fun ⟨z, hz⟩ => by
        dsimp only; split_ifs with hp <;> (apply Subtype.ext; dsimp only; have : z ≠ 0 := hz; omega) }
  rw [← tsum_subtype_eq_of_support_subset (s := S) (by
    intro z hz; simp only [Function.mem_support, ne_eq] at hz
    change z ≠ 0; intro h; exact hz (by simp [h]))]
  rw [← e.tsum_eq]
  have hL : Summable (fun k : ℕ => f ((k + 1 : ℕ) : ℤ)) :=
    hf.comp_injective (fun a b h => by omega)
  have hR : Summable (fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (fun a b h => by omega)
  have hEq : (fun s : ℕ ⊕ ℕ => (if (e s : ℤ) = 0 then (0 : ℂ) else f (e s))) =
      fun s => match s with | Sum.inl k => f ((k + 1 : ℕ) : ℤ) | Sum.inr k => f (-((k + 1 : ℕ) : ℤ)) := by
    funext s; cases s <;> simp [e] <;> omega
  rw [hEq]
  exact Summable.tsum_sum hL hR

private lemma u1Char_pos_add_neg_eq_two_u1Cos (k : ℕ) (u : U1) :
    u1Char ((k + 1 : ℕ) : ℤ) u + u1Char (-((k + 1 : ℕ) : ℤ)) u = 2 * (u1Cos ((k + 1) • u) : ℂ) := by
  induction u using QuotientAddGroup.induction_on with | H t =>
  have hSmul : (k + 1) • (t : U1) = (((k + 1 : ℕ) * t : ℝ) : U1) := by
    change (k + 1) • QuotientAddGroup.mk' _ t = QuotientAddGroup.mk' _ ((k + 1 : ℕ) * t)
    rw [← map_nsmul, nsmul_eq_mul]
  rw [hSmul, u1Char_coe, u1Char_coe, u1Cos_coe, Complex.ofReal_cos, Complex.cos]
  have h1 : Complex.I * Int.cast ((k + 1 : ℕ) : ℤ) * (t : ℂ) = (((k + 1 : ℕ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : Complex.I * Int.cast (-((k + 1 : ℕ) : ℤ)) * (t : ℂ) = -(((k + 1 : ℕ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2]; ring

private lemma hatVillainC_eq_nat_sum {β : ℂ} (hβ : 0 < β.re) (u : U1) :
    hatVillainC β u =
      1 + 2 * ∑' k : ℕ, Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * (u1Cos ((k + 1) • u) : ℂ) := by
  let g : ℤ → ℂ := fun k => Complex.exp (-((k : ℂ) ^ 2) / (2 * β)) * u1Char k u
  have hS : Summable g := summable_hatVillainC hβ u
  change ∑' k : ℤ, g k = _
  rw [tsum_int_eq_zero_add_pos_add_neg hS]
  have h0 : g 0 = 1 := by
    dsimp only [g]
    induction u using QuotientAddGroup.induction_on with | H t => rw [u1Char_coe]; simp
  rw [h0]
  have hPosS : Summable (fun k : ℕ => g ((k + 1 : ℕ) : ℤ)) :=
    hS.comp_injective (fun a b h => by omega)
  have hNegS : Summable (fun k : ℕ => g (-((k + 1 : ℕ) : ℤ))) :=
    hS.comp_injective (fun a b h => by omega)
  rw [add_assoc, ← hPosS.tsum_add hNegS, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k => ?_
  dsimp only [g]
  have hSq1 : (Int.cast ((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 = (((k + 1 : ℕ) : ℂ) ^ 2) := by push_cast; ring
  have hSq2 : (Int.cast (-((k + 1 : ℕ) : ℤ)) : ℂ) ^ 2 = (((k + 1 : ℕ) : ℂ) ^ 2) := by push_cast; ring
  rw [hSq1, hSq2, ← mul_add, u1Char_pos_add_neg_eq_two_u1Cos]; ring

/-- Joint continuity of `(β, u) ↦ hatVillainC β u` on `{0 < β.re} × U1`. -/
theorem continuousOn_hatVillainC :
    ContinuousOn (fun p : ℂ × U1 => hatVillainC p.1 p.2) ({β : ℂ | 0 < β.re} ×ˢ Set.univ) := by
  intro ⟨β₀, u₀⟩ ⟨hβ₀, _⟩
  have hβ₀' : 0 < β₀.re := hβ₀
  let t₀ := invRe β₀ / 2
  have ht₀ : 0 < t₀ := half_pos (invRe_pos hβ₀')
  let V : Set ℂ := {β : ℂ | 0 < β.re} ∩ invRe ⁻¹' Set.Ioi t₀
  have hOpenV : IsOpen V := continuousOn_invRe.isOpen_inter_preimage
    (isOpen_lt continuous_const Complex.continuous_re) isOpen_Ioi
  have hMemV : β₀ ∈ V := ⟨hβ₀', by show t₀ < invRe β₀; dsimp only [t₀]; linarith [invRe_pos hβ₀']⟩
  have hContOn : ContinuousOn (fun p : ℂ × U1 => hatVillainC p.1 p.2) (V ×ˢ Set.univ) := by
    refine continuousOn_tsum (u := fun k : ℤ => Real.exp (-((k : ℝ) ^ 2 * t₀ / 2))) ?_
      (summable_geom_exp_int ht₀) ?_
    · intro k ⟨β, u⟩ ⟨hβV, _⟩
      have hβp : 0 < β.re := hβV.1
      have hne : (2 * β) ≠ 0 := mul_ne_zero two_ne_zero (fun h => by subst h; simp at hβp)
      have h1 : ContinuousAt (fun p : ℂ × U1 => Complex.exp (-((k : ℂ) ^ 2) / (2 * p.1))) (β, u) :=
        (Complex.continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.mul continuous_fst.continuousAt) hne))
      have h2 : ContinuousAt (fun p : ℂ × U1 => u1Char k p.2) (β, u) :=
        (continuous_u1Char k).continuousAt.comp continuous_snd.continuousAt
      exact (h1.mul h2).continuousWithinAt
    · intro k ⟨β, u⟩ ⟨hβV, _⟩
      rw [norm_hatVillainC_term]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (k : ℝ), show t₀ < invRe β from hβV.2])
  exact (hContOn.continuousAt ((hOpenV.prod isOpen_univ).mem_nhds ⟨hMemV, Set.mem_univ _⟩)).continuousWithinAt

/-- Holomorphicity of `β ↦ hatVillainC β u` on `{β : ℂ | 0 < β.re}`. -/
theorem differentiableOn_hatVillainC (u : U1) :
    DifferentiableOn ℂ (fun β : ℂ => hatVillainC β u) {β : ℂ | 0 < β.re} := by
  have hOpen : IsOpen {β : ℂ | 0 < β.re} := isOpen_lt continuous_const Complex.continuous_re
  let fN : ℕ → ℂ → ℂ := fun N β =>
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (-((k : ℂ) ^ 2) / (2 * β)) * u1Char k u
  have hDiffN : ∀ N : ℕ, DifferentiableOn ℂ (fN N) {β : ℂ | 0 < β.re} := fun N β hβ => by
    have hβ' : 0 < β.re := hβ
    have hne : β ≠ 0 := fun h => by subst h; simp at hβ'
    refine DifferentiableAt.differentiableWithinAt ?_
    exact DifferentiableAt.fun_sum fun k _ =>
      ((Complex.differentiable_exp _).comp β
        ((differentiableAt_const _).div ((differentiableAt_const _).mul differentiableAt_id)
          (mul_ne_zero two_ne_zero hne))).mul (differentiableAt_const _)
  have hLocUnif : TendstoLocallyUniformlyOn fN (fun β => hatVillainC β u) atTop {β : ℂ | 0 < β.re} := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hOpen]
    intro K hKsub hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨β₁, hβ₁K, hMin⟩ := hKcomp.exists_isMinOn hKne (continuousOn_invRe.mono hKsub)
    set t₁ : ℝ := invRe β₁
    have ht₁ : 0 < t₁ := invRe_pos (hKsub hβ₁K)
    have hSum : Summable (fun k : ℤ => Real.exp (-((k : ℝ) ^ 2 * t₁ / 2))) := summable_geom_exp_int ht₁
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hTail : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.exp (-((k : ℝ) ^ 2 * t₁ / 2)))
        atTop (nhds (∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * t₁ / 2)))) := by
      have hEx : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s => by
          let M : ℕ := s.sup (fun k => k.natAbs)
          refine ⟨M, fun N hN k hk => Finset.mem_Icc.mpr ?_⟩
          have hle : k.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hk).trans hN
          omega
      exact hSum.hasSum.comp hEx
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hTail) ε hε
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN β hβK => ?_⟩
    have hβPos : 0 < β.re := hKsub hβK
    have hSβ := summable_hatVillainC hβPos u
    set sN : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have hSubEq : hatVillainC β u - fN N β =
        ∑' k : ((sN : Set ℤ)ᶜ : Set ℤ), Complex.exp (-((k.1 : ℂ) ^ 2) / (2 * β)) * u1Char k.1 u := by
      have h := hSβ.sum_add_tsum_compl (s := sN)
      change fN N β + _ = hatVillainC β u at h; linear_combination -h
    rw [dist_eq_norm, hSubEq]
    have hScomp := hSum.subtype ((sN : Set ℤ)ᶜ)
    have hBound : ‖∑' k : ((sN : Set ℤ)ᶜ : Set ℤ), Complex.exp (-((k.1 : ℂ) ^ 2) / (2 * β)) * u1Char k.1 u‖ ≤
        ∑' k : ((sN : Set ℤ)ᶜ : Set ℤ), Real.exp (-((k.1 : ℝ) ^ 2 * t₁ / 2)) :=
      (norm_tsum_le_tsum_norm (hSβ.norm.subtype _)).trans
        (Summable.tsum_le_tsum (fun k => by
          rw [norm_hatVillainC_term]
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (k.1 : ℝ), show t₁ ≤ invRe β from hMin hβK]))
          (hSβ.norm.subtype _) hScomp)
    have hRemEq : (∑' k : ((sN : Set ℤ)ᶜ : Set ℤ), Real.exp (-((k.1 : ℝ) ^ 2 * t₁ / 2))) =
        (∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * t₁ / 2))) -
          ∑ k ∈ sN, Real.exp (-((k : ℝ) ^ 2 * t₁ / 2)) := by
      have := hSum.sum_add_tsum_compl (s := sN); linarith
    have hDist := hN₀ N hN
    rw [Real.dist_eq, abs_sub_comm] at hDist
    have hNN : 0 ≤ (∑' k : ℤ, Real.exp (-((k : ℝ) ^ 2 * t₁ / 2))) -
        ∑ k ∈ sN, Real.exp (-((k : ℝ) ^ 2 * t₁ / 2)) := by
      rw [← hRemEq]; exact tsum_nonneg fun _ => (Real.exp_pos _).le
    rw [abs_of_nonneg hNN] at hDist
    exact hBound.trans_lt (hRemEq ▸ hDist)
  exact hLocUnif.differentiableOn (Filter.Eventually.of_forall hDiffN) hOpen

/-- **Small-`β` Uniform Bound on `etaVillainC`:**
Whenever `0 < β.re` and `exp(-invRe β / 2) ≤ 1 / 8`, we have `1 / 2 < (hatVillainC β 0).re`,
`hatVillainC β 0 ∈ Complex.slitPlane`, and `‖etaVillainC β u‖ ≤ 10 * exp(-invRe β / 2)` for all `u`. -/
theorem norm_etaVillainC_smallBeta {β : ℂ} (hβ : 0 < β.re)
    (hSmall : Real.exp (-invRe β / 2) ≤ 1 / 8) (u : U1) :
    (1 / 2 : ℝ) < (hatVillainC β 0).re ∧
    hatVillainC β 0 ∈ Complex.slitPlane ∧
    ‖etaVillainC β u‖ ≤ 10 * Real.exp (-invRe β / 2) := by
  set r : ℝ := Real.exp (-invRe β / 2)
  have hrPos : 0 < r := Real.exp_pos _
  have hrLt1 : r < 1 := lt_of_le_of_lt hSmall (by norm_num)
  have hGeom : Summable (fun k : ℕ => r ^ (k + 1)) :=
    (summable_geometric_of_lt_one hrPos.le hrLt1).comp_injective Nat.succ_injective
  have hGeomSum : ∑' k : ℕ, r ^ (k + 1) = r / (1 - r) := by
    rw [tsum_congr fun k => pow_succ' r k, tsum_mul_left, tsum_geometric_of_lt_one hrPos.le hrLt1]; ring
  have hTermLe : ∀ (v : U1) (k : ℕ),
      ‖Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * (u1Cos ((k + 1) • v) : ℂ)‖ ≤ r ^ (k + 1) := fun v k => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, re_neg_sq_div_two_nat]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (abs_u1Cos_le_one _)).trans ?_
    rw [show r ^ (k + 1) = Real.exp (-((k + 1 : ℕ) : ℝ) * invRe β / 2) from by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    exact Real.exp_le_exp.mpr (by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hkSq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith [invRe_pos hβ])
  have hBound : ∀ v : U1, ‖hatVillainC β v - 1‖ ≤ 2 * (r / (1 - r)) := fun v => by
    rw [hatVillainC_eq_nat_sum hβ v, add_sub_cancel_left, norm_mul, Complex.norm_ofNat]
    have hS : Summable (fun k : ℕ => Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * (u1Cos ((k + 1) • v) : ℂ)) :=
      Summable.of_norm_bounded hGeom (hTermLe v)
    have hLe := (norm_tsum_le_tsum_norm hS.norm).trans (Summable.tsum_le_tsum (hTermLe v) hS.norm hGeom)
    rw [hGeomSum] at hLe; linarith
  have hB0 : ‖hatVillainC β 0 - 1‖ ≤ 2 * (r / (1 - r)) := hBound 0
  have hRr : r / (1 - r) ≤ (8 / 7 : ℝ) * r := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hRe0 : (1 / 2 : ℝ) < (hatVillainC β 0).re := by
    have h1 := (Complex.abs_re_le_norm (hatVillainC β 0 - 1)).trans hB0
    simp only [Complex.sub_re, Complex.one_re] at h1
    linarith [(abs_le.mp h1).1]
  have hSlit : hatVillainC β 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hNorm0 : (1 / 2 : ℝ) ≤ ‖hatVillainC β 0‖ := le_trans hRe0.le (Complex.re_le_norm _)
  have hEta : ‖etaVillainC β u‖ ≤ 10 * r := by
    unfold etaVillainC
    rw [div_sub_one (Complex.slitPlane_ne_zero hSlit), norm_div]
    have hNum : ‖hatVillainC β u - hatVillainC β 0‖ ≤ 4 * (r / (1 - r)) := by
      have hTri := norm_sub_le (hatVillainC β u - 1) (hatVillainC β 0 - 1)
      rw [sub_sub_sub_cancel_right] at hTri; linarith [hBound u, hB0]
    calc ‖hatVillainC β u - hatVillainC β 0‖ / ‖hatVillainC β 0‖
        ≤ (4 * (r / (1 - r))) / (1 / 2) := div_le_div₀ (by positivity) hNum (by norm_num) hNorm0
      _ = 8 * (r / (1 - r)) := by ring
      _ ≤ 10 * r := by linarith
  exact ⟨hRe0, hSlit, hEta⟩

/-- **Higgs-Wedge Angle-Weighted Bound on `etaVillainC`:**
For EVERY `β : ℂ` with `0 < β.re` and `1 / 2 < (hatVillainC β 0).re`, and EVERY `u : U1`,
`‖etaVillainC β u‖ ≤ 4 * villainTailBound (invRe β) * (1 - u1Cos u)`. -/
theorem norm_etaVillainC_higgsWedge {β : ℂ} (hβ : 0 < β.re) (hRe0 : (1 / 2 : ℝ) < (hatVillainC β 0).re)
    (u : U1) :
    ‖etaVillainC β u‖ ≤ 4 * villainTailBound (invRe β) * (1 - u1Cos u) := by
  set t : ℝ := invRe β
  have ht : 0 < t := invRe_pos hβ
  have hSlit : hatVillainC β 0 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hNorm0 : (1 / 2 : ℝ) ≤ ‖hatVillainC β 0‖ := le_trans hRe0.le (Complex.re_le_norm _)
  set q : ℝ := Real.exp (-t / 4)
  have hqPos : 0 < q := Real.exp_pos _
  have hqLt1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hTermBound : ∀ k : ℕ,
      ‖Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * ((u1Cos ((k + 1) • u) : ℂ) - 1)‖ ≤
        (4 / t) * q ^ (k + 1) * (1 - u1Cos u) := fun k => by
    rw [norm_mul, Complex.norm_exp, re_neg_sq_div_two_nat]
    have hCosBnd : ‖(u1Cos ((k + 1) • u) : ℂ) - 1‖ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (1 - u1Cos u) := by
      rw [show (u1Cos ((k + 1) • u) : ℂ) - 1 = (((u1Cos ((k + 1) • u) - 1 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (by linarith [(abs_le.mp (abs_u1Cos_le_one ((k + 1) • u))).2])]
      induction u using QuotientAddGroup.induction_on with | H θ =>
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, u1Cos_coe, u1Cos_coe]
      exact one_sub_cos_nat_mul_le (k + 1) θ
    have hSplitExp : Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 2)) =
        Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 4)) * Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hSE : (((k + 1 : ℕ) : ℝ) ^ 2 * t / 4) * Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 4)) ≤ 1 := by
      have := Real.add_one_le_exp (((k + 1 : ℕ) : ℝ) ^ 2 * t / 4)
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; linarith
    have hK2 : Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 4)) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 / t := by
      rw [le_div_iff₀ ht]; linarith
    have hQle : Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 4)) ≤ q ^ (k + 1) := by
      rw [show q ^ (k + 1) = Real.exp (-((k + 1 : ℕ) : ℝ) * t / 4) from by
        dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hkSq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        nlinarith)
    have h1mc : 0 ≤ 1 - u1Cos u := by linarith [(abs_le.mp (abs_u1Cos_le_one u)).2]
    calc Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 2)) * ‖(u1Cos ((k + 1) • u) : ℂ) - 1‖
        ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 2)) * (((k + 1 : ℕ) : ℝ) ^ 2 * (1 - u1Cos u)) :=
          mul_le_mul_of_nonneg_left hCosBnd (Real.exp_pos _).le
      _ = (Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 4)) * ((k + 1 : ℕ) : ℝ) ^ 2) *
            Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2 * t / 4)) * (1 - u1Cos u) := by rw [hSplitExp]; ring
      _ ≤ (4 / t) * q ^ (k + 1) * (1 - u1Cos u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hK2 hQle (Real.exp_pos _).le (by positivity)) h1mc
  have hGeom : Summable (fun k : ℕ => (4 / t) * q ^ (k + 1) * (1 - u1Cos u)) := by
    have hG := (summable_geometric_of_lt_one hqPos.le hqLt1).comp_injective Nat.succ_injective
    exact (hG.mul_left (4 / t)).mul_right (1 - u1Cos u)
  have hSv : ∀ v : U1, Summable (fun k : ℕ => Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * (u1Cos ((k + 1) • v) : ℂ)) :=
    fun v => Summable.of_norm_bounded (summable_geometric_of_lt_one hqPos.le hqLt1) fun k => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, re_neg_sq_div_two_nat]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le (abs_u1Cos_le_one _)).trans ?_
      rw [show q ^ k = Real.exp (-(k : ℝ) * t / 4) from by dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by
        have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
          have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith
        nlinarith)
  have hDiff : hatVillainC β u - hatVillainC β 0 =
      2 * ∑' k : ℕ, Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * ((u1Cos ((k + 1) • u) : ℂ) - 1) := by
    rw [hatVillainC_eq_nat_sum hβ u, hatVillainC_eq_nat_sum hβ 0]
    rw [show (1 + 2 * ∑' k : ℕ, Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * (u1Cos ((k + 1) • u) : ℂ)) -
        (1 + 2 * ∑' k : ℕ, Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * (u1Cos ((k + 1) • (0 : U1)) : ℂ)) =
        2 * ((∑' k : ℕ, Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * (u1Cos ((k + 1) • u) : ℂ)) -
          (∑' k : ℕ, Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * (u1Cos ((k + 1) • (0 : U1)) : ℂ))) by ring,
      ← (hSv u).tsum_sub (hSv 0)]
    congr 1; refine tsum_congr fun k => ?_; simp [u1Cos_zero, mul_sub]
  have hDiffBnd : ‖hatVillainC β u - hatVillainC β 0‖ ≤ 2 * villainTailBound t * (1 - u1Cos u) := by
    rw [hDiff, norm_mul, Complex.norm_ofNat]
    have hSD : Summable (fun k : ℕ => Complex.exp (-(((k + 1 : ℕ) : ℂ) ^ 2) / (2 * β)) * ((u1Cos ((k + 1) • u) : ℂ) - 1)) :=
      Summable.of_norm_bounded hGeom hTermBound
    have hLe := (norm_tsum_le_tsum_norm hSD.norm).trans (Summable.tsum_le_tsum hTermBound hSD.norm hGeom)
    have hGeomVal : (∑' k : ℕ, (4 / t) * q ^ (k + 1) * (1 - u1Cos u)) ≤ villainTailBound t * (1 - u1Cos u) := by
      have hEq : (∑' k : ℕ, (4 / t) * q ^ (k + 1) * (1 - u1Cos u)) =
          (4 / t) * (q / (1 - q)) * (1 - u1Cos u) := by
        simp_rw [mul_assoc, tsum_mul_left, ← mul_assoc, tsum_mul_right, pow_succ', tsum_mul_left,
          tsum_geometric_of_lt_one hqPos.le hqLt1]; ring
      rw [hEq]; unfold villainTailBound
      have h1mc : 0 ≤ 1 - u1Cos u := by linarith [(abs_le.mp (abs_u1Cos_le_one u)).2]
      have hRat : (4 / t) * (q / (1 - q)) ≤ 4 / (t * (1 - q)) := by
        rw [show (4 / t) * (q / (1 - q)) = (4 * q) / (t * (1 - q)) by field_simp [ht.ne', (sub_pos.mpr hqLt1).ne']]
        exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg ht.le (sub_nonneg.mpr hqLt1.le))
      exact mul_le_mul_of_nonneg_right hRat h1mc
    linarith
  unfold etaVillainC
  rw [div_sub_one (Complex.slitPlane_ne_zero hSlit), norm_div]
  calc ‖hatVillainC β u - hatVillainC β 0‖ / ‖hatVillainC β 0‖
      ≤ (2 * villainTailBound t * (1 - u1Cos u)) / (1 / 2) :=
        div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (villainTailBound_pos ht).le)
          (by linarith [(abs_le.mp (abs_u1Cos_le_one u)).2])) hDiffBnd (by norm_num) hNorm0
    _ = 4 * villainTailBound t * (1 - u1Cos u) := by ring

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
