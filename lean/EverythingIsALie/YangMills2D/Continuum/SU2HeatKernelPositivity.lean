/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.HeatEquationOnSU2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Strict Positivity and Dirac-Delta Initial Condition of the 2D `SU(2)` Heat Kernel

Builds on `YangMills2DHeatEquationOnSU2` to establish the remaining fundamental properties of the
exact continuum Laplace–Beltrami heat kernel `heatKernel t U` on `SU(2) ≅ S³`:

1. **Unconditional strict positivity (`heatKernel_pos`):**
   `0 < heatKernel t U` for EVERY `t > 0` and EVERY `U : CompactSU 2`, proved for `t ∈ (0, 1]`
   on `θ ∈ (0, π)` via two-regime instanton pairing in the exact Poisson summation formula,
   extended to `θ = π` by continuity, to `t ∈ (0, 2]` on all of `SU(2)` via convolution doubling,
   and to all `t > 0` by semigroup induction.
2. **Exact character and mass integrals (`integral_heatKernel_mul_char`, `integral_heatKernel_one`):**
   `∫ K_t(U) χ_m(U) dμ(U) = (m + 1) exp(-t C₂(m/2))` and `∫ K_t(U) dμ(U) = 1`.
3. **Dirac-delta initial condition (`tendsto_heatKernel_integral_at_zero`):**
   `∫_{SU(2)} K_t(U) f(U) dμ(U) → f(1)` as `t → 0⁺` for EVERY continuous `f : CompactSU 2 → ℝ`.
4. **Master summary theorem (`yang_mills_2d_su2_heat_equation_master`).**
-/

namespace EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion MeasureTheory Filter _root_.Topology
noncomputable section

/-! ### 1. Unconditional Strict Positivity Everywhere on `SU(2)` -/

/-- Conjugation invariance of the 2D `SU(2)` heat kernel. -/
theorem heatKernel_conj (t : ℝ) (U V : CompactSU 2) :
    heatKernel t (V * U * V⁻¹) = heatKernel t U := by
  simp only [heatKernel, su2CharOnGroup_conj]

/-- Strict positivity at the identity element `1 ∈ SU(2)` for every `t > 0`. -/
theorem heatKernel_one_pos {t : ℝ} (ht : 0 < t) : 0 < heatKernel t 1 := by
  have hsum := hasSum_heatKernel ht 1
  rw [← hsum.tsum_eq]
  have h0 : 0 < ((0 : ℕ) + 1 : ℝ) * Real.exp (-t * su2Casimir 0) * su2CharOnGroup 0 1 := by
    simp [su2Casimir, su2CharOnGroup_one_unit]
  exact lt_of_lt_of_le h0 <| hsum.summable.le_tsum 0 fun n _ => by
    rw [su2CharOnGroup_one_unit]; positivity

private lemma heatKernel_torus_pos_of_le_one {t θ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) : 0 < heatKernel t (su2Torus θ) := by
  rw [heatKernel_poisson_summation ht hθ0 hθπ]
  have hpref : 0 < Real.exp (t / 4) * (2 * Real.sqrt Real.pi / (t ^ (3 / 2 : ℝ) * Real.sin θ)) := by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hrp : 0 < t ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    positivity
  refine mul_pos hpref ?_
  let g : ℝ → ℝ := fun u => u * Real.exp (-(u ^ 2) / t)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g ((1 - 2 * u ^ 2 / t) * Real.exp (-(u ^ 2) / t)) u := fun u => by
    have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2) / t) (-(2 * u) / t) u := by
      simpa using ((hasDerivAt_pow 2 u).neg).div_const t
    have h := (hasDerivAt_id u).mul hsq.exp
    have hval : 1 * Real.exp (-(u ^ 2) / t) + u * (Real.exp (-(u ^ 2) / t) * (-(2 * u) / t)) =
        (1 - 2 * u ^ 2 / t) * Real.exp (-(u ^ 2) / t) := by ring
    exact hval ▸ h
  have hg_odd : ∀ u : ℝ, g (-u) = -g u := fun u => by simp [g]
  let f : ℤ → ℝ := fun k => g (θ + 2 * Real.pi * (k : ℝ))
  have hsf : Summable f := summable_instanton_terms ht θ
  change 0 < ∑' k : ℤ, f k
  by_cases hhalf : Real.pi / 2 ≤ θ
  · -- Regime `π / 2 ≤ θ < π`: `g` is strictly decreasing on `[π / 2, ∞)`, pair `k = n` with `-(n + 1)`.
    have hanti : StrictAntiOn g (Set.Ici (Real.pi / 2)) :=
      strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt) fun u hu => by
          rw [interior_Ici] at hu
          rw [(hg_deriv u).deriv]
          have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
          have hu1 : (3 / 2 : ℝ) < u := by linarith [show Real.pi / 2 < u from hu]
          have hu2 : (9 / 4 : ℝ) < u ^ 2 := by nlinarith
          have hdiv : (1 : ℝ) < 2 * u ^ 2 / t := by rw [lt_div_iff₀ ht]; nlinarith
          exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
    let ePair : ℕ × Bool ≃ ℤ :=
      { toFun := fun p => if p.2 then (p.1 : ℤ) else -((p.1 + 1 : ℕ) : ℤ)
        invFun := fun k => match k with
          | Int.ofNat n => (n, true)
          | Int.negSucc n => (n, false)
        left_inv := fun ⟨n, b⟩ => by cases b <;> rfl
        right_inv := fun k => by cases k <;> rfl }
    have hsP : Summable (f ∘ ePair) := ePair.summable_iff.mpr hsf
    have hpair_term : ∀ n : ℕ, f (ePair (n, true)) + f (ePair (n, false)) =
        g (2 * Real.pi * (n : ℝ) + θ) - g (2 * Real.pi * ((n : ℝ) + 1) - θ) := fun n => by
      simp only [f, ePair, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      have hneg : θ + 2 * Real.pi * -((n : ℝ) + 1) = -(2 * Real.pi * ((n : ℝ) + 1) - θ) := by ring
      rw [hneg, hg_odd, add_comm θ]; ring
    have hpair_eq : (∑' k : ℤ, f k) =
        ∑' n : ℕ, (g (2 * Real.pi * (n : ℝ) + θ) - g (2 * Real.pi * ((n : ℝ) + 1) - θ)) := by
      rw [← ePair.tsum_eq]
      change (∑' p : ℕ × Bool, (f ∘ ePair) p) = _
      rw [hsP.tsum_prod' (fun n => hsP.comp_injective (Prod.mk_right_injective n))]
      refine tsum_congr fun n => ?_
      rw [tsum_fintype, Fintype.sum_bool]
      exact hpair_term n
    have hterm_pos : ∀ n : ℕ, 0 < g (2 * Real.pi * (n : ℝ) + θ) - g (2 * Real.pi * ((n : ℝ) + 1) - θ) := fun n => by
      have h1 : Real.pi / 2 ≤ 2 * Real.pi * (n : ℝ) + θ := by
        nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) n]
      have h2 : 2 * Real.pi * (n : ℝ) + θ < 2 * Real.pi * ((n : ℝ) + 1) - θ := by linarith
      exact sub_pos.mpr (hanti h1 (h1.trans h2.le) h2)
    have hs_diff : Summable (fun n : ℕ => g (2 * Real.pi * (n : ℝ) + θ) - g (2 * Real.pi * ((n : ℝ) + 1) - θ)) := by
      have hpos := hsP.comp_injective (i := fun n : ℕ => (n, true)) (fun _ _ h => by simpa using h)
      have hneg := hsP.comp_injective (i := fun n : ℕ => (n, false)) (fun _ _ h => by simpa using h)
      exact (hpos.add hneg).congr hpair_term
    rw [hpair_eq]
    exact lt_of_lt_of_le (hterm_pos 0) (hs_diff.le_tsum 0 fun n _ => (hterm_pos n).le)
  · -- Regime `0 < θ < π / 2`: keep `k = 0`, pair `k = +(n + 1)` with `-(n + 1)` and bound via MVT.
    push Not at hhalf
    let eInt : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ :=
      { toFun := fun o => match o with
          | Sum.inl (Sum.inl ()) => 0
          | Sum.inl (Sum.inr n) => (n + 1 : ℕ)
          | Sum.inr n => -((n + 1 : ℕ) : ℤ)
        invFun := fun m => match m with
          | Int.ofNat 0 => Sum.inl (Sum.inl ())
          | Int.ofNat (n + 1) => Sum.inl (Sum.inr n)
          | Int.negSucc n => Sum.inr n
        left_inv := fun o => by rcases o with (⟨⟩ | n) | n <;> rfl
        right_inv := fun m => by rcases m with (_ | n) | n <;> rfl }
    have hs1 : Summable (f ∘ eInt) := eInt.summable_iff.mpr hsf
    have hsL : Summable ((f ∘ eInt) ∘ Sum.inl) := hs1.comp_injective Sum.inl_injective
    have hsR : Summable ((f ∘ eInt) ∘ Sum.inr) := hs1.comp_injective Sum.inr_injective
    have hsL1 : Summable (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inl) := hsL.comp_injective Sum.inl_injective
    have hsL2 : Summable (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inr) := hsL.comp_injective Sum.inr_injective
    have hterm_sym : ∀ n : ℕ,
        (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inr) n + ((f ∘ eInt) ∘ Sum.inr) n =
          -(g (2 * Real.pi * ((n : ℝ) + 1) - θ) - g (2 * Real.pi * ((n : ℝ) + 1) + θ)) := fun n => by
      simp only [Function.comp_apply, f, eInt, Equiv.coe_fn_mk]
      push_cast
      have hneg : θ + 2 * Real.pi * -((n : ℝ) + 1) = -(2 * Real.pi * ((n : ℝ) + 1) - θ) := by ring
      rw [hneg, hg_odd, add_comm θ]; ring
    have hsplit : (∑' k : ℤ, f k) =
        g θ - ∑' n : ℕ, (g (2 * Real.pi * ((n : ℝ) + 1) - θ) - g (2 * Real.pi * ((n : ℝ) + 1) + θ)) := by
      have hsum_pair : (∑' n : ℕ, (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inr) n) +
          (∑' n : ℕ, ((f ∘ eInt) ∘ Sum.inr) n) =
          -(∑' n : ℕ, (g (2 * Real.pi * ((n : ℝ) + 1) - θ) - g (2 * Real.pi * ((n : ℝ) + 1) + θ))) := by
        rw [← hsL2.tsum_add hsR, ← tsum_neg]
        exact tsum_congr hterm_sym
      have hf0 : (∑' u : Unit, (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inl) u) = g θ := by
        rw [tsum_fintype, Fintype.sum_unique]
        simp [f, eInt]
      rw [← eInt.tsum_eq]
      change (∑' c : (Unit ⊕ ℕ) ⊕ ℕ, (f ∘ eInt) c) = _
      rw [hsL.tsum_sum hsR]
      change (∑' x : Unit ⊕ ℕ, ((f ∘ eInt) ∘ Sum.inl) x) + _ = _
      rw [hsL1.tsum_sum hsL2]
      change (∑' u : Unit, (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inl) u) +
          (∑' n : ℕ, (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inr) n) +
          (∑' n : ℕ, ((f ∘ eInt) ∘ Sum.inr) n) = _
      rw [hf0, add_assoc, hsum_pair]; ring
    let q : ℝ := Real.exp (-3 * Real.pi ^ 2)
    have hq_pos : 0 < q := Real.exp_pos _
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hq_lt : q < 1 / 2 := by
      have h1 : (2 : ℝ) < Real.exp (3 * Real.pi ^ 2) := by
        have := Real.add_one_le_exp (3 * Real.pi ^ 2); nlinarith
      rw [show q = 1 / Real.exp (3 * Real.pi ^ 2) by simp [q, Real.exp_neg, one_div],
        div_lt_div_iff₀ (Real.exp_pos _) zero_lt_two]; linarith
    have hexp7 : Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2) < 1 / 16 := by
      have h7 : (7 : ℝ) < (7 / 8 : ℝ) * Real.pi ^ 2 := by nlinarith
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 7) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
      have h16 : (16 : ℝ) < Real.exp ((7 / 8 : ℝ) * Real.pi ^ 2) := by
        linarith [Real.exp_lt_exp.mpr h7]
      rw [show -(7 / 8 : ℝ) * Real.pi ^ 2 = -((7 / 8 : ℝ) * Real.pi ^ 2) by ring,
        Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
    have hterm_le : ∀ n : ℕ,
        g (2 * Real.pi * ((n : ℝ) + 1) - θ) - g (2 * Real.pi * ((n : ℝ) + 1) + θ) ≤
          (8 * g θ * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2)) * q ^ n := fun n => by
      set a : ℝ := 2 * Real.pi * ((n : ℝ) + 1) - θ
      set b : ℝ := 2 * Real.pi * ((n : ℝ) + 1) + θ
      have hab : a < b := by dsimp only [a, b]; linarith
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun x => (1 - 2 * x ^ 2 / t) * Real.exp (-(x ^ 2) / t)) hab
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => hg_deriv x)
      have hdiff : g a - g b = (2 * c ^ 2 / t - 1) * Real.exp (-(c ^ 2) / t) * (2 * θ) := by
        have hba : b - a = 2 * θ := by dsimp only [a, b]; ring
        rw [hba, eq_div_iff (by positivity : (2 * θ : ℝ) ≠ 0)] at hslope
        linarith
      have hstep1 : g a - g b ≤ 8 * θ * Real.exp (-(c ^ 2) / (2 * t)) := by
        rw [hdiff]
        have hze : (c ^ 2 / (2 * t)) * Real.exp (-(c ^ 2) / (2 * t)) ≤ 1 := by
          have := Real.add_one_le_exp (c ^ 2 / (2 * t))
          rw [show -(c ^ 2) / (2 * t) = -(c ^ 2 / (2 * t)) by ring, Real.exp_neg,
            mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        have hexp_s : Real.exp (-(c ^ 2) / t) =
            Real.exp (-(c ^ 2) / (2 * t)) * Real.exp (-(c ^ 2) / (2 * t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_s]
        have hpos1 : (2 * c ^ 2 / t - 1) * Real.exp (-(c ^ 2) / (2 * t)) ≤ 4 := by
          have hle : 2 * c ^ 2 / t - 1 ≤ 4 * (c ^ 2 / (2 * t)) := by ring_nf; linarith
          calc (2 * c ^ 2 / t - 1) * Real.exp (-(c ^ 2) / (2 * t))
              ≤ (4 * (c ^ 2 / (2 * t))) * Real.exp (-(c ^ 2) / (2 * t)) :=
                mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
            _ = 4 * ((c ^ 2 / (2 * t)) * Real.exp (-(c ^ 2) / (2 * t))) := by ring
            _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hze (by norm_num)
            _ = 4 := by ring
        calc (2 * c ^ 2 / t - 1) * (Real.exp (-(c ^ 2) / (2 * t)) * Real.exp (-(c ^ 2) / (2 * t))) * (2 * θ)
            = ((2 * c ^ 2 / t - 1) * Real.exp (-(c ^ 2) / (2 * t))) * (2 * θ * Real.exp (-(c ^ 2) / (2 * t))) := by ring
          _ ≤ 4 * (2 * θ * Real.exp (-(c ^ 2) / (2 * t))) :=
            mul_le_mul_of_nonneg_right hpos1 (by positivity)
          _ = 8 * θ * Real.exp (-(c ^ 2) / (2 * t)) := by ring
      have hc_lb : (3 / 2 : ℝ) * Real.pi + 2 * Real.pi * (n : ℝ) ≤ c := by
        have : (3 / 2 : ℝ) * Real.pi + 2 * Real.pi * (n : ℝ) ≤ a := by dsimp only [a]; linarith
        exact this.trans hc.1.le
      have hc2_lb : (9 / 4 : ℝ) * Real.pi ^ 2 + 6 * Real.pi ^ 2 * (n : ℝ) ≤ c ^ 2 := by
        have hsq : ((3 / 2 : ℝ) * Real.pi + 2 * Real.pi * (n : ℝ)) ^ 2 ≤ c ^ 2 :=
          pow_le_pow_left₀ (by positivity) hc_lb 2
        nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ))]
      have hθ2 : θ ^ 2 ≤ (1 / 4 : ℝ) * Real.pi ^ 2 := by nlinarith [Real.pi_pos]
      have hexp_c : Real.exp (-(c ^ 2) / (2 * t)) ≤
          Real.exp (-(θ ^ 2) / t) * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2) * q ^ n := by
        rw [show q ^ n = Real.exp ((n : ℝ) * (-3 * Real.pi ^ 2)) by simp only [q, Real.exp_nat_mul],
          ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : (9 / 8 : ℝ) * Real.pi ^ 2 / t + 3 * Real.pi ^ 2 * (n : ℝ) / t ≤ c ^ 2 / (2 * t) := by
          rw [← add_div, div_le_div_iff₀ ht (by positivity : (0 : ℝ) < 2 * t)]; nlinarith
        have h2 : θ ^ 2 / t ≤ (2 / 8 : ℝ) * Real.pi ^ 2 / t := div_le_div_of_nonneg_right (by linarith) ht.le
        have h3 : (7 / 8 : ℝ) * Real.pi ^ 2 ≤ (7 / 8 : ℝ) * Real.pi ^ 2 / t :=
          (le_div_iff₀ ht).mpr (by nlinarith [sq_nonneg Real.pi])
        have h4 : 3 * Real.pi ^ 2 * (n : ℝ) ≤ 3 * Real.pi ^ 2 * (n : ℝ) / t :=
          (le_div_iff₀ ht).mpr (mul_le_of_le_one_right (by positivity) ht1)
        rw [neg_div, neg_div]
        linarith [show (9 / 8 : ℝ) * Real.pi ^ 2 / t = (2 / 8 : ℝ) * Real.pi ^ 2 / t + (7 / 8 : ℝ) * Real.pi ^ 2 / t by ring]
      calc g a - g b ≤ 8 * θ * Real.exp (-(c ^ 2) / (2 * t)) := hstep1
        _ ≤ 8 * θ * (Real.exp (-(θ ^ 2) / t) * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2) * q ^ n) :=
          mul_le_mul_of_nonneg_left hexp_c (by positivity)
        _ = 8 * g θ * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2) * q ^ n := by simp only [g]; ring
    have hs_tail : Summable (fun n : ℕ => g (2 * Real.pi * ((n : ℝ) + 1) - θ) - g (2 * Real.pi * ((n : ℝ) + 1) + θ)) :=
      (hsL2.add hsR).neg.congr fun n => by simp only [hterm_sym n, neg_neg]
    have hgeom := (summable_geometric_of_lt_one hq_pos.le (by linarith : q < 1)).mul_left
      (8 * g θ * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2))
    have htail_le : (∑' n : ℕ, (g (2 * Real.pi * ((n : ℝ) + 1) - θ) - g (2 * Real.pi * ((n : ℝ) + 1) + θ))) < g θ := by
      have hgθ_pos : 0 < g θ := mul_pos hθ0 (Real.exp_pos _)
      calc (∑' n : ℕ, (g (2 * Real.pi * ((n : ℝ) + 1) - θ) - g (2 * Real.pi * ((n : ℝ) + 1) + θ)))
          ≤ ∑' n : ℕ, (8 * g θ * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2)) * q ^ n :=
            hs_tail.tsum_le_tsum hterm_le hgeom
        _ = (8 * g θ * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2)) * (1 - q)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le (by linarith : q < 1)]
        _ ≤ (8 * g θ * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2)) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        _ = 16 * g θ * Real.exp (-(7 / 8 : ℝ) * Real.pi ^ 2) := by ring
        _ < 16 * g θ * (1 / 16) := mul_lt_mul_of_pos_left hexp7 (by positivity)
        _ = g θ := by ring
    rw [hsplit]; linarith

private lemma heatKernel_nonneg_of_le_one {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (U : CompactSU 2) :
    0 ≤ heatKernel t U := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  set θ : ℝ := Real.arccos (U.1 0 0).re
  rw [← heatKernel_conj t U h, hh]
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  rcases hθ0.eq_or_lt with h0 | h0pos
  · rw [← h0, su2Torus_zero]; exact (heatKernel_one_pos ht).le
  · rcases hθπ.eq_or_lt with hpi | hpipos
    · rw [hpi]
      have hcont : Continuous (fun x : ℝ => heatKernel t (su2Torus x)) :=
        (continuous_heatKernel ht).comp continuous_su2Torus_map
      have htend : Tendsto (fun x : ℝ => heatKernel t (su2Torus x))
          (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhds (heatKernel t (su2Torus Real.pi))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hmem : Set.Ioo (0 : ℝ) Real.pi ∈ nhdsWithin Real.pi (Set.Iio Real.pi) :=
        Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds Real.pi_pos)) self_mem_nhdsWithin
      exact ge_of_tendsto htend (Filter.eventually_of_mem hmem fun x hx =>
        (heatKernel_torus_pos_of_le_one ht ht1 hx.1 hx.2).le)
    · exact (heatKernel_torus_pos_of_le_one ht ht1 h0pos hpipos).le

private lemma heatKernel_pos_of_le_two {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 2) (U : CompactSU 2) :
    0 < heatKernel t U := by
  set s : ℝ := t / 2
  have hs : 0 < s := half_pos ht
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  rw [show t = s + s by dsimp only [s]; ring, ← su2Conv_heatKernel hs hs U]
  have hcont : Continuous (fun V : CompactSU 2 => heatKernel s (U * V⁻¹) * heatKernel s V) :=
    ((continuous_heatKernel hs).comp (continuous_const.mul continuous_inv)).mul (continuous_heatKernel hs)
  have hnn : 0 ≤ fun V : CompactSU 2 => heatKernel s (U * V⁻¹) * heatKernel s V := fun V =>
    mul_nonneg (heatKernel_nonneg_of_le_one hs hs1 _) (heatKernel_nonneg_of_le_one hs hs1 _)
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  set θ : ℝ := Real.arccos (U.1 0 0).re
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθπ : θ ≤ Real.pi := Real.arccos_le_pi _
  have hwitness : ∃ V₀ : CompactSU 2, heatKernel s (U * V₀⁻¹) * heatKernel s V₀ ≠ 0 := by
    by_cases hpi : θ = Real.pi
    · refine ⟨h⁻¹ * su2Torus (Real.pi / 2) * h, ne_of_gt (mul_pos ?_ ?_)⟩
      · have hinv : (su2Torus (Real.pi / 2))⁻¹ = su2Torus (-(Real.pi / 2)) :=
          inv_eq_of_mul_eq_one_right (by rw [← su2Torus_add, add_neg_cancel, su2Torus_zero])
        have hconj1 : h * (U * (h⁻¹ * su2Torus (Real.pi / 2) * h)⁻¹) * h⁻¹ = su2Torus (Real.pi / 2) := by
          calc h * (U * (h⁻¹ * su2Torus (Real.pi / 2) * h)⁻¹) * h⁻¹
              = (h * U * h⁻¹) * (su2Torus (Real.pi / 2))⁻¹ := by group
            _ = su2Torus Real.pi * su2Torus (-(Real.pi / 2)) := by rw [hh, hpi, hinv]
            _ = su2Torus (Real.pi / 2) := by rw [← su2Torus_add]; congr 1; ring
        rw [← heatKernel_conj s _ h, hconj1]
        exact heatKernel_torus_pos_of_le_one hs hs1 (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
      · have hconj2 : h * (h⁻¹ * su2Torus (Real.pi / 2) * h) * h⁻¹ = su2Torus (Real.pi / 2) := by group
        rw [← heatKernel_conj s _ h, hconj2]
        exact heatKernel_torus_pos_of_le_one hs hs1 (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
    · refine ⟨1, ne_of_gt (mul_pos ?_ (heatKernel_one_pos hs))⟩
      rw [inv_one, mul_one, ← heatKernel_conj s U h, hh]
      rcases hθ0.eq_or_lt with h0 | h0pos
      · rw [← h0, su2Torus_zero]; exact heatKernel_one_pos hs
      · exact heatKernel_torus_pos_of_le_one hs hs1 h0pos (lt_of_le_of_ne hθπ hpi)
  obtain ⟨V₀, hV₀⟩ := hwitness
  exact integral_pos_of_integrable_nonneg_nonzero hcont
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hnn hV₀

/-- **Unconditional Strict Positivity of the 2D `SU(2)` Heat Kernel:**
`0 < heatKernel t U` for EVERY `t > 0` and EVERY `U ∈ CompactSU 2`. -/
theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (U : CompactSU 2) : 0 < heatKernel t U := by
  have hpow : ∀ k : ℕ, ∀ s : ℝ, 0 < s → s ≤ (2 : ℝ) ^ k → ∀ W : CompactSU 2, 0 < heatKernel s W := by
    intro k; induction k with
    | zero => intro s hs hs1 W; exact heatKernel_pos_of_le_two hs (by linarith [pow_zero (2 : ℝ)]) W
    | succ k ih =>
      intro s hs hsk W
      have hs2 : 0 < s / 2 := half_pos hs
      have hs2k : s / 2 ≤ (2 : ℝ) ^ k := by rw [pow_succ] at hsk; linarith
      rw [show s = s / 2 + s / 2 by ring, ← su2Conv_heatKernel hs2 hs2 W]
      have hcont : Continuous (fun V : CompactSU 2 => heatKernel (s / 2) (W * V⁻¹) * heatKernel (s / 2) V) :=
        ((continuous_heatKernel hs2).comp (continuous_const.mul continuous_inv)).mul (continuous_heatKernel hs2)
      exact integral_pos_of_integrable_nonneg_nonzero (x := (1 : CompactSU 2)) hcont
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun V => mul_nonneg (ih (s / 2) hs2 hs2k _).le (ih (s / 2) hs2 hs2k _).le)
        (mul_pos (ih (s / 2) hs2 hs2k _) (ih (s / 2) hs2 hs2k _)).ne'
  obtain ⟨k, hk⟩ := exists_nat_gt t
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  exact hpow k t ht (hk.le.trans hk_le) U

/-! ### 2. Exact Character Integrals and Dirac-Delta Initial Condition as `t → 0⁺` -/

/-- Exact character integral against the heat kernel:
`∫ K_t(U) χ_m(U) dμ(U) = (m + 1) exp(-t C₂(m/2))`. -/
theorem integral_heatKernel_mul_char {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∫ U, heatKernel t U * su2CharOnGroup m U ∂su2HaarMeasure =
      ((m : ℝ) + 1) * Real.exp (-t * su2Casimir m) := by
  let F : ℕ → CompactSU 2 → ℝ := fun n U =>
    ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * su2CharOnGroup n U * su2CharOnGroup m U
  have hF_int : ∀ n, Integrable (F n) su2HaarMeasure := fun n =>
    (((continuous_const.mul (continuous_su2CharOnGroup n)).mul (continuous_su2CharOnGroup m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hhi := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
      calc ∫ U, ‖F n U‖ ∂su2HaarMeasure
          ≤ ∫ _U, ((m : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n)) ∂su2HaarMeasure :=
            integral_mono (hF_int n).norm (integrable_const _) fun U => by
              simp only [F, Real.norm_eq_abs, abs_mul,
                abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), abs_of_pos (Real.exp_pos _)]
              have hch : |su2CharOnGroup n U| * |su2CharOnGroup m U| ≤ ((n : ℝ) + 1) * ((m : ℝ) + 1) :=
                mul_le_mul (abs_su2CharOnGroup_le n U) (abs_su2CharOnGroup_le m U) (abs_nonneg _) (by positivity)
              calc ((n : ℝ) + 1) * Real.exp (-t * su2Casimir n) * |su2CharOnGroup n U| * |su2CharOnGroup m U|
                  = (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n)) * (|su2CharOnGroup n U| * |su2CharOnGroup m U|) := by ring
                _ ≤ (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n)) * (((n : ℝ) + 1) * ((m : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hch (by positivity)
                _ = ((m : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n)) := by ring
        _ = ((m : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * Real.exp (-t * su2Casimir n)) := by simp)
      ((summable_sq_weight_heatKernel ht).mul_left _)
  rw [show (∫ U, ∑' n, F n U ∂su2HaarMeasure) = ∫ U, heatKernel t U * su2CharOnGroup m U ∂su2HaarMeasure from
    integral_congr_ae (Filter.Eventually.of_forall fun U => ((hasSum_heatKernel ht U).mul_right _).tsum_eq)] at hhi
  have heval : ∀ n : ℕ, (if n = m then ((m : ℝ) + 1) * Real.exp (-t * su2Casimir m) else 0) =
      ∫ U, F n U ∂su2HaarMeasure := fun n => by
    symm
    rw [show F n = fun U => (((n : ℝ) + 1) * Real.exp (-t * su2Casimir n)) *
        (su2CharOnGroup n U * su2CharOnGroup m U) from funext fun U => by simp only [F]; ring,
      integral_const_mul, integral_su2CharOnGroup_mul]
    split_ifs with hnm
    · subst hnm; ring
    · ring
  exact (hhi.congr_fun heval).unique (hasSum_ite_eq m _)

/-- Total Haar mass normalization: `∫ K_t(U) dμ(U) = 1` for every `t > 0`. -/
theorem integral_heatKernel_one {t : ℝ} (ht : 0 < t) :
    ∫ U, heatKernel t U ∂su2HaarMeasure = 1 := by
  have h := integral_heatKernel_mul_char ht 0
  simpa [su2CharOnGroup_zero, su2Casimir] using h

private lemma tendsto_heatKernel_integral_classFn {f : CompactSU 2 → ℝ}
    (hf : Continuous f) (hconj : ∀ U V : CompactSU 2, f (V * U * V⁻¹) = f U) :
    Tendsto (fun t : ℝ => ∫ U, heatKernel t U * f U ∂su2HaarMeasure)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 1)) := by
  have hchar : ∀ m : ℕ, Tendsto (fun t : ℝ => ∫ U, heatKernel t U * su2CharOnGroup m U ∂su2HaarMeasure)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (su2CharOnGroup m 1)) := fun m => by
    have hcont : Continuous (fun t : ℝ => ((m : ℝ) + 1) * Real.exp (-t * su2Casimir m)) := by fun_prop
    have h0 : ((m : ℝ) + 1) * Real.exp (-(0 : ℝ) * su2Casimir m) = su2CharOnGroup m 1 := by
      simp [su2CharOnGroup_one_unit]
    refine (h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (integral_heatKernel_mul_char ht m).symm
  have hpow : ∀ (d m : ℕ), Tendsto
      (fun t : ℝ => ∫ U, heatKernel t U * (su2CharOnGroup m U * (su2CharOnGroup 1 U) ^ d) ∂su2HaarMeasure)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (su2CharOnGroup m 1 * (su2CharOnGroup 1 1) ^ d)) := by
    intro d; induction d with
    | zero => intro m; simpa using hchar m
    | succ d ih =>
      intro m
      have heq_fn : ∀ t : ℝ, 0 < t →
          ∫ U, heatKernel t U * (su2CharOnGroup m U * (su2CharOnGroup 1 U) ^ (d + 1)) ∂su2HaarMeasure =
            ∑ k ∈ Finset.range (min m 1 + 1),
              ∫ U, heatKernel t U * (su2CharOnGroup (m + 1 - 2 * k) U * (su2CharOnGroup 1 U) ^ d) ∂su2HaarMeasure :=
        fun t ht => by
          have hrew : (fun U : CompactSU 2 => heatKernel t U * (su2CharOnGroup m U * (su2CharOnGroup 1 U) ^ (d + 1))) =
              fun U => ∑ k ∈ Finset.range (min m 1 + 1),
                heatKernel t U * (su2CharOnGroup (m + 1 - 2 * k) U * (su2CharOnGroup 1 U) ^ d) := funext fun U => by
            rw [pow_succ', ← mul_assoc (su2CharOnGroup m U), su2CharOnGroup_mul_clebschGordan,
              Finset.sum_mul, Finset.mul_sum]
          rw [hrew, integral_finsetSum (f := fun k U =>
            heatKernel t U * (su2CharOnGroup (m + 1 - 2 * k) U * (su2CharOnGroup 1 U) ^ d)) _ fun k _ =>
            ((continuous_heatKernel ht).mul ((continuous_su2CharOnGroup _).mul
              ((continuous_su2CharOnGroup 1).pow d))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)]
      have htarget : su2CharOnGroup m 1 * (su2CharOnGroup 1 1) ^ (d + 1) =
          ∑ k ∈ Finset.range (min m 1 + 1), su2CharOnGroup (m + 1 - 2 * k) 1 * (su2CharOnGroup 1 1) ^ d := by
        rw [pow_succ', ← mul_assoc (su2CharOnGroup m 1), su2CharOnGroup_mul_clebschGordan, Finset.sum_mul]
      rw [htarget]
      exact (tendsto_finsetSum _ fun k _ => ih (m + 1 - 2 * k)).congr' <|
        Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => (heq_fn t ht).symm
  have hpoly : ∀ P : Polynomial ℝ, Tendsto
      (fun t : ℝ => ∫ U, heatKernel t U * P.eval (su2CharOnGroup 1 U) ∂su2HaarMeasure)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (P.eval (su2CharOnGroup 1 1))) := by
    intro P; induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add]
      refine (hp.add hq).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hip : Integrable (fun U => heatKernel t U * p.eval (su2CharOnGroup 1 U)) su2HaarMeasure :=
        ((continuous_heatKernel ht).mul (p.continuous.comp (continuous_su2CharOnGroup 1))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hiq : Integrable (fun U => heatKernel t U * q.eval (su2CharOnGroup 1 U)) su2HaarMeasure :=
        ((continuous_heatKernel ht).mul (q.continuous.comp (continuous_su2CharOnGroup 1))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← integral_add hip hiq]; exact integral_congr_ae (Eventually.of_forall fun U => by ring)
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial]
      have hlim := (hpow n 0).const_mul a
      simp only [su2CharOnGroup_zero, one_mul] at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun U => by ring)
  let F : ℝ → ℝ := fun x => f (su2Torus (Real.arccos (x / 2)))
  have hF_cont : ContinuousOn F (Set.Icc (-2 : ℝ) 2) :=
    (hf.comp (continuous_su2Torus_map.comp (Real.continuous_arccos.comp (continuous_id.div_const 2)))).continuousOn
  have hF_eq : ∀ U : CompactSU 2, F (su2CharOnGroup 1 U) = f U := fun U => by
    obtain ⟨k, hk⟩ := su2_exists_conj_torus U; set θ := Real.arccos (U.1 0 0).re
    have h1 : su2CharOnGroup 1 U = 2 * Real.cos θ := by rw [← su2CharOnGroup_conj 1 U k, hk, su2CharOnGroup_torus_one]
    rw [h1, ← hconj U k, hk]; simp only [F]
    rw [show 2 * Real.cos θ / 2 = Real.cos θ by ring, Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _)]
  have hmem : ∀ U : CompactSU 2, su2CharOnGroup 1 U ∈ Set.Icc (-2 : ℝ) 2 := fun U =>
    abs_le.mp (by have := abs_su2CharOnGroup_le 1 U; norm_num at this; exact this)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-2 : ℝ) 2 F hF_cont (ε / 3) (by positivity)
  have hP_bd : ∀ U : CompactSU 2, |f U - P.eval (su2CharOnGroup 1 U)| ≤ ε / 3 := fun U => by
    rw [← hF_eq U, abs_sub_comm]; exact (hP (su2CharOnGroup 1 U) (hmem U)).le
  filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.mp (hpoly P)) (ε / 3) (by positivity)] with t ht hPt
  rw [Real.dist_eq] at hPt ⊢
  have hif : Integrable (fun U => heatKernel t U * f U) su2HaarMeasure :=
    ((continuous_heatKernel ht).mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiP : Integrable (fun U => heatKernel t U * P.eval (su2CharOnGroup 1 U)) su2HaarMeasure :=
    ((continuous_heatKernel ht).mul (P.continuous.comp (continuous_su2CharOnGroup 1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_le : |∫ U, heatKernel t U * f U ∂su2HaarMeasure -
      ∫ U, heatKernel t U * P.eval (su2CharOnGroup 1 U) ∂su2HaarMeasure| ≤ ε / 3 := by
    rw [← integral_sub hif hiP]
    calc |∫ U, (heatKernel t U * f U - heatKernel t U * P.eval (su2CharOnGroup 1 U)) ∂su2HaarMeasure|
        = ‖∫ U, (heatKernel t U * f U - heatKernel t U * P.eval (su2CharOnGroup 1 U)) ∂su2HaarMeasure‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ U, ‖heatKernel t U * f U - heatKernel t U * P.eval (su2CharOnGroup 1 U)‖ ∂su2HaarMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ U, heatKernel t U * (ε / 3) ∂su2HaarMeasure :=
          integral_mono (hif.sub hiP).norm
            (((continuous_heatKernel ht).mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)) fun U => by
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (heatKernel_pos ht U)]
            exact mul_le_mul_of_nonneg_left (hP_bd U) (heatKernel_pos ht U).le
      _ = ε / 3 := by rw [integral_mul_const, integral_heatKernel_one ht, one_mul]
  have htri : |∫ U, heatKernel t U * f U ∂su2HaarMeasure - f 1| ≤
      |∫ U, heatKernel t U * f U ∂su2HaarMeasure - ∫ U, heatKernel t U * P.eval (su2CharOnGroup 1 U) ∂su2HaarMeasure| +
      |∫ U, heatKernel t U * P.eval (su2CharOnGroup 1 U) ∂su2HaarMeasure - P.eval (su2CharOnGroup 1 1)| +
      |P.eval (su2CharOnGroup 1 1) - f 1| := by
    have h1 := abs_sub_le (∫ U, heatKernel t U * f U ∂su2HaarMeasure)
      (∫ U, heatKernel t U * P.eval (su2CharOnGroup 1 U) ∂su2HaarMeasure) (f 1)
    have h2 := abs_sub_le (∫ U, heatKernel t U * P.eval (su2CharOnGroup 1 U) ∂su2HaarMeasure)
      (P.eval (su2CharOnGroup 1 1)) (f 1)
    linarith
  have h1bd : |P.eval (su2CharOnGroup 1 1) - f 1| ≤ ε / 3 := by rw [abs_sub_comm]; exact hP_bd 1
  linarith

/-- **Dirac-Delta Initial Condition on `SU(2)`:**
for EVERY continuous function `f : CompactSU 2 → ℝ`,
`lim_{t → 0⁺} ∫_{SU(2)} K_t(U) f(U) dμ(U) = f(1)`. -/
theorem tendsto_heatKernel_integral_at_zero {f : CompactSU 2 → ℝ} (hf : Continuous f) :
    Tendsto (fun t : ℝ => ∫ U, heatKernel t U * f U ∂su2HaarMeasure)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 1)) := by
  let favg : CompactSU 2 → ℝ := fun U => ∫ V, f (V * U * V⁻¹) ∂su2HaarMeasure
  have hfavg_cont : Continuous favg := by
    have hF : Continuous (fun p : CompactSU 2 × CompactSU 2 => f (p.2 * p.1 * p.2⁻¹)) :=
      hf.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const _) ?_
    · intro U; exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro U; exact Eventually.of_forall fun V => hM (U, V) (Set.mem_univ _)
    · exact Eventually.of_forall fun V => hf.comp ((continuous_const.mul continuous_id).mul continuous_const)
  have hfavg_conj : ∀ U W : CompactSU 2, favg (W * U * W⁻¹) = favg U := fun U W => by
    simp only [favg]
    rw [← integral_mul_right_eq_self (μ := su2HaarMeasure) (fun V => f (V * (W * U * W⁻¹) * V⁻¹)) W⁻¹]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    dsimp only; congr 1
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel_left]
    simp only [mul_assoc, inv_mul_cancel_left]
  have hfavg_one : favg 1 = f 1 := by
    simp only [favg, mul_one, mul_inv_cancel, integral_const]; simp
  have hint_eq : ∀ t : ℝ, 0 < t →
      ∫ U, heatKernel t U * favg U ∂su2HaarMeasure = ∫ U, heatKernel t U * f U ∂su2HaarMeasure := fun t ht => by
    have hswap : ∫ U, (∫ V, heatKernel t U * f (V * U * V⁻¹) ∂su2HaarMeasure) ∂su2HaarMeasure =
        ∫ V, (∫ U, heatKernel t U * f (V * U * V⁻¹) ∂su2HaarMeasure) ∂su2HaarMeasure :=
      integral_integral_swap ((((continuous_heatKernel ht).comp continuous_fst).mul
        (hf.comp ((continuous_snd.mul continuous_fst).mul continuous_snd.inv))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    simp_rw [favg, ← integral_const_mul]
    rw [hswap]
    have hinner : ∀ V : CompactSU 2,
        ∫ U, heatKernel t U * f (V * U * V⁻¹) ∂su2HaarMeasure = ∫ U, heatKernel t U * f U ∂su2HaarMeasure := fun V => by
      have hL := integral_mul_left_eq_self (μ := su2HaarMeasure)
        (fun U => heatKernel t U * f (V * U * V⁻¹)) V⁻¹
      have hR := integral_mul_right_eq_self (μ := su2HaarMeasure)
        (fun U => heatKernel t (V⁻¹ * U) * f (V * (V⁻¹ * U) * V⁻¹)) V
      rw [← hL, ← hR]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      have h1 : V⁻¹ * (U * V) = V⁻¹ * U * V⁻¹⁻¹ := by rw [inv_inv, mul_assoc]
      have h2 : V * (V⁻¹ * (U * V)) * V⁻¹ = U := by
        rw [← mul_assoc V V⁻¹, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]
      dsimp only
      rw [h2, h1, heatKernel_conj]
    simp_rw [hinner, integral_const]; simp
  refine (hfavg_one ▸ tendsto_heatKernel_integral_classFn hfavg_cont hfavg_conj).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hint_eq t ht

/-! ### 3. Master Summary Theorem -/

/-- Master summary theorem establishing that `heatKernel` is the exact continuum Laplace–Beltrami
heat kernel on `SU(2) ≅ S³`, with exact character eigenfunctions, exact continuum heat equation
PDE, exact non-Abelian instanton Poisson summation, unconditional strict positivity everywhere on
`SU(2)`, and Dirac-delta initial condition as `t → 0⁺`. -/
theorem yang_mills_2d_su2_heat_equation_master :
    (∀ (n : ℕ) (θ : ℝ), 0 < θ → θ < Real.pi →
      su2CharOnGroup n (su2Torus θ) = Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ ∧
      su2RadialLaplacian (fun x => su2CharOnGroup n (su2Torus x)) θ =
        -su2Casimir n * su2CharOnGroup n (su2Torus θ)) ∧
    (∀ (t θ : ℝ), 0 < t → 0 < θ → θ < Real.pi →
      deriv (fun s => heatKernel s (su2Torus θ)) t =
        su2RadialLaplacian (fun x => heatKernel t (su2Torus x)) θ) ∧
    (∀ (t θ : ℝ), 0 < t → 0 < θ → θ < Real.pi →
      heatKernel t (su2Torus θ) =
        Real.exp (t / 4) * (2 * Real.sqrt Real.pi / (t ^ (3 / 2 : ℝ) * Real.sin θ)) *
          ∑' k : ℤ, (θ + 2 * Real.pi * (k : ℝ)) * Real.exp (-((θ + 2 * Real.pi * (k : ℝ)) ^ 2) / t)) ∧
    (∀ (t : ℝ) (U : CompactSU 2), 0 < t → 0 < heatKernel t U) ∧
    (∀ (f : CompactSU 2 → ℝ), Continuous f →
      Tendsto (fun t : ℝ => ∫ U, heatKernel t U * f U ∂su2HaarMeasure)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (f 1))) :=
  ⟨fun n _ h0 hπ => ⟨su2CharOnGroup_su2Torus_eq_sin_div_sin n h0 hπ,
      su2RadialLaplacian_su2CharOnGroup n h0 hπ⟩,
    fun _ _ ht h0 hπ => heatKernel_solves_heat_equation ht h0 hπ,
    fun _ _ ht h0 hπ => heatKernel_poisson_summation ht h0 hπ,
    fun _ U ht => heatKernel_pos ht U,
    fun _ hf => tendsto_heatKernel_integral_at_zero hf⟩

end
end EverythingIsALie.YangMills2D.SU2
