/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.NeumannBase

/-!
# Neumann Cosine Orthonormality, Cell Average, and Quadratic Parseval

Proves the exact `L²([0, 1]²)` orthonormality of the 2D Neumann cosine basis `cos2D`, the
exact Parseval formula for `neuWick m K 2 (fun _ => 1)`, and the exact zero-mode cell average
`∫_{[0, 1]²} phiNeu K ω x = 2 * ω (0, 0)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators
open MeasureTheory

noncomputable section

private lemma integral_Icc_cos1D_mul (n l : ℕ) :
    ∫ t in Set.Icc (0 : ℝ) 1, cos1D n t * cos1D l t = if n = l then 1 else 0 := by
  have hconv : ∀ f : ℝ → ℝ, Continuous f →
      ∫ t in Set.Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := fun f _ => by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hcos_int : ∀ k : ℕ, 1 ≤ k → ∫ t in (0 : ℝ)..1, Real.cos (Real.pi * (k : ℝ) * t) = 0 := fun k hk => by
    have hk0 : Real.pi * (k : ℝ) ≠ 0 := by positivity
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => Real.sin (Real.pi * (k : ℝ) * s) / (Real.pi * (k : ℝ)))
          (Real.cos (Real.pi * (k : ℝ) * t)) t := fun t _ => by
      have hlin : HasDerivAt (fun s => Real.pi * (k : ℝ) * s) (Real.pi * (k : ℝ)) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.pi * (k : ℝ))
      have hsin := (Real.hasDerivAt_sin _).comp t hlin
      simpa [mul_div_cancel_right₀ _ hk0] using hsin.div_const (Real.pi * (k : ℝ))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [mul_comm Real.pi (k : ℝ), Real.sin_nat_mul_pi]
  rw [hconv (fun t => cos1D n t * cos1D l t) ((continuous_cos1D n).mul (continuous_cos1D l))]
  by_cases hn : n = 0 <;> by_cases hl : l = 0
  · subst hn hl; simp [cos1D]
  · subst hn; rw [if_neg (Ne.symm hl)]
    simp only [cos1D, ↓reduceIte, hl, one_mul, intervalIntegral.integral_const_mul,
      hcos_int l (Nat.pos_of_ne_zero hl), mul_zero]
  · subst hl; rw [if_neg hn]
    simp only [cos1D, ↓reduceIte, hn, mul_one, intervalIntegral.integral_const_mul,
      hcos_int n (Nat.pos_of_ne_zero hn), mul_zero]
  · simp only [cos1D, hn, hl, ↓reduceIte]
    have hprod : ∀ t : ℝ, Real.sqrt 2 * Real.cos (Real.pi * (n : ℝ) * t) *
        (Real.sqrt 2 * Real.cos (Real.pi * (l : ℝ) * t)) =
        Real.cos (Real.pi * ((n + l : ℕ) : ℝ) * t) +
          Real.cos (Real.pi * ((max n l - min n l : ℕ) : ℝ) * t) := fun t => by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hadd := Real.cos_add (Real.pi * (n : ℝ) * t) (Real.pi * (l : ℝ) * t)
      have hsub := Real.cos_sub (Real.pi * (n : ℝ) * t) (Real.pi * (l : ℝ) * t)
      have h1 : Real.pi * (n : ℝ) * t + Real.pi * (l : ℝ) * t = Real.pi * ((n + l : ℕ) : ℝ) * t := by
        push_cast; ring
      have h2 : Real.cos (Real.pi * (n : ℝ) * t - Real.pi * (l : ℝ) * t) =
          Real.cos (Real.pi * ((max n l - min n l : ℕ) : ℝ) * t) := by
        rcases le_total n l with hle | hle
        · rw [max_eq_right hle, min_eq_left hle, Nat.cast_sub hle, ← Real.cos_neg]; congr 1; ring
        · rw [max_eq_left hle, min_eq_right hle, Nat.cast_sub hle]; congr 1; ring
      rw [h1] at hadd; rw [h2] at hsub
      linear_combination hsq2 * Real.cos (Real.pi * (n : ℝ) * t) * Real.cos (Real.pi * (l : ℝ) * t) - hadd - hsub
    simp_rw [hprod]
    have hci : ∀ a : ℕ, IntervalIntegrable (fun t : ℝ => Real.cos (Real.pi * (a : ℝ) * t)) volume 0 1 := fun a =>
      (by fun_prop : Continuous fun t : ℝ => Real.cos (Real.pi * (a : ℝ) * t)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hci (n + l)) (hci (max n l - min n l)),
      hcos_int (n + l) (by omega), zero_add]
    by_cases hnl : n = l
    · subst hnl; simp
    · rw [if_neg hnl]; exact hcos_int (max n l - min n l) (by omega)

theorem integral_unitSquare_cos2D_mul (n l : ℕ × ℕ) :
    ∫ x in unitSquare, cos2D n x * cos2D l x = if n = l then 1 else 0 := by
  have hrew : (fun x : ℝ × ℝ => cos2D n x * cos2D l x) =
      fun x => (cos1D n.1 x.1 * cos1D l.1 x.1) * (cos1D n.2 x.2 * cos1D l.2 x.2) := funext fun x => by
    unfold cos2D; ring
  rw [hrew, unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [integral_prod_mul (f := fun t => cos1D n.1 t * cos1D l.1 t) (g := fun t => cos1D n.2 t * cos1D l.2 t),
    integral_Icc_cos1D_mul, integral_Icc_cos1D_mul]
  rcases n with ⟨n1, n2⟩; rcases l with ⟨l1, l2⟩
  by_cases h1 : n1 = l1 <;> by_cases h2 : n2 = l2 <;> simp [h1, h2]

/-- Exact Parseval identity for the UV-cutoff Neumann quadratic Wick action. -/
theorem neuWick_two_eq_sum (m : ℝ) (K : ℕ) (ω : GFFSample) :
    neuWick m K 2 (fun _ => 1) ω =
      ∑ k ∈ natBox2D K, (4 * (ω k) ^ 2 - (neuEig m (k.1.toNat, k.2.toNat))⁻¹) := by
  unfold neuWick
  have hcont_phi : Continuous (phiNeu K ω) :=
    continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_cos2D _)).mul continuous_const
  have hsq : ∫ x in unitSquare, (phiNeu K ω x) ^ 2 = ∑ k ∈ natBox2D K, 4 * (ω k) ^ 2 := by
    have hrew : (fun x : ℝ × ℝ => (phiNeu K ω x) ^ 2) = fun x =>
        ∑ k ∈ natBox2D K, ∑ l ∈ natBox2D K, (4 * ω k * ω l) *
          (cos2D (k.1.toNat, k.2.toNat) x * cos2D (l.1.toNat, l.2.toNat) x) := funext fun x => by
      unfold phiNeu linMode; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    have hint_kl : ∀ k l, IntegrableOn (fun x => (4 * ω k * ω l) *
        (cos2D (k.1.toNat, k.2.toNat) x * cos2D (l.1.toNat, l.2.toNat) x)) unitSquare volume := fun k l =>
      (continuous_const.mul ((continuous_cos2D _).mul (continuous_cos2D _))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [hrew, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_kl k l]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun l _ => hint_kl k l]
    simp_rw [integral_const_mul, integral_unitSquare_cos2D_mul]
    rw [Finset.sum_eq_single k (fun l hl hlk => by
      have hne : (k.1.toNat, k.2.toNat) ≠ (l.1.toNat, l.2.toNat) := fun heq => by
        simp only [natBox2D, Finset.mem_product, Finset.mem_Icc] at hk hl
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact hlk (Prod.ext (by omega) (by omega))
      rw [if_neg hne, mul_zero]) (fun h => absurd hk h), if_pos rfl, mul_one]; ring
  have hvar : ∫ x in unitSquare, neuVar m K x = ∑ k ∈ natBox2D K, (neuEig m (k.1.toNat, k.2.toNat))⁻¹ := by
    have hrew : (fun x : ℝ × ℝ => neuVar m K x) = fun x =>
        ∑ k ∈ natBox2D K, (neuEig m (k.1.toNat, k.2.toNat))⁻¹ *
          (cos2D (k.1.toNat, k.2.toNat) x * cos2D (k.1.toNat, k.2.toNat) x) := funext fun x => by
      unfold neuVar neuCov
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [natBox2D, Finset.mem_product, Finset.mem_Icc] at hk
      have he : gffEig (2 * m) k = 4 * neuEig m (k.1.toNat, k.2.toNat) := by
        unfold gffEig neuEig
        have h1 : (k.1 : ℝ) = ((k.1.toNat : ℕ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk.1.1).symm
        have h2 : (k.2 : ℝ) = ((k.2.toNat : ℕ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hk.2.1).symm
        rw [h1, h2]; ring
      rw [he, mul_inv]; ring
    have hint_k : ∀ k ∈ natBox2D K, IntegrableOn (fun x => (neuEig m (k.1.toNat, k.2.toNat))⁻¹ *
        (cos2D (k.1.toNat, k.2.toNat) x * cos2D (k.1.toNat, k.2.toNat) x)) unitSquare volume := fun k _ =>
      (continuous_const.mul ((continuous_cos2D _).mul (continuous_cos2D _))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [hrew, integral_finsetSum _ hint_k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_unitSquare_cos2D_mul, if_pos rfl, mul_one]
  simp only [mul_one, wickPoly_two]
  have hsub := integral_sub
    ((hcont_phi.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) :
      IntegrableOn (fun x => (phiNeu K ω x) ^ 2) unitSquare volume)
    ((continuous_neuVar m K).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) :
      IntegrableOn (fun x => neuVar m K x) unitSquare volume)
  rw [hsub, hsq, hvar, Finset.sum_sub_distrib]

/-- Exact cell average of the UV-cutoff Neumann GFF on `[0, 1]²` equals its zero mode `2 * ω (0, 0)`. -/
theorem integral_unitSquare_phiNeu (K : ℕ) (ω : GFFSample) :
    ∫ x in unitSquare, phiNeu K ω x = 2 * ω (0, 0) := by
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ natBox2D K := by simp [natBox2D]
  have hrew : (fun x : ℝ × ℝ => phiNeu K ω x) = fun x =>
      ∑ k ∈ natBox2D K, (2 * ω k) * (cos2D (k.1.toNat, k.2.toNat) x * cos2D (0, 0) x) := funext fun x => by
    unfold phiNeu linMode; refine Finset.sum_congr rfl fun k _ => ?_
    have hc0 : cos2D (0, 0) x = 1 := by simp [cos2D, cos1D]
    rw [hc0, mul_one]; ring
  have hint : ∀ k ∈ natBox2D K, IntegrableOn (fun x => (2 * ω k) *
      (cos2D (k.1.toNat, k.2.toNat) x * cos2D (0, 0) x)) unitSquare volume := fun k _ =>
    (continuous_const.mul ((continuous_cos2D _).mul (continuous_cos2D _))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [hrew, integral_finsetSum _ hint]
  simp_rw [integral_const_mul, integral_unitSquare_cos2D_mul]
  rw [Finset.sum_eq_single (0, 0) (fun k hk hne => by
    have hne' : (k.1.toNat, k.2.toNat) ≠ (0, 0) := fun heq => by
      simp only [natBox2D, Finset.mem_product, Finset.mem_Icc] at hk
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact hne (Prod.ext (by omega) (by omega))
    rw [if_neg hne', mul_zero]) (fun h => absurd h0 h)]
  simp only [Int.toNat_zero, ↓reduceIte, mul_one]

end

end SymmetryPhysics.QFT2D.Phi42D
