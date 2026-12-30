/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletMoments

/-!
# Interior Heat-Kernel Domination for the Free Half-Dirichlet Green's Function

Provides the heat-kernel comparison and spectral approximation lemmas for the free (`lam = 0`)
Half-Dirichlet GFF:
1. `dirHDMeasure_zero_eq_gff`: `dirHDMeasure m hm L hL 0 le_rfl = gffMeasure (2 * (L * m)) _`.
2. `abs_dirHeatKernel1D_le_interior` & `abs_dirGreenHeat_le_nine`: on `[1/2, 11/16]²`,
   `|dirGreenHeat m δ x y| ≤ 9 * unitGreenHeat (2 * m) 0 (x / 2) (y / 2)`.
3. `tendsto_dirHeatCov_dirGreenHeat`: uniform bound and pointwise convergence of the heat-damped
   finite-box Dirichlet covariance `dirHeatCov m δ N` to `dirGreenHeat m δ` as `N → ∞`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

theorem dirHDMeasure_zero_eq_gff {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    dirHDMeasure m hm L hL 0 le_rfl = gffMeasure (2 * (L * m)) (by positivity) := by
  have hpart : dirHDPartition m hm L hL 0 = 1 := by
    unfold dirHDPartition; simp [Measure.real_def]
  unfold dirHDMeasure; rw [hpart, inv_one, ENNReal.ofReal_one, one_smul]
  simp only [mul_zero, neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one]
  exact withDensity_one

private lemma heatKernel1D_le_two_mul_of_small {s a b : ℝ} (hs : 0 < s)
    (ha : |a| ≤ 3 / 32) (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 11 / 16) :
    heatKernel1D s b ≤ 2 * heatKernel1D s a := by
  unfold heatKernel1D
  have hsum_a : Summable (fun n : ℤ => Real.exp (-((n : ℝ) - a) ^ 2 / (4 * s))) :=
    summable_exp_neg_sub_sq hs a
  have hsum_b : Summable (fun n : ℤ => Real.exp (-((n : ℝ) - b) ^ 2 / (4 * s))) :=
    summable_exp_neg_sub_sq hs b
  have hcmp : ∀ x y : ℝ, |x| ≤ |y| → Real.exp (-y ^ 2 / (4 * s)) ≤ Real.exp (-x ^ 2 / (4 * s)) := fun x y hxy => by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ?_) (by positivity))
    rw [← sq_abs x, ← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg x) hxy 2
  have hpos_le : ∑' n : ℕ, Real.exp (-(((n : ℕ) : ℝ) - b) ^ 2 / (4 * s)) ≤
      Real.exp (-((0 : ℤ) - a) ^ 2 / (4 * s)) + ∑' n : ℕ, Real.exp (-(((n : ℕ) : ℝ) - a) ^ 2 / (4 * s)) := by
    have hsa : Summable (fun n : ℕ => Real.exp (-(((n : ℕ) : ℝ) - a) ^ 2 / (4 * s))) :=
      hsum_a.comp_injective Int.ofNat_injective
    have hsb : Summable (fun n : ℕ => Real.exp (-(((n : ℕ) : ℝ) - b) ^ 2 / (4 * s))) :=
      hsum_b.comp_injective Int.ofNat_injective
    rw [hsb.tsum_eq_zero_add]
    have h0 : Real.exp (-(((0 : ℕ) : ℝ) - b) ^ 2 / (4 * s)) ≤ Real.exp (-((0 : ℤ) - a) ^ 2 / (4 * s)) :=
      hcmp _ _ (by simp only [Nat.cast_zero, Int.cast_zero, zero_sub, abs_neg, abs_of_pos (by linarith : 0 < b)]; linarith)
    have hshift : ∑' n : ℕ, Real.exp (-(((n + 1 : ℕ) : ℝ) - b) ^ 2 / (4 * s)) ≤
        ∑' n : ℕ, Real.exp (-(((n : ℕ) : ℝ) - a) ^ 2 / (4 * s)) := by
      refine (hsb.comp_injective Nat.succ_injective).tsum_le_tsum (fun n => hcmp _ _ ?_) hsa
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : |((n : ℕ) : ℝ) - a| ≤ (n : ℝ) + 3 / 32 := by
        calc |(n : ℝ) - a| ≤ |(n : ℝ)| + |a| := abs_sub _ _
          _ = (n : ℝ) + |a| := by rw [abs_of_nonneg hn]
          _ ≤ (n : ℝ) + 3 / 32 := by linarith
      have h2 : (n : ℝ) + 5 / 16 ≤ |((n + 1 : ℕ) : ℝ) - b| := by
        push_cast; rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    linarith
  have hneg_le : ∑' n : ℕ, Real.exp (-((Int.negSucc n : ℤ) - b) ^ 2 / (4 * s)) ≤
      ∑' n : ℕ, Real.exp (-((Int.negSucc n : ℤ) - a) ^ 2 / (4 * s)) := by
    have hsa : Summable (fun n : ℕ => Real.exp (-((Int.negSucc n : ℤ) - a) ^ 2 / (4 * s))) :=
      hsum_a.comp_injective (fun _ _ h => Int.negSucc.inj h)
    have hsb : Summable (fun n : ℕ => Real.exp (-((Int.negSucc n : ℤ) - b) ^ 2 / (4 * s))) :=
      hsum_b.comp_injective (fun _ _ h => Int.negSucc.inj h)
    refine hsb.tsum_le_tsum (fun n => hcmp _ _ ?_) hsa
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : |((Int.negSucc n : ℤ) : ℝ) - a| ≤ (n : ℝ) + 1 + 3 / 32 := by
      rw [Int.cast_negSucc]; push_cast
      calc |-(((n : ℝ) + 1)) - a| ≤ |-(((n : ℝ) + 1))| + |a| := abs_sub _ _
        _ = (n : ℝ) + 1 + |a| := by rw [abs_neg, abs_of_nonneg (by linarith)]
        _ ≤ (n : ℝ) + 1 + 3 / 32 := by linarith
    have h2 : (n : ℝ) + 1 + 1 / 2 ≤ |((Int.negSucc n : ℤ) : ℝ) - b| := by
      rw [Int.cast_negSucc]; push_cast
      rw [show -((n : ℝ) + 1) - b = -((n : ℝ) + 1 + b) by ring, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    linarith
  have hsplit_int : ∀ f : ℤ → ℝ, Summable f →
      ∑' n : ℤ, f n = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) := fun f hf => by
    let e : ℕ ⊕ ℕ ≃ ℤ :=
      ⟨fun s => match s with | Sum.inl n => (n : ℤ) | Sum.inr n => Int.negSucc n,
       fun z => match z with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n,
       fun s => by cases s <;> rfl, fun z => by cases z <;> rfl⟩
    rw [← e.tsum_eq f]
    have hf' : Summable (f ∘ e) := hf.comp_injective e.injective
    exact (hf'.comp_injective Sum.inl_injective).tsum_sum (hf'.comp_injective Sum.inr_injective)
  have h0_le : Real.exp (-((0 : ℤ) - a) ^ 2 / (4 * s)) ≤ ∑' n : ℤ, Real.exp (-((n : ℝ) - a) ^ 2 / (4 * s)) :=
    hsum_a.le_tsum (0 : ℤ) fun _ _ => (Real.exp_pos _).le
  have htsum_le : ∑' n : ℤ, Real.exp (-((n : ℝ) - b) ^ 2 / (4 * s)) ≤
      2 * ∑' n : ℤ, Real.exp (-((n : ℝ) - a) ^ 2 / (4 * s)) := by
    rw [hsplit_int _ hsum_a] at h0_le
    rw [hsplit_int _ hsum_b, hsplit_int _ hsum_a]
    simp only [Int.cast_natCast] at hpos_le h0_le ⊢
    linarith
  have hpref : 0 ≤ (Real.sqrt (4 * Real.pi * s))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc (Real.sqrt (4 * Real.pi * s))⁻¹ * ∑' n : ℤ, Real.exp (-((n : ℝ) - b) ^ 2 / (4 * s))
      ≤ (Real.sqrt (4 * Real.pi * s))⁻¹ * (2 * ∑' n : ℤ, Real.exp (-((n : ℝ) - a) ^ 2 / (4 * s))) :=
        mul_le_mul_of_nonneg_left htsum_le hpref
    _ = 2 * ((Real.sqrt (4 * Real.pi * s))⁻¹ * ∑' n : ℤ, Real.exp (-((n : ℝ) - a) ^ 2 / (4 * s))) := by ring

theorem abs_dirHeatKernel1D_le_interior {t x y : ℝ} (ht : 0 < t)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (11 / 16)) (hy : y ∈ Set.Icc (1 / 2 : ℝ) (11 / 16)) :
    |dirHeatKernel1D t x y| ≤ (3 / 2 : ℝ) * heatKernel1D (t / 4) ((x - y) / 2) := by
  unfold dirHeatKernel1D
  have ha : |(x - y) / 2| ≤ 3 / 32 := by
    rw [abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hb1 : 1 / 2 ≤ (x + y) / 2 := by linarith [hx.1, hy.1]
  have hb2 : (x + y) / 2 ≤ 11 / 16 := by linarith [hx.2, hy.2]
  have h1 := heatKernel1D_le_two_mul_of_small (by positivity : 0 < t / 4) ha hb1 hb2
  have hn1 := heatKernel1D_nonneg (t / 4) ((x - y) / 2)
  have hn2 := heatKernel1D_nonneg (t / 4) ((x + y) / 2)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have habs : |heatKernel1D (t / 4) ((x - y) / 2) - heatKernel1D (t / 4) ((x + y) / 2)| ≤
      heatKernel1D (t / 4) ((x - y) / 2) + heatKernel1D (t / 4) ((x + y) / 2) := by
    calc _ ≤ |heatKernel1D (t / 4) ((x - y) / 2)| + |heatKernel1D (t / 4) ((x + y) / 2)| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg hn1, abs_of_nonneg hn2]
  linarith

/-- Heat-damped Dirichlet Green's function `∫_δ^∞ exp(-m² t) K_t^D(x₁, y₁) K_t^D(x₂, y₂) dt`. -/
def dirGreenHeat (m δ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  ∫ t in Set.Ioi δ, Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t x.1 y.1 * dirHeatKernel1D t x.2 y.2

theorem abs_dirGreenHeat_le_nine {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    {x y : ℝ × ℝ} (hxy : x ≠ y)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (11 / 16) ×ˢ Set.Icc (1 / 2 : ℝ) (11 / 16))
    (hy : y ∈ Set.Icc (1 / 2 : ℝ) (11 / 16) ×ˢ Set.Icc (1 / 2 : ℝ) (11 / 16)) :
    |dirGreenHeat m δ x y| ≤ 9 * unitGreenHeat (2 * m) 0 (x.1 / 2, x.2 / 2) (y.1 / 2, y.2 / 2) := by
  have hd_pos : 0 < physTorusDist 1 (x.1 / 2, x.2 / 2) (y.1 / 2, y.2 / 2) := by
    unfold physTorusDist; simp only [Nat.cast_one, one_mul]
    have h1d : ∀ a b : ℝ, |a - b| ≤ 3 / 32 → torusDist1D (a - b) = |a - b| := fun a b hab => by
      unfold torusDist1D; rw [abs_le] at hab
      rw [show round (a - b) = 0 by
        rw [round_eq]; apply Int.floor_eq_zero_iff.mpr; exact ⟨by linarith, by linarith⟩, Int.cast_zero, sub_zero]
    have ha1 : |x.1 / 2 - y.1 / 2| ≤ 3 / 32 := by
      rw [abs_le]; exact ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
    have ha2 : |x.2 / 2 - y.2 / 2| ≤ 3 / 32 := by
      rw [abs_le]; exact ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
    rw [h1d _ _ ha1, h1d _ _ ha2]
    have hne : x.1 / 2 - y.1 / 2 ≠ 0 ∨ x.2 / 2 - y.2 / 2 ≠ 0 := by
      by_contra hall; push Not at hall; apply hxy; ext <;> linarith
    rcases hne with h1 | h2
    · exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos (abs_pos.mpr h1), sq_nonneg |x.2 / 2 - y.2 / 2|])
    · exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos (abs_pos.mpr h2), sq_nonneg |x.1 / 2 - y.1 / 2|])
  have hpt : ∀ t ∈ Set.Ioi δ,
      |Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t x.1 y.1 * dirHeatKernel1D t x.2 y.2| ≤
        (9 / 4 : ℝ) * (Real.exp (-((2 * m) ^ 2) * (t / 4)) *
          heatKernel1D (t / 4) ((x.1 - y.1) / 2) * heatKernel1D (t / 4) ((x.2 - y.2) / 2)) := fun t ht => by
    have ht0 : 0 < t := hδ.trans (Set.mem_Ioi.mp ht)
    have h1 := abs_dirHeatKernel1D_le_interior ht0 hx.1 hy.1
    have h2 := abs_dirHeatKernel1D_le_interior ht0 hx.2 hy.2
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(m ^ 2) * t) = Real.exp (-((2 * m) ^ 2) * (t / 4)) := by congr 1; ring
    rw [hexp]
    have hprod := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by norm_num) (heatKernel1D_nonneg (t / 4) _))
    have hnn := (Real.exp_pos (-((2 * m) ^ 2) * (t / 4))).le
    calc Real.exp (-((2 * m) ^ 2) * (t / 4)) * |dirHeatKernel1D t x.1 y.1| * |dirHeatKernel1D t x.2 y.2|
        = Real.exp (-((2 * m) ^ 2) * (t / 4)) * (|dirHeatKernel1D t x.1 y.1| * |dirHeatKernel1D t x.2 y.2|) := by ring
      _ ≤ Real.exp (-((2 * m) ^ 2) * (t / 4)) *
            ((3 / 2 : ℝ) * heatKernel1D (t / 4) ((x.1 - y.1) / 2) * ((3 / 2 : ℝ) * heatKernel1D (t / 4) ((x.2 - y.2) / 2))) :=
          mul_le_mul_of_nonneg_left hprod hnn
      _ = _ := by ring
  have hRHS_int_s : IntegrableOn (fun s : ℝ => Real.exp (-((2 * m) ^ 2) * s) *
      heatKernel1D s ((x.1 - y.1) / 2) * heatKernel1D s ((x.2 - y.2) / 2)) (Set.Ioi (δ / 4)) volume := by
    have hhi := (integrableOn_heatIntegrand_Ioi_zero (mL := 2 * m) (by positivity) hd_pos).mono_set
      (Set.Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ δ / 4))
    exact hhi.congr_fun (fun s _ => by
      dsimp only; rw [show x.1 / 2 - y.1 / 2 = (x.1 - y.1) / 2 by ring,
        show x.2 / 2 - y.2 / 2 = (x.2 - y.2) / 2 by ring]) measurableSet_Ioi
  have hscale : ∫ t in Set.Ioi δ, (9 / 4 : ℝ) * (Real.exp (-((2 * m) ^ 2) * (t / 4)) *
      heatKernel1D (t / 4) ((x.1 - y.1) / 2) * heatKernel1D (t / 4) ((x.2 - y.2) / 2)) =
      9 * unitGreenHeat (2 * m) (δ / 4) (x.1 / 2, x.2 / 2) (y.1 / 2, y.2 / 2) := by
    rw [integral_const_mul]
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun s : ℝ => Real.exp (-((2 * m) ^ 2) * s) * heatKernel1D s ((x.1 - y.1) / 2) * heatKernel1D s ((x.2 - y.2) / 2))
      (a := δ) (b := (4 : ℝ)⁻¹) (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)
    simp only [inv_inv, smul_eq_mul, ← div_eq_inv_mul] at hcomp
    rw [hcomp]; unfold unitGreenHeat
    have heq : ∫ s in Set.Ioi (δ / 4), Real.exp (-((2 * m) ^ 2) * s) * heatKernel1D s ((x.1 - y.1) / 2) *
          heatKernel1D s ((x.2 - y.2) / 2) =
        ∫ s in Set.Ioi (δ / 4), Real.exp (-((2 * m) ^ 2) * s) * heatKernel1D s (x.1 / 2 - y.1 / 2) *
          heatKernel1D s (x.2 / 2 - y.2 / 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun s _ => by
        rw [show x.1 / 2 - y.1 / 2 = (x.1 - y.1) / 2 by ring, show x.2 / 2 - y.2 / 2 = (x.2 - y.2) / 2 by ring]
    rw [heq]; ring
  have hRHS_int_t : IntegrableOn (fun t : ℝ => (9 / 4 : ℝ) * (Real.exp (-((2 * m) ^ 2) * (t / 4)) *
      heatKernel1D (t / 4) ((x.1 - y.1) / 2) * heatKernel1D (t / 4) ((x.2 - y.2) / 2))) (Set.Ioi δ) volume := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-((2 * m) ^ 2) * (t / 4)) *
        heatKernel1D (t / 4) ((x.1 - y.1) / 2) * heatKernel1D (t / 4) ((x.2 - y.2) / 2)) (Set.Ioi δ) volume := by
      have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (f := fun s : ℝ => Real.exp (-((2 * m) ^ 2) * s) * heatKernel1D s ((x.1 - y.1) / 2) * heatKernel1D s ((x.2 - y.2) / 2))
        (c := δ) (a := (4 : ℝ)⁻¹) (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹)).mpr
        (by rwa [show (4 : ℝ)⁻¹ * δ = δ / 4 by ring])
      exact hcomp.congr_fun (fun t _ => by dsimp only; rw [show (4 : ℝ)⁻¹ * t = t / 4 by ring]) measurableSet_Ioi
    exact h1.const_mul (9 / 4)
  have hmon : unitGreenHeat (2 * m) (δ / 4) (x.1 / 2, x.2 / 2) (y.1 / 2, y.2 / 2) ≤
      unitGreenHeat (2 * m) 0 (x.1 / 2, x.2 / 2) (y.1 / 2, y.2 / 2) :=
    unitGreenHeat_anti (mL := 2 * m) (by positivity) le_rfl (by positivity : (0 : ℝ) ≤ δ / 4) (Or.inr hd_pos)
  have habs_le : |dirGreenHeat m δ x y| ≤ ∫ t in Set.Ioi δ,
      (9 / 4 : ℝ) * (Real.exp (-((2 * m) ^ 2) * (t / 4)) *
        heatKernel1D (t / 4) ((x.1 - y.1) / 2) * heatKernel1D (t / 4) ((x.2 - y.2) / 2)) := by
    unfold dirGreenHeat
    calc |∫ t in Set.Ioi δ, Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t x.1 y.1 * dirHeatKernel1D t x.2 y.2|
        ≤ ∫ t in Set.Ioi δ, |Real.exp (-(m ^ 2) * t) * dirHeatKernel1D t x.1 y.1 * dirHeatKernel1D t x.2 y.2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioi δ, (9 / 4 : ℝ) * (Real.exp (-((2 * m) ^ 2) * (t / 4)) *
            heatKernel1D (t / 4) ((x.1 - y.1) / 2) * heatKernel1D (t / 4) ((x.2 - y.2) / 2)) := by
          refine setIntegral_mono_on ?_ hRHS_int_t measurableSet_Ioi hpt
          have hK_aem : ∀ u v : ℝ, AEStronglyMeasurable (fun t : ℝ => dirHeatKernel1D t u v) (volume.restrict (Set.Ioi δ)) := fun u v => by
            have hm_pos : Measurable (fun t : ℝ => (1 / 2 : ℝ) *
                ((if 0 < t / 4 then heatKernel1D (t / 4) ((u - v) / 2) else 0) -
                 (if 0 < t / 4 then heatKernel1D (t / 4) ((u + v) / 2) else 0))) :=
              measurable_const.mul
                ((measurable_heatKernel1D_pos.comp ((measurable_id.div_const 4).prodMk measurable_const)).sub
                 (measurable_heatKernel1D_pos.comp ((measurable_id.div_const 4).prodMk measurable_const)))
            refine hm_pos.aestronglyMeasurable.congr ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
            have ht4 : 0 < t / 4 := by linarith [hδ.trans (Set.mem_Ioi.mp ht)]
            simp [dirHeatKernel1D, ht4]
          refine hRHS_int_t.mono' (((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.mul
            (hK_aem x.1 y.1)).mul (hK_aem x.2 y.2)).norm ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_abs]; exact hpt t ht
  linarith [habs_le.trans_eq hscale]

/-- Finite-cutoff heat-damped Dirichlet covariance. -/
def dirHeatCov (m δ : ℝ) (N : ℕ) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ posBox2D N, Real.exp (-δ * (gffEig (2 * m) k / 4)) * (4 * (gffEig (2 * m) k)⁻¹) *
    sin2D (k.1.toNat, k.2.toNat) x * sin2D (k.1.toNat, k.2.toNat) y

theorem tendsto_dirHeatCov_dirGreenHeat {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ N x y, |dirHeatCov m δ N x y| ≤ C) ∧
    (∀ x y : ℝ × ℝ, Tendsto (fun N => dirHeatCov m δ N x y) atTop (𝓝 (dirGreenHeat m δ x y))) := by
  have h2m : 0 < 2 * m := by positivity
  have h1d_sum : Summable (fun n : ℕ => Real.exp (-(Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * δ)) := by
    have h1 : Summable (fun n : ℕ => (Real.exp (-(Real.pi ^ 2 * δ))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith [show 0 < Real.pi ^ 2 * δ by positivity]))
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) h1
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
    have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; push_cast; nlinarith
    have hpt : 0 ≤ Real.pi ^ 2 * δ := by positivity
    nlinarith
  let S1 : ℝ := ∑' n : ℕ, Real.exp (-(Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * δ)
  have hS1_nn : 0 ≤ S1 := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hterm_eq : ∀ k : ℤ × ℤ, 1 ≤ k.1 → 1 ≤ k.2 →
      Real.exp (-δ * (gffEig (2 * m) k / 4)) * (4 * (gffEig (2 * m) k)⁻¹) =
        ∫ t in Set.Ioi δ, Real.exp (-(m ^ 2) * t) *
          Real.exp (-(Real.pi ^ 2 * (k.1.toNat : ℝ) ^ 2) * t) *
          Real.exp (-(Real.pi ^ 2 * (k.2.toNat : ℝ) ^ 2) * t) := fun k hk1 hk2 => by
    let a : ℝ := gffEig (2 * m) k / 4
    have ha : 0 < a := div_pos (gffEig_pos h2m k) (by norm_num)
    have hint := integral_exp_mul_Ioi (a := -a) (by linarith) δ
    have hrew : ∀ t : ℝ, Real.exp (-(m ^ 2) * t) * Real.exp (-(Real.pi ^ 2 * (k.1.toNat : ℝ) ^ 2) * t) *
        Real.exp (-(Real.pi ^ 2 * (k.2.toNat : ℝ) ^ 2) * t) = Real.exp (-a * t) := fun t => by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have h1 : (k.1.toNat : ℝ) = (k.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have h2 : (k.2.toNat : ℝ) = (k.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      dsimp only [a]; unfold gffEig; rw [h1, h2]; ring
    simp_rw [hrew, hint]
    dsimp only [a]; have he : gffEig (2 * m) k ≠ 0 := (gffEig_pos h2m k).ne'
    have hexp : Real.exp (-δ * (gffEig (2 * m) k / 4)) = Real.exp (-(gffEig (2 * m) k / 4) * δ) := by congr 1; ring
    rw [hexp]; field_simp [he]
  have hN_int : ∀ N x y, dirHeatCov m δ N x y =
      ∫ t in Set.Ioi δ, Real.exp (-(m ^ 2) * t) *
        (∑ n ∈ Finset.Icc 1 N, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n x.1 * sin1D n y.1) *
        (∑ n ∈ Finset.Icc 1 N, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n x.2 * sin1D n y.2) := fun N x y => by
    unfold dirHeatCov
    have hsum_int : ∀ k ∈ posBox2D N, IntegrableOn (fun t : ℝ =>
        (Real.exp (-(m ^ 2) * t) * Real.exp (-(Real.pi ^ 2 * (k.1.toNat : ℝ) ^ 2) * t) *
          Real.exp (-(Real.pi ^ 2 * (k.2.toNat : ℝ) ^ 2) * t)) *
        (sin2D (k.1.toNat, k.2.toNat) x * sin2D (k.1.toNat, k.2.toNat) y)) (Set.Ioi δ) volume := fun k hk => by
      let a : ℝ := gffEig (2 * m) k / 4
      have ha : 0 < a := div_pos (gffEig_pos h2m k) (by norm_num)
      refine ((integrableOn_exp_mul_Ioi (by linarith : -a < 0) δ).mul_const
        (sin2D (k.1.toNat, k.2.toNat) x * sin2D (k.1.toNat, k.2.toNat) y)).congr (Eventually.of_forall fun t => ?_)
      dsimp only; rw [← Real.exp_add, ← Real.exp_add]; congr 2
      have hkp := Finset.mem_product.mp hk
      have h1 : (k.1.toNat : ℝ) = (k.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by linarith [(Finset.mem_Icc.mp hkp.1).1])
      have h2 : (k.2.toNat : ℝ) = (k.2 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by linarith [(Finset.mem_Icc.mp hkp.2).1])
      dsimp only [a]; unfold gffEig; rw [h1, h2]; ring
    have h1 : ∑ k ∈ posBox2D N, Real.exp (-δ * (gffEig (2 * m) k / 4)) * (4 * (gffEig (2 * m) k)⁻¹) *
          sin2D (k.1.toNat, k.2.toNat) x * sin2D (k.1.toNat, k.2.toNat) y =
        ∫ t in Set.Ioi δ, ∑ k ∈ posBox2D N,
          (Real.exp (-(m ^ 2) * t) * Real.exp (-(Real.pi ^ 2 * (k.1.toNat : ℝ) ^ 2) * t) *
            Real.exp (-(Real.pi ^ 2 * (k.2.toNat : ℝ) ^ 2) * t)) *
          (sin2D (k.1.toNat, k.2.toNat) x * sin2D (k.1.toNat, k.2.toNat) y) := by
      rw [integral_finsetSum _ hsum_int]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkp := Finset.mem_product.mp hk
      rw [integral_mul_const, ← hterm_eq k (Finset.mem_Icc.mp hkp.1).1 (Finset.mem_Icc.mp hkp.2).1]; ring
    rw [h1]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    unfold posBox2D; rw [Finset.sum_product]
    have hbij : ∀ f : ℤ → ℝ, ∑ a ∈ Finset.Icc (1 : ℤ) N, f a = ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) := fun f =>
      Finset.sum_nbij (fun a : ℤ => a.toNat)
        (fun a ha => by simp only [Finset.mem_Icc] at ha ⊢; omega)
        (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
        (fun n hn => ⟨(n : ℤ), by simp only [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; omega, by simp⟩)
        (fun a ha => by simp only [Finset.mem_Icc] at ha; rw [Int.toNat_of_nonneg (by omega)])
    rw [hbij]; refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [hbij]; refine Finset.sum_congr rfl fun n₂ _ => ?_
    simp only [Int.toNat_natCast, sin2D]; ring
  have hpart_bd : ∀ (N : ℕ) (t u v : ℝ), δ < t →
      |∑ n ∈ Finset.Icc 1 N, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v| ≤ 2 * S1 := fun N t u v ht => by
    calc |∑ n ∈ Finset.Icc 1 N, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v|
        ≤ ∑ n ∈ Finset.Icc 1 N, |Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 2 * Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * δ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
          have hs : |sin1D n u| * |sin1D n v| ≤ 2 := by
            calc _ ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul (abs_sin1D_le n u) (abs_sin1D_le n v) (abs_nonneg _) (Real.sqrt_nonneg _)
              _ = 2 := Real.mul_self_sqrt (by norm_num)
          have hexp : Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) ≤ Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * δ) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.pi * (n : ℝ))])
          nlinarith [Real.exp_pos (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t), abs_nonneg (sin1D n u), abs_nonneg (sin1D n v)]
      _ = 2 * ∑ n ∈ Finset.range N, Real.exp (-(Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * δ) := by
          rw [← Finset.mul_sum]; congr 1
          exact Finset.sum_nbij (fun n => n - 1)
            (fun n hn => by simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
            (fun k hk => ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by simp⟩)
            (fun n hn => by
              simp only [Finset.mem_Icc] at hn
              have hne : n - 1 + 1 = n := by omega
              rw [hne])
      _ ≤ 2 * S1 := mul_le_mul_of_nonneg_left (h1d_sum.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le) (by norm_num)
  have hdom_int : IntegrableOn (fun t : ℝ => (4 * S1 ^ 2) * Real.exp (-(m ^ 2) * t)) (Set.Ioi δ) volume :=
    (integrableOn_exp_mul_Ioi (by nlinarith : -(m ^ 2) < 0) δ).const_mul (4 * S1 ^ 2)
  have hcont_N : ∀ (N : ℕ) (x y : ℝ × ℝ), Continuous (fun t : ℝ => Real.exp (-(m ^ 2) * t) *
      (∑ n ∈ Finset.Icc 1 N, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n x.1 * sin1D n y.1) *
      (∑ n ∈ Finset.Icc 1 N, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n x.2 * sin1D n y.2)) := fun N x y =>
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_finsetSum _ fun n _ => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul continuous_const)).mul
      (continuous_finsetSum _ fun n _ => ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul continuous_const)
  refine ⟨⟨∫ t in Set.Ioi δ, (4 * S1 ^ 2) * Real.exp (-(m ^ 2) * t),
    setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (by positivity) (Real.exp_pos _).le, fun N x y => ?_⟩,
    fun x y => ?_⟩
  · rw [hN_int]
    have hpt_bd : ∀ t ∈ Set.Ioi δ, |Real.exp (-(m ^ 2) * t) *
        (∑ n ∈ Finset.Icc 1 N, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n x.1 * sin1D n y.1) *
        (∑ n ∈ Finset.Icc 1 N, Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n x.2 * sin1D n y.2)| ≤
        (4 * S1 ^ 2) * Real.exp (-(m ^ 2) * t) := fun t ht => by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := hpart_bd N t x.1 y.1 ht; have h2 := hpart_bd N t x.2 y.2 ht
      have hpr := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      calc Real.exp (-(m ^ 2) * t) * |∑ n ∈ Finset.Icc 1 N, _| * |∑ n ∈ Finset.Icc 1 N, _|
          = Real.exp (-(m ^ 2) * t) * (|∑ n ∈ Finset.Icc 1 N, _| * |∑ n ∈ Finset.Icc 1 N, _|) := by ring
        _ ≤ Real.exp (-(m ^ 2) * t) * (2 * S1 * (2 * S1)) := mul_le_mul_of_nonneg_left hpr (Real.exp_pos _).le
        _ = (4 * S1 ^ 2) * Real.exp (-(m ^ 2) * t) := by ring
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on ?_ hdom_int measurableSet_Ioi hpt_bd)
    exact hdom_int.mono' ((hcont_N N x y).aestronglyMeasurable.norm)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => by rw [Real.norm_eq_abs, abs_abs]; exact hpt_bd t ht)
  · simp_rw [hN_int]; unfold dirGreenHeat
    refine tendsto_integral_of_dominated_convergence (fun t => (4 * S1 ^ 2) * Real.exp (-(m ^ 2) * t))
      (fun N => (hcont_N N x y).aestronglyMeasurable) hdom_int (fun N => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := hpart_bd N t x.1 y.1 ht; have h2 := hpart_bd N t x.2 y.2 ht
      have hpr := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      calc Real.exp (-(m ^ 2) * t) * |∑ n ∈ Finset.Icc 1 N, _| * |∑ n ∈ Finset.Icc 1 N, _|
          = Real.exp (-(m ^ 2) * t) * (|∑ n ∈ Finset.Icc 1 N, _| * |∑ n ∈ Finset.Icc 1 N, _|) := by ring
        _ ≤ Real.exp (-(m ^ 2) * t) * (2 * S1 * (2 * S1)) := mul_le_mul_of_nonneg_left hpr (Real.exp_pos _).le
        _ = (4 * S1 ^ 2) * Real.exp (-(m ^ 2) * t) := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := hδ.trans (Set.mem_Ioi.mp ht)
      have hlim1 : ∀ u v : ℝ, Tendsto (fun (N : ℕ) => ∑ n ∈ Finset.Icc 1 N,
          Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v) atTop (𝓝 (dirHeatKernel1D t u v)) := fun u v => by
        rw [dirHeatKernel1D_eq_tsum_sin ht0 u v]
        have hs : Summable (fun n : ℕ => Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) * sin1D n u * sin1D n v) := by
          have h1 : Summable (fun n : ℕ => 2 * (Real.exp (-(Real.pi ^ 2 * t))) ^ n) :=
            (summable_geometric_of_lt_one (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (by linarith [show 0 < Real.pi ^ 2 * t by positivity]))).mul_left 2
          refine Summable.of_norm_bounded h1 fun n => ?_
          rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
          have hs2 : |sin1D n u| * |sin1D n v| ≤ 2 := by
            calc _ ≤ Real.sqrt 2 * Real.sqrt 2 := mul_le_mul (abs_sin1D_le n u) (abs_sin1D_le n v) (abs_nonneg _) (Real.sqrt_nonneg _)
              _ = 2 := Real.mul_self_sqrt (by norm_num)
          have hexp : Real.exp (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t) ≤ (Real.exp (-(Real.pi ^ 2 * t))) ^ n := by
            rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              rcases n with _ | k; · simp
              · have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; push_cast; nlinarith
            have hpt : 0 ≤ Real.pi ^ 2 * t := by positivity
            nlinarith
          nlinarith [Real.exp_pos (-(Real.pi ^ 2 * (n : ℝ) ^ 2) * t), abs_nonneg (sin1D n u), abs_nonneg (sin1D n v)]
        have hts := hs.hasSum.tendsto_sum_nat
        refine (hts.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
        dsimp only [Function.comp_apply]
        rw [Finset.sum_range_succ']
        have h0 : sin1D 0 u = 0 := by simp [sin1D]
        simp only [h0, mul_zero, zero_mul, add_zero]
        exact Finset.sum_nbij (fun k => k + 1)
          (fun k hk => by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
          (fun a _ b _ h => by dsimp only at h; omega)
          (fun n hn => ⟨n - 1, by simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega,
            by simp only [Finset.mem_coe, Finset.mem_Icc] at hn; dsimp only; omega⟩)
          (fun _ _ => rfl)
      exact (tendsto_const_nhds.mul (hlim1 x.1 y.1)).mul (hlim1 x.2 y.2)

/-! ### 4. Convexity and Affine-Rescaling Helpers for Free-Field `L⁴` Moments -/

theorem pow_four_le_split {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    a ^ 4 ≤ (1 + δ) ^ 3 * b ^ 4 + (1 + δ⁻¹) ^ 3 * (a - b) ^ 4 := by
  let p : ℝ := (1 + δ)⁻¹; let q : ℝ := δ * (1 + δ)⁻¹
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hpq : p + q = 1 := by dsimp only [p, q]; field_simp [(by linarith : 1 + δ ≠ 0)]
  let u : ℝ := (1 + δ) * |b|; let v : ℝ := (1 + δ⁻¹) * |a - b|
  have hpu : p * u = |b| := by dsimp only [p, u]; field_simp [(by linarith : 1 + δ ≠ 0)]
  have hqv : q * v = |a - b| := by dsimp only [q, v]; field_simp [hδ.ne', (by linarith : 1 + δ ≠ 0)]; ring
  have hu0 : u ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (mul_nonneg (by positivity) (abs_nonneg _))
  have hv0 : v ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (mul_nonneg (by positivity) (abs_nonneg _))
  have hconv := (convexOn_pow 4).2 hu0 hv0 hp hq hpq
  simp only [smul_eq_mul] at hconv
  have habs : |a| ≤ |b| + |a - b| := by have := abs_add_le b (a - b); simpa [add_sub_cancel] using this
  have h4a : a ^ 4 ≤ (|b| + |a - b|) ^ 4 := by
    calc a ^ 4 = |a| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (|b| + |a - b|) ^ 4 := pow_le_pow_left₀ (abs_nonneg a) habs 4
  have hpu4 : p * u ^ 4 = (1 + δ) ^ 3 * b ^ 4 := by
    dsimp only [p, u]
    rw [mul_pow, show |b| ^ 4 = b ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    field_simp [(by linarith : 1 + δ ≠ 0)]
  have hqv4 : q * v ^ 4 = (1 + δ⁻¹) ^ 3 * (a - b) ^ 4 := by
    dsimp only [q, v]
    rw [mul_pow, show |a - b| ^ 4 = (a - b) ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    field_simp [hδ.ne', (by linarith : 1 + δ ≠ 0)]; ring
  rw [hpu, hqv, hpu4, hqv4] at hconv; exact h4a.trans hconv

theorem integral_affine2_eq {F : ℝ × ℝ → ℝ} (hF_int : Integrable F volume) :
    Integrable (fun x : ℝ × ℝ => F ((x.1 - 1 / 2) / 2, (x.2 - 1 / 2) / 2)) volume ∧
    ∫ x : ℝ × ℝ, F ((x.1 - 1 / 2) / 2, (x.2 - 1 / 2) / 2) = 4 * ∫ z : ℝ × ℝ, F z := by
  have h1 : Integrable (fun x : ℝ × ℝ => F ((2 : ℝ)⁻¹ • x)) volume :=
    hF_int.comp_smul (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
  have h2 : Integrable (fun x : ℝ × ℝ => F ((2 : ℝ)⁻¹ • (x - ((1 / 2 : ℝ), (1 / 2 : ℝ))))) volume :=
    h1.comp_sub_right ((1 / 2 : ℝ), (1 / 2 : ℝ))
  have hrew : (fun x : ℝ × ℝ => F ((x.1 - 1 / 2) / 2, (x.2 - 1 / 2) / 2)) =
      fun x => F ((2 : ℝ)⁻¹ • (x - ((1 / 2 : ℝ), (1 / 2 : ℝ)))) := funext fun x => by
    congr 1; ext <;> simp [div_eq_inv_mul]
  have hint : Integrable (fun x : ℝ × ℝ => F ((x.1 - 1 / 2) / 2, (x.2 - 1 / 2) / 2)) volume := by
    rw [hrew]; exact h2
  refine ⟨hint, ?_⟩
  change ∫ x : ℝ × ℝ, F ((x.1 - 1 / 2) / 2, (x.2 - 1 / 2) / 2) ∂(volume.prod volume) =
    4 * ∫ z : ℝ × ℝ, F z ∂(volume.prod volume)
  rw [MeasureTheory.integral_prod _ hint, MeasureTheory.integral_prod _ hF_int]
  have hinner : ∀ x₁ : ℝ, ∫ x₂ : ℝ, F ((x₁ - 1 / 2) / 2, (x₂ - 1 / 2) / 2) =
      2 * ∫ z₂ : ℝ, F ((x₁ - 1 / 2) / 2, z₂) := fun x₁ => by
    have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (f := fun t => F ((x₁ - 1 / 2) / 2, t / 2)) (1 / 2 : ℝ)
    rw [htr, Measure.integral_comp_div (fun z₂ => F ((x₁ - 1 / 2) / 2, z₂)) 2,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul]
  simp_rw [hinner, integral_const_mul]
  have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (f := fun t => ∫ z₂ : ℝ, F (t / 2, z₂)) (1 / 2 : ℝ)
  rw [htr, Measure.integral_comp_div (fun z₁ => ∫ z₂ : ℝ, F (z₁, z₂)) 2,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), smul_eq_mul]; ring

theorem integrable_and_integral_affine4 {Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hΦ_m : Measurable Φ) (hΦ_int : Integrable Φ volume) :
    let aff : ℝ × ℝ → ℝ × ℝ := fun x => ((x.1 - 1 / 2) / 2, (x.2 - 1 / 2) / 2)
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Φ (aff p.1, aff p.2)) volume ∧
    ∫ p : (ℝ × ℝ) × (ℝ × ℝ), Φ (aff p.1, aff p.2) = 16 * ∫ q : (ℝ × ℝ) × (ℝ × ℝ), Φ q := by
  intro aff
  have haff_m : Measurable aff :=
    ((measurable_fst.sub measurable_const).div_const 2).prodMk ((measurable_snd.sub measurable_const).div_const 2)
  have hΨ_m : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Φ (aff p.1, aff p.2)) :=
    hΦ_m.comp ((haff_m.comp measurable_fst).prodMk (haff_m.comp measurable_snd))
  have hΦ_prod : Integrable Φ (volume.prod volume) := hΦ_int
  have hnorm_x : Integrable (fun z : ℝ × ℝ => ∫ w : ℝ × ℝ, ‖Φ (z, w)‖) volume := hΦ_prod.norm.integral_prod_left
  have hnorm_aff := integral_affine2_eq hnorm_x
  have hae_y : ∀ᵐ z : ℝ × ℝ, Integrable (fun w : ℝ × ℝ => Φ (z, w)) volume := hΦ_prod.prod_right_ae
  have hae_x : ∀ᵐ x : ℝ × ℝ, Integrable (fun w : ℝ × ℝ => Φ (aff x, w)) volume := by
    have hns : volume {z : ℝ × ℝ | ¬ Integrable (fun w : ℝ × ℝ => Φ (z, w)) volume} = 0 := ae_iff.mp hae_y
    have hpre : {x : ℝ × ℝ | ¬ Integrable (fun w : ℝ × ℝ => Φ (aff x, w)) volume} =
        aff ⁻¹' {z : ℝ × ℝ | ¬ Integrable (fun w : ℝ × ℝ => Φ (z, w)) volume} := rfl
    rw [ae_iff, hpre]
    have hmp : Measure.QuasiMeasurePreserving aff volume volume := by
      have h1 : Measure.QuasiMeasurePreserving (fun x : ℝ × ℝ => (2 : ℝ)⁻¹ • x) volume volume :=
        Measure.quasiMeasurePreserving_smul volume (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
      have h2 : Measure.QuasiMeasurePreserving (fun x : ℝ × ℝ => x - ((1 / 2 : ℝ), (1 / 2 : ℝ))) volume volume :=
        (measurePreserving_sub_right volume ((1 / 2 : ℝ), (1 / 2 : ℝ))).quasiMeasurePreserving
      have heq : aff = (fun x : ℝ × ℝ => (2 : ℝ)⁻¹ • x) ∘ (fun x : ℝ × ℝ => x - ((1 / 2 : ℝ), (1 / 2 : ℝ))) :=
        funext fun x => by dsimp only [aff, Function.comp_apply]; ext <;> simp [div_eq_inv_mul]
      rw [heq]; exact h1.comp h2
    exact hmp.preimage_null hns
  have hΨ_int : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Φ (aff p.1, aff p.2)) (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff hΨ_m.aestronglyMeasurable]
    refine ⟨hae_x.mono fun x hx => (integral_affine2_eq hx).1, ?_⟩
    refine (hnorm_aff.1.const_mul 4).congr (hae_x.mono fun x hx => ?_)
    exact ((integral_affine2_eq hx.norm).2).symm
  refine ⟨hΨ_int, ?_⟩
  change ∫ p : (ℝ × ℝ) × (ℝ × ℝ), Φ (aff p.1, aff p.2) ∂(volume.prod volume) =
    16 * ∫ q : (ℝ × ℝ) × (ℝ × ℝ), Φ q ∂(volume.prod volume)
  rw [MeasureTheory.integral_prod _ hΨ_int, MeasureTheory.integral_prod _ hΦ_prod]
  have hcongr : ∫ x : ℝ × ℝ, ∫ y : ℝ × ℝ, Φ (aff x, aff y) =
      4 * ∫ x : ℝ × ℝ, ∫ w : ℝ × ℝ, Φ (aff x, w) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hae_x.mono fun x hx => (integral_affine2_eq hx).2)
  rw [hcongr, (integral_affine2_eq hΦ_prod.integral_prod_left).2]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
