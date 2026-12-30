/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.Green3DFourier

/-!
# Two-Sided `1 / R` Coulomb Decay of the 3D Lattice Green's Function `green3D R`

Proves explicit two-sided `1 / R` Coulomb bounds on the 3D lattice Green's function `green3D R`
(`Green3DFourier.lean`) for EVERY integer separation `R ≥ 1`:

1. `green3D_le_const_div`: `green3D R ≤ 51 / R` (splitting `(0, ∞)` at `R / 4` and `R²`, combining
   exponential tilting on `(0, R/4]`, the semigroup off-diagonal torus bound on `(R/4, R²]`, and
   `t^{-3/2}` decay on `(R², ∞)`).
2. `green3D_ge_const_div`: `(1 / 51840) / R ≤ green3D R` (restricting to `[18 R², 36 R²]` with
   pointwise lower bounds `rw1D t 0 ≥ 1 / (12 √t)` and `rw1D t R ≥ 1 / (30 √t)`).
3. `green3D_two_sided_coulomb`: `(1 / 51840) / R ≤ green3D R ≤ 51 / R` for all `R ≥ 1`.
4. `green3D_zero_pos`: `0 < green3D 0`.
-/

open scoped Real BigOperators
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

noncomputable section

private lemma exp_ge_sq_div_two {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h; linarith

/-- **3D Coulomb Upper Bound (`∀ R ≥ 1`):** `green3D R ≤ 51 / R`. -/
theorem green3D_le_const_div {R : ℕ} (hR : 1 ≤ R) :
    green3D R ≤ 51 / (R : ℝ) := by
  have hRPos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set a : ℝ := (R : ℝ) / 4
  set b : ℝ := (R : ℝ) ^ 2
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hInt := integrableOn_rw1D_cube (R : ℤ)
  have hSplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => if h1 : t ≤ a then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1),
      fun h => h.elim (fun h => h.1) (fun h => lt_trans ha0 h)⟩
  have hSplit2 : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h => if h1 : t ≤ b then Or.inl ⟨h, h1⟩ else Or.inr (lt_of_not_ge h1),
      fun h => h.elim (fun h => h.1) (fun h => lt_of_le_of_lt hab h)⟩
  have hDisj1 : Disjoint (Set.Ioc 0 a) (Set.Ioi a) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hDisj2 : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  unfold green3D
  rw [hSplit1, setIntegral_union hDisj1 measurableSet_Ioi
    (hInt.mono_set (by rw [hSplit1]; exact Set.subset_union_left))
    (hInt.mono_set (by rw [hSplit1]; exact Set.subset_union_right)),
    hSplit2, setIntegral_union hDisj2 measurableSet_Ioi
    (hInt.mono_set (by rw [hSplit1, hSplit2]; exact Set.subset_union_of_subset_right Set.subset_union_left _))
    (hInt.mono_set (by rw [hSplit1, hSplit2]; exact Set.subset_union_of_subset_right Set.subset_union_right _))]
  -- Piece 1: `(0, R/4]` via exponential tilting (`lam = 1`)
  have hP1 : ∫ t in Set.Ioc 0 a, (rw1D t 0) ^ 2 * rw1D t (R : ℤ) ≤ 2 / (R : ℝ) := by
    have hBound : ∀ t ∈ Set.Ioc 0 a, (rw1D t 0) ^ 2 * rw1D t (R : ℤ) ≤ Real.exp (-(R : ℝ) / 2) := fun t ht => by
      have hCosh : Real.cosh 1 - 1 ≤ 1 := by
        rw [Real.cosh_eq]
        have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
        linarith
      have hChern : Real.exp (R : ℝ) * rw1D t (R : ℤ) ≤ Real.exp (2 * t * (Real.cosh 1 - 1)) := by
        have hSum := tsum_exp_mul_rw1D ht.1.le 1
        rw [← hSum.2]
        have hLe := hSum.1.le_tsum (R : ℤ) fun n _ => mul_nonneg (Real.exp_pos _).le (rw1D_nonneg ht.1.le n)
        simpa using hLe
      have hRW : rw1D t (R : ℤ) ≤ Real.exp (-(R : ℝ) / 2) := by
        calc rw1D t (R : ℤ)
            = Real.exp (-(R : ℝ)) * (Real.exp (R : ℝ) * rw1D t (R : ℤ)) := by
              rw [← mul_assoc, ← Real.exp_add]; simp
          _ ≤ Real.exp (-(R : ℝ)) * Real.exp (2 * t * (Real.cosh 1 - 1)) :=
              mul_le_mul_of_nonneg_left hChern (Real.exp_pos _).le
          _ = Real.exp (-(R : ℝ) + 2 * t * (Real.cosh 1 - 1)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(R : ℝ) / 2) := Real.exp_le_exp.mpr (by dsimp [a] at ht; nlinarith [ht.1, ht.2])
      have h0le := rw1D_le_one ht.1.le 0; have h0nn := rw1D_nonneg ht.1.le 0; have hrnn := rw1D_nonneg ht.1.le (R : ℤ)
      have hSq : (rw1D t 0) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hM := setIntegral_mono_on (hInt.mono_set (by rw [hSplit1]; exact Set.subset_union_left))
      (integrableOn_const (C := Real.exp (-(R : ℝ) / 2)) (hs := by simp [Real.volume_Ioc])) measurableSet_Ioc hBound
    simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal ha0.le] at hM
    have hExpLe : Real.exp (-(R : ℝ) / 2) ≤ 8 / (R : ℝ) ^ 2 := by
      have hGe := exp_ge_sq_div_two (show (0 : ℝ) ≤ (R : ℝ) / 2 by positivity)
      rw [show (-(R : ℝ) / 2) = -((R : ℝ) / 2) by ring, Real.exp_neg,
        inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      nlinarith
    calc ∫ t in Set.Ioc 0 a, (rw1D t 0) ^ 2 * rw1D t (R : ℤ)
        ≤ a * Real.exp (-(R : ℝ) / 2) := hM
      _ ≤ ((R : ℝ) / 4) * (8 / (R : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hExpLe ha0.le
      _ = 2 / (R : ℝ) := by field_simp [hRPos.ne']; ring
  -- Piece 2: `(R/4, R²]` via torus off-diagonal semigroup bound
  have hP2 : ∫ t in Set.Ioc a b, (rw1D t 0) ^ 2 * rw1D t (R : ℤ) ≤ 48 / (R : ℝ) := by
    let M : ℕ := 4 * R
    have : NeZero M := ⟨by omega⟩
    have hDistR : torusDist1D M ((R : ℤ) : ZMod M) = R := by
      unfold torusDist1D
      have hVal : (((R : ℤ) : ZMod M)).val = R := by
        rw [Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
      rw [hVal]; omega
    have hBound : ∀ t ∈ Set.Ioc a b, (rw1D t 0) ^ 2 * rw1D t (R : ℤ) ≤ 24 / (R : ℝ) ^ 2 * t ^ (-(1 / 2 : ℝ)) := fun t ht => by
      have ht0 : 0 < t := lt_trans ha0 ht.1
      have hSqrtPos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
      have h0 := rw1D_zero_le_inv_two_sqrt ht0
      have h0Sq : (rw1D t 0) ^ 2 ≤ 1 / (4 * t) := by
        calc (rw1D t 0) ^ 2 ≤ (1 / (2 * Real.sqrt t)) ^ 2 := pow_le_pow_left₀ (rw1D_nonneg ht0.le 0) h0 2
          _ = 1 / (4 * t) := by rw [div_pow, one_pow, mul_pow, Real.sq_sqrt ht0.le]; norm_num
      set lam : ℝ := (R : ℝ) / (4 * t)
      have hlam0 : 0 ≤ lam := by positivity
      have hlam1 : lam ≤ 1 := by dsimp [lam, a] at *; rw [div_le_one (by positivity)]; linarith [ht.1]
      have hHeat := (rw1D_le_torusHeat1D M ht0.le (R : ℤ)).trans
        (torusHeat1D_offdiag_le M ht0.le ((R : ℤ) : ZMod M) hlam0 hlam1)
      have hZero : torusHeat1D M (t / 2) 0 ≤ 3 / (2 * Real.sqrt t) := by
        refine (torusHeat1D_zero_le M (by linarith)).trans ?_
        have h1 : (1 : ℝ) / (M : ℝ) ≤ 1 / (2 * Real.sqrt t) := by
          have hSqrtLe : Real.sqrt t ≤ (R : ℝ) := by
            rw [← Real.sqrt_sq hRPos.le]; exact Real.sqrt_le_sqrt ht.2
          have hM : (M : ℝ) = 4 * (R : ℝ) := by dsimp [M]; push_cast; ring
          rw [hM]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : 1 / (2 * Real.sqrt (t / 2)) ≤ 1 / Real.sqrt t := by
          have hSq2 : Real.sqrt t ≤ 2 * Real.sqrt (t / 2) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
            exact Real.sqrt_le_sqrt (by linarith)
          exact one_div_le_one_div_of_le hSqrtPos hSq2
        have hSum : 1 / (2 * Real.sqrt t) + 1 / Real.sqrt t = 3 / (2 * Real.sqrt t) := by ring
        linarith
      have hExpArg : -lam * ((torusDist1D M ((R : ℤ) : ZMod M) : ℝ) / 2) + t * lam ^ 2 =
          -((R : ℝ) ^ 2 / (16 * t)) := by
        rw [hDistR]; dsimp [lam]; field_simp [ht0.ne']; ring
      have hExpInv : Real.exp (-((R : ℝ) ^ 2 / (16 * t))) ≤ 16 * t / (R : ℝ) ^ 2 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
        have hAdd := Real.add_one_le_exp ((R : ℝ) ^ 2 / (16 * t))
        have : (R : ℝ) ^ 2 / (16 * t) ≤ Real.exp ((R : ℝ) ^ 2 / (16 * t)) := by linarith
        have hMul := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 16 * t)
        have hEq : (R : ℝ) ^ 2 / (16 * t) * (16 * t) = (R : ℝ) ^ 2 := by field_simp [ht0.ne']
        linarith
      have hRWR : rw1D t (R : ℤ) ≤ (6 / Real.sqrt t) * (16 * t / (R : ℝ) ^ 2) := by
        rw [hExpArg] at hHeat
        calc rw1D t (R : ℤ)
            ≤ 4 * (3 / (2 * Real.sqrt t)) * Real.exp (-((R : ℝ) ^ 2 / (16 * t))) :=
              hHeat.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hZero (by norm_num)) (Real.exp_pos _).le)
          _ = (6 / Real.sqrt t) * Real.exp (-((R : ℝ) ^ 2 / (16 * t))) := by ring
          _ ≤ (6 / Real.sqrt t) * (16 * t / (R : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hExpInv (by positivity)
      calc (rw1D t 0) ^ 2 * rw1D t (R : ℤ)
          ≤ (1 / (4 * t)) * ((6 / Real.sqrt t) * (16 * t / (R : ℝ) ^ 2)) :=
            mul_le_mul h0Sq hRWR (rw1D_nonneg ht0.le _) (by positivity)
        _ = 24 / (R : ℝ) ^ 2 * (1 / Real.sqrt t) := by field_simp [ht0.ne', hSqrtPos.ne', hRPos.ne']; ring
        _ = 24 / (R : ℝ) ^ 2 * t ^ (-(1 / 2 : ℝ)) := by
            congr 1; rw [Real.sqrt_eq_rpow, Real.rpow_neg ht0.le, one_div]
    have hDom : IntegrableOn (fun t : ℝ => 24 / (R : ℝ) ^ 2 * t ^ (-(1 / 2 : ℝ))) (Set.Ioc a b) := by
      have hCont : ContinuousOn (fun t : ℝ => 24 / (R : ℝ) ^ 2 * t ^ (-(1 / 2 : ℝ))) (Set.Icc a b) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le ha0 ht.1).ne')
      exact hCont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hM := setIntegral_mono_on
      (hInt.mono_set (by rw [hSplit1, hSplit2]; exact Set.subset_union_of_subset_right Set.subset_union_left _))
      hDom measurableSet_Ioc hBound
    have hEval : ∫ t in Set.Ioc a b, t ^ (-(1 / 2 : ℝ)) =
        (b ^ (-(1 / 2 : ℝ) + 1) - a ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1) := by
      rw [← intervalIntegral.integral_of_le hab, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
    rw [integral_const_mul, hEval] at hM
    have hbPow : b ^ (-(1 / 2 : ℝ) + 1) = (R : ℝ) := by
      dsimp [b]; rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul hRPos.le]; norm_num
    have haPow : 0 ≤ a ^ (-(1 / 2 : ℝ) + 1) := Real.rpow_nonneg ha0.le _
    rw [hbPow, show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num] at hM
    have hNum : 24 / (R : ℝ) ^ 2 * (((R : ℝ) - a ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ≤ 48 / (R : ℝ) := by
      have : ((R : ℝ) - a ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ) ≤ 2 * (R : ℝ) := by linarith
      calc 24 / (R : ℝ) ^ 2 * (((R : ℝ) - a ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ))
          ≤ 24 / (R : ℝ) ^ 2 * (2 * (R : ℝ)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 48 / (R : ℝ) := by field_simp [hRPos.ne']; ring
    linarith
  -- Piece 3: `(R², ∞)` via `(1 / (2 √t))³`
  have hP3 : ∫ t in Set.Ioi b, (rw1D t 0) ^ 2 * rw1D t (R : ℤ) ≤ 1 / (4 * (R : ℝ)) := by
    have hb0 : 0 < b := by positivity
    have hDom : IntegrableOn (fun t : ℝ => (1 / 8 : ℝ) * t ^ (-(3 / 2 : ℝ))) (Set.Ioi b) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hb0).const_mul (1 / 8)
    have hM := setIntegral_mono_on
      (hInt.mono_set (by rw [hSplit1, hSplit2]; exact Set.subset_union_of_subset_right Set.subset_union_right _))
      hDom measurableSet_Ioi fun t ht => by
        have ht0 : 0 < t := lt_trans hb0 ht
        have h0 := rw1D_zero_le_inv_two_sqrt ht0
        have hn := rw1D_le_rw1D_zero ht0.le (R : ℤ)
        have hnn := rw1D_nonneg ht0.le 0
        calc (rw1D t 0) ^ 2 * rw1D t (R : ℤ)
            ≤ (1 / (2 * Real.sqrt t)) ^ 2 * (1 / (2 * Real.sqrt t)) :=
              mul_le_mul (pow_le_pow_left₀ hnn h0 2) (hn.trans h0) (rw1D_nonneg ht0.le _) (by positivity)
          _ = (1 / 8 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
              have : (Real.sqrt t) ^ 3 = t ^ (3 / 2 : ℝ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
              rw [Real.rpow_neg ht0.le, ← this]; ring
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hb0] at hM
    have hbPow : b ^ (-(3 / 2 : ℝ) + 1) = 1 / (R : ℝ) := by
      dsimp [b]; rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul hRPos.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
    rw [hbPow] at hM
    have hEq : (1 / 8 : ℝ) * (-(1 / (R : ℝ)) / (-(3 / 2 : ℝ) + 1)) = 1 / (4 * (R : ℝ)) := by ring
    linarith
  have h14 : 1 / (4 * (R : ℝ)) ≤ 1 / (R : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one hRPos (by linarith)
  have hSum51 : 2 / (R : ℝ) + 48 / (R : ℝ) + 1 / (R : ℝ) = 51 / (R : ℝ) := by ring
  linarith

private lemma rw1D_zero_ge_inv_twelve_sqrt {t : ℝ} (ht : 1 ≤ t) :
    1 / (12 * Real.sqrt t) ≤ rw1D t 0 := by
  have ht0 : 0 < t := by linarith
  have hSqrt1 : 1 ≤ Real.sqrt t := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
  have hSqrtPos : 0 < Real.sqrt t := by linarith
  set δ : ℝ := 1 / Real.sqrt t
  have hδPos : 0 < δ := by positivity
  have hδPi : δ ≤ Real.pi := by
    have : δ ≤ 1 := div_le_one_of_le₀ hSqrt1 hSqrtPos.le
    linarith [Real.pi_gt_three]
  rw [rw1D_eq_integral ht0.le 0]
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
  rw [← integral_Ioc_eq_integral_Ioo]
  have hCont : Continuous (fun θ : ℝ => Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) := by fun_prop
  have hIntBig : IntegrableOn (fun θ : ℝ => Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) (Set.Ioc (-Real.pi) Real.pi) :=
    hCont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hSub : Set.Ioc (-δ) δ ⊆ Set.Ioc (-Real.pi) Real.pi :=
    Set.Ioc_subset_Ioc (by linarith) hδPi
  have hMono1 : ∫ θ in Set.Ioc (-δ) δ, Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) ≤
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) :=
    setIntegral_mono_set hIntBig (ae_of_all _ fun _ => (Real.exp_pos _).le) hSub.eventuallyLE
  have hMono2 : (2 * δ) * (1 / 3) ≤ ∫ θ in Set.Ioc (-δ) δ, Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) := by
    have hM := setIntegral_mono_on (integrableOn_const (C := (1 / 3 : ℝ)) (hs := by simp [Real.volume_Ioc]))
      (hIntBig.mono_set hSub) measurableSet_Ioc fun θ hθ => by
        have hAbs : |θ| ≤ δ := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
        have hSin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
        have hSinSq : 4 * (Real.sin (θ / 2)) ^ 2 ≤ θ ^ 2 := by
          have : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) hSin 2
          linarith
        have hθSq : t * θ ^ 2 ≤ 1 := by
          have : θ ^ 2 ≤ δ ^ 2 := by rw [← sq_abs θ]; exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
          have hδSq : δ ^ 2 = 1 / t := by dsimp [δ]; rw [div_pow, one_pow, Real.sq_sqrt ht0.le]
          rw [hδSq] at this
          have := mul_le_mul_of_nonneg_left this ht0.le
          rwa [mul_one_div_cancel ht0.ne'] at this
        have hExp1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos 1) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
        exact hExp1.trans (Real.exp_le_exp.mpr (by nlinarith))
    simpa [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal hδPos.le,
      show δ - (-δ) = 2 * δ by ring] using hM
  have hPi4 : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  calc 1 / (12 * Real.sqrt t)
      ≤ 1 / (2 * Real.pi) * ((2 * δ) * (1 / 3)) := by
        dsimp [δ]; rw [show 1 / (2 * Real.pi) * (2 * (1 / Real.sqrt t) * (1 / 3)) =
          1 / (3 * Real.pi * Real.sqrt t) by field_simp [Real.pi_pos.ne', hSqrtPos.ne']]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ ≤ 1 / (2 * Real.pi) * ∫ θ in Set.Ioc (-Real.pi) Real.pi, Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (hMono2.trans hMono1) (by positivity)

private lemma rw1D_ge_inv_thirty_sqrt {R : ℕ} (hR : 1 ≤ R) {t : ℝ} (ht : 18 * (R : ℝ) ^ 2 ≤ t) :
    1 / (30 * Real.sqrt t) ≤ rw1D t (R : ℤ) := by
  have hRPos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hSqrtPos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hSqrt4R : 4 * (R : ℝ) ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (R : ℝ))]
    exact Real.sqrt_le_sqrt (by nlinarith)
  set c : ℝ := Real.pi / (2 * (R : ℝ))
  set δ : ℝ := 1 / Real.sqrt t
  have hδPos : 0 < δ := by positivity
  have hδLeC : δ ≤ c := by
    dsimp [δ, c]; rw [div_le_div_iff₀ hSqrtPos (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hcLePi : c ≤ Real.pi := by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    dsimp [c]; exact div_le_self Real.pi_pos.le (by linarith)
  rw [rw1D_eq_integral ht0.le (R : ℤ), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hComm : (fun θ : ℝ => Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) * Real.cos (((R : ℤ) : ℝ) * θ)) =
      fun θ => Real.cos (((R : ℤ) : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) :=
    funext fun _ => mul_comm _ _
  rw [hComm]
  have hEven : (∫ θ in -Real.pi..Real.pi, Real.cos (((R : ℤ) : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) =
      2 * ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) := by
    rw [Int.cast_natCast, ← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (b := 0)]
    have hNeg : (∫ θ in -Real.pi..0, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) := by
      have hSub := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (f := fun θ => Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2))
      simp only [neg_zero] at hSub
      rw [← hSub]; refine intervalIntegral.integral_congr fun θ _ => ?_
      simp [mul_neg, neg_div, Real.cos_neg, Real.sin_neg]
    linarith
  rw [hEven, ← intervalIntegral.integral_add_adjacent_intervals
    (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) c)
    (Continuous.intervalIntegrable (by fun_prop) c Real.pi)]
  have hMain : δ / 6 ≤ ∫ θ in (0 : ℝ)..c, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) δ)
      (Continuous.intervalIntegrable (by fun_prop) δ c)]
    have hNonneg2 : 0 ≤ ∫ θ in δ..c, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) := by
      refine intervalIntegral.integral_nonneg hδLeC fun θ hθ => mul_nonneg ?_ (Real.exp_pos _).le
      refine Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hθ.1], ?_⟩
      dsimp [c] at hθ; have := mul_le_mul_of_nonneg_left hθ.2 hRPos.le
      rw [show (R : ℝ) * (Real.pi / (2 * (R : ℝ))) = Real.pi / 2 by field_simp [hRPos.ne']] at this
      exact this
    have hCore : δ / 6 ≤ ∫ θ in (0 : ℝ)..δ, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) := by
      have hM := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => (1 / 6 : ℝ))
        (g := fun θ : ℝ => Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)) hδPos.le
        intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) 0 δ) fun θ hθ => by
          have hCos : (1 / 2 : ℝ) ≤ Real.cos ((R : ℝ) * θ) := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := (R : ℝ) * θ)
            have hRx : (R : ℝ) * θ ≤ 1 / 4 := by
              have h1' : (R : ℝ) * θ ≤ (R : ℝ) * δ := mul_le_mul_of_nonneg_left hθ.2 hRPos.le
              dsimp [δ] at h1'
              have h2' : (R : ℝ) * (1 / Real.sqrt t) ≤ 1 / 4 := by
                rw [mul_one_div, div_le_div_iff₀ hSqrtPos (by norm_num)]; linarith
              linarith
            have hRx0 : 0 ≤ (R : ℝ) * θ := mul_nonneg hRPos.le hθ.1
            nlinarith
          have hSinSq : 4 * (Real.sin (θ / 2)) ^ 2 ≤ θ ^ 2 := by
            have : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
            have h2 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
              rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
              exact pow_le_pow_left₀ (abs_nonneg _) this 2
            linarith
          have hθSq : t * θ ^ 2 ≤ 1 := by
            have h1' : θ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hθ.1 hθ.2 2
            have hδSq : δ ^ 2 = 1 / t := by dsimp [δ]; rw [div_pow, one_pow, Real.sq_sqrt ht0.le]
            rw [hδSq] at h1'
            have := mul_le_mul_of_nonneg_left h1' ht0.le
            rwa [mul_one_div_cancel ht0.ne'] at this
          have hExp : (1 / 3 : ℝ) ≤ Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) := by
            have hE1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
              rw [Real.exp_neg, inv_eq_one_div]
              exact one_div_le_one_div_of_le (Real.exp_pos 1) (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
            exact hE1.trans (Real.exp_le_exp.mpr (by nlinarith))
          nlinarith
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hM; linarith
    linarith
  have hTail : -(Real.pi * (R : ℝ) / (40 * t)) ≤
      ∫ θ in c..Real.pi, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) := by
    have hUpper : ∫ θ in c..Real.pi, Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) ≤
        Real.pi * (R : ℝ) / (40 * t) := by
      have hPt : ∀ θ ∈ Set.Icc c Real.pi,
          Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) ≤ (Real.pi ^ 2 / (80 * t)) * (1 / θ ^ 2) := fun θ hθ => by
        have hcPos : 0 < c := by positivity
        have hθPos : 0 < θ := lt_of_lt_of_le hcPos hθ.1
        have hJordan : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
          Real.mul_le_sin (by linarith) (by linarith [hθ.2])
        have hSinLb : (4 * t / Real.pi ^ 2) * θ ^ 2 ≤ 4 * t * (Real.sin (θ / 2)) ^ 2 := by
          have hSq : (θ / Real.pi) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have : (2 / Real.pi) * (θ / 2) = θ / Real.pi := by ring
            linarith
          have hMul := mul_le_mul_of_nonneg_left hSq (by positivity : 0 ≤ 4 * t)
          have hEq : 4 * t * (θ / Real.pi) ^ 2 = (4 * t / Real.pi ^ 2) * θ ^ 2 := by ring
          linarith
        have hSplitExp : Real.exp (-((4 * t / Real.pi ^ 2) * θ ^ 2)) =
            Real.exp (-((2 * t / Real.pi ^ 2) * θ ^ 2)) * Real.exp (-((2 * t / Real.pi ^ 2) * θ ^ 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hFirst : Real.exp (-((2 * t / Real.pi ^ 2) * θ ^ 2)) ≤ 1 / 40 := by
          have hArg : 9 ≤ (2 * t / Real.pi ^ 2) * θ ^ 2 := by
            have hθ2 : c ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hcPos.le hθ.1 2
            have hc2 : (2 * t / Real.pi ^ 2) * c ^ 2 = t / (2 * (R : ℝ) ^ 2) := by
              dsimp [c]; field_simp [Real.pi_pos.ne', hRPos.ne']
            have h9 : 9 ≤ t / (2 * (R : ℝ) ^ 2) := by rw [le_div_iff₀ (by positivity)]; linarith
            nlinarith [mul_le_mul_of_nonneg_left hθ2 (by positivity : 0 ≤ 2 * t / Real.pi ^ 2)]
          have h40 : (40 : ℝ) ≤ Real.exp 9 := by linarith [exp_ge_sq_div_two (by norm_num : (0 : ℝ) ≤ 9)]
          calc Real.exp (-((2 * t / Real.pi ^ 2) * θ ^ 2))
              ≤ Real.exp (-9) := Real.exp_le_exp.mpr (by linarith)
            _ = 1 / Real.exp 9 := by rw [Real.exp_neg, one_div]
            _ ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) h40
        have hSecond : Real.exp (-((2 * t / Real.pi ^ 2) * θ ^ 2)) ≤ Real.pi ^ 2 / (2 * t * θ ^ 2) := by
          rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          have hAdd := Real.add_one_le_exp ((2 * t / Real.pi ^ 2) * θ ^ 2)
          have hLe : (2 * t / Real.pi ^ 2) * θ ^ 2 ≤ Real.exp ((2 * t / Real.pi ^ 2) * θ ^ 2) := by linarith
          have hMul := mul_le_mul_of_nonneg_left hLe (by positivity : 0 ≤ Real.pi ^ 2)
          have hEq : Real.pi ^ 2 * ((2 * t / Real.pi ^ 2) * θ ^ 2) = 2 * t * θ ^ 2 := by
            field_simp [Real.pi_pos.ne']
          linarith
        calc Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2)
            ≤ Real.exp (-((4 * t / Real.pi ^ 2) * θ ^ 2)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (-((2 * t / Real.pi ^ 2) * θ ^ 2)) * Real.exp (-((2 * t / Real.pi ^ 2) * θ ^ 2)) := hSplitExp
          _ ≤ (1 / 40) * (Real.pi ^ 2 / (2 * t * θ ^ 2)) :=
              mul_le_mul hFirst hSecond (Real.exp_pos _).le (by norm_num)
          _ = (Real.pi ^ 2 / (80 * t)) * (1 / θ ^ 2) := by ring
      have hInvInt : IntervalIntegrable (fun θ : ℝ => (Real.pi ^ 2 / (80 * t)) * (1 / θ ^ 2)) volume c Real.pi :=
        ContinuousOn.intervalIntegrable_of_Icc hcLePi
          (continuousOn_const.mul (continuousOn_const.div (continuousOn_pow 2)
            fun θ hθ => pow_ne_zero 2 (lt_of_lt_of_le (by positivity : 0 < c) hθ.1).ne'))
      have hM := intervalIntegral.integral_mono_on hcLePi
        (Continuous.intervalIntegrable (by fun_prop) c Real.pi) hInvInt hPt
      have hFTC : ∫ θ in c..Real.pi, (1 / θ ^ 2) = 1 / c - 1 / Real.pi := by
        have hDeriv : ∀ θ ∈ Set.uIcc c Real.pi, HasDerivAt (fun x : ℝ => -(x⁻¹)) (1 / θ ^ 2) θ := fun θ hθ => by
          rw [Set.uIcc_of_le hcLePi] at hθ
          have hθ0 : θ ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < c) hθ.1).ne'
          have h1 := (hasDerivAt_inv hθ0).neg
          rw [neg_neg, ← one_div] at h1
          exact h1
        have hInt2 : IntervalIntegrable (fun θ : ℝ => 1 / θ ^ 2) volume c Real.pi :=
          ContinuousOn.intervalIntegrable_of_Icc hcLePi
            (continuousOn_const.div (continuousOn_pow 2) fun θ hθ => pow_ne_zero 2 (lt_of_lt_of_le (by positivity : 0 < c) hθ.1).ne')
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt2, ← one_div, ← one_div]; ring
      rw [intervalIntegral.integral_const_mul, hFTC] at hM
      have hLe : (Real.pi ^ 2 / (80 * t)) * (1 / c - 1 / Real.pi) ≤ Real.pi * (R : ℝ) / (40 * t) := by
        have h1c : 1 / c = 2 * (R : ℝ) / Real.pi := by dsimp [c]; field_simp [Real.pi_pos.ne', hRPos.ne']
        have hSub : 1 / c - 1 / Real.pi ≤ 2 * (R : ℝ) / Real.pi := by rw [h1c]; linarith [one_div_pos.mpr Real.pi_pos]
        calc (Real.pi ^ 2 / (80 * t)) * (1 / c - 1 / Real.pi)
            ≤ (Real.pi ^ 2 / (80 * t)) * (2 * (R : ℝ) / Real.pi) := mul_le_mul_of_nonneg_left hSub (by positivity)
          _ = Real.pi * (R : ℝ) / (40 * t) := by field_simp [Real.pi_pos.ne', ht0.ne']; ring
      linarith
    have hNeg : ∫ θ in c..Real.pi, -Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) ≤
        ∫ θ in c..Real.pi, Real.cos ((R : ℝ) * θ) * Real.exp (-4 * t * (Real.sin (θ / 2)) ^ 2) :=
      intervalIntegral.integral_mono_on hcLePi
        (Continuous.intervalIntegrable (by fun_prop) c Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) c Real.pi) fun θ _ => by
          nlinarith [Real.neg_one_le_cos ((R : ℝ) * θ), (Real.exp_pos (-4 * t * (Real.sin (θ / 2)) ^ 2)).le]
    rw [intervalIntegral.integral_neg] at hNeg; linarith
  have hPi4 : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hTailRt : (R : ℝ) / (40 * t) ≤ 1 / (160 * Real.sqrt t) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hEq : (R : ℝ) * (160 * Real.sqrt t) = 40 * (4 * (R : ℝ)) * Real.sqrt t := by ring
    have hT : 40 * t = 40 * Real.sqrt t * Real.sqrt t := by rw [mul_assoc, Real.mul_self_sqrt ht0.le]
    nlinarith
  have hMainRt : 1 / (24 * Real.sqrt t) ≤ δ / (6 * Real.pi) := by
    dsimp [δ]; rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hAlg : 1 / (2 * Real.pi) * (2 * (δ / 6 + -(Real.pi * (R : ℝ) / (40 * t)))) =
      δ / (6 * Real.pi) - (R : ℝ) / (40 * t) := by
    field_simp [Real.pi_pos.ne', ht0.ne']; ring
  have hStep := mul_le_mul_of_nonneg_left (add_le_add hMain hTail) (show (0 : ℝ) ≤ 1 / (2 * Real.pi) * 2 by positivity)
  rw [mul_assoc] at hStep
  have hNum : 1 / (30 * Real.sqrt t) ≤ 1 / (24 * Real.sqrt t) - 1 / (160 * Real.sqrt t) := by
    have : 1 / (24 * Real.sqrt t) - 1 / (160 * Real.sqrt t) = (17 / 480) * (1 / Real.sqrt t) := by ring
    have : 1 / (30 * Real.sqrt t) = (16 / 480) * (1 / Real.sqrt t) := by ring
    nlinarith [one_div_pos.mpr hSqrtPos]
  linarith

/-- **3D Coulomb Lower Bound (`∀ R ≥ 1`):** `(1 / 51840) / R ≤ green3D R`. -/
theorem green3D_ge_const_div {R : ℕ} (hR : 1 ≤ R) :
    (1 / 51840 : ℝ) / (R : ℝ) ≤ green3D R := by
  have hRPos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set a : ℝ := 18 * (R : ℝ) ^ 2
  set b : ℝ := 36 * (R : ℝ) ^ 2
  have ha0 : 0 < a := by positivity
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hSub : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_trans ha0 ht.1
  have hInt := integrableOn_rw1D_cube (R : ℤ)
  have hMono1 : ∫ t in Set.Ioc a b, (rw1D t 0) ^ 2 * rw1D t (R : ℤ) ≤ green3D R :=
    setIntegral_mono_set hInt
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (sq_nonneg _) (rw1D_nonneg (le_of_lt ht) _))
      hSub.eventuallyLE
  have hMono2 : (b - a) * (1 / (933120 * (R : ℝ) ^ 3)) ≤
      ∫ t in Set.Ioc a b, (rw1D t 0) ^ 2 * rw1D t (R : ℤ) := by
    have hM := setIntegral_mono_on (integrableOn_const (C := 1 / (933120 * (R : ℝ) ^ 3)) (hs := by simp [Real.volume_Ioc]))
      (hInt.mono_set hSub) measurableSet_Ioc fun t ht => by
        have ht1 : 1 ≤ t := by have h1 := ht.1; dsimp [a] at h1; nlinarith
        have hSqrtLe : Real.sqrt t ≤ 6 * (R : ℝ) := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * (R : ℝ))]
          exact Real.sqrt_le_sqrt (by have h2 := ht.2; dsimp [b] at h2; nlinarith)
        have hSqrtPos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
        have h0 : 1 / (72 * (R : ℝ)) ≤ rw1D t 0 :=
          (one_div_le_one_div_of_le (by positivity) (by linarith : 12 * Real.sqrt t ≤ 72 * (R : ℝ))).trans
            (rw1D_zero_ge_inv_twelve_sqrt ht1)
        have hR' : 1 / (180 * (R : ℝ)) ≤ rw1D t (R : ℤ) :=
          (one_div_le_one_div_of_le (by positivity) (by linarith : 30 * Real.sqrt t ≤ 180 * (R : ℝ))).trans
            (rw1D_ge_inv_thirty_sqrt hR ht.1.le)
        calc 1 / (933120 * (R : ℝ) ^ 3)
            = (1 / (72 * (R : ℝ))) ^ 2 * (1 / (180 * (R : ℝ))) := by ring
          _ ≤ (rw1D t 0) ^ 2 * rw1D t (R : ℤ) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) h0 2) hR' (by positivity) (sq_nonneg _)
    simpa [Real.volume_Ioc, Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ b - a)] using hM
  have hEq : (b - a) * (1 / (933120 * (R : ℝ) ^ 3)) = (1 / 51840 : ℝ) / (R : ℝ) := by
    dsimp [a, b]; field_simp [hRPos.ne']; ring
  linarith

/-- **Two-Sided 3D `1 / R` Coulomb Law (`∀ R ≥ 1`):**
`(1 / 51840) / R ≤ green3D R ≤ 51 / R`. -/
theorem green3D_two_sided_coulomb {R : ℕ} (hR : 1 ≤ R) :
    (1 / 51840 : ℝ) / (R : ℝ) ≤ green3D R ∧ green3D R ≤ 51 / (R : ℝ) :=
  ⟨green3D_ge_const_div hR, green3D_le_const_div hR⟩

lemma green3D_zero_pos : 0 < green3D 0 := by
  have h1 := green3D_ge_const_div (R := 1) le_rfl
  have hLe : green3D 1 ≤ green3D 0 :=
    setIntegral_mono_on (integrableOn_rw1D_cube 1) (integrableOn_rw1D_cube 0) measurableSet_Ioi
      fun t ht => mul_le_mul_of_nonneg_left (rw1D_le_rw1D_zero (le_of_lt ht) 1) (sq_nonneg _)
  norm_num at h1; linarith

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
