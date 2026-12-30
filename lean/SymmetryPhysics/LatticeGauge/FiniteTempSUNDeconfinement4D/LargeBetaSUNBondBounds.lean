/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNBondKernel

/-!
# Analytical Large-`β_t` Upper/Lower Bounds & Ring Integral for `bondKernel`

Proves `bondKernel_le_general`, `bondKernel_diag_bad_le`, `bondKernel_small_ball_ge`, and
`integral_bondKernel_eq` for all `N ≥ 2` and `N_τ ≥ 1`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

private lemma group_comm_mul_eq {G : Type*} [Group G] (w u : G) :
    (w * u * w⁻¹ * u⁻¹) * (u * w) = w * u := by group

private lemma group_close_mul_eq {G : Type*} [Group G] (w1 w2 u p : G) :
    (w1 * u * w2⁻¹ * u⁻¹ * p⁻¹) * p = w1 * u * w2⁻¹ * u⁻¹ := by group

private lemma group_conj_diff_eq {G : Type*} [Group G] (w1 w2 u : G) :
    (w1 * u * w2⁻¹ * u⁻¹) * (u * w2) = w1 * u := by group

private lemma group_inv_sandwich {G : Type*} [Group G] (a b w : G) :
    b * (a * w⁻¹ * b)⁻¹ * a = w := by group

lemma linkWeight_eq_exp_sub_hsDistSq {N : ℕ} (hN : 0 < N) (β : ℝ) (U : CompactSU N) :
    linkWeight N β U = Real.exp (β - (β / (2 * (N : ℝ))) * hsDistSq N U 1) := by
  unfold linkWeight
  congr 1
  have hpen := hsDistSq_one N U
  have hre : SUND4.suNReTr N U = (N : ℝ) - hsDistSq N U 1 / 2 := by linarith
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  rw [hre]; field_simp [hN0]

lemma linkWeight_le_exp {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (U : CompactSU N) :
    linkWeight N β U ≤ Real.exp β := by
  unfold linkWeight; refine Real.exp_le_exp.mpr ?_
  by_cases hN0 : N = 0
  · subst hN0; simp [hβ]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have htr := (abs_le.mp (abs_suNReTr_le N U)).2
    calc β / (N : ℝ) * suNReTr N U ≤ β / (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
      _ = β := div_mul_cancel₀ _ hNpos.ne'

lemma hsDist_stepPureProd_le {Nτ N : ℕ} (U : Fin Nτ → CompactSU N) :
    ∀ (k : ℕ) (hk : k < Nτ),
      hsDist N (stepPureProd U k hk) 1 ≤ ∑ j : Fin k, hsDist N (U ⟨j.1 + 1, by omega⟩) 1
  | 0, _ => by simp [stepPureProd, hsDist_self]
  | k + 1, hk => by
    simp only [stepPureProd]
    have htri := hsDist_triangle N (U ⟨k + 1, hk⟩ * stepPureProd U k (by omega))
      (stepPureProd U k (by omega)) 1
    have hright : hsDist N (U ⟨k + 1, hk⟩ * stepPureProd U k (by omega))
        (stepPureProd U k (by omega)) = hsDist N (U ⟨k + 1, hk⟩) 1 := by
      have h := hsDist_mul_right N (stepPureProd U k (by omega)) (U ⟨k + 1, hk⟩) 1
      rwa [one_mul] at h
    rw [hright] at htri
    rw [Fin.sum_univ_castSucc]
    have ih := hsDist_stepPureProd_le U k (by omega)
    dsimp only [Fin.val_castSucc, Fin.val_last]
    linarith

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

lemma hsDistSq_stepPureProd_le {Nτ N : ℕ} [NeZero Nτ] (U : Fin Nτ → CompactSU N) :
    hsDistSq N (stepPureProd U (Nτ - 1) (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne Nτ)) (by norm_num))) 1 ≤
      ((Nτ - 1 : ℕ) : ℝ) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have h1 := hsDist_stepPureProd_le U (Nτ - 1) (by omega)
  have hsq : hsDist N (stepPureProd U (Nτ - 1) (by omega)) 1 ^ 2 ≤
      (∑ k : Fin (Nτ - 1), hsDist N (U ⟨k.1 + 1, by omega⟩) 1) ^ 2 :=
    pow_le_pow_left₀ (hsDist_nonneg N _ _) h1 2
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin (Nτ - 1)))
    (fun k => hsDist N (U ⟨k.1 + 1, by omega⟩) 1)
  simp only [Finset.card_univ, Fintype.card_fin, hsDist_sq] at hcs hsq
  exact hsq.trans hcs

private lemma integral_stepProd_eq {Nτ N : ℕ} [NeZero Nτ] (g : CompactSU N → ℝ) :
    (∫ U : Fin Nτ → CompactSU N, ∏ k : Fin (Nτ - 1), g (U ⟨k.1 + 1, by omega⟩) ∂(μFinSU Nτ N)) =
      (∫ x : CompactSU N, g x ∂(suNHaarMeasure N)) ^ (Nτ - 1) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let f : Fin Nτ → CompactSU N → ℝ := fun j x => if j.1 = 0 then 1 else g x
  have hSplit : ∀ (n : ℕ) (hn : 0 < n) (h : Fin n → ℝ),
      (∏ k : Fin (n - 1), h ⟨k.1 + 1, by omega⟩) = ∏ j : Fin n, (if j.1 = 0 then 1 else h j) := by
    intro n hn h; cases n with
    | zero => omega
    | succ m => rw [Fin.prod_univ_succ]; simp; exact Finset.prod_congr rfl fun _ _ => rfl
  have hEq : (fun U : Fin Nτ → CompactSU N => ∏ k : Fin (Nτ - 1), g (U ⟨k.1 + 1, by omega⟩)) =
      fun U => ∏ j : Fin Nτ, f j (U j) := funext fun U => hSplit Nτ hNτ (fun j => g (U j))
  rw [hEq]; dsimp only [μFinSU]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := f)]
  have hEval : ∀ (n : ℕ) (hn : 0 < n),
      (∏ j : Fin n, ∫ x : CompactSU N, (if j.1 = 0 then 1 else g x) ∂(suNHaarMeasure N)) =
        (∫ x : CompactSU N, g x ∂(suNHaarMeasure N)) ^ (n - 1) := by
    intro n hn; cases n with
    | zero => omega
    | succ m => rw [Fin.prod_univ_succ]; simp
  exact hEval Nτ hNτ

private lemma integrable_stepDiff_integrand (Nτ N : ℕ) [NeZero Nτ] (βt : ℝ) (W₁ W₂ : CompactSU N) :
    Integrable (fun U : Fin Nτ → CompactSU N =>
      (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) *
        linkWeight N βt (W₁ * U ⟨0, Nat.pos_of_ne_zero (NeZero.ne Nτ)⟩ * W₂⁻¹ *
          (U ⟨0, Nat.pos_of_ne_zero (NeZero.ne Nτ)⟩)⁻¹ *
          (stepPureProd U (Nτ - 1) (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne Nτ)) (by norm_num)))⁻¹))
      (μFinSU Nτ N) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  have hmul := continuous_suN_mul_pair N
  have hinv := continuous_suN_inv N
  have hPure : Continuous (fun U : Fin Nτ → CompactSU N => stepPureProd U (Nτ - 1) (by omega)) := by
    have hEq : (fun U : Fin Nτ → CompactSU N => stepPureProd U (Nτ - 1) (by omega)) =
        fun U => stepPrefixProd U (Nτ - 1) (by omega) * (U ⟨0, hNτ⟩)⁻¹ :=
      funext fun U => by rw [stepPrefixProd_eq_pure_mul, mul_inv_cancel_right]
    rw [hEq]
    exact hmul.comp ((continuous_stepPrefixProd (Nτ - 1) (by omega)).prodMk
      (hinv.comp (continuous_apply (⟨0, hNτ⟩ : Fin Nτ))))
  refine (continuous_finsetProd _ fun k _ => (continuous_linkWeight N βt).comp
    (continuous_apply (⟨k.1 + 1, by omega⟩ : Fin Nτ))).mul ?_
  refine (continuous_linkWeight N βt).comp ?_
  have h1 : Continuous (fun U : Fin Nτ → CompactSU N => W₁ * U ⟨0, hNτ⟩ * W₂⁻¹) :=
    (continuous_suN_mul_const N W₂⁻¹).comp ((continuous_suN_const_mul N W₁).comp
      (continuous_apply (⟨0, hNτ⟩ : Fin Nτ)))
  have h2 := continuous_suN_mul h1 (continuous_suN_inv_comp (continuous_apply (⟨0, hNτ⟩ : Fin Nτ)))
  exact continuous_suN_mul h2 (continuous_suN_inv_comp hPure)

/-! ### 1. General Upper Bound on `bondKernel` -/

theorem bondKernel_le_general {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N) {βt : ℝ} (hβt : 0 < βt)
    (W₁ W₂ : CompactSU N) :
    bondKernel Nτ N βt W₁ W₂ ≤
      (suNLinkIntegralConst N) ^ (Nτ - 1) *
        βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) *
        Real.exp ((Nτ : ℝ) * βt) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  rw [bondKernel_eq_stepDiff]
  have hIntR : Integrable (fun U : Fin Nτ → CompactSU N =>
      (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) * Real.exp βt) (μFinSU Nτ N) :=
    (Continuous.integrable_of_hasCompactSupport
      (continuous_finsetProd _ fun k _ => (continuous_linkWeight N βt).comp
        (continuous_apply (⟨k.1 + 1, by omega⟩ : Fin Nτ)))
      (HasCompactSupport.of_compactSpace _)).mul_const _
  have hMono : (∫ U : Fin Nτ → CompactSU N,
      (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) *
        linkWeight N βt (W₁ * U ⟨0, hNτ⟩ * W₂⁻¹ * (U ⟨0, hNτ⟩)⁻¹ *
          (stepPureProd U (Nτ - 1) (by omega))⁻¹) ∂(μFinSU Nτ N)) ≤
      ∫ U : Fin Nτ → CompactSU N,
        (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) * Real.exp βt ∂(μFinSU Nτ N) :=
    integral_mono (integrable_stepDiff_integrand Nτ N βt W₁ W₂) hIntR fun U =>
      mul_le_mul_of_nonneg_left (linkWeight_le_exp hβt.le _)
        (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
  rw [integral_mul_const, integral_stepProd_eq] at hMono
  have hLP := linkPartition_le hN hβt
  have hLP_nn : 0 ≤ ∫ x : CompactSU N, linkWeight N βt x ∂(suNHaarMeasure N) :=
    integral_nonneg fun _ => (linkWeight_pos _ _ _).le
  have hPow : (∫ x : CompactSU N, linkWeight N βt x ∂(suNHaarMeasure N)) ^ (Nτ - 1) ≤
      (suNLinkIntegralConst N * βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * Real.exp βt) ^ (Nτ - 1) :=
    pow_le_pow_left₀ hLP_nn hLP (Nτ - 1)
  refine hMono.trans ((mul_le_mul_of_nonneg_right hPow (Real.exp_pos βt).le).trans_eq ?_)
  rw [mul_pow, mul_pow, ← Real.rpow_natCast (βt ^ _), ← Real.rpow_mul hβt.le,
    ← Real.exp_nat_mul, mul_assoc, mul_assoc, ← Real.exp_add]
  have hExp1 : -(((N * N - 1 : ℕ) : ℝ) / 2) * ((Nτ - 1 : ℕ) : ℝ) =
      -((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) := by push_cast; ring
  have hExp2 : ((Nτ - 1 : ℕ) : ℝ) * βt + βt = (Nτ : ℝ) * βt := by
    have hsub : ((Nτ - 1 : ℕ) : ℝ) + 1 = (Nτ : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nτ), Nat.cast_one]; ring
    rw [← hsub]; ring
  rw [hExp1, hExp2]; ring

/-! ### 2. Enhanced Off-Central Diagonal Upper Bound on `bondKernel` -/

/-- Explicit constant for the off-central diagonal bond kernel bound `bondKernel_diag_bad_le`. -/
def bondDiagBadConst (Nτ N : ℕ) : ℝ :=
  suNCommIntegralConst N * (4 * (Nτ : ℝ)) ^ (N - 1) *
    (suNLinkIntegralConst N * (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2)) ^ (Nτ - 1)

lemma bondDiagBadConst_pos {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N) : 0 < bondDiagBadConst Nτ N := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have h1 := suNCommIntegralConst_pos hN
  have h2 := suNLinkIntegralConst_pos hN
  unfold bondDiagBadConst; positivity

theorem bondKernel_diag_bad_le {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt : ℝ} (hβt : 0 < βt) {W : CompactSU N} (hW : W ∈ badRegion N (sectorRadius2 N)) :
    bondKernel Nτ N βt W W ≤
      bondDiagBadConst Nτ N *
        βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) - ((N - 1 : ℕ) : ℝ)) *
        Real.exp ((Nτ : ℝ) * βt) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hNpos : 0 < N := by omega
  let γ : ℝ := βt / (4 * (Nτ : ℝ))
  have hγ : 0 < γ := by positivity
  let f : Fin Nτ → CompactSU N → ℝ := fun j g =>
    if j.1 = 0 then Real.exp (-(γ / (2 * (N : ℝ))) * hsDistSq N (W * g) (g * W))
    else Real.exp (βt / 2) * linkWeight N (βt / 2) g
  have hPt : ∀ U : Fin Nτ → CompactSU N,
      (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) *
        linkWeight N βt (W * U ⟨0, hNτ⟩ * W⁻¹ * (U ⟨0, hNτ⟩)⁻¹ *
          (stepPureProd U (Nτ - 1) (by omega))⁻¹) ≤
      Real.exp βt * ∏ j : Fin Nτ, f j (U j) := fun U => by
    let u0 := U ⟨0, hNτ⟩
    let P := stepPureProd U (Nτ - 1) (by omega)
    let C := W * u0 * W⁻¹ * u0⁻¹
    let A := C * P⁻¹
    have hDistC : hsDist N C 1 = hsDist N (W * u0) (u0 * W) := by
      have h := hsDist_mul_right N (u0 * W) C 1
      rw [one_mul, group_comm_mul_eq] at h; exact h.symm
    have hDistA : hsDist N A 1 = hsDist N C P := by
      have h := hsDist_mul_right N P A 1
      rw [one_mul, group_close_mul_eq] at h; exact h.symm
    have hTri : hsDist N C 1 ≤ hsDist N A 1 + hsDist N P 1 := by
      rw [hDistA]; exact hsDist_triangle N C P 1
    have hSqC : hsDistSq N (W * u0) (u0 * W) ≤ 2 * hsDistSq N A 1 + 2 * hsDistSq N P 1 := by
      have h2 : hsDist N C 1 ^ 2 ≤ (hsDist N A 1 + hsDist N P 1) ^ 2 :=
        pow_le_pow_left₀ (hsDist_nonneg N _ _) hTri 2
      have hab : (hsDist N A 1 + hsDist N P 1) ^ 2 ≤ 2 * hsDist N A 1 ^ 2 + 2 * hsDist N P 1 ^ 2 := by
        nlinarith [sq_nonneg (hsDist N A 1 - hsDist N P 1)]
      rw [hDistC] at h2
      have := h2.trans hab
      simpa only [hsDist_sq] using this
    have hSqP : hsDistSq N P 1 ≤ (Nτ : ℝ) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 := by
      refine (hsDistSq_stepPureProd_le U).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => hsDistSq_nonneg N _ _)
      exact_mod_cast Nat.sub_le Nτ 1
    have hBudget : (γ / (2 * (N : ℝ))) * hsDistSq N (W * u0) (u0 * W) ≤
        (βt / (2 * (N : ℝ))) * hsDistSq N A 1 +
          (βt / (4 * (N : ℝ))) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 := by
      have h1 : hsDistSq N (W * u0) (u0 * W) / (4 * (Nτ : ℝ)) ≤
          hsDistSq N A 1 + (1 / 2 : ℝ) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 := by
        have hNτ_ge1 : (1 : ℝ) ≤ (Nτ : ℝ) := by exact_mod_cast hNτ
        have hNτ_pos : (0 : ℝ) < (Nτ : ℝ) := by positivity
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (Nτ : ℝ))]
        have hA0 : 0 ≤ hsDistSq N A 1 := hsDistSq_nonneg N _ _
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ βt / (2 * (N : ℝ)))
      dsimp only [γ]
      have hEqL : (βt / (4 * (Nτ : ℝ)) / (2 * (N : ℝ))) * hsDistSq N (W * u0) (u0 * W) =
          (βt / (2 * (N : ℝ))) * (hsDistSq N (W * u0) (u0 * W) / (4 * (Nτ : ℝ))) := by ring
      have hEqR : (βt / (2 * (N : ℝ))) * (hsDistSq N A 1 +
            (1 / 2 : ℝ) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1) =
          (βt / (2 * (N : ℝ))) * hsDistSq N A 1 +
            (βt / (4 * (N : ℝ))) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 := by ring
      linarith
    have hProdF : ∏ j : Fin Nτ, f j (U j) =
        Real.exp (-(γ / (2 * (N : ℝ))) * hsDistSq N (W * u0) (u0 * W)) *
          ∏ k : Fin (Nτ - 1), (Real.exp (βt / 2) * linkWeight N (βt / 2) (U ⟨k.1 + 1, by omega⟩)) := by
      have hSplit : ∀ (n : ℕ) (hn : 0 < n) (g : Fin n → ℝ),
          (∏ j : Fin n, g j) = g ⟨0, hn⟩ * ∏ k : Fin (n - 1), g ⟨k.1 + 1, by omega⟩ := by
        intro n hn g; cases n with
        | zero => omega
        | succ m => rw [Fin.prod_univ_succ]; rfl
      rw [hSplit Nτ hNτ (fun j => f j (U j))]
      simp only [f, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, u0]
    rw [hProdF]
    have hStepEq : ∀ k : Fin (Nτ - 1),
        Real.exp (βt / 2) * linkWeight N (βt / 2) (U ⟨k.1 + 1, by omega⟩) =
          Real.exp (βt - (βt / (4 * (N : ℝ))) * hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1) := fun k => by
      rw [linkWeight_eq_exp_sub_hsDistSq hNpos (βt / 2), ← Real.exp_add]; congr 1; ring
    simp_rw [hStepEq, linkWeight_eq_exp_sub_hsDistSq hNpos βt, ← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hSumEq : ∑ k : Fin (Nτ - 1), (βt - (βt / (2 * (N : ℝ))) * hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1) =
        ∑ _k : Fin (Nτ - 1), βt - (βt / (2 * (N : ℝ))) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    dsimp only [A, C, P, u0] at hBudget ⊢
    have hHalf : βt / (2 * (N : ℝ)) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 =
        βt / (4 * (N : ℝ)) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 +
        βt / (4 * (N : ℝ)) * ∑ k : Fin (Nτ - 1), hsDistSq N (U ⟨k.1 + 1, by omega⟩) 1 := by ring
    linarith
  have hContCommSq : Continuous (fun g : CompactSU N => hsDistSq N (W * g) (g * W)) := by
    unfold hsDistSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_norm.comp (((continuous_suN_entry N i j).comp (continuous_suN_const_mul N W)).sub
        ((continuous_suN_entry N i j).comp (continuous_suN_mul_const N W)))).pow 2
  have hIntRHS : Integrable (fun U : Fin Nτ → CompactSU N => Real.exp βt * ∏ j : Fin Nτ, f j (U j)) (μFinSU Nτ N) := by
    refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)).const_mul _
    refine continuous_finsetProd _ fun j _ => ?_
    dsimp only [f]; split_ifs
    · exact Real.continuous_exp.comp (continuous_const.mul (hContCommSq.comp (continuous_apply j)))
    · exact continuous_const.mul ((continuous_linkWeight N (βt / 2)).comp (continuous_apply j))
  rw [bondKernel_eq_stepDiff]
  have hMono := integral_mono (integrable_stepDiff_integrand Nτ N βt W W) hIntRHS hPt
  rw [integral_const_mul] at hMono
  dsimp only [μFinSU] at hMono
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := f)] at hMono
  have hFactor : (∏ j : Fin Nτ, ∫ x : CompactSU N, f j x ∂(suNHaarMeasure N)) =
      (∫ x : CompactSU N, Real.exp (-(γ / (2 * (N : ℝ))) * hsDistSq N (W * x) (x * W)) ∂(suNHaarMeasure N)) *
        (Real.exp (βt / 2) * ∫ x : CompactSU N, linkWeight N (βt / 2) x ∂(suNHaarMeasure N)) ^ (Nτ - 1) := by
    have hSplit : ∀ (n : ℕ) (hn : 0 < n) (g : Fin n → ℝ),
        (∏ j : Fin n, g j) = g ⟨0, hn⟩ * ∏ k : Fin (n - 1), g ⟨k.1 + 1, by omega⟩ := by
      intro n hn g; cases n with
      | zero => omega
      | succ m => rw [Fin.prod_univ_succ]; rfl
    rw [hSplit Nτ hNτ (fun j => ∫ x : CompactSU N, f j x ∂(suNHaarMeasure N))]
    simp only [f, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, integral_const_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hFactor] at hMono
  have hCommBd : (∫ x : CompactSU N, Real.exp (-(γ / (2 * (N : ℝ))) * hsDistSq N (W * x) (x * W)) ∂(suNHaarMeasure N)) ≤
      suNCommIntegralConst N * (4 * (Nτ : ℝ)) ^ (N - 1) * βt ^ (-((N - 1 : ℕ) : ℝ)) := by
    refine (suN_commutator_integral_le hN hW hγ).trans_eq ?_
    dsimp only [γ]
    rw [Real.div_rpow hβt.le (by positivity : (0 : ℝ) ≤ 4 * (Nτ : ℝ)), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * (Nτ : ℝ)), neg_neg, Real.rpow_natCast]
    ring
  have hStepBd : Real.exp (βt / 2) * (∫ x : CompactSU N, linkWeight N (βt / 2) x ∂(suNHaarMeasure N)) ≤
      suNLinkIntegralConst N * (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2) *
        βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * Real.exp βt := by
    have hLP := linkPartition_le hN (by positivity : 0 < βt / 2)
    refine (mul_le_mul_of_nonneg_left hLP (Real.exp_pos _).le).trans_eq ?_
    have hDiv2 : (βt / 2) ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) =
        βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2) := by
      rw [Real.div_rpow hβt.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
    rw [hDiv2]
    have hExp : Real.exp (βt / 2) * Real.exp (βt / 2) = Real.exp βt := by rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (βt / 2) * (suNLinkIntegralConst N * (βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) *
            (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2)) * Real.exp (βt / 2))
        = suNLinkIntegralConst N * (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2) *
            βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * (Real.exp (βt / 2) * Real.exp (βt / 2)) := by ring
      _ = _ := by rw [hExp]
  have hCommNN : 0 ≤ ∫ x : CompactSU N, Real.exp (-(γ / (2 * (N : ℝ))) * hsDistSq N (W * x) (x * W)) ∂(suNHaarMeasure N) :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have hStepNN : 0 ≤ Real.exp (βt / 2) * ∫ x : CompactSU N, linkWeight N (βt / 2) x ∂(suNHaarMeasure N) :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (linkWeight_pos _ _ _).le)
  have hStepPow := pow_le_pow_left₀ hStepNN hStepBd (Nτ - 1)
  have hAll := mul_le_mul_of_nonneg_left (mul_le_mul hCommBd hStepPow (pow_nonneg hStepNN _)
    (by have := suNCommIntegralConst_pos hN; positivity)) (Real.exp_pos βt).le
  refine hMono.trans (hAll.trans_eq ?_)
  have hPowS : (suNLinkIntegralConst N * (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2) *
        βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * Real.exp βt) ^ (Nτ - 1) =
      (suNLinkIntegralConst N * (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2)) ^ (Nτ - 1) *
        βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) * Real.exp (((Nτ - 1 : ℕ) : ℝ) * βt) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (βt ^ _), ← Real.rpow_mul hβt.le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [hPowS]
  have hE2 : Real.exp βt * Real.exp (((Nτ - 1 : ℕ) : ℝ) * βt) = Real.exp ((Nτ : ℝ) * βt) := by
    rw [← Real.exp_add]; congr 1
    have hsub : ((Nτ - 1 : ℕ) : ℝ) + 1 = (Nτ : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ Nτ), Nat.cast_one]; ring
    rw [← hsub]; ring
  have hRpow : βt ^ (-((N - 1 : ℕ) : ℝ)) * βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) =
      βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) - ((N - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_add hβt]; congr 1; ring
  unfold bondDiagBadConst
  calc Real.exp βt * (suNCommIntegralConst N * (4 * (Nτ : ℝ)) ^ (N - 1) * βt ^ (-((N - 1 : ℕ) : ℝ)) *
        ((suNLinkIntegralConst N * (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2)) ^ (Nτ - 1) *
          βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) * Real.exp (((Nτ - 1 : ℕ) : ℝ) * βt)))
      = (suNCommIntegralConst N * (4 * (Nτ : ℝ)) ^ (N - 1) *
          (suNLinkIntegralConst N * (2 : ℝ) ^ (((N * N - 1 : ℕ) : ℝ) / 2)) ^ (Nτ - 1)) *
        (βt ^ (-((N - 1 : ℕ) : ℝ)) * βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2))) *
        (Real.exp βt * Real.exp (((Nτ - 1 : ℕ) : ℝ) * βt)) := by ring
    _ = _ := by rw [hRpow, hE2]

/-! ### 3. Small-Ball Lower Bound on `bondKernel` -/

/-- Explicit positive constant for `bondKernel_small_ball_ge`. -/
def bondSmallBallLowerConst (Nτ N : ℕ) : ℝ :=
  Real.exp (-(Nτ : ℝ)) *
    (suNHaarBallLowerConst N * ((4 * (Nτ : ℝ)) ^ (N * N - 1))⁻¹) ^ (Nτ - 1)

lemma bondSmallBallLowerConst_pos {Nτ N : ℕ} [NeZero Nτ] (_hN : 2 ≤ N) :
    0 < bondSmallBallLowerConst Nτ N := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hc := suNHaarBallLowerConst_pos N
  unfold bondSmallBallLowerConst; positivity

theorem bondKernel_small_ball_ge {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N)
    {βt : ℝ} (hβt : 1 ≤ βt) {W₁ W₂ : CompactSU N}
    (hW₁ : hsDist N W₁ 1 < 1 / (8 * Real.sqrt βt))
    (hW₂ : hsDist N W₂ 1 < 1 / (8 * Real.sqrt βt)) :
    bondSmallBallLowerConst Nτ N *
        βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) *
        Real.exp ((Nτ : ℝ) * βt) ≤
      bondKernel Nτ N βt W₁ W₂ := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hNpos : 0 < N := by omega
  have hβpos : 0 < βt := by linarith
  have hsqβ : 0 < Real.sqrt βt := Real.sqrt_pos.mpr hβpos
  let r : ℝ := 1 / (4 * (Nτ : ℝ) * Real.sqrt βt)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ (Nτ : ℝ) := by exact_mod_cast hNτ
    have h2 : (1 : ℝ) ≤ Real.sqrt βt := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβt
    nlinarith
  let ballSet : Set (CompactSU N) := { g : CompactSU N | hsDist N g 1 < r }
  have hBallMeas : MeasurableSet ballSet := (isOpen_lt (continuous_hsDist_right N 1) continuous_const).measurableSet
  let S : Set (Fin Nτ → CompactSU N) :=
    Set.univ.pi (fun j : Fin Nτ => if j.1 = 0 then Set.univ else ballSet)
  have hSMeas : MeasurableSet S := MeasurableSet.univ_pi fun j => by split_ifs; exact MeasurableSet.univ; exact hBallMeas
  have hLinkGe : ∀ g : CompactSU N, hsDist N g 1 ≤ 1 / Real.sqrt βt →
      Real.exp (βt - 1) ≤ linkWeight N βt g := fun g hg => by
    rw [linkWeight_eq_exp_sub_hsDistSq hNpos βt]
    refine Real.exp_le_exp.mpr ?_
    have hsq : hsDistSq N g 1 ≤ 1 / βt := by
      have h := pow_le_pow_left₀ (hsDist_nonneg N g 1) hg 2
      rw [hsDist_sq, div_pow, one_pow, Real.sq_sqrt hβpos.le] at h; exact h
    have hpen : (βt / (2 * (N : ℝ))) * hsDistSq N g 1 ≤ 1 := by
      calc (βt / (2 * (N : ℝ))) * hsDistSq N g 1 ≤ (βt / (2 * (N : ℝ))) * (1 / βt) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 1 / (2 * (N : ℝ)) := by field_simp [hβpos.ne']
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            linarith
    linarith
  have hPt : ∀ U : Fin Nτ → CompactSU N,
      S.indicator (fun _ => Real.exp ((Nτ : ℝ) * (βt - 1))) U ≤
        (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) *
          linkWeight N βt (W₁ * U ⟨0, hNτ⟩ * W₂⁻¹ * (U ⟨0, hNτ⟩)⁻¹ *
            (stepPureProd U (Nτ - 1) (by omega))⁻¹) := fun U => by
    by_cases hU : U ∈ S
    · rw [Set.indicator_of_mem hU]
      have hStepMem : ∀ k : Fin (Nτ - 1), hsDist N (U ⟨k.1 + 1, by omega⟩) 1 < r := fun k => by
        have hk := hU ⟨k.1 + 1, by omega⟩ (Set.mem_univ _)
        simpa [ballSet, Nat.add_eq_zero_iff] using hk
      have hr_le : r ≤ 1 / Real.sqrt βt := by
        dsimp only [r]; refine div_le_div_of_nonneg_left zero_le_one hsqβ ?_
        have h1 : (1 : ℝ) ≤ (Nτ : ℝ) := by exact_mod_cast hNτ
        nlinarith
      have hStepGe : ∀ k : Fin (Nτ - 1), Real.exp (βt - 1) ≤ linkWeight N βt (U ⟨k.1 + 1, by omega⟩) :=
        fun k => hLinkGe _ ((hStepMem k).le.trans hr_le)
      have hCloseDist : hsDist N (W₁ * U ⟨0, hNτ⟩ * W₂⁻¹ * (U ⟨0, hNτ⟩)⁻¹ *
          (stepPureProd U (Nτ - 1) (by omega))⁻¹) 1 ≤ 1 / Real.sqrt βt := by
        let u0 := U ⟨0, hNτ⟩
        let P := stepPureProd U (Nτ - 1) (by omega)
        let D := W₁ * u0 * W₂⁻¹ * u0⁻¹
        have h1 : hsDist N (D * P⁻¹) 1 = hsDist N D P := by
          have h := hsDist_mul_right N P (D * P⁻¹) 1
          rw [one_mul, group_close_mul_eq] at h; exact h.symm
        have h2 : hsDist N D 1 = hsDist N (W₁ * u0) (u0 * W₂) := by
          have h := hsDist_mul_right N (u0 * W₂) D 1
          rw [one_mul, group_conj_diff_eq] at h; exact h.symm
        have h3 : hsDist N (W₁ * u0) (u0 * W₂) ≤ hsDist N W₁ 1 + hsDist N W₂ 1 := by
          have htri := hsDist_triangle N (W₁ * u0) u0 (u0 * W₂)
          have hL : hsDist N (W₁ * u0) u0 = hsDist N W₁ 1 := by
            have h := hsDist_mul_right N u0 W₁ 1; rwa [one_mul] at h
          have hR : hsDist N u0 (u0 * W₂) = hsDist N W₂ 1 := by
            rw [hsDist_symm]; have h := hsDist_mul_left N u0 W₂ 1; rwa [mul_one] at h
          linarith
        have hP : hsDist N P 1 ≤ ((Nτ - 1 : ℕ) : ℝ) * r := by
          refine (hsDist_stepPureProd_le U (Nτ - 1) (by omega)).trans ?_
          exact (Finset.sum_le_sum fun k _ => (hStepMem k).le).trans_eq (by simp)
        have hP2 : ((Nτ - 1 : ℕ) : ℝ) * r ≤ 1 / (4 * Real.sqrt βt) := by
          dsimp only [r]
          have hle : ((Nτ - 1 : ℕ) : ℝ) ≤ (Nτ : ℝ) := by exact_mod_cast Nat.sub_le Nτ 1
          calc ((Nτ - 1 : ℕ) : ℝ) * (1 / (4 * (Nτ : ℝ) * Real.sqrt βt))
              ≤ (Nτ : ℝ) * (1 / (4 * (Nτ : ℝ) * Real.sqrt βt)) := mul_le_mul_of_nonneg_right hle hr0.le
            _ = 1 / (4 * Real.sqrt βt) := by field_simp [show (Nτ : ℝ) ≠ 0 by positivity, hsqβ.ne']
        have htri := hsDist_triangle N D 1 P
        rw [hsDist_symm N 1 P] at htri
        rw [h1]
        have hsum4 : 1 / (8 * Real.sqrt βt) + 1 / (8 * Real.sqrt βt) + 1 / (4 * Real.sqrt βt) ≤ 1 / Real.sqrt βt := by
          have : 1 / (8 * Real.sqrt βt) + 1 / (8 * Real.sqrt βt) + 1 / (4 * Real.sqrt βt) =
              1 / (2 * Real.sqrt βt) := by field_simp [hsqβ.ne']; ring
          rw [this]; exact div_le_div_of_nonneg_left zero_le_one hsqβ (by linarith)
        linarith
      have hCloseGe := hLinkGe _ hCloseDist
      have hProdGe : (∏ _k : Fin (Nτ - 1), Real.exp (βt - 1)) * Real.exp (βt - 1) ≤
          (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) *
            linkWeight N βt (W₁ * U ⟨0, hNτ⟩ * W₂⁻¹ * (U ⟨0, hNτ⟩)⁻¹ * (stepPureProd U (Nτ - 1) (by omega))⁻¹) :=
        mul_le_mul (Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun k _ => hStepGe k)
          hCloseGe (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
      refine le_trans ?_ hProdGe
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsub : ((Nτ - 1 : ℕ) : ℝ) + 1 = (Nτ : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ Nτ), Nat.cast_one]; ring
      rw [← hsub]; ring_nf; linarith
    · rw [Set.indicator_of_notMem hU]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le) (linkWeight_pos _ _ _).le
  rw [bondKernel_eq_stepDiff]
  have hMono := integral_mono ((integrable_const _).indicator hSMeas)
    (integrable_stepDiff_integrand Nτ N βt W₁ W₂) hPt
  rw [integral_indicator_const _ hSMeas, smul_eq_mul, Measure.real] at hMono
  have hMeasS : (μFinSU Nτ N S).toReal = ((suNHaarMeasure N ballSet).toReal) ^ (Nτ - 1) := by
    dsimp only [S, μFinSU]; rw [Measure.pi_pi, ENNReal.toReal_prod]
    have hEval : ∀ (n : ℕ) (hn : 0 < n),
        (∏ j : Fin n, (suNHaarMeasure N (if j.1 = 0 then Set.univ else ballSet)).toReal) =
          ((suNHaarMeasure N ballSet).toReal) ^ (n - 1) := by
      intro n hn; cases n with
      | zero => omega
      | succ m => rw [Fin.prod_univ_succ]; simp
    exact hEval Nτ hNτ
  rw [hMeasS] at hMono
  have hBallGe := suNHaar_ball_ge hN hr0 hr1
  have hPowGe := pow_le_pow_left₀ (by have := suNHaarBallLowerConst_pos N; positivity) hBallGe (Nτ - 1)
  have hLow : ((suNHaarBallLowerConst N * r ^ (N * N - 1)) ^ (Nτ - 1)) * Real.exp ((Nτ : ℝ) * (βt - 1)) ≤
      ((suNHaarMeasure N ballSet).toReal) ^ (Nτ - 1) * Real.exp ((Nτ : ℝ) * (βt - 1)) :=
    mul_le_mul_of_nonneg_right hPowGe (Real.exp_pos _).le
  refine (le_trans ?_ hLow).trans hMono
  have hrPow : r ^ (N * N - 1) =
      ((4 * (Nτ : ℝ)) ^ (N * N - 1))⁻¹ * βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) := by
    dsimp only [r]
    rw [one_div, mul_inv, mul_pow, ← inv_pow, ← Real.rpow_natCast ((Real.sqrt βt)⁻¹),
      Real.inv_rpow hsqβ.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le,
      ← Real.rpow_neg hβpos.le]
    congr 2; ring
  rw [hrPow, ← mul_assoc, mul_pow, ← Real.rpow_natCast (βt ^ _), ← Real.rpow_mul hβpos.le]
  have hE1 : -(((N * N - 1 : ℕ) : ℝ) / 2) * ((Nτ - 1 : ℕ) : ℝ) =
      -((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) := by push_cast; ring
  have hE2 : Real.exp ((Nτ : ℝ) * (βt - 1)) = Real.exp (-(Nτ : ℝ)) * Real.exp ((Nτ : ℝ) * βt) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hE1, hE2]; exact le_of_eq (by unfold bondSmallBallLowerConst; ring)

/-! ### 4. Exact Single-Bond Ring Integral -/

/-- **Exact Single-Bond Ring Integral:**
`∫ W₂, bondKernel Nτ N βt W₁ W₂ ∂(suNHaarMeasure N) = (linkPartition N βt) ^ Nτ`. -/
theorem integral_bondKernel_eq (Nτ N : ℕ) [NeZero Nτ] (βt : ℝ) (W₁ : CompactSU N) :
    (∫ W₂ : CompactSU N, bondKernel Nτ N βt W₁ W₂ ∂(suNHaarMeasure N)) =
      (linkPartition N βt) ^ Nτ := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  simp_rw [bondKernel_eq_stepDiff]
  have hSwap :
      (∫ W₂ : CompactSU N, ∫ U : Fin Nτ → CompactSU N,
        (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) *
          linkWeight N βt (W₁ * U ⟨0, hNτ⟩ * W₂⁻¹ * (U ⟨0, hNτ⟩)⁻¹ *
            (stepPureProd U (Nτ - 1) (by omega))⁻¹) ∂(μFinSU Nτ N) ∂(suNHaarMeasure N)) =
      ∫ U : Fin Nτ → CompactSU N, ∫ W₂ : CompactSU N,
        (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) *
          linkWeight N βt (W₁ * U ⟨0, hNτ⟩ * W₂⁻¹ * (U ⟨0, hNτ⟩)⁻¹ *
            (stepPureProd U (Nτ - 1) (by omega))⁻¹) ∂(suNHaarMeasure N) ∂(μFinSU Nτ N) := by
    refine integral_integral_swap ?_
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hmul := continuous_suN_mul_pair N
    have hinv := continuous_suN_inv N
    have hPure : Continuous (fun U : Fin Nτ → CompactSU N => stepPureProd U (Nτ - 1) (by omega)) := by
      have hEq : (fun U : Fin Nτ → CompactSU N => stepPureProd U (Nτ - 1) (by omega)) =
          fun U => stepPrefixProd U (Nτ - 1) (by omega) * (U ⟨0, hNτ⟩)⁻¹ :=
        funext fun U => by rw [stepPrefixProd_eq_pure_mul, mul_inv_cancel_right]
      rw [hEq]
      exact hmul.comp ((continuous_stepPrefixProd (Nτ - 1) (by omega)).prodMk
        (hinv.comp (continuous_apply (⟨0, hNτ⟩ : Fin Nτ))))
    refine (continuous_finsetProd _ fun k _ => (continuous_linkWeight N βt).comp
      ((continuous_apply (⟨k.1 + 1, by omega⟩ : Fin Nτ)).comp continuous_snd)).mul ?_
    refine (continuous_linkWeight N βt).comp ?_
    have h0 : Continuous (fun z : CompactSU N × (Fin Nτ → CompactSU N) => z.2 ⟨0, hNτ⟩) :=
      (continuous_apply (⟨0, hNτ⟩ : Fin Nτ)).comp continuous_snd
    have h1 : Continuous (fun z : CompactSU N × (Fin Nτ → CompactSU N) => W₁ * z.2 ⟨0, hNτ⟩) :=
      hmul.comp (continuous_const.prodMk h0)
    have h2 : Continuous (fun z : CompactSU N × (Fin Nτ → CompactSU N) => W₁ * z.2 ⟨0, hNτ⟩ * z.1⁻¹) :=
      hmul.comp (h1.prodMk (hinv.comp continuous_fst))
    have h3 : Continuous (fun z : CompactSU N × (Fin Nτ → CompactSU N) =>
        W₁ * z.2 ⟨0, hNτ⟩ * z.1⁻¹ * (z.2 ⟨0, hNτ⟩)⁻¹) :=
      hmul.comp (h2.prodMk (hinv.comp h0))
    exact hmul.comp (h3.prodMk (hinv.comp (hPure.comp continuous_snd)))
  rw [hSwap]
  have hInner : ∀ U : Fin Nτ → CompactSU N,
      (∫ W₂ : CompactSU N, linkWeight N βt (W₁ * U ⟨0, hNτ⟩ * W₂⁻¹ * (U ⟨0, hNτ⟩)⁻¹ *
          (stepPureProd U (Nτ - 1) (by omega))⁻¹) ∂(suNHaarMeasure N)) = linkPartition N βt := fun U => by
    let a : CompactSU N := W₁ * U ⟨0, hNτ⟩
    let b : CompactSU N := (U ⟨0, hNτ⟩)⁻¹ * (stepPureProd U (Nτ - 1) (by omega))⁻¹
    let eW : CompactSU N ≃ᵐ CompactSU N :=
      { toFun := fun W₂ => a * W₂⁻¹ * b
        invFun := fun W₂ => b * W₂⁻¹ * a
        left_inv := fun W₂ => group_inv_sandwich a b W₂
        right_inv := fun W₂ => group_inv_sandwich b a W₂
        measurable_toFun := ((continuous_suN_mul_pair N).comp
          (((continuous_suN_mul_pair N).comp (continuous_const.prodMk (continuous_suN_inv N))).prodMk
            continuous_const)).measurable
        measurable_invFun := ((continuous_suN_mul_pair N).comp
          (((continuous_suN_mul_pair N).comp (continuous_const.prodMk (continuous_suN_inv N))).prodMk
            continuous_const)).measurable }
    have hmp : MeasurePreserving eW (suNHaarMeasure N) (suNHaarMeasure N) :=
      (measurePreserving_left_right_mul_suN N a b).comp (measurePreserving_inv_suN N)
    have heW : ∀ W₂ : CompactSU N, eW W₂ = a * W₂⁻¹ * b := fun _ => rfl
    have hrew : (fun W₂ : CompactSU N => linkWeight N βt (W₁ * U ⟨0, hNτ⟩ * W₂⁻¹ * (U ⟨0, hNτ⟩)⁻¹ *
        (stepPureProd U (Nτ - 1) (by omega))⁻¹)) = fun W₂ => linkWeight N βt (eW W₂) :=
      funext fun W₂ => by rw [heW]; dsimp only [a, b]; simp only [mul_assoc]
    rw [hrew]
    exact hmp.integral_comp' (g := linkWeight N βt)
  simp_rw [integral_const_mul, hInner, integral_mul_const]
  rw [integral_stepProd_eq, show (∫ x : CompactSU N, linkWeight N βt x ∂(suNHaarMeasure N)) = linkPartition N βt from rfl,
    ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ Nτ)]

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
