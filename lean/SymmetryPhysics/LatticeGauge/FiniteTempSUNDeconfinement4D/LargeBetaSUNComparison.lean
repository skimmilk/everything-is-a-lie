/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNFactorize

/-!
# Denominator Lower Bound at `β_s = 0` and Full Spatial-Plaquette Comparison

Establishes the two volume-uniform comparison bounds on `S¹_{N_τ} × (ZMod L)³`:
1. **Partition-Function Lower Bound (`sunPerZ_betaS0_ge`):**
   for all `N ≥ 2`, `N_τ ≥ 1`, `L ≥ 1`, and `β_t ≥ 1`,
   `(sunDenomLowerConst Nτ N * β_t^{-((3 N_τ - 2)(N² - 1))/2} * e^{3 N_τ β_t})^{L³} ≤ sunPerZ Nτ L N βt 0`.
2. **Full Spatial-Plaquette Comparison (`sunPerExpectR_betaS_le`):**
   keeping all `3 N_τ L³` spatial plaquettes, for every `β_s ≥ 0` and nonnegative integrable `f`,
   `sunPerExpectR Nτ L N βt βs f ≤ exp(6 N_τ L³ β_s) * sunPerExpectR Nτ L N βt 0 f`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-- Continuity of `a ↦ bondKernel Nτ N βt (f a) (g a)` for any continuous maps `f, g : α → CompactSU N`. -/
lemma continuous_bondKernel_comp {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {Nτ N : ℕ} [NeZero Nτ] (βt : ℝ)
    {f g : α → CompactSU N} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => bondKernel Nτ N βt (f a) (g a)) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let F (a : α) (V : Fin Nτ → CompactSU N) : ℝ :=
    (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
      linkWeight N βt (f a * V ⟨0, hNτ⟩ * (g a)⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹)
  have hBound : ∀ a V, ‖F a V‖ ≤ Real.exp (|βt|) ^ Nτ := fun a V => by
    have hnn : 0 ≤ F a V := mul_nonneg (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
      (linkWeight_pos _ _ _).le
    rw [Real.norm_of_nonneg hnn]
    have hStep : (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) ≤
        Real.exp (|βt|) ^ (Nτ - 1) := by
      calc _ ≤ ∏ _k : Fin (Nτ - 1), Real.exp (|βt|) :=
            Finset.prod_le_prod (fun _ _ => (linkWeight_pos _ _ _).le) fun _ _ =>
              (linkWeight_abs_bounds N βt _).2
        _ = Real.exp (|βt|) ^ (Nτ - 1) := by simp
    have hLast : linkWeight N βt (f a * V ⟨0, hNτ⟩ * (g a)⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹) ≤ Real.exp (|βt|) :=
      (linkWeight_abs_bounds N βt _).2
    refine (mul_le_mul hStep hLast (linkWeight_pos _ _ _).le (by positivity)).trans_eq ?_
    rw [← pow_succ, Nat.sub_add_cancel hNτ]
  have hContV : ∀ a : α, Continuous (F a) := fun a =>
    (continuous_finsetProd _ fun k _ => (continuous_linkWeight N βt).comp <|
      continuous_suN_mul (continuous_apply (⟨k.1 + 1, by omega⟩ : Fin Nτ))
        (continuous_suN_inv_comp (continuous_apply (⟨k.1, by omega⟩ : Fin Nτ)))).mul <|
    (continuous_linkWeight N βt).comp <|
      continuous_suN_mul
        ((continuous_suN_mul_const N (g a)⁻¹).comp
          ((continuous_suN_const_mul N (f a)).comp (continuous_apply (⟨0, hNτ⟩ : Fin Nτ))))
        (continuous_suN_inv_comp (continuous_apply (⟨Nτ - 1, by omega⟩ : Fin Nτ)))
  have hContP : ∀ V : Fin Nτ → CompactSU N, Continuous (fun a : α => F a V) := fun V =>
    continuous_const.mul <| (continuous_linkWeight N βt).comp <|
      (continuous_suN_mul_const N (V ⟨Nτ - 1, by omega⟩)⁻¹).comp <|
        continuous_suN_mul
          ((continuous_suN_mul_const N (V ⟨0, hNτ⟩)).comp hf)
          (continuous_suN_inv_comp hg)
  unfold bondKernel
  exact continuous_of_dominated (bound := fun _ => Real.exp (|βt|) ^ Nτ)
    (fun a => (hContV a).aestronglyMeasurable)
    (fun a => Filter.Eventually.of_forall fun V => hBound a V)
    (integrable_const _) (Filter.Eventually.of_forall hContP)

/-- Explicit positive per-site constant for `sunPerZ_betaS0_ge`. -/
def sunDenomLowerConst (Nτ N : ℕ) : ℝ :=
  suNHaarBallLowerConst N * ((8 : ℝ) ^ (N * N - 1))⁻¹ * (bondSmallBallLowerConst Nτ N) ^ 3

lemma sunDenomLowerConst_pos {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N) :
    0 < sunDenomLowerConst Nτ N := by
  have h1 := suNHaarBallLowerConst_pos N
  have h2 := bondSmallBallLowerConst_pos (Nτ := Nτ) hN
  unfold sunDenomLowerConst; positivity

/-- **Partition-Function Lower Bound at `β_s = 0` (`N ≥ 2`, `N_τ ≥ 1`, `L ≥ 1`, `β_t ≥ 1`):**
`(sunDenomLowerConst Nτ N * β_t^{-((3 N_τ - 2)(N² - 1))/2} * e^{3 N_τ β_t})^{L³} ≤ sunPerZ Nτ L N βt 0`. -/
theorem sunPerZ_betaS0_ge {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (hN : 2 ≤ N)
    {βt : ℝ} (hβt : 1 ≤ βt) :
    (sunDenomLowerConst Nτ N *
        βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2)) *
        Real.exp (3 * (Nτ : ℝ) * βt)) ^ (L ^ 3) ≤
      sunPerZ Nτ L N βt 0 := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hβpos : 0 < βt := by linarith
  have hsqβ : 0 < Real.sqrt βt := Real.sqrt_pos.mpr hβpos
  let r : ℝ := 1 / (8 * Real.sqrt βt)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp only [r]; rw [div_le_one (by positivity)]
    have h2 : (1 : ℝ) ≤ Real.sqrt βt := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβt
    linarith
  let ballSet : Set (CompactSU N) := { g : CompactSU N | hsDist N g 1 < r }
  have hBallMeas : MeasurableSet ballSet := (isOpen_lt (continuous_hsDist_right N 1) continuous_const).measurableSet
  let S : Set (TorusSite L → CompactSU N) := Set.univ.pi fun _ => ballSet
  have hSMeas : MeasurableSet S := MeasurableSet.univ_pi fun _ => hBallMeas
  let bnd : ℝ := bondSmallBallLowerConst Nτ N *
    βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) * Real.exp ((Nτ : ℝ) * βt)
  have hbnd_pos : 0 < bnd := by have := bondSmallBallLowerConst_pos (Nτ := Nτ) hN; positivity
  rw [sunPerZ_betaS0_eq]
  have hIntW : Integrable (fun W : TorusSite L → CompactSU N =>
      ∏ x : TorusSite L, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) (μSite L N) := by
    have hContW : Continuous (fun W : TorusSite L → CompactSU N =>
        ∏ x : TorusSite L, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) :=
      continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ =>
        continuous_bondKernel_comp βt (continuous_apply x) (continuous_apply (stepTorus x i))
    have hKBd : ∀ A B : CompactSU N, bondKernel Nτ N βt A B ≤ Real.exp (|βt|) ^ Nτ := fun A B => by
      unfold bondKernel
      have hPtK : ∀ V : Fin Nτ → CompactSU N,
          (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
            linkWeight N βt (A * V ⟨0, hNτ⟩ * B⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹) ≤
          Real.exp (|βt|) ^ Nτ := fun V => by
        have hStep : (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) ≤
            Real.exp (|βt|) ^ (Nτ - 1) :=
          (Finset.prod_le_prod (fun _ _ => (linkWeight_pos _ _ _).le) fun _ _ =>
            (linkWeight_abs_bounds N βt _).2).trans_eq (by simp)
        refine (mul_le_mul hStep (linkWeight_abs_bounds N βt _).2 (linkWeight_pos _ _ _).le (by positivity)).trans_eq ?_
        rw [← pow_succ, Nat.sub_add_cancel hNτ]
      have hIntK : Integrable (fun V : Fin Nτ → CompactSU N =>
          (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
            linkWeight N βt (A * V ⟨0, hNτ⟩ * B⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹)) (μFinSU Nτ N) := by
        refine Integrable.mono' (integrable_const (Real.exp (|βt|) ^ Nτ)) ?_
          (Filter.Eventually.of_forall fun V => by
            rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
              (linkWeight_pos _ _ _).le)]
            exact hPtK V)
        exact ((continuous_finsetProd _ fun k _ => (continuous_linkWeight N βt).comp <|
          continuous_suN_mul (continuous_apply (⟨k.1 + 1, by omega⟩ : Fin Nτ))
            (continuous_suN_inv_comp (continuous_apply (⟨k.1, by omega⟩ : Fin Nτ)))).mul <|
          (continuous_linkWeight N βt).comp <| continuous_suN_mul
            ((continuous_suN_mul_const N B⁻¹).comp ((continuous_suN_const_mul N A).comp
              (continuous_apply (⟨0, hNτ⟩ : Fin Nτ))))
            (continuous_suN_inv_comp (continuous_apply (⟨Nτ - 1, by omega⟩ : Fin Nτ)))).aestronglyMeasurable
      exact (integral_mono hIntK (integrable_const _) hPtK).trans_eq (by simp)
    refine Integrable.mono' (integrable_const ((Real.exp (|βt|) ^ Nτ) ^ (3 * L ^ 3)))
      hContW.aestronglyMeasurable (Filter.Eventually.of_forall fun W => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)]
    have hCardS : Fintype.card (TorusSite L) = L ^ 3 := by simp [TorusSite, ZMod.card]
    calc _ ≤ ∏ _x : TorusSite L, ∏ _i : Fin 3, Real.exp (|βt|) ^ Nτ :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)
            fun x _ => Finset.prod_le_prod (fun _ _ => (bondKernel_pos Nτ N βt _ _).le) fun i _ => hKBd _ _
      _ = (Real.exp (|βt|) ^ Nτ) ^ (3 * L ^ 3) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hCardS, ← pow_mul]
          congr 1; ring
  have hCardSite : Fintype.card (TorusSite L) = L ^ 3 := by
    simp [TorusSite, ZMod.card]
  have hPt : ∀ W : TorusSite L → CompactSU N,
      S.indicator (fun _ => (bnd ^ 3) ^ (L ^ 3)) W ≤
        ∏ x : TorusSite L, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i)) := fun W => by
    by_cases hW : W ∈ S
    · rw [Set.indicator_of_mem hW]
      have hSite : ∀ x : TorusSite L, bnd ^ 3 ≤ ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i)) := fun x => by
        rw [show bnd ^ 3 = ∏ _i : Fin 3, bnd by simp]
        exact Finset.prod_le_prod (fun _ _ => hbnd_pos.le) fun i _ =>
          bondKernel_small_ball_ge hN hβt (hW x (Set.mem_univ _)) (hW (stepTorus x i) (Set.mem_univ _))
      calc (bnd ^ 3) ^ (L ^ 3) = ∏ _x : TorusSite L, bnd ^ 3 := by
            rw [Finset.prod_const, Finset.card_univ, hCardSite]
        _ ≤ ∏ x : TorusSite L, ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i)) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun x _ => hSite x
    · rw [Set.indicator_of_notMem hW]
      exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le
  have hMono := integral_mono ((integrable_const _).indicator hSMeas) hIntW hPt
  rw [integral_indicator_const _ hSMeas, smul_eq_mul, Measure.real] at hMono
  have hMeasS : (μSite L N S).toReal = ((suNHaarMeasure N ballSet).toReal) ^ (L ^ 3) := by
    dsimp only [S, μSite]; rw [Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ, hCardSite]
  rw [hMeasS] at hMono
  have hBallGe := suNHaar_ball_ge hN hr0 hr1
  have hLow : ((suNHaarBallLowerConst N * r ^ (N * N - 1)) ^ (L ^ 3)) * (bnd ^ 3) ^ (L ^ 3) ≤
      ((suNHaarMeasure N ballSet).toReal) ^ (L ^ 3) * (bnd ^ 3) ^ (L ^ 3) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := suNHaarBallLowerConst_pos N; positivity) hBallGe _)
      (by positivity)
  refine (le_trans ?_ hLow).trans hMono
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by have := sunDenomLowerConst_pos (Nτ := Nτ) hN; positivity) (le_of_eq ?_) _
  have hrPow : r ^ (N * N - 1) = ((8 : ℝ) ^ (N * N - 1))⁻¹ * βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) := by
    dsimp only [r]
    rw [one_div, mul_inv, mul_pow, ← inv_pow, ← Real.rpow_natCast ((Real.sqrt βt)⁻¹),
      Real.inv_rpow hsqβ.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hβpos.le, ← Real.rpow_neg hβpos.le]
    congr 2; ring
  have hbnd3 : bnd ^ 3 = (bondSmallBallLowerConst Nτ N) ^ 3 *
      βt ^ (-((3 * ((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) * Real.exp (3 * (Nτ : ℝ) * βt) := by
    dsimp only [bnd]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (βt ^ _), ← Real.rpow_mul hβpos.le, ← Real.exp_nat_mul]
    congr 2 <;> push_cast <;> ring
  rw [hrPow, hbnd3]
  have hExpSum : βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * βt ^ (-((3 * ((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) =
      βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_add hβpos]; congr 1
    have hNat : 3 * (Nτ - 1) + 1 = 3 * Nτ - 2 := by omega
    have hCast : (3 * ((Nτ - 1 : ℕ) : ℝ) + 1) = ((3 * Nτ - 2 : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast; rw [← hCast]; ring
  calc sunDenomLowerConst Nτ N * βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2)) * Real.exp (3 * (Nτ : ℝ) * βt)
      = (suNHaarBallLowerConst N * ((8 : ℝ) ^ (N * N - 1))⁻¹ * (bondSmallBallLowerConst Nτ N) ^ 3) *
          (βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * βt ^ (-((3 * ((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2))) *
          Real.exp (3 * (Nτ : ℝ) * βt) := by unfold sunDenomLowerConst; rw [hExpSum]
    _ = _ := by ring

/-- **Full Spatial-Plaquette Comparison (`β_s ≥ 0`):** keeping all `3 N_τ L³` spatial plaquettes,
every nonnegative integrable observable `f` satisfies
`sunPerExpectR Nτ L N βt βs f ≤ exp(6 N_τ L³ β_s) * sunPerExpectR Nτ L N βt 0 f`. -/
theorem sunPerExpectR_betaS_le {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (βt : ℝ) {βs : ℝ} (hβs : 0 ≤ βs) {f : SUNTorusConfig Nτ L N → ℝ}
    (hf0 : ∀ U, 0 ≤ f U) (hfInt : Integrable f (μSUNTorus Nτ L N)) :
    sunPerExpectR Nτ L N βt βs f ≤
      Real.exp (6 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) * sunPerExpectR Nτ L N βt 0 f := by
  have hSpCard : Fintype.card (ZMod Nτ × TorusSite L × SpatialPlane) = 3 * Nτ * L ^ 3 := by
    have hPl : Fintype.card SpatialPlane = 3 := by decide
    simp [TorusSite, Fintype.card_prod, ZMod.card, hPl]; ring
  have hWtBds : ∀ U : SUNTorusConfig Nτ L N,
      Real.exp (-(3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs)) * sunTorusAnisoWeight N βt 0 U ≤
        sunTorusAnisoWeight N βt βs U ∧
      sunTorusAnisoWeight N βt βs U ≤
        Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) * sunTorusAnisoWeight N βt 0 U := fun U => by
    let eP : TorusPlaq Nτ L ≃ (ZMod Nτ × TorusSite L × Fin 3) ⊕ (ZMod Nτ × TorusSite L × SpatialPlane) :=
      { toFun := fun p => match p with
          | .temp t x i => Sum.inl (t, x, i)
          | .space t x pl => Sum.inr (t, x, pl)
        invFun := fun s => match s with
          | Sum.inl (t, x, i) => .temp t x i
          | Sum.inr (t, x, pl) => .space t x pl
        left_inv := fun p => by cases p <;> rfl
        right_inv := fun s => by rcases s with ⟨t, x, i⟩ | ⟨t, x, pl⟩ <;> rfl }
    have hSplit : ∀ b : ℝ, sunTorusAnisoWeight N βt b U =
        (∏ s : ZMod Nτ × TorusSite L × Fin 3, linkWeight N βt (sunTorusPlaqHol U (.temp s.1 s.2.1 s.2.2))) *
        (∏ s : ZMod Nτ × TorusSite L × SpatialPlane, linkWeight N b (sunTorusPlaqHol U (.space s.1 s.2.1 s.2.2))) := fun b => by
      unfold sunTorusAnisoWeight
      rw [Fintype.prod_equiv eP _ (fun s => match s with
        | Sum.inl (t, x, i) => linkWeight N βt (sunTorusPlaqHol U (.temp t x i))
        | Sum.inr (t, x, pl) => linkWeight N b (sunTorusPlaqHol U (.space t x pl)))
        (fun p => by cases p <;> rfl), Fintype.prod_sum_type]
    have h0 : sunTorusAnisoWeight N βt 0 U =
        ∏ s : ZMod Nτ × TorusSite L × Fin 3, linkWeight N βt (sunTorusPlaqHol U (.temp s.1 s.2.1 s.2.2)) := by
      rw [hSplit 0]; simp [linkWeight]
    rw [hSplit βs, ← h0]
    have hSpLo : Real.exp (-(3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs)) ≤
        ∏ s : ZMod Nτ × TorusSite L × SpatialPlane, linkWeight N βs (sunTorusPlaqHol U (.space s.1 s.2.1 s.2.2)) := by
      have hEach : ∀ g : CompactSU N, Real.exp (-βs) ≤ linkWeight N βs g := fun g => by
        unfold linkWeight; refine Real.exp_le_exp.mpr ?_
        by_cases hN0 : N = 0
        · subst hN0; simp; linarith
        · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
          have h1 := (abs_le.mp (abs_suNReTr_le N g)).1
          have h2 : βs / (N : ℝ) * (-(N : ℝ)) ≤ βs / (N : ℝ) * suNReTr N g :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          have h3 : βs / (N : ℝ) * (-(N : ℝ)) = -βs := by field_simp [hNpos.ne']
          linarith
      calc Real.exp (-(3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs))
          = ∏ _s : ZMod Nτ × TorusSite L × SpatialPlane, Real.exp (-βs) := by
            rw [Finset.prod_const, Finset.card_univ, hSpCard, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun _ _ => hEach _
    have hSpHi : (∏ s : ZMod Nτ × TorusSite L × SpatialPlane, linkWeight N βs (sunTorusPlaqHol U (.space s.1 s.2.1 s.2.2))) ≤
        Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) := by
      calc _ ≤ ∏ _s : ZMod Nτ × TorusSite L × SpatialPlane, Real.exp βs :=
            Finset.prod_le_prod (fun _ _ => (linkWeight_pos _ _ _).le) fun _ _ => linkWeight_le_exp hβs _
        _ = Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) := by
            rw [Finset.prod_const, Finset.card_univ, hSpCard, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hW0 : 0 ≤ sunTorusAnisoWeight N βt 0 U := (sunTorusAnisoWeight_pos N βt 0 U).le
    exact ⟨by rw [mul_comm (sunTorusAnisoWeight N βt 0 U)]; exact mul_le_mul_of_nonneg_right hSpLo hW0,
           by rw [mul_comm (sunTorusAnisoWeight N βt 0 U)]; exact mul_le_mul_of_nonneg_right hSpHi hW0⟩
  have hIntMul : ∀ b : ℝ, Integrable (fun U => sunTorusAnisoWeight N βt b U * f U) (μSUNTorus Nτ L N) := fun b => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt b).continuousOn
    refine Integrable.mono' (hfInt.norm.const_mul (max C 0))
      ((continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt b).aestronglyMeasurable.mul
        hfInt.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC U (Set.mem_univ U)).trans (le_max_left _ _)) (norm_nonneg _)
  have hNumLe : (∫ U, sunTorusAnisoWeight N βt βs U * f U ∂(μSUNTorus Nτ L N)) ≤
      Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) *
        ∫ U, sunTorusAnisoWeight N βt 0 U * f U ∂(μSUNTorus Nτ L N) := by
    rw [← integral_const_mul]
    exact integral_mono (hIntMul βs) ((hIntMul 0).const_mul _) fun U => by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hWtBds U).2 (hf0 U)
  have hDenGe : Real.exp (-(3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs)) * sunPerZ Nτ L N βt 0 ≤
      sunPerZ Nτ L N βt βs := by
    unfold sunPerZ; rw [← integral_const_mul]
    exact integral_mono
      (((continuous_sunTorusAnisoWeight N βt 0).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _)
      ((continuous_sunTorusAnisoWeight N βt βs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => (hWtBds U).1
  have hZ0pos : 0 < sunPerZ Nτ L N βt 0 := sunPerZ_pos Nτ L N βt 0
  have hZbpos : 0 < sunPerZ Nτ L N βt βs := sunPerZ_pos Nτ L N βt βs
  have hNumNN : 0 ≤ ∫ U, sunTorusAnisoWeight N βt 0 U * f U ∂(μSUNTorus Nτ L N) :=
    integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt 0 U).le (hf0 U)
  unfold sunPerExpectR
  calc (∫ U, sunTorusAnisoWeight N βt βs U * f U ∂(μSUNTorus Nτ L N)) / sunPerZ Nτ L N βt βs
      ≤ (Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) *
          ∫ U, sunTorusAnisoWeight N βt 0 U * f U ∂(μSUNTorus Nτ L N)) /
          (Real.exp (-(3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs)) * sunPerZ Nτ L N βt 0) :=
        div_le_div₀ (by positivity) hNumLe (by positivity) hDenGe
    _ = Real.exp (6 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) *
          ((∫ U, sunTorusAnisoWeight N βt 0 U * f U ∂(μSUNTorus Nτ L N)) / sunPerZ Nτ L N βt 0) := by
        rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_neg, div_eq_mul_inv]
        have hExp : Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) *
            Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) =
            Real.exp (6 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) := by rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) *
              (∫ U, sunTorusAnisoWeight N βt 0 U * f U ∂(μSUNTorus Nτ L N)) *
              (Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) * (sunPerZ Nτ L N βt 0)⁻¹)
            = (Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs) *
                Real.exp (3 * (Nτ : ℝ) * ((L ^ 3 : ℕ) : ℝ) * βs)) *
              ((∫ U, sunTorusAnisoWeight N βt 0 U * f U ∂(μSUNTorus Nτ L N)) * (sunPerZ Nτ L N βt 0)⁻¹) := by ring
          _ = _ := by rw [hExp]

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
