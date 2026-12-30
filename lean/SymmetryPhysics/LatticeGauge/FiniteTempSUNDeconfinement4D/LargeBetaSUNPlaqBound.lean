/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNComparison

/-!
# Large-`β_t` Transverse-Even Temporal-Plaquette Excitation Bound (`p_plaq_transEven_le`)

Under 3D tile dissemination `tileMap3 c`, a temporal plaquette `.temp t₀ 0 i₀` is mapped onto the
transverse-even sublattice `TransEv i₀ = { x | ∀ a ≠ i₀, (x a).val % 2 = 0 }` of cardinality
`2 * M³` (one quarter of all `(2 * M)³ = 8 * M³` spatial sites).

This file proves the volume-uniform per-tile decay bound for all `N ≥ 2`, `N_τ ≥ 1`, `M ≥ 1`,
`β_t ≥ 1`, `β_s ≥ 0`, and `δ ≥ 0` (retaining all spatial plaquettes):
`(𝔼_{per, 2M}[1_{allTempPlaqTransEvenEvent}])^{1 / (8 M³)} ≤
  exp(6 N_τ β_s) * (sunDenomLowerConst Nτ N)⁻¹ * β_t^{((3 N_τ - 2)(N² - 1)) / 2} *
  exp(-β_t δ² / (8 N))`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-- Spatial sites whose coordinates transverse to `i₀` are even (`|transEvenSet M i₀| = 2 * M³`). -/
def transEvenSet (M : ℕ) [NeZero M] (i₀ : Fin 3) : Finset (TorusSite (2 * M)) :=
  Finset.univ.filter fun x => ∀ a : Fin 3, a ≠ i₀ → (x a).val % 2 = 0

lemma card_transEvenSet (M : ℕ) [NeZero M] (i₀ : Fin 3) :
    (transEvenSet M i₀).card = 2 * M ^ 3 := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  let φ : (Fin (2 * M) × (Fin M × Fin M)) → TorusSite (2 * M) := fun ⟨u0, u1, u2⟩ a =>
    if a = i₀ then (u0.1 : ZMod (2 * M))
    else if (a = 0 ∧ i₀ ≠ 0) ∨ (a = 1 ∧ i₀ = 0) then ((2 * u1.1 : ℕ) : ZMod (2 * M))
    else ((2 * u2.1 : ℕ) : ZMod (2 * M))
  have hImg : Finset.univ.image φ = transEvenSet M i₀ := by
    ext x
    simp only [transEvenSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨u0, u1, u2⟩, rfl⟩ a ha
      simp only [φ, ha, ↓reduceIte]
      split_ifs
      · have hlt : 2 * u1.1 < 2 * M := by have := u1.isLt; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
      · have hlt : 2 * u2.1 < 2 * M := by have := u2.isLt; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
    · intro hx
      have hEvenCast : ∀ z : ZMod (2 * M), z.val % 2 = 0 →
          (((2 * (z.val / 2) : ℕ) : ZMod (2 * M))) = z := fun z hz => by
        rw [show 2 * (z.val / 2) = z.val by omega, ZMod.natCast_zmod_val]
      fin_cases i₀
      · refine ⟨⟨⟨(x 0).val, ZMod.val_lt _⟩,
            ⟨(x 1).val / 2, by have := ZMod.val_lt (x 1); omega⟩,
            ⟨(x 2).val / 2, by have := ZMod.val_lt (x 2); omega⟩⟩, funext fun a => ?_⟩
        fin_cases a
        · simp [φ]
        · dsimp only [φ]; rw [if_neg (by decide), if_pos (by decide)]
          exact hEvenCast (x 1) (hx 1 (by decide))
        · dsimp only [φ]; rw [if_neg (by decide), if_neg (by decide)]
          exact hEvenCast (x 2) (hx 2 (by decide))
      · refine ⟨⟨⟨(x 1).val, ZMod.val_lt _⟩,
            ⟨(x 0).val / 2, by have := ZMod.val_lt (x 0); omega⟩,
            ⟨(x 2).val / 2, by have := ZMod.val_lt (x 2); omega⟩⟩, funext fun a => ?_⟩
        fin_cases a
        · dsimp only [φ]; rw [if_neg (by decide), if_pos (by decide)]
          exact hEvenCast (x 0) (hx 0 (by decide))
        · simp [φ]
        · dsimp only [φ]; rw [if_neg (by decide), if_neg (by decide)]
          exact hEvenCast (x 2) (hx 2 (by decide))
      · refine ⟨⟨⟨(x 2).val, ZMod.val_lt _⟩,
            ⟨(x 0).val / 2, by have := ZMod.val_lt (x 0); omega⟩,
            ⟨(x 1).val / 2, by have := ZMod.val_lt (x 1); omega⟩⟩, funext fun a => ?_⟩
        fin_cases a
        · dsimp only [φ]; rw [if_neg (by decide), if_pos (by decide)]
          exact hEvenCast (x 0) (hx 0 (by decide))
        · dsimp only [φ]; rw [if_neg (by decide), if_neg (by decide)]
          exact hEvenCast (x 1) (hx 1 (by decide))
        · simp [φ]
  have hInj : Function.Injective φ := by
    rintro ⟨u0, u1, u2⟩ ⟨v0, v1, v2⟩ huv
    have h0 : u0 = v0 := by
      have hi := congrArg ZMod.val (congrFun huv i₀)
      simp only [φ, ↓reduceIte, ZMod.val_natCast_of_lt u0.isLt, ZMod.val_natCast_of_lt v0.isLt] at hi
      exact Fin.ext hi
    have h12 : u1 = v1 ∧ u2 = v2 := by
      have hEqNat : ∀ a b : Fin M,
          (((2 * a.1 : ℕ) : ZMod (2 * M))) = (((2 * b.1 : ℕ) : ZMod (2 * M))) → a = b := fun a b h => by
        have ha : 2 * a.1 < 2 * M := by have := a.isLt; omega
        have hb : 2 * b.1 < 2 * M := by have := b.isLt; omega
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
        exact Fin.ext (by omega)
      have hi₀ : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 := by fin_cases i₀ <;> simp
      rcases hi₀ with rfl | rfl | rfl
      · have h1 := congrFun huv 1; have h2 := congrFun huv 2
        dsimp only [φ] at h1 h2
        rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide)] at h1
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)] at h2
        exact ⟨hEqNat u1 v1 h1, hEqNat u2 v2 h2⟩
      · have h0 := congrFun huv 0; have h2 := congrFun huv 2
        dsimp only [φ] at h0 h2
        rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide)] at h0
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)] at h2
        exact ⟨hEqNat u1 v1 h0, hEqNat u2 v2 h2⟩
      · have h0 := congrFun huv 0; have h1 := congrFun huv 1
        dsimp only [φ] at h0 h1
        rw [if_neg (by decide), if_pos (by decide), if_neg (by decide), if_pos (by decide)] at h0
        rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)] at h1
        exact ⟨hEqNat u1 v1 h0, hEqNat u2 v2 h1⟩
    rcases h12 with ⟨rfl, rfl⟩; rw [h0]
  rw [← hImg, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Transverse-even temporal-plaquette excitation event at fixed `(t₀, i₀)` and threshold `δ`. -/
def allTempPlaqTransEvenEvent (Nτ M N : ℕ) [NeZero M] (t₀ : ZMod Nτ) (i₀ : Fin 3) (δ : ℝ) :
    Set (SUNTorusConfig Nτ (2 * M) N) :=
  { U | ∀ x ∈ transEvenSet M i₀, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 }

/-- **Headline Chessboard Input B (`p_plaq_transEven_le`):**
for all `N ≥ 2`, `N_τ ≥ 1`, `M ≥ 1`, `β_t ≥ 1`, `β_s ≥ 0`, `t₀ : ZMod Nτ`, `i₀ : Fin 3`, and `δ ≥ 0`
(retaining all spatial plaquettes),
`(𝔼_{per, 2M}[1_{allTempPlaqTransEvenEvent}])^{1 / (8 M³)} ≤
  exp(6 N_τ β_s) * (sunDenomLowerConst Nτ N)⁻¹ * β_t^{((3 N_τ - 2)(N² - 1)) / 2} *
  exp(-β_t δ² / (8 N))`. -/
theorem p_plaq_transEven_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] (hN : 2 ≤ N)
    {βt βs δ : ℝ} (hβt : 1 ≤ βt) (hβs : 0 ≤ βs) (hδ : 0 ≤ δ) (t₀ : ZMod Nτ) (i₀ : Fin 3) :
    (sunPerExpectR Nτ (2 * M) N βt βs ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1)) ^
        (1 / (((2 * M) ^ 3 : ℕ) : ℝ)) ≤
      Real.exp (6 * (Nτ : ℝ) * βs) * (sunDenomLowerConst Nτ N)⁻¹ *
        βt ^ ((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) *
        Real.exp (-(βt * δ ^ 2 / (8 * (N : ℝ)))) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hNpos : 0 < N := by omega
  have hβpos : 0 < βt := by linarith
  have hMeasE : MeasurableSet (allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ) := by
    have hEq : allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ =
        ⋂ x ∈ transEvenSet M i₀, { U | δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 } := by
      ext U; simp [allTempPlaqTransEvenEvent]
    rw [hEq]
    exact Finset.measurableSet_biInter _ fun x _ =>
      (isClosed_le continuous_const
        ((continuous_hsDist_right N 1).comp (continuous_sunTorusPlaqHol _))).measurableSet
  have hBetaS := sunPerExpectR_betaS_le (Nτ := Nτ) (L := 2 * M) (N := N) βt hβs
    (f := (allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1)
    (fun U => Set.indicator_nonneg (fun _ _ => zero_le_one) U)
    ((integrable_const (1 : ℝ)).indicator hMeasE)
  have hTECard : (transEvenSet M i₀).card = 2 * M ^ 3 := card_transEvenSet M i₀
  have hNotTECard : (Finset.univ.filter fun x : TorusSite (2 * M) =>
      ¬ (∀ a : Fin 3, a ≠ i₀ → (x a).val % 2 = 0)).card = 6 * M ^ 3 := by
    have hSum : (Finset.univ.filter fun x : TorusSite (2 * M) =>
          ∀ a : Fin 3, a ≠ i₀ → (x a).val % 2 = 0).card +
        (Finset.univ.filter fun x : TorusSite (2 * M) =>
          ¬ (∀ a : Fin 3, a ≠ i₀ → (x a).val % 2 = 0)).card =
        (Finset.univ : Finset (TorusSite (2 * M))).card := by
      simpa [Finset.sum_const, smul_eq_mul, mul_one] using
        Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (TorusSite (2 * M))))
          (p := fun x => ∀ a : Fin 3, a ≠ i₀ → (x a).val % 2 = 0) (f := fun _ => (1 : ℕ))
    have hTot : (Finset.univ : Finset (TorusSite (2 * M))).card = 8 * M ^ 3 := by
      simp [TorusSite, ZMod.card]; ring
    unfold transEvenSet at hTECard; omega
  let cap : ℝ := (Real.exp (3 * (Nτ : ℝ) * βt) *
      Real.exp (-(βt * δ ^ 2 / (8 * (N : ℝ))))) ^ ((2 * M) ^ 3)
  have hPt : ∀ U : SUNTorusConfig Nτ (2 * M) N,
      sunTorusAnisoWeight N βt 0 U *
        (allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1 U ≤ cap := fun U => by
    by_cases hU : U ∈ allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ
    · rw [Set.indicator_of_mem hU, Pi.one_apply, mul_one]
      let eP : TorusPlaq Nτ (2 * M) ≃
          (TorusSite (2 * M) × (ZMod Nτ × Fin 3)) ⊕ (ZMod Nτ × TorusSite (2 * M) × SpatialPlane) :=
        { toFun := fun p => match p with
            | .temp t x i => Sum.inl (x, (t, i))
            | .space t x pl => Sum.inr (t, x, pl)
          invFun := fun s => match s with
            | Sum.inl (x, (t, i)) => .temp t x i
            | Sum.inr (t, x, pl) => .space t x pl
          left_inv := fun p => by cases p <;> rfl
          right_inv := fun s => by rcases s with ⟨x, t, i⟩ | ⟨t, x, pl⟩ <;> rfl }
      have hWtEq : sunTorusAnisoWeight N βt 0 U =
          ∏ x : TorusSite (2 * M), ∏ ti : ZMod Nτ × Fin 3,
            linkWeight N βt (sunTorusPlaqHol U (.temp ti.1 x ti.2)) := by
        unfold sunTorusAnisoWeight
        rw [Fintype.prod_equiv eP _ (fun s => match s with
          | Sum.inl (x, (t, i)) => linkWeight N βt (sunTorusPlaqHol U (.temp t x i))
          | Sum.inr (t, x, pl) => linkWeight N 0 (sunTorusPlaqHol U (.space t x pl)))
          (fun p => by cases p <;> rfl), Fintype.prod_sum_type]
        dsimp only
        rw [Fintype.prod_prod_type]
        have hSp1 : (∏ s : ZMod Nτ × TorusSite (2 * M) × SpatialPlane,
            linkWeight N 0 (sunTorusPlaqHol U (.space s.1 s.2.1 s.2.2))) = 1 :=
          Finset.prod_eq_one fun _ _ => by simp [linkWeight]
        rw [hSp1, mul_one]
      rw [hWtEq, ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (TorusSite (2 * M)))
        (fun x => ∀ a : Fin 3, a ≠ i₀ → (x a).val % 2 = 0)]
      have hSiteBad : ∀ x ∈ transEvenSet M i₀,
          (∏ ti : ZMod Nτ × Fin 3, linkWeight N βt (sunTorusPlaqHol U (.temp ti.1 x ti.2))) ≤
            Real.exp (3 * (Nτ : ℝ) * βt) * Real.exp (-(βt * δ ^ 2 / (2 * (N : ℝ)))) := fun x hx => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (t₀, i₀))]
        have hBad : linkWeight N βt (sunTorusPlaqHol U (.temp t₀ x i₀)) ≤
            Real.exp βt * Real.exp (-(βt * δ ^ 2 / (2 * (N : ℝ)))) := by
          rw [linkWeight_eq_exp_sub_hsDistSq hNpos βt, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq : δ ^ 2 ≤ hsDistSq N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 := by
            rw [← hsDist_sq]; exact pow_le_pow_left₀ hδ (hU x hx) 2
          have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ βt / (2 * (N : ℝ)))
          have hEq : βt / (2 * (N : ℝ)) * δ ^ 2 = βt * δ ^ 2 / (2 * (N : ℝ)) := by ring
          linarith
        have hRest : (∏ ti ∈ Finset.univ.erase (t₀, i₀),
            linkWeight N βt (sunTorusPlaqHol U (.temp ti.1 x ti.2))) ≤
            Real.exp (((3 * Nτ - 1 : ℕ) : ℝ) * βt) := by
          have hCardEr : (Finset.univ.erase (t₀, i₀) : Finset (ZMod Nτ × Fin 3)).card = 3 * Nτ - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
              ZMod.card, Fintype.card_fin, mul_comm]
          calc _ ≤ ∏ _ti ∈ Finset.univ.erase (t₀, i₀), Real.exp βt :=
                Finset.prod_le_prod (fun _ _ => (linkWeight_pos _ _ _).le) fun _ _ =>
                  linkWeight_le_exp hβpos.le _
            _ = Real.exp (((3 * Nτ - 1 : ℕ) : ℝ) * βt) := by
                rw [Finset.prod_const, hCardEr, ← Real.exp_nat_mul]
        refine (mul_le_mul hBad hRest (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
          (by positivity)).trans_eq ?_
        have hExpSum : Real.exp βt * Real.exp (((3 * Nτ - 1 : ℕ) : ℝ) * βt) =
            Real.exp (3 * (Nτ : ℝ) * βt) := by
          rw [← Real.exp_add]; congr 1
          have h1 : ((3 * Nτ - 1 : ℕ) : ℝ) + 1 = 3 * (Nτ : ℝ) := by
            have : 3 * Nτ - 1 + 1 = 3 * Nτ := by omega
            exact_mod_cast this
          nlinarith
        calc Real.exp βt * Real.exp (-(βt * δ ^ 2 / (2 * (N : ℝ)))) *
              Real.exp (((3 * Nτ - 1 : ℕ) : ℝ) * βt)
            = (Real.exp βt * Real.exp (((3 * Nτ - 1 : ℕ) : ℝ) * βt)) *
              Real.exp (-(βt * δ ^ 2 / (2 * (N : ℝ)))) := by ring
          _ = _ := by rw [hExpSum]
      have hSiteGen : ∀ x : TorusSite (2 * M),
          (∏ ti : ZMod Nτ × Fin 3, linkWeight N βt (sunTorusPlaqHol U (.temp ti.1 x ti.2))) ≤
            Real.exp (3 * (Nτ : ℝ) * βt) := fun x => by
        calc _ ≤ ∏ _ti : ZMod Nτ × Fin 3, Real.exp βt :=
              Finset.prod_le_prod (fun _ _ => (linkWeight_pos _ _ _).le) fun _ _ =>
                linkWeight_le_exp hβpos.le _
          _ = Real.exp (3 * (Nτ : ℝ) * βt) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
                Fintype.card_fin, ← Real.exp_nat_mul]
              congr 1; push_cast; ring
      have hProd1 : (∏ x ∈ transEvenSet M i₀, ∏ ti : ZMod Nτ × Fin 3,
            linkWeight N βt (sunTorusPlaqHol U (.temp ti.1 x ti.2))) ≤
          (Real.exp (3 * (Nτ : ℝ) * βt) * Real.exp (-(βt * δ ^ 2 / (2 * (N : ℝ))))) ^ (2 * M ^ 3) := by
        calc _ ≤ ∏ _x ∈ transEvenSet M i₀,
              (Real.exp (3 * (Nτ : ℝ) * βt) * Real.exp (-(βt * δ ^ 2 / (2 * (N : ℝ))))) :=
              Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
                fun x hx => hSiteBad x hx
          _ = _ := by rw [Finset.prod_const, hTECard]
      have hProd2 : (∏ x ∈ Finset.univ.filter (fun x : TorusSite (2 * M) =>
              ¬ (∀ a : Fin 3, a ≠ i₀ → (x a).val % 2 = 0)),
            ∏ ti : ZMod Nτ × Fin 3, linkWeight N βt (sunTorusPlaqHol U (.temp ti.1 x ti.2))) ≤
          (Real.exp (3 * (Nτ : ℝ) * βt)) ^ (6 * M ^ 3) := by
        calc _ ≤ ∏ _x ∈ Finset.univ.filter (fun x : TorusSite (2 * M) =>
              ¬ (∀ a : Fin 3, a ≠ i₀ → (x a).val % 2 = 0)), Real.exp (3 * (Nτ : ℝ) * βt) :=
              Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
                fun x _ => hSiteGen x
          _ = _ := by rw [Finset.prod_const, hNotTECard]
      refine (mul_le_mul hProd1 hProd2
        (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
        (by positivity)).trans_eq ?_
      dsimp only [cap]
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    · rw [Set.indicator_of_notMem hU, mul_zero]; dsimp only [cap]; positivity
  have hIntNum : Integrable (fun U : SUNTorusConfig Nτ (2 * M) N =>
      sunTorusAnisoWeight N βt 0 U *
        (allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1 U) (μSUNTorus Nτ (2 * M) N) := by
    refine Integrable.mono' (integrable_const cap)
      ((continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt 0).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.indicator hMeasE))
      (Filter.Eventually.of_forall fun U => ?_)
    have hnn : 0 ≤ sunTorusAnisoWeight N βt 0 U *
        (allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1 U :=
      mul_nonneg (sunTorusAnisoWeight_pos N βt 0 U).le
        (Set.indicator_nonneg (fun _ _ => zero_le_one) U)
    rw [Real.norm_of_nonneg hnn]
    exact hPt U
  have hNumLe : (∫ U : SUNTorusConfig Nτ (2 * M) N,
        sunTorusAnisoWeight N βt 0 U *
          (allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1 U ∂(μSUNTorus Nτ (2 * M) N)) ≤
      cap := (integral_mono hIntNum (integrable_const cap) hPt).trans_eq (by simp)
  have hDenGe := sunPerZ_betaS0_ge (Nτ := Nτ) (L := 2 * M) hN hβt
  have hExpect0Le : sunPerExpectR Nτ (2 * M) N βt 0
        ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1) ≤
      ((sunDenomLowerConst Nτ N)⁻¹ * βt ^ ((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) *
        Real.exp (-(βt * δ ^ 2 / (8 * (N : ℝ))))) ^ ((2 * M) ^ 3) := by
    unfold sunPerExpectR
    have hDenPos : 0 < (sunDenomLowerConst Nτ N *
        βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2)) *
        Real.exp (3 * (Nτ : ℝ) * βt)) ^ ((2 * M) ^ 3) := by
      have := sunDenomLowerConst_pos (Nτ := Nτ) hN; positivity
    refine (div_le_div₀ (by dsimp only [cap]; positivity) hNumLe hDenPos hDenGe).trans_eq ?_
    dsimp only [cap]; rw [← div_pow]
    congr 1
    rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hβpos.le, neg_neg]
    have hExpC : Real.exp (3 * (Nτ : ℝ) * βt) * (Real.exp (3 * (Nτ : ℝ) * βt))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.exp_pos _).ne'
    calc Real.exp (3 * (Nτ : ℝ) * βt) * Real.exp (-(βt * δ ^ 2 / (8 * (N : ℝ)))) *
          ((sunDenomLowerConst Nτ N)⁻¹ * βt ^ ((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) *
            (Real.exp (3 * (Nτ : ℝ) * βt))⁻¹)
        = (Real.exp (3 * (Nτ : ℝ) * βt) * (Real.exp (3 * (Nτ : ℝ) * βt))⁻¹) *
          ((sunDenomLowerConst Nτ N)⁻¹ * βt ^ ((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) *
            Real.exp (-(βt * δ ^ 2 / (8 * (N : ℝ))))) := by ring
      _ = _ := by rw [hExpC, one_mul]
  have hComb : sunPerExpectR Nτ (2 * M) N βt βs
        ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1) ≤
      (Real.exp (6 * (Nτ : ℝ) * βs) * (sunDenomLowerConst Nτ N)⁻¹ *
        βt ^ ((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) *
        Real.exp (-(βt * δ ^ 2 / (8 * (N : ℝ))))) ^ ((2 * M) ^ 3) := by
    refine hBetaS.trans ((mul_le_mul_of_nonneg_left hExpect0Le (Real.exp_pos _).le).trans_eq ?_)
    have hExpPow : Real.exp (6 * (Nτ : ℝ) * (((2 * M) ^ 3 : ℕ) : ℝ) * βs) =
        (Real.exp (6 * (Nτ : ℝ) * βs)) ^ ((2 * M) ^ 3) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hExpPow, ← mul_pow]; congr 1; ring
  have hVpos : (0 : ℝ) < (((2 * M) ^ 3 : ℕ) : ℝ) := by positivity
  have hE0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs
      ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  calc (sunPerExpectR Nτ (2 * M) N βt βs
          ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1)) ^ (1 / (((2 * M) ^ 3 : ℕ) : ℝ))
      ≤ ((Real.exp (6 * (Nτ : ℝ) * βs) * (sunDenomLowerConst Nτ N)⁻¹ *
          βt ^ ((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) *
          Real.exp (-(βt * δ ^ 2 / (8 * (N : ℝ))))) ^ ((2 * M) ^ 3)) ^
          (1 / (((2 * M) ^ 3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hE0 hComb (by positivity)
    _ = _ := by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (by have := sunDenomLowerConst_pos (Nτ := Nτ) hN; positivity),
          mul_one_div_cancel hVpos.ne', Real.rpow_one]

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
