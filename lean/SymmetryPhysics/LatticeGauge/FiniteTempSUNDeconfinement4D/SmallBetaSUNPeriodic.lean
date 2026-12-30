/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNBounds

/-!
# Periodic-BC Small-`β` Continuous `SU(N)` Polyakov-Loop Confinement

Proves uniform exponential decay of the periodic-torus `S¹_{N_τ} × (ZMod L)³` Polyakov-loop
two-point correlator at small coupling (`0 ≤ β_t, β_s ≤ sunBetaConf`, uniform in `N ≥ 2`,
`N_τ ≥ 1`, and torus side `L ≥ 1`) via `ℤ_N`-center torus-slice flips and the Kotecký–Preiss
area-bound engine (`SmallBetaSUNBounds.lean`):

- `sunPerExpect_polyakovTwoPt_smallBeta_decay`
- `sunPerExpect_polyakovTwoPt_smallBeta_exp_decay`
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

private lemma torusDist1_step_diff' {L : ℕ} [NeZero L] (a b : ZMod L) :
    torusDist1 a (b + 1) ≤ torusDist1 a b + 1 ∧ torusDist1 a b ≤ torusDist1 a (b + 1) + 1 := by
  have hValNeg : ∀ u : ZMod L, u ≠ 0 → (-u).val = L - u.val := fun u hu => by
    have hL1 := ZMod.val_lt u; have hL2 := ZMod.val_lt (-u)
    have hPos1 : 0 < u.val := Nat.pos_of_ne_zero fun h0 => hu (by rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero])
    have hPos2 : 0 < (-u).val := Nat.pos_of_ne_zero fun h0 =>
      hu (neg_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (-u), h0, Nat.cast_zero]))
    have hAdd : ((-u).val + u.val) % L = 0 := by rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
    rcases Nat.dvd_of_mod_eq_zero hAdd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    subst hk1; omega
  have h1 : ∀ u : ZMod L, (u + 1).val ≤ u.val + 1 ∧ u.val ≤ (u + 1).val + 1 ∨
      ((u + 1).val = 0 ∧ u.val + 1 = L) := fun u => by
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    by_cases hL1 : L = 1
    · subst hL1; left; have := ZMod.val_lt u; have := ZMod.val_lt (u + 1); omega
    · have h1val : (1 : ZMod L).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      rw [ZMod.val_add, h1val]
      by_cases hTop : u.val + 1 < L
      · left; rw [Nat.mod_eq_of_lt hTop]; omega
      · right; have := ZMod.val_lt u; have hEq : u.val + 1 = L := by omega
        exact ⟨by rw [hEq, Nat.mod_self], hEq⟩
  have hStep : ∀ u : ZMod L, min (u + 1).val (-(u + 1)).val ≤ min u.val (-u).val + 1 ∧
      min u.val (-u).val ≤ min (u + 1).val (-(u + 1)).val + 1 := fun u => by
    have hLu := ZMod.val_lt u; have hLu1 := ZMod.val_lt (u + 1)
    by_cases hu0 : u = 0
    · subst hu0; simp only [zero_add, neg_zero, ZMod.val_zero, min_self]
      have h1v : (1 : ZMod L).val ≤ 1 := by rw [ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _
      omega
    · by_cases hu1 : u + 1 = 0
      · rw [hu1, neg_zero, ZMod.val_zero, min_self]
        have hEq : (-u) = 1 := by linear_combination -hu1
        have h1v : (-u).val ≤ 1 := by rw [hEq, ZMod.val_one_eq_one_mod]; exact Nat.mod_le _ _
        omega
      · rw [hValNeg u hu0, hValNeg (u + 1) hu1]; rcases h1 u with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  have hSym : ∀ u v : ZMod L, torusDist1 u v = min (v - u).val (-(v - u)).val := fun u v => by
    unfold torusDist1; rw [neg_sub, min_comm]
  rw [hSym a (b + 1), hSym a b, show b + 1 - a = (b - a) + 1 by ring]
  exact hStep (b - a)

private lemma per_twoPt_centerFlip_vanish {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (hN : 2 ≤ N)
    (βt βs : ℝ) (x y : TorusSite L) (C₀ : Finset (TorusPlaq Nτ L))
    (t₀ : ZMod Nτ) (i₀ : Fin 3) (s : ℕ) (hs : s < torusDist1 (x i₀) (y i₀))
    (hMiss : ∀ p ∈ C₀, ∀ z : TorusSite L, p = .temp t₀ z i₀ →
      max (torusDist1 (x i₀) (z i₀)) (torusDist1 (x i₀) (z i₀ + 1)) ≠ s + 1) :
    ∫ U : { e : TorusLink Nτ L // e ∈ Finset.univ } → CompactSU N,
      (sunTorusPolyakovLoop N (fun e => U ⟨e, Finset.mem_univ e⟩) x *
        starRingEnd ℂ (sunTorusPolyakovLoop N (fun e => U ⟨e, Finset.mem_univ e⟩) y)) *
        (∏ p ∈ C₀, (plaqPerturb N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (fun e => U ⟨e, Finset.mem_univ e⟩) p) : ℂ))
      ∂(μActiveLinks N Finset.univ) = 0 := by
  let P : TorusSite L → Prop := fun z => torusDist1 (x i₀) (z i₀) ≤ s
  let flip : ({ e : TorusLink Nτ L // e ∈ Finset.univ } → CompactSU N) ≃ᵐ
      ({ e : TorusLink Nτ L // e ∈ Finset.univ } → CompactSU N) :=
    piCoordEquivSU fun e => match e.1 with
      | TorusLink.time t z => mulLeftMEquivSU (if t = t₀ ∧ P z then suNCenterElem N 1 else 1)
      | TorusLink.space _ _ _ => MeasurableEquiv.refl _
  have hmp : MeasurePreserving flip (μActiveLinks N Finset.univ) (μActiveLinks N Finset.univ) :=
    mp_piCoordEquivSU _ fun e => by
      cases e.1 with
      | time t z => exact measurePreserving_mul_left (suNHaarMeasure N) _
      | space _ _ _ => exact MeasurePreserving.id _
  let g : ({ e : TorusLink Nτ L // e ∈ Finset.univ } → CompactSU N) → ℂ := fun U =>
    (sunTorusPolyakovLoop N (fun e => U ⟨e, Finset.mem_univ e⟩) x *
      starRingEnd ℂ (sunTorusPolyakovLoop N (fun e => U ⟨e, Finset.mem_univ e⟩) y)) *
      (∏ p ∈ C₀, (plaqPerturb N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (fun e => U ⟨e, Finset.mem_univ e⟩) p) : ℂ))
  have hPlaq : ∀ U (p : TorusPlaq Nτ L), p ∈ C₀ →
      sunTorusPlaqHol (fun e => flip U ⟨e, Finset.mem_univ e⟩) p =
        sunTorusPlaqHol (fun e => U ⟨e, Finset.mem_univ e⟩) p := fun U p hp => by
    cases p with
    | space t z pl => rfl
    | temp t z i =>
      simp only [sunTorusPlaqHol, flip, piCoordEquivSU, mulLeftMEquivSU, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, MeasurableEquiv.refl_apply]
      by_cases ht : t = t₀
      · subst ht
        have hiff : P z ↔ P (stepTorus z i) := by
          by_cases hi : i = i₀
          · have hne := hMiss _ hp z (hi ▸ rfl)
            have hd := torusDist1_step_diff' (x i₀) (z i₀)
            simp only [P, stepTorus, hi, Function.update_self]; omega
          · simp only [P, stepTorus, Function.update_of_ne (Ne.symm hi)]
        by_cases hPz : P z
        · simp only [true_and, hPz, hiff.mp hPz, ↓reduceIte]
          exact center_cancel_plaq (suNCenterElem_mem_center N 1) _ _ _ _
        · have hPz' : ¬ P (stepTorus z i) := fun h => hPz (hiff.mpr h)
          simp [hPz, hPz']
      · simp [ht]
  have hLoop : ∀ U (z : TorusSite L),
      sunTorusPolyakovLoop N (fun e => flip U ⟨e, Finset.mem_univ e⟩) z =
        (if P z then znChar N 1 else 1) * sunTorusPolyakovLoop N (fun e => U ⟨e, Finset.mem_univ e⟩) z := fun U z => by
    by_cases hPz : P z
    · rw [if_pos hPz]
      let i0 : Fin Nτ := ⟨t₀.val, ZMod.val_lt t₀⟩
      have hEq : (fun k : Fin Nτ => flip U ⟨.time (k.1 : ZMod Nτ) z, Finset.mem_univ _⟩) =
          fun k : Fin Nτ => if k = i0 then suNCenterElem N 1 * U ⟨.time (k.1 : ZMod Nτ) z, Finset.mem_univ _⟩
            else U ⟨.time (k.1 : ZMod Nτ) z, Finset.mem_univ _⟩ := funext fun k => by
        simp only [flip, piCoordEquivSU, mulLeftMEquivSU, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        by_cases hk : k = i0
        · subst hk; simp [i0, hPz]
        · have hne : (k.1 : ZMod Nτ) ≠ t₀ := fun h => by
            have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt k.isLt] at hv
            exact hk (Fin.ext hv)
          simp [hk, hne]
      unfold sunTorusPolyakovLoop sunTorusPolyakovHol
      rw [hEq, prodPath_center_flip (suNCenterElem_mem_center N 1) i0 _, suNCenterElem_trace_mul]; ring
    · rw [if_neg hPz, one_mul]; unfold sunTorusPolyakovLoop sunTorusPolyakovHol
      congr 3; exact prodPath_congr fun k => by
        simp only [flip, piCoordEquivSU, mulLeftMEquivSU, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
          hPz, and_false, ↓reduceIte, one_mul]
  have hPx : P x := by simp [P, torusDist1]
  have hPy : ¬ P y := by simp only [P]; omega
  have hCov : znChar N 1 * (∫ U, g U ∂(μActiveLinks N Finset.univ)) =
      ∫ U, g U ∂(μActiveLinks N Finset.univ) := by
    rw [← integral_const_mul]
    calc ∫ U, znChar N 1 * g U ∂(μActiveLinks N Finset.univ)
        = ∫ U, g (flip U) ∂(μActiveLinks N Finset.univ) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => by
            have hP : ∏ p ∈ C₀, (plaqPerturb N (torusPlaqBeta βt βs p)
                  (sunTorusPlaqHol (fun e => flip U ⟨e, Finset.mem_univ e⟩) p) : ℂ) =
                ∏ p ∈ C₀, (plaqPerturb N (torusPlaqBeta βt βs p)
                  (sunTorusPlaqHol (fun e => U ⟨e, Finset.mem_univ e⟩) p) : ℂ) :=
              Finset.prod_congr rfl fun p hp => by rw [hPlaq U p hp]
            dsimp only [g]; rw [hP, hLoop U x, hLoop U y, if_pos hPx, if_neg hPy, one_mul]; ring)
      _ = ∫ U, g U ∂(μActiveLinks N Finset.univ) := hmp.integral_comp' (g := g)
  exact mul_left_cancel₀ (sub_ne_zero.mpr (znChar_one_ne_one hN)) (by linear_combination hCov)

private lemma sunTorusPlaqHol_eq_of_eq_on_torusLinks {Nτ L N : ℕ} (p : TorusPlaq Nτ L)
    (U V : SUNTorusConfig Nτ L N) (h : ∀ e ∈ torusPlaqLinks p, U e = V e) :
    sunTorusPlaqHol U p = sunTorusPlaqHol V p := by
  cases p with
  | temp t x i =>
    simp only [sunTorusPlaqHol]
    rw [h _ (by simp [torusPlaqLinks]), h _ (by simp [torusPlaqLinks]),
      h _ (by simp [torusPlaqLinks]), h _ (by simp [torusPlaqLinks])]
  | space t x pl =>
    simp only [sunTorusPlaqHol]
    rw [h _ (by simp [torusPlaqLinks]), h _ (by simp [torusPlaqLinks]),
      h _ (by simp [torusPlaqLinks]), h _ (by simp [torusPlaqLinks])]

private lemma per_twoPt_area_lower {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (hN : 2 ≤ N)
    (βt βs : ℝ) (x y : TorusSite L) (C₀ : Finset (TorusPlaq Nτ L))
    (hne : (∫ U : { e : TorusLink Nτ L // e ∈ Finset.univ } → CompactSU N,
        (sunTorusPolyakovLoop N (fun e => U ⟨e, Finset.mem_univ e⟩) x *
          starRingEnd ℂ (sunTorusPolyakovLoop N (fun e => U ⟨e, Finset.mem_univ e⟩) y)) *
          (∏ p ∈ C₀, (plaqPerturb N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (fun e => U ⟨e, Finset.mem_univ e⟩) p) : ℂ))
        ∂(μActiveLinks N Finset.univ)) ≠ 0) :
    Nτ * torusL1Dist x y ≤ C₀.card := by
  classical
  let idx := (Finset.univ : Finset (ZMod Nτ)) ×ˢ
    ((Finset.univ : Finset (Fin 3)).sigma fun i => Finset.range (torusDist1 (x i) (y i)))
  have hEx : ∀ a ∈ idx, ∃ p ∈ C₀, ∃ z : TorusSite L, p = .temp a.1 z a.2.1 ∧
      max (torusDist1 (x a.2.1) (z a.2.1)) (torusDist1 (x a.2.1) (z a.2.1 + 1)) = a.2.2 + 1 := fun a ha => by
    have hs : a.2.2 < torusDist1 (x a.2.1) (y a.2.1) :=
      Finset.mem_range.mp (Finset.mem_sigma.mp (Finset.mem_product.mp ha).2).2
    by_contra hNone; push Not at hNone
    exact hne (per_twoPt_centerFlip_vanish hN βt βs x y C₀ a.1 a.2.1 a.2.2 hs hNone)
  choose f hfC hfz hfEq hfMax using hEx
  have hInj : Set.InjOn (fun a => if h : a ∈ idx then f a h else .temp 0 (fun _ => 0) 0) (idx : Set _) := by
    intro a ha b hb hEq
    simp only [Finset.mem_coe] at ha hb; simp only [dif_pos ha, dif_pos hb] at hEq
    have h12 := (hfEq a ha).symm.trans (hEq ▸ hfEq b hb)
    simp only [TorusPlaq.temp.injEq] at h12
    rcases h12 with ⟨ht, hz, hi⟩
    refine Prod.ext ht (Sigma.ext hi (heq_of_eq ?_))
    have hm1 := hfMax a ha; have hm2 := hfMax b hb
    rw [hz, hi] at hm1; omega
  have hCardLe : idx.card ≤ C₀.card :=
    Finset.card_le_card_of_injOn (fun a => if h : a ∈ idx then f a h else .temp 0 (fun _ => 0) 0)
      (fun a ha => by simp only [Finset.mem_coe] at ha; simp only [dif_pos ha]; exact hfC a ha) hInj
  have hIdxCard : idx.card = Nτ * torusL1Dist x y := by
    simp [idx, Finset.card_product, Finset.card_sigma, ZMod.card, torusL1Dist, Fin.sum_univ_three]
  omega

private def extendSUNTorus {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (U : { e : TorusLink Nτ L // e ∈ (Finset.univ : Finset (TorusLink Nτ L)) } → CompactSU N) :
    SUNTorusConfig Nτ L N :=
  fun e => U ⟨e, Finset.mem_univ e⟩

private lemma sunPerExpect_eq_activeLinks {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (βt βs : ℝ) (F : SUNTorusConfig Nτ L N → ℂ) :
    sunPerExpect Nτ L N βt βs F =
      (∫ U : { e : TorusLink Nτ L // e ∈ (Finset.univ : Finset (TorusLink Nτ L)) } → CompactSU N,
        ((∏ p ∈ (Finset.univ : Finset (TorusPlaq Nτ L)),
            linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (extendSUNTorus U) p) : ℝ) : ℂ) *
          F (extendSUNTorus U) ∂(μActiveLinks N (Finset.univ : Finset (TorusLink Nτ L)))) /
      ((∫ U : { e : TorusLink Nτ L // e ∈ (Finset.univ : Finset (TorusLink Nτ L)) } → CompactSU N,
          ∏ p ∈ (Finset.univ : Finset (TorusPlaq Nτ L)),
            linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (extendSUNTorus U) p)
          ∂(μActiveLinks N (Finset.univ : Finset (TorusLink Nτ L))) : ℝ) : ℂ) := by
  let eqv : SUNTorusConfig Nτ L N ≃ᵐ
      ({ e : TorusLink Nτ L // e ∈ (Finset.univ : Finset (TorusLink Nτ L)) } → CompactSU N) :=
    { toFun := fun U e => U e.1
      invFun := extendSUNTorus
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_lambda _ fun e => measurable_pi_apply e.1
      measurable_invFun := measurable_pi_lambda _ fun e =>
        measurable_pi_apply (⟨e, Finset.mem_univ e⟩ : { l : TorusLink Nτ L // l ∈ Finset.univ }) }
  have hmpEqv : MeasurePreserving eqv.symm (μActiveLinks N Finset.univ) (μSUNTorus Nτ L N) := by
    refine ⟨eqv.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply eqv.symm.measurable (MeasurableSet.univ_pi hs),
      show eqv.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun e : { l : TorusLink Nτ L // l ∈ Finset.univ } => s e.1)
        from by ext U; simp only [Set.mem_preimage, Set.mem_univ_pi]; exact ⟨fun h e => h e.1, fun h e => h ⟨e, Finset.mem_univ e⟩⟩]
    dsimp only [μActiveLinks]; rw [Measure.pi_pi]
    exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _) _ _ fun _ => rfl
  unfold sunPerExpect sunPerZ
  rw [← hmpEqv.integral_comp' (g := fun U => (sunTorusAnisoWeight N βt βs U : ℂ) * F U),
    ← hmpEqv.integral_comp' (g := sunTorusAnisoWeight N βt βs)]
  rfl

/-- **Periodic-BC Small-`β` Exponential Decay (Uniform in `N ≥ 2, N_τ ≥ 1, L ≥ 1`):**
`‖⟨P(x) P(y)†⟩_{per, L}‖ ≤ 2^{24 N_τ + 1} · (sunQConf (max β_t β_s))^{N_τ · torusL1Dist x y}`. -/
theorem sunPerExpect_polyakovTwoPt_smallBeta_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    (x y : TorusSite L) :
    ‖sunPerExpect Nτ L N βt βs (fun U => sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y))‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * (sunQConf (max βt βs)) ^ (Nτ * torusL1Dist x y) := by
  let LF : Finset (TorusLink Nτ L) :=
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => TorusLink.time t x) ∪
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => TorusLink.time t y)
  let PF : Finset (TorusPlaq Nτ L) := torusPolyakovPlaqs Nτ L x ∪ torusPolyakovPlaqs Nτ L y
  have hPFcard : PF.card ≤ 12 * Nτ :=
    (Finset.card_union_le _ _).trans (by linarith [card_torusPolyakovPlaqs_le Nτ L x, card_torusPolyakovPlaqs_le Nτ L y])
  rw [sunPerExpect_eq_activeLinks]
  have hContExt : Continuous (extendSUNTorus (Nτ := Nτ) (L := L) (N := N)) :=
    continuous_pi fun e => continuous_apply (⟨e, Finset.mem_univ e⟩ : { l : TorusLink Nτ L // l ∈ Finset.univ })
  have hBnd := sunExpect_norm_le_of_area_bound (Finset.univ : Finset (TorusLink Nτ L))
    (Finset.univ : Finset (TorusPlaq Nτ L)) PF
    torusPlaqLinks torusPlaqNbrs (fun _ _ => torusPlaqNbrs_symm) card_torusPlaqNbrs_le_24
    (fun _ _ hne ⟨e, h1, h2⟩ => mem_torusPlaqNbrs_iff.mpr ⟨hne, e, h1, h2⟩)
    sunTorusPlaqHol sunTorusPlaqHol_eq_of_eq_on_torusLinks extendSUNTorus
    (fun _ _ _ _ hEq => hEq) (fun _ _ e he => (he (Finset.mem_univ e)).elim)
    (fun e => (continuous_apply e).comp hContExt)
    (fun p => (continuous_sunTorusPlaqHol p).comp hContExt)
    (torusPlaqBeta βt βs) (le_max_of_le_left hβt) hMax
    (fun p _ => by cases p <;> simp [torusPlaqBeta, hβt, hβs])
    (fun U => sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y)) LF
    (((continuous_sunTorusPolyakovLoop N x).comp hContExt).mul
      (Complex.continuous_conj.comp ((continuous_sunTorusPolyakovLoop N y).comp hContExt)))
    (fun U => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (norm_sunTorusPolyakovLoop_le_one (by omega) _ x) (norm_nonneg _)
        (norm_sunTorusPolyakovLoop_le_one (by omega) _ y))
    (fun U V hUV => by
      have hxH : sunTorusPolyakovHol U x = sunTorusPolyakovHol V x :=
        prodPath_congr fun k => hUV _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      have hyH : sunTorusPolyakovHol U y = sunTorusPolyakovHol V y :=
        prodPath_congr fun k => hUV _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      simp only [sunTorusPolyakovLoop, hxH, hyH])
    (fun p _ e hep heLF => by
      have hpL : p ∈ torusLinkPlaqs e := (mem_torusLinkPlaqs_iff p e).mpr hep
      rcases Finset.mem_union.mp heLF with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩))
    (Nτ * torusL1Dist x y) (fun C₀ _ hne => per_twoPt_area_lower hN βt βs x y C₀ hne)
  exact hBnd.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
    (pow_nonneg (sunQConf_nonneg (le_max_of_le_left hβt)) _))

/-- Exponential-decay form of periodic-BC small-`β` confinement. -/
theorem sunPerExpect_polyakovTwoPt_smallBeta_exp_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hPos : 0 < max βt βs) (hMax : max βt βs ≤ sunBetaConf)
    (x y : TorusSite L) :
    ‖sunPerExpect Nτ L N βt βs (fun U => sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y))‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * Real.exp (-sunDecayRateLowerBound Nτ (max βt βs) * (torusL1Dist x y : ℝ)) := by
  rw [← sunQConf_pow_eq_exp_neg_decayRate hPos]
  exact sunPerExpect_polyakovTwoPt_smallBeta_decay hN hβt hβs hMax x y

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
