/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNBounds

/-!
# Small-`β` Continuous `SU(N)` Polyakov-Loop Confinement & Cold-BC Vanishing

Establishes the small-coupling confined phase (`0 ≤ β_t, β_s ≤ sunBetaConf`, uniform in `N ≥ 2`,
`N_τ ≥ 1`, and spatial box size `L`) for free-BC and cold-BC 4D finite-temperature continuous
`SU(N)` Wilson lattice gauge theory on `S¹_{N_τ} × Λ_3` via `ℤ_N`-center half-space and shell
flips combined with the Kotecký–Preiss area-bound engine (`SmallBetaSUNBounds.lean`):

1. **Free-BC Two-Point Exponential Decay (`sunFreeExpect_polyakovTwoPt_smallBeta_decay`,
   `sunFreeExpect_polyakovTwoPt_smallBeta_exp_decay`):**
   `‖⟨P(x) P(y)†⟩_{free, L}‖ ≤ 2^{24 N_τ + 1} · exp(-sunDecayRateLowerBound Nτ (max βt βs) · ‖x - y‖_1)`.
2. **Cold-BC One-Point Exponential Decay & Vanishing (`sunColdExpect_polyakovLoop_smallBeta_decay`,
   `tendsto_sunColdExpect_polyakovLoop_zero`):**
   `‖⟨P(x)⟩_{cold, k, L}‖ ≤ 2^{12 N_τ + 1} · (sunQConf (max βt βs))^{N_τ (L - ‖x‖_∞)} → 0` as `L → ∞`.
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

/-! ### 1. Generic Single-Slice Center-Flip Helpers on `CompactSU N` -/

private lemma sunPlaqHol_sliceFlip {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    (t₀ : ZMod Nτ) (P : SpatialSite → Prop) [DecidablePred P]
    (U : FTLink Nτ → CompactSU N) (p : FTPlaq Nτ)
    (hNoCross : ∀ x i, p = .temp t₀ x i → (P x ↔ P (step3 x i))) :
    sunPlaqHol (fun e => match e with
      | .time t z => (if t = t₀ ∧ P z then suNCenterElem N 1 else 1) * U (.time t z)
      | .space t z i => U (.space t z i)) p = sunPlaqHol U p := by
  cases p with
  | space t x pl => rfl
  | temp t x i =>
    simp only [sunPlaqHol]
    by_cases ht : t = t₀
    · subst ht
      have hiff := hNoCross x i rfl
      by_cases hPx : P x
      · have hPxi : P (step3 x i) := hiff.mp hPx
        simp only [true_and, hPx, hPxi, ↓reduceIte]
        exact center_cancel_plaq (suNCenterElem_mem_center N 1) _ _ _ _
      · have hPxi : ¬ P (step3 x i) := fun h => hPx (hiff.mpr h)
        simp [hPx, hPxi]
    · simp [ht]

private lemma sunPolyakovLoop_sliceFlip {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    (t₀ : ZMod Nτ) (P : SpatialSite → Prop) [DecidablePred P]
    (U : FTLink Nτ → CompactSU N) (x : SpatialSite) :
    sunPolyakovLoop N (fun e => match e with
      | .time t z => (if t = t₀ ∧ P z then suNCenterElem N 1 else 1) * U (.time t z)
      | .space t z i => U (.space t z i)) x =
      (if P x then znChar N 1 else 1) * sunPolyakovLoop N U x := by
  by_cases hPx : P x
  · rw [if_pos hPx]
    let i0 : Fin Nτ := ⟨t₀.val, ZMod.val_lt t₀⟩
    have hEq : (fun k : Fin Nτ => (if (k.1 : ZMod Nτ) = t₀ ∧ P x then suNCenterElem N 1 else 1) *
          U (.time (k.1 : ZMod Nτ) x)) =
        fun k : Fin Nτ => if k = i0 then suNCenterElem N 1 * U (.time (k.1 : ZMod Nτ) x)
          else U (.time (k.1 : ZMod Nτ) x) := funext fun k => by
      by_cases hk : k = i0
      · subst hk; simp [i0, hPx]
      · have hne : (k.1 : ZMod Nτ) ≠ t₀ := fun h => by
          have hv := congrArg ZMod.val h; rw [ZMod.val_natCast_of_lt k.isLt] at hv
          exact hk (Fin.ext hv)
        simp [hk, hne]
    unfold sunPolyakovLoop sunPolyakovHol
    rw [hEq, prodPath_center_flip (suNCenterElem_mem_center N 1) i0 _, suNCenterElem_trace_mul]; ring
  · rw [if_neg hPx, one_mul]; unfold sunPolyakovLoop sunPolyakovHol
    congr 3; exact prodPath_congr fun k => by simp [hPx]

private lemma sunPlaqHol_eq_of_eq_on_ftPlaqLinks {Nτ N : ℕ} (p : FTPlaq Nτ)
    {U V : FTLink Nτ → CompactSU N} (h : ∀ e ∈ ftPlaqLinks p, U e = V e) :
    sunPlaqHol U p = sunPlaqHol V p := by
  cases p with
  | temp t x i =>
    simp only [sunPlaqHol]
    rw [h _ (by simp [ftPlaqLinks]), h _ (by simp [ftPlaqLinks]),
      h _ (by simp [ftPlaqLinks]), h _ (by simp [ftPlaqLinks])]
  | space t x pl =>
    simp only [sunPlaqHol]
    rw [h _ (by simp [ftPlaqLinks]), h _ (by simp [ftPlaqLinks]),
      h _ (by simp [ftPlaqLinks]), h _ (by simp [ftPlaqLinks])]

private lemma sunTorusPlaqHol_eq_of_eq_on_links {Nτ L N : ℕ} (p : TorusPlaq Nτ L)
    {U V : SUNTorusConfig Nτ L N} (h : ∀ e ∈ torusPlaqLinks p, U e = V e) :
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

/-! ### 2. Free-BC Small-`β` Two-Point Exponential Decay -/

private lemma free_twoPt_centerFlip_vanish {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    (βt βs : ℝ) {x y : SpatialSite} (hx : x ∈ spatialBox L) (hy : y ∈ spatialBox L)
    {C₀ : Finset (FTPlaq Nτ)} (hC₀ : C₀ ⊆ boxPlaqs Nτ L)
    (t₀ : ZMod Nτ) (i₀ : Fin 3) (m : ℤ)
    (hmLo : min (x i₀) (y i₀) ≤ m) (hmHi : m < max (x i₀) (y i₀))
    (hMiss : ∀ p ∈ C₀, ∀ z : SpatialSite, p = .temp t₀ z i₀ → z i₀ ≠ m) :
    ∫ U : SUNFreeConfig Nτ L N,
      (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
        (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
      ∂(μActiveLinks N (freeBoxLinks Nτ L)) = 0 := by
  let P : SpatialSite → Prop := fun z => z i₀ ≤ m
  let flip : SUNFreeConfig Nτ L N ≃ᵐ SUNFreeConfig Nτ L N :=
    piCoordEquivSU fun e => match e.1 with
      | FTLink.time t z => mulLeftMEquivSU (if t = t₀ ∧ P z then suNCenterElem N 1 else 1)
      | FTLink.space _ _ _ => MeasurableEquiv.refl _
  have hmp : MeasurePreserving flip (μActiveLinks N (freeBoxLinks Nτ L)) (μActiveLinks N (freeBoxLinks Nτ L)) :=
    mp_piCoordEquivSU _ fun e => by
      cases e.1 with
      | time t z => exact measurePreserving_mul_left (suNHaarMeasure N) _
      | space _ _ _ => exact MeasurePreserving.id _
  let g : SUNFreeConfig Nτ L N → ℂ := fun U =>
    (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
      (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
  have hExt : ∀ (U : SUNFreeConfig Nτ L N) {e : FTLink Nτ}, e ∈ freeBoxLinks Nτ L →
      extendSUNFree (flip U) e = match e with
        | .time t z => (if t = t₀ ∧ P z then suNCenterElem N 1 else 1) * extendSUNFree U (.time t z)
        | .space t z i => extendSUNFree U (.space t z i) := fun U e he => by
    cases e <;> simp [extendSUNFree, flip, piCoordEquivSU, mulLeftMEquivSU, he]
  have hPlaq : ∀ U (p : FTPlaq Nτ), p ∈ C₀ →
      sunPlaqHol (extendSUNFree (flip U)) p = sunPlaqHol (extendSUNFree U) p := fun U p hp => by
    have hpB := hC₀ hp
    have hEq : sunPlaqHol (extendSUNFree (flip U)) p =
        sunPlaqHol (fun e => match e with
          | .time t z => (if t = t₀ ∧ P z then suNCenterElem N 1 else 1) * extendSUNFree U (.time t z)
          | .space t z i => extendSUNFree U (.space t z i)) p := by
      refine sunPlaqHol_eq_of_eq_on_ftPlaqLinks p fun e he => hExt U ?_
      cases p with
      | temp t z i =>
        rcases mem_boxPlaqs_temp.mp hpB with ⟨h1, h2⟩
        simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact mem_freeBoxLinks_time.mpr h1
        · exact mem_freeBoxLinks_space.mpr ⟨h1, h2⟩
        · exact mem_freeBoxLinks_time.mpr h2
        · exact mem_freeBoxLinks_space.mpr ⟨h1, h2⟩
      | space t z pl =>
        rcases mem_boxPlaqs_space.mp hpB with ⟨h1, h2, h3, h4⟩
        simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact mem_freeBoxLinks_space.mpr ⟨h1, h2⟩
        · exact mem_freeBoxLinks_space.mpr ⟨h2, h4⟩
        · exact mem_freeBoxLinks_space.mpr ⟨h3, step3_comm z pl.dir1 pl.dir2 ▸ h4⟩
        · exact mem_freeBoxLinks_space.mpr ⟨h1, h3⟩
    rw [hEq]
    refine sunPlaqHol_sliceFlip t₀ P (extendSUNFree U) p fun z i hpeq => ?_
    by_cases hi : i = i₀
    · subst hi; have hne := hMiss p hp z hpeq
      simp only [P, step3, Function.update_self]; omega
    · simp only [P, step3, Function.update_of_ne (Ne.symm hi)]
  have hLoop : ∀ U (z : SpatialSite), z ∈ spatialBox L →
      sunPolyakovLoop N (extendSUNFree (flip U)) z =
        (if P z then znChar N 1 else 1) * sunPolyakovLoop N (extendSUNFree U) z := fun U z hz => by
    have hHol : sunPolyakovHol (extendSUNFree (flip U)) z =
        sunPolyakovHol (fun e => match e with
          | .time t w => (if t = t₀ ∧ P w then suNCenterElem N 1 else 1) * extendSUNFree U (.time t w)
          | .space t w i => extendSUNFree U (.space t w i)) z :=
      prodPath_congr fun k => hExt U (mem_freeBoxLinks_time.mpr hz)
    rw [sunPolyakovLoop, hHol, ← sunPolyakovLoop, sunPolyakovLoop_sliceFlip]
  set ω : ℂ := if P x then znChar N 1 else znChar N (-1)
  have hω_ne : ω ≠ 1 := by
    by_cases hPx : P x
    · simp only [ω, if_pos hPx]; exact znChar_one_ne_one hN
    · simp only [ω, if_neg hPx]
      intro hEq
      have h1 : znChar N 1 = 1 := by
        have := congrArg (starRingEnd ℂ) hEq
        rw [znChar_neg, Complex.conj_conj, map_one] at this; exact this
      exact znChar_one_ne_one hN h1
  have hCov : ω * (∫ U, g U ∂(μActiveLinks N (freeBoxLinks Nτ L))) =
      ∫ U, g U ∂(μActiveLinks N (freeBoxLinks Nτ L)) := by
    rw [← integral_const_mul]
    calc ∫ U, ω * g U ∂(μActiveLinks N (freeBoxLinks Nτ L))
        = ∫ U, g (flip U) ∂(μActiveLinks N (freeBoxLinks Nτ L)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => by
            have hP : ∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree (flip U)) p) : ℂ) =
                ∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ) :=
              Finset.prod_congr rfl fun p hp => by rw [hPlaq U p hp]
            dsimp only [g]; rw [hP, hLoop U x hx, hLoop U y hy]
            by_cases hPx : P x
            · have hPy : ¬ P y := by simp only [P] at hPx ⊢; omega
              simp only [ω, if_pos hPx, if_neg hPy, one_mul]; ring
            · have hPy : P y := by simp only [P] at hPx ⊢; omega
              simp only [ω, if_neg hPx, if_pos hPy, one_mul, map_mul, ← znChar_neg]; ring)
      _ = ∫ U, g U ∂(μActiveLinks N (freeBoxLinks Nτ L)) := hmp.integral_comp' (g := g)
  exact mul_left_cancel₀ (sub_ne_zero.mpr hω_ne) (by linear_combination hCov)

/-- **Free-BC Small-`β` Exponential Decay (Uniform in `N ≥ 2, N_τ ≥ 1, L`):**
`‖⟨P(x) P(y)†⟩_{free, L}‖ ≤ 2^{24 N_τ + 1} · (sunQConf (max β_t β_s))^{N_τ ‖x - y‖_1}`. -/
theorem sunFreeExpect_polyakovTwoPt_smallBeta_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    {x y : SpatialSite} (hx : x ∈ spatialBox L) (hy : y ∈ spatialBox L) :
    ‖sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y))‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * (sunQConf (max βt βs)) ^ (Nτ * l1Dist3 x y) := by
  classical
  let LF : Finset (FTLink Nτ) :=
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t x) ∪
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t y)
  let PF : Finset (FTPlaq Nτ) := (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ∩ boxPlaqs Nτ L
  have hPFcard : PF.card ≤ 12 * Nτ :=
    (Finset.card_le_card Finset.inter_subset_left).trans
      ((Finset.card_union_le _ _).trans (by linarith [card_polyakovPlaqs_le Nτ x, card_polyakovPlaqs_le Nτ y]))
  have hMin : ∀ C₀ ∈ sunBdryClusters ftPlaqNbrs (boxPlaqs Nτ L) PF,
      (∫ U : SUNFreeConfig Nτ L N,
        (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
          (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
        ∂(μActiveLinks N (freeBoxLinks Nτ L))) ≠ 0 →
      Nτ * l1Dist3 x y ≤ C₀.card := by
    intro C₀ hC₀ hne
    have hSub : C₀ ⊆ boxPlaqs Nτ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₀).1
    let idx := (Finset.univ : Finset (ZMod Nτ)) ×ˢ
      ((Finset.univ : Finset (Fin 3)).sigma fun i => Finset.Ico (min (x i) (y i)) (max (x i) (y i)))
    have hEx : ∀ a ∈ idx, ∃ p ∈ C₀, ∃ z : SpatialSite, p = .temp a.1 z a.2.1 ∧ z a.2.1 = a.2.2 := fun a ha => by
      rcases Finset.mem_product.mp ha with ⟨_, h2⟩
      rcases Finset.mem_sigma.mp h2 with ⟨_, hm⟩
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
      by_contra hNone; push Not at hNone
      exact hne (free_twoPt_centerFlip_vanish hN βt βs hx hy hSub a.1 a.2.1 a.2.2 hm1 hm2 hNone)
    choose f hfC hfz hfEq hfCoord using hEx
    have hInj : Set.InjOn (fun a => if h : a ∈ idx then f a h else .temp 0 0 0) (idx : Set _) := by
      intro a ha b hb hEq
      simp only [Finset.mem_coe] at ha hb
      simp only [dif_pos ha, dif_pos hb] at hEq
      have h1 := hfEq a ha; have h2 := hfEq b hb
      rw [hEq] at h1
      have h12 := h1.symm.trans h2
      simp only [FTPlaq.temp.injEq] at h12
      rcases h12 with ⟨ht, hz, hi⟩
      refine Prod.ext ht (Sigma.ext hi (heq_of_eq ?_))
      have hc1 := hfCoord a ha; have hc2 := hfCoord b hb
      rw [← hc1, ← hc2, hz, hi]
    have hCardLe : idx.card ≤ C₀.card :=
      Finset.card_le_card_of_injOn (fun a => if h : a ∈ idx then f a h else .temp 0 0 0)
        (fun a ha => by simp only [Finset.mem_coe] at ha; simp only [dif_pos ha]; exact hfC a ha) hInj
    have hIdxCard : idx.card = Nτ * l1Dist3 x y := by
      simp only [idx, Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_sigma, Int.card_Ico]
      congr 1; unfold l1Dist3
      exact Finset.sum_congr rfl fun i _ => by omega
    omega
  have hBnd := sunExpect_norm_le_of_area_bound (freeBoxLinks Nτ L) (boxPlaqs Nτ L) PF
    ftPlaqLinks ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm) card_ftPlaqNbrs_le_24
    (fun _ _ hne ⟨e, h1, h2⟩ => mem_ftPlaqNbrs_iff.mpr ⟨hne, e, h1, h2⟩)
    sunPlaqHol sunPlaqHol_eq_of_eq_on_ftPlaqLinks extendSUNFree
    (fun _ _ e he hEq => by simp [extendSUNFree, he, hEq])
    (fun _ _ e he => by simp [extendSUNFree, he])
    continuous_extendSUNFree_apply
    (fun p => continuous_sunPlaqHol_of extendSUNFree continuous_extendSUNFree_apply p)
    (ftPlaqBeta βt βs) (le_max_of_le_left hβt) hMax
    (fun p _ => by cases p <;> simp [ftPlaqBeta, hβt, hβs])
    (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)) LF
    ((continuous_sunPolyakovLoop_of extendSUNFree continuous_extendSUNFree_apply x).mul
      (Complex.continuous_conj.comp (continuous_sunPolyakovLoop_of extendSUNFree continuous_extendSUNFree_apply y)))
    (fun U => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (norm_sunPolyakovLoop_le_one (by omega) _ x) (norm_nonneg _)
        (norm_sunPolyakovLoop_le_one (by omega) _ y))
    (fun U V hUV => by
      have hxH : sunPolyakovHol U x = sunPolyakovHol V x :=
        prodPath_congr fun k => hUV _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      have hyH : sunPolyakovHol U y = sunPolyakovHol V y :=
        prodPath_congr fun k => hUV _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      simp only [sunPolyakovLoop, hxH, hyH])
    (fun p hpB e hep heLF => by
      refine Finset.mem_inter.mpr ⟨?_, hpB⟩
      have hpL : p ∈ ftLinkPlaqs e := (mem_ftLinkPlaqs_iff p e).mpr hep
      rcases Finset.mem_union.mp heLF with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩))
    (Nτ * l1Dist3 x y) hMin
  refine (show _ = _ from rfl : sunFreeExpect Nτ L N βt βs _ = _) ▸ hBnd.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_nonneg (sunQConf_nonneg (le_max_of_le_left hβt)) _))

/-- Exponential-decay form of free-BC small-`β` confinement with explicit `N_τ`-linear decay-rate
lower bound `sunDecayRateLowerBound Nτ (max βt βs) > 0`. -/
theorem sunFreeExpect_polyakovTwoPt_smallBeta_exp_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hPos : 0 < max βt βs) (hMax : max βt βs ≤ sunBetaConf)
    {x y : SpatialSite} (hx : x ∈ spatialBox L) (hy : y ∈ spatialBox L) :
    ‖sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y))‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * Real.exp (-sunDecayRateLowerBound Nτ (max βt βs) * (l1Dist3 x y : ℝ)) := by
  rw [← sunQConf_pow_eq_exp_neg_decayRate hPos]
  exact sunFreeExpect_polyakovTwoPt_smallBeta_decay hN hβt hβs hMax hx hy

/-! ### 3. Cold-BC Small-`β` Exponential Decay & Infinite-Volume Vanishing -/

private lemma linfDist3_step3_diff (z : SpatialSite) (i : Fin 3) :
    linfDist3 (step3 z i) 0 ≤ linfDist3 z 0 + 1 ∧ linfDist3 z 0 ≤ linfDist3 (step3 z i) 0 + 1 := by
  have hle : ∀ (a b : SpatialSite), (∀ j, (a j).natAbs ≤ (b j).natAbs + 1) → linfDist3 a 0 ≤ linfDist3 b 0 + 1 := by
    intro a b hab; unfold linfDist3
    refine Finset.sup_le fun j _ => ?_
    have hj : (b j - 0).natAbs ≤ Finset.univ.sup (fun k : Fin 3 => (b k - 0).natAbs) :=
      Finset.le_sup (f := fun k : Fin 3 => (b k - 0).natAbs) (Finset.mem_univ j)
    have := hab j; simp only [Pi.zero_apply, sub_zero] at hj ⊢; omega
  exact ⟨hle _ _ fun j => by unfold step3; by_cases h : j = i <;> [ (subst h; simp; omega); simp [h] ],
    hle _ _ fun j => by unfold step3; by_cases h : j = i <;> [ (subst h; simp; omega); simp [h] ]⟩

private lemma cold_onePt_centerFlip_vanish {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    (βt βs : ℝ) (k : ZMod N) {x : SpatialSite}
    {C₀ : Finset (FTPlaq Nτ)} (_hC₀ : C₀ ⊆ boxPlaqs Nτ L)
    (t₀ : ZMod Nτ) (r : ℕ) (hrLo : linfDist3 x 0 ≤ r) (hrHi : r < L)
    (hMiss : ∀ p ∈ C₀, ∀ z i, p = .temp t₀ z i → max (linfDist3 z 0) (linfDist3 (step3 z i) 0) ≠ r + 1) :
    ∫ U : SUNColdConfig Nτ L N,
      sunPolyakovLoop N (extendSUNCold k U) x *
        (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNCold k U) p) : ℂ))
      ∂(μActiveLinks N (coldFreeLinks Nτ L)) = 0 := by
  let P : SpatialSite → Prop := fun z => linfDist3 z 0 ≤ r
  let flip : SUNColdConfig Nτ L N ≃ᵐ SUNColdConfig Nτ L N :=
    piCoordEquivSU fun e => match e.1 with
      | FTLink.time t z => mulLeftMEquivSU (if t = t₀ ∧ P z then suNCenterElem N 1 else 1)
      | FTLink.space _ _ _ => MeasurableEquiv.refl _
  have hmp : MeasurePreserving flip (μActiveLinks N (coldFreeLinks Nτ L)) (μActiveLinks N (coldFreeLinks Nτ L)) :=
    mp_piCoordEquivSU _ fun e => by
      cases e.1 with
      | time t z => exact measurePreserving_mul_left (suNHaarMeasure N) _
      | space _ _ _ => exact MeasurePreserving.id _
  let g : SUNColdConfig Nτ L N → ℂ := fun U =>
    sunPolyakovLoop N (extendSUNCold k U) x *
      (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNCold k U) p) : ℂ))
  have hExt : ∀ (U : SUNColdConfig Nτ L N) (e : FTLink Nτ),
      extendSUNCold k (flip U) e = match e with
        | .time t z => (if t = t₀ ∧ P z then suNCenterElem N 1 else 1) * extendSUNCold k U (.time t z)
        | .space t z i => extendSUNCold k U (.space t z i) := fun U e => by
    cases e with
    | time t z =>
      by_cases hIn : FTLink.time t z ∈ coldFreeLinks Nτ L
      · simp [extendSUNCold, flip, piCoordEquivSU, mulLeftMEquivSU, hIn]
      · have hNotP : ¬ P z := fun hPz => hIn (mem_coldFreeLinks_time.mpr
          (mem_spatialBoxInt_iff.mpr fun j => by
            have hd := le_trans hPz (by omega : r ≤ L - 1)
            have hj : Int.natAbs (z j) ≤ linfDist3 z 0 := by
              simpa [linfDist3] using Finset.le_sup (f := fun k : Fin 3 => (z k - 0).natAbs) (Finset.mem_univ j)
            omega))
        simp [extendSUNCold, hIn, hNotP]
    | space t z i =>
      by_cases hIn : FTLink.space t z i ∈ coldFreeLinks Nτ L <;>
        simp [extendSUNCold, flip, piCoordEquivSU, hIn]
  have hPlaq : ∀ U (p : FTPlaq Nτ), p ∈ C₀ →
      sunPlaqHol (extendSUNCold k (flip U)) p = sunPlaqHol (extendSUNCold k U) p := fun U p hp => by
    rw [show extendSUNCold k (flip U) = fun e => match e with
        | .time t z => (if t = t₀ ∧ P z then suNCenterElem N 1 else 1) * extendSUNCold k U (.time t z)
        | .space t z i => extendSUNCold k U (.space t z i) from funext (hExt U)]
    refine sunPlaqHol_sliceFlip t₀ P (extendSUNCold k U) p fun z i hpeq => ?_
    have hne := hMiss p hp z i hpeq
    have hd := linfDist3_step3_diff z i
    simp only [P]; omega
  have hCov : znChar N 1 * (∫ U, g U ∂(μActiveLinks N (coldFreeLinks Nτ L))) =
      ∫ U, g U ∂(μActiveLinks N (coldFreeLinks Nτ L)) := by
    rw [← integral_const_mul]
    calc ∫ U, znChar N 1 * g U ∂(μActiveLinks N (coldFreeLinks Nτ L))
        = ∫ U, g (flip U) ∂(μActiveLinks N (coldFreeLinks Nτ L)) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => by
            have hP : ∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNCold k (flip U)) p) : ℂ) =
                ∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNCold k U) p) : ℂ) :=
              Finset.prod_congr rfl fun p hp => by rw [hPlaq U p hp]
            have hL : sunPolyakovLoop N (extendSUNCold k (flip U)) x =
                znChar N 1 * sunPolyakovLoop N (extendSUNCold k U) x := by
              rw [show extendSUNCold k (flip U) = _ from funext (hExt U), sunPolyakovLoop_sliceFlip,
                if_pos (show P x from hrLo)]
            dsimp only [g]; rw [hP, hL]; ring)
      _ = ∫ U, g U ∂(μActiveLinks N (coldFreeLinks Nτ L)) := hmp.integral_comp' (g := g)
  exact mul_left_cancel₀ (sub_ne_zero.mpr (znChar_one_ne_one hN)) (by linear_combination hCov)

/-- **Cold-BC Small-`β` Exponential Decay (`∀ L, k, x`):**
`‖⟨P(x)⟩_{B_L, ω_k}‖ ≤ 2^{12 N_τ + 1} · (sunQConf (max β_t β_s))^{N_τ (L - ‖x‖_∞)}`. -/
theorem sunColdExpect_polyakovLoop_smallBeta_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    (k : ZMod N) (x : SpatialSite) :
    ‖sunColdExpect Nτ L N βt βs k (fun U => sunPolyakovLoop N U x)‖ ≤
      (2 : ℝ) ^ (12 * Nτ + 1) * (sunQConf (max βt βs)) ^ (Nτ * (L - linfDist3 x 0)) := by
  classical
  let LF : Finset (FTLink Nτ) := (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t x)
  let PF : Finset (FTPlaq Nτ) := polyakovPlaqs Nτ x ∩ boxPlaqs Nτ L
  have hPFcard : PF.card ≤ 6 * Nτ :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_polyakovPlaqs_le Nτ x)
  have hMin : ∀ C₀ ∈ sunBdryClusters ftPlaqNbrs (boxPlaqs Nτ L) PF,
      (∫ U : SUNColdConfig Nτ L N,
        sunPolyakovLoop N (extendSUNCold k U) x *
          (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNCold k U) p) : ℂ))
        ∂(μActiveLinks N (coldFreeLinks Nτ L))) ≠ 0 →
      Nτ * (L - linfDist3 x 0) ≤ C₀.card := by
    intro C₀ hC₀ hne
    have hSub : C₀ ⊆ boxPlaqs Nτ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₀).1
    let idx := (Finset.univ : Finset (ZMod Nτ)) ×ˢ Finset.Ico (linfDist3 x 0) L
    have hEx : ∀ a ∈ idx, ∃ p ∈ C₀, ∃ z i, p = .temp a.1 z i ∧
        max (linfDist3 z 0) (linfDist3 (step3 z i) 0) = a.2 + 1 := fun a ha => by
      rcases Finset.mem_Ico.mp (Finset.mem_product.mp ha).2 with ⟨hr1, hr2⟩
      by_contra hNone; push Not at hNone
      exact hne (cold_onePt_centerFlip_vanish hN βt βs k hSub a.1 a.2 hr1 hr2 hNone)
    choose f hfC hfz hfi hfEq hfMax using hEx
    have hInj : Set.InjOn (fun a => if h : a ∈ idx then f a h else .temp 0 0 0) (idx : Set _) := by
      intro a ha b hb hEq
      simp only [Finset.mem_coe] at ha hb; simp only [dif_pos ha, dif_pos hb] at hEq
      have h12 := (hfEq a ha).symm.trans (hEq ▸ hfEq b hb)
      simp only [FTPlaq.temp.injEq] at h12
      rcases h12 with ⟨ht, hz, hi⟩
      have hm1 := hfMax a ha; have hm2 := hfMax b hb
      rw [hz, hi] at hm1; exact Prod.ext ht (by omega)
    have hCardLe : idx.card ≤ C₀.card :=
      Finset.card_le_card_of_injOn (fun a => if h : a ∈ idx then f a h else .temp 0 0 0)
        (fun a ha => by simp only [Finset.mem_coe] at ha; simp only [dif_pos ha]; exact hfC a ha) hInj
    have hIdxCard : idx.card = Nτ * (L - linfDist3 x 0) := by
      simp [idx, Finset.card_product, ZMod.card]
    omega
  have hBnd := sunExpect_norm_le_of_area_bound (coldFreeLinks Nτ L) (boxPlaqs Nτ L) PF
    ftPlaqLinks ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm) card_ftPlaqNbrs_le_24
    (fun _ _ hne ⟨e, h1, h2⟩ => mem_ftPlaqNbrs_iff.mpr ⟨hne, e, h1, h2⟩)
    sunPlaqHol sunPlaqHol_eq_of_eq_on_ftPlaqLinks (extendSUNCold k)
    (fun _ _ e he hEq => by simp [extendSUNCold, he, hEq])
    (fun _ _ e he => by cases e <;> simp [extendSUNCold, he])
    (continuous_extendSUNCold_apply k)
    (fun p => continuous_sunPlaqHol_of (extendSUNCold k) (continuous_extendSUNCold_apply k) p)
    (ftPlaqBeta βt βs) (le_max_of_le_left hβt) hMax
    (fun p _ => by cases p <;> simp [ftPlaqBeta, hβt, hβs])
    (fun U => sunPolyakovLoop N U x) LF
    (continuous_sunPolyakovLoop_of (extendSUNCold k) (continuous_extendSUNCold_apply k) x)
    (fun U => norm_sunPolyakovLoop_le_one (by omega) _ x)
    (fun U V hUV => by
      have hxH : sunPolyakovHol U x = sunPolyakovHol V x :=
        prodPath_congr fun j => hUV _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      simp only [sunPolyakovLoop, hxH])
    (fun p hpB e hep heLF => by
      rcases Finset.mem_image.mp heLF with ⟨t, _, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, (mem_ftLinkPlaqs_iff p _).mpr hep⟩, hpB⟩)
    (Nτ * (L - linfDist3 x 0)) hMin
  refine (show _ = _ from rfl : sunColdExpect Nτ L N βt βs k _ = _) ▸ hBnd.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (pow_nonneg (sunQConf_nonneg (le_max_of_le_left hβt)) _))

/-- **Cold-BC Infinite-Volume Vanishing at Small `β`:**
for every `N ≥ 2, N_τ ≥ 1`, `0 ≤ β_t, β_s` with `max β_t β_s ≤ sunBetaConf`, center sector
`k : ZMod N`, and site `x ∈ ℤ³`, `⟨P(x)⟩_{B_L, ω_k} → 0` as `L → ∞`. -/
theorem tendsto_sunColdExpect_polyakovLoop_zero {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    (k : ZMod N) (x : SpatialSite) :
    Tendsto (fun L : ℕ => sunColdExpect Nτ L N βt βs k (fun U => sunPolyakovLoop N U x)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun L => norm_nonneg _)
    (fun L => sunColdExpect_polyakovLoop_smallBeta_decay hN hβt hβs hMax k x) ?_
  have hq0 : 0 ≤ sunQConf (max βt βs) := sunQConf_nonneg (le_max_of_le_left hβt)
  have hq1 : sunQConf (max βt βs) < 1 :=
    lt_of_le_of_lt (sunQConf_le_of_le_sunBetaConf hMax) (by norm_num)
  have hShift : Tendsto (fun L : ℕ => Nτ * (L - linfDist3 x 0)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    refine ⟨b + linfDist3 x 0, fun L hL => ?_⟩
    have hNτ1 : 1 ≤ Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
    have hSub : b ≤ L - linfDist3 x 0 := by omega
    calc b = 1 * b := (one_mul b).symm
      _ ≤ Nτ * (L - linfDist3 x 0) := Nat.mul_le_mul hNτ1 hSub
  have hPow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hShift
  simpa using hPow.const_mul ((2 : ℝ) ^ (12 * Nτ + 1))

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
