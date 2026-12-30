/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaPolymerBound
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.InfiniteVolumeStates

/-!
# Small-`β` Polyakov-Loop Confinement & Unbroken `ℤ_N` Center Symmetry

Proves the complete small-`β` confined phase (`0 ≤ β ≤ betaConf N`, uniform in `N_τ ≥ 1` and
spatial box size `L`) for 4D finite-temperature `ℤ_N` (`N ≥ 2`) lattice gauge theory on
`S¹_{N_τ} × Λ_3`:

1. **Free-BC Finite-Volume & Infinite-Volume Exponential Decay**
   (`freeExpect_polyakovTwoPt_smallBeta_decay`, `freeExpect_polyakovTwoPt_smallBeta_exp_decay`,
   `freePolyakovTwoPtInf_smallBeta_decay`, `freePolyakovTwoPtInf_smallBeta_exp_decay`):
   `‖⟨P(x) P(y)†⟩‖ ≤ 2^{24 N_τ + 1} · exp(-m_conf(β, N_τ, N) · ‖x - y‖_1)` uniformly in `L` and
   in the infinite-volume limit, with explicit lower bound on the Polyakov-loop correlation decay
   rate `m_conf(β, N_τ, N) = smallBetaDecayRateLowerBound Nτ N β = N_τ · (-log(qConf N β)) > 0`.
2. **Cold-BC Exponential Decay & Unbroken `ℤ_N` Center Symmetry**
   (`coldExpect_polyakovLoop_smallBeta_decay`, `coldMagInf_eq_zero_smallBeta`,
   `coldPolyakovInf_eq_zero_smallBeta`):
   `‖⟨P(x)⟩_{B_L, ω_k}‖ ≤ 2^{12 N_τ + 1} · (qConf N β)^{N_τ (L - ‖x‖_∞)}`, proving
   `coldMagInf Nτ N β = 0` and `coldPolyakovInf Nτ N β k x = 0` for all `k ∈ ZMod N` even under
   symmetry-breaking cold boundary conditions.
3. **Periodic-BC Uniform Exponential Decay**
   (`perExpect_polyakovTwoPt_smallBeta_decay`, `perExpect_polyakovTwoPt_smallBeta_exp_decay`):
   `‖⟨P(x) P(y)†⟩_{per, L}‖ ≤ 2^{24 N_τ + 1} · exp(-m_conf(β, N_τ, N) · torusL1Dist x y)`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Filter

noncomputable section

/-- Convert a valid open cluster `κ₀` into a plaquette-charge function `f : Plaq → ZMod N` with
identical support cardinality and Gauss-law boundary. -/
private lemma openCluster_to_fn {Plaq Link : Type*} [DecidableEq Plaq] [DecidableEq Link]
    {N : ℕ} [NeZero N] {Pset : Finset Plaq} {Lfree : Finset Link} {inc : Plaq → Link → ℤ}
    {J : Link → ZMod N} {κ₀ : SurfPoly Plaq N}
    (hV : IsValidSurf Pset κ₀)
    (hG : ∀ e ∈ Lfree, (∑ x ∈ κ₀, (inc x.1 e : ZMod N) * x.2) + J e = 0) :
    ∃ f : Plaq → ZMod N,
      (Pset.filter fun p => f p ≠ 0).card = κ₀.card ∧
      ∀ e ∈ Lfree, (∑ p ∈ Pset, (inc p e : ZMod N) * f p) + J e = 0 := by
  classical
  let f : Plaq → ZMod N := fun p => ∑ x ∈ κ₀.filter (fun x => x.1 = p), x.2
  have hfVal : ∀ x ∈ κ₀, f x.1 = x.2 := fun x hx => by
    unfold f; rw [Finset.sum_eq_single x]
    · intro y hy hne
      have h1 := (Finset.mem_filter.mp hy).2
      exact (hne (Prod.ext h1 (hV.2 y (Finset.mem_filter.mp hy).1 x hx h1))).elim
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hx, rfl⟩)).elim
  have hfZero : ∀ p, p ∉ surfSupp κ₀ → f p = 0 := fun p hp => by
    unfold f; refine Finset.sum_eq_zero fun x hx => ?_
    exfalso; exact hp (Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
  have hSuppEq : Pset.filter (fun p => f p ≠ 0) = surfSupp κ₀ := by
    ext p; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨_, hnz⟩; by_contra hnot; exact hnz (hfZero p hnot)
    · intro hp; rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      exact ⟨(hV.1 x hx).1, by rw [hfVal x hx]; exact (hV.1 x hx).2⟩
  refine ⟨f, by rw [hSuppEq, card_surfSupp_eq hV], fun e he => ?_⟩
  have hSub : surfSupp κ₀ ⊆ Pset := fun p hp => by
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hV.1 x hx).1
  have hSumEq : (∑ p ∈ Pset, (inc p e : ZMod N) * f p) = ∑ x ∈ κ₀, (inc x.1 e : ZMod N) * x.2 := by
    rw [← Finset.sum_subset hSub (fun p _ hpNot => by simp [hfZero p hpNot])]
    symm
    refine Finset.sum_bij (fun x _ => x.1) (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (fun x₁ hx₁ x₂ hx₂ h => Prod.ext h (hV.2 x₁ hx₁ x₂ hx₂ h))
      (fun p hp => by rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
      (fun x hx => by rw [hfVal x hx])
  rw [hSumEq]; exact hG e he

/-! ### 1. Free-BC Finite-Volume & Infinite-Volume Exponential Decay -/

/-- **Headline Theorem (Free-BC Small-`β` Exponential Decay, Uniform in `L`):**
for EVERY `N_τ ≥ 1`, `N ≥ 2`, `0 ≤ β ≤ betaConf N`, box radius `L`, and sites `x, y ∈ B_L`,
`‖⟨P(x) P(y)†⟩_{B_L, free}‖ ≤ 2^{24 N_τ + 1} · (qConf N β)^{N_τ ‖x - y‖_1}`. -/
theorem freeExpect_polyakovTwoPt_smallBeta_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N)
    {x y : SpatialSite} (hx : x ∈ spatialBox L) (hy : y ∈ spatialBox L) :
    ‖freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * (qConf N β) ^ (Nτ * l1Dist3 x y) := by
  classical
  rw [freeExpect_polyakovTwoPt_char_expansion hN β x y]
  let PJ : Finset (FTPlaq Nτ) := (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ∩ boxPlaqs Nτ L
  have hPJcard : PJ.card ≤ 12 * Nτ :=
    (Finset.card_le_card Finset.inter_subset_left).trans
      ((Finset.card_union_le _ _).trans (by
        have h1 := card_polyakovPlaqs_le Nτ x; have h2 := card_polyakovPlaqs_le Nτ y; omega))
  have hPJcov : ∀ e ∈ freeBoxLinks Nτ L,
      ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N) ≠ 0 →
      ∀ p ∈ boxPlaqs Nτ L, plaqCoeff p e ≠ 0 → p ∈ PJ := by
    intro e _ hJe p hpB hpe
    refine Finset.mem_inter.mpr ⟨?_, hpB⟩
    have hpLink : p ∈ ftLinkPlaqs e := (mem_ftLinkPlaqs_iff p e).mpr (mem_ftPlaqLinks_of_plaqCoeff_ne_zero hpe)
    cases e with
    | space _ _ _ => simp [polyakovCoeff] at hJe
    | time t z =>
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpLink⟩)
      · by_cases hzy : z = y
        · subst hzy; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpLink⟩)
        · simp [polyakovCoeff, hzx, hzy] at hJe
  have hMin : ∀ κ₀ ∈ openClusters ftPlaqNbrs (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff PJ N
      (fun e => ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N)),
      Nτ * l1Dist3 x y ≤ κ₀.card := by
    intro κ₀ hκ₀
    rcases Finset.mem_filter.mp hκ₀ with ⟨_, hV, _, hG⟩
    rcases openCluster_to_fn hV hG with ⟨f, hCard, hGf⟩
    rw [← hCard]
    exact free_twoPt_area_lower_bound hN hx hy f hGf
  have hBnd := charRatio_norm_le_of_area_bound hN hβ0 hβ1 ftPlaqNbrs
    (fun _ _ => ftPlaqNbrs_symm) card_ftPlaqNbrs_le_24
    (freeBoxLinks Nτ L) (boxPlaqs Nτ L) plaqCoeff
    (fun _ _ _ _ hne ⟨_, _, h1, h2⟩ => mem_ftPlaqNbrs_of_shared_link hne h1 h2)
    PJ (fun e => ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N)) hPJcov
    (Nτ * l1Dist3 x y) hMin
  refine hBnd.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (qConf_nonneg N hβ0) _))
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Exponential form of free-BC small-`β` confinement (`0 < β ≤ betaConf N`), displaying the
explicit `N_τ`-linear lower bound `smallBetaDecayRateLowerBound Nτ N β = N_τ (-log(qConf N β)) > 0`
on the Polyakov-loop correlation decay rate. -/
theorem freeExpect_polyakovTwoPt_smallBeta_exp_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaConf N)
    {x y : SpatialSite} (hx : x ∈ spatialBox L) (hy : y ∈ spatialBox L) :
    ‖freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * Real.exp (-smallBetaDecayRateLowerBound Nτ N β * (l1Dist3 x y : ℝ)) := by
  rw [← qConf_pow_eq_exp_neg_decayRateLowerBound hN hβ0]
  exact freeExpect_polyakovTwoPt_smallBeta_decay hN hβ0.le hβ1 hx hy

/-- **Headline Theorem (Infinite-Volume Polyakov-Loop Exponential Decay at Small `β`):**
for EVERY `N_τ ≥ 1`, `N ≥ 2`, `0 ≤ β ≤ betaConf N`, and `x, y ∈ ℤ³`:
`‖freePolyakovTwoPtInf Nτ N β x y‖ ≤ 2^{24 N_τ + 1} · (qConf N β)^{N_τ ‖x - y‖_1}`. -/
theorem freePolyakovTwoPtInf_smallBeta_decay {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N) (x y : SpatialSite) :
    ‖freePolyakovTwoPtInf Nτ N β x y‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * (qConf N β) ^ (Nτ * l1Dist3 x y) := by
  have hLim := (continuous_norm.continuousAt.tendsto).comp
    (tendsto_freeExpect_polyakovTwoPt (Nτ := Nτ) (N := N) hβ0 x y)
  refine le_of_tendsto hLim (eventually_atTop.mpr ⟨max (linfDist3 x 0) (linfDist3 y 0), fun L hL => ?_⟩)
  exact freeExpect_polyakovTwoPt_smallBeta_decay hN hβ0 hβ1
    (mem_spatialBox_of_linfDist3_le (le_trans (le_max_left _ _) hL))
    (mem_spatialBox_of_linfDist3_le (le_trans (le_max_right _ _) hL))

/-- Exponential form of infinite-volume small-`β` confinement (`0 < β ≤ betaConf N`). -/
theorem freePolyakovTwoPtInf_smallBeta_exp_decay {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaConf N) (x y : SpatialSite) :
    ‖freePolyakovTwoPtInf Nτ N β x y‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * Real.exp (-smallBetaDecayRateLowerBound Nτ N β * (l1Dist3 x y : ℝ)) := by
  rw [← qConf_pow_eq_exp_neg_decayRateLowerBound hN hβ0]
  exact freePolyakovTwoPtInf_smallBeta_decay hN hβ0.le hβ1 x y

/-! ### 2. Cold-BC Exponential Decay & Unbroken `ℤ_N` Center Symmetry -/

/-- **Headline Theorem (Cold-BC Small-`β` Exponential Decay toward Interior):**
even under symmetry-breaking cold BC `ω_k`, for EVERY `N_τ ≥ 1`, `N ≥ 2`, `0 ≤ β ≤ betaConf N`,
`L`, `k : ZMod N`, and `x ∈ B_L^∘`,
`‖⟨P(x)⟩_{B_L, ω_k}‖ ≤ 2^{12 N_τ + 1} · (qConf N β)^{N_τ (L - ‖x‖_∞)}`. -/
theorem coldExpect_polyakovLoop_smallBeta_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N) (k : ZMod N)
    {x : SpatialSite} (hx : x ∈ spatialBoxInt L) :
    ‖coldExpect Nτ L N β k (fun A => polyakovLoop A x)‖ ≤
      (2 : ℝ) ^ (12 * Nτ + 1) * (qConf N β) ^ (Nτ * (L - linfDist3 x 0)) := by
  classical
  rw [coldExpect_polyakovLoop_sector, norm_mul, norm_znChar, one_mul,
    coldExpect_polyakovLoop_zero_char_expansion hN β x]
  let PJ : Finset (FTPlaq Nτ) := polyakovPlaqs Nτ x ∩ boxPlaqs Nτ L
  have hPJcard : PJ.card ≤ 6 * Nτ :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_polyakovPlaqs_le Nτ x)
  have hPJcov : ∀ e ∈ coldFreeLinks Nτ L, (polyakovCoeff x e : ZMod N) ≠ 0 →
      ∀ p ∈ boxPlaqs Nτ L, plaqCoeff p e ≠ 0 → p ∈ PJ := by
    intro e _ hJe p hpB hpe
    refine Finset.mem_inter.mpr ⟨?_, hpB⟩
    have hpLink : p ∈ ftLinkPlaqs e := (mem_ftLinkPlaqs_iff p e).mpr (mem_ftPlaqLinks_of_plaqCoeff_ne_zero hpe)
    cases e with
    | space _ _ _ => simp [polyakovCoeff] at hJe
    | time t z =>
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpLink⟩
      · simp [polyakovCoeff, hzx] at hJe
  have hMin : ∀ κ₀ ∈ openClusters ftPlaqNbrs (boxPlaqs Nτ L) (coldFreeLinks Nτ L) plaqCoeff PJ N
      (fun e => (polyakovCoeff x e : ZMod N)),
      Nτ * (L - linfDist3 x 0) ≤ κ₀.card := by
    intro κ₀ hκ₀
    rcases Finset.mem_filter.mp hκ₀ with ⟨_, hV, _, hG⟩
    rcases openCluster_to_fn hV hG with ⟨f, hCard, hGf⟩
    rw [← hCard]
    exact cold_onePt_area_lower_bound hN hx f hGf
  have hBnd := charRatio_norm_le_of_area_bound hN hβ0 hβ1 ftPlaqNbrs
    (fun _ _ => ftPlaqNbrs_symm) card_ftPlaqNbrs_le_24
    (coldFreeLinks Nτ L) (boxPlaqs Nτ L) plaqCoeff
    (fun _ _ _ _ hne ⟨_, _, h1, h2⟩ => mem_ftPlaqNbrs_of_shared_link hne h1 h2)
    PJ (fun e => (polyakovCoeff x e : ZMod N)) hPJcov
    (Nτ * (L - linfDist3 x 0)) hMin
  refine hBnd.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (qConf_nonneg N hβ0) _))
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **Headline Theorem (Unbroken `ℤ_N` Center Symmetry at Small `β`):**
for EVERY `N_τ ≥ 1`, `N ≥ 2`, and `0 ≤ β ≤ betaConf N`, `coldMagInf Nτ N β = 0`! -/
theorem coldMagInf_eq_zero_smallBeta {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N) :
    coldMagInf Nτ N β = 0 := by
  have hLim := (continuous_norm.continuousAt.tendsto).comp
    (tendsto_coldExpect_polyakovLoop (Nτ := Nτ) (N := N) hN hβ0 0 0)
  simp only [coldPolyakovInf, znChar_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] at hLim
  have hZero : Tendsto (fun L : ℕ => (2 : ℝ) ^ (12 * Nτ + 1) * (1 / 2 : ℝ) ^ L) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ (12 * Nτ + 1))
  have hAbs0 : |coldMagInf Nτ N β| ≤ 0 := by
    refine le_of_tendsto_of_tendsto hLim hZero (eventually_atTop.mpr ⟨1, fun L hL => ?_⟩)
    have h0Int : (0 : SpatialSite) ∈ spatialBoxInt L := mem_spatialBoxInt_iff.mpr fun i => by
      simp only [Pi.zero_apply]; omega
    have hD := coldExpect_polyakovLoop_smallBeta_decay (Nτ := Nτ) (L := L) (N := N) hN hβ0 hβ1 0 h0Int
    have hDist0 : linfDist3 (0 : SpatialSite) 0 = 0 := by simp [linfDist3]
    rw [hDist0, Nat.sub_zero] at hD
    have hNτ1 : L ≤ Nτ * L := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero (NeZero.ne Nτ))
    have hPowLe : (qConf N β) ^ (Nτ * L) ≤ (1 / 2 : ℝ) ^ L :=
      (pow_le_pow_left₀ (qConf_nonneg N hβ0) (qConf_le_half hN hβ1) _).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hNτ1)
    exact hD.trans (mul_le_mul_of_nonneg_left hPowLe (by positivity))
  exact abs_nonpos_iff.mp hAbs0

/-- Every center-sector infinite-volume Polyakov expectation vanishes identically at small `β`. -/
theorem coldPolyakovInf_eq_zero_smallBeta {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N) (k : ZMod N) (x : SpatialSite) :
    coldPolyakovInf Nτ N β k x = 0 := by
  unfold coldPolyakovInf; rw [coldMagInf_eq_zero_smallBeta hN hβ0 hβ1]; simp

/-! ### 3. Periodic-BC Uniform Exponential Decay -/

/-- **Headline Theorem (Periodic-BC Small-`β` Exponential Decay, Uniform in `L ≥ 1`):**
for EVERY `N_τ ≥ 1`, `L ≥ 1`, `N ≥ 2`, `0 ≤ β ≤ betaConf N`, and `x, y : TorusSite L`,
`‖⟨P(x) P(y)†⟩_{per, L}‖ ≤ 2^{24 N_τ + 1} · (qConf N β)^{N_τ · torusL1Dist x y}`. -/
theorem perExpect_polyakovTwoPt_smallBeta_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N) (x y : TorusSite L) :
    ‖perExpect Nτ L N β (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * (qConf N β) ^ (Nτ * torusL1Dist x y) := by
  classical
  rw [perExpect_polyakovTwoPt_char_expansion hN β x y]
  let PJ : Finset (TorusPlaq Nτ L) := torusPolyakovPlaqs Nτ L x ∪ torusPolyakovPlaqs Nτ L y
  have hPJcard : PJ.card ≤ 12 * Nτ :=
    (Finset.card_union_le _ _).trans (by
      have h1 := card_torusPolyakovPlaqs_le Nτ L x; have h2 := card_torusPolyakovPlaqs_le Nτ L y; omega)
  have hPJcov : ∀ e ∈ (Finset.univ : Finset (TorusLink Nτ L)),
      ((torusPolyakovCoeff x e - torusPolyakovCoeff y e : ℤ) : ZMod N) ≠ 0 →
      ∀ p ∈ (Finset.univ : Finset (TorusPlaq Nτ L)), torusPlaqCoeff p e ≠ 0 → p ∈ PJ := by
    intro e _ hJe p _ hpe
    have hpLink : p ∈ torusLinkPlaqs e :=
      (mem_torusLinkPlaqs_iff p e).mpr (mem_torusPlaqLinks_of_coeff_ne_zero hpe)
    cases e with
    | space _ _ _ => simp [torusPolyakovCoeff] at hJe
    | time t z =>
      by_cases hzx : z = x
      · subst hzx; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpLink⟩)
      · by_cases hzy : z = y
        · subst hzy; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpLink⟩)
        · simp [torusPolyakovCoeff, hzx, hzy] at hJe
  have hMin : ∀ κ₀ ∈ openClusters torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ L))
      (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff PJ N
      (fun e => ((torusPolyakovCoeff x e - torusPolyakovCoeff y e : ℤ) : ZMod N)),
      Nτ * torusL1Dist x y ≤ κ₀.card := by
    intro κ₀ hκ₀
    simp only [openClusters, Finset.mem_filter] at hκ₀
    rcases hκ₀ with ⟨_, hV, _, hG⟩
    rcases openCluster_to_fn hV hG with ⟨f, hCard, hGf⟩
    rw [← hCard]
    exact per_twoPt_area_lower_bound hN x y f fun e => hGf e (Finset.mem_univ e)
  have hBnd := charRatio_norm_le_of_area_bound hN hβ0 hβ1 torusPlaqNbrs
    (fun _ _ => torusPlaqNbrs_symm) card_torusPlaqNbrs_le_24
    (Finset.univ : Finset (TorusLink Nτ L)) (Finset.univ : Finset (TorusPlaq Nτ L)) torusPlaqCoeff
    (fun p _ q _ hne ⟨e, _, h1, h2⟩ => mem_torusPlaqNbrs_iff.mpr
      ⟨hne, e, mem_torusPlaqLinks_of_coeff_ne_zero h1, mem_torusPlaqLinks_of_coeff_ne_zero h2⟩)
    PJ (fun e => ((torusPolyakovCoeff x e - torusPolyakovCoeff y e : ℤ) : ZMod N)) hPJcov
    (Nτ * torusL1Dist x y) hMin
  have hK : ∀ (P : (TorusPlaq Nτ L → ZMod N) → Prop) {iP : DecidablePred P}
      (Q : ({ p : TorusPlaq Nτ L // p ∈ Finset.univ } → ZMod N) → Prop) {iQ : DecidablePred Q}
      {fQ : Fintype ({ p : TorusPlaq Nτ L // p ∈ Finset.univ } → ZMod N)}
      {fS : Fintype { p : TorusPlaq Nτ L // p ∈ Finset.univ }},
      (∀ κ, P (fun p => κ ⟨p, Finset.mem_univ p⟩) ↔ Q κ) →
      (∑ κ ∈ @Finset.filter _ P iP Finset.univ,
        ∏ p : TorusPlaq Nτ L, (znPlaqRatio N β (κ p) : ℂ)) =
      ∑ κ ∈ @Finset.filter _ Q iQ (@Finset.univ _ fQ),
        ∏ p ∈ @Finset.univ _ fS, (znPlaqRatio N β (κ p) : ℂ) := by
    intro P iP Q iQ fQ fS hPQ
    refine Finset.sum_bij (fun κ _ p => κ p.1)
      (fun κ hκ => by
        simp only [Finset.mem_filter] at hκ ⊢
        exact ⟨fQ.complete _, (hPQ _).mp hκ.2⟩)
      (fun _ _ _ _ h => funext fun p => congrFun h ⟨p, Finset.mem_univ p⟩)
      (fun κ hκ => ⟨fun p => κ ⟨p, Finset.mem_univ p⟩,
        by simp only [Finset.mem_filter] at hκ ⊢; exact ⟨Finset.mem_univ _, (hPQ κ).mpr hκ.2⟩, rfl⟩)
      (fun κ _ => Finset.prod_bij (fun p _ => ⟨p, Finset.mem_univ p⟩) (fun _ _ => fS.complete _)
        (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨p, _⟩ _ => ⟨p, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl))
  refine (le_trans ?_ hBnd).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega)) (pow_nonneg (qConf_nonneg N hβ0) _))
  refine le_of_eq (congrArg norm (congrArg₂ (· / ·) ?_ ?_))
  · refine hK _ _ fun κ => forall_congr' fun e => by
      simp only [Finset.mem_univ, true_implies]
      have hS : (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ ⟨p, Finset.mem_univ p⟩) =
          ∑ p ∈ @Finset.univ _ _, (torusPlaqCoeff p.1 e : ZMod N) * κ p :=
        Finset.sum_bij (fun p _ => ⟨p, Finset.mem_univ p⟩) (fun _ _ => Fintype.complete _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨p, _⟩ _ => ⟨p, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hS]
  · refine hK _ _ fun κ => forall_congr' fun e => by
      simp only [Finset.mem_univ, true_implies]
      have hS : (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ ⟨p, Finset.mem_univ p⟩) =
          ∑ p ∈ @Finset.univ _ _, (torusPlaqCoeff p.1 e : ZMod N) * κ p :=
        Finset.sum_bij (fun p _ => ⟨p, Finset.mem_univ p⟩) (fun _ _ => Fintype.complete _)
          (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨p, _⟩ _ => ⟨p, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hS]

/-- Exponential form of periodic-BC small-`β` confinement (`0 < β ≤ betaConf N`). -/
theorem perExpect_polyakovTwoPt_smallBeta_exp_decay {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ betaConf N) (x y : TorusSite L) :
    ‖perExpect Nτ L N β (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * Real.exp (-smallBetaDecayRateLowerBound Nτ N β * (torusL1Dist x y : ℝ)) := by
  rw [← qConf_pow_eq_exp_neg_decayRateLowerBound hN hβ0]
  exact perExpect_polyakovTwoPt_smallBeta_decay hN hβ0.le hβ1 x y

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
