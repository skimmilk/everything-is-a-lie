/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNLimit

/-!
# Small-`β` Thermodynamic Limit and Exponential Decay of the Infinite-Volume Correlator

Applies `SmallBetaSUNLimit.lean` to prove for all `N ≥ 2`, `N_τ ≥ 1`, and `0 ≤ β_t, β_s` with
`max β_t β_s ≤ sunBetaConf`:
1. `cauchySeq_sunFreeExpect_polyakovTwoPt`, `sunFreePolyakovTwoPtInf`, and
   `tendsto_sunFreeExpect_polyakovTwoPt`.
2. `sunFreePolyakovTwoPtInf_exp_decay`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory Filter
open scoped BigOperators Real Classical

noncomputable section

private lemma sunInnerErr_mono_k {k₁ k₂ R_cut D : ℕ} (hk : k₁ ≤ k₂) :
    sunInnerErr k₁ R_cut D ≤ sunInnerErr k₂ R_cut D := by
  unfold sunInnerErr
  have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  have hExp1 : 0 ≤ Real.exp (((k₁ : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ))) - 1 := by
    have : 0 ≤ ((k₁ : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ)) := by positivity
    linarith [Real.add_one_le_exp (((k₁ : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ)))]
  refine add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (add_le_add
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)) 1)
          hExp1 (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
          (Real.exp_pos _).le))
      (by positivity) (by positivity))

lemma ftPlaqBaseDist_adj_le {Nτ : ℕ} [NeZero Nτ] {p q : FTPlaq Nτ}
    (hAdj : q ∈ ftPlaqNbrs p) : ftPlaqBaseDist q ≤ ftPlaqBaseDist p + 1 := by
  rcases mem_ftPlaqNbrs_iff.mp hAdj with ⟨_, e, hpe, hqe⟩
  have hStep : ∀ (z : SpatialSite) (r : FTPlaq Nτ),
      (∃ k : Fin 3, (match r with | .temp _ x _ => x | .space _ x _ => x) = unstep3 z k) ∨
        (match r with | .temp _ x _ => x | .space _ x _ => x) = z →
      ∀ (r' : FTPlaq Nτ),
      (∃ m : Fin 3, (match r' with | .temp _ x _ => x | .space _ x _ => x) = unstep3 z m) ∨
        (match r' with | .temp _ x _ => x | .space _ x _ => x) = z →
      ftPlaqBaseDist r' ≤ ftPlaqBaseDist r + 1 := by
    intro z r hr r' hr'
    have hEqD : ∀ s : FTPlaq Nτ,
        ftPlaqBaseDist s = linfDist3 (match s with | .temp _ x _ => x | .space _ x _ => x) 0 := by
      intro s; cases s <;> rfl
    rw [hEqD r', hEqD r]
    have hCoord : ∀ (x : SpatialSite) (i : Fin 3),
        (∃ k : Fin 3, x = unstep3 z k) ∨ x = z → x i = z i ∨ x i + 1 = z i := by
      intro x i hx; rcases hx with ⟨k, rfl⟩ | rfl
      · by_cases hik : i = k
        · subst hik; right; simp [unstep3]
        · left; simp [unstep3, hik]
      · left; rfl
    unfold linfDist3; refine Finset.sup_le fun i _ => ?_
    have hyi : ((match r with | .temp _ x _ => x | .space _ x _ => x) i - (0 : SpatialSite) i).natAbs ≤
        Finset.univ.sup fun j : Fin 3 =>
          ((match r with | .temp _ x _ => x | .space _ x _ => x) j - (0 : SpatialSite) j).natAbs :=
      Finset.le_sup (f := fun j : Fin 3 =>
        ((match r with | .temp _ x _ => x | .space _ x _ => x) j - (0 : SpatialSite) j).natAbs) (Finset.mem_univ i)
    rcases hCoord _ i hr with h1 | h1 <;> rcases hCoord _ i hr' with h2 | h2 <;> simp only [Pi.zero_apply, sub_zero] at hyi ⊢ <;> omega
  have hpL := (mem_ftLinkPlaqs_iff p e).mpr hpe
  have hqL := (mem_ftLinkPlaqs_iff q e).mpr hqe
  cases e with
  | time t z =>
    have hMem : ∀ r ∈ ftLinkPlaqs (.time t z),
        (∃ k : Fin 3, (match r with | .temp _ x _ => x | .space _ x _ => x) = unstep3 z k) ∨
        (match r with | .temp _ x _ => x | .space _ x _ => x) = z := fun r hr => by
      simp only [ftLinkPlaqs, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
    exact hStep z p (hMem p hpL) q (hMem q hqL)
  | space t z i =>
    have hMem : ∀ r ∈ ftLinkPlaqs (.space t z i),
        (∃ k : Fin 3, (match r with | .temp _ x _ => x | .space _ x _ => x) = unstep3 z k) ∨
        (match r with | .temp _ x _ => x | .space _ x _ => x) = z := fun r hr => by
      fin_cases i <;> simp only [ftLinkPlaqs, Finset.mem_insert, Finset.mem_singleton] at hr <;>
        (rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
         · exact Or.inr rfl
         · exact Or.inr rfl
         · exact Or.inr rfl
         · exact Or.inl ⟨_, rfl⟩
         · exact Or.inr rfl
         · exact Or.inl ⟨_, rfl⟩)
    exact hStep z p (hMem p hpL) q (hMem q hqL)

lemma polyakovPlaqs_dist_le {Nτ : ℕ} [NeZero Nτ] (x : SpatialSite) {p : FTPlaq Nτ}
    (hp : p ∈ polyakovPlaqs Nτ x) : ftPlaqBaseDist p ≤ linfDist3 x 0 + 1 := by
  rcases Finset.mem_biUnion.mp hp with ⟨t, _, hpt⟩
  have hUn : ∀ k : Fin 3, linfDist3 (unstep3 x k) 0 ≤ linfDist3 x 0 + 1 := fun k => by
    unfold linfDist3; refine Finset.sup_le fun j _ => ?_
    have hj : (x j - (0 : SpatialSite) j).natAbs ≤ Finset.univ.sup fun i : Fin 3 => (x i - (0 : SpatialSite) i).natAbs :=
      Finset.le_sup (f := fun i : Fin 3 => (x i - (0 : SpatialSite) i).natAbs) (Finset.mem_univ j)
    by_cases hjk : j = k
    · subst hjk; simp only [unstep3, Function.update_self, Pi.zero_apply, sub_zero] at hj ⊢; omega
    · simp only [unstep3, Function.update_of_ne hjk, Pi.zero_apply, sub_zero] at hj ⊢; omega
  simp only [ftLinkPlaqs, Finset.mem_insert, Finset.mem_singleton] at hpt
  rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact hUn 0
  · exact hUn 1
  · exact hUn 2

lemma sunPlaqHol_eq_of_eq_on_ftLinks {Nτ N : ℕ} (p : FTPlaq Nτ)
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

lemma freeBoxLinks_of_mem_boxPlaqs {Nτ L : ℕ} [NeZero Nτ] {p : FTPlaq Nτ}
    (hp : p ∈ boxPlaqs Nτ L) {e : FTLink Nτ} (he : e ∈ ftPlaqLinks p) : e ∈ freeBoxLinks Nτ L := by
  cases p with
  | temp t x i =>
    rcases mem_boxPlaqs_temp.mp hp with ⟨hx, hxi⟩
    simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_freeBoxLinks_time.mpr hx
    · exact mem_freeBoxLinks_space.mpr ⟨hx, hxi⟩
    · exact mem_freeBoxLinks_time.mpr hxi
    · exact mem_freeBoxLinks_space.mpr ⟨hx, hxi⟩
  | space t x pl =>
    rcases mem_boxPlaqs_space.mp hp with ⟨hx, hx1, hx2, hx12⟩
    simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_freeBoxLinks_space.mpr ⟨hx, hx1⟩
    · exact mem_freeBoxLinks_space.mpr ⟨hx1, hx12⟩
    · exact mem_freeBoxLinks_space.mpr ⟨hx2, by rw [step3_comm]; exact hx12⟩
    · exact mem_freeBoxLinks_space.mpr ⟨hx, hx2⟩

private lemma boxPlaqs_filter_eq {Nτ R_mid L : ℕ} [NeZero Nτ] (hL : R_mid + 1 ≤ L) :
    (boxPlaqs Nτ L).filter (fun p => ftPlaqBaseDist p ≤ R_mid) =
      (boxPlaqs Nτ (R_mid + 1)).filter (fun p => ftPlaqBaseDist p ≤ R_mid) := by
  ext p; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨_, hd⟩; exact ⟨mem_boxPlaqs_of_ftPlaqBaseDist_le hd, hd⟩
  · rintro ⟨hp, hd⟩; exact ⟨boxPlaqs_mono hL hp, hd⟩

/-! ### 1. Free-BC Cauchy Sequence, Infinite-Volume Limit & Exponential Decay -/

/-- Free-BC inner-ball truncation helper at any base-distance function `baseDist`. -/
lemma sunFreeExpect_sub_innerTrunc_le {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    (x y : SpatialSite) (baseDist : FTPlaq Nτ → ℕ)
    (hAdjDist : ∀ p q, q ∈ ftPlaqNbrs p → baseDist q ≤ baseDist p + 1)
    {R_src R_cut R_mid : ℕ}
    (hPFsub : polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y ⊆ boxPlaqs Nτ L)
    (hPFdist : ∀ p ∈ polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y, baseDist p ≤ R_src)
    (hRad : R_src + R_cut + 1 ≤ R_mid) :
    let pert : FTPlaq Nτ → SUNFreeConfig Nτ L N → ℝ :=
      fun p U => plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p)
    let I : Finset (FTPlaq Nτ) → ℂ := fun C₀ =>
      ∫ U : SUNFreeConfig Nτ L N,
        (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
          (∏ p ∈ C₀, (pert p U : ℂ)) ∂(μActiveLinks N (freeBoxLinks Nτ L))
    let z : Finset (FTPlaq Nτ) → ℂ := fun γ =>
      ((∫ U : SUNFreeConfig Nτ L N, (∏ p ∈ γ, pert p U) ∂(μActiveLinks N (freeBoxLinks Nτ L)) : ℝ) : ℂ)
    ‖sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)) -
      sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L) (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y)
        baseDist R_cut R_mid I z‖ ≤
      sunInnerErr (12 * Nτ) R_cut (R_mid - (R_src + R_cut)) := by
  intro pert I z
  let LF : Finset (FTLink Nτ) :=
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t x) ∪
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t y)
  let PF : Finset (FTPlaq Nτ) := polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y
  have hPFcard : PF.card ≤ 12 * Nτ :=
    (Finset.card_union_le _ _).trans (by linarith [card_polyakovPlaqs_le Nτ x, card_polyakovPlaqs_le Nτ y])
  have hBnd := sunExpect_sub_innerTrunc_le (freeBoxLinks Nτ L) (boxPlaqs Nτ L) PF hPFsub
    ftPlaqLinks ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm) card_ftPlaqNbrs_le_24
    (fun _ _ hne ⟨e, h1, h2⟩ => mem_ftPlaqNbrs_iff.mpr ⟨hne, e, h1, h2⟩)
    baseDist hAdjDist hPFdist hRad
    sunPlaqHol (fun p _ _ h => sunPlaqHol_eq_of_eq_on_ftLinks p h)
    extendSUNFree (fun _ _ e he hEq => by simp [extendSUNFree, he, hEq])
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
    (fun p _ e hep heLF => by
      have hpL : p ∈ ftLinkPlaqs e := (mem_ftLinkPlaqs_iff p e).mpr hep
      rcases Finset.mem_union.mp heLF with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩))
  exact (show sunFreeExpect Nτ L N βt βs _ = _ from rfl) ▸ hBnd.trans (sunInnerErr_mono_k hPFcard)

lemma freeBoxLinks_mono {Nτ L₁ L₂ : ℕ} [NeZero Nτ] (hL : L₁ ≤ L₂) :
    freeBoxLinks Nτ L₁ ⊆ freeBoxLinks Nτ L₂ := fun e he => by
  have hB : spatialBox L₁ ⊆ spatialBox L₂ := fun z hz =>
    mem_spatialBox_iff.mpr fun j => by have := mem_spatialBox_iff.mp hz j; omega
  cases e with
  | time t x => exact mem_freeBoxLinks_time.mpr (hB (mem_freeBoxLinks_time.mp he))
  | space t x i =>
    rcases mem_freeBoxLinks_space.mp he with ⟨h1, h2⟩
    exact mem_freeBoxLinks_space.mpr ⟨hB h1, hB h2⟩

/-- **Cauchy Convergence of Free-BC Polyakov Two-Point Correlators at Small `β`:**
for every `N ≥ 2, N_τ ≥ 1`, `0 ≤ β_t, β_s` with `max β_t β_s ≤ sunBetaConf`, and `x, y ∈ ℤ³`. -/
theorem cauchySeq_sunFreeExpect_polyakovTwoPt {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    (x y : SpatialSite) :
    CauchySeq fun L : ℕ =>
      sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨R_cut, hRcut⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_sunInnerErr_zero (12 * Nτ))).2 (ε / 2) (by linarith))
  have hErrSmall : sunInnerErr (12 * Nτ) R_cut (5 * R_cut + 2) < ε / 2 := hRcut R_cut le_rfl
  let R_src : ℕ := max (linfDist3 x 0) (linfDist3 y 0) + 1
  let R_mid : ℕ := R_src + 6 * R_cut + 2
  refine ⟨R_mid + 1, fun L₁ hL₁ L₂ hL₂ => ?_⟩
  have hPFdist : ∀ p ∈ polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y, ftPlaqBaseDist p ≤ R_src := fun p hp => by
    rcases Finset.mem_union.mp hp with hx | hy
    · exact (polyakovPlaqs_dist_le x hx).trans (by dsimp only [R_src]; omega)
    · exact (polyakovPlaqs_dist_le y hy).trans (by dsimp only [R_src]; omega)
  have hPFsub : ∀ {L : ℕ}, R_mid + 1 ≤ L → polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y ⊆ boxPlaqs Nτ L := fun {L} hL p hp =>
    boxPlaqs_mono (by omega : R_src + 1 ≤ L) (mem_boxPlaqs_of_ftPlaqBaseDist_le (hPFdist p hp))
  have hDiff : ∀ (L : ℕ) (_hL : R_mid + 1 ≤ L),
      ‖sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)) -
        sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L) (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ftPlaqBaseDist R_cut R_mid
          (fun C₀ => ∫ U : SUNFreeConfig Nτ L N,
            (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
              (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
            ∂(μActiveLinks N (freeBoxLinks Nτ L)))
          (fun γ => ((∫ U : SUNFreeConfig Nτ L N,
            (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
            ∂(μActiveLinks N (freeBoxLinks Nτ L)) : ℝ) : ℂ))‖ < ε / 2 := fun L hL => by
    have h1 := sunFreeExpect_sub_innerTrunc_le (L := L) (R_cut := R_cut) (R_mid := R_mid)
      hN hβt hβs hMax x y ftPlaqBaseDist
      (fun _ _ => ftPlaqBaseDist_adj_le) (hPFsub hL) hPFdist (by omega)
    have hSub : R_mid - (R_src + R_cut) = 5 * R_cut + 2 := by omega
    rw [hSub] at h1; exact lt_of_le_of_lt h1 hErrSmall
  -- Compare `sunInnerTrunc` at `L₁` and `L₂` via `φP = id`
  have hTruncEq :
      sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L₁) (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ftPlaqBaseDist R_cut R_mid
        (fun C₀ => ∫ U : SUNFreeConfig Nτ L₁ N,
          (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
            (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
          ∂(μActiveLinks N (freeBoxLinks Nτ L₁)))
        (fun γ => ((∫ U : SUNFreeConfig Nτ L₁ N,
          (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
          ∂(μActiveLinks N (freeBoxLinks Nτ L₁)) : ℝ) : ℂ)) =
      sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L₂) (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ftPlaqBaseDist R_cut R_mid
        (fun C₀ => ∫ U : SUNFreeConfig Nτ L₂ N,
          (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
            (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
          ∂(μActiveLinks N (freeBoxLinks Nτ L₂)))
        (fun γ => ((∫ U : SUNFreeConfig Nτ L₂ N,
          (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
          ∂(μActiveLinks N (freeBoxLinks Nτ L₂)) : ℝ) : ℂ)) := by
    have hPinEq : (boxPlaqs Nτ L₁).filter (fun p => ftPlaqBaseDist p ≤ R_mid) =
        (boxPlaqs Nτ L₂).filter (fun p => ftPlaqBaseDist p ≤ R_mid) :=
      (boxPlaqs_filter_eq (by omega)).trans (boxPlaqs_filter_eq (by omega)).symm
    have hEsub : ∀ {L : ℕ}, R_mid + 1 ≤ L → freeBoxLinks Nτ (R_mid + 1) ⊆ freeBoxLinks Nτ L := fun hL => freeBoxLinks_mono hL
    have hLFsub : ((Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t x) ∪
        (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t y)) ⊆ freeBoxLinks Nτ (R_mid + 1) := fun e he => by
      have hxB : x ∈ spatialBox (R_mid + 1) := mem_spatialBox_iff.mpr fun j => by
        have := Finset.le_sup (f := fun k : Fin 3 => (x k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
        change (x j - 0).natAbs ≤ linfDist3 x 0 at this; dsimp only [R_mid, R_src]; omega
      have hyB : y ∈ spatialBox (R_mid + 1) := mem_spatialBox_iff.mpr fun j => by
        have := Finset.le_sup (f := fun k : Fin 3 => (y k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
        change (y j - 0).natAbs ≤ linfDist3 y 0 at this; dsimp only [R_mid, R_src]; omega
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩; exact mem_freeBoxLinks_time.mpr hxB
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩; exact mem_freeBoxLinks_time.mpr hyB
    refine sunInnerTrunc_eq_of_local_iso id (fun _ _ _ _ h => h) (by simp [hPinEq])
      (fun p hp => Finset.mem_filter.mpr ⟨hPFsub hL₁ hp, (hPFdist p hp).trans (by dsimp only [R_mid]; omega)⟩)
      (by simp) (fun _ _ _ _ => Iff.rfl) ?_ ?_
    · intro C₀ hC₀; simp only [Finset.image_id]
      have hPlaqDep : ∀ {L : ℕ} (hL : R_mid + 1 ≤ L) (U V : SUNFreeConfig Nτ L N),
          (∀ e (he : e ∈ freeBoxLinks Nτ (R_mid + 1)), U ⟨e, hEsub hL he⟩ = V ⟨e, hEsub hL he⟩) →
          (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
            (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ)) =
          (sunPolyakovLoop N (extendSUNFree V) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree V) y)) *
            (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree V) p) : ℂ)) := by
        intro L hL U V hUV
        have hLoop : ∀ z, (∀ t : ZMod Nτ, FTLink.time t z ∈ freeBoxLinks Nτ (R_mid + 1)) →
            sunPolyakovLoop N (extendSUNFree U) z = sunPolyakovLoop N (extendSUNFree V) z := fun z hz => by
          unfold sunPolyakovLoop sunPolyakovHol
          refine congrArg (fun g : CompactSU N => ((1 : ℂ) / (N : ℂ)) * g.1.trace) (prodPath_congr fun k => by
            have he := hz (k.1 : ZMod Nτ)
            simp only [extendSUNFree, hEsub hL he, ↓reduceDIte]; exact hUV _ he)
        have hxEq := hLoop x (fun t => hLFsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
        have hyEq := hLoop y (fun t => hLFsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
        have hProdEq : (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ)) =
            ∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree V) p) : ℂ) :=
          Finset.prod_congr rfl fun p hp => by
            have hpIn : p ∈ boxPlaqs Nτ (R_mid + 1) :=
              mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hC₀ hp)).2
            exact congrArg (fun g : CompactSU N => (plaqPerturb N (ftPlaqBeta βt βs p) g : ℂ))
              (sunPlaqHol_eq_of_eq_on_ftLinks p fun e he => by
                have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
                simp only [extendSUNFree, hEsub hL heB, ↓reduceDIte]; exact hUV e heB)
        rw [hxEq, hyEq, hProdEq]
      refine (sunActiveLinks_integral_eq_of_inj (hEsub hL₁) id (fun _ _ _ _ h => h)
        (fun e he => hEsub hL₂ he) (hPlaqDep hL₁) (hPlaqDep hL₂) ?_).symm
      intro U V hUV
      have hLoop : ∀ z, (∀ t : ZMod Nτ, FTLink.time t z ∈ freeBoxLinks Nτ (R_mid + 1)) →
          sunPolyakovLoop N (extendSUNFree U) z = sunPolyakovLoop N (extendSUNFree V) z := fun z hz => by
        unfold sunPolyakovLoop sunPolyakovHol
        refine congrArg (fun g : CompactSU N => ((1 : ℂ) / (N : ℂ)) * g.1.trace) (prodPath_congr fun k => by
          have he := hz (k.1 : ZMod Nτ)
          simp only [extendSUNFree, hEsub hL₁ he, hEsub hL₂ he, ↓reduceDIte]; exact hUV _ he)
      have hxEq := hLoop x (fun t => hLFsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
      have hyEq := hLoop y (fun t => hLFsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
      have hProdEq : (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ)) =
          ∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree V) p) : ℂ) :=
        Finset.prod_congr rfl fun p hp => by
          have hpIn : p ∈ boxPlaqs Nτ (R_mid + 1) :=
            mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hC₀ hp)).2
          exact congrArg (fun g : CompactSU N => (plaqPerturb N (ftPlaqBeta βt βs p) g : ℂ))
            (sunPlaqHol_eq_of_eq_on_ftLinks p fun e he => by
              have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
              simp only [extendSUNFree, hEsub hL₁ heB, hEsub hL₂ heB, ↓reduceDIte]; exact hUV e heB)
      rw [hxEq, hyEq, hProdEq]
    · intro γ hγ; simp only [Finset.image_id]
      refine congrArg Complex.ofReal (sunActiveLinks_integral_eq_of_inj (hEsub hL₁) id (fun _ _ _ _ h => h)
        (fun e he => hEsub hL₂ he) ?_ ?_ ?_).symm
      · intro U V hUV; refine Finset.prod_congr rfl fun p hp => ?_
        have hpIn : p ∈ boxPlaqs Nτ (R_mid + 1) := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hγ hp)).2
        exact congrArg (plaqPerturb N (ftPlaqBeta βt βs p)) (sunPlaqHol_eq_of_eq_on_ftLinks p fun e he => by
          have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
          simp only [extendSUNFree, hEsub hL₁ heB, ↓reduceDIte]; exact hUV e heB)
      · intro U V hUV; refine Finset.prod_congr rfl fun p hp => ?_
        have hpIn : p ∈ boxPlaqs Nτ (R_mid + 1) := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hγ hp)).2
        exact congrArg (plaqPerturb N (ftPlaqBeta βt βs p)) (sunPlaqHol_eq_of_eq_on_ftLinks p fun e he => by
          have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
          simp only [extendSUNFree, hEsub hL₂ heB, ↓reduceDIte]; exact hUV e heB)
      · intro U V hUV; refine Finset.prod_congr rfl fun p hp => ?_
        have hpIn : p ∈ boxPlaqs Nτ (R_mid + 1) := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hγ hp)).2
        exact congrArg (plaqPerturb N (ftPlaqBeta βt βs p)) (sunPlaqHol_eq_of_eq_on_ftLinks p fun e he => by
          have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
          simp only [extendSUNFree, hEsub hL₁ heB, hEsub hL₂ heB, ↓reduceDIte]; exact hUV e heB)
  rw [dist_eq_norm]
  have h1 := hDiff L₁ hL₁; have h2 := hDiff L₂ hL₂
  rw [hTruncEq] at h1
  set mid : ℂ := sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L₂) (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y)
    ftPlaqBaseDist R_cut R_mid
    (fun C₀ => ∫ U : SUNFreeConfig Nτ L₂ N,
      (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
        (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
      ∂(μActiveLinks N (freeBoxLinks Nτ L₂)))
    (fun γ => ((∫ U : SUNFreeConfig Nτ L₂ N,
      (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
      ∂(μActiveLinks N (freeBoxLinks Nτ L₂)) : ℝ) : ℂ))
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (sunFreeExpect Nτ L₁ N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
    mid
    (sunFreeExpect Nτ L₂ N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
  rw [norm_sub_rev] at h2
  linarith

/-- Infinite-volume small-`β` Polyakov-loop two-point correlator `lim_{L → ∞} ⟨P(x) P(y)†⟩_{free, L}`. -/
def sunFreePolyakovTwoPtInf (Nτ N : ℕ) [NeZero Nτ] (βt βs : ℝ) (x y : SpatialSite) : ℂ :=
  limUnder atTop fun L : ℕ =>
    sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y))

/-- Convergence of free-BC Polyakov two-point correlators to `sunFreePolyakovTwoPtInf`. -/
theorem tendsto_sunFreeExpect_polyakovTwoPt {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    (x y : SpatialSite) :
    Tendsto (fun L : ℕ =>
      sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
      atTop (nhds (sunFreePolyakovTwoPtInf Nτ N βt βs x y)) := by
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_sunFreeExpect_polyakovTwoPt (Nτ := Nτ) hN hβt hβs hMax x y)
  unfold sunFreePolyakovTwoPtInf
  rwa [hc.limUnder_eq]

/-- Uniform exponential decay of the infinite-volume Polyakov-loop two-point correlator with
explicit `N_τ`-linear decay-rate lower bound `sunDecayRateLowerBound Nτ (max βt βs) > 0`. -/
theorem sunFreePolyakovTwoPtInf_exp_decay {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hPos : 0 < max βt βs) (hMax : max βt βs ≤ sunBetaConf)
    (x y : SpatialSite) :
    ‖sunFreePolyakovTwoPtInf Nτ N βt βs x y‖ ≤
      (2 : ℝ) ^ (24 * Nτ + 1) * Real.exp (-sunDecayRateLowerBound Nτ (max βt βs) * (l1Dist3 x y : ℝ)) := by
  have hT := (tendsto_sunFreeExpect_polyakovTwoPt (Nτ := Nτ) hN hβt hβs hMax x y).norm
  refine le_of_tendsto hT (eventually_atTop.mpr ⟨max (linfDist3 x 0) (linfDist3 y 0), fun L hL => ?_⟩)
  have hx : x ∈ spatialBox L := mem_spatialBox_iff.mpr fun j => by
    have := Finset.le_sup (f := fun k : Fin 3 => (x k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
    change (x j - 0).natAbs ≤ linfDist3 x 0 at this; omega
  have hy : y ∈ spatialBox L := mem_spatialBox_iff.mpr fun j => by
    have := Finset.le_sup (f := fun k : Fin 3 => (y k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
    change (y j - 0).natAbs ≤ linfDist3 y 0 at this; omega
  exact sunFreeExpect_polyakovTwoPt_smallBeta_exp_decay hN hβt hβs hPos hMax hx hy

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
