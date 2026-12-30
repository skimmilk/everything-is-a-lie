/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNThermo

/-!
# Exact `ℤ³`-Translation Invariance of the Small-`β` Infinite-Volume Polyakov Correlator

Proves `sunFreePolyakovTwoPtInf_shift`: for all `N ≥ 2`, `N_τ ≥ 1`, `0 ≤ β_t, β_s` with
`max β_t β_s ≤ sunBetaConf`, and `x, y, v ∈ ℤ³`,
`sunFreePolyakovTwoPtInf Nτ N βt βs (x + v) (y + v) = sunFreePolyakovTwoPtInf Nτ N βt βs x y`.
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

private def shiftSite3 (v x : SpatialSite) : SpatialSite := fun i => x i + v i
private def shiftFTLink (v : SpatialSite) {Nτ : ℕ} : FTLink Nτ → FTLink Nτ
  | .time t x => .time t (shiftSite3 v x)
  | .space t x i => .space t (shiftSite3 v x) i
private def shiftFTPlaq (v : SpatialSite) {Nτ : ℕ} : FTPlaq Nτ → FTPlaq Nτ
  | .temp t x i => .temp t (shiftSite3 v x) i
  | .space t x pl => .space t (shiftSite3 v x) pl

/-- **Exact `ℤ³`-Translation Invariance of `sunFreePolyakovTwoPtInf`:**
for every shift `v : SpatialSite`,
`sunFreePolyakovTwoPtInf Nτ N βt βs (fun i => x i + v i) (fun i => y i + v i) = sunFreePolyakovTwoPtInf Nτ N βt βs x y`. -/
theorem sunFreePolyakovTwoPtInf_shift {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    (x y v : SpatialSite) :
    sunFreePolyakovTwoPtInf Nτ N βt βs (fun i => x i + v i) (fun i => y i + v i) =
      sunFreePolyakovTwoPtInf Nτ N βt βs x y := by
  have hDiff0 : Tendsto (fun L : ℕ =>
      sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U (shiftSite3 v x) * starRingEnd ℂ (sunPolyakovLoop N U (shiftSite3 v y))) -
      sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R_cut, hRcut⟩ := eventually_atTop.mp
      ((tendsto_order.mp (tendsto_sunInnerErr_zero (12 * Nτ))).2 (ε / 2) (by linarith))
    have hErrSmall : sunInnerErr (12 * Nτ) R_cut (5 * R_cut + 2) < ε / 2 := hRcut R_cut le_rfl
    let R_src : ℕ := max (linfDist3 x 0) (linfDist3 y 0) + 1
    let R_mid : ℕ := R_src + 6 * R_cut + 2
    let baseV : FTPlaq Nτ → ℕ := fun p => linfDist3 (match p with | .temp _ z _ => z | .space _ z _ => z) v
    have hBaseShift : ∀ p : FTPlaq Nτ, baseV (shiftFTPlaq v p) = ftPlaqBaseDist p := fun p => by
      cases p <;> (unfold baseV ftPlaqBaseDist linfDist3 shiftFTPlaq shiftSite3; refine Finset.sup_congr rfl fun i _ => ?_; simp [ftPlaqBase])
    have hShiftStep : ∀ z i, shiftSite3 v (step3 z i) = step3 (shiftSite3 v z) i := fun z i => by
      funext j; by_cases h : j = i <;> simp [shiftSite3, step3, h]; ring
    have hShiftUnstep : ∀ z i, shiftSite3 v (unstep3 z i) = unstep3 (shiftSite3 v z) i := fun z i => by
      funext j; by_cases h : j = i <;> simp [shiftSite3, unstep3, h]; ring
    have hShiftPlaqLinks : ∀ p : FTPlaq Nτ, (ftPlaqLinks p).image (shiftFTLink v) = ftPlaqLinks (shiftFTPlaq v p) := fun p => by
      cases p <;> simp [ftPlaqLinks, shiftFTPlaq, shiftFTLink, hShiftStep]
    have hSiteInj : Function.Injective (shiftSite3 v) := fun a b hab => funext fun i => by
      have := congrFun hab i; dsimp only [shiftSite3] at this; omega
    have hShiftLinkInj : Function.Injective (shiftFTLink v (Nτ := Nτ)) := fun e₁ e₂ h => by
      cases e₁ <;> cases e₂ <;> simp [shiftFTLink] at h
      · rcases h with ⟨rfl, hz⟩; rw [hSiteInj hz]
      · rcases h with ⟨rfl, hz, rfl⟩; rw [hSiteInj hz]
    have hShiftPlaqInj : Function.Injective (shiftFTPlaq v (Nτ := Nτ)) := fun p₁ p₂ h => by
      cases p₁ <;> cases p₂ <;> simp [shiftFTPlaq] at h
      · rcases h with ⟨rfl, hz, rfl⟩; rw [hSiteInj hz]
      · rcases h with ⟨rfl, hz, rfl⟩; rw [hSiteInj hz]
    have hShiftNbr : ∀ p q : FTPlaq Nτ, shiftFTPlaq v q ∈ ftPlaqNbrs (shiftFTPlaq v p) ↔ q ∈ ftPlaqNbrs p := fun p q => by
      rw [mem_ftPlaqNbrs_iff, mem_ftPlaqNbrs_iff]
      constructor
      · rintro ⟨hne, e', hp', hq'⟩
        rw [← hShiftPlaqLinks] at hp' hq'
        rcases Finset.mem_image.mp hp' with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.mp hq' with ⟨e₂, he₂, hEq⟩
        have heq12 : e₂ = e₁ := hShiftLinkInj hEq
        subst heq12
        exact ⟨fun h => hne (by rw [h]), e₂, he₁, he₂⟩
      · rintro ⟨hne, e, hpe, hqe⟩
        exact ⟨fun h => hne (hShiftPlaqInj h), shiftFTLink v e,
          hShiftPlaqLinks p ▸ Finset.mem_image_of_mem _ hpe,
          hShiftPlaqLinks q ▸ Finset.mem_image_of_mem _ hqe⟩
    let negV : SpatialSite := fun i => -v i
    have hSiteInv : ∀ z : SpatialSite, shiftSite3 v (shiftSite3 negV z) = z := fun z =>
      funext fun i => by simp [shiftSite3, negV]
    have hPlaqInv : ∀ r : FTPlaq Nτ, shiftFTPlaq v (shiftFTPlaq negV r) = r := fun r => by
      cases r <;> simp [shiftFTPlaq, hSiteInv]
    have hBaseVAdj : ∀ p q : FTPlaq Nτ, q ∈ ftPlaqNbrs p → baseV q ≤ baseV p + 1 := fun p q hpq => by
      have h1 : shiftFTPlaq negV q ∈ ftPlaqNbrs (shiftFTPlaq negV p) :=
        (hShiftNbr _ _).mp (by rw [hPlaqInv, hPlaqInv]; exact hpq)
      have h2 := ftPlaqBaseDist_adj_le h1
      rwa [← hBaseShift, ← hBaseShift, hPlaqInv, hPlaqInv] at h2
    refine ⟨R_mid + linfDist3 v 0 + 1, fun L hL => ?_⟩
    have hBoxShift : ∀ p : FTPlaq Nτ, ftPlaqBaseDist p ≤ R_mid → shiftFTPlaq v p ∈ boxPlaqs Nτ L := fun p hp => by
      have htri : ∀ z : SpatialSite, linfDist3 (shiftSite3 v z) 0 ≤ linfDist3 z 0 + linfDist3 v 0 := fun z => by
        refine Finset.sup_le fun j _ => ?_
        have h1 : (z j - (0 : SpatialSite) j).natAbs ≤ linfDist3 z 0 :=
          Finset.le_sup (f := fun k : Fin 3 => (z k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
        have h2 : (v j - (0 : SpatialSite) j).natAbs ≤ linfDist3 v 0 :=
          Finset.le_sup (f := fun k : Fin 3 => (v k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
        simp only [shiftSite3, Pi.zero_apply, sub_zero] at h1 h2 ⊢; omega
      have hDist : ftPlaqBaseDist (shiftFTPlaq v p) ≤ R_mid + linfDist3 v 0 := by
        cases p <;> exact (htri _).trans (by dsimp only [ftPlaqBaseDist, ftPlaqBase] at hp ⊢; omega)
      exact boxPlaqs_mono hL (mem_boxPlaqs_of_ftPlaqBaseDist_le hDist)
    have hPFdist0 : ∀ p ∈ polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y, ftPlaqBaseDist p ≤ R_src := fun p hp => by
      rcases Finset.mem_union.mp hp with hx | hy
      · exact (polyakovPlaqs_dist_le x hx).trans (by dsimp only [R_src]; omega)
      · exact (polyakovPlaqs_dist_le y hy).trans (by dsimp only [R_src]; omega)
    have hPFimg : (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y).image (shiftFTPlaq v) =
        polyakovPlaqs Nτ (shiftSite3 v x) ∪ polyakovPlaqs Nτ (shiftSite3 v y) := by
      have hOne : ∀ z : SpatialSite, (polyakovPlaqs Nτ z).image (shiftFTPlaq v) = polyakovPlaqs Nτ (shiftSite3 v z) := fun z => by
        ext q; simp only [polyakovPlaqs, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
          ftLinkPlaqs, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, ⟨t, rfl | rfl | rfl | rfl | rfl | rfl⟩, rfl⟩ <;>
            exact ⟨t, by simp [shiftFTPlaq, hShiftUnstep]⟩
        · rintro ⟨t, rfl | rfl | rfl | rfl | rfl | rfl⟩
          · exact ⟨.temp t z 0, ⟨t, Or.inl rfl⟩, rfl⟩
          · exact ⟨.temp t z 1, ⟨t, Or.inr (Or.inl rfl)⟩, rfl⟩
          · exact ⟨.temp t z 2, ⟨t, Or.inr (Or.inr (Or.inl rfl))⟩, rfl⟩
          · exact ⟨.temp t (unstep3 z 0) 0, ⟨t, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, by simp [shiftFTPlaq, hShiftUnstep]⟩
          · exact ⟨.temp t (unstep3 z 1) 1, ⟨t, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩, by simp [shiftFTPlaq, hShiftUnstep]⟩
          · exact ⟨.temp t (unstep3 z 2) 2, ⟨t, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩, by simp [shiftFTPlaq, hShiftUnstep]⟩
      rw [Finset.image_union, hOne x, hOne y]
    have hPFdistV : ∀ p ∈ polyakovPlaqs Nτ (shiftSite3 v x) ∪ polyakovPlaqs Nτ (shiftSite3 v y), baseV p ≤ R_src := fun p hp => by
      rw [← hPFimg] at hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rw [hBaseShift]; exact hPFdist0 q hq
    have hPFsub0 : polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y ⊆ boxPlaqs Nτ L := fun p hp =>
      boxPlaqs_mono (by omega : R_src + 1 ≤ L) (mem_boxPlaqs_of_ftPlaqBaseDist_le (hPFdist0 p hp))
    have hPFsubV : polyakovPlaqs Nτ (shiftSite3 v x) ∪ polyakovPlaqs Nτ (shiftSite3 v y) ⊆ boxPlaqs Nτ L := fun p hp => by
      rw [← hPFimg] at hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      exact hBoxShift q ((hPFdist0 q hq).trans (by dsimp only [R_mid]; omega))
    have hE1 := sunFreeExpect_sub_innerTrunc_le (L := L) (R_cut := R_cut) (R_mid := R_mid)
      hN hβt hβs hMax x y ftPlaqBaseDist (fun _ _ => ftPlaqBaseDist_adj_le) hPFsub0 hPFdist0 (by omega)
    have hE2 := sunFreeExpect_sub_innerTrunc_le (L := L) (R_cut := R_cut) (R_mid := R_mid)
      hN hβt hβs hMax (shiftSite3 v x) (shiftSite3 v y) baseV hBaseVAdj hPFsubV hPFdistV (by omega)
    have hSub : R_mid - (R_src + R_cut) = 5 * R_cut + 2 := by omega
    rw [hSub] at hE1 hE2
    have hPinImg : ((boxPlaqs Nτ L).filter fun p => ftPlaqBaseDist p ≤ R_mid).image (shiftFTPlaq v) =
        (boxPlaqs Nτ L).filter fun p => baseV p ≤ R_mid := by
      ext q; simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hd⟩, rfl⟩; exact ⟨hBoxShift p hd, by rw [hBaseShift]; exact hd⟩
      · rintro ⟨_, hd⟩
        let p := shiftFTPlaq negV q
        have hpq : shiftFTPlaq v p = q := hPlaqInv q
        have hdp : ftPlaqBaseDist p ≤ R_mid := by rwa [← hBaseShift, hpq]
        exact ⟨p, ⟨boxPlaqs_mono (by omega : R_mid + 1 ≤ L) (mem_boxPlaqs_of_ftPlaqBaseDist_le hdp), hdp⟩, hpq⟩
    have hLinkMap : ∀ e ∈ freeBoxLinks Nτ (R_mid + 1), shiftFTLink v e ∈ freeBoxLinks Nτ L := fun e he => by
      have hSite : ∀ z ∈ spatialBox (R_mid + 1), shiftSite3 v z ∈ spatialBox L := fun z hz =>
        mem_spatialBox_iff.mpr fun j => by
          have h1 := mem_spatialBox_iff.mp hz j
          have h2 : (v j - (0 : SpatialSite) j).natAbs ≤ linfDist3 v 0 :=
            Finset.le_sup (f := fun k : Fin 3 => (v k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
          simp only [shiftSite3, Pi.zero_apply, sub_zero] at h2 ⊢; omega
      cases e with
      | time t z => exact mem_freeBoxLinks_time.mpr (hSite z (mem_freeBoxLinks_time.mp he))
      | space t z i =>
        rcases mem_freeBoxLinks_space.mp he with ⟨hz, hzi⟩
        exact mem_freeBoxLinks_space.mpr ⟨hSite z hz, by rw [← hShiftStep]; exact hSite _ hzi⟩
    have hEsub : freeBoxLinks Nτ (R_mid + 1) ⊆ freeBoxLinks Nτ L := freeBoxLinks_mono (by omega)
    have hLFsub : ((Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t x) ∪
        (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t y)) ⊆ freeBoxLinks Nτ (R_mid + 1) := fun e he => by
      have hB : ∀ z, linfDist3 z 0 ≤ R_mid + 1 → z ∈ spatialBox (R_mid + 1) := fun z hz =>
        mem_spatialBox_iff.mpr fun j => by
          have := Finset.le_sup (f := fun k : Fin 3 => (z k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
          change (z j - 0).natAbs ≤ linfDist3 z 0 at this; omega
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        exact mem_freeBoxLinks_time.mpr (hB x (by dsimp only [R_mid, R_src]; omega))
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        exact mem_freeBoxLinks_time.mpr (hB y (by dsimp only [R_mid, R_src]; omega))
    have hTruncEq :
        sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L) (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y)
          ftPlaqBaseDist R_cut R_mid
          (fun C₀ => ∫ U : SUNFreeConfig Nτ L N,
            (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
              (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
            ∂(μActiveLinks N (freeBoxLinks Nτ L)))
          (fun γ => ((∫ U : SUNFreeConfig Nτ L N,
            (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
            ∂(μActiveLinks N (freeBoxLinks Nτ L)) : ℝ) : ℂ)) =
        sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L)
          (polyakovPlaqs Nτ (shiftSite3 v x) ∪ polyakovPlaqs Nτ (shiftSite3 v y))
          baseV R_cut R_mid
          (fun C₀ => ∫ U : SUNFreeConfig Nτ L N,
            (sunPolyakovLoop N (extendSUNFree U) (shiftSite3 v x) *
              starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) (shiftSite3 v y))) *
              (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
            ∂(μActiveLinks N (freeBoxLinks Nτ L)))
          (fun γ => ((∫ U : SUNFreeConfig Nτ L N,
            (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
            ∂(μActiveLinks N (freeBoxLinks Nτ L)) : ℝ) : ℂ)) :=
      sunInnerTrunc_eq_of_local_iso (shiftFTPlaq v)
      (fun _ _ _ _ h => hShiftPlaqInj h) hPinImg
      (fun p hp => Finset.mem_filter.mpr ⟨hPFsub0 hp, (hPFdist0 p hp).trans (by dsimp only [R_mid]; omega)⟩)
      hPFimg (fun p _ q _ => hShiftNbr p q)
      (fun C₀ hC₀ => (sunActiveLinks_integral_eq_of_inj hEsub (shiftFTLink v)
        (fun _ _ _ _ h => hShiftLinkInj h) hLinkMap
        (fun U V hUV => by
          have hL : ∀ z, (∀ t : ZMod Nτ, FTLink.time t z ∈ freeBoxLinks Nτ (R_mid + 1)) →
              sunPolyakovLoop N (extendSUNFree U) z = sunPolyakovLoop N (extendSUNFree V) z := fun z hz => by
            unfold sunPolyakovLoop sunPolyakovHol
            refine congrArg (fun g : CompactSU N => ((1 : ℂ) / (N : ℂ)) * g.1.trace) (prodPath_congr fun k => by
              have he := hz (k.1 : ZMod Nτ); simp only [extendSUNFree, hEsub he, ↓reduceDIte]; exact hUV _ he)
          have hxEq := hL x (fun t => hLFsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
          have hyEq := hL y (fun t => hLFsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
          have hProdEq : (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ)) =
              ∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree V) p) : ℂ) :=
            Finset.prod_congr rfl fun p hp => by
              have hpIn := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hC₀ hp)).2
              exact congrArg (fun g : CompactSU N => (plaqPerturb N (ftPlaqBeta βt βs p) g : ℂ))
                (sunPlaqHol_eq_of_eq_on_ftLinks p fun e he => by
                  have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
                  simp only [extendSUNFree, hEsub heB, ↓reduceDIte]; exact hUV e heB)
          rw [hxEq, hyEq, hProdEq])
        (fun U V hUV => by
          have hL : ∀ z, (∀ t : ZMod Nτ, FTLink.time t z ∈ freeBoxLinks Nτ (R_mid + 1)) →
              sunPolyakovLoop N (extendSUNFree U) (shiftSite3 v z) = sunPolyakovLoop N (extendSUNFree V) (shiftSite3 v z) := fun z hz => by
            unfold sunPolyakovLoop sunPolyakovHol
            refine congrArg (fun g : CompactSU N => ((1 : ℂ) / (N : ℂ)) * g.1.trace) (prodPath_congr fun k => by
              have he := hz (k.1 : ZMod Nτ)
              have heV : FTLink.time (k.1 : ZMod Nτ) (shiftSite3 v z) = shiftFTLink v (FTLink.time (k.1 : ZMod Nτ) z) := rfl
              rw [heV]; simp only [extendSUNFree, hLinkMap _ he, ↓reduceDIte]; exact hUV _ he)
          have hxEq := hL x (fun t => hLFsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
          have hyEq := hL y (fun t => hLFsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
          have hProdEq : (∏ q ∈ C₀.image (shiftFTPlaq v),
                (plaqPerturb N (ftPlaqBeta βt βs q) (sunPlaqHol (extendSUNFree U) q) : ℂ)) =
              ∏ q ∈ C₀.image (shiftFTPlaq v),
                (plaqPerturb N (ftPlaqBeta βt βs q) (sunPlaqHol (extendSUNFree V) q) : ℂ) :=
            Finset.prod_congr rfl fun q hq => by
              rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
              have hpIn := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hC₀ hp)).2
              exact congrArg (fun g : CompactSU N => (plaqPerturb N (ftPlaqBeta βt βs (shiftFTPlaq v p)) g : ℂ))
                (sunPlaqHol_eq_of_eq_on_ftLinks (shiftFTPlaq v p) fun e' he' => by
                  rw [← hShiftPlaqLinks] at he'; rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
                  have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
                  simp only [extendSUNFree, hLinkMap _ heB, ↓reduceDIte]; exact hUV e heB)
          rw [hxEq, hyEq, hProdEq])
        (fun U V hUV => by
          have hL : ∀ z, (∀ t : ZMod Nτ, FTLink.time t z ∈ freeBoxLinks Nτ (R_mid + 1)) →
              sunPolyakovLoop N (extendSUNFree U) z = sunPolyakovLoop N (extendSUNFree V) (shiftSite3 v z) := fun z hz => by
            unfold sunPolyakovLoop sunPolyakovHol
            refine congrArg (fun g : CompactSU N => ((1 : ℂ) / (N : ℂ)) * g.1.trace) (prodPath_congr fun k => by
              have he := hz (k.1 : ZMod Nτ)
              have heV : FTLink.time (k.1 : ZMod Nτ) (shiftSite3 v z) = shiftFTLink v (FTLink.time (k.1 : ZMod Nτ) z) := rfl
              rw [heV]; simp only [extendSUNFree, hEsub he, hLinkMap _ he, ↓reduceDIte]; exact hUV _ he)
          have hxEq := hL x (fun t => hLFsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
          have hyEq := hL y (fun t => hLFsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
          have hProdEq : (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ)) =
              ∏ q ∈ C₀.image (shiftFTPlaq v),
                (plaqPerturb N (ftPlaqBeta βt βs q) (sunPlaqHol (extendSUNFree V) q) : ℂ) := by
            rw [Finset.prod_image (fun a _ b _ h => hShiftPlaqInj h)]
            refine Finset.prod_congr rfl fun p hp => ?_
            have hpIn := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hC₀ hp)).2
            have hBetaEq : ftPlaqBeta βt βs (shiftFTPlaq v p) = ftPlaqBeta βt βs p := by cases p <;> rfl
            rw [hBetaEq]
            refine congrArg (fun g : CompactSU N => (plaqPerturb N (ftPlaqBeta βt βs p) g : ℂ)) ?_
            have hLinkEq : ∀ e ∈ ftPlaqLinks p, extendSUNFree U e = extendSUNFree V (shiftFTLink v e) := fun e he => by
              have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
              simp only [extendSUNFree, hEsub heB, hLinkMap _ heB, ↓reduceDIte]; exact hUV e heB
            cases p with
            | temp t z i =>
              simp only [sunPlaqHol, shiftFTPlaq, ← hShiftStep]
              rw [hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks]),
                hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks])]; rfl
            | space t z pl =>
              simp only [sunPlaqHol, shiftFTPlaq, ← hShiftStep]
              rw [hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks]),
                hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks])]; rfl
          rw [hxEq, hyEq, hProdEq])).symm)
      (fun γ hγ => congrArg Complex.ofReal <| (sunActiveLinks_integral_eq_of_inj hEsub (shiftFTLink v)
        (fun _ _ _ _ h => hShiftLinkInj h) hLinkMap
        (fun U V hUV => Finset.prod_congr rfl fun p hp => by
          have hpIn := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hγ hp)).2
          exact congrArg (plaqPerturb N (ftPlaqBeta βt βs p)) (sunPlaqHol_eq_of_eq_on_ftLinks p fun e he => by
            have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
            simp only [extendSUNFree, hEsub heB, ↓reduceDIte]; exact hUV e heB))
        (fun U V hUV => Finset.prod_congr rfl fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
          have hpIn := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hγ hp)).2
          exact congrArg (plaqPerturb N (ftPlaqBeta βt βs (shiftFTPlaq v p)))
            (sunPlaqHol_eq_of_eq_on_ftLinks (shiftFTPlaq v p) fun e' he' => by
              rw [← hShiftPlaqLinks] at he'; rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
              have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
              simp only [extendSUNFree, hLinkMap _ heB, ↓reduceDIte]; exact hUV e heB))
        (fun U V hUV => by
          rw [Finset.prod_image (fun a _ b _ h => hShiftPlaqInj h)]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpIn := mem_boxPlaqs_of_ftPlaqBaseDist_le (Finset.mem_filter.mp (hγ hp)).2
          have hBetaEq : ftPlaqBeta βt βs (shiftFTPlaq v p) = ftPlaqBeta βt βs p := by cases p <;> rfl
          rw [hBetaEq]
          refine congrArg (plaqPerturb N (ftPlaqBeta βt βs p)) ?_
          have hLinkEq : ∀ e ∈ ftPlaqLinks p, extendSUNFree U e = extendSUNFree V (shiftFTLink v e) := fun e he => by
            have heB := freeBoxLinks_of_mem_boxPlaqs hpIn he
            simp only [extendSUNFree, hEsub heB, hLinkMap _ heB, ↓reduceDIte]; exact hUV e heB
          cases p with
          | temp t z i =>
            simp only [sunPlaqHol, shiftFTPlaq, ← hShiftStep]
            rw [hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks]),
              hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks])]; rfl
          | space t z pl =>
            simp only [sunPlaqHol, shiftFTPlaq, ← hShiftStep]
            rw [hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks]),
              hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks])]; rfl)).symm)
    rw [dist_zero_right]
    dsimp only at hE1 hE2
    rw [← hTruncEq] at hE2
    set mid : ℂ := sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L) (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y)
      ftPlaqBaseDist R_cut R_mid
      (fun C₀ => ∫ U : SUNFreeConfig Nτ L N,
        (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
          (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
        ∂(μActiveLinks N (freeBoxLinks Nτ L)))
      (fun γ => ((∫ U : SUNFreeConfig Nτ L N,
        (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
        ∂(μActiveLinks N (freeBoxLinks Nτ L)) : ℝ) : ℂ))
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U (shiftSite3 v x) * starRingEnd ℂ (sunPolyakovLoop N U (shiftSite3 v y))))
      mid
      (sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
    rw [norm_sub_rev] at hE1
    linarith
  have hLimSub := (tendsto_sunFreeExpect_polyakovTwoPt (Nτ := Nτ) hN hβt hβs hMax (shiftSite3 v x) (shiftSite3 v y)).sub
    (tendsto_sunFreeExpect_polyakovTwoPt (Nτ := Nτ) hN hβt hβs hMax x y)
  exact sub_eq_zero.mp (tendsto_nhds_unique hLimSub hDiff0)

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
