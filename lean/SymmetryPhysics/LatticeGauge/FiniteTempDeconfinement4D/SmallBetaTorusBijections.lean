/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaTorusEmbed

/-!
# Exact Free-to-Periodic Bijections on Inner Balls

Establishes the cardinality bounds `card_boxPlaqs_le` / `card_torusPlaq_le` and the two exact
bijections induced by `mapSurf (projPlaqTorus L)` between free-BC boxes `B_L` and the periodic
torus `(ZMod L)³`:
1. `polymerRatio_inner_free_eq_per`: exact equality of the inner-ball truncated polymer ratios
   `Z(ΛmidP \ TKp) / Z(ΛmidP) = Z(ΛmidF \ TKf) / Z(ΛmidF)`.
2. `openClusters_bulk_bijection`: exact bijection between small open source clusters
   (`κ₀.card < Mcut`) on `B_L` and on `(ZMod L)³`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

lemma card_boxPlaqs_le (Nτ L : ℕ) [NeZero Nτ] :
    (boxPlaqs Nτ L).card ≤ 6 * Nτ * (2 * L + 1) ^ 3 := by
  classical
  have hSub : boxPlaqs Nτ L ⊆
      (((Finset.univ : Finset (ZMod Nτ)) ×ˢ (spatialBox L ×ˢ (Finset.univ : Finset (Fin 3)))).image
        (fun a => FTPlaq.temp a.1 a.2.1 a.2.2)) ∪
      (((Finset.univ : Finset (ZMod Nτ)) ×ˢ (spatialBox L ×ˢ (Finset.univ : Finset SpatialPlane))).image
        (fun a => FTPlaq.space a.1 a.2.1 a.2.2)) := by
    intro p hp
    cases p with
    | temp t x i =>
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(t, x, i), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨(mem_boxPlaqs_temp.mp hp).1, Finset.mem_univ _⟩⟩, rfl⟩)
    | space t x pl =>
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(t, x, pl), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨(mem_boxPlaqs_space.mp hp).1, Finset.mem_univ _⟩⟩, rfl⟩)
  have hCardBox : (spatialBox L).card = (2 * L + 1) ^ 3 := by
    unfold spatialBox; rw [Fintype.card_piFinset]
    have hIcc : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by rw [Int.card_Icc]; omega
    simp [hIcc]
  have hPlaneCard : (Finset.univ : Finset SpatialPlane).card = 3 := by decide
  calc (boxPlaqs Nτ L).card
      ≤ _ := Finset.card_le_card hSub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ ((Finset.univ : Finset (ZMod Nτ)) ×ˢ (spatialBox L ×ˢ (Finset.univ : Finset (Fin 3)))).card +
        ((Finset.univ : Finset (ZMod Nτ)) ×ˢ (spatialBox L ×ˢ (Finset.univ : Finset SpatialPlane))).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 6 * Nτ * (2 * L + 1) ^ 3 := by
        simp only [Finset.card_product, Finset.card_univ, ZMod.card, hCardBox, Fintype.card_fin, hPlaneCard]
        ring

lemma card_torusPlaq_le (Nτ L : ℕ) [NeZero Nτ] [NeZero L] :
    (Finset.univ : Finset (TorusPlaq Nτ L)).card ≤ 6 * Nτ * (2 * L + 1) ^ 3 := by
  classical
  have hSub : (Finset.univ : Finset (TorusPlaq Nτ L)) ⊆
      (((Finset.univ : Finset (ZMod Nτ)) ×ˢ ((Finset.univ : Finset (TorusSite L)) ×ˢ (Finset.univ : Finset (Fin 3)))).image
        (fun a => TorusPlaq.temp a.1 a.2.1 a.2.2)) ∪
      (((Finset.univ : Finset (ZMod Nτ)) ×ˢ ((Finset.univ : Finset (TorusSite L)) ×ˢ (Finset.univ : Finset SpatialPlane))).image
        (fun a => TorusPlaq.space a.1 a.2.1 a.2.2)) := by
    intro p _
    cases p with
    | temp t x i => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t, x, i), Finset.mem_univ _, rfl⟩)
    | space t x pl => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t, x, pl), Finset.mem_univ _, rfl⟩)
  have hSiteCard : (Finset.univ : Finset (TorusSite L)).card = L ^ 3 := by simp [TorusSite, ZMod.card]
  have hPlaneCard : (Finset.univ : Finset SpatialPlane).card = 3 := by decide
  calc (Finset.univ : Finset (TorusPlaq Nτ L)).card
      ≤ _ := Finset.card_le_card hSub
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ _ + _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 6 * Nτ * L ^ 3 := by
        simp only [Finset.card_product, Finset.card_univ, ZMod.card, hSiteCard, Fintype.card_fin, hPlaneCard]
        ring
    _ ≤ 6 * Nτ * (2 * L + 1) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)

private lemma conn_projPlaqTorus_iff {Nτ L R : ℕ} [NeZero Nτ] (hLR : 2 * R < L)
    {S : Finset (FTPlaq Nτ)} (hSR : S ⊆ boxPlaqs Nτ R) {p q : FTPlaq Nτ} (hp : p ∈ S) (hq : q ∈ S) :
    Relation.ReflTransGen (adjIn torusPlaqNbrs (S.image (projPlaqTorus L)))
      (projPlaqTorus L p) (projPlaqTorus L q) ↔
    Relation.ReflTransGen (adjIn ftPlaqNbrs S) p q := by
  have hInjR := projPlaqTorus_injOn_boxPlaqs (Nτ := Nτ) (L := L) (R := R) hLR
  constructor
  · intro hPath
    have hLift : ∀ a b, Relation.ReflTransGen (adjIn torusPlaqNbrs (S.image (projPlaqTorus L))) a b →
        ∀ p₀ ∈ S, projPlaqTorus L p₀ = a → ∃ q₀ ∈ S, projPlaqTorus L q₀ = b ∧
          Relation.ReflTransGen (adjIn ftPlaqNbrs S) p₀ q₀ := by
      intro a b hP
      induction hP with
      | refl => intro p₀ hp₀ hEq; exact ⟨p₀, hp₀, hEq, .refl⟩
      | tail _ hbc ih =>
        intro p₀ hp₀ hEq
        rcases ih p₀ hp₀ hEq with ⟨r, hrS, rfl, hPR⟩
        rcases Finset.mem_image.mp hbc.2.1 with ⟨r', hr'S, rfl⟩
        have hAdj : r' ∈ ftPlaqNbrs r := (projPlaqTorus_nbrs_iff (hSR hrS) (hSR hr'S) hLR).mp hbc.2.2
        exact ⟨r', hr'S, rfl, hPR.tail ⟨hrS, hr'S, hAdj⟩⟩
    rcases hLift _ _ hPath p hp rfl with ⟨q₀, hq₀S, hq₀Eq, hPR⟩
    exact (hInjR (hSR hq₀S) (hSR hq) hq₀Eq) ▸ hPR
  · intro hPath
    induction hPath with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      exact (ih hbc.1).tail ⟨Finset.mem_image_of_mem _ hbc.1, Finset.mem_image_of_mem _ hbc.2.1,
        (projPlaqTorus_nbrs_iff (hSR hbc.1) (hSR hbc.2.1) hLR).mpr hbc.2.2⟩

private lemma mapSurf_proj_lift {Nτ L N : ℕ} [NeZero L] (γ' : SurfPoly (TorusPlaq Nτ L) N) :
    mapSurf (projPlaqTorus L) (mapSurf (liftPlaq L) γ') = γ' := by
  ext ⟨q, a⟩; simp only [mapSurf, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨_, b, ⟨q', b', hq', h1⟩, h2⟩
    simp only [Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨h1a, rfl⟩; rcases h2 with ⟨h2a, rfl⟩
    have hqEq : q' = q := by rw [← h1a] at h2a; simpa [projPlaqTorus_liftPlaq] using h2a
    exact hqEq ▸ hq'
  · intro hqa
    exact ⟨liftPlaq L q, a, ⟨q, a, hqa, rfl⟩, by simp [projPlaqTorus_liftPlaq]⟩

private lemma mem_spatialBox_of_linf_le {x : SpatialSite} {R : ℕ} (h : linfDist3 x 0 ≤ R) :
    x ∈ spatialBox R := mem_spatialBox_iff.mpr fun j => by
  have := Finset.le_sup (f := fun k : Fin 3 => (x k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
  have hle : (x j).natAbs ≤ R := by simpa [linfDist3] using this.trans h
  omega

private lemma mapSurf_inj_of_valid {Nτ L R N : ℕ} [NeZero Nτ] (hLR : 2 * R < L)
    {γ₁ γ₂ : SurfPoly (FTPlaq Nτ) N} (hV1 : IsValidSurf (boxPlaqs Nτ R) γ₁)
    (hV2 : IsValidSurf (boxPlaqs Nτ R) γ₂)
    (hEq : mapSurf (projPlaqTorus L) γ₁ = mapSurf (projPlaqTorus L) γ₂) : γ₁ = γ₂ := by
  have hInjR := projPlaqTorus_injOn_boxPlaqs (Nτ := Nτ) (L := L) (R := R) hLR
  ext ⟨p, a⟩; constructor <;> intro hpa
  · have hM : (projPlaqTorus L p, a) ∈ mapSurf (projPlaqTorus L) γ₂ :=
      hEq ▸ Finset.mem_image_of_mem (fun pa : FTPlaq Nτ × ZMod N => (projPlaqTorus L pa.1, pa.2)) hpa
    rcases Finset.mem_image.mp hM with ⟨⟨q, b⟩, hqb, hEq2⟩
    simp only [Prod.mk.injEq] at hEq2
    rcases hEq2 with ⟨h1, rfl⟩
    have hpq : q = p := hInjR (hV2.1 (q, b) hqb).1 (hV1.1 (p, b) hpa).1 h1
    subst hpq; exact hqb
  · have hM : (projPlaqTorus L p, a) ∈ mapSurf (projPlaqTorus L) γ₁ :=
      hEq.symm ▸ Finset.mem_image_of_mem (fun pa : FTPlaq Nτ × ZMod N => (projPlaqTorus L pa.1, pa.2)) hpa
    rcases Finset.mem_image.mp hM with ⟨⟨q, b⟩, hqb, hEq2⟩
    simp only [Prod.mk.injEq] at hEq2
    rcases hEq2 with ⟨h1, rfl⟩
    have hpq : q = p := hInjR (hV1.1 (q, b) hqb).1 (hV2.1 (p, b) hpa).1 h1
    subst hpq; exact hqb

private lemma ftPlaqBaseDist_le_of_mem_boxPlaqs {Nτ R : ℕ} [NeZero Nτ] {p : FTPlaq Nτ}
    (hp : p ∈ boxPlaqs Nτ R) : ftPlaqBaseDist p ≤ R := by
  cases p with
  | temp t w i =>
    unfold ftPlaqBaseDist ftPlaqBase linfDist3
    exact Finset.sup_le fun j _ => by have := mem_spatialBox_iff.mp (mem_boxPlaqs_temp.mp hp).1 j; simp; omega
  | space t w pl =>
    unfold ftPlaqBaseDist ftPlaqBase linfDist3
    exact Finset.sup_le fun j _ => by have := mem_spatialBox_iff.mp (mem_boxPlaqs_space.mp hp).1 j; simp; omega

/-- Exact polymer-ratio equality between the free-BC inner ball `ΛmidF` and periodic-BC inner
ball `ΛmidP` for `radMid + 1 ≤ L` and `2 * (radMid + 1) < L`. -/
lemma polymerRatio_inner_free_eq_per {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (β : ℝ) {x y : SpatialSite} {radOpen radMid K : ℕ}
    (hRadXY : linfDist3 x 0 ≤ radOpen ∧ linfDist3 y 0 ≤ radOpen)
    (hOpenMid : radOpen + K ≤ radMid) (hMidL : radMid + 1 ≤ L) (hTwoMid : 2 * (radMid + 1) < L)
    {κ₀ : SurfPoly (FTPlaq Nτ) N} (hV0 : IsValidSurf (boxPlaqs Nτ (radOpen + 1)) κ₀) :
    let PJf := (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ∩ boxPlaqs Nτ L
    let PJp := torusPolyakovPlaqs Nτ L (projSiteTorus L x) ∪ torusPolyakovPlaqs Nτ L (projSiteTorus L y)
    let Λf := closedPolys ftPlaqNbrs (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff N
    let Λp := closedPolys torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ L))
      (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff N
    let ΛfK := Λf.filter (fun γ => γ.card ≤ K)
    let ΛpK := Λp.filter (fun γ => γ.card ≤ K)
    let ΛmidF := ΛfK.filter (fun γ => (surfSupp γ).sup ftPlaqBaseDist ≤ radMid)
    let ΛmidP := ΛpK.filter (fun γ => (surfSupp γ).sup torusPlaqBaseDist ≤ radMid)
    let TKf := exclPolys ftPlaqNbrs ΛfK PJf κ₀
    let TKp := exclPolys torusPlaqNbrs ΛpK PJp (mapSurf (projPlaqTorus L) κ₀)
    polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (ΛmidP \ TKp) /
      polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) ΛmidP =
    polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) (ΛmidF \ TKf) /
      polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) ΛmidF := by
  classical
  intro PJf PJp Λf Λp ΛfK ΛpK ΛmidF ΛmidP TKf TKp
  set R := radMid + 1
  have hRL : R ≤ L := hMidL
  have hLR : 2 * R < L := hTwoMid
  have hInjR := projPlaqTorus_injOn_boxPlaqs (Nτ := Nτ) (L := L) (R := R) hLR
  have hxR : x ∈ spatialBox R := mem_spatialBox_of_linf_le (by omega)
  have hyR : y ∈ spatialBox R := mem_spatialBox_of_linf_le (by omega)
  have hPJf_eq : PJf = polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y :=
    Finset.inter_eq_left.mpr (Finset.union_subset
      ((polyakovPlaqs_subset_boxPlaqs (mem_spatialBox_of_linf_le hRadXY.1)).trans (boxPlaqs_mono (by omega)))
      ((polyakovPlaqs_subset_boxPlaqs (mem_spatialBox_of_linf_le hRadXY.2)).trans (boxPlaqs_mono (by omega))))
  have hPJ_img : PJf.image (projPlaqTorus L) = PJp := by
    rw [hPJf_eq, Finset.image_union, projPlaqTorus_polyakovPlaqs, projPlaqTorus_polyakovPlaqs]
  have hPJf_subR : PJf ⊆ boxPlaqs Nτ R := by
    rw [hPJf_eq]; exact Finset.union_subset
      ((polyakovPlaqs_subset_boxPlaqs (mem_spatialBox_of_linf_le hRadXY.1)).trans (boxPlaqs_mono (by omega)))
      ((polyakovPlaqs_subset_boxPlaqs (mem_spatialBox_of_linf_le hRadXY.2)).trans (boxPlaqs_mono (by omega)))
  have hV0R : IsValidSurf (boxPlaqs Nτ R) κ₀ :=
    ⟨fun z hz => ⟨boxPlaqs_mono (by omega) (hV0.1 z hz).1, (hV0.1 z hz).2⟩, hV0.2⟩
  have hMidValidR : ∀ γ ∈ ΛmidF, IsValidSurf (boxPlaqs Nτ R) γ := fun γ hγ => by
    have h1 := (Finset.mem_filter.mp hγ).1
    have hSup := (Finset.mem_filter.mp hγ).2
    have hV := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2.1
    refine ⟨fun z hz => ⟨mem_boxPlaqs_of_ftPlaqBaseDist_le ?_, (hV.1 z hz).2⟩, hV.2⟩
    exact (Finset.le_sup (f := ftPlaqBaseDist) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)).trans hSup
  have hMapInj : Set.InjOn (mapSurf (projPlaqTorus (Nτ := Nτ) L)) (ΛmidF : Set (SurfPoly (FTPlaq Nτ) N)) :=
    fun γ₁ h1 γ₂ h2 hEq => mapSurf_inj_of_valid hLR (hMidValidR γ₁ h1) (hMidValidR γ₂ h2) hEq
  have hMapMid : ΛmidF.image (mapSurf (projPlaqTorus L)) = ΛmidP := by
    ext γ'; simp only [Finset.mem_image]
    constructor
    · rintro ⟨γ, hγF, rfl⟩
      have hVR := hMidValidR γ hγF
      have hSupR : (surfSupp γ).sup ftPlaqBaseDist ≤ radMid := (Finset.mem_filter.mp hγF).2
      have hγK := (Finset.mem_filter.mp hγF).1
      have hCardK := (Finset.mem_filter.mp hγK).2
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hγK).1 with ⟨_, hNe, _, hConn, hGauss⟩
      have hSuppSubR : surfSupp γ ⊆ boxPlaqs Nτ R := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hVR.1 z hz).1
      have hV' : IsValidSurf (Finset.univ : Finset (TorusPlaq Nτ L)) (mapSurf (projPlaqTorus L) γ) :=
        ⟨fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact ⟨Finset.mem_univ _, (hVR.1 w hw).2⟩,
         fun a ha b hb hEq => by
           rcases Finset.mem_image.mp ha with ⟨w₁, hw₁, rfl⟩
           rcases Finset.mem_image.mp hb with ⟨w₂, hw₂, rfl⟩
           exact hVR.2 w₁ hw₁ w₂ hw₂ (hInjR (hVR.1 w₁ hw₁).1 (hVR.1 w₂ hw₂).1 hEq)⟩
      have hU' : mapSurf (projPlaqTorus L) γ ∈
          ((Finset.univ : Finset (TorusPlaq Nτ L)) ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset :=
        Finset.mem_powerset.mpr fun z hz => Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(hV'.1 z hz).2, Finset.mem_univ _⟩⟩
      have hGauss' : ∀ e ∈ (Finset.univ : Finset (TorusLink Nτ L)),
          ∑ z ∈ mapSurf (projPlaqTorus L) γ, (torusPlaqCoeff z.1 e : ZMod N) * z.2 = 0 := by
        simpa using (gauss_law_mapSurf_iff hRL hLR hxR hyR (0 : ZMod N) hVR).mpr (by simpa using hGauss)
      have hConn' : ∀ p ∈ surfSupp (mapSurf (projPlaqTorus L) γ),
          ∀ q ∈ surfSupp (mapSurf (projPlaqTorus L) γ),
          Relation.ReflTransGen (adjIn torusPlaqNbrs (surfSupp (mapSurf (projPlaqTorus L) γ))) p q := by
        rw [surfSupp_mapSurf]; intro p hp q hq
        rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨q₀, hq₀, rfl⟩
        exact (conn_projPlaqTorus_iff hLR hSuppSubR hp₀ hq₀).mpr (hConn p₀ hp₀ q₀ hq₀)
      have hCardEq := (mapSurf_card_and_activity β (projPlaqTorus L) hInjR hVR).1
      have hSup' : (surfSupp (mapSurf (projPlaqTorus L) γ)).sup torusPlaqBaseDist ≤ radMid := by
        rw [surfSupp_mapSurf]; refine Finset.sup_le fun q hq => ?_
        rcases Finset.mem_image.mp hq with ⟨p₀, hp₀, rfl⟩
        rw [torusPlaqBaseDist_projPlaqTorus (hSuppSubR hp₀) hLR]
        exact (Finset.le_sup (f := ftPlaqBaseDist) hp₀).trans hSupR
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by
        simp only [Λp, closedPolys, Finset.mem_filter]; exact ⟨hU', hNe.image _, hV', hConn', hGauss'⟩,
        hCardEq.le.trans hCardK⟩, hSup'⟩
    · intro hγ'P
      have hγ'K := (Finset.mem_filter.mp hγ'P).1
      have hSup' := (Finset.mem_filter.mp hγ'P).2
      have hCardK := (Finset.mem_filter.mp hγ'K).2
      have hγ'Λ := (Finset.mem_filter.mp hγ'K).1
      simp only [Λp, closedPolys, Finset.mem_filter] at hγ'Λ
      rcases hγ'Λ with ⟨_, hNe', hV', hConn', hGauss'⟩
      let γ : SurfPoly (FTPlaq Nτ) N := mapSurf (liftPlaq L) γ'
      have hMapBack : mapSurf (projPlaqTorus L) γ = γ' := mapSurf_proj_lift γ'
      have hVR : IsValidSurf (boxPlaqs Nτ R) γ := by
        refine ⟨fun z hz => ?_, fun a ha b hb hEq => ?_⟩
        · rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
          have hwD : torusPlaqBaseDist w.1 ≤ radMid :=
            (Finset.le_sup (f := torusPlaqBaseDist) (Finset.mem_image.mpr ⟨w, hw, rfl⟩)).trans hSup'
          exact ⟨liftPlaq_mem_boxPlaqs hwD, (hV'.1 w hw).2⟩
        · rcases Finset.mem_image.mp ha with ⟨w₁, hw₁, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨w₂, hw₂, rfl⟩
          have hP : w₁.1 = w₂.1 := by have := congrArg (projPlaqTorus L) hEq; simpa [projPlaqTorus_liftPlaq] using this
          exact hV'.2 w₁ hw₁ w₂ hw₂ hP
      have hSuppSubR : surfSupp γ ⊆ boxPlaqs Nτ R := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hVR.1 z hz).1
      have hVL : IsValidSurf (boxPlaqs Nτ L) γ :=
        ⟨fun z hz => ⟨boxPlaqs_mono hRL (hVR.1 z hz).1, (hVR.1 z hz).2⟩, hVR.2⟩
      have hUL : γ ∈ (boxPlaqs Nτ L ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset :=
        Finset.mem_powerset.mpr fun z hz => Finset.mem_product.mpr
          ⟨(hVL.1 z hz).1, Finset.mem_erase.mpr ⟨(hVL.1 z hz).2, Finset.mem_univ _⟩⟩
      have hGaussL : ∀ e ∈ freeBoxLinks Nτ L, ∑ z ∈ γ, (plaqCoeff z.1 e : ZMod N) * z.2 = 0 := by
        simpa using (gauss_law_mapSurf_iff hRL hLR hxR hyR (0 : ZMod N) hVR).mp (by rw [hMapBack]; simpa using hGauss')
      have hConnL : ∀ p ∈ surfSupp γ, ∀ q ∈ surfSupp γ,
          Relation.ReflTransGen (adjIn ftPlaqNbrs (surfSupp γ)) p q := fun p hp q hq =>
        (conn_projPlaqTorus_iff hLR hSuppSubR hp hq).mp (by
          have hp' : projPlaqTorus L p ∈ surfSupp γ' := by
            rw [← hMapBack, surfSupp_mapSurf]; exact Finset.mem_image_of_mem _ hp
          have hq' : projPlaqTorus L q ∈ surfSupp γ' := by
            rw [← hMapBack, surfSupp_mapSurf]; exact Finset.mem_image_of_mem _ hq
          rw [← surfSupp_mapSurf, hMapBack]
          exact hConn' _ hp' _ hq')
      have hCardEq := (mapSurf_card_and_activity β (projPlaqTorus L) hInjR hVR).1
      rw [hMapBack] at hCardEq
      have hSupF : (surfSupp γ).sup ftPlaqBaseDist ≤ radMid := Finset.sup_le fun p hp => by
        rw [← torusPlaqBaseDist_projPlaqTorus (hSuppSubR hp) hLR]
        have hMem' : projPlaqTorus L p ∈ surfSupp γ' := by
          rw [← hMapBack, surfSupp_mapSurf]; exact Finset.mem_image_of_mem _ hp
        exact (Finset.le_sup (f := torusPlaqBaseDist) hMem').trans hSup'
      exact ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hUL, hNe'.image _, hVL, hConnL, hGaussL⟩, by omega⟩, hSupF⟩, hMapBack⟩
  have hIncMatch : ∀ γ₁ ∈ ΛmidF, ∀ γ₂ ∈ ΛmidF,
      surfIncompat torusPlaqNbrs (mapSurf (projPlaqTorus L) γ₁) (mapSurf (projPlaqTorus L) γ₂) ↔
      surfIncompat ftPlaqNbrs γ₁ γ₂ := by
    intro γ₁ h1 γ₂ h2
    have hV1 := hMidValidR γ₁ h1; have hV2 := hMidValidR γ₂ h2
    have hS1 : surfSupp γ₁ ⊆ boxPlaqs Nτ R := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hV1.1 z hz).1
    have hS2 : surfSupp γ₂ ⊆ boxPlaqs Nτ R := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hV2.1 z hz).1
    unfold surfIncompat; rw [surfSupp_mapSurf, surfSupp_mapSurf]
    constructor
    · rintro (hEq | ⟨p', hp', q', hq', hEqOrAdj⟩)
      · exact Or.inl (hMapInj h1 h2 hEq)
      · rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
        refine Or.inr ⟨p, hp, q, hq, ?_⟩
        rcases hEqOrAdj with hEq | hAdj
        · exact Or.inl (hInjR (hS1 hp) (hS2 hq) hEq)
        · exact Or.inr ((projPlaqTorus_nbrs_iff (hS1 hp) (hS2 hq) hLR).mp hAdj)
    · rintro (rfl | ⟨p, hp, q, hq, hEq | hAdj⟩)
      · exact Or.inl rfl
      · subst hEq
        exact Or.inr ⟨projPlaqTorus L p, Finset.mem_image_of_mem _ hp,
          projPlaqTorus L p, Finset.mem_image_of_mem _ hq, Or.inl rfl⟩
      · exact Or.inr ⟨projPlaqTorus L p, Finset.mem_image_of_mem _ hp,
          projPlaqTorus L q, Finset.mem_image_of_mem _ hq,
          Or.inr ((projPlaqTorus_nbrs_iff (hS1 hp) (hS2 hq) hLR).mpr hAdj)⟩
  have hMapSdiff : (ΛmidF \ TKf).image (mapSurf (projPlaqTorus L)) = ΛmidP \ TKp := by
    have hExclMatch : ∀ γ ∈ ΛmidF, mapSurf (projPlaqTorus L) γ ∈ TKp ↔ γ ∈ TKf := by
      intro γ hγ
      have hVR := hMidValidR γ hγ
      have hSγ : surfSupp γ ⊆ boxPlaqs Nτ R := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hVR.1 z hz).1
      have hS0 : surfSupp κ₀ ⊆ boxPlaqs Nτ R := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hV0R.1 z hz).1
      have hMemP : mapSurf (projPlaqTorus L) γ ∈ ΛpK :=
        (Finset.mem_filter.mp (hMapMid ▸ Finset.mem_image_of_mem _ hγ)).1
      have hMemF : γ ∈ ΛfK := (Finset.mem_filter.mp hγ).1
      simp only [TKp, TKf, exclPolys, Finset.mem_filter, hMemP, hMemF, true_and,
        surfSupp_mapSurf, ← hPJ_img]
      constructor
      · rintro (⟨q', hq', hqPJ'⟩ | ⟨p', hp', q', hq', hEqOrAdj⟩)
        · rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
          rcases Finset.mem_image.mp hqPJ' with ⟨r, hrPJ, hrEq⟩
          exact Or.inl ⟨q, hq, (hInjR (hPJf_subR hrPJ) (hSγ hq) hrEq) ▸ hrPJ⟩
        · rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
          refine Or.inr ⟨p, hp, q, hq, ?_⟩
          rcases hEqOrAdj with hEq | hAdj
          · exact Or.inl (hInjR (hS0 hp) (hSγ hq) hEq)
          · exact Or.inr ((projPlaqTorus_nbrs_iff (hS0 hp) (hSγ hq) hLR).mp hAdj)
      · rintro (⟨q, hq, hqPJ⟩ | ⟨p, hp, q, hq, hEq | hAdj⟩)
        · exact Or.inl ⟨projPlaqTorus L q, Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hqPJ⟩
        · subst hEq
          exact Or.inr ⟨projPlaqTorus L p, Finset.mem_image_of_mem _ hp,
            projPlaqTorus L p, Finset.mem_image_of_mem _ hq, Or.inl rfl⟩
        · exact Or.inr ⟨projPlaqTorus L p, Finset.mem_image_of_mem _ hp,
            projPlaqTorus L q, Finset.mem_image_of_mem _ hq,
            Or.inr ((projPlaqTorus_nbrs_iff (hS0 hp) (hSγ hq) hLR).mpr hAdj)⟩
    ext γ'; simp only [Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨γ, ⟨hγF, hNot⟩, rfl⟩
      exact ⟨hMapMid ▸ Finset.mem_image_of_mem _ hγF, (hExclMatch γ hγF).not.mpr hNot⟩
    · rintro ⟨hγ'P, hNot'⟩
      rcases Finset.mem_image.mp (hMapMid.symm ▸ hγ'P) with ⟨γ, hγF, rfl⟩
      exact ⟨γ, ⟨hγF, (hExclMatch γ hγF).not.mp hNot'⟩, rfl⟩
  rw [← hMapSdiff, ← hMapMid]
  congr 1
  · exact polymerZ_image_eq (mapSurf (projPlaqTorus L)) (hMapInj.mono Finset.sdiff_subset)
      (fun γ₁ h1 γ₂ h2 => hIncMatch γ₁ (Finset.sdiff_subset h1) γ₂ (Finset.sdiff_subset h2))
      (fun γ hγ => (mapSurf_card_and_activity β (projPlaqTorus L) hInjR
        (hMidValidR γ (Finset.sdiff_subset hγ))).2)
  · exact polymerZ_image_eq (mapSurf (projPlaqTorus L)) hMapInj hIncMatch
      (fun γ hγ => (mapSurf_card_and_activity β (projPlaqTorus L) hInjR (hMidValidR γ hγ)).2)

/-- Bijection of small open source clusters (`κ₀.card < Mcut`) between free-BC `B_L` and
periodic-BC `(ZMod L)³`. -/
lemma openClusters_bulk_bijection {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    {x y : SpatialSite} {Mcut : ℕ}
    (hRadL : max (linfDist3 x 0) (linfDist3 y 0) + Mcut + 3 ≤ L)
    (hTwoRad : 2 * (max (linfDist3 x 0) (linfDist3 y 0) + Mcut + 3) < L) :
    let PJf := (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ∩ boxPlaqs Nτ L
    let PJp := torusPolyakovPlaqs Nτ L (projSiteTorus L x) ∪ torusPolyakovPlaqs Nτ L (projSiteTorus L y)
    let Of := openClusters ftPlaqNbrs (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff PJf N
      (fun e => ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N))
    let Op := openClusters torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ L))
      (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff PJp N
      (fun e => ((torusPolyakovCoeff (projSiteTorus L x) e -
        torusPolyakovCoeff (projSiteTorus L y) e : ℤ) : ZMod N))
    (Of.filter (fun κ₀ => κ₀.card < Mcut)).image (mapSurf (projPlaqTorus L)) =
      Op.filter (fun κ₀ => κ₀.card < Mcut) ∧
    Set.InjOn (mapSurf (projPlaqTorus (Nτ := Nτ) L))
      ((Of.filter (fun κ₀ => κ₀.card < Mcut)) : Set (SurfPoly (FTPlaq Nτ) N)) ∧
    (∀ κ₀ ∈ Of.filter (fun κ₀ => κ₀.card < Mcut),
      (∀ p ∈ surfSupp κ₀, ftPlaqBaseDist p ≤ max (linfDist3 x 0) (linfDist3 y 0) + 1 + Mcut) ∧
      IsValidSurf (boxPlaqs Nτ (max (linfDist3 x 0) (linfDist3 y 0) + 1 + Mcut + 1)) κ₀) := by
  classical
  intro PJf PJp Of Op
  set radBase := max (linfDist3 x 0) (linfDist3 y 0) + 1
  set radOpen := radBase + Mcut
  set R := radOpen + 1
  have hRL : R ≤ L := by omega
  have hLR : 2 * R < L := by omega
  have hInjR := projPlaqTorus_injOn_boxPlaqs (Nτ := Nτ) (L := L) (R := R) hLR
  have hxB : x ∈ spatialBox (max (linfDist3 x 0) (linfDist3 y 0)) := mem_spatialBox_of_linf_le (le_max_left _ _)
  have hyB : y ∈ spatialBox (max (linfDist3 x 0) (linfDist3 y 0)) := mem_spatialBox_of_linf_le (le_max_right _ _)
  have hxR : x ∈ spatialBox R := spatialBox_mono (by omega) hxB
  have hyR : y ∈ spatialBox R := spatialBox_mono (by omega) hyB
  have hPJf_eq : PJf = polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y :=
    Finset.inter_eq_left.mpr (Finset.union_subset
      ((polyakovPlaqs_subset_boxPlaqs hxB).trans (boxPlaqs_mono (by omega)))
      ((polyakovPlaqs_subset_boxPlaqs hyB).trans (boxPlaqs_mono (by omega))))
  have hPJ_img : PJf.image (projPlaqTorus L) = PJp := by
    rw [hPJf_eq, Finset.image_union, projPlaqTorus_polyakovPlaqs, projPlaqTorus_polyakovPlaqs]
  have hPJf_subBase : PJf ⊆ boxPlaqs Nτ radBase := by
    rw [hPJf_eq]; exact Finset.union_subset (polyakovPlaqs_subset_boxPlaqs hxB) (polyakovPlaqs_subset_boxPlaqs hyB)
  have hPJf_rad : ∀ p ∈ PJf, ftPlaqBaseDist p ≤ radBase := fun p hp =>
    ftPlaqBaseDist_le_of_mem_boxPlaqs (hPJf_subBase hp)
  have hPJp_rad : ∀ q ∈ PJp, torusPlaqBaseDist q ≤ radBase := fun q hq => by
    rw [← hPJ_img] at hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [torusPlaqBaseDist_projPlaqTorus (boxPlaqs_mono (by omega) (hPJf_subBase hp)) hLR]
    exact hPJf_rad p hp
  have hBoundOf : ∀ κ₀ ∈ Of.filter (fun κ₀ => κ₀.card < Mcut),
      (∀ p ∈ surfSupp κ₀, ftPlaqBaseDist p ≤ radOpen) ∧ IsValidSurf (boxPlaqs Nτ R) κ₀ := by
    intro κ₀ hκ₀
    rcases Finset.mem_filter.mp hκ₀ with ⟨hO, hLt⟩
    simp only [Of, openClusters, Finset.mem_filter] at hO
    rcases hO with ⟨_, hV, hReach, _⟩
    have hD : ∀ p ∈ surfSupp κ₀, ftPlaqBaseDist p ≤ radOpen := fun p hp => by
      rcases hReach p hp with ⟨r, hr, hrPJ, hP⟩
      have h1 := dist_le_of_reflTransGen_adj (fun _ _ h => ftPlaqBaseDist_adj_le h) hr hP
      have h2 := hPJf_rad r hrPJ
      rw [card_surfSupp_eq hV] at h1; omega
    refine ⟨hD, fun z hz => ⟨mem_boxPlaqs_of_ftPlaqBaseDist_le
      (hD z.1 (Finset.mem_image.mpr ⟨z, hz, rfl⟩)), (hV.1 z hz).2⟩, hV.2⟩
  have hInjOpen : Set.InjOn (mapSurf (projPlaqTorus (Nτ := Nτ) L))
      ((Of.filter (fun κ₀ => κ₀.card < Mcut)) : Set (SurfPoly (FTPlaq Nτ) N)) :=
    fun κ₁ h1 κ₂ h2 hEq => mapSurf_inj_of_valid hLR (hBoundOf κ₁ h1).2 (hBoundOf κ₂ h2).2 hEq
  refine ⟨?_, hInjOpen, hBoundOf⟩
  ext κ'; simp only [Finset.mem_image]
  constructor
  · rintro ⟨κ₀, hκ₀, rfl⟩
    have hVR := (hBoundOf κ₀ hκ₀).2
    have hLt := (Finset.mem_filter.mp hκ₀).2
    have hO := (Finset.mem_filter.mp hκ₀).1
    simp only [Of, openClusters, Finset.mem_filter] at hO
    rcases hO with ⟨_, _, hReach, hGauss⟩
    have hSuppSubR : surfSupp κ₀ ⊆ boxPlaqs Nτ R := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hVR.1 z hz).1
    have hV' : IsValidSurf (Finset.univ : Finset (TorusPlaq Nτ L)) (mapSurf (projPlaqTorus L) κ₀) :=
      ⟨fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact ⟨Finset.mem_univ _, (hVR.1 w hw).2⟩,
       fun a ha b hb hEq => by
         rcases Finset.mem_image.mp ha with ⟨w₁, hw₁, rfl⟩
         rcases Finset.mem_image.mp hb with ⟨w₂, hw₂, rfl⟩
         exact hVR.2 w₁ hw₁ w₂ hw₂ (hInjR (hVR.1 w₁ hw₁).1 (hVR.1 w₂ hw₂).1 hEq)⟩
    have hU' : mapSurf (projPlaqTorus L) κ₀ ∈
        ((Finset.univ : Finset (TorusPlaq Nτ L)) ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset :=
      Finset.mem_powerset.mpr fun z hz => Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨(hV'.1 z hz).2, Finset.mem_univ _⟩⟩
    have hReach' : ∀ p ∈ surfSupp (mapSurf (projPlaqTorus L) κ₀),
        ∃ r ∈ surfSupp (mapSurf (projPlaqTorus L) κ₀), r ∈ PJp ∧
          Relation.ReflTransGen (adjIn torusPlaqNbrs (surfSupp (mapSurf (projPlaqTorus L) κ₀))) r p := by
      rw [surfSupp_mapSurf]; intro p hp
      rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, rfl⟩
      rcases hReach p₀ hp₀ with ⟨r₀, hr₀, hr₀PJ, hP⟩
      exact ⟨projPlaqTorus L r₀, Finset.mem_image_of_mem _ hr₀, hPJ_img ▸ Finset.mem_image_of_mem _ hr₀PJ,
        (conn_projPlaqTorus_iff hLR hSuppSubR hr₀ hp₀).mpr hP⟩
    have hGauss' := (gauss_law_mapSurf_iff hRL hLR hxR hyR (1 : ZMod N) hVR).mpr (by simpa using hGauss)
    simp only [one_mul] at hGauss'
    have hCardEq := (mapSurf_card_and_activity (0 : ℝ) (projPlaqTorus L) hInjR hVR).1
    refine Finset.mem_filter.mpr ⟨?_, hCardEq.symm ▸ hLt⟩
    simp only [Op, openClusters, Finset.mem_filter]
    exact ⟨hU', hV', hReach', hGauss'⟩
  · intro hκ'
    rcases Finset.mem_filter.mp hκ' with ⟨hOp, hLt⟩
    simp only [Op, openClusters, Finset.mem_filter] at hOp
    rcases hOp with ⟨_, hV', hReach', hGauss'⟩
    have hD' : ∀ p ∈ surfSupp κ', torusPlaqBaseDist p ≤ radOpen := fun p hp => by
      rcases hReach' p hp with ⟨r, hr, hrPJ, hP⟩
      have h1 := dist_le_of_reflTransGen_adj (fun _ _ h => torusPlaqBaseDist_adj_le h) hr hP
      have h2 := hPJp_rad r hrPJ
      rw [card_surfSupp_eq hV'] at h1; omega
    let κ₀ : SurfPoly (FTPlaq Nτ) N := mapSurf (liftPlaq L) κ'
    have hMapBack : mapSurf (projPlaqTorus L) κ₀ = κ' := mapSurf_proj_lift κ'
    have hVR : IsValidSurf (boxPlaqs Nτ R) κ₀ := by
      refine ⟨fun z hz => ?_, fun a ha b hb hEq => ?_⟩
      · rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        exact ⟨liftPlaq_mem_boxPlaqs (hD' w.1 (Finset.mem_image.mpr ⟨w, hw, rfl⟩)), (hV'.1 w hw).2⟩
      · rcases Finset.mem_image.mp ha with ⟨w₁, hw₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨w₂, hw₂, rfl⟩
        have hP : w₁.1 = w₂.1 := by have := congrArg (projPlaqTorus L) hEq; simpa [projPlaqTorus_liftPlaq] using this
        exact hV'.2 w₁ hw₁ w₂ hw₂ hP
    have hSuppSubR : surfSupp κ₀ ⊆ boxPlaqs Nτ R := fun p hp => by
      rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩; exact (hVR.1 z hz).1
    have hVL : IsValidSurf (boxPlaqs Nτ L) κ₀ :=
      ⟨fun z hz => ⟨boxPlaqs_mono hRL (hVR.1 z hz).1, (hVR.1 z hz).2⟩, hVR.2⟩
    have hUL : κ₀ ∈ (boxPlaqs Nτ L ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset :=
      Finset.mem_powerset.mpr fun z hz => Finset.mem_product.mpr
        ⟨(hVL.1 z hz).1, Finset.mem_erase.mpr ⟨(hVL.1 z hz).2, Finset.mem_univ _⟩⟩
    have hGaussL := (gauss_law_mapSurf_iff hRL hLR hxR hyR (1 : ZMod N) hVR).mp (by rw [hMapBack]; simpa using hGauss')
    simp only [one_mul] at hGaussL
    have hReachL : ∀ p ∈ surfSupp κ₀, ∃ r ∈ surfSupp κ₀, r ∈ PJf ∧
        Relation.ReflTransGen (adjIn ftPlaqNbrs (surfSupp κ₀)) r p := by
      intro p hp
      have hp' : projPlaqTorus L p ∈ surfSupp κ' := by
        rw [← hMapBack, surfSupp_mapSurf]; exact Finset.mem_image_of_mem _ hp
      rcases hReach' _ hp' with ⟨r', hr', hr'PJ, hP'⟩
      have hr'Im : r' ∈ (surfSupp κ₀).image (projPlaqTorus L) := by
        rw [← surfSupp_mapSurf, hMapBack]; exact hr'
      rcases Finset.mem_image.mp hr'Im with ⟨r, hr, rfl⟩
      rcases Finset.mem_image.mp (hPJ_img.symm ▸ hr'PJ) with ⟨r₀, hr₀PJ, hr₀Eq⟩
      have hrr₀ : r₀ = r := hInjR (boxPlaqs_mono (by omega) (hPJf_subBase hr₀PJ)) (hSuppSubR hr) hr₀Eq
      exact ⟨r, hr, hrr₀ ▸ hr₀PJ,
        (conn_projPlaqTorus_iff hLR hSuppSubR hr hp).mp (by rw [← surfSupp_mapSurf, hMapBack]; exact hP')⟩
    have hCardEq := (mapSurf_card_and_activity (0 : ℝ) (projPlaqTorus L) hInjR hVR).1
    rw [hMapBack] at hCardEq
    refine ⟨κ₀, Finset.mem_filter.mpr ⟨?_, hCardEq ▸ hLt⟩, hMapBack⟩
    simp only [Of, openClusters, Finset.mem_filter]
    exact ⟨hUL, hVL, hReachL, hGaussL⟩

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
