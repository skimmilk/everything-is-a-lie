/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.TemporalGaugeEffective3D

/-!
# Bridge from 4D Finite-Temp `ℤ_N` LGT to 3D Effective `ℤ_N` Spin Models

Combines the Ginibre `β_s = 0` spatial-plaquette dropping bounds (`ZNGinibreMonotonicity.lean`)
with the exact temporal-gauge reduction (`TemporalGaugeEffective3D.lean`) for all three spatial
boundary conditions (`N_τ ≥ 1`, `N ≥ 2`, `β ≥ 0`):
1. `freeExpect_polyakovTwoPt_re_ge_spinFree3D`:
   `spinFreeExpect3D Nτ N (2L + 1) β (cos(σ_x - σ_y)) ≤ Re ⟨P(x) P(y)†⟩_{B_L, free}`.
2. `coldExpect_polyakovLoop_re_ge_spinCold3D`:
   `spinColdExpect3D Nτ N (2L + 1) β (cos(σ_x)) ≤ Re ⟨P(x)⟩_{B_L, ω_0}`.
3. `perExpect_polyakovTwoPt_re_ge_spinFree3D`:
   `spinFreeExpect3D Nτ N L β (cos(σ_x - σ_y)) ≤ Re ⟨P(x) P(y)†⟩_{per, L}`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real

noncomputable section

private lemma spatialBoxEquivBox3_step {L : ℕ} (s : Box3Site (2 * L + 1)) (i : Fin 3)
    (hi : (s i).val + 1 < 2 * L + 1) :
    step3 ((spatialBoxEquivBox3 L).symm s).1 i =
      ((spatialBoxEquivBox3 L).symm (Function.update s i ⟨(s i).val + 1, hi⟩)).1 := by
  funext j; by_cases h : j = i
  · subst h; simp [step3, spatialBoxEquivBox3]; ring
  · simp [step3, spatialBoxEquivBox3, h]

private lemma spatialBoxEquivBox3_boundary_iff {L : ℕ} (s : Box3Site (2 * L + 1)) :
    isBox3Boundary (2 * L + 1) s ↔ ((spatialBoxEquivBox3 L).symm s).1 ∉ spatialBoxInt L := by
  rw [mem_spatialBoxInt_iff]
  simp only [not_forall, not_and_or, not_lt, isBox3Boundary, spatialBoxEquivBox3,
    Equiv.coe_fn_symm_mk]
  constructor
  · rintro ⟨i, h0 | hM⟩
    · refine ⟨i, Or.inl ?_⟩; omega
    · refine ⟨i, Or.inr ?_⟩; omega
  · rintro ⟨i, hlo | hhi⟩
    · refine ⟨i, Or.inl ?_⟩; have := (s i).isLt; omega
    · refine ⟨i, Or.inr ?_⟩; have := (s i).isLt; omega

private def isTempPlaq {Nτ : ℕ} : FTPlaq Nτ → Bool
  | .temp _ _ _ => true
  | .space _ _ _ => false

/-- Helper: `anisoWeight (boxPlaqs Nτ L) β 0` equals the product over temporal plaquettes only. -/
private lemma anisoWeight_spatialZero_eq {Nτ L N : ℕ} [NeZero Nτ] (β : ℝ)
    (A : FTLink Nτ → ZMod N) :
    anisoWeight (boxPlaqs Nτ L) β 0 A =
      ∏ e : Box3Edge (2 * L + 1), ∏ t : ZMod Nτ,
        znPlaqWeight N β (plaqField A (.temp t ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2)) := by
  unfold anisoWeight
  rw [← Finset.prod_filter_mul_prod_filter_not (boxPlaqs Nτ L) (fun p => isTempPlaq p = true)]
  rw [Finset.prod_eq_one (s := (boxPlaqs Nτ L).filter (fun p => ¬ (isTempPlaq p = true))) (fun p hp => by
    cases p with
    | temp _ _ _ => simp [isTempPlaq] at hp
    | space _ _ _ => simp [znPlaqWeight]), mul_one, ← Finset.prod_product']
  symm
  refine Finset.prod_bij (fun p _ => FTPlaq.temp p.2 ((spatialBoxEquivBox3 L).symm p.1.src).1 p.1.1.2)
    (fun p _ => by
      refine Finset.mem_filter.mpr ⟨mem_boxPlaqs_temp.mpr ⟨((spatialBoxEquivBox3 L).symm p.1.src).2, ?_⟩, rfl⟩
      dsimp only [Box3Edge.src]
      rw [spatialBoxEquivBox3_step p.1.1.1 p.1.1.2 p.1.2]
      exact ((spatialBoxEquivBox3 L).symm _).2)
    (fun p₁ _ p₂ _ h => by
      simp only [FTPlaq.temp.injEq] at h
      rcases h with ⟨ht, hx, hi⟩
      have hs : p₁.1.1.1 = p₂.1.1.1 :=
        (spatialBoxEquivBox3 L).symm.injective (Subtype.ext hx)
      exact Prod.ext (Subtype.ext (Prod.ext hs hi)) ht)
    (fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqB, hT⟩
      cases q with
      | space _ _ _ => simp [isTempPlaq] at hT
      | temp t x i =>
        rcases mem_boxPlaqs_temp.mp hqB with ⟨hx, hxi⟩
        let s := spatialBoxEquivBox3 L ⟨x, hx⟩
        have hLt : (s i).val + 1 < 2 * L + 1 := by
          have h1 := mem_spatialBox_iff.mp hx i
          have h2 := mem_spatialBox_iff.mp hxi i
          simp only [step3, Function.update_self] at h2
          simp only [s, spatialBoxEquivBox3, Equiv.coe_fn_mk]; omega
        refine ⟨(⟨(s, i), hLt⟩, t), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
        have hBack : ((spatialBoxEquivBox3 L).symm s).1 = x :=
          congrArg Subtype.val ((spatialBoxEquivBox3 L).symm_apply_apply ⟨x, hx⟩)
        simp [Box3Edge.src, hBack])
    (fun _ _ => rfl)

/-- **Free-BC 4D-to-3D Bridge:** `spinFreeExpect3D (cos(σ_x - σ_y)) ≤ Re ⟨P(x) P(y)†⟩_{B_L, free}`. -/
theorem freeExpect_polyakovTwoPt_re_ge_spinFree3D {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) {x y : SpatialSite} (hx : x ∈ spatialBox L) (hy : y ∈ spatialBox L) :
    spinFreeExpect3D Nτ N (2 * L + 1) β
      (fun σ => znCos N (σ (spatialBoxEquivBox3 L ⟨x, hx⟩) - σ (spatialBoxEquivBox3 L ⟨y, hy⟩))) ≤
    (freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re := by
  refine le_trans ?_ (freeExpect_polyakovTwoPt_re_ge_spatialZero hβ x y)
  rw [freeAnisoExpect_re_polyakovTwoPt]
  let V := Box3Site (2 * L + 1)
  let E := Box3Edge (2 * L + 1)
  let eConf : (({ v : V // v ∈ (Finset.univ : Finset V) } × ZMod Nτ → ZMod N) ×
      ({ e : E // e ∈ (Finset.univ : Finset E) } × ZMod Nτ → ZMod N)) ≃ FreeConfig Nτ L N :=
    { toFun := fun p e => match he : e.1 with
        | .time t z => p.1 (⟨spatialBoxEquivBox3 L ⟨z, mem_freeBoxLinks_time.mp (he ▸ e.2)⟩, Finset.mem_univ _⟩, t)
        | .space t z i =>
          have hB := mem_freeBoxLinks_space.mp (he ▸ e.2)
          let s := spatialBoxEquivBox3 L ⟨z, hB.1⟩
          have hLt : (s i).val + 1 < 2 * L + 1 := by
            have h1 := mem_spatialBox_iff.mp hB.1 i
            have h2 := mem_spatialBox_iff.mp hB.2 i
            simp only [step3, Function.update_self] at h2
            simp only [s, spatialBoxEquivBox3, Equiv.coe_fn_mk]; omega
          p.2 (⟨⟨(s, i), hLt⟩, Finset.mem_univ _⟩, t)
      invFun := fun A =>
        (fun q => A ⟨.time q.2 ((spatialBoxEquivBox3 L).symm q.1.1).1,
            mem_freeBoxLinks_time.mpr ((spatialBoxEquivBox3 L).symm q.1.1).2⟩,
         fun q => A ⟨.space q.2 ((spatialBoxEquivBox3 L).symm q.1.1.src).1 q.1.1.1.2,
            mem_freeBoxLinks_space.mpr ⟨((spatialBoxEquivBox3 L).symm q.1.1.src).2, by
              dsimp only [Box3Edge.src]
              rw [spatialBoxEquivBox3_step q.1.1.1.1 q.1.1.1.2 q.1.1.2]
              exact ((spatialBoxEquivBox3 L).symm _).2⟩⟩)
      left_inv := fun ⟨At, As⟩ => Prod.ext
        (funext fun ⟨⟨s, _⟩, t⟩ => by
          dsimp only; congr 1; exact Prod.ext (Subtype.ext ((spatialBoxEquivBox3 L).apply_symm_apply s)) rfl)
        (funext fun ⟨⟨e, _⟩, t⟩ => by
          dsimp only; congr 1
          exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext ((spatialBoxEquivBox3 L).apply_symm_apply e.1.1) rfl))) rfl)
      right_inv := fun A => funext fun ⟨e, he⟩ => by
        cases e with
        | time t z =>
          dsimp only
          exact congrArg A (Subtype.ext (congrArg (FTLink.time t)
            (congrArg Subtype.val ((spatialBoxEquivBox3 L).symm_apply_apply ⟨z, mem_freeBoxLinks_time.mp he⟩))))
        | space t z i =>
          dsimp only
          exact congrArg A (Subtype.ext (congrArg (fun w => FTLink.space t w i)
            (congrArg Subtype.val ((spatialBoxEquivBox3 L).symm_apply_apply ⟨z, (mem_freeBoxLinks_space.mp he).1⟩)))) }
  have hRed := temporalGauge_reduction_general (V := V) (E := E) Nτ N β Box3Edge.src Box3Edge.dst
    Finset.univ Finset.univ (fun _ _ => Finset.mem_univ _)
    (fun σ => znCos N (σ (spatialBoxEquivBox3 L ⟨x, hx⟩) - σ (spatialBoxEquivBox3 L ⟨y, hy⟩)))
  dsimp only at hRed
  have hEqSpin : (∑ σ : { v : V // v ∈ (Finset.univ : Finset V) } → ZMod N,
        znCos N ((if h : spatialBoxEquivBox3 L ⟨x, hx⟩ ∈ Finset.univ then σ ⟨_, h⟩ else 0) -
          (if h : spatialBoxEquivBox3 L ⟨y, hy⟩ ∈ Finset.univ then σ ⟨_, h⟩ else 0)) *
          ∏ e : E, effEdgeWeight Nτ N β ((if h : e.src ∈ Finset.univ then σ ⟨_, h⟩ else 0) -
            (if h : e.dst ∈ Finset.univ then σ ⟨_, h⟩ else 0))) /
      (∑ σ : { v : V // v ∈ (Finset.univ : Finset V) } → ZMod N,
        ∏ e : E, effEdgeWeight Nτ N β ((if h : e.src ∈ Finset.univ then σ ⟨_, h⟩ else 0) -
          (if h : e.dst ∈ Finset.univ then σ ⟨_, h⟩ else 0))) =
      spinFreeExpect3D Nτ N (2 * L + 1) β
        (fun σ => znCos N (σ (spatialBoxEquivBox3 L ⟨x, hx⟩) - σ (spatialBoxEquivBox3 L ⟨y, hy⟩))) := by
    unfold spinFreeExpect3D spinWeight3D
    have hBij : ∀ g : (V → ZMod N) → ℝ,
        (∑ σ : { v : V // v ∈ (Finset.univ : Finset V) } → ZMod N, g (fun v => σ ⟨v, Finset.mem_univ v⟩)) =
        ∑ σ : V → ZMod N, g σ := fun g =>
      Finset.sum_bij (fun σ _ v => σ ⟨v, Finset.mem_univ v⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => funext fun ⟨v, _⟩ => congrFun h v)
        (fun σ _ => ⟨fun v => σ v.1, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    simp only [dif_pos (Finset.mem_univ _)]
    rw [hBij (fun σ => znCos N (σ (spatialBoxEquivBox3 L ⟨x, hx⟩) - σ (spatialBoxEquivBox3 L ⟨y, hy⟩)) *
          ∏ e : E, effEdgeWeight Nτ N β (σ e.src - σ e.dst)),
        hBij (fun σ => ∏ e : E, effEdgeWeight Nτ N β (σ e.src - σ e.dst))]
  have hEq4D : ∀ (At : { v : V // v ∈ (Finset.univ : Finset V) } × ZMod Nτ → ZMod N)
      (As : { e : E // e ∈ (Finset.univ : Finset E) } × ZMod Nτ → ZMod N),
      anisoWeight (boxPlaqs Nτ L) β 0 (extendFree (eConf (At, As))) =
        (∏ e : E, ∏ t : ZMod Nτ, znPlaqWeight N β
          ((if h : e.src ∈ Finset.univ then At (⟨_, h⟩, t) else 0) +
           (if h : e ∈ Finset.univ then As (⟨_, h⟩, t + 1) else 0) -
           (if h : e.dst ∈ Finset.univ then At (⟨_, h⟩, t) else 0) -
           (if h : e ∈ Finset.univ then As (⟨_, h⟩, t) else 0))) ∧
      polyakovPhase (extendFree (eConf (At, As))) x - polyakovPhase (extendFree (eConf (At, As))) y =
        (∑ t : ZMod Nτ, if h : spatialBoxEquivBox3 L ⟨x, hx⟩ ∈ Finset.univ then At (⟨_, h⟩, t) else 0) -
        (∑ t : ZMod Nτ, if h : spatialBoxEquivBox3 L ⟨y, hy⟩ ∈ Finset.univ then At (⟨_, h⟩, t) else 0) :=
    fun At As => by
      refine ⟨?_, ?_⟩
      · rw [anisoWeight_spatialZero_eq]
        refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun t _ => ?_
        congr 1; simp only [plaqField, extendFree]
        have h1 : FTLink.time t ((spatialBoxEquivBox3 L).symm e.src).1 ∈ freeBoxLinks Nτ L :=
          mem_freeBoxLinks_time.mpr ((spatialBoxEquivBox3 L).symm e.src).2
        have hStep := spatialBoxEquivBox3_step e.1.1 e.1.2 e.2
        have h2 : FTLink.time t (step3 ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2) ∈ freeBoxLinks Nτ L := by
          dsimp only [Box3Edge.src]; rw [hStep]; exact mem_freeBoxLinks_time.mpr ((spatialBoxEquivBox3 L).symm _).2
        have h3 : ∀ s : ZMod Nτ, FTLink.space s ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2 ∈ freeBoxLinks Nτ L :=
          fun s => mem_freeBoxLinks_space.mpr ⟨((spatialBoxEquivBox3 L).symm e.src).2,
            hStep ▸ ((spatialBoxEquivBox3 L).symm _).2⟩
        simp only [dif_pos h1, dif_pos h2, dif_pos (h3 _), dif_pos (Finset.mem_univ _), eConf, Equiv.coe_fn_mk]
        have ha : spatialBoxEquivBox3 L ⟨((spatialBoxEquivBox3 L).symm e.src).1, _⟩ = e.src :=
          (spatialBoxEquivBox3 L).apply_symm_apply e.src
        have hb : spatialBoxEquivBox3 L ⟨step3 ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2, mem_freeBoxLinks_time.mp h2⟩ = e.dst := by
          have : (⟨step3 ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2, mem_freeBoxLinks_time.mp h2⟩ : { z // z ∈ spatialBox L }) =
              (spatialBoxEquivBox3 L).symm e.dst := Subtype.ext hStep
          rw [this]; exact (spatialBoxEquivBox3 L).apply_symm_apply e.dst
        simp only [ha, hb]; rfl
      · simp only [polyakovPhase, extendFree, dif_pos (mem_freeBoxLinks_time.mpr hx),
          dif_pos (mem_freeBoxLinks_time.mpr hy), dif_pos (Finset.mem_univ _), eConf, Equiv.coe_fn_mk]
  have hSumEq : ∀ g : FreeConfig Nτ L N → ℝ,
      ∑ A : FreeConfig Nτ L N, g A = ∑ At, ∑ As, g (eConf (At, As)) := fun g => by
    rw [← Finset.sum_product']
    exact (Finset.sum_bij (fun p _ => eConf p) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eConf.injective h)
      (fun A _ => ⟨eConf.symm A, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        eConf.apply_symm_apply A⟩) (fun _ _ => rfl)).symm
  unfold freeAnisoZ
  rw [hSumEq, hSumEq]
  have hN : (∑ At, ∑ As, znCos N (polyakovPhase (extendFree (eConf (At, As))) x -
        polyakovPhase (extendFree (eConf (At, As))) y) *
        anisoWeight (boxPlaqs Nτ L) β 0 (extendFree (eConf (At, As)))) = _ :=
    Finset.sum_congr rfl fun At _ => Finset.sum_congr rfl fun As _ => by
      rw [(hEq4D At As).1, (hEq4D At As).2]
  have hD : (∑ At, ∑ As, anisoWeight (boxPlaqs Nτ L) β 0 (extendFree (eConf (At, As)))) = _ :=
    Finset.sum_congr rfl fun At _ => Finset.sum_congr rfl fun As _ => (hEq4D At As).1
  rw [hN, hD, hRed, hEqSpin]

/-- **Cold-BC 4D-to-3D Bridge:** `spinColdExpect3D (cos(σ_x)) ≤ Re ⟨P(x)⟩_{B_L, ω_0}`. -/
theorem coldExpect_polyakovLoop_re_ge_spinCold3D {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) {x : SpatialSite} (hx : x ∈ spatialBox L) :
    spinColdExpect3D Nτ N (2 * L + 1) β
      (fun σ => znCos N (σ (spatialBoxEquivBox3 L ⟨x, hx⟩))) ≤
    (coldExpect Nτ L N β 0 (fun A => polyakovLoop A x)).re := by
  refine le_trans ?_ (coldExpect_polyakovLoop_re_ge_spatialZero hβ x)
  rw [coldAnisoExpect_re_polyakovLoop]
  let V := Box3Site (2 * L + 1)
  let E := Box3Edge (2 * L + 1)
  let Vfree : Finset V := Finset.univ.filter fun s => ¬ isBox3Boundary (2 * L + 1) s
  let Efree : Finset E := Finset.univ.filter fun e => e.src ∈ Vfree ∨ e.dst ∈ Vfree
  have hVfree : ∀ s : V, s ∈ Vfree ↔ ((spatialBoxEquivBox3 L).symm s).1 ∈ spatialBoxInt L := fun s => by
    simp [Vfree, spatialBoxEquivBox3_boundary_iff]
  have hEfree : ∀ e : E, e ∈ Efree ↔
      FTLink.space (0 : ZMod Nτ) ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2 ∈ coldFreeLinks Nτ L := fun e => by
    simp only [Efree, Finset.mem_filter, Finset.mem_univ, true_and, hVfree, mem_coldFreeLinks_space]
    have h1 := ((spatialBoxEquivBox3 L).symm e.src).2
    have hStep := spatialBoxEquivBox3_step e.1.1 e.1.2 e.2
    have h2 : step3 ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2 ∈ spatialBox L := by
      dsimp only [Box3Edge.src]; rw [hStep]; exact ((spatialBoxEquivBox3 L).symm _).2
    dsimp only [Box3Edge.src, Box3Edge.dst] at h1 h2 ⊢
    rw [hStep] at h2 ⊢
    exact ⟨fun h => ⟨h1, h2, h⟩, fun h => h.2.2⟩
  let eConf : (({ v : V // v ∈ Vfree } × ZMod Nτ → ZMod N) ×
      ({ e : E // e ∈ Efree } × ZMod Nτ → ZMod N)) ≃ ColdConfig Nτ L N :=
    { toFun := fun p e => match he : e.1 with
        | .time t z =>
          have hzI := mem_coldFreeLinks_time.mp (he ▸ e.2)
          have hzB := spatialBoxInt_subset_spatialBox L hzI
          p.1 (⟨spatialBoxEquivBox3 L ⟨z, hzB⟩, (hVfree _).mpr (by
            simpa [(spatialBoxEquivBox3 L).symm_apply_apply ⟨z, hzB⟩] using hzI)⟩, t)
        | .space t z i =>
          have hB := mem_coldFreeLinks_space.mp (he ▸ e.2)
          let s := spatialBoxEquivBox3 L ⟨z, hB.1⟩
          have hLt : (s i).val + 1 < 2 * L + 1 := by
            have ha := mem_spatialBox_iff.mp hB.1 i; have hb := mem_spatialBox_iff.mp hB.2.1 i
            simp only [step3, Function.update_self] at hb
            simp only [s, spatialBoxEquivBox3, Equiv.coe_fn_mk]; omega
          let ed : E := ⟨(s, i), hLt⟩
          have hEd : ed ∈ Efree := (hEfree ed).mpr (by
            have hBack : ((spatialBoxEquivBox3 L).symm s).1 = z :=
              congrArg Subtype.val ((spatialBoxEquivBox3 L).symm_apply_apply ⟨z, hB.1⟩)
            exact mem_coldFreeLinks_space.mpr (by simpa [ed, Box3Edge.src, hBack] using hB))
          p.2 (⟨ed, hEd⟩, t)
      invFun := fun A =>
        (fun q => A ⟨.time q.2 ((spatialBoxEquivBox3 L).symm q.1.1).1,
            mem_coldFreeLinks_time.mpr ((hVfree q.1.1).mp q.1.2)⟩,
         fun q => A ⟨.space q.2 ((spatialBoxEquivBox3 L).symm q.1.1.src).1 q.1.1.1.2, by
            have h0 := (hEfree q.1.1).mp q.1.2
            exact mem_coldFreeLinks_space.mpr (mem_coldFreeLinks_space.mp h0)⟩)
      left_inv := fun ⟨At, As⟩ => Prod.ext
        (funext fun ⟨⟨s, hs⟩, t⟩ => by
          dsimp only; congr 1; exact Prod.ext (Subtype.ext ((spatialBoxEquivBox3 L).apply_symm_apply s)) rfl)
        (funext fun ⟨⟨e, he⟩, t⟩ => by
          dsimp only; congr 1
          exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext ((spatialBoxEquivBox3 L).apply_symm_apply e.1.1) rfl))) rfl)
      right_inv := fun A => funext fun ⟨e, he⟩ => by
        cases e with
        | time t z =>
          dsimp only
          exact congrArg A (Subtype.ext (congrArg (FTLink.time t)
            (congrArg Subtype.val ((spatialBoxEquivBox3 L).symm_apply_apply
              ⟨z, spatialBoxInt_subset_spatialBox L (mem_coldFreeLinks_time.mp he)⟩))))
        | space t z i =>
          dsimp only
          exact congrArg A (Subtype.ext (congrArg (fun w => FTLink.space t w i)
            (congrArg Subtype.val ((spatialBoxEquivBox3 L).symm_apply_apply ⟨z, (mem_coldFreeLinks_space.mp he).1⟩)))) }
  have hRed := temporalGauge_reduction_general (V := V) (E := E) Nτ N β Box3Edge.src Box3Edge.dst
    Vfree Efree (fun e h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    (fun σ => znCos N (σ (spatialBoxEquivBox3 L ⟨x, hx⟩)))
  dsimp only at hRed
  -- Constant boundary edges `E \ Efree` contribute `effEdgeWeight 0 ^ |E \ Efree|` to `spinColdExpect3D`
  let cBdry : ℝ := (effEdgeWeight Nτ N β 0) ^ ((Finset.univ : Finset E) \ Efree).card
  have hEqSpin : (∑ σ : { v : V // v ∈ Vfree } → ZMod N,
        znCos N (if h : spatialBoxEquivBox3 L ⟨x, hx⟩ ∈ Vfree then σ ⟨_, h⟩ else 0) *
          ∏ e ∈ Efree, effEdgeWeight Nτ N β ((if h : e.src ∈ Vfree then σ ⟨_, h⟩ else 0) -
            (if h : e.dst ∈ Vfree then σ ⟨_, h⟩ else 0))) /
      (∑ σ : { v : V // v ∈ Vfree } → ZMod N,
        ∏ e ∈ Efree, effEdgeWeight Nτ N β ((if h : e.src ∈ Vfree then σ ⟨_, h⟩ else 0) -
          (if h : e.dst ∈ Vfree then σ ⟨_, h⟩ else 0))) =
      spinColdExpect3D Nτ N (2 * L + 1) β
        (fun σ => znCos N (σ (spatialBoxEquivBox3 L ⟨x, hx⟩))) := by
    let extS : ({ v : V // v ∈ Vfree } → ZMod N) → (V → ZMod N) :=
      fun σ v => if h : v ∈ Vfree then σ ⟨v, h⟩ else 0
    have hWext : ∀ σ : { v : V // v ∈ Vfree } → ZMod N,
        spinWeight3D Nτ N (2 * L + 1) β (extS σ) =
          cBdry * ∏ e ∈ Efree, effEdgeWeight Nτ N β (extS σ e.src - extS σ e.dst) := fun σ => by
      unfold spinWeight3D; rw [← Finset.prod_sdiff (Finset.subset_univ Efree)]
      congr 1
      have hOut : ∀ e ∈ (Finset.univ : Finset E) \ Efree,
          effEdgeWeight Nτ N β (extS σ e.src - extS σ e.dst) = effEdgeWeight Nτ N β 0 := fun e he => by
        have hnot : ¬ (e.src ∈ Vfree ∨ e.dst ∈ Vfree) := by
          have := (Finset.mem_sdiff.mp he).2; simpa [Efree] using this
        push Not at hnot; simp [extS, hnot.1, hnot.2]
      rw [Finset.prod_congr rfl hOut, Finset.prod_const]
    have hBijS : ∀ f : (V → ZMod N) → ℝ,
        (∑ σ ∈ (Finset.univ : Finset (V → ZMod N)).filter (fun σ => ∀ v, isBox3Boundary (2 * L + 1) v → σ v = 0), f σ) =
        ∑ σ : { v : V // v ∈ Vfree } → ZMod N, f (extS σ) := fun f => by
      symm
      refine Finset.sum_bij (fun σ _ => extS σ)
        (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by
          have : v ∉ Vfree := by simp [Vfree, hv]
          simp [extS, this]⟩)
        (fun σ₁ _ σ₂ _ h => funext fun ⟨v, hv⟩ => by simpa [extS, hv] using congrFun h v)
        (fun σ hσ => ⟨fun v => σ v.1, Finset.mem_univ _, funext fun v => by
          by_cases hv : v ∈ Vfree
          · simp [extS, hv]
          · simp only [extS, dif_neg hv]
            have hb : isBox3Boundary (2 * L + 1) v := by simpa [Vfree] using hv
            exact ((Finset.mem_filter.mp hσ).2 v hb).symm⟩)
        (fun _ _ => rfl)
    unfold spinColdExpect3D
    rw [hBijS, hBijS]; simp_rw [hWext]
    have hPull : (∑ σ : { v : V // v ∈ Vfree } → ZMod N,
        znCos N (extS σ (spatialBoxEquivBox3 L ⟨x, hx⟩)) *
          (cBdry * ∏ e ∈ Efree, effEdgeWeight Nτ N β (extS σ e.src - extS σ e.dst))) =
        cBdry * ∑ σ : { v : V // v ∈ Vfree } → ZMod N,
          znCos N (extS σ (spatialBoxEquivBox3 L ⟨x, hx⟩)) *
            ∏ e ∈ Efree, effEdgeWeight Nτ N β (extS σ e.src - extS σ e.dst) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hPull, ← Finset.mul_sum, mul_div_mul_left _ _ (pow_ne_zero _ (effEdgeWeight_pos _ _ _ _).ne')]
  have hEq4D : ∀ (At : { v : V // v ∈ Vfree } × ZMod Nτ → ZMod N)
      (As : { e : E // e ∈ Efree } × ZMod Nτ → ZMod N),
      anisoWeight (boxPlaqs Nτ L) β 0 (extendCold 0 (eConf (At, As))) =
        (∏ e : E, ∏ t : ZMod Nτ, znPlaqWeight N β
          ((if h : e.src ∈ Vfree then At (⟨_, h⟩, t) else 0) +
           (if h : e ∈ Efree then As (⟨_, h⟩, t + 1) else 0) -
           (if h : e.dst ∈ Vfree then At (⟨_, h⟩, t) else 0) -
           (if h : e ∈ Efree then As (⟨_, h⟩, t) else 0))) ∧
      polyakovPhase (extendCold 0 (eConf (At, As))) x =
        ∑ t : ZMod Nτ, if h : spatialBoxEquivBox3 L ⟨x, hx⟩ ∈ Vfree then At (⟨_, h⟩, t) else 0 :=
    fun At As => by
      have hTimeVal : ∀ (t : ZMod Nτ) (s : V),
          extendCold 0 (eConf (At, As)) (.time t ((spatialBoxEquivBox3 L).symm s).1) =
            if h : s ∈ Vfree then At (⟨s, h⟩, t) else 0 := fun t s => by
        rw [extendCold_zero_eq_extendZero]
        by_cases hs : s ∈ Vfree
        · have hmem : FTLink.time t ((spatialBoxEquivBox3 L).symm s).1 ∈ coldFreeLinks Nτ L :=
            mem_coldFreeLinks_time.mpr ((hVfree s).mp hs)
          simp only [dif_pos hmem, dif_pos hs, eConf, Equiv.coe_fn_mk]
          congr 1; exact Prod.ext (Subtype.ext ((spatialBoxEquivBox3 L).apply_symm_apply s)) rfl
        · have hnot : FTLink.time t ((spatialBoxEquivBox3 L).symm s).1 ∉ coldFreeLinks Nτ L :=
            fun hm => hs ((hVfree s).mpr (mem_coldFreeLinks_time.mp hm))
          simp [hnot, hs]
      have hSpaceVal : ∀ (t : ZMod Nτ) (e : E),
          extendCold 0 (eConf (At, As)) (.space t ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2) =
            if h : e ∈ Efree then As (⟨e, h⟩, t) else 0 := fun t e => by
        rw [extendCold_zero_eq_extendZero]
        by_cases he : e ∈ Efree
        · have hmem : FTLink.space t ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2 ∈ coldFreeLinks Nτ L :=
            mem_coldFreeLinks_space.mpr (mem_coldFreeLinks_space.mp ((hEfree e).mp he))
          simp only [dif_pos hmem, dif_pos he, eConf, Equiv.coe_fn_mk]
          congr 1
          exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext ((spatialBoxEquivBox3 L).apply_symm_apply e.1.1) rfl))) rfl
        · have hnot : FTLink.space t ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2 ∉ coldFreeLinks Nτ L :=
            fun hm => he ((hEfree e).mpr (mem_coldFreeLinks_space.mpr (mem_coldFreeLinks_space.mp hm)))
          simp [hnot, he]
      refine ⟨?_, ?_⟩
      · rw [anisoWeight_spatialZero_eq]
        refine Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun t _ => ?_
        congr 1; simp only [plaqField]
        have hStep := spatialBoxEquivBox3_step e.1.1 e.1.2 e.2
        have hDst : step3 ((spatialBoxEquivBox3 L).symm e.src).1 e.1.2 =
            ((spatialBoxEquivBox3 L).symm e.dst).1 := hStep
        rw [hDst]
        exact congrArg₂ (· - ·)
          (congrArg₂ (· - ·) (congrArg₂ (· + ·) (hTimeVal t e.src) (hSpaceVal (t + 1) e))
            (hTimeVal t e.dst))
          (hSpaceVal t e)
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hBack : ((spatialBoxEquivBox3 L).symm (spatialBoxEquivBox3 L ⟨x, hx⟩)).1 = x :=
          congrArg Subtype.val ((spatialBoxEquivBox3 L).symm_apply_apply ⟨x, hx⟩)
        simpa only [hBack] using hTimeVal t (spatialBoxEquivBox3 L ⟨x, hx⟩)
  have hSumEq : ∀ g : ColdConfig Nτ L N → ℝ,
      ∑ A : ColdConfig Nτ L N, g A = ∑ At, ∑ As, g (eConf (At, As)) := fun g => by
    rw [← Finset.sum_product']
    exact (Finset.sum_bij (fun p _ => eConf p) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => eConf.injective h)
      (fun A _ => ⟨eConf.symm A, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        eConf.apply_symm_apply A⟩) (fun _ _ => rfl)).symm
  unfold coldAnisoZ
  rw [hSumEq, hSumEq]
  have hN : (∑ At, ∑ As, znCos N (polyakovPhase (extendCold 0 (eConf (At, As))) x) *
        anisoWeight (boxPlaqs Nτ L) β 0 (extendCold 0 (eConf (At, As)))) = _ :=
    Finset.sum_congr rfl fun At _ => Finset.sum_congr rfl fun As _ => by
      rw [(hEq4D At As).1, (hEq4D At As).2]
  have hD : (∑ At, ∑ As, anisoWeight (boxPlaqs Nτ L) β 0 (extendCold 0 (eConf (At, As)))) = _ :=
    Finset.sum_congr rfl fun At _ => Finset.sum_congr rfl fun As _ => (hEq4D At As).1
  rw [hN, hD, hRed, hEqSpin]

/-- **Periodic-BC 4D-to-3D Bridge (`∀ L ≥ 1`):**
`spinFreeExpect3D Nτ N L β (cos(σ_x - σ_y)) ≤ Re ⟨P(x) P(y)†⟩_{per, L}`. -/
theorem perExpect_polyakovTwoPt_re_ge_spinFree3D {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (x y : TorusSite L) :
    spinFreeExpect3D Nτ N L β
      (fun σ => znCos N (σ (torusSiteEquivBox3 L x) - σ (torusSiteEquivBox3 L y))) ≤
    (perExpect Nτ L N β
      (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))).re := by
  refine le_trans ?_ (perExpect_polyakovTwoPt_re_ge_nonWrapTemp hβ x y)
  let V := Box3Site L
  let E := Box3Edge L
  let WrapLink := { p : TorusSite L × Fin 3 // ¬ ((p.1 p.2).val + 1 < L) }
  have hStepTorus : ∀ (e : E),
      stepTorus ((torusSiteEquivBox3 L).symm e.src) e.1.2 = (torusSiteEquivBox3 L).symm e.dst := fun e => by
    funext j; by_cases h : j = e.1.2
    · subst h; simp [stepTorus, torusSiteEquivBox3, Box3Edge.src, Box3Edge.dst]
    · simp [stepTorus, torusSiteEquivBox3, Box3Edge.src, Box3Edge.dst, h]
  let eConf : (({ v : V // v ∈ (Finset.univ : Finset V) } × ZMod Nτ → ZMod N) ×
      ({ e : E // e ∈ (Finset.univ : Finset E) } × ZMod Nτ → ZMod N) ×
      (WrapLink × ZMod Nτ → ZMod N)) ≃ TorusConfig Nτ L N :=
    { toFun := fun p e => match e with
        | .time t z => p.1 (⟨torusSiteEquivBox3 L z, Finset.mem_univ _⟩, t)
        | .space t z i =>
          if h : (z i).val + 1 < L then
            p.2.1 (⟨⟨(torusSiteEquivBox3 L z, i), h⟩, Finset.mem_univ _⟩, t)
          else p.2.2 (⟨(z, i), h⟩, t)
      invFun := fun A =>
        (fun q => A (.time q.2 ((torusSiteEquivBox3 L).symm q.1.1)),
         fun q => A (.space q.2 ((torusSiteEquivBox3 L).symm q.1.1.src) q.1.1.1.2),
         fun q => A (.space q.2 q.1.1.1 q.1.1.2))
      left_inv := fun ⟨At, As, Aw⟩ => Prod.ext
        (funext fun ⟨⟨s, _⟩, t⟩ => by
          dsimp only; congr 1; exact Prod.ext (Subtype.ext ((torusSiteEquivBox3 L).apply_symm_apply s)) rfl)
        (Prod.ext
          (funext fun ⟨⟨e, _⟩, t⟩ => by
            have hVal : (((torusSiteEquivBox3 L).symm e.src) e.1.2).val + 1 < L := by
              have h1 : (((torusSiteEquivBox3 L).symm e.src) e.1.2).val = (e.1.1 e.1.2).val := by
                simp [torusSiteEquivBox3, Box3Edge.src, ZMod.val_natCast, Nat.mod_eq_of_lt (e.1.1 e.1.2).isLt]
              rw [h1]; exact e.2
            dsimp only; rw [dif_pos hVal]; congr 1
            exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext ((torusSiteEquivBox3 L).apply_symm_apply e.1.1) rfl))) rfl)
          (funext fun ⟨⟨⟨z, i⟩, hz⟩, t⟩ => by dsimp only; rw [dif_neg hz]))
      right_inv := fun A => funext fun e => by
        cases e with
        | time t z => dsimp only; rw [(torusSiteEquivBox3 L).symm_apply_apply]
        | space t z i =>
          dsimp only
          by_cases h : (z i).val + 1 < L
          · rw [dif_pos h]; simp only [Box3Edge.src, (torusSiteEquivBox3 L).symm_apply_apply]
          · rw [dif_neg h] }
  have hMemNW : ∀ p : TorusPlaq Nτ L, p ∈ nonWrapTempPlaqs Nτ L ↔
      match p with | .temp _ z i => (z i).val + 1 < L | .space _ _ _ => False := fun p => by
    cases p <;> simp [nonWrapTempPlaqs]
  have hFactor : ∀ (At : { v : V // v ∈ (Finset.univ : Finset V) } × ZMod Nτ → ZMod N)
      (As : { e : E // e ∈ (Finset.univ : Finset E) } × ZMod Nτ → ZMod N)
      (Aw : WrapLink × ZMod Nτ → ZMod N),
      torusNonWrapTempWeight β (eConf (At, As, Aw)) =
        (∏ e : E, ∏ t : ZMod Nτ, znPlaqWeight N β
          ((if h : e.src ∈ Finset.univ then At (⟨_, h⟩, t) else 0) +
           (if h : e ∈ Finset.univ then As (⟨_, h⟩, t + 1) else 0) -
           (if h : e.dst ∈ Finset.univ then At (⟨_, h⟩, t) else 0) -
           (if h : e ∈ Finset.univ then As (⟨_, h⟩, t) else 0))) ∧
      torusPolyakovPhase (eConf (At, As, Aw)) x - torusPolyakovPhase (eConf (At, As, Aw)) y =
        (∑ t : ZMod Nτ, if h : torusSiteEquivBox3 L x ∈ Finset.univ then At (⟨_, h⟩, t) else 0) -
        (∑ t : ZMod Nτ, if h : torusSiteEquivBox3 L y ∈ Finset.univ then At (⟨_, h⟩, t) else 0) :=
    fun At As Aw => by
      refine ⟨?_, by simp [torusPolyakovPhase, eConf]⟩
      unfold torusNonWrapTempWeight
      rw [← Finset.prod_product']
      refine Finset.prod_bij (fun p hp => match hpe : p with
          | .temp t z i => (⟨(torusSiteEquivBox3 L z, i), (hMemNW (.temp t z i)).mp (hpe ▸ hp)⟩, t)
          | .space t z pl => False.elim ((hMemNW (.space t z pl)).mp (hpe ▸ hp)))
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        (fun p₁ hp₁ p₂ hp₂ h => by
          cases p₁ with
          | space _ _ _ => exact ((hMemNW _).mp hp₁).elim
          | temp t₁ z₁ i₁ =>
            cases p₂ with
            | space _ _ _ => exact ((hMemNW _).mp hp₂).elim
            | temp t₂ z₂ i₂ =>
              simp only [Prod.mk.injEq] at h
              rcases h with ⟨h1, rfl⟩
              have h2 := congrArg Subtype.val h1
              simp only [Prod.mk.injEq] at h2
              rcases h2 with ⟨hz, rfl⟩
              rw [(torusSiteEquivBox3 L).injective hz])
        (fun ⟨e, t⟩ _ => by
          refine ⟨.temp t ((torusSiteEquivBox3 L).symm e.src) e.1.2, ?_, ?_⟩
          · refine (hMemNW _).mpr ?_
            dsimp only
            have h1 : (((torusSiteEquivBox3 L).symm e.src) e.1.2).val = (e.1.1 e.1.2).val := by
              simp [torusSiteEquivBox3, Box3Edge.src, ZMod.val_natCast, Nat.mod_eq_of_lt (e.1.1 e.1.2).isLt]
            rw [h1]; exact e.2
          · exact Prod.ext (Subtype.ext (Prod.ext ((torusSiteEquivBox3 L).apply_symm_apply e.1.1) rfl)) rfl)
        (fun p hp => by
          cases p with
          | space _ _ _ => exact ((hMemNW _).mp hp).elim
          | temp t z i =>
            have hz : (z i).val + 1 < L := (hMemNW _).mp hp
            congr 1; simp only [torusPlaqField, eConf, Equiv.coe_fn_mk, dif_pos hz, dif_pos (Finset.mem_univ _)]
            have hDst : torusSiteEquivBox3 L (stepTorus z i) =
                Box3Edge.dst (⟨(torusSiteEquivBox3 L z, i), hz⟩ : Box3Edge L) := by
              funext j; by_cases hj : j = i
              · subst hj; apply Fin.ext
                simp [torusSiteEquivBox3, stepTorus, Box3Edge.dst, ZMod.val_add,
                  ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hz]
              · dsimp only [torusSiteEquivBox3, stepTorus, Box3Edge.dst, Equiv.coe_fn_mk]
                simp [hj]
            rw [hDst]; rfl)
  have hSumSplit : ∀ g : TorusConfig Nτ L N → ℝ,
      ∑ A : TorusConfig Nτ L N, g A =
      ∑ At, ∑ As, ∑ Aw, g (eConf (At, As, Aw)) := fun g => by
    rw [← Finset.sum_product', ← Finset.sum_product']
    exact (Finset.sum_bij (fun p _ => eConf (p.1.1, p.1.2, p.2))
      (fun _ _ => Finset.mem_univ _)
      (fun p₁ _ p₂ _ h => by
        have h1 := eConf.injective h
        exact Prod.ext (Prod.ext (congrArg (fun q => q.1) h1) (congrArg (fun q => q.2.1) h1))
          (congrArg (fun q => q.2.2) h1))
      (fun A _ => ⟨(((eConf.symm A).1, (eConf.symm A).2.1), (eConf.symm A).2.2),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Finset.mem_univ _⟩,
        eConf.apply_symm_apply A⟩) (fun _ _ => rfl)).symm
  rw [hSumSplit, hSumSplit]
  have hPullW : ∀ (f : ({ v : V // v ∈ (Finset.univ : Finset V) } × ZMod Nτ → ZMod N) →
      ({ e : E // e ∈ (Finset.univ : Finset E) } × ZMod Nτ → ZMod N) → ℝ),
      (∑ At, ∑ As, ∑ _Aw : WrapLink × ZMod Nτ → ZMod N, f At As) =
      (Fintype.card (WrapLink × ZMod Nτ → ZMod N) : ℝ) * ∑ At, ∑ As, f At As := fun f => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun At _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun As _ => by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [fun At As Aw => (hFactor At As Aw).1, fun At As Aw => (hFactor At As Aw).2]
  rw [hPullW, hPullW, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hRed := temporalGauge_reduction_general (V := V) (E := E) Nτ N β Box3Edge.src Box3Edge.dst
    Finset.univ Finset.univ (fun _ _ => Finset.mem_univ _)
    (fun σ => znCos N (σ (torusSiteEquivBox3 L x) - σ (torusSiteEquivBox3 L y)))
  dsimp only at hRed
  rw [hRed]
  unfold spinFreeExpect3D spinWeight3D
  have hBij : ∀ g : (V → ZMod N) → ℝ,
      (∑ σ : { v : V // v ∈ (Finset.univ : Finset V) } → ZMod N, g (fun v => σ ⟨v, Finset.mem_univ v⟩)) =
      ∑ σ : V → ZMod N, g σ := fun g =>
    Finset.sum_bij (fun σ _ v => σ ⟨v, Finset.mem_univ v⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => funext fun ⟨v, _⟩ => congrFun h v)
      (fun σ _ => ⟨fun v => σ v.1, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  simp only [dif_pos (Finset.mem_univ _)]
  rw [hBij (fun σ => znCos N (σ (torusSiteEquivBox3 L x) - σ (torusSiteEquivBox3 L y)) *
        ∏ e : E, effEdgeWeight Nτ N β (σ e.src - σ e.dst)),
      hBij (fun σ => ∏ e : E, effEdgeWeight Nτ N β (σ e.src - σ e.dst))]

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
