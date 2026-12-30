/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.ZNCharactersAndGeometry

/-!
# 4D Finite-Temperature `ℤ_N` Wilson Models: Free, Cold (`ω_k`), and Periodic BCs

Defines the finite-volume 4D `ℤ_N` (`N ≥ 2`) Wilson lattice gauge theory on `S¹_{N_τ} × Λ_3`
(`N_τ ≥ 1`) with three spatial boundary conditions:
1. **Free spatial BC** on centered boxes `B_L = [-L, L]^3` (`freeZ`, `freeExpect`),
2. **Symmetry-breaking (cold/ordered) spatial BC** in center sector `k ∈ ZMod N` on `B_L`
   (`coldZ`, `coldExpect`),
3. **Periodic spatial BC** on the 3-torus `(ZMod L)^3` (`perZ`, `perExpect`).

## Main Results
- `freeExpect_polyakovLoop_eq_zero`, `perExpect_polyakovLoop_eq_zero`: exact vanishing
  `⟨P(x)⟩ = 0` in every finite free and periodic spatial box at every coupling `β ∈ ℝ`.
- `coldExpect_polyakovLoop_sector`: exact center covariance
  `⟨P(x)⟩_{B_L, ω_k} = ω^k ⟨P(x)⟩_{B_L, ω_0}`.
- `freeExpect_polyakovTwoPt_im_eq_zero`, `perExpect_polyakovTwoPt_im_eq_zero`,
  `coldExpect_polyakovLoop_zero_im_eq_zero`: exact reality via charge conjugation `A ↦ -A`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Finset

/-! ### 1. Finite-Volume Free-BC and Cold-BC Models on `S¹_{N_τ} × B_L` -/

section BoxModels

/-- All temporal and spatial links contained in `S¹_{N_τ} × B_L`. -/
noncomputable def freeBoxLinks (Nτ L : ℕ) [NeZero Nτ] : Finset (FTLink Nτ) :=
  (((Finset.univ : Finset (ZMod Nτ)) ×ˢ spatialBox L).image fun p => FTLink.time p.1 p.2) ∪
  ((((Finset.univ : Finset (ZMod Nτ)) ×ˢ spatialBox L) ×ˢ (Finset.univ : Finset (Fin 3))).filter
    (fun p => step3 p.1.2 p.2 ∈ spatialBox L)).image fun p => FTLink.space p.1.1 p.1.2 p.2

/-- Active (free) links for cold/ordered BC on `S¹_{N_τ} × B_L`: interior temporal links and
spatial links in `B_L` having at least one interior endpoint. -/
noncomputable def coldFreeLinks (Nτ L : ℕ) [NeZero Nτ] : Finset (FTLink Nτ) :=
  (((Finset.univ : Finset (ZMod Nτ)) ×ˢ spatialBoxInt L).image fun p => FTLink.time p.1 p.2) ∪
  ((((Finset.univ : Finset (ZMod Nτ)) ×ˢ spatialBox L) ×ˢ (Finset.univ : Finset (Fin 3))).filter
    (fun p => step3 p.1.2 p.2 ∈ spatialBox L ∧
      (p.1.2 ∈ spatialBoxInt L ∨ step3 p.1.2 p.2 ∈ spatialBoxInt L))).image
    fun p => FTLink.space p.1.1 p.1.2 p.2

/-- All temporal and spatial plaquettes contained in `S¹_{N_τ} × B_L`. -/
noncomputable def boxPlaqs (Nτ L : ℕ) [NeZero Nτ] : Finset (FTPlaq Nτ) :=
  ((((Finset.univ : Finset (ZMod Nτ)) ×ˢ spatialBox L) ×ˢ (Finset.univ : Finset (Fin 3))).filter
    (fun p => step3 p.1.2 p.2 ∈ spatialBox L)).image (fun p => FTPlaq.temp p.1.1 p.1.2 p.2) ∪
  ((((Finset.univ : Finset (ZMod Nτ)) ×ˢ spatialBox L) ×ˢ (Finset.univ : Finset SpatialPlane)).filter
    (fun p => step3 p.1.2 p.2.dir1 ∈ spatialBox L ∧ step3 p.1.2 p.2.dir2 ∈ spatialBox L ∧
      step3 (step3 p.1.2 p.2.dir1) p.2.dir2 ∈ spatialBox L)).image
    fun p => FTPlaq.space p.1.1 p.1.2 p.2

lemma mem_freeBoxLinks_time {Nτ L : ℕ} [NeZero Nτ] {t : ZMod Nτ} {x : SpatialSite} :
    FTLink.time t x ∈ freeBoxLinks Nτ L ↔ x ∈ spatialBox L := by
  simp [freeBoxLinks]

lemma mem_freeBoxLinks_space {Nτ L : ℕ} [NeZero Nτ] {t : ZMod Nτ} {x : SpatialSite} {i : Fin 3} :
    FTLink.space t x i ∈ freeBoxLinks Nτ L ↔ x ∈ spatialBox L ∧ step3 x i ∈ spatialBox L := by
  simp [freeBoxLinks]

lemma mem_coldFreeLinks_time {Nτ L : ℕ} [NeZero Nτ] {t : ZMod Nτ} {x : SpatialSite} :
    FTLink.time t x ∈ coldFreeLinks Nτ L ↔ x ∈ spatialBoxInt L := by
  simp [coldFreeLinks]

lemma mem_coldFreeLinks_space {Nτ L : ℕ} [NeZero Nτ] {t : ZMod Nτ} {x : SpatialSite} {i : Fin 3} :
    FTLink.space t x i ∈ coldFreeLinks Nτ L ↔
      x ∈ spatialBox L ∧ step3 x i ∈ spatialBox L ∧
        (x ∈ spatialBoxInt L ∨ step3 x i ∈ spatialBoxInt L) := by
  simp [coldFreeLinks, and_assoc]

lemma coldFreeLinks_subset_freeBoxLinks (Nτ L : ℕ) [NeZero Nτ] :
    coldFreeLinks Nτ L ⊆ freeBoxLinks Nτ L := by
  intro e he; cases e with
  | time t x =>
    exact mem_freeBoxLinks_time.mpr (spatialBoxInt_subset_spatialBox L (mem_coldFreeLinks_time.mp he))
  | space t x i =>
    rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, _⟩
    exact mem_freeBoxLinks_space.mpr ⟨h1, h2⟩

lemma coldFreeLinks_mono {Nτ L₁ L₂ : ℕ} [NeZero Nτ] (h : L₁ ≤ L₂) :
    coldFreeLinks Nτ L₁ ⊆ coldFreeLinks Nτ L₂ := by
  intro e he; cases e with
  | time t x => exact mem_coldFreeLinks_time.mpr (spatialBoxInt_mono h (mem_coldFreeLinks_time.mp he))
  | space t x i =>
    rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, h3⟩
    exact mem_coldFreeLinks_space.mpr ⟨spatialBox_mono h h1, spatialBox_mono h h2,
      h3.elim (fun ha => Or.inl (spatialBoxInt_mono h ha))
        (fun hb => Or.inr (spatialBoxInt_mono h hb))⟩

lemma mem_boxPlaqs_temp {Nτ L : ℕ} [NeZero Nτ] {t : ZMod Nτ} {x : SpatialSite} {i : Fin 3} :
    FTPlaq.temp t x i ∈ boxPlaqs Nτ L ↔ x ∈ spatialBox L ∧ step3 x i ∈ spatialBox L := by
  simp [boxPlaqs]

lemma mem_boxPlaqs_space {Nτ L : ℕ} [NeZero Nτ] {t : ZMod Nτ} {x : SpatialSite}
    {pl : SpatialPlane} :
    FTPlaq.space t x pl ∈ boxPlaqs Nτ L ↔
      x ∈ spatialBox L ∧ step3 x pl.dir1 ∈ spatialBox L ∧ step3 x pl.dir2 ∈ spatialBox L ∧
        step3 (step3 x pl.dir1) pl.dir2 ∈ spatialBox L := by
  simp [boxPlaqs, and_assoc]

lemma boxPlaqs_mono {Nτ L₁ L₂ : ℕ} [NeZero Nτ] (h : L₁ ≤ L₂) :
    boxPlaqs Nτ L₁ ⊆ boxPlaqs Nτ L₂ := by
  intro p hp; cases p with
  | temp t x i =>
    rcases mem_boxPlaqs_temp.mp hp with ⟨h1, h2⟩
    exact mem_boxPlaqs_temp.mpr ⟨spatialBox_mono h h1, spatialBox_mono h h2⟩
  | space t x pl =>
    rcases mem_boxPlaqs_space.mp hp with ⟨h1, h2, h3, h4⟩
    exact mem_boxPlaqs_space.mpr
      ⟨spatialBox_mono h h1, spatialBox_mono h h2, spatialBox_mono h h3, spatialBox_mono h h4⟩

/-- Free-BC link configurations on `S¹_{N_τ} × B_L`. -/
abbrev FreeConfig (Nτ L N : ℕ) [NeZero Nτ] :=
  { e : FTLink Nτ // e ∈ freeBoxLinks Nτ L } → ZMod N

/-- Cold-BC active link configurations on `S¹_{N_τ} × B_L`. -/
abbrev ColdConfig (Nτ L N : ℕ) [NeZero Nτ] :=
  { e : FTLink Nτ // e ∈ coldFreeLinks Nτ L } → ZMod N

/-- Extend a free-BC configuration by `0` outside `freeBoxLinks Nτ L`. -/
noncomputable def extendFree {Nτ L N : ℕ} [NeZero Nτ] (A : FreeConfig Nτ L N) :
    FTLink Nτ → ZMod N :=
  fun e => if h : e ∈ freeBoxLinks Nτ L then A ⟨e, h⟩ else 0

/-- Extend a cold-BC configuration with sector-`k` boundary condition outside `coldFreeLinks Nτ L`. -/
noncomputable def extendCold {Nτ L N : ℕ} [NeZero Nτ] (k : ZMod N) (A : ColdConfig Nτ L N) :
    FTLink Nτ → ZMod N :=
  fun e =>
    if h : e ∈ coldFreeLinks Nτ L then A ⟨e, h⟩
    else match e with
      | .time t _ => if t = 0 then k else 0
      | .space _ _ _ => 0

/-- Boltzmann weight on a finite plaquette set `P` with temporal coupling `β_t` and spatial coupling `β_s`. -/
noncomputable def anisoWeight {Nτ N : ℕ} (P : Finset (FTPlaq Nτ)) (βt βs : ℝ)
    (A : FTLink Nτ → ZMod N) : ℝ :=
  ∏ p ∈ P, znPlaqWeight N (match p with | .temp _ _ _ => βt | .space _ _ _ => βs) (plaqField A p)

/-- Isotropic Wilson Boltzmann weight (`β_t = β_s = β`) on a finite plaquette set `P`. -/
noncomputable def isoWeight {Nτ N : ℕ} (P : Finset (FTPlaq Nτ)) (β : ℝ)
    (A : FTLink Nτ → ZMod N) : ℝ :=
  anisoWeight P β β A

lemma anisoWeight_pos {Nτ N : ℕ} (P : Finset (FTPlaq Nτ)) (βt βs : ℝ)
    (A : FTLink Nτ → ZMod N) : 0 < anisoWeight P βt βs A :=
  Finset.prod_pos fun _ _ => znPlaqWeight_pos _ _ _

lemma isoWeight_pos {Nτ N : ℕ} (P : Finset (FTPlaq Nτ)) (β : ℝ) (A : FTLink Nτ → ZMod N) :
    0 < isoWeight P β A :=
  anisoWeight_pos P β β A

/-- Free-BC partition function on `S¹_{N_τ} × B_L`. -/
noncomputable def freeZ (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) : ℝ :=
  ∑ A : FreeConfig Nτ L N, isoWeight (boxPlaqs Nτ L) β (extendFree A)

lemma freeZ_pos (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) : 0 < freeZ Nτ L N β :=
  Finset.sum_pos (fun _ _ => isoWeight_pos _ _ _) Finset.univ_nonempty

/-- Free-BC complex expectation of an observable `F : (FTLink Nτ → ZMod N) → ℂ`. -/
noncomputable def freeExpect (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ)
    (F : (FTLink Nτ → ZMod N) → ℂ) : ℂ :=
  (∑ A : FreeConfig Nτ L N, (isoWeight (boxPlaqs Nτ L) β (extendFree A) : ℂ) * F (extendFree A)) /
    (freeZ Nτ L N β : ℂ)

/-- Cold-BC partition function in center sector `k ∈ ZMod N` on `S¹_{N_τ} × B_L`. -/
noncomputable def coldZ (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (k : ZMod N) : ℝ :=
  ∑ A : ColdConfig Nτ L N, isoWeight (boxPlaqs Nτ L) β (extendCold k A)

lemma coldZ_pos (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (k : ZMod N) :
    0 < coldZ Nτ L N β k :=
  Finset.sum_pos (fun _ _ => isoWeight_pos _ _ _) Finset.univ_nonempty

/-- Cold-BC complex expectation in center sector `k ∈ ZMod N` on `S¹_{N_τ} × B_L`. -/
noncomputable def coldExpect (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (k : ZMod N)
    (F : (FTLink Nτ → ZMod N) → ℂ) : ℂ :=
  (∑ A : ColdConfig Nτ L N,
      (isoWeight (boxPlaqs Nτ L) β (extendCold k A) : ℂ) * F (extendCold k A)) /
    (coldZ Nτ L N β k : ℂ)

/-- Center shift acting bijectively on `FreeConfig Nτ L N`. -/
def freeCenterShiftEquiv (Nτ L N : ℕ) [NeZero Nτ] (k : ZMod N) :
    FreeConfig Nτ L N ≃ FreeConfig Nτ L N where
  toFun A e := match e.1 with
    | .time t _ => A e + if t = 0 then k else 0
    | .space _ _ _ => A e
  invFun A e := match e.1 with
    | .time t _ => A e - if t = 0 then k else 0
    | .space _ _ _ => A e
  left_inv A := by funext ⟨e, he⟩; cases e <;> simp
  right_inv A := by funext ⟨e, he⟩; cases e <;> simp

lemma extendFree_centerShift {Nτ L N : ℕ} [NeZero Nτ] (k : ZMod N) (A : FreeConfig Nτ L N)
    {e : FTLink Nτ} (he : e ∈ freeBoxLinks Nτ L) :
    extendFree (freeCenterShiftEquiv Nτ L N k A) e = centerShiftGlobal k (extendFree A) e := by
  cases e with
  | time t x => simp [extendFree, freeCenterShiftEquiv, centerShiftGlobal, he]
  | space t x i => simp [extendFree, freeCenterShiftEquiv, centerShiftGlobal, he]

lemma plaqField_extendFree_centerShift {Nτ L N : ℕ} [NeZero Nτ] (k : ZMod N)
    (A : FreeConfig Nτ L N) {p : FTPlaq Nτ} (hp : p ∈ boxPlaqs Nτ L) :
    plaqField (extendFree (freeCenterShiftEquiv Nτ L N k A)) p = plaqField (extendFree A) p := by
  cases p with
  | temp t x i =>
    rcases mem_boxPlaqs_temp.mp hp with ⟨hx, hxi⟩
    simp only [plaqField]
    rw [extendFree_centerShift k A (mem_freeBoxLinks_time.mpr hx),
      extendFree_centerShift k A (mem_freeBoxLinks_space.mpr ⟨hx, hxi⟩),
      extendFree_centerShift k A (mem_freeBoxLinks_time.mpr hxi),
      extendFree_centerShift k A (mem_freeBoxLinks_space.mpr ⟨hx, hxi⟩)]
    exact plaqField_centerShiftGlobal k (extendFree A) (.temp t x i)
  | space t x pl =>
    rcases mem_boxPlaqs_space.mp hp with ⟨h1, h2, h3, h4⟩
    simp only [plaqField]
    rw [extendFree_centerShift k A (mem_freeBoxLinks_space.mpr ⟨h1, h2⟩),
      extendFree_centerShift k A (mem_freeBoxLinks_space.mpr ⟨h2, h4⟩),
      extendFree_centerShift k A (mem_freeBoxLinks_space.mpr ⟨h3, step3_comm x pl.dir1 pl.dir2 ▸ h4⟩),
      extendFree_centerShift k A (mem_freeBoxLinks_space.mpr ⟨h1, h3⟩)]
    exact plaqField_centerShiftGlobal k (extendFree A) (.space t x pl)

/-- **Headline Theorem 1a (Exact Vanishing of `⟨P(x)⟩` in Every Free-BC Box):**
For every `N_τ ≥ 1`, `N ≥ 2`, `L : ℕ`, `x ∈ B_L`, and EVERY coupling `β : ℝ`,
the free-BC Polyakov-loop one-point expectation vanishes identically by exact `ℤ_N` center symmetry. -/
theorem freeExpect_polyakovLoop_eq_zero {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    (β : ℝ) {x : SpatialSite} (hx : x ∈ spatialBox L) :
    freeExpect Nτ L N β (fun A => polyakovLoop A x) = 0 := by
  have hNum : (∑ A : FreeConfig Nτ L N,
      (isoWeight (boxPlaqs Nτ L) β (extendFree A) : ℂ) * polyakovLoop (extendFree A) x) = 0 := by
    let f : FreeConfig Nτ L N → ℂ := fun A =>
      (isoWeight (boxPlaqs Nτ L) β (extendFree A) : ℂ) * polyakovLoop (extendFree A) x
    have hCov : znChar N 1 * ∑ A : FreeConfig Nτ L N, f A = ∑ A : FreeConfig Nτ L N, f A := by
      rw [Finset.mul_sum]
      calc ∑ A : FreeConfig Nτ L N, znChar N 1 * f A
          = ∑ A : FreeConfig Nτ L N, f (freeCenterShiftEquiv Nτ L N 1 A) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            have hW : isoWeight (boxPlaqs Nτ L) β (extendFree (freeCenterShiftEquiv Nτ L N 1 A)) =
                isoWeight (boxPlaqs Nτ L) β (extendFree A) :=
              Finset.prod_congr rfl fun p hp => by rw [plaqField_extendFree_centerShift 1 A hp]
            have hPhase : polyakovPhase (extendFree (freeCenterShiftEquiv Nτ L N 1 A)) x =
                polyakovPhase (centerShiftGlobal 1 (extendFree A)) x :=
              Finset.sum_congr rfl fun t _ =>
                extendFree_centerShift 1 A (mem_freeBoxLinks_time.mpr hx)
            have hP : polyakovLoop (extendFree (freeCenterShiftEquiv Nτ L N 1 A)) x =
                znChar N 1 * polyakovLoop (extendFree A) x := by
              rw [polyakovLoop, hPhase, ← polyakovLoop, polyakovLoop_centerShiftGlobal]
            dsimp only [f]; rw [hW, hP]; ring
        _ = ∑ A : FreeConfig Nτ L N, f A := Equiv.sum_comp (freeCenterShiftEquiv Nτ L N 1) f
    have hne : znChar N 1 - 1 ≠ 0 := sub_ne_zero.mpr (znChar_one_ne_one hN)
    exact mul_left_cancel₀ hne (by linear_combination hCov)
  simp [freeExpect, hNum]

/-- Center shift acting bijectively on `ColdConfig Nτ L N`. -/
def coldCenterShiftEquiv (Nτ L N : ℕ) [NeZero Nτ] (k : ZMod N) :
    ColdConfig Nτ L N ≃ ColdConfig Nτ L N where
  toFun A e := match e.1 with
    | .time t _ => A e + if t = 0 then k else 0
    | .space _ _ _ => A e
  invFun A e := match e.1 with
    | .time t _ => A e - if t = 0 then k else 0
    | .space _ _ _ => A e
  left_inv A := by funext ⟨e, he⟩; cases e <;> simp
  right_inv A := by funext ⟨e, he⟩; cases e <;> simp

lemma extendCold_centerShift {Nτ L N : ℕ} [NeZero Nτ] (k : ZMod N) (A : ColdConfig Nτ L N) :
    extendCold k (coldCenterShiftEquiv Nτ L N k A) = centerShiftGlobal k (extendCold 0 A) := by
  funext e; cases e with
  | time t x =>
    by_cases h : FTLink.time t x ∈ coldFreeLinks Nτ L
    · simp [extendCold, coldCenterShiftEquiv, centerShiftGlobal, h]
    · by_cases ht : t = 0
      · subst ht; simp [extendCold, centerShiftGlobal, h]
      · simp [extendCold, centerShiftGlobal, h, ht]
  | space t x i =>
    by_cases h : FTLink.space t x i ∈ coldFreeLinks Nτ L <;>
      simp [extendCold, coldCenterShiftEquiv, centerShiftGlobal, h]

lemma coldZ_eq_zero (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (β : ℝ) (k : ZMod N) :
    coldZ Nτ L N β k = coldZ Nτ L N β 0 := by
  unfold coldZ
  rw [← Equiv.sum_comp (coldCenterShiftEquiv Nτ L N k)]
  refine Finset.sum_congr rfl fun A _ => Finset.prod_congr rfl fun p _ => ?_
  rw [extendCold_centerShift, plaqField_centerShiftGlobal]

/-- **Exact Center Covariance of Cold-BC Polyakov Expectation:**
`⟨P(x)⟩_{B_L, ω_k} = ω^k ⟨P(x)⟩_{B_L, ω_0}` for every sector `k ∈ ZMod N`, site `x`, and `β`. -/
theorem coldExpect_polyakovLoop_sector {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    (β : ℝ) (k : ZMod N) (x : SpatialSite) :
    coldExpect Nτ L N β k (fun A => polyakovLoop A x) =
      znChar N k * coldExpect Nτ L N β 0 (fun A => polyakovLoop A x) := by
  unfold coldExpect
  rw [coldZ_eq_zero, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (coldCenterShiftEquiv Nτ L N k)
    (fun A => (isoWeight (boxPlaqs Nτ L) β (extendCold k A) : ℂ) * polyakovLoop (extendCold k A) x)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [extendCold_centerShift, polyakovLoop_centerShiftGlobal]
  have hW : isoWeight (boxPlaqs Nτ L) β (centerShiftGlobal k (extendCold 0 A)) =
      isoWeight (boxPlaqs Nτ L) β (extendCold 0 A) :=
    Finset.prod_congr rfl fun p _ => by rw [plaqField_centerShiftGlobal]
  rw [hW]; ring

/-- Charge conjugation `A ↦ -A` on `FreeConfig` proves `Im ⟨P(x) P(y)†⟩_{free} = 0`. -/
theorem freeExpect_polyakovTwoPt_im_eq_zero {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    (β : ℝ) (x y : SpatialSite) :
    (freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).im = 0 := by
  unfold freeExpect
  rw [Complex.div_ofReal_im]
  let f : FreeConfig Nτ L N → ℂ := fun A =>
    (isoWeight (boxPlaqs Nτ L) β (extendFree A) : ℂ) *
      (polyakovLoop (extendFree A) x * starRingEnd ℂ (polyakovLoop (extendFree A) y))
  suffices h : (∑ A : FreeConfig Nτ L N, f A).im = 0 by simp [f] at h ⊢; simp [h]
  have hConj : starRingEnd ℂ (∑ A : FreeConfig Nτ L N, f A) = ∑ A : FreeConfig Nτ L N, f A := by
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (FreeConfig Nτ L N)) (fun A => starRingEnd ℂ (f A))]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Equiv.neg_apply, f, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    have hNeg : extendFree (-A) = fun e => -extendFree A e := by
      funext e; by_cases h : e ∈ freeBoxLinks Nτ L <;> simp [extendFree, h]
    have hPlaq : ∀ p, plaqField (extendFree (-A)) p = -plaqField (extendFree A) p := fun p => by
      rw [hNeg]; cases p <;> simp [plaqField] <;> abel
    have hW : isoWeight (boxPlaqs Nτ L) β (extendFree (-A)) =
        isoWeight (boxPlaqs Nτ L) β (extendFree A) :=
      Finset.prod_congr rfl fun p _ => by rw [hPlaq, znPlaqWeight_neg]
    have hPhi : ∀ z, polyakovPhase (extendFree (-A)) z = -polyakovPhase (extendFree A) z := fun z => by
      simp [polyakovPhase, hNeg]
    rw [hW, polyakovLoop, polyakovLoop, hPhi, hPhi, znChar_neg, znChar_neg, Complex.conj_conj]
    rfl
  have hIm := congrArg Complex.im hConj; simp at hIm; rw [Complex.im_sum]; linarith

/-- Charge conjugation `A ↦ -A` on `ColdConfig` proves `Im ⟨P(x)⟩_{B_L, ω_0} = 0`. -/
theorem coldExpect_polyakovLoop_zero_im_eq_zero {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    (β : ℝ) (x : SpatialSite) :
    (coldExpect Nτ L N β 0 (fun A => polyakovLoop A x)).im = 0 := by
  unfold coldExpect
  rw [Complex.div_ofReal_im]
  let f : ColdConfig Nτ L N → ℂ := fun A =>
    (isoWeight (boxPlaqs Nτ L) β (extendCold 0 A) : ℂ) * polyakovLoop (extendCold 0 A) x
  suffices h : (∑ A : ColdConfig Nτ L N, f A).im = 0 by simp [f] at h ⊢; simp [h]
  have hConj : starRingEnd ℂ (∑ A : ColdConfig Nτ L N, f A) = ∑ A : ColdConfig Nτ L N, f A := by
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (ColdConfig Nτ L N)) (fun A => starRingEnd ℂ (f A))]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Equiv.neg_apply, f, map_mul, Complex.conj_ofReal]
    have hNeg : extendCold 0 (-A) = fun e => -extendCold 0 A e := by
      funext e; by_cases h : e ∈ coldFreeLinks Nτ L
      · simp [extendCold, h]
      · cases e <;> simp [extendCold, h]
    have hPlaq : ∀ p, plaqField (extendCold 0 (-A)) p = -plaqField (extendCold 0 A) p := fun p => by
      rw [hNeg]; cases p <;> simp [plaqField] <;> abel
    have hW : isoWeight (boxPlaqs Nτ L) β (extendCold 0 (-A)) =
        isoWeight (boxPlaqs Nτ L) β (extendCold 0 A) :=
      Finset.prod_congr rfl fun p _ => by rw [hPlaq, znPlaqWeight_neg]
    have hPhi : polyakovPhase (extendCold 0 (-A)) x = -polyakovPhase (extendCold 0 A) x := by
      simp [polyakovPhase, hNeg]
    rw [hW, polyakovLoop, hPhi, znChar_neg, Complex.conj_conj]; rfl
  have hIm := congrArg Complex.im hConj; simp at hIm; rw [Complex.im_sum]; linarith

end BoxModels

/-! ### 2. Periodic Spatial BC on `S¹_{N_τ} × (ZMod L)^3` -/

section PeriodicModel

/-- Spatial 3-torus site `(ZMod L)^3`. -/
abbrev TorusSite (L : ℕ) := Fin 3 → ZMod L

/-- Unit step `+e_i` on `(ZMod L)^3`. -/
def stepTorus {L : ℕ} (x : TorusSite L) (i : Fin 3) : TorusSite L :=
  Function.update x i (x i + 1)

/-- Directed links of `S¹_{N_τ} × (ZMod L)^3`. -/
inductive TorusLink (Nτ L : ℕ) : Type
  | time (t : ZMod Nτ) (x : TorusSite L) : TorusLink Nτ L
  | space (t : ZMod Nτ) (x : TorusSite L) (i : Fin 3) : TorusLink Nτ L
  deriving DecidableEq

/-- Elementary plaquettes of `S¹_{N_τ} × (ZMod L)^3`. -/
inductive TorusPlaq (Nτ L : ℕ) : Type
  | temp (t : ZMod Nτ) (x : TorusSite L) (i : Fin 3) : TorusPlaq Nτ L
  | space (t : ZMod Nτ) (x : TorusSite L) (pl : SpatialPlane) : TorusPlaq Nτ L
  deriving DecidableEq

/-- Equivalence identifying `TorusLink Nτ L` with a finite sum type. -/
def torusLinkEquiv (Nτ L : ℕ) :
    TorusLink Nτ L ≃ (ZMod Nτ × TorusSite L) ⊕ (ZMod Nτ × TorusSite L × Fin 3) where
  toFun
    | .time t x => Sum.inl (t, x)
    | .space t x i => Sum.inr (t, x, i)
  invFun
    | Sum.inl (t, x) => .time t x
    | Sum.inr (t, x, i) => .space t x i
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with ⟨t, x⟩ | ⟨t, x, i⟩ <;> rfl

/-- Equivalence identifying `TorusPlaq Nτ L` with a finite sum type. -/
def torusPlaqEquiv (Nτ L : ℕ) :
    TorusPlaq Nτ L ≃ (ZMod Nτ × TorusSite L × Fin 3) ⊕ (ZMod Nτ × TorusSite L × SpatialPlane) where
  toFun
    | .temp t x i => Sum.inl (t, x, i)
    | .space t x pl => Sum.inr (t, x, pl)
  invFun
    | Sum.inl (t, x, i) => .temp t x i
    | Sum.inr (t, x, pl) => .space t x pl
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨t, x, i⟩ | ⟨t, x, pl⟩ <;> rfl

instance instFintypeTorusLink (Nτ L : ℕ) [NeZero Nτ] [NeZero L] : Fintype (TorusLink Nτ L) :=
  Fintype.ofEquiv _ (torusLinkEquiv Nτ L).symm

instance instFintypeTorusPlaq (Nτ L : ℕ) [NeZero Nτ] [NeZero L] : Fintype (TorusPlaq Nτ L) :=
  Fintype.ofEquiv _ (torusPlaqEquiv Nτ L).symm

/-- Periodic-BC link configurations on `S¹_{N_τ} × (ZMod L)^3`. -/
abbrev TorusConfig (Nτ L N : ℕ) := TorusLink Nτ L → ZMod N

/-- Oriented plaquette field strength on `S¹_{N_τ} × (ZMod L)^3`. -/
def torusPlaqField {Nτ L N : ℕ} (A : TorusConfig Nτ L N) : TorusPlaq Nτ L → ZMod N
  | .temp t x i =>
      A (.time t x) + A (.space (t + 1) x i) - A (.time t (stepTorus x i)) - A (.space t x i)
  | .space t x pl =>
      A (.space t x pl.dir1) + A (.space t (stepTorus x pl.dir1) pl.dir2) -
        A (.space t (stepTorus x pl.dir2) pl.dir1) - A (.space t x pl.dir2)

/-- Polyakov loop phase on `S¹_{N_τ} × (ZMod L)^3`. -/
def torusPolyakovPhase {Nτ L N : ℕ} [NeZero Nτ] (A : TorusConfig Nτ L N) (x : TorusSite L) : ZMod N :=
  ∑ t : ZMod Nτ, A (.time t x)

/-- Polyakov loop on `S¹_{N_τ} × (ZMod L)^3`. -/
noncomputable def torusPolyakovLoop {Nτ L N : ℕ} [NeZero Nτ] (A : TorusConfig Nτ L N)
    (x : TorusSite L) : ℂ :=
  znChar N (torusPolyakovPhase A x)

/-- Periodic-BC Boltzmann weight on `S¹_{N_τ} × (ZMod L)^3`. -/
noncomputable def torusWeight {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (β : ℝ)
    (A : TorusConfig Nτ L N) : ℝ :=
  ∏ p : TorusPlaq Nτ L, znPlaqWeight N β (torusPlaqField A p)

lemma torusWeight_pos {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (β : ℝ) (A : TorusConfig Nτ L N) :
    0 < torusWeight β A :=
  Finset.prod_pos fun _ _ => znPlaqWeight_pos _ _ _

/-- Periodic-BC partition function on `S¹_{N_τ} × (ZMod L)^3`. -/
noncomputable def perZ (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] [NeZero N] (β : ℝ) : ℝ :=
  ∑ A : TorusConfig Nτ L N, torusWeight β A

lemma perZ_pos (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] [NeZero N] (β : ℝ) : 0 < perZ Nτ L N β :=
  Finset.sum_pos (fun A _ => torusWeight_pos β A) Finset.univ_nonempty

/-- Periodic-BC complex expectation on `S¹_{N_τ} × (ZMod L)^3`. -/
noncomputable def perExpect (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] [NeZero N] (β : ℝ)
    (F : TorusConfig Nτ L N → ℂ) : ℂ :=
  (∑ A : TorusConfig Nτ L N, (torusWeight β A : ℂ) * F A) / (perZ Nτ L N β : ℂ)

/-- Exact `ℤ_N` center shift on `TorusConfig Nτ L N`. -/
def torusCenterShiftEquiv (Nτ L N : ℕ) (k : ZMod N) :
    TorusConfig Nτ L N ≃ TorusConfig Nτ L N where
  toFun A
    | .time t x => A (.time t x) + if t = 0 then k else 0
    | .space t x i => A (.space t x i)
  invFun A
    | .time t x => A (.time t x) - if t = 0 then k else 0
    | .space t x i => A (.space t x i)
  left_inv A := by funext e; cases e <;> simp
  right_inv A := by funext e; cases e <;> simp

lemma torusPlaqField_centerShift {Nτ L N : ℕ} (k : ZMod N)
    (A : TorusConfig Nτ L N) (p : TorusPlaq Nτ L) :
    torusPlaqField (torusCenterShiftEquiv Nτ L N k A) p = torusPlaqField A p := by
  cases p with
  | temp t x i => simp only [torusPlaqField, torusCenterShiftEquiv, Equiv.coe_fn_mk]; abel
  | space t x pl => rfl

lemma torusPolyakovLoop_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (A : TorusConfig Nτ L N) (x : TorusSite L) :
    torusPolyakovLoop (torusCenterShiftEquiv Nτ L N k A) x =
      znChar N k * torusPolyakovLoop A x := by
  unfold torusPolyakovLoop torusPolyakovPhase
  simp only [torusCenterShiftEquiv, Equiv.coe_fn_mk, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [znChar_add, mul_comm]

/-- **Headline Theorem 1b (Exact Vanishing of `⟨P(x)⟩` in Every Periodic-BC Torus):**
For every `N_τ ≥ 1`, `N ≥ 2`, `L ≥ 1`, `x ∈ (ZMod L)^3`, and EVERY coupling `β : ℝ`,
the periodic-BC Polyakov-loop one-point expectation vanishes identically by exact `ℤ_N` center symmetry. -/
theorem perExpect_polyakovLoop_eq_zero {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (hN : 2 ≤ N) (β : ℝ) (x : TorusSite L) :
    perExpect Nτ L N β (fun A => torusPolyakovLoop A x) = 0 := by
  let f : TorusConfig Nτ L N → ℂ := fun A => (torusWeight β A : ℂ) * torusPolyakovLoop A x
  have hNum : ∑ A : TorusConfig Nτ L N, f A = 0 := by
    have hCov : znChar N 1 * ∑ A : TorusConfig Nτ L N, f A = ∑ A : TorusConfig Nτ L N, f A := by
      rw [Finset.mul_sum]
      calc ∑ A : TorusConfig Nτ L N, znChar N 1 * f A
          = ∑ A : TorusConfig Nτ L N, f (torusCenterShiftEquiv Nτ L N 1 A) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            have hW : torusWeight β (torusCenterShiftEquiv Nτ L N 1 A) = torusWeight β A :=
              Finset.prod_congr rfl fun p _ => by rw [torusPlaqField_centerShift]
            dsimp only [f]; rw [hW, torusPolyakovLoop_centerShift]; ring
        _ = ∑ A : TorusConfig Nτ L N, f A := Equiv.sum_comp (torusCenterShiftEquiv Nτ L N 1) f
    have hne : znChar N 1 - 1 ≠ 0 := sub_ne_zero.mpr (znChar_one_ne_one hN)
    exact mul_left_cancel₀ hne (by linear_combination hCov)
  simp [perExpect, f] at hNum ⊢; simp [hNum]

/-- Charge conjugation `A ↦ -A` on `TorusConfig` proves `Im ⟨P(x) P(y)†⟩_{per} = 0`. -/
theorem perExpect_polyakovTwoPt_im_eq_zero {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (β : ℝ) (x y : TorusSite L) :
    (perExpect Nτ L N β (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))).im = 0 := by
  unfold perExpect
  rw [Complex.div_ofReal_im]
  let f : TorusConfig Nτ L N → ℂ := fun A =>
    (torusWeight β A : ℂ) * (torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))
  suffices h : (∑ A : TorusConfig Nτ L N, f A).im = 0 by simp [f] at h ⊢; simp [h]
  have hConj : starRingEnd ℂ (∑ A : TorusConfig Nτ L N, f A) = ∑ A : TorusConfig Nτ L N, f A := by
    rw [map_sum, ← Equiv.sum_comp (Equiv.neg (TorusConfig Nτ L N)) (fun A => starRingEnd ℂ (f A))]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [Equiv.neg_apply, f, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    have hPlaq : ∀ p, torusPlaqField (-A) p = -torusPlaqField A p := fun p => by
      cases p <;> simp [torusPlaqField] <;> abel
    have hW : torusWeight β (-A) = torusWeight β A :=
      Finset.prod_congr rfl fun p _ => by rw [hPlaq, znPlaqWeight_neg]
    have hPhi : ∀ z, torusPolyakovPhase (-A) z = -torusPolyakovPhase A z := fun z => by
      simp [torusPolyakovPhase]
    rw [hW, torusPolyakovLoop, torusPolyakovLoop, hPhi, hPhi, znChar_neg, znChar_neg, Complex.conj_conj]
    rfl
  have hIm := congrArg Complex.im hConj; simp at hIm; rw [Complex.im_sum]; linarith

end PeriodicModel

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
