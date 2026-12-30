/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.FiniteTempModel
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.ZNGinibreCore

/-!
# Ginibre Coupling Monotonicity & Spatial-Plaquette Dropping for 4D Finite-Temp `ℤ_N` LGT

Applies `ZNGinibreCore` (`zn_expect_cos_mono_coupling`) to the 4D finite-temperature `ℤ_N`
(`N ≥ 2`, `N_τ ≥ 1`) Wilson lattice gauge theory (`FiniteTempModel`):

1. **Spatial-Plaquette Dropping (`β_s = 0` Lower Bounds):**
   Dropping spatial plaquettes (`β_s = 0`) monotonically decreases both
   `Re ⟨P(x) P(y)†⟩_{free}` (`freeExpect_polyakovTwoPt_re_ge_spatialZero`) and
   `Re ⟨P(x)⟩_{B_L, ω_0}` (`coldExpect_polyakovLoop_re_ge_spatialZero`), as well as
   `Re ⟨P(x) P(y)†⟩_{per, L}` relative to non-wrapping temporal-only plaquettes
   (`perExpect_polyakovTwoPt_re_ge_nonWrapTemp`).
2. **Coupling `β`-Monotonicity (`0 ≤ β₁ ≤ β₂`):**
   `freeExpect_polyakovTwoPt_re_mono_beta`, `coldExpect_polyakovLoop_zero_re_mono_beta`,
   `perExpect_polyakovTwoPt_re_mono_beta`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Filter

noncomputable section

/-! ### 1. Linear Incidence Forms for 4D Finite-Temperature Plaquettes & Polyakov Loops -/

section IncidenceForms

/-- Integer incidence coefficient of link `e` in plaquette `p` on `S¹_{N_τ} × ℤ³`
(valid for every `N_τ ≥ 1`, including `N_τ = 1`). -/
def plaqCoeff {Nτ : ℕ} (p : FTPlaq Nτ) (e : FTLink Nτ) : ℤ :=
  match p with
  | .temp t x i =>
      (if e = .time t x then 1 else 0) + (if e = .space (t + 1) x i then 1 else 0) -
        (if e = .time t (step3 x i) then 1 else 0) - (if e = .space t x i then 1 else 0)
  | .space t x pl =>
      (if e = .space t x pl.dir1 then 1 else 0) +
        (if e = .space t (step3 x pl.dir1) pl.dir2 then 1 else 0) -
        (if e = .space t (step3 x pl.dir2) pl.dir1 then 1 else 0) -
        (if e = .space t x pl.dir2 then 1 else 0)

/-- Integer incidence coefficient of link `e` in the Polyakov loop at site `x`. -/
def polyakovCoeff {Nτ : ℕ} (x : SpatialSite) (e : FTLink Nτ) : ℤ :=
  match e with
  | .time _ z => if z = x then 1 else 0
  | .space _ _ _ => 0

lemma sum_plaqCoeff_on_subset {Nτ N : ℕ} (E : Finset (FTLink Nτ)) (A : { e // e ∈ E } → ZMod N)
    (p : FTPlaq Nτ) :
    ∑ e : { e // e ∈ E }, (plaqCoeff p e.1 : ZMod N) * A e =
      plaqField (fun e => if h : e ∈ E then A ⟨e, h⟩ else 0) p := by
  have hSingle : ∀ e₀ : FTLink Nτ,
      ∑ e : { e // e ∈ E }, ((if e.1 = e₀ then (1 : ℤ) else 0 : ℤ) : ZMod N) * A e =
        if h : e₀ ∈ E then A ⟨e₀, h⟩ else 0 := fun e₀ => by
    by_cases h : e₀ ∈ E
    · rw [dif_pos h, Finset.sum_eq_single ⟨e₀, h⟩]
      · simp
      · intro e _ hne
        have h1 : e.1 ≠ e₀ := fun heq => hne (Subtype.ext heq)
        simp [h1]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rw [dif_neg h]
      exact Finset.sum_eq_zero fun e _ => by
        have h1 : e.1 ≠ e₀ := fun heq => h (heq ▸ e.2)
        simp [h1]
  cases p with
  | temp t x i =>
    simp only [plaqCoeff, plaqField, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hSingle]
  | space t x pl =>
    simp only [plaqCoeff, plaqField, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hSingle]

lemma sum_polyakovCoeff_on_subset {Nτ N : ℕ} [NeZero Nτ] (E : Finset (FTLink Nτ))
    (A : { e // e ∈ E } → ZMod N) (x : SpatialSite) :
    ∑ e : { e // e ∈ E }, (polyakovCoeff x e.1 : ZMod N) * A e =
      polyakovPhase (fun e => if h : e ∈ E then A ⟨e, h⟩ else 0) x := by
  unfold polyakovPhase
  have hEach : ∀ t : ZMod Nτ,
      (if h : FTLink.time t x ∈ E then A ⟨FTLink.time t x, h⟩ else 0) =
        ∑ e : { e // e ∈ E }, (if e.1 = FTLink.time t x then A e else 0) := fun t => by
    by_cases h : FTLink.time t x ∈ E
    · rw [dif_pos h, Finset.sum_eq_single ⟨FTLink.time t x, h⟩]
      · simp
      · intro e _ hne; simp [show e.1 ≠ FTLink.time t x from fun heq => hne (Subtype.ext heq)]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rw [dif_neg h]
      exact (Finset.sum_eq_zero fun e _ => by
        simp [show e.1 ≠ FTLink.time t x from fun heq => h (heq ▸ e.2)]).symm
  simp_rw [hEach]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases e with | mk e he =>
  cases e with
  | time t z =>
    by_cases hz : z = x
    · subst hz; simp [polyakovCoeff]
    · simp [polyakovCoeff, hz]
  | space t z i => simp [polyakovCoeff]

lemma extendCold_zero_eq_extendZero {Nτ L N : ℕ} [NeZero Nτ] (A : ColdConfig Nτ L N) :
    extendCold (0 : ZMod N) A = fun e => if h : e ∈ coldFreeLinks Nτ L then A ⟨e, h⟩ else 0 := by
  funext e; by_cases h : e ∈ coldFreeLinks Nτ L
  · simp [extendCold, h]
  · cases e <;> simp [extendCold, h]

/-- Anisotropic free-BC partition function on `S¹_{N_τ} × B_L`. -/
def freeAnisoZ (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (βt βs : ℝ) : ℝ :=
  ∑ A : FreeConfig Nτ L N, anisoWeight (boxPlaqs Nτ L) βt βs (extendFree A)

/-- Anisotropic free-BC complex expectation on `S¹_{N_τ} × B_L`. -/
def freeAnisoExpect (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (βt βs : ℝ)
    (F : (FTLink Nτ → ZMod N) → ℂ) : ℂ :=
  (∑ A : FreeConfig Nτ L N,
      (anisoWeight (boxPlaqs Nτ L) βt βs (extendFree A) : ℂ) * F (extendFree A)) /
    (freeAnisoZ Nτ L N βt βs : ℂ)

/-- Anisotropic cold-BC (`ω_0`) partition function on `S¹_{N_τ} × B_L`. -/
def coldAnisoZ (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (βt βs : ℝ) : ℝ :=
  ∑ A : ColdConfig Nτ L N, anisoWeight (boxPlaqs Nτ L) βt βs (extendCold 0 A)

/-- Anisotropic cold-BC (`ω_0`) complex expectation on `S¹_{N_τ} × B_L`. -/
def coldAnisoExpect (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (βt βs : ℝ)
    (F : (FTLink Nτ → ZMod N) → ℂ) : ℂ :=
  (∑ A : ColdConfig Nτ L N,
      (anisoWeight (boxPlaqs Nτ L) βt βs (extendCold 0 A) : ℂ) * F (extendCold 0 A)) /
    (coldAnisoZ Nτ L N βt βs : ℂ)

lemma freeAnisoExpect_re_polyakovTwoPt {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (βt βs : ℝ)
    (x y : SpatialSite) :
    (freeAnisoExpect Nτ L N βt βs
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re =
      (∑ A : FreeConfig Nτ L N,
          znCos N (polyakovPhase (extendFree A) x - polyakovPhase (extendFree A) y) *
            anisoWeight (boxPlaqs Nτ L) βt βs (extendFree A)) /
        freeAnisoZ Nτ L N βt βs := by
  unfold freeAnisoExpect
  rw [Complex.div_ofReal_re, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only [polyakovLoop]
  rw [← znChar_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, znChar_re, mul_comm]

lemma coldAnisoExpect_re_polyakovLoop {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (βt βs : ℝ)
    (x : SpatialSite) :
    (coldAnisoExpect Nτ L N βt βs (fun A => polyakovLoop A x)).re =
      (∑ A : ColdConfig Nτ L N,
          znCos N (polyakovPhase (extendCold 0 A) x) *
            anisoWeight (boxPlaqs Nτ L) βt βs (extendCold 0 A)) /
        coldAnisoZ Nτ L N βt βs := by
  unfold coldAnisoExpect
  rw [Complex.div_ofReal_re, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only [polyakovLoop]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, znChar_re, mul_comm]

end IncidenceForms

/-! ### 2. Spatial-Plaquette Dropping & Coupling `β`-Monotonicity -/

section CouplingMonotonicity

private lemma freeAniso_mono_general {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    {βt₁ βs₁ βt₂ βs₂ : ℝ} (ht1 : 0 ≤ βt₁) (hs1 : 0 ≤ βs₁) (ht : βt₁ ≤ βt₂) (hs : βs₁ ≤ βs₂)
    (x y : SpatialSite) :
    (freeAnisoExpect Nτ L N βt₁ βs₁
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re ≤
    (freeAnisoExpect Nτ L N βt₂ βs₂
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re := by
  rw [freeAnisoExpect_re_polyakovTwoPt, freeAnisoExpect_re_polyakovTwoPt]
  let J₁ : FTPlaq Nτ → ℝ | .temp _ _ _ => βt₁ | .space _ _ _ => βs₁
  let J₂ : FTPlaq Nτ → ℝ | .temp _ _ _ => βt₂ | .space _ _ _ => βs₂
  let c : FTPlaq Nτ → { e // e ∈ freeBoxLinks Nτ L } → ℤ := fun p e => plaqCoeff p e.1
  let k : { e // e ∈ freeBoxLinks Nτ L } → ℤ := fun e => polyakovCoeff x e.1 - polyakovCoeff y e.1
  have hW : ∀ (J : FTPlaq Nτ → ℝ) (A : FreeConfig Nτ L N),
      znFerroWeight N (boxPlaqs Nτ L) J c A =
        ∏ p ∈ boxPlaqs Nτ L, Real.exp (J p * znCos N (plaqField (extendFree A) p)) := fun J A =>
    Finset.prod_congr rfl fun p _ => by
      congr 2; exact congrArg (znCos N) (sum_plaqCoeff_on_subset (freeBoxLinks Nτ L) A p)
  have hk : ∀ A : FreeConfig Nτ L N,
      (∑ e : { e // e ∈ freeBoxLinks Nτ L }, (k e : ZMod N) * A e) =
        polyakovPhase (extendFree A) x - polyakovPhase (extendFree A) y := fun A => by
    simp only [k, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [sum_polyakovCoeff_on_subset, sum_polyakovCoeff_on_subset]; rfl
  have hG := zn_expect_cos_mono_coupling N (boxPlaqs Nτ L) (J₁ := J₁) (J₂ := J₂)
    (fun p _ => by cases p <;> assumption) (fun p _ => by cases p <;> assumption) c k
  simp_rw [hk, hW] at hG
  exact hG

/-- **Spatial-Plaquette Dropping (Free BC):** setting `β_s = 0` decreases `Re ⟨P(x) P(y)†⟩_{free}`. -/
theorem freeExpect_polyakovTwoPt_re_ge_spatialZero {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (x y : SpatialSite) :
    (freeAnisoExpect Nτ L N β 0
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re ≤
    (freeExpect Nτ L N β
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re :=
  freeAniso_mono_general hβ (le_refl 0) (le_refl β) hβ x y

/-- **Coupling `β`-Monotonicity (Free BC):** `0 ≤ β₁ ≤ β₂` increases `Re ⟨P(x) P(y)†⟩_{free}`. -/
theorem freeExpect_polyakovTwoPt_re_mono_beta {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (hle : β₁ ≤ β₂) (x y : SpatialSite) :
    (freeExpect Nτ L N β₁
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re ≤
    (freeExpect Nτ L N β₂
        (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re :=
  freeAniso_mono_general h1 h1 hle hle x y

private lemma coldAniso_mono_general {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    {βt₁ βs₁ βt₂ βs₂ : ℝ} (ht1 : 0 ≤ βt₁) (hs1 : 0 ≤ βs₁) (ht : βt₁ ≤ βt₂) (hs : βs₁ ≤ βs₂)
    (x : SpatialSite) :
    (coldAnisoExpect Nτ L N βt₁ βs₁ (fun A => polyakovLoop A x)).re ≤
    (coldAnisoExpect Nτ L N βt₂ βs₂ (fun A => polyakovLoop A x)).re := by
  rw [coldAnisoExpect_re_polyakovLoop, coldAnisoExpect_re_polyakovLoop]
  let J₁ : FTPlaq Nτ → ℝ | .temp _ _ _ => βt₁ | .space _ _ _ => βs₁
  let J₂ : FTPlaq Nτ → ℝ | .temp _ _ _ => βt₂ | .space _ _ _ => βs₂
  let c : FTPlaq Nτ → { e // e ∈ coldFreeLinks Nτ L } → ℤ := fun p e => plaqCoeff p e.1
  let k : { e // e ∈ coldFreeLinks Nτ L } → ℤ := fun e => polyakovCoeff x e.1
  have hW : ∀ (J : FTPlaq Nτ → ℝ) (A : ColdConfig Nτ L N),
      znFerroWeight N (boxPlaqs Nτ L) J c A =
        ∏ p ∈ boxPlaqs Nτ L, Real.exp (J p * znCos N (plaqField (extendCold 0 A) p)) := fun J A =>
    Finset.prod_congr rfl fun p _ => by
      congr 2; rw [extendCold_zero_eq_extendZero]
      exact congrArg (znCos N) (sum_plaqCoeff_on_subset (coldFreeLinks Nτ L) A p)
  have hk : ∀ A : ColdConfig Nτ L N,
      (∑ e : { e // e ∈ coldFreeLinks Nτ L }, (k e : ZMod N) * A e) =
        polyakovPhase (extendCold 0 A) x := fun A => by
    rw [extendCold_zero_eq_extendZero]; exact sum_polyakovCoeff_on_subset (coldFreeLinks Nτ L) A x
  have hG := zn_expect_cos_mono_coupling N (boxPlaqs Nτ L) (J₁ := J₁) (J₂ := J₂)
    (fun p _ => by cases p <;> assumption) (fun p _ => by cases p <;> assumption) c k
  simp_rw [hk, hW] at hG
  exact hG

/-- **Spatial-Plaquette Dropping (Cold BC `ω_0`):** setting `β_s = 0` decreases `Re ⟨P(x)⟩_{B_L, ω_0}`. -/
theorem coldExpect_polyakovLoop_re_ge_spatialZero {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (x : SpatialSite) :
    (coldAnisoExpect Nτ L N β 0 (fun A => polyakovLoop A x)).re ≤
    (coldExpect Nτ L N β 0 (fun A => polyakovLoop A x)).re :=
  coldAniso_mono_general hβ (le_refl 0) (le_refl β) hβ x

/-- **Coupling `β`-Monotonicity (Cold BC `ω_0`):** `0 ≤ β₁ ≤ β₂` increases `Re ⟨P(x)⟩_{B_L, ω_0}`. -/
theorem coldExpect_polyakovLoop_zero_re_mono_beta {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (hle : β₁ ≤ β₂) (x : SpatialSite) :
    (coldExpect Nτ L N β₁ 0 (fun A => polyakovLoop A x)).re ≤
    (coldExpect Nτ L N β₂ 0 (fun A => polyakovLoop A x)).re :=
  coldAniso_mono_general h1 h1 hle hle x

end CouplingMonotonicity

/-! ### 3. Periodic Torus Non-Wrapping Reduction & `β`-Monotonicity -/

section PeriodicMonotonicity

/-- Integer incidence coefficient of torus link `e` in torus plaquette `p`. -/
def torusPlaqCoeff {Nτ L : ℕ} (p : TorusPlaq Nτ L) (e : TorusLink Nτ L) : ℤ :=
  match p with
  | .temp t x i =>
      (if e = .time t x then 1 else 0) + (if e = .space (t + 1) x i then 1 else 0) -
        (if e = .time t (stepTorus x i) then 1 else 0) - (if e = .space t x i then 1 else 0)
  | .space t x pl =>
      (if e = .space t x pl.dir1 then 1 else 0) +
        (if e = .space t (stepTorus x pl.dir1) pl.dir2 then 1 else 0) -
        (if e = .space t (stepTorus x pl.dir2) pl.dir1 then 1 else 0) -
        (if e = .space t x pl.dir2 then 1 else 0)

/-- Integer incidence coefficient of torus link `e` in the Polyakov loop at torus site `x`. -/
def torusPolyakovCoeff {Nτ L : ℕ} (x : TorusSite L) (e : TorusLink Nτ L) : ℤ :=
  match e with
  | .time _ z => if z = x then 1 else 0
  | .space _ _ _ => 0

lemma sum_torusPlaqCoeff {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (A : TorusConfig Nτ L N) (p : TorusPlaq Nτ L) :
    ∑ e : TorusLink Nτ L, (torusPlaqCoeff p e : ZMod N) * A e = torusPlaqField A p := by
  have hS : ∀ e₀ : TorusLink Nτ L,
      ∑ e : TorusLink Nτ L, ((if e = e₀ then (1 : ℤ) else 0 : ℤ) : ZMod N) * A e = A e₀ := fun e₀ => by
    rw [Finset.sum_eq_single e₀]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  cases p with
  | temp t x i =>
    simp only [torusPlaqCoeff, torusPlaqField, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hS]
  | space t x pl =>
    simp only [torusPlaqCoeff, torusPlaqField, Int.cast_sub, Int.cast_add, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, hS]

lemma sum_torusPolyakovCoeff {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (A : TorusConfig Nτ L N) (x : TorusSite L) :
    ∑ e : TorusLink Nτ L, (torusPolyakovCoeff x e : ZMod N) * A e = torusPolyakovPhase A x := by
  unfold torusPolyakovPhase
  have hEach : ∀ t : ZMod Nτ, A (.time t x) =
      ∑ e : TorusLink Nτ L, if e = .time t x then A e else 0 := fun t => by
    rw [Finset.sum_eq_single (.time t x)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hEach]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases e with
  | time t z =>
    by_cases hz : z = x
    · subst hz; simp [torusPolyakovCoeff]
    · simp [torusPolyakovCoeff, hz]
  | space t z i => simp [torusPolyakovCoeff]

/-- Non-wrapping temporal plaquettes on `S¹_{N_τ} × (ZMod L)^3` (identifying `[0, L)^3` inside `(ZMod L)^3`). -/
def nonWrapTempPlaqs (Nτ L : ℕ) [NeZero Nτ] [NeZero L] : Finset (TorusPlaq Nτ L) := by
  classical
  exact Finset.univ.filter fun p => match p with
    | .temp _ x i => (x i).val + 1 < L
    | .space _ _ _ => False

/-- Non-wrapping temporal-only weight on `S¹_{N_τ} × (ZMod L)^3`. -/
def torusNonWrapTempWeight {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (β : ℝ)
    (A : TorusConfig Nτ L N) : ℝ :=
  ∏ p ∈ nonWrapTempPlaqs Nτ L, znPlaqWeight N β (torusPlaqField A p)

/-- **Periodic-BC Non-Wrapping Temporal-Only Lower Bound:**
dropping all spatial plaquettes and all spatial wrap-around temporal plaquettes monotonically
decreases `Re ⟨P(x) P(y)†⟩_{per, L}` for all `β ≥ 0`. -/
theorem perExpect_polyakovTwoPt_re_ge_nonWrapTemp {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (x y : TorusSite L) :
    (∑ A : TorusConfig Nτ L N,
        znCos N (torusPolyakovPhase A x - torusPolyakovPhase A y) * torusNonWrapTempWeight β A) /
      (∑ A : TorusConfig Nτ L N, torusNonWrapTempWeight β A) ≤
    (perExpect Nτ L N β
        (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))).re := by
  let J₁ : TorusPlaq Nτ L → ℝ := fun p => if p ∈ nonWrapTempPlaqs Nτ L then β else 0
  let J₂ : TorusPlaq Nτ L → ℝ := fun _ => β
  let k : TorusLink Nτ L → ℤ := fun e => torusPolyakovCoeff x e - torusPolyakovCoeff y e
  have hk : ∀ A : TorusConfig Nτ L N,
      (∑ e : TorusLink Nτ L, (k e : ZMod N) * A e) =
        torusPolyakovPhase A x - torusPolyakovPhase A y := fun A => by
    simp only [k, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_torusPolyakovCoeff]
  have hW1 : ∀ A : TorusConfig Nτ L N,
      znFerroWeight N Finset.univ J₁ torusPlaqCoeff A = torusNonWrapTempWeight β A := fun A => by
    unfold znFerroWeight torusNonWrapTempWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p => p ∈ nonWrapTempPlaqs Nτ L)]
    have hRest : ∏ p ∈ Finset.univ.filter (fun p => p ∉ nonWrapTempPlaqs Nτ L),
        Real.exp (J₁ p * znCos N (∑ i, (torusPlaqCoeff p i : ZMod N) * A i)) = 1 :=
      Finset.prod_eq_one fun p hp => by simp [J₁, (Finset.mem_filter.mp hp).2]
    rw [hRest, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.prod_congr rfl fun p hp => by simp [J₁, hp, znPlaqWeight, sum_torusPlaqCoeff]
  have hW2 : ∀ A : TorusConfig Nτ L N,
      znFerroWeight N Finset.univ J₂ torusPlaqCoeff A = torusWeight β A := fun A =>
    Finset.prod_congr rfl fun p _ => by simp [J₂, znPlaqWeight, sum_torusPlaqCoeff]
  have hG := zn_expect_cos_mono_coupling N (Finset.univ : Finset (TorusPlaq Nτ L))
    (J₁ := J₁) (J₂ := J₂)
    (fun p _ => by dsimp only [J₁]; split_ifs <;> linarith)
    (fun p _ => by dsimp only [J₁, J₂]; split_ifs <;> linarith) torusPlaqCoeff k
  simp_rw [hk, hW1, hW2] at hG
  refine hG.trans_eq ?_
  unfold perExpect perZ
  rw [Complex.div_ofReal_re, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun A _ => ?_
  dsimp only [torusPolyakovLoop]
  rw [← znChar_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, znChar_re, mul_comm]

/-- **Coupling `β`-Monotonicity (Periodic BC):** `0 ≤ β₁ ≤ β₂` increases `Re ⟨P(x) P(y)†⟩_{per}`. -/
theorem perExpect_polyakovTwoPt_re_mono_beta {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    {β₁ β₂ : ℝ} (h1 : 0 ≤ β₁) (hle : β₁ ≤ β₂) (x y : TorusSite L) :
    (perExpect Nτ L N β₁
        (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))).re ≤
    (perExpect Nτ L N β₂
        (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))).re := by
  let k : TorusLink Nτ L → ℤ := fun e => torusPolyakovCoeff x e - torusPolyakovCoeff y e
  have hk : ∀ A : TorusConfig Nτ L N,
      (∑ e : TorusLink Nτ L, (k e : ZMod N) * A e) =
        torusPolyakovPhase A x - torusPolyakovPhase A y := fun A => by
    simp only [k, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_torusPolyakovCoeff]
  have hW : ∀ (β : ℝ) (A : TorusConfig Nτ L N),
      znFerroWeight N Finset.univ (fun _ => β) torusPlaqCoeff A = torusWeight β A := fun β A =>
    Finset.prod_congr rfl fun p _ => by simp [znPlaqWeight, sum_torusPlaqCoeff]
  have hRe : ∀ β : ℝ,
      (perExpect Nτ L N β
        (fun A => torusPolyakovLoop A x * starRingEnd ℂ (torusPolyakovLoop A y))).re =
      (∑ A : TorusConfig Nτ L N,
          znCos N (torusPolyakovPhase A x - torusPolyakovPhase A y) * torusWeight β A) /
        (∑ A : TorusConfig Nτ L N, torusWeight β A) := fun β => by
    unfold perExpect perZ; rw [Complex.div_ofReal_re, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only [torusPolyakovLoop]
    rw [← znChar_sub, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, znChar_re, mul_comm]
  rw [hRe β₁, hRe β₂]
  have hG := zn_expect_cos_mono_coupling N (Finset.univ : Finset (TorusPlaq Nτ L))
    (J₁ := fun _ => β₁) (J₂ := fun _ => β₂) (fun _ _ => h1) (fun _ _ => hle) torusPlaqCoeff k
  simpa only [hk, hW] using hG

end PeriodicMonotonicity

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
