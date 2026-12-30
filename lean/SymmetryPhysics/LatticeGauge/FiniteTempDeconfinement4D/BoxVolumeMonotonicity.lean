/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.ZNGinibreMonotonicity

/-!
# Shifted-Box Volume Monotonicity for Free-BC and Cold-BC 4D Finite-Temp `ℤ_N` LGT

Establishes the exact Ginibre box-inclusion monotonicity inequalities under spatial shifts
`B_{L₁} + a ⊆ B_{L₂}`:
1. `freeExpect_polyakovTwoPt_re_mono_shift` & `freeExpect_polyakovTwoPt_re_mono_L`:
   increasing the free-BC box increases `Re ⟨P(x) P(y)†⟩_{B_L, free}`.
2. `coldExpect_polyakovLoop_zero_re_anti_shift` & `coldExpect_polyakovLoop_zero_re_anti_L`:
   increasing the cold-BC (`ω_0`) box decreases `Re ⟨P(x)⟩_{B_L, ω_0}`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real

noncomputable section

/-- Spatial translation by `a ∈ ℤ³` on links. -/
def shiftLink {Nτ : ℕ} (a : SpatialSite) : FTLink Nτ → FTLink Nτ
  | .time t x => .time t (x + a)
  | .space t x i => .space t (x + a) i

/-- Spatial translation by `a ∈ ℤ³` on plaquettes. -/
def shiftPlaq {Nτ : ℕ} (a : SpatialSite) : FTPlaq Nτ → FTPlaq Nτ
  | .temp t x i => .temp t (x + a) i
  | .space t x pl => .space t (x + a) pl

lemma step3_add (x a : SpatialSite) (i : Fin 3) : step3 (x + a) i = step3 x i + a := by
  funext j; by_cases h : j = i <;> simp [step3, h]; ring

lemma plaqField_shift {Nτ N : ℕ} (a : SpatialSite) (A : FTLink Nτ → ZMod N) (p : FTPlaq Nτ) :
    plaqField (fun e => A (shiftLink a e)) p = plaqField A (shiftPlaq a p) := by
  cases p with
  | temp t x i => simp [plaqField, shiftLink, shiftPlaq, step3_add]
  | space t x pl => simp [plaqField, shiftLink, shiftPlaq, step3_add]

lemma shiftLink_add {Nτ : ℕ} (a b : SpatialSite) (e : FTLink Nτ) :
    shiftLink a (shiftLink b e) = shiftLink (b + a) e := by
  cases e <;> simp [shiftLink, add_assoc]

lemma shiftLink_neg_cancel {Nτ : ℕ} (a : SpatialSite) (e : FTLink Nτ) :
    shiftLink (-a) (shiftLink a e) = e := by
  cases e <;> simp [shiftLink]

lemma shiftLink_cancel_neg {Nτ : ℕ} (a : SpatialSite) (e : FTLink Nτ) :
    shiftLink a (shiftLink (-a) e) = e := by
  cases e <;> simp [shiftLink]

lemma shiftLink_inj {Nτ : ℕ} (a : SpatialSite) : Function.Injective (shiftLink (Nτ := Nτ) a) := by
  intro e₁ e₂ h; cases e₁ <;> cases e₂ <;> simp only [shiftLink, FTLink.time.injEq, FTLink.space.injEq,
    reduceCtorEq] at h
  · rcases h with ⟨rfl, hx⟩; exact congrArg _ (add_right_cancel hx)
  · rcases h with ⟨rfl, hx, rfl⟩; rw [add_right_cancel hx]

lemma shiftPlaq_inj {Nτ : ℕ} (a : SpatialSite) : Function.Injective (shiftPlaq (Nτ := Nτ) a) := by
  intro p₁ p₂ h; cases p₁ <;> cases p₂ <;> simp only [shiftPlaq, FTPlaq.temp.injEq, FTPlaq.space.injEq,
    reduceCtorEq] at h
  · rcases h with ⟨rfl, hx, rfl⟩; rw [add_right_cancel hx]
  · rcases h with ⟨rfl, hx, rfl⟩; rw [add_right_cancel hx]

lemma linfDist3_zero_coord (a : SpatialSite) (i : Fin 3) :
    -(linfDist3 a 0 : ℤ) ≤ a i ∧ a i ≤ (linfDist3 a 0 : ℤ) := by
  have h1 : (a i - (0 : SpatialSite) i).natAbs ≤ linfDist3 a 0 :=
    linfDist3_le_iff.mp (le_refl (linfDist3 a 0)) i
  simp only [Pi.zero_apply, sub_zero] at h1
  omega

lemma mem_spatialBox_of_linfDist3_le {x : SpatialSite} {L : ℕ} (h : linfDist3 x 0 ≤ L) :
    x ∈ spatialBox L :=
  mem_spatialBox_iff.mpr fun i => by have := linfDist3_zero_coord x i; omega

lemma linfDist3_neg_zero (a : SpatialSite) : linfDist3 (-a) 0 = linfDist3 a 0 := by
  unfold linfDist3
  refine Finset.sup_congr rfl fun i _ => ?_
  simp [Pi.neg_apply]

lemma add_mem_spatialBox {L₁ L₂ : ℕ} {a x : SpatialSite} (hL : L₁ + linfDist3 a 0 ≤ L₂)
    (hx : x ∈ spatialBox L₁) : x + a ∈ spatialBox L₂ :=
  mem_spatialBox_iff.mpr fun i => by
    have hx1 := mem_spatialBox_iff.mp hx i; have ha1 := linfDist3_zero_coord a i
    simp only [Pi.add_apply]; omega

lemma add_mem_spatialBoxInt {L₁ L₂ : ℕ} {a x : SpatialSite} (hL : L₁ + linfDist3 a 0 ≤ L₂)
    (hx : x ∈ spatialBoxInt L₁) : x + a ∈ spatialBoxInt L₂ :=
  mem_spatialBoxInt_iff.mpr fun i => by
    have hx1 := mem_spatialBoxInt_iff.mp hx i; have ha1 := linfDist3_zero_coord a i
    simp only [Pi.add_apply]; omega

lemma shiftLink_mem_freeBoxLinks {Nτ L₁ L₂ : ℕ} [NeZero Nτ] {a : SpatialSite}
    (hL : L₁ + linfDist3 a 0 ≤ L₂) {e : FTLink Nτ} (he : e ∈ freeBoxLinks Nτ L₁) :
    shiftLink a e ∈ freeBoxLinks Nτ L₂ := by
  cases e with
  | time t x => exact mem_freeBoxLinks_time.mpr (add_mem_spatialBox hL (mem_freeBoxLinks_time.mp he))
  | space t x i =>
    rcases mem_freeBoxLinks_space.mp he with ⟨h1, h2⟩
    exact mem_freeBoxLinks_space.mpr ⟨add_mem_spatialBox hL h1, step3_add x a i ▸ add_mem_spatialBox hL h2⟩

lemma shiftLink_mem_coldFreeLinks {Nτ L₁ L₂ : ℕ} [NeZero Nτ] {a : SpatialSite}
    (hL : L₁ + linfDist3 a 0 ≤ L₂) {e : FTLink Nτ} (he : e ∈ coldFreeLinks Nτ L₁) :
    shiftLink a e ∈ coldFreeLinks Nτ L₂ := by
  cases e with
  | time t x => exact mem_coldFreeLinks_time.mpr (add_mem_spatialBoxInt hL (mem_coldFreeLinks_time.mp he))
  | space t x i =>
    rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, h3⟩
    exact mem_coldFreeLinks_space.mpr ⟨add_mem_spatialBox hL h1, step3_add x a i ▸ add_mem_spatialBox hL h2,
      h3.elim (fun h => Or.inl (add_mem_spatialBoxInt hL h))
        (fun h => Or.inr (step3_add x a i ▸ add_mem_spatialBoxInt hL h))⟩

lemma shiftPlaq_mem_boxPlaqs {Nτ L₁ L₂ : ℕ} [NeZero Nτ] {a : SpatialSite}
    (hL : L₁ + linfDist3 a 0 ≤ L₂) {p : FTPlaq Nτ} (hp : p ∈ boxPlaqs Nτ L₁) :
    shiftPlaq a p ∈ boxPlaqs Nτ L₂ := by
  cases p with
  | temp t x i =>
    rcases mem_boxPlaqs_temp.mp hp with ⟨h1, h2⟩
    exact mem_boxPlaqs_temp.mpr ⟨add_mem_spatialBox hL h1, step3_add x a i ▸ add_mem_spatialBox hL h2⟩
  | space t x pl =>
    rcases mem_boxPlaqs_space.mp hp with ⟨h1, h2, h3, h4⟩
    exact mem_boxPlaqs_space.mpr ⟨add_mem_spatialBox hL h1, step3_add x a pl.dir1 ▸ add_mem_spatialBox hL h2,
      step3_add x a pl.dir2 ▸ add_mem_spatialBox hL h3,
      by rw [step3_add, step3_add]; exact add_mem_spatialBox hL h4⟩

/-- **Shifted-Box Free-BC Monotonicity:** whenever `B_{L₁} + a ⊆ B_{L₂}`,
`Re ⟨P(x) P(y)†⟩_{B_{L₁}, free} ≤ Re ⟨P(x + a) P(y + a)†⟩_{B_{L₂}, free}`. -/
theorem freeExpect_polyakovTwoPt_re_mono_shift {Nτ L₁ L₂ N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) {a : SpatialSite} (hL : L₁ + linfDist3 a 0 ≤ L₂)
    {x y : SpatialSite} (hx : x ∈ spatialBox L₁) (hy : y ∈ spatialBox L₁) :
    (freeExpect Nτ L₁ N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re ≤
    (freeExpect Nτ L₂ N β
        (fun A => polyakovLoop A (x + a) * starRingEnd ℂ (polyakovLoop A (y + a)))).re := by
  let P₁ : Finset (FTPlaq Nτ) := (boxPlaqs Nτ L₁).image (shiftPlaq a)
  have hP₁Sub : P₁ ⊆ boxPlaqs Nτ L₂ := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact shiftPlaq_mem_boxPlaqs hL hp
  let J₁ : FTPlaq Nτ → ℝ := fun p => if p ∈ P₁ then β else 0
  let J₂ : FTPlaq Nτ → ℝ := fun _ => β
  let c : FTPlaq Nτ → { e // e ∈ freeBoxLinks Nτ L₂ } → ℤ := fun p e => plaqCoeff p e.1
  let k : { e // e ∈ freeBoxLinks Nτ L₂ } → ℤ :=
    fun e => polyakovCoeff (x + a) e.1 - polyakovCoeff (y + a) e.1
  have hG := zn_expect_cos_mono_coupling N (boxPlaqs Nτ L₂) (J₁ := J₁) (J₂ := J₂)
    (fun p _ => by dsimp only [J₁]; split_ifs <;> linarith)
    (fun p _ => by dsimp only [J₁, J₂]; split_ifs <;> linarith) c k
  have hk : ∀ A : FreeConfig Nτ L₂ N,
      (∑ e : { e // e ∈ freeBoxLinks Nτ L₂ }, (k e : ZMod N) * A e) =
        polyakovPhase (extendFree A) (x + a) - polyakovPhase (extendFree A) (y + a) := fun A => by
    simp only [k, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_polyakovCoeff_on_subset]; rfl
  have hW2 : ∀ A : FreeConfig Nτ L₂ N,
      znFerroWeight N (boxPlaqs Nτ L₂) J₂ c A = isoWeight (boxPlaqs Nτ L₂) β (extendFree A) := fun A =>
    Finset.prod_congr rfl fun p _ => by
      have hS := sum_plaqCoeff_on_subset (freeBoxLinks Nτ L₂) A p
      cases p <;> (simp only [J₂, c, znPlaqWeight, hS]; rfl)
  have hW1 : ∀ A : FreeConfig Nτ L₂ N,
      znFerroWeight N (boxPlaqs Nτ L₂) J₁ c A = isoWeight P₁ β (extendFree A) := fun A => by
    unfold znFerroWeight isoWeight anisoWeight
    rw [← Finset.prod_filter_mul_prod_filter_not (boxPlaqs Nτ L₂) (fun p => p ∈ P₁)]
    have hRest : ∏ p ∈ (boxPlaqs Nτ L₂).filter (fun p => p ∉ P₁),
        Real.exp (J₁ p * znCos N (∑ i, (c p i : ZMod N) * A i)) = 1 :=
      Finset.prod_eq_one fun p hp => by simp [J₁, (Finset.mem_filter.mp hp).2]
    rw [hRest, mul_one, show (boxPlaqs Nτ L₂).filter (fun p => p ∈ P₁) = P₁ by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hP₁Sub h, h⟩⟩]
    refine Finset.prod_congr rfl fun p hp => by
      have hS := sum_plaqCoeff_on_subset (freeBoxLinks Nτ L₂) A p
      cases p <;> (simp only [J₁, hp, ↓reduceIte, c, znPlaqWeight, hS]; rfl)
  simp_rw [hk, hW1, hW2] at hG
  let E₁ : Finset (FTLink Nτ) := (freeBoxLinks Nτ L₁).image (shiftLink a)
  let Scomp := { e : { e // e ∈ freeBoxLinks Nτ L₂ } // e.1 ∉ E₁ }
  let eSplit : (FreeConfig Nτ L₁ N × (Scomp → ZMod N)) ≃ FreeConfig Nτ L₂ N :=
    { toFun := fun p e =>
        if h : e.1 ∈ E₁ then
          p.1 ⟨shiftLink (-a) e.1, by
            rcases Finset.mem_image.mp h with ⟨e₀, he₀, heq⟩
            rwa [← heq, shiftLink_neg_cancel]⟩
        else p.2 ⟨e, h⟩
      invFun := fun A =>
        (fun e => A ⟨shiftLink a e.1, shiftLink_mem_freeBoxLinks hL e.2⟩, fun e => A e.1)
      left_inv := fun ⟨A₁, A₂⟩ => Prod.ext
        (funext fun ⟨e, he⟩ => by
          have hm : shiftLink a e ∈ E₁ := Finset.mem_image.mpr ⟨e, he, rfl⟩
          simp only [dif_pos hm]; congr 1; exact Subtype.ext (shiftLink_neg_cancel a e))
        (funext fun ⟨e, he⟩ => by simp [he])
      right_inv := fun A => funext fun ⟨e, he⟩ => by
        by_cases hm : e ∈ E₁
        · simp only [dif_pos hm]; congr 1; exact Subtype.ext (shiftLink_cancel_neg a e)
        · simp [hm] }
  have hFactor : ∀ (A₁ : FreeConfig Nτ L₁ N) (A₂ : Scomp → ZMod N),
      isoWeight P₁ β (extendFree (eSplit (A₁, A₂))) = isoWeight (boxPlaqs Nτ L₁) β (extendFree A₁) ∧
      polyakovPhase (extendFree (eSplit (A₁, A₂))) (x + a) -
          polyakovPhase (extendFree (eSplit (A₁, A₂))) (y + a) =
        polyakovPhase (extendFree A₁) x - polyakovPhase (extendFree A₁) y := fun A₁ A₂ => by
    have hOnE : ∀ e ∈ freeBoxLinks Nτ L₁,
        extendFree (eSplit (A₁, A₂)) (shiftLink a e) = extendFree A₁ e := fun e he => by
      have h2 := shiftLink_mem_freeBoxLinks hL he
      have hm : shiftLink a e ∈ E₁ := Finset.mem_image.mpr ⟨e, he, rfl⟩
      simp only [extendFree, dif_pos h2, dif_pos he, eSplit, Equiv.coe_fn_mk, dif_pos hm]
      congr 1; exact Subtype.ext (shiftLink_neg_cancel a e)
    refine ⟨?_, ?_⟩
    · unfold isoWeight anisoWeight
      rw [Finset.prod_image (fun _ _ _ _ h => shiftPlaq_inj a h)]
      refine Finset.prod_congr rfl fun p hp => ?_
      cases p with
      | temp t z i =>
        rcases mem_boxPlaqs_temp.mp hp with ⟨h1, h2⟩
        simp only [shiftPlaq, plaqField]; rw [step3_add z a i]
        change znPlaqWeight N β (extendFree (eSplit (A₁, A₂)) (shiftLink a (.time t z)) +
          extendFree (eSplit (A₁, A₂)) (shiftLink a (.space (t + 1) z i)) -
          extendFree (eSplit (A₁, A₂)) (shiftLink a (.time t (step3 z i))) -
          extendFree (eSplit (A₁, A₂)) (shiftLink a (.space t z i))) =
          znPlaqWeight N β (extendFree A₁ (.time t z) + extendFree A₁ (.space (t + 1) z i) -
            extendFree A₁ (.time t (step3 z i)) - extendFree A₁ (.space t z i))
        rw [hOnE _ (mem_freeBoxLinks_time.mpr h1), hOnE _ (mem_freeBoxLinks_space.mpr ⟨h1, h2⟩),
          hOnE _ (mem_freeBoxLinks_time.mpr h2), hOnE _ (mem_freeBoxLinks_space.mpr ⟨h1, h2⟩)]
      | space t z pl =>
        rcases mem_boxPlaqs_space.mp hp with ⟨h1, h2, h3, h4⟩
        simp only [shiftPlaq, plaqField]; rw [step3_add z a pl.dir1, step3_add z a pl.dir2]
        change znPlaqWeight N β (extendFree (eSplit (A₁, A₂)) (shiftLink a (.space t z pl.dir1)) +
          extendFree (eSplit (A₁, A₂)) (shiftLink a (.space t (step3 z pl.dir1) pl.dir2)) -
          extendFree (eSplit (A₁, A₂)) (shiftLink a (.space t (step3 z pl.dir2) pl.dir1)) -
          extendFree (eSplit (A₁, A₂)) (shiftLink a (.space t z pl.dir2))) =
          znPlaqWeight N β (extendFree A₁ (.space t z pl.dir1) +
            extendFree A₁ (.space t (step3 z pl.dir1) pl.dir2) -
            extendFree A₁ (.space t (step3 z pl.dir2) pl.dir1) -
            extendFree A₁ (.space t z pl.dir2))
        rw [hOnE _ (mem_freeBoxLinks_space.mpr ⟨h1, h2⟩),
          hOnE _ (mem_freeBoxLinks_space.mpr ⟨h2, h4⟩),
          hOnE _ (mem_freeBoxLinks_space.mpr ⟨h3, step3_comm z pl.dir1 pl.dir2 ▸ h4⟩),
          hOnE _ (mem_freeBoxLinks_space.mpr ⟨h1, h3⟩)]
    · simp only [polyakovPhase]
      exact congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun t _ => hOnE (.time t x) (mem_freeBoxLinks_time.mpr hx))
        (Finset.sum_congr rfl fun t _ => hOnE (.time t y) (mem_freeBoxLinks_time.mpr hy))
  have hLHS : (∑ A : FreeConfig Nτ L₂ N,
        znCos N (polyakovPhase (extendFree A) (x + a) - polyakovPhase (extendFree A) (y + a)) *
          isoWeight P₁ β (extendFree A)) /
      (∑ A : FreeConfig Nτ L₂ N, isoWeight P₁ β (extendFree A)) =
      (freeExpect Nτ L₁ N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re := by
    have hSumSplit : ∀ g : FreeConfig Nτ L₂ N → ℝ,
        ∑ A : FreeConfig Nτ L₂ N, g A =
        ∑ A₁ : FreeConfig Nτ L₁ N, ∑ A₂ : Scomp → ZMod N, g (eSplit (A₁, A₂)) := fun g => by
      rw [← Finset.sum_product']
      exact (Finset.sum_bij (fun p _ => eSplit p) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => eSplit.injective h)
        (fun A _ => ⟨eSplit.symm A, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          eSplit.apply_symm_apply A⟩)
        (fun _ _ => rfl)).symm
    have hNum : ∑ A : FreeConfig Nτ L₂ N,
        znCos N (polyakovPhase (extendFree A) (x + a) - polyakovPhase (extendFree A) (y + a)) *
          isoWeight P₁ β (extendFree A) =
        (Fintype.card (Scomp → ZMod N) : ℝ) * ∑ A₁ : FreeConfig Nτ L₁ N,
          znCos N (polyakovPhase (extendFree A₁) x - polyakovPhase (extendFree A₁) y) *
            isoWeight (boxPlaqs Nτ L₁) β (extendFree A₁) := by
      rw [hSumSplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₁ _ => ?_
      rw [Finset.sum_congr rfl fun A₂ _ => by rw [(hFactor A₁ A₂).1, (hFactor A₁ A₂).2],
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hDen : ∑ A : FreeConfig Nτ L₂ N, isoWeight P₁ β (extendFree A) =
        (Fintype.card (Scomp → ZMod N) : ℝ) * freeZ Nτ L₁ N β := by
      unfold freeZ; rw [hSumSplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A₁ _ => ?_
      rw [Finset.sum_congr rfl fun A₂ _ => (hFactor A₁ A₂).1,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hNum, hDen, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    exact (freeAnisoExpect_re_polyakovTwoPt β β x y).symm
  rw [hLHS] at hG
  exact hG.trans_eq (freeAnisoExpect_re_polyakovTwoPt β β (x + a) (y + a)).symm

/-- **Volume Monotonicity (Free BC):** `L₁ ≤ L₂` increases `Re ⟨P(x) P(y)†⟩_{B_L, free}`. -/
theorem freeExpect_polyakovTwoPt_re_mono_L {Nτ L₁ L₂ N : ℕ} [NeZero Nτ] [NeZero N]
    {β : ℝ} (hβ : 0 ≤ β) (hL : L₁ ≤ L₂) {x y : SpatialSite}
    (hx : x ∈ spatialBox L₁) (hy : y ∈ spatialBox L₁) :
    (freeExpect Nτ L₁ N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re ≤
    (freeExpect Nτ L₂ N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))).re := by
  have h0 : linfDist3 (0 : SpatialSite) 0 = 0 := by simp [linfDist3]
  simpa using freeExpect_polyakovTwoPt_re_mono_shift hβ (a := 0) (by omega) hx hy

/-- Auxiliary box-containment lemma: every plaquette incident to a link of `coldFreeLinks Nτ L₁`
belongs to `boxPlaqs Nτ L₁`. -/
private lemma plaq_mem_boxPlaqs_of_coldFreeLink {Nτ L₁ : ℕ} [NeZero Nτ]
    {p : FTPlaq Nτ} {e : FTLink Nτ} (he : e ∈ coldFreeLinks Nτ L₁)
    (hInc : match p with
      | .temp t z i =>
          e = .time t z ∨ e = .space (t + 1) z i ∨ e = .time t (step3 z i) ∨ e = .space t z i
      | .space t z pl =>
          e = .space t z pl.dir1 ∨ e = .space t (step3 z pl.dir1) pl.dir2 ∨
            e = .space t (step3 z pl.dir2) pl.dir1 ∨ e = .space t z pl.dir2) :
    p ∈ boxPlaqs Nτ L₁ := by
  have hIntStep : ∀ z ∈ spatialBoxInt L₁, ∀ j : Fin 3,
      step3 z j ∈ spatialBox L₁ ∧ unstep3 z j ∈ spatialBox L₁ := fun z hz j =>
    ⟨mem_spatialBox_iff.mpr fun k => by
        have := mem_spatialBoxInt_iff.mp hz k
        by_cases h : k = j
        · subst h; simp [step3]; omega
        · simp [step3, h]; omega,
     mem_spatialBox_iff.mpr fun k => by
        have := mem_spatialBoxInt_iff.mp hz k
        by_cases h : k = j
        · subst h; simp [unstep3]; omega
        · simp [unstep3, h]; omega⟩
  cases p with
  | temp t z i =>
    rcases hInc with rfl | rfl | rfl | rfl
    · have hz := mem_coldFreeLinks_time.mp he
      exact mem_boxPlaqs_temp.mpr ⟨spatialBoxInt_subset_spatialBox L₁ hz, (hIntStep z hz i).1⟩
    · rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, _⟩; exact mem_boxPlaqs_temp.mpr ⟨h1, h2⟩
    · have hz := mem_coldFreeLinks_time.mp he
      exact mem_boxPlaqs_temp.mpr ⟨by simpa [unstep3_step3] using (hIntStep _ hz i).2,
        spatialBoxInt_subset_spatialBox L₁ hz⟩
    · rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, _⟩; exact mem_boxPlaqs_temp.mpr ⟨h1, h2⟩
  | space t z pl =>
    have hBoxStep : ∀ w ∈ spatialBox L₁, ∀ d : Fin 3, (-(L₁ : ℤ) < w d ∧ w d < (L₁ : ℤ)) →
        step3 w d ∈ spatialBox L₁ ∧ unstep3 w d ∈ spatialBox L₁ := fun w hw d hd =>
      ⟨mem_spatialBox_iff.mpr fun k => by
          have := mem_spatialBox_iff.mp hw k
          by_cases h : k = d
          · subst h; simp [step3]; omega
          · simp [step3, h]; omega,
       mem_spatialBox_iff.mpr fun k => by
          have := mem_spatialBox_iff.mp hw k
          by_cases h : k = d
          · subst h; simp [unstep3]; omega
          · simp [unstep3, h]; omega⟩
    have hPerp : ∀ (w : SpatialSite) (d₁ d₂ : Fin 3), d₁ ≠ d₂ →
        FTLink.space t w d₁ ∈ coldFreeLinks Nτ L₁ →
        -(L₁ : ℤ) < w d₂ ∧ w d₂ < (L₁ : ℤ) := fun w d₁ d₂ hne hw => by
      rcases mem_coldFreeLinks_space.mp hw with ⟨_, _, hI | hI⟩
      · exact mem_spatialBoxInt_iff.mp hI d₂
      · simpa [step3, hne.symm] using mem_spatialBoxInt_iff.mp hI d₂
    rcases hInc with rfl | rfl | rfl | rfl
    · rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, _⟩
      have hp := hPerp z pl.dir1 pl.dir2 pl.dir1_ne_dir2 he
      have hp2 : -(L₁ : ℤ) < step3 z pl.dir1 pl.dir2 ∧ step3 z pl.dir1 pl.dir2 < (L₁ : ℤ) := by
        simpa [step3, pl.dir1_ne_dir2.symm] using hp
      exact mem_boxPlaqs_space.mpr ⟨h1, h2, (hBoxStep z h1 pl.dir2 hp).1, (hBoxStep _ h2 pl.dir2 hp2).1⟩
    · rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, _⟩
      have hp := hPerp (step3 z pl.dir1) pl.dir2 pl.dir1 pl.dir1_ne_dir2.symm he
      have hp2 : -(L₁ : ℤ) < step3 (step3 z pl.dir1) pl.dir2 pl.dir1 ∧
          step3 (step3 z pl.dir1) pl.dir2 pl.dir1 < (L₁ : ℤ) := by
        simpa [step3, pl.dir1_ne_dir2] using hp
      have hz1 : unstep3 (step3 z pl.dir1) pl.dir1 = z := unstep3_step3 z pl.dir1
      have hz2 : unstep3 (step3 (step3 z pl.dir1) pl.dir2) pl.dir1 = step3 z pl.dir2 := by
        rw [step3_comm, unstep3_step3]
      exact mem_boxPlaqs_space.mpr ⟨hz1 ▸ (hBoxStep _ h1 pl.dir1 hp).2, h1,
        hz2 ▸ (hBoxStep _ h2 pl.dir1 hp2).2, h2⟩
    · rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, _⟩
      have hp := hPerp (step3 z pl.dir2) pl.dir1 pl.dir2 pl.dir1_ne_dir2 he
      have hp2 : -(L₁ : ℤ) < step3 (step3 z pl.dir2) pl.dir1 pl.dir2 ∧
          step3 (step3 z pl.dir2) pl.dir1 pl.dir2 < (L₁ : ℤ) := by
        simpa [step3, pl.dir1_ne_dir2.symm] using hp
      have hz1 : unstep3 (step3 z pl.dir2) pl.dir2 = z := unstep3_step3 z pl.dir2
      have hz2 : unstep3 (step3 (step3 z pl.dir2) pl.dir1) pl.dir2 = step3 z pl.dir1 := by
        rw [step3_comm, unstep3_step3]
      exact mem_boxPlaqs_space.mpr ⟨hz1 ▸ (hBoxStep _ h1 pl.dir2 hp).2,
        hz2 ▸ (hBoxStep _ h2 pl.dir2 hp2).2, h1, step3_comm z pl.dir2 pl.dir1 ▸ h2⟩
    · rcases mem_coldFreeLinks_space.mp he with ⟨h1, h2, _⟩
      have hp := hPerp z pl.dir2 pl.dir1 pl.dir1_ne_dir2.symm he
      have hp2 : -(L₁ : ℤ) < step3 z pl.dir2 pl.dir1 ∧ step3 z pl.dir2 pl.dir1 < (L₁ : ℤ) := by
        simpa [step3, pl.dir1_ne_dir2] using hp
      exact mem_boxPlaqs_space.mpr ⟨h1, (hBoxStep z h1 pl.dir1 hp).1, h2,
        step3_comm z pl.dir2 pl.dir1 ▸ (hBoxStep _ h2 pl.dir1 hp2).1⟩

/-- **Shifted-Box Cold-BC Antitonicity:** whenever `B_{L₁} + a ⊆ B_{L₂}`,
`Re ⟨P(x + a)⟩_{B_{L₂}, ω_0} ≤ Re ⟨P(x)⟩_{B_{L₁}, ω_0}` (by `zn_expect_cos_le_pin_subset`). -/
theorem coldExpect_polyakovLoop_zero_re_anti_shift {Nτ L₁ L₂ N : ℕ} [NeZero Nτ] [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) {a : SpatialSite} (hL : L₁ + linfDist3 a 0 ≤ L₂)
    (x : SpatialSite) :
    (coldExpect Nτ L₂ N β 0 (fun A => polyakovLoop A (x + a))).re ≤
    (coldExpect Nτ L₁ N β 0 (fun A => polyakovLoop A x)).re := by
  let E₁ : Finset (FTLink Nτ) := (coldFreeLinks Nτ L₁).image (shiftLink a)
  let S : Finset { e // e ∈ coldFreeLinks Nτ L₂ } := Finset.univ.filter fun e => e.1 ∉ E₁
  let c : FTPlaq Nτ → { e // e ∈ coldFreeLinks Nτ L₂ } → ℤ := fun p e => plaqCoeff p e.1
  let k : { e // e ∈ coldFreeLinks Nτ L₂ } → ℤ := fun e => polyakovCoeff (x + a) e.1
  have hPin := zn_expect_cos_le_pin_subset N hN (boxPlaqs Nτ L₂) (J := fun _ => β)
    (fun _ _ => hβ) c k S
  have hW : ∀ A : ColdConfig Nτ L₂ N,
      znFerroWeight N (boxPlaqs Nτ L₂) (fun _ => β) c A =
        isoWeight (boxPlaqs Nτ L₂) β (extendCold 0 A) := fun A =>
    Finset.prod_congr rfl fun p _ => by
      have hS := sum_plaqCoeff_on_subset (coldFreeLinks Nτ L₂) A p
      rw [extendCold_zero_eq_extendZero]
      cases p <;> simp only [c, znPlaqWeight, hS]
  have hk : ∀ A : ColdConfig Nτ L₂ N,
      (∑ e : { e // e ∈ coldFreeLinks Nτ L₂ }, (k e : ZMod N) * A e) =
        polyakovPhase (extendCold 0 A) (x + a) := fun A => by
    rw [extendCold_zero_eq_extendZero]; exact sum_polyakovCoeff_on_subset (coldFreeLinks Nτ L₂) A (x + a)
  simp_rw [hk, hW] at hPin
  have hLHS : (coldExpect Nτ L₂ N β 0 (fun A => polyakovLoop A (x + a))).re =
      (∑ A : ColdConfig Nτ L₂ N,
          znCos N (polyakovPhase (extendCold 0 A) (x + a)) *
            isoWeight (boxPlaqs Nτ L₂) β (extendCold 0 A)) /
        (∑ A : ColdConfig Nτ L₂ N, isoWeight (boxPlaqs Nτ L₂) β (extendCold 0 A)) :=
    coldAnisoExpect_re_polyakovLoop β β (x + a)
  rw [← hLHS] at hPin
  refine hPin.trans_eq ?_
  let P₁ : Finset (FTPlaq Nτ) := (boxPlaqs Nτ L₁).image (shiftPlaq a)
  have hP₁Sub : P₁ ⊆ boxPlaqs Nτ L₂ := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact shiftPlaq_mem_boxPlaqs hL hp
  let embed : ColdConfig Nτ L₁ N → ColdConfig Nτ L₂ N := fun A₁ e =>
    if h : e.1 ∈ E₁ then
      A₁ ⟨shiftLink (-a) e.1, by
        rcases Finset.mem_image.mp h with ⟨e₀, he₀, heq⟩
        rwa [← heq, shiftLink_neg_cancel]⟩
    else 0
  have hEmbedVal : ∀ (A₁ : ColdConfig Nτ L₁ N) (e : FTLink Nτ),
      extendCold 0 (embed A₁) (shiftLink a e) = extendCold 0 A₁ e := fun A₁ e => by
    rw [extendCold_zero_eq_extendZero, extendCold_zero_eq_extendZero]; dsimp only
    by_cases he : e ∈ coldFreeLinks Nτ L₁
    · have h2 := shiftLink_mem_coldFreeLinks hL he
      have hm : shiftLink a e ∈ E₁ := Finset.mem_image.mpr ⟨e, he, rfl⟩
      simp only [dif_pos h2, dif_pos he, embed, dif_pos hm]
      congr 1; exact Subtype.ext (shiftLink_neg_cancel a e)
    · rw [dif_neg he]
      by_cases h2 : shiftLink a e ∈ coldFreeLinks Nτ L₂
      · rw [dif_pos h2]
        have hnot : shiftLink a e ∉ E₁ := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨e₀, he₀, heq⟩
          exact he ((shiftLink_inj a heq) ▸ he₀)
        simp [embed, hnot]
      · rw [dif_neg h2]
  have hOutZero : ∀ (A₁ : ColdConfig Nτ L₁ N) {p : FTPlaq Nτ},
      p ∉ P₁ → plaqField (extendCold 0 (embed A₁)) p = 0 := fun A₁ p hpOut => by
    have hZero : ∀ e : FTLink Nτ, e ∉ E₁ → extendCold 0 (embed A₁) e = 0 := fun e he => by
      rw [extendCold_zero_eq_extendZero]
      by_cases h2 : e ∈ coldFreeLinks Nτ L₂ <;> simp [h2, embed, he]
    have hStepSub : ∀ (z : SpatialSite) (d : Fin 3), step3 (z - a) d + a = step3 z d := fun z d => by
      rw [← step3_add, sub_add_cancel]
    cases p with
    | temp t z i =>
      have hNot : ∀ e : FTLink Nτ,
          (e = .time t z ∨ e = .space (t + 1) z i ∨ e = .time t (step3 z i) ∨ e = .space t z i) →
          e ∉ E₁ := fun e hInc he => by
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        have hInc0 : e₀ = .time t (z - a) ∨ e₀ = .space (t + 1) (z - a) i ∨
            e₀ = .time t (step3 (z - a) i) ∨ e₀ = .space t (z - a) i := by
          rcases hInc with h | h | h | h
          · exact Or.inl (shiftLink_inj a (by simpa [shiftLink] using h))
          · exact Or.inr (Or.inl (shiftLink_inj a (by simpa [shiftLink] using h)))
          · exact Or.inr (Or.inr (Or.inl (shiftLink_inj a (by simpa [shiftLink, hStepSub] using h))))
          · exact Or.inr (Or.inr (Or.inr (shiftLink_inj a (by simpa [shiftLink] using h))))
        exact hpOut (Finset.mem_image.mpr ⟨.temp t (z - a) i,
          plaq_mem_boxPlaqs_of_coldFreeLink (p := .temp t (z - a) i) he₀ hInc0,
          by simp [shiftPlaq]⟩)
      simp only [plaqField]
      rw [hZero _ (hNot _ (Or.inl rfl)), hZero _ (hNot _ (Or.inr (Or.inl rfl))),
        hZero _ (hNot _ (Or.inr (Or.inr (Or.inl rfl)))), hZero _ (hNot _ (Or.inr (Or.inr (Or.inr rfl))))]
      ring
    | space t z pl =>
      have hNot : ∀ e : FTLink Nτ,
          (e = .space t z pl.dir1 ∨ e = .space t (step3 z pl.dir1) pl.dir2 ∨
            e = .space t (step3 z pl.dir2) pl.dir1 ∨ e = .space t z pl.dir2) →
          e ∉ E₁ := fun e hInc he => by
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        have hInc0 : e₀ = .space t (z - a) pl.dir1 ∨ e₀ = .space t (step3 (z - a) pl.dir1) pl.dir2 ∨
            e₀ = .space t (step3 (z - a) pl.dir2) pl.dir1 ∨ e₀ = .space t (z - a) pl.dir2 := by
          rcases hInc with h | h | h | h
          · exact Or.inl (shiftLink_inj a (by simpa [shiftLink] using h))
          · exact Or.inr (Or.inl (shiftLink_inj a (by simpa [shiftLink, hStepSub] using h)))
          · exact Or.inr (Or.inr (Or.inl (shiftLink_inj a (by simpa [shiftLink, hStepSub] using h))))
          · exact Or.inr (Or.inr (Or.inr (shiftLink_inj a (by simpa [shiftLink] using h))))
        exact hpOut (Finset.mem_image.mpr ⟨.space t (z - a) pl,
          plaq_mem_boxPlaqs_of_coldFreeLink (p := .space t (z - a) pl) he₀ hInc0,
          by simp [shiftPlaq]⟩)
      simp only [plaqField]
      rw [hZero _ (hNot _ (Or.inl rfl)), hZero _ (hNot _ (Or.inr (Or.inl rfl))),
        hZero _ (hNot _ (Or.inr (Or.inr (Or.inl rfl)))), hZero _ (hNot _ (Or.inr (Or.inr (Or.inr rfl))))]
      ring
  have hWFactor : ∀ A₁ : ColdConfig Nτ L₁ N,
      isoWeight (boxPlaqs Nτ L₂) β (extendCold 0 (embed A₁)) =
        Real.exp (β * ((boxPlaqs Nτ L₂ \ P₁).card : ℝ)) *
          isoWeight (boxPlaqs Nτ L₁) β (extendCold 0 A₁) := fun A₁ => by
    have hIsoEq : ∀ (Q : Finset (FTPlaq Nτ)) (B : FTLink Nτ → ZMod N),
        isoWeight Q β B = ∏ p ∈ Q, znPlaqWeight N β (plaqField B p) := fun Q B =>
      Finset.prod_congr rfl fun p _ => by cases p <;> rfl
    rw [hIsoEq, hIsoEq, ← Finset.prod_sdiff hP₁Sub]
    have hOut : ∏ p ∈ boxPlaqs Nτ L₂ \ P₁, znPlaqWeight N β (plaqField (extendCold 0 (embed A₁)) p) =
        Real.exp (β * ((boxPlaqs Nτ L₂ \ P₁).card : ℝ)) := by
      have h1 : (∏ p ∈ boxPlaqs Nτ L₂ \ P₁, znPlaqWeight N β (plaqField (extendCold 0 (embed A₁)) p)) =
          ∏ _p ∈ boxPlaqs Nτ L₂ \ P₁, Real.exp β :=
        Finset.prod_congr rfl fun p hp => by
          rw [hOutZero A₁ (Finset.mem_sdiff.mp hp).2, znPlaqWeight, znCos_zero, mul_one]
      rw [h1, Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring
    have hIn : ∏ p ∈ P₁, znPlaqWeight N β (plaqField (extendCold 0 (embed A₁)) p) =
        ∏ p ∈ boxPlaqs Nτ L₁, znPlaqWeight N β (plaqField (extendCold 0 A₁) p) := by
      rw [Finset.prod_image (fun _ _ _ _ h => shiftPlaq_inj a h)]
      refine Finset.prod_congr rfl fun p _ => congrArg (znPlaqWeight N β) ?_
      rw [← plaqField_shift a (extendCold 0 (embed A₁)) p]
      cases p <;> simp only [plaqField, hEmbedVal]
    rw [hOut, hIn]
  have hPhiFactor : ∀ A₁ : ColdConfig Nτ L₁ N,
      polyakovPhase (extendCold 0 (embed A₁)) (x + a) = polyakovPhase (extendCold 0 A₁) x := fun A₁ =>
    Finset.sum_congr rfl fun t _ => hEmbedVal A₁ (.time t x)
  have hBij : ∀ (F : Finset (ColdConfig Nτ L₂ N)),
      (∀ A, A ∈ F ↔ ∀ e ∈ S, A e = 0) →
      ∀ f : ColdConfig Nτ L₂ N → ℝ,
      (∑ A ∈ F, f A) = ∑ A₁ : ColdConfig Nτ L₁ N, f (embed A₁) := fun F hF f => by
    symm
    refine Finset.sum_bij (fun A₁ _ => embed A₁)
      (fun A₁ _ => (hF _).mpr fun e he => by simp [embed, (Finset.mem_filter.mp he).2]) ?_ ?_ (fun _ _ => rfl)
    · intro A₁ _ A₂ _ hEq; funext ⟨e, he⟩
      have h1 := congrFun hEq ⟨shiftLink a e, shiftLink_mem_coldFreeLinks hL he⟩
      have hm : shiftLink a e ∈ E₁ := Finset.mem_image.mpr ⟨e, he, rfl⟩
      simp only [embed, dif_pos hm] at h1
      have hSub : (⟨shiftLink (-a) (shiftLink a e), by
          rcases Finset.mem_image.mp hm with ⟨e₀, he₀, heq⟩; rwa [← heq, shiftLink_neg_cancel]⟩ :
          { e // e ∈ coldFreeLinks Nτ L₁ }) = ⟨e, he⟩ := Subtype.ext (shiftLink_neg_cancel a e)
      rw [hSub] at h1; exact h1
    · intro A hA
      have hZeroS := (hF A).mp hA
      refine ⟨fun e => A ⟨shiftLink a e.1, shiftLink_mem_coldFreeLinks hL e.2⟩, Finset.mem_univ _, ?_⟩
      funext ⟨e, he⟩
      by_cases hm : e ∈ E₁
      · simp only [embed, dif_pos hm]; congr 1; exact Subtype.ext (shiftLink_cancel_neg a e)
      · simp only [embed, dif_neg hm]
        exact (hZeroS ⟨e, he⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)).symm
  have hFspec : ∀ A : ColdConfig Nτ L₂ N,
      A ∈ (Finset.univ : Finset (ColdConfig Nτ L₂ N)).filter (fun A => ∀ e ∈ S, A e = 0) ↔
      ∀ e ∈ S, A e = 0 := fun A => by simp
  rw [hBij _ hFspec, hBij _ hFspec]; simp_rw [hWFactor, hPhiFactor]
  have hPull1 : (∑ A₁ : ColdConfig Nτ L₁ N,
      znCos N (polyakovPhase (extendCold 0 A₁) x) *
        (Real.exp (β * ((boxPlaqs Nτ L₂ \ P₁).card : ℝ)) *
          isoWeight (boxPlaqs Nτ L₁) β (extendCold 0 A₁))) =
      Real.exp (β * ((boxPlaqs Nτ L₂ \ P₁).card : ℝ)) *
        ∑ A₁ : ColdConfig Nτ L₁ N,
          znCos N (polyakovPhase (extendCold 0 A₁) x) *
            isoWeight (boxPlaqs Nτ L₁) β (extendCold 0 A₁) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hPull1, ← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  exact (coldAnisoExpect_re_polyakovLoop β β x).symm

/-- **Volume Antitonicity (Cold BC `ω_0`):** `L₁ ≤ L₂` decreases `Re ⟨P(x)⟩_{B_L, ω_0}`. -/
theorem coldExpect_polyakovLoop_zero_re_anti_L {Nτ L₁ L₂ N : ℕ} [NeZero Nτ] [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (hL : L₁ ≤ L₂) (x : SpatialSite) :
    (coldExpect Nτ L₂ N β 0 (fun A => polyakovLoop A x)).re ≤
    (coldExpect Nτ L₁ N β 0 (fun A => polyakovLoop A x)).re := by
  have h0 : linfDist3 (0 : SpatialSite) 0 = 0 := by simp [linfDist3]
  simpa using coldExpect_polyakovLoop_zero_re_anti_shift hN hβ (a := 0) (by omega) x

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
