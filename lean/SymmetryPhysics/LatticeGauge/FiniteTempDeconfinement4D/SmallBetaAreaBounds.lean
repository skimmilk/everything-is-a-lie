/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaCharacter

/-!
# Exact Temporal-Tube Area Lower Bounds for Small-`β` Polyakov Correlators

Proves exact Gauss-law hyperplane and shell cut lower bounds on the support cardinality of any
plaquette-charge configuration `κ` carrying Polyakov-loop sources across all three spatial BCs:
1. `free_twoPt_area_lower_bound`: `N_τ * l1Dist3 x y ≤ |supp(κ)|` for `P(x) P(y)†` on `B_L`.
2. `cold_onePt_area_lower_bound`: `N_τ * (L - linfDist3 x 0) ≤ |supp(κ)|` for `P(x)` (`x ∈ B_L^∘`).
3. `per_twoPt_area_lower_bound`: `N_τ * torusL1Dist x y ≤ |supp(κ)|` for `P(x) P(y)†` on `(ZMod L)^3`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators

section AreaLowerBounds

/-- Fundamental Gauss-law cut lemma on `S¹_{N_τ} × ℤ³`:
if `κ` satisfies the temporal Gauss law on every site `z ∈ Q`, and `∑_{z ∈ Q} J(z) ≠ 0`,
then for every `t : ZMod Nτ` there exists a temporal plaquette `.temp t w i ∈ supp(κ)` crossing
the boundary of `Q` (exactly one of `w`, `step3 w i` lies in `Q`). -/
lemma exists_cut_tempPlaq_of_gauss {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    (Pset : Finset (FTPlaq Nτ)) (κ : FTPlaq Nτ → ZMod N)
    (Q : Finset SpatialSite) (t : ZMod Nτ) (J : SpatialSite → ZMod N)
    (hGauss : ∀ z ∈ Q, (∑ p ∈ Pset, (plaqCoeff p (.time t z) : ZMod N) * κ p) + J z = 0)
    (hNet : ∑ z ∈ Q, J z ≠ 0) :
    ∃ p ∈ Pset, κ p ≠ 0 ∧ ∃ w i, p = .temp t w i ∧ ((w ∈ Q) ≠ (step3 w i ∈ Q)) := by
  by_contra hNo; push Not at hNo
  have hSumZero : ∑ z ∈ Q, ((∑ p ∈ Pset, (plaqCoeff p (.time t z) : ZMod N) * κ p) + J z) = 0 :=
    Finset.sum_eq_zero fun z hz => hGauss z hz
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hSumZero
  have hPlaqZero : ∀ p ∈ Pset, (∑ z ∈ Q, (plaqCoeff p (.time t z) : ZMod N) * κ p) = 0 := by
    intro p hp
    by_cases hκ : κ p = 0
    · simp [hκ]
    · cases p with
      | space _ _ _ => simp [plaqCoeff]
      | temp t' w i =>
        by_cases ht : t' = t
        · subst ht
          have hSame : (w ∈ Q) = (step3 w i ∈ Q) := hNo _ hp hκ w i rfl
          rw [← Finset.sum_mul]
          have hCoeffSum : ∑ z ∈ Q, (plaqCoeff (.temp t' w i) (.time t' z) : ZMod N) = 0 := by
            simp only [plaqCoeff, FTLink.time.injEq, true_and, Int.cast_sub,
              Int.cast_ite, Int.cast_one, Int.cast_zero, sub_zero, add_zero, Finset.sum_sub_distrib,
              Finset.sum_ite_eq', reduceCtorEq, ↓reduceIte]
            by_cases hw : w ∈ Q
            · have hw' : step3 w i ∈ Q := hSame ▸ hw
              simp [hw, hw']
            · have hw' : step3 w i ∉ Q := fun h => hw (hSame.symm ▸ h)
              simp [hw, hw']
          rw [hCoeffSum, zero_mul]
        · exact Finset.sum_eq_zero fun z _ => by simp [plaqCoeff, Ne.symm ht]
  rw [Finset.sum_eq_zero hPlaqZero, zero_add] at hSumZero
  exact hNet hSumZero

/-- **Free-BC Exact Area Lower Bound:**
every `κ` satisfying the Gauss law for `P(x) P(y)†` (`x, y ∈ B_L`) has support cardinality at
least `N_τ * l1Dist3 x y`. -/
theorem free_twoPt_area_lower_bound {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {x y : SpatialSite} (hx : x ∈ spatialBox L) (hy : y ∈ spatialBox L)
    (κ : FTPlaq Nτ → ZMod N)
    (hGauss : ∀ e ∈ freeBoxLinks Nτ L,
      (∑ p ∈ boxPlaqs Nτ L, (plaqCoeff p e : ZMod N) * κ p) +
        ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N) = 0) :
    Nτ * l1Dist3 x y ≤ ((boxPlaqs Nτ L).filter (fun p => κ p ≠ 0)).card := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  let S := (boxPlaqs Nτ L).filter (fun p => κ p ≠ 0)
  let slices : Finset (ZMod Nτ × Fin 3 × ℤ) :=
    (Finset.univ : Finset (ZMod Nτ)) ×ˢ
      ((Finset.univ : Finset (Fin 3)).biUnion fun i =>
        (Finset.Ico (min (x i) (y i)) (max (x i) (y i))).image fun m => (i, m))
  have hCardSlices : slices.card = Nτ * l1Dist3 x y := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_biUnion]
    · congr 1
      have hEach : ∀ i : Fin 3,
          ((Finset.Ico (min (x i) (y i)) (max (x i) (y i))).image (fun m => (i, m))).card =
          Int.natAbs (x i - y i) := fun i => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Int.card_Ico]
        omega
      simp_rw [hEach]; unfold l1Dist3; rfl
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
  have hPick : ∀ s ∈ slices, ∃ p ∈ S, ∃ w, p = .temp s.1 w s.2.1 ∧ w s.2.1 = s.2.2 := by
    rintro ⟨t, i, m⟩ hs
    rcases Finset.mem_product.mp hs with ⟨_, him⟩
    rcases Finset.mem_biUnion.mp him with ⟨i', _, hIm⟩
    rcases Finset.mem_image.mp hIm with ⟨m', hm', hEq⟩
    have hiEq : i' = i := congrArg Prod.fst hEq
    have hmEq : m' = m := congrArg Prod.snd hEq
    subst hiEq; subst hmEq
    rcases Finset.mem_Ico.mp hm' with ⟨hLo, hHi⟩
    let Q := (spatialBox L).filter fun z => z i' ≤ m'
    have hNet : ∑ z ∈ Q, ((if z = x then (1 : ZMod N) else 0) - if z = y then 1 else 0) ≠ 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      by_cases hxy : x i' ≤ y i'
      · have hxQ : x ∈ Q := Finset.mem_filter.mpr ⟨hx, by omega⟩
        have hyQ : y ∉ Q := fun h => by have := (Finset.mem_filter.mp h).2; omega
        simp [hxQ, hyQ]
      · have hyQ : y ∈ Q := Finset.mem_filter.mpr ⟨hy, by omega⟩
        have hxQ : x ∉ Q := fun h => by have := (Finset.mem_filter.mp h).2; omega
        simp [hxQ, hyQ]
    have hG : ∀ z ∈ Q, (∑ p ∈ boxPlaqs Nτ L, (plaqCoeff p (.time t z) : ZMod N) * κ p) +
        ((if z = x then (1 : ZMod N) else 0) - if z = y then 1 else 0) = 0 := fun z hz => by
      have hzB := (Finset.mem_filter.mp hz).1
      simpa [polyakovCoeff] using hGauss (.time t z) (mem_freeBoxLinks_time.mpr hzB)
    rcases exists_cut_tempPlaq_of_gauss (boxPlaqs Nτ L) κ Q t _ hG hNet with
      ⟨p, hpB, hpκ, w, j, rfl, hCut⟩
    rcases mem_boxPlaqs_temp.mp hpB with ⟨hwB, hwjB⟩
    have hjEq : j = i' := by
      by_contra hne
      apply hCut
      have hSame : step3 w j i' = w i' := by simp [step3, Ne.symm hne]
      simp [Q, hwB, hwjB, hSame]
    subst hjEq
    have hwm : w j = m' := by
      have h1 : (w ∈ Q) = (w j ≤ m') := by simp [Q, hwB]
      have h2 : (step3 w j ∈ Q) = (w j + 1 ≤ m') := by
        simp only [Q, Finset.mem_filter, hwjB, true_and]
        simp only [step3, Function.update_self]
      rw [h1, h2] at hCut
      by_contra hne
      apply hCut; exact propext ⟨fun h => by omega, fun h => by omega⟩
    exact ⟨.temp t w j, Finset.mem_filter.mpr ⟨hpB, hpκ⟩, w, rfl, hwm⟩
  classical
  rw [← hCardSlices]
  refine Finset.card_le_card_of_injOn (fun s => if h : s ∈ slices then Classical.choose (hPick s h) else .temp 0 0 0)
    (fun s hs => by dsimp only; rw [dif_pos (Finset.mem_coe.mp hs)]; exact (Classical.choose_spec (hPick s (Finset.mem_coe.mp hs))).1)
    (fun s₁ hs₁ s₂ hs₂ hEq => by
      dsimp only at hEq; rw [dif_pos (Finset.mem_coe.mp hs₁), dif_pos (Finset.mem_coe.mp hs₂)] at hEq
      rcases (Classical.choose_spec (hPick s₁ (Finset.mem_coe.mp hs₁))).2 with ⟨w₁, hp1, hm1⟩
      rcases (Classical.choose_spec (hPick s₂ (Finset.mem_coe.mp hs₂))).2 with ⟨w₂, hp2, hm2⟩
      rw [hp1, hp2] at hEq
      simp only [FTPlaq.temp.injEq] at hEq
      rcases hEq with ⟨ht, hw, hi⟩
      exact Prod.ext ht (Prod.ext hi (by rw [← hm1, ← hm2, hw, hi])))

/-- **Cold-BC Exact Area Lower Bound:**
every `κ` satisfying the cold-BC Gauss law for `P(x)` (`x ∈ B_L^∘`) has support cardinality at
least `N_τ * (L - linfDist3 x 0)`. -/
theorem cold_onePt_area_lower_bound {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {x : SpatialSite} (hx : x ∈ spatialBoxInt L)
    (κ : FTPlaq Nτ → ZMod N)
    (hGauss : ∀ e ∈ coldFreeLinks Nτ L,
      (∑ p ∈ boxPlaqs Nτ L, (plaqCoeff p e : ZMod N) * κ p) + (polyakovCoeff x e : ZMod N) = 0) :
    Nτ * (L - linfDist3 x 0) ≤ ((boxPlaqs Nτ L).filter (fun p => κ p ≠ 0)).card := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  let S := (boxPlaqs Nτ L).filter (fun p => κ p ≠ 0)
  let d := L - linfDist3 x 0
  let shells : Finset (ZMod Nτ × ℕ) := (Finset.univ : Finset (ZMod Nτ)) ×ˢ Finset.range d
  have hCardShells : shells.card = Nτ * d := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_range]
  have hPick : ∀ s ∈ shells, ∃ p ∈ S, ∃ w i, p = .temp s.1 w i ∧
      max (linfDist3 w x) (linfDist3 (step3 w i) x) = s.2 + 1 := by
    rintro ⟨t, r⟩ hs
    rcases Finset.mem_product.mp hs with ⟨_, hr⟩
    have hrLt : r < d := Finset.mem_range.mp hr
    let Q := (spatialBox L).filter fun z => linfDist3 z x ≤ r
    have hQint : ∀ z ∈ Q, z ∈ spatialBoxInt L := fun z hz => by
      have hzr := (Finset.mem_filter.mp hz).2
      refine mem_spatialBoxInt_iff.mpr fun i => ?_
      have h1 : Int.natAbs (z i - x i) ≤ linfDist3 z x :=
        Finset.le_sup (f := fun j => Int.natAbs (z j - x j)) (Finset.mem_univ i)
      have h2 : Int.natAbs (x i - (0 : SpatialSite) i) ≤ linfDist3 x 0 :=
        Finset.le_sup (f := fun j => Int.natAbs (x j - (0 : SpatialSite) j)) (Finset.mem_univ i)
      simp only [Pi.zero_apply, sub_zero] at h2
      omega
    have hG : ∀ z ∈ Q, (∑ p ∈ boxPlaqs Nτ L, (plaqCoeff p (.time t z) : ZMod N) * κ p) +
        (if z = x then (1 : ZMod N) else 0) = 0 := fun z hz => by
      simpa [polyakovCoeff] using hGauss (.time t z) (mem_coldFreeLinks_time.mpr (hQint z hz))
    have hNet : ∑ z ∈ Q, (if z = x then (1 : ZMod N) else 0) ≠ 0 := by
      have hxQ : x ∈ Q := Finset.mem_filter.mpr
        ⟨spatialBoxInt_subset_spatialBox L hx, by simp [linfDist3]⟩
      rw [Finset.sum_ite_eq', if_pos hxQ]; exact one_ne_zero
    rcases exists_cut_tempPlaq_of_gauss (boxPlaqs Nτ L) κ Q t _ hG hNet with
      ⟨p, hpB, hpκ, w, i, rfl, hCut⟩
    rcases mem_boxPlaqs_temp.mp hpB with ⟨hwB, hwiB⟩
    have hStepDiff : ∀ u : SpatialSite,
        linfDist3 (step3 u i) x ≤ linfDist3 u x + 1 ∧ linfDist3 u x ≤ linfDist3 (step3 u i) x + 1 := fun u => by
      have hCoord : ∀ j : Fin 3,
          Int.natAbs (step3 u i j - x j) ≤ Int.natAbs (u j - x j) + 1 ∧
          Int.natAbs (u j - x j) ≤ Int.natAbs (step3 u i j - x j) + 1 := fun j => by
        by_cases hji : j = i
        · subst hji; simp only [step3, Function.update_self]; omega
        · simp only [step3, Function.update_of_ne hji]; omega
      refine ⟨Finset.sup_le fun j _ => le_trans (hCoord j).1
          (Nat.add_le_add_right (Finset.le_sup (f := fun k => Int.natAbs (u k - x k)) (Finset.mem_univ j)) 1),
        Finset.sup_le fun j _ => le_trans (hCoord j).2
          (Nat.add_le_add_right (Finset.le_sup (f := fun k => Int.natAbs (step3 u i k - x k)) (Finset.mem_univ j)) 1)⟩
    have hMax : max (linfDist3 w x) (linfDist3 (step3 w i) x) = r + 1 := by
      simp only [Q, Finset.mem_filter, hwB, hwiB, true_and] at hCut
      have hd := hStepDiff w
      by_cases h1 : linfDist3 w x ≤ r
      · have h2 : ¬ linfDist3 (step3 w i) x ≤ r := fun h => hCut (propext ⟨fun _ => h, fun _ => h1⟩)
        omega
      · have h2 : linfDist3 (step3 w i) x ≤ r := by
          by_contra h2; exact hCut (propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩)
        omega
    exact ⟨.temp t w i, Finset.mem_filter.mpr ⟨hpB, hpκ⟩, w, i, rfl, hMax⟩
  classical
  rw [← hCardShells]
  refine Finset.card_le_card_of_injOn
    (fun s => if h : s ∈ shells then Classical.choose (hPick s h) else .temp 0 0 0)
    (fun s hs => by dsimp only; rw [dif_pos (Finset.mem_coe.mp hs)]; exact (Classical.choose_spec (hPick s (Finset.mem_coe.mp hs))).1)
    (fun s₁ hs₁ s₂ hs₂ hEq => by
      dsimp only at hEq; rw [dif_pos (Finset.mem_coe.mp hs₁), dif_pos (Finset.mem_coe.mp hs₂)] at hEq
      rcases (Classical.choose_spec (hPick s₁ (Finset.mem_coe.mp hs₁))).2 with ⟨w₁, i₁, hp1, hm1⟩
      rcases (Classical.choose_spec (hPick s₂ (Finset.mem_coe.mp hs₂))).2 with ⟨w₂, i₂, hp2, hm2⟩
      rw [hp1, hp2] at hEq
      simp only [FTPlaq.temp.injEq] at hEq
      rcases hEq with ⟨ht, hw, hi⟩
      rw [hw, hi] at hm1
      exact Prod.ext ht (by omega))

/-- 1D cyclic distance on `ZMod L`. -/
def torusDist1 {L : ℕ} (a b : ZMod L) : ℕ := min (a - b).val (b - a).val

/-- 3D `ℓ¹` cyclic distance on `(ZMod L)^3`. -/
def torusL1Dist {L : ℕ} (x y : TorusSite L) : ℕ :=
  torusDist1 (x 0) (y 0) + torusDist1 (x 1) (y 1) + torusDist1 (x 2) (y 2)

private lemma torusDist1_step_diff {L : ℕ} [NeZero L] (a b : ZMod L) :
    torusDist1 a (b + 1) ≤ torusDist1 a b + 1 ∧ torusDist1 a b ≤ torusDist1 a (b + 1) + 1 := by
  have h1 : ∀ u : ZMod L, (u + 1).val ≤ u.val + 1 ∧ u.val ≤ (u + 1).val + 1 ∨
      ((u + 1).val = 0 ∧ u.val + 1 = L) := fun u => by
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    by_cases hL1 : L = 1
    · subst hL1; left; have := ZMod.val_lt u; have := ZMod.val_lt (u + 1); omega
    · have h1val : (1 : ZMod L).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      rw [ZMod.val_add, h1val]
      by_cases hTop : u.val + 1 < L
      · left; rw [Nat.mod_eq_of_lt hTop]; omega
      · right; have := ZMod.val_lt u
        have hEq : u.val + 1 = L := by omega
        refine ⟨?_, hEq⟩; rw [hEq, Nat.mod_self]
  have hValNeg : ∀ u : ZMod L, u ≠ 0 → (-u).val = L - u.val := fun u hu => by
    have hL1 := ZMod.val_lt u; have hL2 := ZMod.val_lt (-u)
    have hPos1 : 0 < u.val := Nat.pos_of_ne_zero fun h0 => hu (by rw [← ZMod.natCast_zmod_val u, h0, Nat.cast_zero])
    have hPos2 : 0 < (-u).val := Nat.pos_of_ne_zero fun h0 =>
      hu (neg_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (-u), h0, Nat.cast_zero]))
    have hAdd : ((-u).val + u.val) % L = 0 := by
      rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
    have hDvd : L ∣ (-u).val + u.val := Nat.dvd_of_mod_eq_zero hAdd
    rcases hDvd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    subst hk1; omega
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
      · rw [hValNeg u hu0, hValNeg (u + 1) hu1]
        rcases h1 u with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · omega
        · exfalso; exact hu1 (by rw [← ZMod.natCast_zmod_val (u + 1), ha, Nat.cast_zero])
  have hEq1 : a - (b + 1) = -(b - a + 1) := by ring
  have hEq2 : (b + 1) - a = (b - a) + 1 := by ring
  have hEq3 : a - b = -(b - a) := by ring
  unfold torusDist1
  rw [hEq1, hEq2, hEq3, min_comm (-(b - a + 1)).val, min_comm (-(b - a)).val]
  exact hStep (b - a)

/-- **Periodic-BC Exact Area Lower Bound:**
every `κ` satisfying the torus Gauss law for `P(x) P(y)†` has support cardinality at least
`N_τ * torusL1Dist x y`. -/
theorem per_twoPt_area_lower_bound {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (hN : 2 ≤ N)
    (x y : TorusSite L) (κ : TorusPlaq Nτ L → ZMod N)
    (hGauss : ∀ e : TorusLink Nτ L,
      (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ p) +
        ((torusPolyakovCoeff x e - torusPolyakovCoeff y e : ℤ) : ZMod N) = 0) :
    Nτ * torusL1Dist x y ≤ (Finset.univ.filter (fun p : TorusPlaq Nτ L => κ p ≠ 0)).card := by
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  let S := Finset.univ.filter (fun p : TorusPlaq Nτ L => κ p ≠ 0)
  let slices : Finset (ZMod Nτ × Fin 3 × ℕ) :=
    (Finset.univ : Finset (ZMod Nτ)) ×ˢ
      ((Finset.univ : Finset (Fin 3)).biUnion fun i =>
        (Finset.range (torusDist1 (x i) (y i))).image fun m => (i, m))
  have hCardSlices : slices.card = Nτ * torusL1Dist x y := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_biUnion]
    · congr 1
      have hEach : ∀ i : Fin 3,
          ((Finset.range (torusDist1 (x i) (y i))).image (fun m => (i, m))).card =
          torusDist1 (x i) (y i) := fun i => by
        rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_range]
      simp_rw [hEach]; unfold torusL1Dist; simp [Fin.sum_univ_three]
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hne (congrArg Prod.fst hEq).symm
  have hPick : ∀ s ∈ slices, ∃ p ∈ S, ∃ w, p = .temp s.1 w s.2.1 ∧
      min (torusDist1 (x s.2.1) (w s.2.1)) (torusDist1 (x s.2.1) (w s.2.1 + 1)) = s.2.2 := by
    rintro ⟨t, i, m⟩ hs
    rcases Finset.mem_product.mp hs with ⟨_, him⟩
    rcases Finset.mem_biUnion.mp him with ⟨i', _, hIm⟩
    rcases Finset.mem_image.mp hIm with ⟨m', hm', hEq⟩
    have hiEq : i' = i := congrArg Prod.fst hEq
    have hmEq : m' = m := congrArg Prod.snd hEq
    subst hiEq; subst hmEq
    have hmLt : m' < torusDist1 (x i') (y i') := Finset.mem_range.mp hm'
    let Q := (Finset.univ : Finset (TorusSite L)).filter fun z => torusDist1 (x i') (z i') ≤ m'
    have hSumZero : ∑ z ∈ Q, ((∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p (.time t z) : ZMod N) * κ p) +
        ((torusPolyakovCoeff x (.time t z) - torusPolyakovCoeff y (.time t z) : ℤ) : ZMod N)) = 0 :=
      Finset.sum_eq_zero fun z _ => hGauss (.time t z)
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hSumZero
    have hNet : ∑ z ∈ Q, ((torusPolyakovCoeff x (.time t z) - torusPolyakovCoeff y (.time t z) : ℤ) : ZMod N) ≠ 0 := by
      simp only [torusPolyakovCoeff, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq']
      have hxQ : x ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [torusDist1]⟩
      have hyQ : y ∉ Q := fun h => by have := (Finset.mem_filter.mp h).2; omega
      simp [hxQ, hyQ]
    by_contra hNo; push Not at hNo
    have hPlaqZero : ∀ p : TorusPlaq Nτ L,
        (∑ z ∈ Q, (torusPlaqCoeff p (.time t z) : ZMod N) * κ p) = 0 := by
      intro p; by_cases hκ : κ p = 0
      · simp [hκ]
      · cases p with
        | space _ _ _ => simp [torusPlaqCoeff]
        | temp t' w j =>
          by_cases ht : t' = t
          · subst ht
            rw [← Finset.sum_mul]
            have hSame : (w ∈ Q) = (stepTorus w j ∈ Q) := by
              by_cases hji : j = i'
              · subst hji
                have hneM := hNo (.temp t' w j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hκ⟩) w rfl
                dsimp only at hneM
                have hDiff := torusDist1_step_diff (x j) (w j)
                simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, stepTorus, Function.update_self]
                exact propext ⟨fun h => by omega, fun h => by omega⟩
              · simp [Q, stepTorus, Ne.symm hji]
            have hCS : ∑ z ∈ Q, (torusPlaqCoeff (.temp t' w j) (.time t' z) : ZMod N) = 0 := by
              simp only [torusPlaqCoeff, TorusLink.time.injEq, true_and, Int.cast_sub,
                Int.cast_ite, Int.cast_one, Int.cast_zero, sub_zero, add_zero, Finset.sum_sub_distrib,
                Finset.sum_ite_eq', reduceCtorEq, ↓reduceIte]
              by_cases hw : w ∈ Q
              · have hw' : stepTorus w j ∈ Q := hSame ▸ hw
                simp [hw, hw']
              · have hw' : stepTorus w j ∉ Q := fun h => hw (hSame.symm ▸ h)
                simp [hw, hw']
            rw [hCS, zero_mul]
          · exact Finset.sum_eq_zero fun z _ => by simp [torusPlaqCoeff, Ne.symm ht]
    rw [Finset.sum_eq_zero fun p _ => hPlaqZero p, zero_add] at hSumZero
    exact hNet hSumZero
  classical
  rw [← hCardSlices]
  refine Finset.card_le_card_of_injOn
    (fun s => if h : s ∈ slices then Classical.choose (hPick s h) else .temp 0 0 0)
    (fun s hs => by dsimp only; rw [dif_pos (Finset.mem_coe.mp hs)]; exact (Classical.choose_spec (hPick s (Finset.mem_coe.mp hs))).1)
    (fun s₁ hs₁ s₂ hs₂ hEq => by
      dsimp only at hEq; rw [dif_pos (Finset.mem_coe.mp hs₁), dif_pos (Finset.mem_coe.mp hs₂)] at hEq
      rcases (Classical.choose_spec (hPick s₁ (Finset.mem_coe.mp hs₁))).2 with ⟨w₁, hp1, hm1⟩
      rcases (Classical.choose_spec (hPick s₂ (Finset.mem_coe.mp hs₂))).2 with ⟨w₂, hp2, hm2⟩
      rw [hp1, hp2] at hEq
      simp only [TorusPlaq.temp.injEq] at hEq
      rcases hEq with ⟨ht, hw, hi⟩
      rw [hw, hi] at hm1
      exact Prod.ext ht (Prod.ext hi (hm1.symm.trans hm2)))

end AreaLowerBounds

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
