/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaPolymerTrunc

/-!
# Local Isomorphism Between `ℤ³` Finite Boxes and the Periodic Torus `(ZMod L)³`

Constructs the torus base-distance `torusPlaqBaseDist`, proves it is 1-Lipschitz under
`torusPlaqNbrs`, constructs the canonical local lift `liftPlaq` from the torus ball of radius `R`
back into `boxPlaqs Nτ (R + 1)` whenever `2 * (R + 2) < L`, and proves that `mapSurf (projPlaqTorus L)`
is an exact activity-, incompatibility-, and Gauss-law-preserving bijection on both:
1. inner truncated closed polymers `ΛmidK`, and
2. small open source clusters `κ₀` with `κ₀.card < Mcut`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real

noncomputable section

section TorusDist

/-- Spatial `L∞` distance on the 3D torus `(ZMod L)^3`. -/
def torusLinfDist {L : ℕ} (x y : TorusSite L) : ℕ :=
  Finset.univ.sup fun i : Fin 3 => torusDist1 (x i) (y i)

/-- Base distance of a torus plaquette from the spatial origin `0 : TorusSite L`. -/
def torusPlaqBaseDist {Nτ L : ℕ} : TorusPlaq Nτ L → ℕ
  | .temp _ x _ => torusLinfDist x 0
  | .space _ x _ => torusLinfDist x 0

lemma torusDist1_symm {L : ℕ} (a b : ZMod L) : torusDist1 a b = torusDist1 b a := by
  unfold torusDist1; rw [min_comm]

lemma torusLinfDist_step_le {L : ℕ} [NeZero L] {x y : TorusSite L}
    (hCoord : ∀ i : Fin 3, x i = y i ∨ x i = y i + 1 ∨ y i = x i + 1) :
    torusLinfDist x 0 ≤ torusLinfDist y 0 + 1 := by
  have hStep : ∀ u : ZMod L, torusDist1 (u + 1) 0 ≤ torusDist1 u 0 + 1 ∧
      torusDist1 u 0 ≤ torusDist1 (u + 1) 0 + 1 := fun u => by
    unfold torusDist1; simp only [sub_zero, zero_sub]
    have hValNeg : ∀ v : ZMod L, v ≠ 0 → (-v).val = L - v.val := fun v hv => by
      rw [ZMod.neg_val, if_neg hv]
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
        have hAdd : (u + 1).val = (u.val + 1) % L := by
          have h1 : (u + 1).val = (u.val + (1 : ZMod L).val) % L := ZMod.val_add u 1
          rw [h1, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
        have hVal1 : (u + 1).val = u.val + 1 := by
          by_cases hTop : u.val + 1 < L
          · rw [hAdd, Nat.mod_eq_of_lt hTop]
          · exfalso
            have hEqL : u.val + 1 = L := by omega
            have hZ : (u + 1).val = 0 := by rw [hAdd, hEqL, Nat.mod_self]
            exact hu1 (by rw [← ZMod.natCast_zmod_val (u + 1), hZ, Nat.cast_zero])
        omega
  unfold torusLinfDist
  refine Finset.sup_le fun i _ => ?_
  simp only [Pi.zero_apply]
  have hyi : torusDist1 (y i) 0 ≤ Finset.univ.sup (fun j : Fin 3 => torusDist1 (y j) 0) :=
    Finset.le_sup (f := fun j : Fin 3 => torusDist1 (y j) 0) (Finset.mem_univ i)
  rcases hCoord i with hEq | hPlus | hMinus
  · rw [hEq]; omega
  · rw [hPlus]; have := (hStep (y i)).1; omega
  · rw [hMinus] at hyi; have := (hStep (x i)).2; omega

/-- `torusPlaqBaseDist` is 1-Lipschitz along `torusPlaqNbrs`. -/
lemma torusPlaqBaseDist_adj_le {Nτ L : ℕ} [NeZero L] {p q : TorusPlaq Nτ L}
    (hAdj : q ∈ torusPlaqNbrs p) : torusPlaqBaseDist q ≤ torusPlaqBaseDist p + 1 := by
  rcases mem_torusPlaqNbrs_iff.mp hAdj with ⟨_, e, hpe, hqe⟩
  have hpL := (mem_torusLinkPlaqs_iff p e).mpr hpe
  have hqL := (mem_torusLinkPlaqs_iff q e).mpr hqe
  have hBaseOf : ∀ (z : TorusSite L) (r : TorusPlaq Nτ L),
      (∃ k : Fin 3, (match r with | .temp _ x _ => x | .space _ x _ => x) = unstepTorus z k) ∨
        (match r with | .temp _ x _ => x | .space _ x _ => x) = z →
      ∀ (r' : TorusPlaq Nτ L),
      (∃ m : Fin 3, (match r' with | .temp _ x _ => x | .space _ x _ => x) = unstepTorus z m) ∨
        (match r' with | .temp _ x _ => x | .space _ x _ => x) = z →
      torusPlaqBaseDist r' ≤ torusPlaqBaseDist r + 1 := by
    intro z r hr r' hr'
    have hEqDist : ∀ s : TorusPlaq Nτ L,
        torusPlaqBaseDist s = torusLinfDist (match s with | .temp _ x _ => x | .space _ x _ => x) 0 := by
      intro s; cases s <;> rfl
    rw [hEqDist r', hEqDist r]
    refine torusLinfDist_step_le fun i => ?_
    have hCoordOf : ∀ (x : TorusSite L), (∃ k : Fin 3, x = unstepTorus z k) ∨ x = z →
        x i = z i ∨ x i + 1 = z i := by
      intro x hx
      rcases hx with ⟨k, rfl⟩ | rfl
      · by_cases hik : i = k
        · subst hik; right; simp [unstepTorus]
        · left; simp [unstepTorus, hik]
      · left; rfl
    rcases hCoordOf _ hr with h1 | h1 <;> rcases hCoordOf _ hr' with h2 | h2
    · left; rw [h1, h2]
    · right; right; rw [h1, ← h2]
    · right; left; rw [h2, ← h1]
    · left; linear_combination h2 - h1
  cases e with
  | time t z =>
    have hMem : ∀ r ∈ torusLinkPlaqs (.time t z),
        (∃ k : Fin 3, (match r with | .temp _ x _ => x | .space _ x _ => x) = unstepTorus z k) ∨
        (match r with | .temp _ x _ => x | .space _ x _ => x) = z := by
      intro r hr
      simp only [torusLinkPlaqs, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inl ⟨1, rfl⟩
      · exact Or.inl ⟨2, rfl⟩
    exact hBaseOf z p (hMem p hpL) q (hMem q hqL)
  | space t z i =>
    have hMem : ∀ r ∈ torusLinkPlaqs (.space t z i),
        (∃ k : Fin 3, (match r with | .temp _ x _ => x | .space _ x _ => x) = unstepTorus z k) ∨
        (match r with | .temp _ x _ => x | .space _ x _ => x) = z := by
      intro r hr
      fin_cases i <;> simp only [torusLinkPlaqs, Finset.mem_insert, Finset.mem_singleton] at hr <;>
        (rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
         · exact Or.inr rfl
         · exact Or.inr rfl
         · exact Or.inr rfl
         · exact Or.inl ⟨_, rfl⟩
         · exact Or.inr rfl
         · exact Or.inl ⟨_, rfl⟩)
    exact hBaseOf z p (hMem p hpL) q (hMem q hqL)

/-- Local canonical lift from `ZMod L` back to `ℤ` choosing the shortest representative. -/
def liftCoord (L : ℕ) (u : ZMod L) : ℤ :=
  if u.val ≤ (-u).val then (u.val : ℤ) else -((-u).val : ℤ)

/-- Local canonical lift from `TorusSite L` to `SpatialSite`. -/
def liftSite (L : ℕ) (z : TorusSite L) : SpatialSite := fun i => liftCoord L (z i)

/-- Local canonical lift from `TorusPlaq Nτ L` to `FTPlaq Nτ`. -/
def liftPlaq {Nτ : ℕ} (L : ℕ) : TorusPlaq Nτ L → FTPlaq Nτ
  | .temp t x i => .temp t (liftSite L x) i
  | .space t x pl => .space t (liftSite L x) pl

lemma liftCoord_cast {L : ℕ} [NeZero L] (u : ZMod L) : (liftCoord L u : ZMod L) = u := by
  unfold liftCoord; split_ifs <;> simp

lemma liftCoord_natAbs {L : ℕ} (u : ZMod L) : (liftCoord L u).natAbs = torusDist1 u 0 := by
  unfold liftCoord torusDist1; simp only [sub_zero, zero_sub]
  split_ifs with h
  · simp [min_eq_left h]
  · have h2 : (-u).val ≤ u.val := by omega
    simp [min_eq_right h2]

lemma projSiteTorus_liftSite {L : ℕ} [NeZero L] (z : TorusSite L) :
    projSiteTorus L (liftSite L z) = z := by
  funext i; exact liftCoord_cast (z i)

lemma projPlaqTorus_liftPlaq {Nτ L : ℕ} [NeZero L] (p : TorusPlaq Nτ L) :
    projPlaqTorus L (liftPlaq L p) = p := by
  cases p <;> simp [projPlaqTorus, liftPlaq, projSiteTorus_liftSite]

lemma torusDist1_intCast_zero {L R : ℕ} [NeZero L] {a : ℤ} (ha : a.natAbs ≤ R) (hLR : 2 * R < L) :
    torusDist1 (a : ZMod L) 0 = a.natAbs := by
  have hPosL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNat : ∀ n : ℕ, 2 * n < L → torusDist1 (n : ZMod L) 0 = n := fun n hn => by
    unfold torusDist1; simp only [sub_zero, zero_sub]
    have hVal : (n : ZMod L).val = n := ZMod.val_natCast_of_lt (by omega)
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hNeg : (-(n : ZMod L)).val = L - n := by
        rw [ZMod.neg_val]
        have hne : (n : ZMod L) ≠ 0 := by
          intro h0; have := congrArg ZMod.val h0; rw [hVal, ZMod.val_zero] at this; exact hn0 this
        rw [if_neg hne, hVal]
      rw [hVal, hNeg]; omega
  by_cases ha0 : 0 ≤ a
  · have hEq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha0
    rw [← hEq, Int.cast_natCast]; exact hNat a.natAbs (by omega)
  · have hEq : -(a.natAbs : ℤ) = a := by omega
    rw [← hEq, Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hSym : torusDist1 (-(a.natAbs : ZMod L)) 0 = torusDist1 (a.natAbs : ZMod L) 0 := by
      unfold torusDist1; simp [min_comm]
    rw [hSym]; exact hNat a.natAbs (by omega)

lemma torusLinfDist_projSiteTorus_zero {L R : ℕ} [NeZero L] {x : SpatialSite}
    (hx : x ∈ spatialBox R) (hLR : 2 * R < L) :
    torusLinfDist (projSiteTorus L x) 0 = linfDist3 x 0 := by
  unfold torusLinfDist linfDist3
  refine Finset.sup_congr rfl fun i _ => ?_
  have hxi : (x i).natAbs ≤ R := by have := mem_spatialBox_iff.mp hx i; omega
  simpa [projSiteTorus] using torusDist1_intCast_zero hxi hLR

lemma torusPlaqBaseDist_projPlaqTorus {Nτ L R : ℕ} [NeZero Nτ] [NeZero L] {p : FTPlaq Nτ}
    (hp : p ∈ boxPlaqs Nτ R) (hLR : 2 * R < L) :
    torusPlaqBaseDist (projPlaqTorus L p) = ftPlaqBaseDist p := by
  cases p with
  | temp t x i => exact torusLinfDist_projSiteTorus_zero (mem_boxPlaqs_temp.mp hp).1 hLR
  | space t x pl => exact torusLinfDist_projSiteTorus_zero (mem_boxPlaqs_space.mp hp).1 hLR

lemma mem_boxPlaqs_of_ftPlaqBaseDist_le {Nτ R : ℕ} [NeZero Nτ] {p : FTPlaq Nτ}
    (h : ftPlaqBaseDist p ≤ R) : p ∈ boxPlaqs Nτ (R + 1) := by
  have hCoordLe : ∀ (x : SpatialSite) (j : Fin 3), linfDist3 x 0 ≤ R → (x j).natAbs ≤ R := fun x j hx => by
    have hSup := Finset.le_sup (f := fun k : Fin 3 => (x k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
    simpa [linfDist3] using hSup.trans hx
  have hStep : ∀ (x : SpatialSite) (i : Fin 3), linfDist3 x 0 ≤ R → step3 x i ∈ spatialBox (R + 1) := by
    intro x i hx
    refine mem_spatialBox_iff.mpr fun j => ?_
    have hxj := hCoordLe x j hx
    by_cases hji : j = i
    · subst hji; simp only [step3, Function.update_self]; omega
    · simp only [step3, Function.update_of_ne hji]; omega
  have hX : ∀ x : SpatialSite, linfDist3 x 0 ≤ R → x ∈ spatialBox (R + 1) := fun x hx =>
    mem_spatialBox_iff.mpr fun j => by have := hCoordLe x j hx; omega
  cases p with
  | temp t x i =>
    exact mem_boxPlaqs_temp.mpr ⟨hX x h, hStep x i h⟩
  | space t x pl =>
    refine mem_boxPlaqs_space.mpr ⟨hX x h, hStep x pl.dir1 h, hStep x pl.dir2 h, ?_⟩
    refine mem_spatialBox_iff.mpr fun j => ?_
    have hxj := hCoordLe x j h
    have hNe : pl.dir1 ≠ pl.dir2 := by cases pl <;> decide
    by_cases hj2 : j = pl.dir2
    · subst hj2; simp only [step3, Function.update_self, Function.update_of_ne hNe.symm]; omega
    · by_cases hj1 : j = pl.dir1
      · subst hj1; simp only [step3, Function.update_of_ne hj2, Function.update_self]; omega
      · simp only [step3, Function.update_of_ne hj2, Function.update_of_ne hj1]; omega

lemma liftPlaq_mem_boxPlaqs {Nτ L R : ℕ} [NeZero Nτ] [NeZero L] {p : TorusPlaq Nτ L}
    (hp : torusPlaqBaseDist p ≤ R) : liftPlaq L p ∈ boxPlaqs Nτ (R + 1) := by
  refine mem_boxPlaqs_of_ftPlaqBaseDist_le ?_
  have hDist : ∀ z : TorusSite L, linfDist3 (liftSite L z) 0 = torusLinfDist z 0 := fun z => by
    unfold linfDist3 torusLinfDist
    refine Finset.sup_congr rfl fun i _ => ?_
    simp [liftSite, liftCoord_natAbs]
  cases p with
  | temp t x i => exact (hDist x).le.trans hp
  | space t x pl => exact (hDist x).le.trans hp

end TorusDist

section LocalIso

/-- Map a surface polymer along a plaquette map `f : Plaq₁ → Plaq₂`. -/
def mapSurf {Plaq₁ Plaq₂ : Type*} [DecidableEq Plaq₂] {N : ℕ}
    (f : Plaq₁ → Plaq₂) (γ : SurfPoly Plaq₁ N) : SurfPoly Plaq₂ N :=
  γ.image fun pa => (f pa.1, pa.2)

lemma surfSupp_mapSurf {Plaq₁ Plaq₂ : Type*} [DecidableEq Plaq₁] [DecidableEq Plaq₂] {N : ℕ}
    (f : Plaq₁ → Plaq₂) (γ : SurfPoly Plaq₁ N) :
    surfSupp (mapSurf f γ) = (surfSupp γ).image f := by
  ext q; simp only [surfSupp, mapSurf, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨_, a, ⟨p, a', hpa', hEq⟩, rfl⟩
    simp only [Prod.mk.injEq] at hEq; exact ⟨p, ⟨p, a', hpa', rfl⟩, hEq.1⟩
  · rintro ⟨p, ⟨p', a', hpa', rfl⟩, rfl⟩
    exact ⟨f p', a', ⟨p', a', hpa', rfl⟩, rfl⟩

lemma mapSurf_card_and_activity {Plaq₁ Plaq₂ : Type*} [DecidableEq Plaq₁] [DecidableEq Plaq₂]
    {N : ℕ} [NeZero N] (β : ℝ) {Pset : Finset Plaq₁} (f : Plaq₁ → Plaq₂)
    (hInj : Set.InjOn f (Pset : Set Plaq₁)) {γ : SurfPoly Plaq₁ N} (hV : IsValidSurf Pset γ) :
    (mapSurf f γ).card = γ.card ∧ surfActivity N β (mapSurf f γ) = surfActivity N β γ := by
  have hPairInj : Set.InjOn (fun pa : Plaq₁ × ZMod N => (f pa.1, pa.2)) (γ : Set (Plaq₁ × ZMod N)) := by
    intro x hx y hy hEq
    simp only [Prod.mk.injEq] at hEq
    exact Prod.ext (hInj (hV.1 x hx).1 (hV.1 y hy).1 hEq.1) hEq.2
  exact ⟨Finset.card_image_of_injOn hPairInj, by
    unfold surfActivity mapSurf; rw [Finset.prod_image hPairInj]⟩

lemma projLinkTorus_plLink_eq {Nτ L : ℕ} (p : FTPlaq Nτ) :
    (ftPlaqLinks p).image (projLinkTorus L) = torusPlaqLinks (projPlaqTorus L p) := by
  cases p <;> simp [ftPlaqLinks, torusPlaqLinks, projPlaqTorus, projLinkTorus, projSiteTorus_step3]

@[simp] def ftLinkBase {Nτ : ℕ} : FTLink Nτ → SpatialSite
  | .time _ z => z
  | .space _ z _ => z

lemma projLinkTorus_injOn_plaq {Nτ L R : ℕ} [NeZero Nτ] {p : FTPlaq Nτ} (hp : p ∈ boxPlaqs Nτ R)
    (hLR : 2 * R < L) {e₁ e₂ : FTLink Nτ} (h1 : e₁ ∈ ftPlaqLinks p) (h2 : e₂ ∈ ftPlaqLinks p)
    (hEq : projLinkTorus L e₁ = projLinkTorus L e₂) : e₁ = e₂ := by
  have hIn : ∀ e ∈ ftPlaqLinks p, ftLinkBase e ∈ spatialBox R := by
    intro e he
    cases p with
    | temp t x i =>
      rcases mem_boxPlaqs_temp.mp hp with ⟨hx, hxi⟩
      simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    | space t x pl =>
      rcases mem_boxPlaqs_space.mp hp with ⟨hx, hx1, hx2, _⟩
      simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hS1 := hIn e₁ h1; have hS2 := hIn e₂ h2
  cases e₁ with
  | time t₁ z₁ =>
    cases e₂ with
    | space _ _ _ => simp [projLinkTorus] at hEq
    | time t₂ z₂ =>
      simp only [ftLinkBase] at hS1 hS2
      simp only [projLinkTorus, TorusLink.time.injEq] at hEq
      rw [hEq.1, projSiteTorus_injOn_spatialBox hLR hS1 hS2 hEq.2]
  | space t₁ z₁ i₁ =>
    cases e₂ with
    | time _ _ => simp [projLinkTorus] at hEq
    | space t₂ z₂ i₂ =>
      simp only [ftLinkBase] at hS1 hS2
      simp only [projLinkTorus, TorusLink.space.injEq] at hEq
      rw [hEq.1, projSiteTorus_injOn_spatialBox hLR hS1 hS2 hEq.2.1, hEq.2.2]

lemma torusPlaqCoeff_projPlaq_projLink {Nτ L R : ℕ} [NeZero Nτ] {p : FTPlaq Nτ} (hp : p ∈ boxPlaqs Nτ R)
    (hLR : 2 * R < L) {e : FTLink Nτ} (heBox : ftLinkBase e ∈ spatialBox R) :
    torusPlaqCoeff (projPlaqTorus L p) (projLinkTorus L e) = plaqCoeff p e := by
  have hEqSite : ∀ {x y : SpatialSite}, x ∈ spatialBox R → y ∈ spatialBox R →
      (projSiteTorus L x = projSiteTorus L y ↔ x = y) := fun hx hy =>
    ⟨fun h => projSiteTorus_injOn_spatialBox hLR hx hy h, fun h => by rw [h]⟩
  cases p with
  | temp t x i =>
    rcases mem_boxPlaqs_temp.mp hp with ⟨hx, hxi⟩
    cases e with
    | time t' z =>
      simp only [ftLinkBase] at heBox
      simp [torusPlaqCoeff, plaqCoeff, projPlaqTorus, projLinkTorus, ← projSiteTorus_step3,
        hEqSite heBox hx, hEqSite heBox hxi]
    | space t' z j =>
      simp only [ftLinkBase] at heBox
      simp [torusPlaqCoeff, plaqCoeff, projPlaqTorus, projLinkTorus, hEqSite heBox hx]
  | space t x pl =>
    rcases mem_boxPlaqs_space.mp hp with ⟨hx, hx1, hx2, _⟩
    cases e with
    | time t' z => simp [torusPlaqCoeff, plaqCoeff, projPlaqTorus, projLinkTorus]
    | space t' z j =>
      simp only [ftLinkBase] at heBox
      simp [torusPlaqCoeff, plaqCoeff, projPlaqTorus, projLinkTorus, ← projSiteTorus_step3,
        hEqSite heBox hx, hEqSite heBox hx1, hEqSite heBox hx2]

lemma projPlaqTorus_nbrs_iff {Nτ L R : ℕ} [NeZero Nτ] {p q : FTPlaq Nτ}
    (hp : p ∈ boxPlaqs Nτ R) (hq : q ∈ boxPlaqs Nτ R) (hLR : 2 * R < L) :
    projPlaqTorus L q ∈ torusPlaqNbrs (projPlaqTorus L p) ↔ q ∈ ftPlaqNbrs p := by
  have hLinkBox : ∀ {r : FTPlaq Nτ}, r ∈ boxPlaqs Nτ R → ∀ e ∈ ftPlaqLinks r,
      ftLinkBase e ∈ spatialBox R := by
    intro r hr e he
    cases r with
    | temp t x i =>
      rcases mem_boxPlaqs_temp.mp hr with ⟨hx, hxi⟩
      simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
    | space t x pl =>
      rcases mem_boxPlaqs_space.mp hr with ⟨hx, hx1, hx2, _⟩
      simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hLinkInj : ∀ {e₁ e₂ : FTLink Nτ},
      ftLinkBase e₁ ∈ spatialBox R → ftLinkBase e₂ ∈ spatialBox R →
      projLinkTorus L e₁ = projLinkTorus L e₂ → e₁ = e₂ := by
    intro e₁ e₂ h1 h2 hEq
    cases e₁ with
    | time t₁ z₁ =>
      cases e₂ with
      | space _ _ _ => simp [projLinkTorus] at hEq
      | time t₂ z₂ =>
        simp only [ftLinkBase] at h1 h2
        simp only [projLinkTorus, TorusLink.time.injEq] at hEq
        rw [hEq.1, projSiteTorus_injOn_spatialBox hLR h1 h2 hEq.2]
    | space t₁ z₁ i₁ =>
      cases e₂ with
      | time _ _ => simp [projLinkTorus] at hEq
      | space t₂ z₂ i₂ =>
        simp only [ftLinkBase] at h1 h2
        simp only [projLinkTorus, TorusLink.space.injEq] at hEq
        rw [hEq.1, projSiteTorus_injOn_spatialBox hLR h1 h2 hEq.2.1, hEq.2.2]
  rw [mem_torusPlaqNbrs_iff, mem_ftPlaqNbrs_iff]
  constructor
  · rintro ⟨hne, e', hp', hq'⟩
    rw [← projLinkTorus_plLink_eq] at hp' hq'
    rcases Finset.mem_image.mp hp' with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨e₂, he₂, hEq⟩
    have heEq : e₁ = e₂ := hLinkInj (hLinkBox hp e₁ he₁) (hLinkBox hq e₂ he₂) hEq.symm
    subst heEq
    exact ⟨fun h => hne (by rw [h]), e₁, he₁, he₂⟩
  · rintro ⟨hne, e, hpe, hqe⟩
    refine ⟨fun h => hne (projPlaqTorus_injOn_boxPlaqs hLR hq hp h), projLinkTorus L e, ?_, ?_⟩
    · rw [← projLinkTorus_plLink_eq]; exact Finset.mem_image_of_mem _ hpe
    · rw [← projLinkTorus_plLink_eq]; exact Finset.mem_image_of_mem _ hqe

lemma projPlaqTorus_polyakovPlaqs {Nτ L : ℕ} [NeZero Nτ] [NeZero L] (x : SpatialSite) :
    (polyakovPlaqs Nτ x).image (projPlaqTorus L) = torusPolyakovPlaqs Nτ L (projSiteTorus L x) := by
  have hUnstep : ∀ k : Fin 3, projSiteTorus L (unstep3 x k) = unstepTorus (projSiteTorus L x) k := by
    intro k; funext j; by_cases h : j = k
    · subst h; simp [projSiteTorus, unstep3, unstepTorus]
    · simp [projSiteTorus, unstep3, unstepTorus, h]
  ext q; simp only [polyakovPlaqs, torusPolyakovPlaqs, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and, ftLinkPlaqs, torusLinkPlaqs, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, ⟨t, rfl | rfl | rfl | rfl | rfl | rfl⟩, rfl⟩ <;>
      exact ⟨t, by simp [projPlaqTorus, hUnstep]⟩
  · rintro ⟨t, rfl | rfl | rfl | rfl | rfl | rfl⟩
    · exact ⟨.temp t x 0, ⟨t, by simp⟩, rfl⟩
    · exact ⟨.temp t x 1, ⟨t, by simp⟩, rfl⟩
    · exact ⟨.temp t x 2, ⟨t, by simp⟩, rfl⟩
    · exact ⟨.temp t (unstep3 x 0) 0, ⟨t, by simp⟩, by simp [projPlaqTorus, hUnstep]⟩
    · exact ⟨.temp t (unstep3 x 1) 1, ⟨t, by simp⟩, by simp [projPlaqTorus, hUnstep]⟩
    · exact ⟨.temp t (unstep3 x 2) 2, ⟨t, by simp⟩, by simp [projPlaqTorus, hUnstep]⟩

lemma polyakovPlaqs_subset_boxPlaqs {Nτ R : ℕ} [NeZero Nτ] {x : SpatialSite}
    (hx : x ∈ spatialBox R) : polyakovPlaqs Nτ x ⊆ boxPlaqs Nτ (R + 1) := by
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨t, _, hpt⟩
  simp only [ftLinkPlaqs, Finset.mem_insert, Finset.mem_singleton] at hpt
  have hBox1 : x ∈ spatialBox (R + 1) := spatialBox_mono (Nat.le_succ R) hx
  have hStep : ∀ k : Fin 3, step3 x k ∈ spatialBox (R + 1) := fun k =>
    mem_spatialBox_iff.mpr fun j => by
      have := mem_spatialBox_iff.mp hx j
      by_cases hjk : j = k
      · subst hjk; simp [step3]; omega
      · simp [step3, hjk]; omega
  have hUn : ∀ k : Fin 3, unstep3 x k ∈ spatialBox (R + 1) := fun k =>
    mem_spatialBox_iff.mpr fun j => by
      have := mem_spatialBox_iff.mp hx j
      by_cases hjk : j = k
      · subst hjk; simp [unstep3]; omega
      · simp [unstep3, hjk]; omega
  have hSU : ∀ k : Fin 3, step3 (unstep3 x k) k = x := fun k => by
    funext j; by_cases hjk : j = k
    · subst hjk; simp [step3, unstep3]
    · simp [step3, unstep3, hjk]
  rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mem_boxPlaqs_temp.mpr ⟨hBox1, hStep 0⟩
  · exact mem_boxPlaqs_temp.mpr ⟨hBox1, hStep 1⟩
  · exact mem_boxPlaqs_temp.mpr ⟨hBox1, hStep 2⟩
  · exact mem_boxPlaqs_temp.mpr ⟨hUn 0, (hSU 0).symm ▸ hBox1⟩
  · exact mem_boxPlaqs_temp.mpr ⟨hUn 1, (hSU 1).symm ▸ hBox1⟩
  · exact mem_boxPlaqs_temp.mpr ⟨hUn 2, (hSU 2).symm ▸ hBox1⟩

/-- Gauss-law equivalence between `freeBoxLinks Nτ L` and `TorusLink Nτ L` for any valid surface
supported inside `boxPlaqs Nτ R` (`R + 1 ≤ L`, `2 * R < L`) and any source `x, y ∈ spatialBox R`. -/
lemma gauss_law_mapSurf_iff {Nτ L R N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (hRL : R ≤ L) (hLR : 2 * R < L) {x y : SpatialSite}
    (hx : x ∈ spatialBox R) (hy : y ∈ spatialBox R) (c : ZMod N)
    {γ : SurfPoly (FTPlaq Nτ) N} (hV : IsValidSurf (boxPlaqs Nτ R) γ) :
    (∀ e ∈ (Finset.univ : Finset (TorusLink Nτ L)),
      ∑ z ∈ mapSurf (projPlaqTorus L) γ, (torusPlaqCoeff z.1 e : ZMod N) * z.2 +
        c * ((torusPolyakovCoeff (projSiteTorus L x) e - torusPolyakovCoeff (projSiteTorus L y) e : ℤ) : ZMod N) = 0) ↔
    (∀ e ∈ freeBoxLinks Nτ L,
      ∑ z ∈ γ, (plaqCoeff z.1 e : ZMod N) * z.2 +
        c * ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N) = 0) := by
  have hPairInj : Set.InjOn (fun pa : FTPlaq Nτ × ZMod N => (projPlaqTorus L pa.1, pa.2))
      (γ : Set (FTPlaq Nτ × ZMod N)) := fun a ha b hb hEq => by
    simp only [Prod.mk.injEq] at hEq
    exact Prod.ext (projPlaqTorus_injOn_boxPlaqs hLR (hV.1 a ha).1 (hV.1 b hb).1 hEq.1) hEq.2
  have hEqSite : ∀ {u v : SpatialSite}, u ∈ spatialBox R → v ∈ spatialBox R →
      (projSiteTorus L u = projSiteTorus L v ↔ u = v) := fun hu hv =>
    ⟨fun h => projSiteTorus_injOn_spatialBox hLR hu hv h, fun h => by rw [h]⟩
  have hBoxMatch : ∀ e : FTLink Nτ, ftLinkBase e ∈ spatialBox R →
      (∑ z ∈ mapSurf (projPlaqTorus L) γ, (torusPlaqCoeff z.1 (projLinkTorus L e) : ZMod N) * z.2 +
        c * ((torusPolyakovCoeff (projSiteTorus L x) (projLinkTorus L e) -
          torusPolyakovCoeff (projSiteTorus L y) (projLinkTorus L e) : ℤ) : ZMod N)) =
      (∑ z ∈ γ, (plaqCoeff z.1 e : ZMod N) * z.2 +
        c * ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N)) := by
    intro e heR
    congr 1
    · unfold mapSurf; rw [Finset.sum_image hPairInj]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [torusPlaqCoeff_projPlaq_projLink (hV.1 z hz).1 hLR heR]
    · congr 2; cases e with
      | space _ _ _ => simp [torusPolyakovCoeff, polyakovCoeff, projLinkTorus]
      | time t z =>
        simp only [ftLinkBase] at heR
        simp [torusPolyakovCoeff, polyakovCoeff, projLinkTorus, hEqSite heR hx, hEqSite heR hy]
  have hLinkInFree : ∀ (p : FTPlaq Nτ), p ∈ boxPlaqs Nτ R → ∀ e ∈ ftPlaqLinks p,
      e ∈ freeBoxLinks Nτ L ∧ ftLinkBase e ∈ spatialBox R := by
    intro p hp e he
    cases p with
    | temp t w i =>
      rcases mem_boxPlaqs_temp.mp hp with ⟨hw, hwi⟩
      simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨mem_freeBoxLinks_time.mpr (spatialBox_mono hRL hw), hw⟩
      · exact ⟨mem_freeBoxLinks_space.mpr ⟨spatialBox_mono hRL hw, spatialBox_mono hRL hwi⟩, hw⟩
      · exact ⟨mem_freeBoxLinks_time.mpr (spatialBox_mono hRL hwi), hwi⟩
      · exact ⟨mem_freeBoxLinks_space.mpr ⟨spatialBox_mono hRL hw, spatialBox_mono hRL hwi⟩, hw⟩
    | space t w pl =>
      rcases mem_boxPlaqs_space.mp hp with ⟨hw, hw1, hw2, hw12⟩
      simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨mem_freeBoxLinks_space.mpr ⟨spatialBox_mono hRL hw, spatialBox_mono hRL hw1⟩, hw⟩
      · exact ⟨mem_freeBoxLinks_space.mpr ⟨spatialBox_mono hRL hw1, spatialBox_mono hRL hw12⟩, hw1⟩
      · exact ⟨mem_freeBoxLinks_space.mpr ⟨spatialBox_mono hRL hw2, spatialBox_mono hRL (by rw [step3_comm]; exact hw12)⟩, hw2⟩
      · exact ⟨mem_freeBoxLinks_space.mpr ⟨spatialBox_mono hRL hw, spatialBox_mono hRL hw2⟩, hw⟩
  constructor
  · intro hTorus e heFree
    by_cases hHit : (∃ z ∈ γ, plaqCoeff z.1 e ≠ 0) ∨ polyakovCoeff x e ≠ 0 ∨ polyakovCoeff y e ≠ 0
    · have heR : ftLinkBase e ∈ spatialBox R := by
        rcases hHit with ⟨z, hz, hne⟩ | hpx | hpy
        · exact (hLinkInFree z.1 (hV.1 z hz).1 e (mem_ftPlaqLinks_of_plaqCoeff_ne_zero hne)).2
        · cases e with
          | space _ _ _ => simp [polyakovCoeff] at hpx
          | time t z => simp only [polyakovCoeff] at hpx; split_ifs at hpx with h; subst h; exact hx; exact absurd rfl hpx
        · cases e with
          | space _ _ _ => simp [polyakovCoeff] at hpy
          | time t z => simp only [polyakovCoeff] at hpy; split_ifs at hpy with h; subst h; exact hy; exact absurd rfl hpy
      rw [← hBoxMatch e heR]; exact hTorus (projLinkTorus L e) (Finset.mem_univ _)
    · push Not at hHit; rcases hHit with ⟨h1, h2, h3⟩
      rw [Finset.sum_eq_zero fun z hz => by rw [h1 z hz]; simp, h2, h3]; simp
  · intro hFree e _
    by_cases hHit : (∃ z ∈ γ, torusPlaqCoeff (projPlaqTorus L z.1) e ≠ 0) ∨
        torusPolyakovCoeff (projSiteTorus L x) e ≠ 0 ∨ torusPolyakovCoeff (projSiteTorus L y) e ≠ 0
    · have hEx : ∃ e₀ : FTLink Nτ, projLinkTorus L e₀ = e ∧ e₀ ∈ freeBoxLinks Nτ L ∧
          ftLinkBase e₀ ∈ spatialBox R := by
        rcases hHit with ⟨z, hz, hne⟩ | hpx | hpy
        · have heL := mem_torusPlaqLinks_of_coeff_ne_zero hne
          rw [← projLinkTorus_plLink_eq] at heL
          rcases Finset.mem_image.mp heL with ⟨e₀, he₀, rfl⟩
          exact ⟨e₀, rfl, hLinkInFree z.1 (hV.1 z hz).1 e₀ he₀⟩
        · cases e with
          | space _ _ _ => simp [torusPolyakovCoeff] at hpx
          | time t z =>
            simp only [torusPolyakovCoeff] at hpx; split_ifs at hpx with h
            · exact ⟨.time t x, by simp [projLinkTorus, h], mem_freeBoxLinks_time.mpr (spatialBox_mono hRL hx), hx⟩
            · exact absurd rfl hpx
        · cases e with
          | space _ _ _ => simp [torusPolyakovCoeff] at hpy
          | time t z =>
            simp only [torusPolyakovCoeff] at hpy; split_ifs at hpy with h
            · exact ⟨.time t y, by simp [projLinkTorus, h], mem_freeBoxLinks_time.mpr (spatialBox_mono hRL hy), hy⟩
            · exact absurd rfl hpy
      rcases hEx with ⟨e₀, rfl, he₀Free, he₀R⟩
      rw [hBoxMatch e₀ he₀R]; exact hFree e₀ he₀Free
    · push Not at hHit; rcases hHit with ⟨h1, h2, h3⟩
      unfold mapSurf; rw [Finset.sum_image hPairInj]
      rw [Finset.sum_eq_zero fun z hz => by rw [h1 z hz]; simp, h2, h3]; simp

end LocalIso

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
