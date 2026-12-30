/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaAreaBounds

/-!
# 4D Finite-Temperature Plaquette Link-Adjacency (`degree ≤ 24`) & Local Torus Embedding

Constructs the symmetric link-adjacency graph on 4D plaquettes for both `S¹_{N_τ} × ℤ³`
(`FTPlaq Nτ`) and the periodic spatial torus `S¹_{N_τ} × (ZMod L)^3` (`TorusPlaq Nτ L`):
1. Every plaquette has `≤ 4` boundary links and every link lies on `≤ 6` plaquettes, giving
   uniform adjacency degree `≤ 24` independent of `N_τ ≥ 1` and `L` (`card_ftPlaqNbrs_le_24`,
   `card_torusPlaqNbrs_le_24`).
2. `ftPlaqBaseDist` is 1-Lipschitz along `ftPlaqNbrs` (`ftPlaqBaseDist_adj_le`).
3. For `2 * R + 3 ≤ L`, the canonical projection `ℤ³ → (ZMod L)^3` embeds `boxPlaqs Nτ R`
   isomorphically into `TorusPlaq Nτ L`, preserving all link incidences and adjacencies.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators

section FTPlaqAdjacency

/-- The 4 boundary links of a plaquette on `S¹_{N_τ} × ℤ³`. -/
def ftPlaqLinks {Nτ : ℕ} : FTPlaq Nτ → Finset (FTLink Nτ)
  | .temp t x i =>
      {.time t x, .space (t + 1) x i, .time t (step3 x i), .space t x i}
  | .space t x pl =>
      {.space t x pl.dir1, .space t (step3 x pl.dir1) pl.dir2,
       .space t (step3 x pl.dir2) pl.dir1, .space t x pl.dir2}

lemma card_ftPlaqLinks_le_4 {Nτ : ℕ} (p : FTPlaq Nτ) : (ftPlaqLinks p).card ≤ 4 := by
  cases p <;> unfold ftPlaqLinks <;>
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))

lemma mem_ftPlaqLinks_of_plaqCoeff_ne_zero {Nτ : ℕ} {p : FTPlaq Nτ} {e : FTLink Nτ}
    (h : plaqCoeff p e ≠ 0) : e ∈ ftPlaqLinks p := by
  cases p with
  | temp t x i =>
    by_contra hnot
    simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    simp [plaqCoeff, h1, h2, h3, h4] at h
  | space t x pl =>
    by_contra hnot
    simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    simp [plaqCoeff, h1, h2, h3, h4] at h

/-- The `≤ 6` plaquettes incident to a link on `S¹_{N_τ} × ℤ³`. -/
def ftLinkPlaqs {Nτ : ℕ} : FTLink Nτ → Finset (FTPlaq Nτ)
  | .time t x =>
      {.temp t x 0, .temp t x 1, .temp t x 2,
       .temp t (unstep3 x 0) 0, .temp t (unstep3 x 1) 1, .temp t (unstep3 x 2) 2}
  | .space t x i =>
      match i with
      | ⟨0, _⟩ => {.temp t x 0, .temp (t - 1) x 0,
                   .space t x .xy, .space t (unstep3 x 1) .xy,
                   .space t x .xz, .space t (unstep3 x 2) .xz}
      | ⟨1, _⟩ => {.temp t x 1, .temp (t - 1) x 1,
                   .space t x .xy, .space t (unstep3 x 0) .xy,
                   .space t x .yz, .space t (unstep3 x 2) .yz}
      | ⟨2, _⟩ => {.temp t x 2, .temp (t - 1) x 2,
                   .space t x .xz, .space t (unstep3 x 0) .xz,
                   .space t x .yz, .space t (unstep3 x 1) .yz}

lemma card_ftLinkPlaqs_le_6 {Nτ : ℕ} (e : FTLink Nτ) : (ftLinkPlaqs e).card ≤ 6 := by
  have h6 : ∀ (a b c d f g : FTPlaq Nτ), ({a, b, c, d, f, g} : Finset (FTPlaq Nτ)).card ≤ 6 :=
    fun a b c d f g =>
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))))))))
  cases e with
  | time t x => exact h6 _ _ _ _ _ _
  | space t x i => fin_cases i <;> exact h6 _ _ _ _ _ _

lemma mem_ftLinkPlaqs_iff {Nτ : ℕ} (p : FTPlaq Nτ) (e : FTLink Nτ) :
    p ∈ ftLinkPlaqs e ↔ e ∈ ftPlaqLinks p := by
  have hS : ∀ (a b : SpatialSite) (k : Fin 3), a = unstep3 b k ↔ b = step3 a k := fun a b k =>
    ⟨fun h => by rw [h, step3_unstep3], fun h => by rw [h, unstep3_step3]⟩
  have hT : ∀ (a b : ZMod Nτ), a = b - 1 ↔ b = a + 1 := fun a b =>
    ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  cases p with
  | temp t x i =>
    cases e with
    | time t' z =>
      fin_cases i <;> simp [ftPlaqLinks, ftLinkPlaqs, hS] <;> tauto
    | space t' z j =>
      fin_cases i <;> fin_cases j <;> simp [ftPlaqLinks, ftLinkPlaqs, hT] <;> tauto
  | space t x pl =>
    cases e with
    | time t' z => simp [ftPlaqLinks, ftLinkPlaqs]
    | space t' z j =>
      cases pl <;> fin_cases j <;>
        simp [ftPlaqLinks, ftLinkPlaqs, SpatialPlane.dir1, SpatialPlane.dir2, hS] <;> tauto

/-- Symmetric link-adjacency neighborhood on `FTPlaq Nτ`. -/
def ftPlaqNbrs {Nτ : ℕ} (p : FTPlaq Nτ) : Finset (FTPlaq Nτ) :=
  ((ftPlaqLinks p).biUnion ftLinkPlaqs).erase p

lemma mem_ftPlaqNbrs_iff {Nτ : ℕ} {p q : FTPlaq Nτ} :
    q ∈ ftPlaqNbrs p ↔ q ≠ p ∧ ∃ e : FTLink Nτ, e ∈ ftPlaqLinks p ∧ e ∈ ftPlaqLinks q := by
  simp only [ftPlaqNbrs, Finset.mem_erase, Finset.mem_biUnion, mem_ftLinkPlaqs_iff]

lemma ftPlaqNbrs_symm {Nτ : ℕ} {p q : FTPlaq Nτ} : q ∈ ftPlaqNbrs p ↔ p ∈ ftPlaqNbrs q := by
  simp only [mem_ftPlaqNbrs_iff]
  exact ⟨fun ⟨hne, e, h1, h2⟩ => ⟨hne.symm, e, h2, h1⟩,
    fun ⟨hne, e, h2, h1⟩ => ⟨hne.symm, e, h1, h2⟩⟩

/-- **Uniform Degree Bound (`D ≤ 24`, independent of `N_τ` and `L`):** -/
lemma card_ftPlaqNbrs_le_24 {Nτ : ℕ} (p : FTPlaq Nτ) : (ftPlaqNbrs p).card ≤ 24 := by
  calc (ftPlaqNbrs p).card ≤ ((ftPlaqLinks p).biUnion ftLinkPlaqs).card := Finset.card_erase_le
    _ ≤ ∑ e ∈ ftPlaqLinks p, (ftLinkPlaqs e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ ftPlaqLinks p, 6 := Finset.sum_le_sum fun e _ => card_ftLinkPlaqs_le_6 e
    _ = (ftPlaqLinks p).card * 6 := by simp
    _ ≤ 4 * 6 := Nat.mul_le_mul_right 6 (card_ftPlaqLinks_le_4 p)

lemma mem_ftPlaqNbrs_of_shared_link {Nτ : ℕ} {p q : FTPlaq Nτ} {e : FTLink Nτ}
    (hne : q ≠ p) (hp : plaqCoeff p e ≠ 0) (hq : plaqCoeff q e ≠ 0) :
    q ∈ ftPlaqNbrs p :=
  mem_ftPlaqNbrs_iff.mpr ⟨hne, e, mem_ftPlaqLinks_of_plaqCoeff_ne_zero hp,
    mem_ftPlaqLinks_of_plaqCoeff_ne_zero hq⟩

/-- Base spatial site of a plaquette on `S¹_{N_τ} × ℤ³`. -/
def ftPlaqBase {Nτ : ℕ} : FTPlaq Nτ → SpatialSite
  | .temp _ x _ => x
  | .space _ x _ => x

/-- Spatial `ℓ_∞` distance of a plaquette's base site from the origin. -/
def ftPlaqBaseDist {Nτ : ℕ} (p : FTPlaq Nτ) : ℕ := linfDist3 (ftPlaqBase p) 0

/-- Base spatial site of a link on `S¹_{N_τ} × ℤ³`. -/
private def ftLinkSite {Nτ : ℕ} : FTLink Nτ → SpatialSite
  | .time _ x => x
  | .space _ x _ => x

private lemma ftPlaqLinks_coord_bounds {Nτ : ℕ} {p : FTPlaq Nτ} {e : FTLink Nτ}
    (he : e ∈ ftPlaqLinks p) (j : Fin 3) :
    ftPlaqBase p j ≤ ftLinkSite e j ∧ ftLinkSite e j ≤ ftPlaqBase p j + 1 := by
  cases p with
  | temp t x i =>
    simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals simp only [ftPlaqBase, ftLinkSite]
    · omega
    · omega
    · by_cases h : j = i <;> simp [step3, h]
    · omega
  | space t x pl =>
    simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    all_goals simp only [ftPlaqBase, ftLinkSite]
    · omega
    · by_cases h : j = pl.dir1 <;> simp [step3, h]
    · by_cases h : j = pl.dir2 <;> simp [step3, h]
    · omega

/-- Link-adjacent plaquettes have base sites within `ℓ_∞`-distance `≤ 1`. -/
lemma linfDist3_ftPlaqBase_le_one {Nτ : ℕ} {p q : FTPlaq Nτ} (h : q ∈ ftPlaqNbrs p) :
    linfDist3 (ftPlaqBase p) (ftPlaqBase q) ≤ 1 := by
  rcases (mem_ftPlaqNbrs_iff.mp h).2 with ⟨e, hp, hq⟩
  refine Finset.sup_le fun j _ => ?_
  have h1 := ftPlaqLinks_coord_bounds hp j
  have h2 := ftPlaqLinks_coord_bounds hq j
  omega

/-- `ftPlaqBaseDist` is 1-Lipschitz along `ftPlaqNbrs`. -/
lemma ftPlaqBaseDist_adj_le {Nτ : ℕ} {p q : FTPlaq Nτ} (h : q ∈ ftPlaqNbrs p) :
    ftPlaqBaseDist q ≤ ftPlaqBaseDist p + 1 := by
  have hd := linfDist3_ftPlaqBase_le_one h
  unfold ftPlaqBaseDist linfDist3
  refine Finset.sup_le fun j _ => ?_
  have h1 : Int.natAbs (ftPlaqBase p j - ftPlaqBase q j) ≤ 1 :=
    le_trans (Finset.le_sup (f := fun k => Int.natAbs (ftPlaqBase p k - ftPlaqBase q k)) (Finset.mem_univ j)) hd
  have h2 : Int.natAbs (ftPlaqBase p j - (0 : SpatialSite) j) ≤
      Finset.univ.sup (fun k => Int.natAbs (ftPlaqBase p k - (0 : SpatialSite) k)) :=
    Finset.le_sup (f := fun k => Int.natAbs (ftPlaqBase p k - (0 : SpatialSite) k)) (Finset.mem_univ j)
  simp only [Pi.zero_apply, sub_zero] at h2 ⊢
  omega

/-- Plaquettes incident to the Polyakov loop at spatial site `x`. -/
def polyakovPlaqs (Nτ : ℕ) [NeZero Nτ] (x : SpatialSite) : Finset (FTPlaq Nτ) :=
  (Finset.univ : Finset (ZMod Nτ)).biUnion fun t => ftLinkPlaqs (.time t x)

lemma card_polyakovPlaqs_le (Nτ : ℕ) [NeZero Nτ] (x : SpatialSite) :
    (polyakovPlaqs Nτ x).card ≤ 6 * Nτ := by
  calc (polyakovPlaqs Nτ x).card
      ≤ ∑ t : ZMod Nτ, (ftLinkPlaqs (.time t x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : ZMod Nτ, 6 := Finset.sum_le_sum fun t _ => card_ftLinkPlaqs_le_6 _
    _ = Nτ * 6 := by simp [ZMod.card]
    _ = 6 * Nτ := by ring

end FTPlaqAdjacency

/-! ### 2. Torus Plaquette Link-Adjacency (`degree ≤ 24`) & Local Embedding -/

section TorusPlaqAdjacency

/-- Unstep a torus site by `-1` in coordinate `i`. -/
def unstepTorus {L : ℕ} (x : TorusSite L) (i : Fin 3) : TorusSite L :=
  Function.update x i (x i - 1)

lemma stepTorus_unstepTorus {L : ℕ} (x : TorusSite L) (i : Fin 3) :
    stepTorus (unstepTorus x i) i = x := by
  funext j; by_cases h : j = i
  · subst h; simp [stepTorus, unstepTorus]
  · simp [stepTorus, unstepTorus, h]

lemma unstepTorus_stepTorus {L : ℕ} (x : TorusSite L) (i : Fin 3) :
    unstepTorus (stepTorus x i) i = x := by
  funext j; by_cases h : j = i
  · subst h; simp [stepTorus, unstepTorus]
  · simp [stepTorus, unstepTorus, h]

/-- The 4 boundary links of a torus plaquette on `S¹_{N_τ} × (ZMod L)^3`. -/
def torusPlaqLinks {Nτ L : ℕ} : TorusPlaq Nτ L → Finset (TorusLink Nτ L)
  | .temp t x i =>
      {.time t x, .space (t + 1) x i, .time t (stepTorus x i), .space t x i}
  | .space t x pl =>
      {.space t x pl.dir1, .space t (stepTorus x pl.dir1) pl.dir2,
       .space t (stepTorus x pl.dir2) pl.dir1, .space t x pl.dir2}

lemma card_torusPlaqLinks_le_4 {Nτ L : ℕ} (p : TorusPlaq Nτ L) : (torusPlaqLinks p).card ≤ 4 := by
  cases p <;> unfold torusPlaqLinks <;>
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))

lemma mem_torusPlaqLinks_of_coeff_ne_zero {Nτ L : ℕ} {p : TorusPlaq Nτ L} {e : TorusLink Nτ L}
    (h : torusPlaqCoeff p e ≠ 0) : e ∈ torusPlaqLinks p := by
  cases p with
  | temp t x i =>
    by_contra hnot
    simp only [torusPlaqLinks, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    simp [torusPlaqCoeff, h1, h2, h3, h4] at h
  | space t x pl =>
    by_contra hnot
    simp only [torusPlaqLinks, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    simp [torusPlaqCoeff, h1, h2, h3, h4] at h

/-- The `≤ 6` torus plaquettes incident to a torus link. -/
def torusLinkPlaqs {Nτ L : ℕ} : TorusLink Nτ L → Finset (TorusPlaq Nτ L)
  | .time t x =>
      {.temp t x 0, .temp t x 1, .temp t x 2,
       .temp t (unstepTorus x 0) 0, .temp t (unstepTorus x 1) 1, .temp t (unstepTorus x 2) 2}
  | .space t x i =>
      match i with
      | ⟨0, _⟩ => {.temp t x 0, .temp (t - 1) x 0,
                   .space t x .xy, .space t (unstepTorus x 1) .xy,
                   .space t x .xz, .space t (unstepTorus x 2) .xz}
      | ⟨1, _⟩ => {.temp t x 1, .temp (t - 1) x 1,
                   .space t x .xy, .space t (unstepTorus x 0) .xy,
                   .space t x .yz, .space t (unstepTorus x 2) .yz}
      | ⟨2, _⟩ => {.temp t x 2, .temp (t - 1) x 2,
                   .space t x .xz, .space t (unstepTorus x 0) .xz,
                   .space t x .yz, .space t (unstepTorus x 1) .yz}

lemma card_torusLinkPlaqs_le_6 {Nτ L : ℕ} (e : TorusLink Nτ L) : (torusLinkPlaqs e).card ≤ 6 := by
  have h6 : ∀ (a b c d f g : TorusPlaq Nτ L), ({a, b, c, d, f, g} : Finset (TorusPlaq Nτ L)).card ≤ 6 :=
    fun a b c d f g =>
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))))))))
  cases e with
  | time t x => exact h6 _ _ _ _ _ _
  | space t x i => fin_cases i <;> exact h6 _ _ _ _ _ _

lemma mem_torusLinkPlaqs_iff {Nτ L : ℕ} (p : TorusPlaq Nτ L) (e : TorusLink Nτ L) :
    p ∈ torusLinkPlaqs e ↔ e ∈ torusPlaqLinks p := by
  have hS : ∀ (a b : TorusSite L) (k : Fin 3), a = unstepTorus b k ↔ b = stepTorus a k := fun a b k =>
    ⟨fun h => by rw [h, stepTorus_unstepTorus], fun h => by rw [h, unstepTorus_stepTorus]⟩
  have hT : ∀ (a b : ZMod Nτ), a = b - 1 ↔ b = a + 1 := fun a b =>
    ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  cases p with
  | temp t x i =>
    cases e with
    | time t' z =>
      fin_cases i <;> simp [torusPlaqLinks, torusLinkPlaqs, hS] <;> tauto
    | space t' z j =>
      fin_cases i <;> fin_cases j <;> simp [torusPlaqLinks, torusLinkPlaqs, hT] <;> tauto
  | space t x pl =>
    cases e with
    | time t' z => simp [torusPlaqLinks, torusLinkPlaqs]
    | space t' z j =>
      cases pl <;> fin_cases j <;>
        simp [torusPlaqLinks, torusLinkPlaqs, SpatialPlane.dir1, SpatialPlane.dir2, hS] <;> tauto

/-- Symmetric link-adjacency neighborhood on `TorusPlaq Nτ L`. -/
def torusPlaqNbrs {Nτ L : ℕ} (p : TorusPlaq Nτ L) : Finset (TorusPlaq Nτ L) :=
  ((torusPlaqLinks p).biUnion torusLinkPlaqs).erase p

lemma mem_torusPlaqNbrs_iff {Nτ L : ℕ} {p q : TorusPlaq Nτ L} :
    q ∈ torusPlaqNbrs p ↔ q ≠ p ∧ ∃ e : TorusLink Nτ L, e ∈ torusPlaqLinks p ∧ e ∈ torusPlaqLinks q := by
  simp only [torusPlaqNbrs, Finset.mem_erase, Finset.mem_biUnion, mem_torusLinkPlaqs_iff]

lemma torusPlaqNbrs_symm {Nτ L : ℕ} {p q : TorusPlaq Nτ L} :
    q ∈ torusPlaqNbrs p ↔ p ∈ torusPlaqNbrs q := by
  simp only [mem_torusPlaqNbrs_iff]
  exact ⟨fun ⟨hne, e, h1, h2⟩ => ⟨hne.symm, e, h2, h1⟩,
    fun ⟨hne, e, h2, h1⟩ => ⟨hne.symm, e, h1, h2⟩⟩

lemma card_torusPlaqNbrs_le_24 {Nτ L : ℕ} (p : TorusPlaq Nτ L) : (torusPlaqNbrs p).card ≤ 24 := by
  calc (torusPlaqNbrs p).card ≤ ((torusPlaqLinks p).biUnion torusLinkPlaqs).card := Finset.card_erase_le
    _ ≤ ∑ e ∈ torusPlaqLinks p, (torusLinkPlaqs e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ torusPlaqLinks p, 6 := Finset.sum_le_sum fun e _ => card_torusLinkPlaqs_le_6 e
    _ = (torusPlaqLinks p).card * 6 := by simp
    _ ≤ 4 * 6 := Nat.mul_le_mul_right 6 (card_torusPlaqLinks_le_4 p)

/-- Torus plaquettes incident to the Polyakov loop at `x : TorusSite L`. -/
def torusPolyakovPlaqs (Nτ L : ℕ) [NeZero Nτ] (x : TorusSite L) : Finset (TorusPlaq Nτ L) :=
  (Finset.univ : Finset (ZMod Nτ)).biUnion fun t => torusLinkPlaqs (.time t x)

lemma card_torusPolyakovPlaqs_le (Nτ L : ℕ) [NeZero Nτ] (x : TorusSite L) :
    (torusPolyakovPlaqs Nτ L x).card ≤ 6 * Nτ := by
  calc (torusPolyakovPlaqs Nτ L x).card
      ≤ ∑ t : ZMod Nτ, (torusLinkPlaqs (.time t x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t : ZMod Nτ, 6 := Finset.sum_le_sum fun _ _ => card_torusLinkPlaqs_le_6 _
    _ = Nτ * 6 := by simp [ZMod.card]
    _ = 6 * Nτ := by ring

/-- Canonical projection from `ℤ³` to `(ZMod L)^3`. -/
def projSiteTorus (L : ℕ) (x : SpatialSite) : TorusSite L := fun i => (x i : ZMod L)

/-- Canonical projection from `FTLink Nτ` to `TorusLink Nτ L`. -/
def projLinkTorus {Nτ : ℕ} (L : ℕ) : FTLink Nτ → TorusLink Nτ L
  | .time t x => .time t (projSiteTorus L x)
  | .space t x i => .space t (projSiteTorus L x) i

/-- Canonical projection from `FTPlaq Nτ` to `TorusPlaq Nτ L`. -/
def projPlaqTorus {Nτ : ℕ} (L : ℕ) : FTPlaq Nτ → TorusPlaq Nτ L
  | .temp t x i => .temp t (projSiteTorus L x) i
  | .space t x pl => .space t (projSiteTorus L x) pl

lemma projSiteTorus_step3 (L : ℕ) (x : SpatialSite) (i : Fin 3) :
    projSiteTorus L (step3 x i) = stepTorus (projSiteTorus L x) i := by
  funext j; by_cases h : j = i
  · subst h; simp [projSiteTorus, step3, stepTorus]
  · simp [projSiteTorus, step3, stepTorus, h]

lemma projSiteTorus_injOn_spatialBox {L R : ℕ} (hLR : 2 * R < L) :
    Set.InjOn (projSiteTorus L) (spatialBox R : Set SpatialSite) := by
  intro x hx y hy hEq
  funext i
  have hx1 := mem_spatialBox_iff.mp hx i
  have hy1 := mem_spatialBox_iff.mp hy i
  have hMod : ((x i - y i : ℤ) : ZMod L) = 0 := by
    have := congrFun hEq i; simp only [projSiteTorus] at this; rw [Int.cast_sub, sub_eq_zero]; exact this
  have hDvd : (L : ℤ) ∣ (x i - y i) := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) L).mp hMod
  rcases hDvd with ⟨k, hk⟩
  have hBound : |(x i - y i : ℤ)| < (L : ℤ) := by rw [abs_lt]; omega
  by_cases hk0 : k = 0
  · subst hk0; omega
  · exfalso
    have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
    have hLpos : (0 : ℤ) < (L : ℤ) := by omega
    have hAbs : (L : ℤ) ≤ |(L : ℤ) * k| := by
      rw [abs_mul, abs_of_pos hLpos]; nlinarith
    rw [← hk] at hAbs; omega

lemma projPlaqTorus_injOn_boxPlaqs {Nτ L R : ℕ} [NeZero Nτ] (hLR : 2 * R < L) :
    Set.InjOn (projPlaqTorus (Nτ := Nτ) L) (boxPlaqs Nτ R : Set (FTPlaq Nτ)) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  cases p₁ with
  | temp t₁ x₁ i₁ =>
    cases p₂ with
    | space _ _ _ => simp [projPlaqTorus] at hEq
    | temp t₂ x₂ i₂ =>
      simp only [projPlaqTorus, TorusPlaq.temp.injEq] at hEq
      rcases hEq with ⟨rfl, hx, rfl⟩
      rw [projSiteTorus_injOn_spatialBox hLR (mem_boxPlaqs_temp.mp hp₁).1 (mem_boxPlaqs_temp.mp hp₂).1 hx]
  | space t₁ x₁ pl₁ =>
    cases p₂ with
    | temp _ _ _ => simp [projPlaqTorus] at hEq
    | space t₂ x₂ pl₂ =>
      simp only [projPlaqTorus, TorusPlaq.space.injEq] at hEq
      rcases hEq with ⟨rfl, hx, rfl⟩
      rw [projSiteTorus_injOn_spatialBox hLR (mem_boxPlaqs_space.mp hp₁).1 (mem_boxPlaqs_space.mp hp₂).1 hx]

end TorusPlaqAdjacency

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
