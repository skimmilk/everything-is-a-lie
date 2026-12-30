/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaColdBC

/-!
# Low-Temperature 3-Cube Cocycle Polymers & Kotecký–Preiss Decay on the Periodic 4-Torus `T⁴(L)`

Constructs the 3-cube cocycle polymer expansion on the periodic 4-torus `T⁴(L) = (ZMod L)⁴`
(`[NeZero L]`) with uniform degree `≤ 20`, Klarner–Peierls frontier counting, two-weight
Kotecký–Preiss decay (`a γ = |γ|`, `b γ = 2 * |γ|`) throughout `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`,
and the exponential large-cluster tail bound `∑_{|γ| ≥ M} z γ * exp |γ| ≤ 12 * L^4 / (1 - q₂) * q₂^M`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 PlaqZ4)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

/-! ### 1. 3-Cubes, Incidence, Adjacency & Uniform Degree Bound (`≤ 20`) on `T⁴(L)` -/

/-- Elementary 3-cube on `T⁴(L)`: `(σ, v)` where `σ : Fin 4` is the omitted axis. -/
abbrev TorusCube3 (L : ℕ) := Fin 4 × TorusSite4D L

/-- The 6 plaquette faces of an elementary 3-cube `c = (σ, v)` on `T⁴(L)`. -/
def torusCube3Faces (L : ℕ) (c : TorusCube3 L) : Finset (TorusPlaq4D L) :=
  let μ := (cube3Dirs c.1).1; let ν := (cube3Dirs c.1).2.1; let ρ := (cube3Dirs c.1).2.2
  let h := cube3Dirs_lt c.1
  {(⟨(μ, ν), h.1⟩, c.2), (⟨(μ, ν), h.1⟩, torusStep L c.2 ρ),
   (⟨(μ, ρ), lt_trans h.1 h.2⟩, c.2), (⟨(μ, ρ), lt_trans h.1 h.2⟩, torusStep L c.2 ν),
   (⟨(ν, ρ), h.2⟩, c.2), (⟨(ν, ρ), h.2⟩, torusStep L c.2 μ)}

lemma card_torusCube3Faces_le_six (L : ℕ) (c : TorusCube3 L) :
    (torusCube3Faces L c).card ≤ 6 := by
  unfold torusCube3Faces
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))))

/-- Mod-2 3-cube coboundary on `T⁴(L)`. -/
def torusCoboundary (L : ℕ) (ω : Finset (TorusPlaq4D L)) (c : TorusCube3 L) : ZMod 2 :=
  ∑ p ∈ torusCube3Faces L c, if p ∈ ω then (1 : ZMod 2) else 0

lemma torusCoboundary_disjoint_union {L : ℕ} {A B : Finset (TorusPlaq4D L)}
    (h : Disjoint A B) (c : TorusCube3 L) :
    torusCoboundary L (A ∪ B) c = torusCoboundary L A c + torusCoboundary L B c := by
  simp only [torusCoboundary, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hA : p ∈ A <;> by_cases hB : p ∈ B
  · exact absurd hB (Finset.disjoint_left.mp h hA)
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

/-- The 4 elementary 3-cubes on `T⁴(L)` containing a given plaquette `p`. -/
def torusIncidentCubes (L : ℕ) (p : TorusPlaq4D L) : Finset (TorusCube3 L) :=
  match p.1.1.1.1, p.1.1.2.1 with
  | 0, 1 => {(3, p.2), (3, torusStepBack L p.2 2), (2, p.2), (2, torusStepBack L p.2 3)}
  | 0, 2 => {(3, p.2), (3, torusStepBack L p.2 1), (1, p.2), (1, torusStepBack L p.2 3)}
  | 0, 3 => {(2, p.2), (2, torusStepBack L p.2 1), (1, p.2), (1, torusStepBack L p.2 2)}
  | 1, 2 => {(3, p.2), (3, torusStepBack L p.2 0), (0, p.2), (0, torusStepBack L p.2 3)}
  | 1, 3 => {(2, p.2), (2, torusStepBack L p.2 0), (0, p.2), (0, torusStepBack L p.2 2)}
  | 2, 3 => {(1, p.2), (1, torusStepBack L p.2 0), (0, p.2), (0, torusStepBack L p.2 1)}
  | _, _ => ∅

lemma torusStep_torusStepBack (L : ℕ) (v : TorusSite4D L) (μ : Fin 4) :
    torusStep L (torusStepBack L v μ) μ = v := funext fun ρ => by
  by_cases h : ρ = μ <;> simp [torusStep, torusStepBack, h]

lemma torusStepBack_torusStep (L : ℕ) (v : TorusSite4D L) (μ : Fin 4) :
    torusStepBack L (torusStep L v μ) μ = v := funext fun ρ => by
  by_cases h : ρ = μ <;> simp [torusStep, torusStepBack, h]

lemma card_torusIncidentCubes_le_four (L : ℕ) (p : TorusPlaq4D L) :
    (torusIncidentCubes L p).card ≤ 4 := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  have h4 : ∀ (a b c d : TorusCube3 L), ({a, b, c, d} : Finset _).card ≤ 4 := fun a b c d =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    try (exfalso; revert hlt; decide)
  all_goals exact h4 _ _ _ _

lemma mem_torusCube3Faces_of_mem_incident {L : ℕ} {p : TorusPlaq4D L} {c : TorusCube3 L}
    (h : c ∈ torusIncidentCubes L p) : p ∈ torusCube3Faces L c := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    simp [torusIncidentCubes] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;>
    simp [torusCube3Faces, cube3Dirs, torusStep_torusStepBack]

lemma mem_torusIncidentCubes_of_mem_faces {L : ℕ} {p : TorusPlaq4D L} {c : TorusCube3 L}
    (h : p ∈ torusCube3Faces L c) : c ∈ torusIncidentCubes L p := by
  rcases c with ⟨σ, w⟩
  fin_cases σ <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    simp only [torusCube3Faces, cube3Dirs, Finset.mem_insert, Finset.mem_singleton] at h <;>
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [torusIncidentCubes, torusStepBack_torusStep]

/-- Two plaquettes on `T⁴(L)` share an elementary 3-cube. -/
def torusSharesCube (L : ℕ) (p q : TorusPlaq4D L) : Prop :=
  ∃ c ∈ torusIncidentCubes L p, q ∈ torusCube3Faces L c

instance instDecidableRelTorusSharesCube (L : ℕ) : DecidableRel (torusSharesCube L) := fun _ _ => by
  unfold torusSharesCube; infer_instance

lemma torusSharesCube_iff {L : ℕ} {p q : TorusPlaq4D L} :
    torusSharesCube L p q ↔ ∃ c : TorusCube3 L, p ∈ torusCube3Faces L c ∧ q ∈ torusCube3Faces L c :=
  ⟨fun ⟨c, hc, hq⟩ => ⟨c, mem_torusCube3Faces_of_mem_incident hc, hq⟩,
   fun ⟨c, hp, hq⟩ => ⟨c, mem_torusIncidentCubes_of_mem_faces hp, hq⟩⟩

lemma torusSharesCube_refl (L : ℕ) (p : TorusPlaq4D L) : torusSharesCube L p p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    try (exfalso; revert hlt; decide)
  · exact ⟨(3, v), by simp [torusIncidentCubes], by simp [torusCube3Faces, cube3Dirs]⟩
  · exact ⟨(3, v), by simp [torusIncidentCubes], by simp [torusCube3Faces, cube3Dirs]⟩
  · exact ⟨(2, v), by simp [torusIncidentCubes], by simp [torusCube3Faces, cube3Dirs]⟩
  · exact ⟨(3, v), by simp [torusIncidentCubes], by simp [torusCube3Faces, cube3Dirs]⟩
  · exact ⟨(2, v), by simp [torusIncidentCubes], by simp [torusCube3Faces, cube3Dirs]⟩
  · exact ⟨(1, v), by simp [torusIncidentCubes], by simp [torusCube3Faces, cube3Dirs]⟩

lemma torusSharesCube_symm {L : ℕ} {p q : TorusPlaq4D L} (h : torusSharesCube L p q) :
    torusSharesCube L q p := by
  rw [torusSharesCube_iff] at h ⊢; rcases h with ⟨c, hp, hq⟩; exact ⟨c, hq, hp⟩

/-- The `≤ 20` plaquettes distinct from `p` sharing a 3-cube with `p` on `T⁴(L)`. -/
def torusCubeNeighbors (L : ℕ) (p : TorusPlaq4D L) : Finset (TorusPlaq4D L) :=
  ((torusIncidentCubes L p).biUnion (torusCube3Faces L)).erase p

lemma mem_torusCubeNeighbors_iff {L : ℕ} {p q : TorusPlaq4D L} :
    q ∈ torusCubeNeighbors L p ↔ q ≠ p ∧ torusSharesCube L p q := by
  simp only [torusCubeNeighbors, Finset.mem_erase, Finset.mem_biUnion, torusSharesCube]

theorem card_torusCubeNeighbors_le_twenty (L : ℕ) (p : TorusPlaq4D L) :
    (torusCubeNeighbors L p).card ≤ 20 := by
  have hSub : torusCubeNeighbors L p ⊆
      (torusIncidentCubes L p).biUnion (fun c => (torusCube3Faces L c).erase p) := fun q hq => by
    rcases Finset.mem_erase.mp hq with ⟨hne, hB⟩; rcases Finset.mem_biUnion.mp hB with ⟨c, hc, hqc⟩
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_erase.mpr ⟨hne, hqc⟩⟩
  calc (torusCubeNeighbors L p).card
      ≤ ((torusIncidentCubes L p).biUnion (fun c => (torusCube3Faces L c).erase p)).card := Finset.card_le_card hSub
    _ ≤ ∑ c ∈ torusIncidentCubes L p, ((torusCube3Faces L c).erase p).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ torusIncidentCubes L p, 5 := Finset.sum_le_sum fun c hc => by
        rw [Finset.card_erase_of_mem (mem_torusCube3Faces_of_mem_incident hc)]
        have := card_torusCube3Faces_le_six L c; omega
    _ = (torusIncidentCubes L p).card * 5 := by simp
    _ ≤ 20 := by have := card_torusIncidentCubes_le_four L p; omega

lemma torusPlaqDist_le_one_of_sharesCube {L : ℕ} [NeZero L] {p q : TorusPlaq4D L}
    (h : torusSharesCube L p q) : torusPlaqDist L p q ≤ 1 := by
  rcases torusSharesCube_iff.mp h with ⟨c, hp, hq⟩
  have hFace : ∀ {r : TorusPlaq4D L}, r ∈ torusCube3Faces L c →
      ∀ ρ : Fin 4, r.2 ρ = c.2 ρ ∨ r.2 ρ = c.2 ρ + 1 := fun {r} hr ρ => by
    rcases c with ⟨σ, w⟩
    fin_cases σ <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
      simp only [torusCube3Faces, cube3Dirs, Finset.mem_insert, Finset.mem_singleton] at hr <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [torusStep] <;> (try split_ifs) <;> simp
  refine Finset.sup_le fun ρ _ => ?_
  rcases hFace hp ρ with hp0 | hp1 <;> rcases hFace hq ρ with hq0 | hq1
  · rw [hp0, hq0, zmodLeeDist_self]; omega
  · rw [hp0, hq1]; exact zmodLeeDist_add_one_le (L := L) (c.2 ρ)
  · rw [hp1, hq0, zmodLeeDist_symm]; exact zmodLeeDist_add_one_le (L := L) (c.2 ρ)
  · rw [hp1, hq1, zmodLeeDist_self]; omega

/-! ### 2. 3-Cube Clusters, Cocycle Polymers & Klarner–Peierls Counting on `T⁴(L)` -/

def torusCubeAdjIn (L : ℕ) (S : Finset (TorusPlaq4D L)) (p q : TorusPlaq4D L) : Prop :=
  p ∈ S ∧ q ∈ S ∧ torusSharesCube L p q

def IsTorusCubeConnected (L : ℕ) (S : Finset (TorusPlaq4D L)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (torusCubeAdjIn L S) p q

lemma torusCubeReach_symm {L : ℕ} {S : Finset (TorusPlaq4D L)} {p q : TorusPlaq4D L}
    (h : Relation.ReflTransGen (torusCubeAdjIn L S) p q) :
    Relation.ReflTransGen (torusCubeAdjIn L S) q p := by
  induction h with
  | refl => exact .refl
  | @tail _ _ _ hab ih => exact .head ⟨hab.2.1, hab.1, torusSharesCube_symm hab.2.2⟩ ih

/-- A nonempty 3-cube-connected plaquette cluster on `T⁴(L)`. -/
structure TorusCubeCluster (L : ℕ) where
  plaqs : Finset (TorusPlaq4D L)
  nonempty : plaqs.Nonempty
  connected : IsTorusCubeConnected L plaqs

@[ext] lemma TorusCubeCluster.ext {L : ℕ} {γ₁ γ₂ : TorusCubeCluster L}
    (h : γ₁.plaqs = γ₂.plaqs) : γ₁ = γ₂ := by
  cases γ₁; cases γ₂; congr

instance instDecidableEqTorusCubeCluster (L : ℕ) : DecidableEq (TorusCubeCluster L) := fun γ₁ γ₂ =>
  decidable_of_iff (γ₁.plaqs = γ₂.plaqs) ⟨TorusCubeCluster.ext, congrArg TorusCubeCluster.plaqs⟩

/-- Two 3-cube clusters on `T⁴(L)` are incompatible iff they share a 3-cube. -/
def incompatTorusCube (L : ℕ) (γ₁ γ₂ : TorusCubeCluster L) : Prop :=
  ∃ p ∈ γ₁.plaqs, ∃ q ∈ γ₂.plaqs, torusSharesCube L p q

instance instDecidableRelIncompatTorusCube (L : ℕ) : DecidableRel (incompatTorusCube L) := fun _ _ => by
  unfold incompatTorusCube; infer_instance

lemma incompatTorusCube_refl (L : ℕ) (γ : TorusCubeCluster L) : incompatTorusCube L γ γ :=
  let ⟨p, hp⟩ := γ.nonempty; ⟨p, hp, p, hp, torusSharesCube_refl L p⟩

lemma incompatTorusCube_symm (L : ℕ) (γ₁ γ₂ : TorusCubeCluster L)
    (h : incompatTorusCube L γ₁ γ₂) : incompatTorusCube L γ₂ γ₁ :=
  let ⟨p, hp, q, hq, hs⟩ := h; ⟨q, hq, p, hp, torusSharesCube_symm hs⟩

/-- All nonempty 3-cube-connected closed mod-2 cocycle polymers on `T⁴(L)`. -/
def torusCocyclePolymers (L : ℕ) [NeZero L] : Finset (TorusCubeCluster L) := by
  classical
  exact (Finset.univ : Finset (TorusPlaq4D L)).powerset.filterMap
    (fun S => if h : S.Nonempty ∧ IsTorusCubeConnected L S ∧ (∀ c : TorusCube3 L, torusCoboundary L S c = 0)
      then some ⟨S, h.1, h.2.1⟩ else none)
    (fun S₁ S₂ γ h₁ h₂ => by
      by_cases c1 : S₁.Nonempty ∧ IsTorusCubeConnected L S₁ ∧ (∀ c : TorusCube3 L, torusCoboundary L S₁ c = 0)
      · by_cases c2 : S₂.Nonempty ∧ IsTorusCubeConnected L S₂ ∧ (∀ c : TorusCube3 L, torusCoboundary L S₂ c = 0)
        · simp only [dif_pos c1, dif_pos c2, Option.mem_def, Option.some.injEq] at h₁ h₂
          exact (congrArg TorusCubeCluster.plaqs h₁).trans (congrArg TorusCubeCluster.plaqs h₂).symm
        · simp only [dif_neg c2, Option.not_mem_none] at h₂
      · simp only [dif_neg c1, Option.not_mem_none] at h₁)

lemma mem_torusCocyclePolymers_iff {L : ℕ} [NeZero L] {γ : TorusCubeCluster L} :
    γ ∈ torusCocyclePolymers L ↔ ∀ c : TorusCube3 L, torusCoboundary L γ.plaqs c = 0 := by
  classical simp only [torusCocyclePolymers, Finset.mem_filterMap, Finset.mem_powerset]; constructor
  · rintro ⟨S, _, hEq⟩
    by_cases h : S.Nonempty ∧ IsTorusCubeConnected L S ∧ (∀ c : TorusCube3 L, torusCoboundary L S c = 0)
    · simp only [dif_pos h, Option.some.injEq] at hEq; rw [← hEq]; exact h.2.2
    · simp [dif_neg h] at hEq
  · intro hCl; exact ⟨γ.plaqs, Finset.subset_univ _, by rw [dif_pos ⟨γ.nonempty, γ.connected, hCl⟩]⟩

def torusLowTempActivity {L : ℕ} (β : ℝ) (γ : TorusCubeCluster L) : ℝ :=
  (Real.exp (-2 * β)) ^ γ.plaqs.card

def torusLowTempWilsonActivity {L : ℕ} (S₀ : Finset (TorusPlaq4D L)) (β : ℝ)
    (γ : TorusCubeCluster L) : ℝ :=
  z2Spin (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ γ.plaqs.card

def aTorusLow {L : ℕ} (γ : TorusCubeCluster L) : ℝ := (γ.plaqs.card : ℝ)

lemma abs_torusLowTempActivity {L : ℕ} (β : ℝ) (γ : TorusCubeCluster L) :
    |torusLowTempActivity β γ| = torusLowTempActivity β γ :=
  abs_of_pos (pow_pos (Real.exp_pos _) _)

lemma abs_torusLowTempWilsonActivity {L : ℕ} (S₀ : Finset (TorusPlaq4D L)) (β : ℝ)
    (γ : TorusCubeCluster L) :
    |torusLowTempWilsonActivity S₀ β γ| = torusLowTempActivity β γ := by
  unfold torusLowTempWilsonActivity torusLowTempActivity
  rw [abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) _)]
  rcases z2_cases (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) with h | h <;> simp [h, z2Spin_zero, z2Spin_one]

/-- Frontier-anchored 3-cube clusters of cardinality `m` on `T⁴(L)`. -/
def torusCubeFrontierClusters (L : ℕ) [NeZero L] (F : Finset (TorusPlaq4D L)) (m : ℕ) :
    Finset (Finset (TorusPlaq4D L)) := by
  classical
  exact (Finset.univ : Finset (TorusPlaq4D L)).powerset.filter fun S =>
    S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (torusCubeAdjIn L S) p q

lemma mem_torusCubeFrontierClusters_iff {L : ℕ} [NeZero L] {F S : Finset (TorusPlaq4D L)} {m : ℕ} :
    S ∈ torusCubeFrontierClusters L F m ↔
      S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (torusCubeAdjIn L S) p q := by
  classical simp [torusCubeFrontierClusters]

/-- Uniform 4D Klarner–Peierls frontier counting on `T⁴(L)` (`degree ≤ 20`). -/
theorem card_torusCubeFrontierClusters_le (L : ℕ) [NeZero L] :
    ∀ (m : ℕ) (F : Finset (TorusPlaq4D L)),
      (torusCubeFrontierClusters L F m).card ≤ 2 ^ F.card * (2 ^ 20) ^ m
  | 0, F => by
    classical
    calc (torusCubeFrontierClusters L F 0).card ≤ ({∅} : Finset _).card :=
          Finset.card_le_card fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (mem_torusCubeFrontierClusters_iff.mp hS).1)
      _ ≤ 2 ^ F.card * (2 ^ 20) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset (TorusPlaq4D L)), G.card = k →
        (torusCubeFrontierClusters L G (m + 1)).card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG
      have hEmp : torusCubeFrontierClusters L G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        rcases mem_torusCubeFrontierClusters_iff.mp hS with ⟨hCardS, hReach⟩
        rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases hReach q hq with ⟨p, _, hpG, _⟩
        rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (torusCubeFrontierClusters L G (m + 1)).filter (fun S => r ∈ S)
      set C0 := (torusCubeFrontierClusters L G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (torusCubeFrontierClusters L G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (torusCubeFrontierClusters L G (m + 1)).card = ∑ _S ∈ torusCubeFrontierClusters L G (m + 1), 1 := by simp
          _ = ∑ S ∈ torusCubeFrontierClusters L G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) :=
            Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases mem_torusCubeFrontierClusters_iff.mp hFC with ⟨hCard, hReach⟩
        refine mem_torusCubeFrontierClusters_iff.mpr ⟨hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩
        exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ torusCubeFrontierClusters L (G' ∪ torusCubeNeighbors L r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases mem_torusCubeFrontierClusters_iff.mp hFC with ⟨hCard, hReach⟩
          refine mem_torusCubeFrontierClusters_iff.mpr ⟨by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (torusCubeAdjIn L S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ torusCubeNeighbors L r ∧ Relation.ReflTransGen (torusCubeAdjIn L (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, Finset.mem_union_right _ (mem_torusCubeNeighbors_iff.mpr ⟨hcr, hac.2.2⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩
                exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset (TorusPlaq4D L) => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ torusCubeNeighbors L r).card ≤ k + 20 := by
          have := Finset.card_union_le G' (torusCubeNeighbors L r); have := card_torusCubeNeighbors_le_twenty L r; omega
        calc C1.card ≤ (torusCubeFrontierClusters L (G' ∪ torusCubeNeighbors L r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ torusCubeNeighbors L r).card * (2 ^ 20) ^ m := card_torusCubeFrontierClusters_le L m _
          _ ≤ 2 ^ (k + 20) * (2 ^ 20) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 20) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

/-! ### 3. Two-Weight Kotecký–Preiss Decay, Odd-Polymer Sum & Large-Cluster Tail Bound on `T⁴(L)` -/

def torusPlaqCubeTouching (L : ℕ) [NeZero L] (p₀ : TorusPlaq4D L) : Finset (TorusCubeCluster L) :=
  (torusCocyclePolymers L).filter fun γ => ∃ q ∈ γ.plaqs, torusSharesCube L p₀ q

lemma sum_torusPlaqCubeTouching_exp3_le_one (L : ℕ) [NeZero L] (p₀ : TorusPlaq4D L) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    ∑ γ ∈ torusPlaqCubeTouching L p₀, torusLowTempActivity β γ * Real.exp (3 * aTorusLow γ) ≤ 1 := by
  classical
  set eβ := Real.exp (-2 * β); set q3 := (2 : ℝ) ^ 20 * Real.exp 3 * eβ
  have he3 : Real.exp 3 < 32 := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ < 32 := by norm_num
  have hq3Small : q3 < 1 / 512 := by
    have h1 : q3 < (2 : ℝ) ^ 25 * eβ := by
      calc q3 = (2 : ℝ) ^ 20 * Real.exp 3 * eβ := rfl
        _ < (2 : ℝ) ^ 20 * 32 * eβ := by nlinarith [Real.exp_pos (-2 * β)]
        _ = (2 : ℝ) ^ 25 * eβ := by norm_num
    nlinarith [show (2 : ℝ) ^ 34 = 512 * (2 : ℝ) ^ 25 by norm_num]
  have hCardM : ∀ m : ℕ, ((torusPlaqCubeTouching L p₀).filter fun γ => γ.plaqs.card = m).card ≤ 42 * (2 ^ 20) ^ m := fun m => by
    let R := insert p₀ (torusCubeNeighbors L p₀)
    have hR : R.card ≤ 21 := (Finset.card_insert_le p₀ _).trans (by have := card_torusCubeNeighbors_le_twenty L p₀; omega)
    have hMaps : ∀ γ ∈ (torusPlaqCubeTouching L p₀).filter (fun γ => γ.plaqs.card = m),
        γ.plaqs ∈ R.biUnion fun p => torusCubeFrontierClusters L {p} m := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hT, hC⟩; rcases Finset.mem_filter.mp hT with ⟨_, q, hqγ, hSh⟩
      have hqR : q ∈ R := by
        by_cases hqp : q = p₀; (exact hqp ▸ Finset.mem_insert_self _ _)
        exact Finset.mem_insert_of_mem (mem_torusCubeNeighbors_iff.mpr ⟨hqp, hSh⟩)
      exact Finset.mem_biUnion.mpr ⟨q, hqR, mem_torusCubeFrontierClusters_iff.mpr
        ⟨hC, fun r hr => ⟨q, hqγ, Finset.mem_singleton_self q, γ.connected q hqγ r hr⟩⟩⟩
    calc _ ≤ (R.biUnion fun p => torusCubeFrontierClusters L {p} m).card :=
          Finset.card_le_card_of_injOn TorusCubeCluster.plaqs hMaps (fun _ _ _ _ h => TorusCubeCluster.ext h)
      _ ≤ ∑ p ∈ R, (torusCubeFrontierClusters L {p} m).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ R, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by simpa using card_torusCubeFrontierClusters_le L m {p}
      _ ≤ 21 * (2 * (2 ^ 20) ^ m) := by simp only [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hR
      _ = 42 * (2 ^ 20) ^ m := by ring
  set N := Fintype.card (TorusPlaq4D L)
  have hGroup : (∑ γ ∈ torusPlaqCubeTouching L p₀, torusLowTempActivity β γ * Real.exp (3 * aTorusLow γ)) =
      ∑ m ∈ Finset.Icc 1 N, (((torusPlaqCubeTouching L p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 3 * eβ) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : TorusCubeCluster L => γ.plaqs.card) (t := Finset.Icc 1 N)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hTerm : ∀ γ ∈ (torusPlaqCubeTouching L p₀).filter (fun γ => γ.plaqs.card = m),
          torusLowTempActivity β γ * Real.exp (3 * aTorusLow γ) = (Real.exp 3 * eβ) ^ m := fun γ hγ => by
        rw [torusLowTempActivity, aTorusLow, (Finset.mem_filter.mp hγ).2, mul_pow,
          mul_comm (Real.exp 3 ^ m), ← Real.exp_nat_mul 3 m, mul_comm (m : ℝ) 3]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
    · intro γ _; exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty, Finset.card_le_univ _⟩
  rw [hGroup]
  calc _ ≤ ∑ m ∈ Finset.Icc 1 N, 42 * q3 ^ m := Finset.sum_le_sum fun m _ => by
        have hC : (((torusPlaqCubeTouching L p₀).filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 42 * ((2 : ℝ) ^ 20) ^ m := by
          exact_mod_cast hCardM m
        calc _ ≤ (42 * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 3 * eβ) ^ m := mul_le_mul_of_nonneg_right hC (by positivity)
          _ = 42 * q3 ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; dsimp only [q3]; ring
    _ = 42 * ∑ m ∈ Finset.Icc 1 N, q3 ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ 42 * (q3 ^ 1 / (1 - q3)) := mul_le_mul_of_nonneg_left (geom_sum_Icc_le (by positivity) (by linarith) 1 N) (by norm_num)
    _ ≤ 1 := by rw [pow_one, ← mul_div_assoc, div_le_one (by linarith : 0 < 1 - q3)]; linarith

theorem koteckyPreissDecayCond_torusLowTemp (L : ℕ) [NeZero L] {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {zR : TorusCubeCluster L → ℝ} (hAbs : ∀ γ, |zR γ| = torusLowTempActivity β γ) :
    KoteckyPreissDecayCond (incompatTorusCube L) (fun γ => (zR γ : ℂ))
      aTorusLow (fun γ => 2 * aTorusLow γ) (torusCocyclePolymers L) := by
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => mul_nonneg (by norm_num) (Nat.cast_nonneg _), fun γ _ => ?_⟩
  have hSub : closedNbhd (incompatTorusCube L) (torusCocyclePolymers L) γ ⊆
      γ.plaqs.biUnion fun p₀ => torusPlaqCubeTouching L p₀ := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hIn, p₀, hp₀, q, hq, hSh⟩
    exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_filter.mpr ⟨hIn, q, hq, hSh⟩⟩
  have hNorm : ∀ γ', ‖(zR γ' : ℂ)‖ * Real.exp (aTorusLow γ' + 2 * aTorusLow γ') =
      torusLowTempActivity β γ' * Real.exp (3 * aTorusLow γ') := fun γ' => by
    rw [Complex.norm_real, Real.norm_eq_abs, hAbs, show aTorusLow γ' + 2 * aTorusLow γ' = 3 * aTorusLow γ' by ring]
  simp_rw [hNorm]
  calc _ ≤ ∑ γ' ∈ γ.plaqs.biUnion (fun p₀ => torusPlaqCubeTouching L p₀),
            torusLowTempActivity β γ' * Real.exp (3 * aTorusLow γ') :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by unfold torusLowTempActivity; positivity
    _ ≤ ∑ p₀ ∈ γ.plaqs, ∑ γ' ∈ torusPlaqCubeTouching L p₀,
          torusLowTempActivity β γ' * Real.exp (3 * aTorusLow γ') :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => by unfold torusLowTempActivity; positivity
    _ ≤ ∑ _p₀ ∈ γ.plaqs, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => sum_torusPlaqCubeTouching_exp3_le_one L p₀ hLarge
    _ = aTorusLow γ := by simp [aTorusLow]

lemma sum_odd_torusLowTemp_exp3_le (L : ℕ) [NeZero L] (S₀ : Finset (TorusPlaq4D L)) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    ∑ γ ∈ (torusCocyclePolymers L).filter (fun γ => (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1),
      torusLowTempActivity β γ * Real.exp (3 * aTorusLow γ) ≤ (S₀.card : ℝ) := by
  classical
  set S := (torusCocyclePolymers L).filter fun γ => (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1
  have hSub : S ⊆ S₀.biUnion fun p₀ => torusPlaqCubeTouching L p₀ := fun γ hγ => by
    rcases Finset.mem_filter.mp hγ with ⟨hΛ, hOdd⟩
    have hNe : (γ.plaqs ∩ S₀).Nonempty := by
      by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
    rcases hNe with ⟨p₀, hp₀⟩; rcases Finset.mem_inter.mp hp₀ with ⟨hpγ, hpS⟩
    exact Finset.mem_biUnion.mpr ⟨p₀, hpS, Finset.mem_filter.mpr ⟨hΛ, p₀, hpγ, torusSharesCube_refl L p₀⟩⟩
  calc _ ≤ ∑ γ ∈ S₀.biUnion (fun p₀ => torusPlaqCubeTouching L p₀),
            torusLowTempActivity β γ * Real.exp (3 * aTorusLow γ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by unfold torusLowTempActivity; positivity
    _ ≤ ∑ p₀ ∈ S₀, ∑ γ ∈ torusPlaqCubeTouching L p₀,
          torusLowTempActivity β γ * Real.exp (3 * aTorusLow γ) :=
        sum_biUnion_le_of_nonneg _ _ _ fun _ => by unfold torusLowTempActivity; positivity
    _ ≤ ∑ _p₀ ∈ S₀, (1 : ℝ) := Finset.sum_le_sum fun p₀ _ => sum_torusPlaqCubeTouching_exp3_le_one L p₀ hLarge
    _ = (S₀.card : ℝ) := by simp

/-- Exponentially small tail bound on all large cocycle polymers (`M ≤ |γ|`) on `T⁴(L)`:
`∑_{|γ| ≥ M} z(γ) * exp |γ| ≤ 13 * L^4 * (deconfTransRate β)^M`. -/
theorem sum_torusBigPolymers_le (L : ℕ) [NeZero L] {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) (M : ℕ) :
    ∑ γ ∈ (torusCocyclePolymers L).filter (fun γ => M ≤ γ.plaqs.card),
      torusLowTempActivity β γ * Real.exp (aTorusLow γ) ≤
      13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ M := by
  classical
  set Big := (torusCocyclePolymers L).filter fun γ => M ≤ γ.plaqs.card
  set eβ := Real.exp (-2 * β); set q2 := deconfTransRate β
  have ⟨_, hq2, _, _, hq2Pos⟩ := deconf_window_bounds hLarge
  set N := Fintype.card (TorusPlaq4D L)
  have hNcard : N = 6 * L ^ 4 := by
    dsimp only [N]
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hDir : Fintype.card { p : Fin 4 × Fin 4 // p.1 < p.2 } = 6 := by decide
    rw [hDir]
  have hGroup : (∑ γ ∈ Big, torusLowTempActivity β γ * Real.exp (aTorusLow γ)) =
      ∑ m ∈ Finset.Icc M N, ((Big.filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 1 * eβ) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : TorusCubeCluster L => γ.plaqs.card) (t := Finset.Icc M N)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hTerm : ∀ γ ∈ Big.filter (fun γ => γ.plaqs.card = m),
          torusLowTempActivity β γ * Real.exp (aTorusLow γ) = (Real.exp 1 * eβ) ^ m := fun γ hγ => by
        rw [torusLowTempActivity, aTorusLow, (Finset.mem_filter.mp hγ).2, mul_pow,
          mul_comm (Real.exp 1 ^ m), ← Real.exp_nat_mul 1 m, mul_one]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
    · intro γ hγ; exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hγ).2, Finset.card_le_univ _⟩
  have hCount : ∀ m : ℕ, (Big.filter (fun γ => γ.plaqs.card = m)).card ≤ 2 * N * (2 ^ 20) ^ m := fun m => by
    have hMaps : ∀ γ ∈ Big.filter (fun γ => γ.plaqs.card = m),
        γ.plaqs ∈ (Finset.univ : Finset (TorusPlaq4D L)).biUnion fun p => torusCubeFrontierClusters L {p} m := fun γ hγ => by
      obtain ⟨p, hp⟩ := γ.nonempty
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, mem_torusCubeFrontierClusters_iff.mpr
        ⟨(Finset.mem_filter.mp hγ).2, fun q hq => ⟨p, hp, Finset.mem_singleton_self p, γ.connected p hp q hq⟩⟩⟩
    calc _ ≤ ((Finset.univ : Finset (TorusPlaq4D L)).biUnion fun p => torusCubeFrontierClusters L {p} m).card :=
          Finset.card_le_card_of_injOn TorusCubeCluster.plaqs hMaps (fun _ _ _ _ h => TorusCubeCluster.ext h)
      _ ≤ ∑ p : TorusPlaq4D L, (torusCubeFrontierClusters L {p} m).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : TorusPlaq4D L, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by
          simpa using card_torusCubeFrontierClusters_le L m {p}
      _ = 2 * N * (2 ^ 20) ^ m := by simp [N]; ring
  rw [hGroup]
  calc _ ≤ ∑ m ∈ Finset.Icc M N, (2 * (N : ℝ)) * q2 ^ m := Finset.sum_le_sum fun m _ => by
        have hC : ((Big.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 2 * (N : ℝ) * ((2 : ℝ) ^ 20) ^ m := by
          exact_mod_cast hCount m
        calc _ ≤ (2 * (N : ℝ) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 1 * eβ) ^ m := mul_le_mul_of_nonneg_right hC (by positivity)
          _ = (2 * (N : ℝ)) * q2 ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; dsimp only [q2, deconfTransRate, eβ]; ring
    _ = (2 * (N : ℝ)) * ∑ m ∈ Finset.Icc M N, q2 ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (N : ℝ)) * (q2 ^ M / (1 - q2)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq2Pos.le (by linarith) M N) (by positivity)
    _ ≤ 13 * (L : ℝ) ^ 4 * q2 ^ M := by
        have hNr : (N : ℝ) = 6 * (L : ℝ) ^ 4 := by exact_mod_cast hNcard
        rw [hNr, ← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1 - q2)]
        have hPowNN : 0 ≤ (L : ℝ) ^ 4 * q2 ^ M := by positivity
        nlinarith

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
