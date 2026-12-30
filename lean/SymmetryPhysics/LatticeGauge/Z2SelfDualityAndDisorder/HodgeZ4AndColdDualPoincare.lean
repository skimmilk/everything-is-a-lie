/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder.DualCouplingAndTorusPartition
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.Z2GeneralLengthBound
import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2DeconfinementMaster
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaColdPoincare

/-!
# Exact `ℤ⁴` Hodge Star and Cold-`+1` Dual-Box Relative Mod-2 Poincaré Lemma

Provides the geometric duality backbone between a free-BC finite 4D box `[lo, lo + L]` on the
primal lattice and the **cold-`+1`-BC** dual box on the dual lattice:

1. **Exact `ℤ⁴` Hodge Star (`hodgePlaqZ4`):**
   Involutive embedding `(I, v) ↦ (Iᶜ, -v)` on `PlaqZ4` satisfying
   `e ∈ plaqEdgesZ4 p ↔ hodgePlaqZ4 p ∈ cube3FacesZ4 (e.1, -e.2)` and
   `boundaryZ4 S (α, x) = coboundaryZ4 (S.map hodgePlaqZ4) (α, -x)`.
2. **Cold-`+1` Dual-Box Interior Links & Relative Mod-2 Poincaré Lemma:**
   On the dual plaquette set `dualBoxPlaqs lo L = (shiftedBoxPlaqs lo L).map hodgePlaqZ4`,
   fixing all exterior and boundary dual links outside `coldDualLinks lo L` to `0 ∈ ZMod 2`
   (cold-`+1` BC) produces **exactly** the globally closed mod-2 2-cocycles supported in
   `dualBoxPlaqs lo L` (`exists_coldDual_potential_iff`).
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators Classical
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

noncomputable section

/-! ### 1. Exact `ℤ⁴` Hodge Star on Plaquettes and Boundary ↔ Coboundary Intertwining -/

/-- Complement of a 2-direction pair `d : DirPair4` in `Fin 4`. -/
def dirPairCompl (d : DirPair4) : DirPair4 :=
  match d.1 with
  | (0, 1) => ⟨(2, 3), by decide⟩
  | (0, 2) => ⟨(1, 3), by decide⟩
  | (0, 3) => ⟨(1, 2), by decide⟩
  | (1, 2) => ⟨(0, 3), by decide⟩
  | (1, 3) => ⟨(0, 2), by decide⟩
  | (2, 3) => ⟨(0, 1), by decide⟩
  | _ => ⟨(0, 1), by decide⟩

private lemma dirPair4_cases (d : DirPair4) :
    d = ⟨(0, 1), by decide⟩ ∨ d = ⟨(0, 2), by decide⟩ ∨ d = ⟨(0, 3), by decide⟩ ∨
    d = ⟨(1, 2), by decide⟩ ∨ d = ⟨(1, 3), by decide⟩ ∨ d = ⟨(2, 3), by decide⟩ := by
  rcases d with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp

lemma dirPairCompl_involutive (d : DirPair4) : dirPairCompl (dirPairCompl d) = d := by
  rcases dirPair4_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

lemma mem_dirPairCompl_iff (d : DirPair4) (ρ : Fin 4) :
    (ρ = (dirPairCompl d).1.1 ∨ ρ = (dirPairCompl d).1.2) ↔ ¬ (ρ = d.1.1 ∨ ρ = d.1.2) := by
  rcases dirPair4_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases ρ <;> decide

/-- Exact `ℤ⁴` Hodge star `★ : PlaqZ4 ↪ PlaqZ4` mapping `(d, v) ↦ (dirPairCompl d, -v)`. -/
def hodgePlaqZ4 : PlaqZ4 ↪ PlaqZ4 where
  toFun p := (dirPairCompl p.1, fun ρ => -p.2 ρ)
  inj' p₁ p₂ h := by
    have h1 : dirPairCompl p₁.1 = dirPairCompl p₂.1 := congrArg (Prod.fst : PlaqZ4 → DirPair4) h
    have h1' : p₁.1 = p₂.1 := by
      rw [← dirPairCompl_involutive p₁.1, ← dirPairCompl_involutive p₂.1, h1]
    have h2 : p₁.2 = p₂.2 := funext fun ρ => by
      have := congrFun (congrArg (Prod.snd : PlaqZ4 → SiteZ4) h) ρ
      exact neg_inj.mp this
    exact Prod.ext h1' h2

@[simp] lemma hodgePlaqZ4_apply (p : PlaqZ4) :
    hodgePlaqZ4 p = (dirPairCompl p.1, fun ρ => -p.2 ρ) := rfl

lemma hodgePlaqZ4_involutive (p : PlaqZ4) : hodgePlaqZ4 (hodgePlaqZ4 p) = p :=
  Prod.ext (dirPairCompl_involutive p.1) (funext fun ρ => neg_neg (p.2 ρ))

private lemma neg_eq_stepZ4_neg_iff (v x : SiteZ4) (β : Fin 4) :
    (fun ρ => -v ρ) = stepZ4 (fun ρ => -x ρ) β ↔ x = stepZ4 v β := by
  constructor <;> intro h <;> funext ρ <;> have hρ := congrFun h ρ <;>
    (unfold stepZ4 at hρ ⊢; by_cases hEq : ρ = β <;> simp [hEq] at hρ ⊢ <;> omega)

private lemma dirPairCompl_cube3_table (σ : Fin 4) (d : DirPair4) :
    let t := cube3Dirs σ
    let c := (dirPairCompl d).1
    (σ = d.1.1 ∧ ((c = (t.1, t.2.1) ∧ t.2.2 = d.1.2 ∧ c ≠ (t.1, t.2.2) ∧ c ≠ (t.2.1, t.2.2)) ∨
                  (c = (t.1, t.2.2) ∧ t.2.1 = d.1.2 ∧ c ≠ (t.1, t.2.1) ∧ c ≠ (t.2.1, t.2.2)) ∨
                  (c = (t.2.1, t.2.2) ∧ t.1 = d.1.2 ∧ c ≠ (t.1, t.2.1) ∧ c ≠ (t.1, t.2.2))) ∧ σ ≠ d.1.2) ∨
    (σ = d.1.2 ∧ ((c = (t.1, t.2.1) ∧ t.2.2 = d.1.1 ∧ c ≠ (t.1, t.2.2) ∧ c ≠ (t.2.1, t.2.2)) ∨
                  (c = (t.1, t.2.2) ∧ t.2.1 = d.1.1 ∧ c ≠ (t.1, t.2.1) ∧ c ≠ (t.2.1, t.2.2)) ∨
                  (c = (t.2.1, t.2.2) ∧ t.1 = d.1.1 ∧ c ≠ (t.1, t.2.1) ∧ c ≠ (t.1, t.2.2))) ∧ σ ≠ d.1.1) ∨
    (σ ≠ d.1.1 ∧ σ ≠ d.1.2 ∧ c ≠ (t.1, t.2.1) ∧ c ≠ (t.1, t.2.2) ∧ c ≠ (t.2.1, t.2.2)) := by
  rcases dirPair4_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases σ <;> decide

/-- Exact incidence intertwining on `ℤ⁴`: a link `e = (σ, x)` lies in `∂p` iff `★p` is a face of
the dual 3-cube `(σ, -x)`. -/
theorem mem_plaqEdgesZ4_iff_hodge_mem_cube3FacesZ4 (e : LinkZ4) (p : PlaqZ4) :
    e ∈ plaqEdgesZ4 p ↔ hodgePlaqZ4 p ∈ cube3FacesZ4 (e.1, fun ρ => -e.2 ρ) := by
  rcases e with ⟨σ, x⟩
  rcases p with ⟨d, v⟩
  let μ := (cube3Dirs σ).1; let ν := (cube3Dirs σ).2.1; let ρ := (cube3Dirs σ).2.2
  have hL : (σ, x) ∈ plaqEdgesZ4 (d, v) ↔
      (σ = d.1.1 ∧ (x = v ∨ x = stepZ4 v d.1.2)) ∨
      (σ = d.1.2 ∧ (x = v ∨ x = stepZ4 v d.1.1)) := by
    simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_or_left]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro ((h | h) | (h | h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
  have hR : hodgePlaqZ4 (d, v) ∈ cube3FacesZ4 (σ, fun α => -x α) ↔
      ((dirPairCompl d).1 = (μ, ν) ∧ ((fun α => -v α) = (fun α => -x α) ∨ (fun α => -v α) = stepZ4 (fun α => -x α) ρ)) ∨
      ((dirPairCompl d).1 = (μ, ρ) ∧ ((fun α => -v α) = (fun α => -x α) ∨ (fun α => -v α) = stepZ4 (fun α => -x α) ν)) ∨
      ((dirPairCompl d).1 = (ν, ρ) ∧ ((fun α => -v α) = (fun α => -x α) ∨ (fun α => -v α) = stepZ4 (fun α => -x α) μ)) := by
    simp only [cube3FacesZ4, hodgePlaqZ4_apply, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      Subtype.ext_iff, and_or_left, or_assoc]
    rfl
  have hneg : (fun α => -v α) = (fun α => -x α) ↔ x = v :=
    ⟨fun h => funext fun α => (neg_inj.mp (congrFun h α)).symm, fun h => by rw [h]⟩
  rw [hL, hR]
  simp only [hneg, neg_eq_stepZ4_neg_iff]
  have hCase := dirPairCompl_cube3_table σ d
  dsimp only [μ, ν, ρ] at hCase ⊢
  rcases hCase with ⟨hσ, hc, hne⟩ | ⟨hσ, hc, hne⟩ | ⟨h1, h2, h3, h4, h5⟩
  · rcases hc with ⟨e1, e2, n1, n2⟩ | ⟨e1, e2, n1, n2⟩ | ⟨e1, e2, n1, n2⟩
    · simp only [hne, n1, n2, false_and, or_false]; rw [e2]; simp only [hσ, e1, true_and]
    · simp only [hne, n1, n2, false_and, or_false, false_or]; rw [e2]; simp only [hσ, e1, true_and]
    · simp only [hne, n1, n2, false_and, or_false, false_or]; rw [e2]; simp only [hσ, e1, true_and]
  · rcases hc with ⟨e1, e2, n1, n2⟩ | ⟨e1, e2, n1, n2⟩ | ⟨e1, e2, n1, n2⟩
    · simp only [hne, n1, n2, false_and, or_false, false_or]; rw [e2]; simp only [hσ, e1, true_and]
    · simp only [hne, n1, n2, false_and, or_false, false_or]; rw [e2]; simp only [hσ, e1, true_and]
    · simp only [hne, n1, n2, false_and, false_or]; rw [e2]; simp only [hσ, e1, true_and]
  · simp only [h1, h2, h3, h4, h5, false_and, or_self]

/-- Exact `ℤ⁴` boundary ↔ coboundary intertwining under `hodgePlaqZ4`. -/
theorem boundaryZ4_eq_coboundaryZ4_hodge (S : Finset PlaqZ4) (e : LinkZ4) :
    boundaryZ4 S e = coboundaryZ4 (S.map hodgePlaqZ4) (e.1, fun ρ => -e.2 ρ) := by
  unfold boundaryZ4 coboundaryZ4
  have hL : (∑ p ∈ S, if e ∈ plaqEdgesZ4 p then (1 : ZMod 2) else 0) =
      ∑ p ∈ S.filter (fun p => e ∈ plaqEdgesZ4 p), (1 : ZMod 2) := (Finset.sum_filter _ _).symm
  have hR : (∑ q ∈ cube3FacesZ4 (e.1, fun ρ => -e.2 ρ), if q ∈ S.map hodgePlaqZ4 then (1 : ZMod 2) else 0) =
      ∑ q ∈ (cube3FacesZ4 (e.1, fun ρ => -e.2 ρ)).filter (fun q => q ∈ S.map hodgePlaqZ4), (1 : ZMod 2) :=
    (Finset.sum_filter _ _).symm
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => hodgePlaqZ4 p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hep⟩
    exact Finset.mem_filter.mpr ⟨(mem_plaqEdgesZ4_iff_hodge_mem_cube3FacesZ4 e p).mp hep,
      Finset.mem_map_of_mem _ hpS⟩
  · intro _ _ _ _ h; exact hodgePlaqZ4.injective h
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqC, hqM⟩
    rcases Finset.mem_map.mp hqM with ⟨p, hpS, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨hpS, (mem_plaqEdgesZ4_iff_hodge_mem_cube3FacesZ4 e p).mpr hqC⟩, rfl⟩

lemma isClosedSurfaceZ4_iff_hodge_closed (S : Finset PlaqZ4) :
    IsClosedSurfaceZ4 S ↔ ∀ c : Cube3Z4, coboundaryZ4 (S.map hodgePlaqZ4) c = 0 := by
  constructor
  · intro h ⟨σ, w⟩
    have hEq := boundaryZ4_eq_coboundaryZ4_hodge S (σ, fun ρ => -w ρ)
    have hneg : (fun ρ => -(-w ρ)) = w := funext fun ρ => neg_neg (w ρ)
    rw [hneg] at hEq
    rw [← hEq, h (σ, fun ρ => -w ρ)]
  · intro h e
    rw [boundaryZ4_eq_coboundaryZ4_hodge, h (e.1, fun ρ => -e.2 ρ)]

/-! ### 2. Cold-`+1`-BC Dual Box and Exact Relative Mod-2 Poincaré Lemma -/

/-- Dual plaquette set `dualBoxPlaqs lo L := (shiftedBoxPlaqs lo L).map hodgePlaqZ4`. -/
def dualBoxPlaqs (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset PlaqZ4 :=
  (shiftedBoxPlaqs lo L).map hodgePlaqZ4

/-- Coordinate characterization of `dualBoxPlaqs lo L`. -/
lemma mem_dualBoxPlaqs_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {q : PlaqZ4} :
    q ∈ dualBoxPlaqs lo L ↔
      ∀ ρ : Fin 4,
        -(lo ρ + (L ρ : ℤ)) + (if ρ = q.1.1.1 ∨ ρ = q.1.1.2 then 0 else 1) ≤ q.2 ρ ∧
        q.2 ρ ≤ -lo ρ := by
  unfold dualBoxPlaqs
  rw [Finset.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩ ρ
    have hB := mem_shiftedBoxPlaqs_iff.mp hp ρ
    unfold plaqLoZ4 plaqHiZ4 at hB
    have hC := mem_dirPairCompl_iff p.1 ρ
    dsimp only [hodgePlaqZ4_apply]
    by_cases h : ρ = (dirPairCompl p.1).1.1 ∨ ρ = (dirPairCompl p.1).1.2
    · have hNot : ¬ (ρ = p.1.1.1 ∨ ρ = p.1.1.2) := hC.mp h
      simp only [h, hNot, ↓reduceIte] at hB ⊢; omega
    · have hYes : ρ = p.1.1.1 ∨ ρ = p.1.1.2 := not_not.mp (mt hC.mpr h)
      simp only [h, hYes, ↓reduceIte] at hB ⊢; omega
  · intro h
    refine ⟨hodgePlaqZ4 q, mem_shiftedBoxPlaqs_iff.mpr fun ρ => ?_, hodgePlaqZ4_involutive q⟩
    have hρ := h ρ; have hC := mem_dirPairCompl_iff q.1 ρ
    unfold plaqLoZ4 plaqHiZ4; dsimp only [hodgePlaqZ4_apply]
    by_cases hq : ρ = q.1.1.1 ∨ ρ = q.1.1.2
    · have hNot : ¬ (ρ = (dirPairCompl q.1).1.1 ∨ ρ = (dirPairCompl q.1).1.2) := mt hC.mp (not_not.mpr hq)
      simp only [hq, ↓reduceIte] at hρ; simp only [hNot, ↓reduceIte]; omega
    · have hYes : ρ = (dirPairCompl q.1).1.1 ∨ ρ = (dirPairCompl q.1).1.2 := hC.mpr hq
      simp only [hq, ↓reduceIte] at hρ; simp only [hYes, ↓reduceIte]; omega

/-- Exact set of interior links of the dual cold-`+1` box `[-(lo + L), -lo + 1]`:
all boundary and exterior links outside `coldDualLinks lo L` are fixed to `0 ∈ ZMod 2` (cold-`+1` BC). -/
def coldDualLinks (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset LinkZ4 :=
  ((Finset.univ : Finset (Fin 4)) ×ˢ
    (Finset.univ : Finset (∀ ρ : Fin 4, Fin (L ρ + 1)))).image
      (fun x => (x.1, fun ρ => -(lo ρ + (L ρ : ℤ)) + ((x.2 ρ).val : ℤ)))
    |>.filter fun e => ∀ ρ : Fin 4, ρ ≠ e.1 → -(lo ρ + (L ρ : ℤ)) + 1 ≤ e.2 ρ

lemma mem_coldDualLinks_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {e : LinkZ4} :
    e ∈ coldDualLinks lo L ↔
      (-(lo e.1 + (L e.1 : ℤ)) ≤ e.2 e.1 ∧ e.2 e.1 ≤ -lo e.1) ∧
      (∀ ρ : Fin 4, ρ ≠ e.1 → -(lo ρ + (L ρ : ℤ)) + 1 ≤ e.2 ρ ∧ e.2 ρ ≤ -lo ρ) := by
  unfold coldDualLinks
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨α, v⟩, rfl⟩, hInt⟩
    dsimp only at hInt ⊢
    refine ⟨⟨by have := (v α).isLt; omega, by have := (v α).isLt; omega⟩,
      fun ρ hne => ⟨hInt ρ hne, by have := (v ρ).isLt; omega⟩⟩
  · rintro ⟨⟨h1, h2⟩, hInt⟩
    have hAll : ∀ ρ : Fin 4, -(lo ρ + (L ρ : ℤ)) ≤ e.2 ρ ∧ e.2 ρ ≤ -lo ρ := fun ρ => by
      by_cases h : ρ = e.1
      · subst h; exact ⟨h1, h2⟩
      · have := hInt ρ h; omega
    refine ⟨⟨(e.1, fun ρ => ⟨(e.2 ρ + (lo ρ + (L ρ : ℤ))).toNat, by have := hAll ρ; omega⟩),
      Prod.ext rfl (funext fun ρ => by dsimp only; have := hAll ρ; omega)⟩, fun ρ hne => (hInt ρ hne).1⟩

/-- Extend a cold-`+1`-BC link configuration on `coldDualLinks lo L` by `0` outside the dual box. -/
def extendColdZero (lo : SiteZ4) (L : Fin 4 → ℕ)
    (U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2) (e : LinkZ4) : ZMod 2 :=
  if h : e ∈ coldDualLinks lo L then U ⟨e, h⟩ else 0

/-- Every link in `coldDualLinks lo L` has all `6` of its incident plaquettes inside `dualBoxPlaqs lo L`. -/
lemma plaq_mem_dualBoxPlaqs_of_edge_mem_coldDualLinks {lo : SiteZ4} {L : Fin 4 → ℕ}
    {e : LinkZ4} (he : e ∈ coldDualLinks lo L) {p : PlaqZ4} (hep : e ∈ plaqEdgesZ4 p) :
    p ∈ dualBoxPlaqs lo L := by
  rcases mem_coldDualLinks_iff.mp he with ⟨⟨ha1, ha2⟩, hInt⟩
  refine mem_dualBoxPlaqs_iff.mpr fun ρ => ?_
  rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, v⟩; have hne : μ ≠ ν := ne_of_lt hlt
  simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at hep
  rcases hep with rfl | rfl | rfl | rfl
  · dsimp only at ha1 ha2 hInt ⊢
    by_cases h1 : ρ = μ
    · subst h1; simp only [true_or, ↓reduceIte, add_zero]; exact ⟨ha1, ha2⟩
    · have hρ := hInt ρ h1
      by_cases h2 : ρ = ν
      · subst h2; simp only [or_true, ↓reduceIte, add_zero]; omega
      · simp only [h1, h2, or_self, ↓reduceIte]; omega
  · dsimp only at ha1 ha2 hInt ⊢
    by_cases h1 : ρ = ν
    · subst h1; simp only [or_true, ↓reduceIte, add_zero]
      have hStep : stepZ4 v μ ρ = v ρ := by simp [stepZ4, hne.symm]
      rw [hStep] at ha1 ha2; exact ⟨ha1, ha2⟩
    · have hρ := hInt ρ h1
      by_cases h2 : ρ = μ
      · subst h2; simp only [true_or, ↓reduceIte, add_zero]
        have hStep : stepZ4 v ρ ρ = v ρ + 1 := by simp [stepZ4]
        rw [hStep] at hρ; omega
      · simp only [h2, h1, or_self, ↓reduceIte]
        have hStep : stepZ4 v μ ρ = v ρ := by simp [stepZ4, h2]
        rw [hStep] at hρ; exact hρ
  · dsimp only at ha1 ha2 hInt ⊢
    by_cases h1 : ρ = μ
    · subst h1; simp only [true_or, ↓reduceIte, add_zero]
      have hStep : stepZ4 v ν ρ = v ρ := by simp [stepZ4, hne]
      rw [hStep] at ha1 ha2; exact ⟨ha1, ha2⟩
    · have hρ := hInt ρ h1
      by_cases h2 : ρ = ν
      · subst h2; simp only [or_true, ↓reduceIte, add_zero]
        have hStep : stepZ4 v ρ ρ = v ρ + 1 := by simp [stepZ4]
        rw [hStep] at hρ; omega
      · simp only [h1, h2, or_self, ↓reduceIte]
        have hStep : stepZ4 v ν ρ = v ρ := by simp [stepZ4, h2]
        rw [hStep] at hρ; exact hρ
  · dsimp only at ha1 ha2 hInt ⊢
    by_cases h1 : ρ = ν
    · subst h1; simp only [or_true, ↓reduceIte, add_zero]; exact ⟨ha1, ha2⟩
    · have hρ := hInt ρ h1
      by_cases h2 : ρ = μ
      · subst h2; simp only [true_or, ↓reduceIte, add_zero]; omega
      · simp only [h1, h2, or_self, ↓reduceIte]; omega

/-- Excited plaquette set in `dualBoxPlaqs lo L` of a cold-`+1`-BC link configuration `U`. -/
def coldDualExcited (lo : SiteZ4) (L : Fin 4 → ℕ)
    (U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2) : Finset PlaqZ4 :=
  (dualBoxPlaqs lo L).filter fun p => plaqZ2Z4 (extendColdZero lo L U) p = 1

lemma plaqZ2Z4_extendColdZero_eq_ind (lo : SiteZ4) (L : Fin 4 → ℕ)
    (U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2) (p : PlaqZ4) :
    plaqZ2Z4 (extendColdZero lo L U) p = if p ∈ coldDualExcited lo L U then 1 else 0 := by
  by_cases hp : p ∈ dualBoxPlaqs lo L
  · simp only [coldDualExcited, Finset.mem_filter, hp, true_and]
    rcases z2_cases (plaqZ2Z4 (extendColdZero lo L U) p) with h | h <;> simp [h]
  · have hNot : p ∉ coldDualExcited lo L U := fun h => hp (Finset.mem_filter.mp h).1
    rw [if_neg hNot]
    exact Finset.sum_eq_zero fun e he => dif_neg fun heC =>
      hp (plaq_mem_dualBoxPlaqs_of_edge_mem_coldDualLinks heC he)

/-- **Exact Cold-`+1` Dual-Box Mod-2 Poincaré Lemma:** for EVERY box `(lo, L)` and EVERY plaquette
set `ω ⊆ dualBoxPlaqs lo L`, `ω` arises as `coldDualExcited lo L U` for some cold-`+1` link
configuration `U` on `coldDualLinks lo L` iff `ω` is globally closed (`∀ c, coboundaryZ4 ω c = 0`). -/
theorem exists_coldDual_potential_iff (lo : SiteZ4) (L : Fin 4 → ℕ) (ω : Finset PlaqZ4) :
    (∃ U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2, coldDualExcited lo L U = ω) ↔
      ω ⊆ dualBoxPlaqs lo L ∧ ∀ c : Cube3Z4, coboundaryZ4 ω c = 0 := by
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨Finset.filter_subset _ _, fun c => ?_⟩
    unfold coboundaryZ4
    rw [Finset.sum_congr rfl fun p _ => (plaqZ2Z4_extendColdZero_eq_ind lo L U p).symm]
    exact plaqZ2Z4_bianchi (extendColdZero lo L U) c
  · rintro ⟨hSub, hCl⟩
    let a : SiteZ4 := fun ρ => -(lo ρ + (L ρ : ℤ))
    let b : SiteZ4 := fun ρ => -lo ρ
    have hab : ∀ ρ, a ρ ≤ b ρ := fun ρ => by dsimp only [a, b]; omega
    have hSupp : ∀ p ∈ ω, ∀ ρ, a ρ ≤ p.2 ρ ∧ p.2 ρ ≤ b ρ := fun p hp ρ => by
      have h := mem_dualBoxPlaqs_iff.mp (hSub hp) ρ; dsimp only [a, b]; split_ifs at h <;> omega
    obtain ⟨U₀, hCurl₀, hSupp₀⟩ := exists_compact_potential_Z2 hCl hab hSupp
    have hSuppCold : ∀ e : LinkZ4, U₀ e ≠ 0 → e ∈ coldDualLinks lo L := fun e he => by
      have hB := hSupp₀ e he
      refine mem_coldDualLinks_iff.mpr ⟨hB e.1, fun ρ hne => ⟨?_, (hB ρ).2⟩⟩
      by_contra hlt
      have hEqA : e.2 ρ = a ρ := by have := (hB ρ).1; dsimp only [a] at *; omega
      let d : DirPair4 := if h : e.1 < ρ then ⟨(e.1, ρ), h⟩ else ⟨(ρ, e.1), lt_of_le_of_ne (not_lt.mp h) hne⟩
      let p : PlaqZ4 := (d, unstepZ4 e.2 ρ)
      have hpNot : p ∉ ω := fun hpω => by
        have := (hSupp p hpω ρ).1; dsimp only [p, unstepZ4] at this; simp only [Function.update_self] at this; omega
      have hCurlP : plaqZ2Z4 U₀ p = 0 := by rw [hCurl₀ p, if_neg hpNot]
      have hOther0 : ∀ f ∈ plaqEdgesZ4 p, f ≠ e → U₀ f = 0 := fun f hf hfe => by
        by_contra hfne
        have hfB := (hSupp₀ f hfne ρ).1
        have hFcoord : f.2 ρ = a ρ - 1 := by
          simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at hf
          dsimp only [d, p] at hf hfe
          split_ifs at hf hfe with hlt0
          · rcases hf with rfl | rfl | rfl | rfl
            · simp [unstepZ4, hEqA]
            · simp [stepZ4, unstepZ4, hne, hEqA]
            · exfalso; exact hfe (Prod.ext rfl (stepZ4_unstepZ4 e.2 ρ))
            · simp [unstepZ4, hEqA]
          · rcases hf with rfl | rfl | rfl | rfl
            · simp [unstepZ4, hEqA]
            · exfalso; exact hfe (Prod.ext rfl (stepZ4_unstepZ4 e.2 ρ))
            · simp [stepZ4, unstepZ4, hne, hEqA]
            · simp [unstepZ4, hEqA]
        omega
      have heMem : e ∈ plaqEdgesZ4 p := by
        dsimp only [p, d]; split_ifs with hlt0 <;> simp [plaqEdgesZ4, stepZ4_unstepZ4]
      have hSumEq : plaqZ2Z4 U₀ p = U₀ e := by
        unfold plaqZ2Z4
        rw [Finset.sum_eq_single e (fun f hf hfe => hOther0 f hf hfe) (fun hm => absurd heMem hm)]
      rw [hSumEq] at hCurlP
      exact he hCurlP
    let U : { e : LinkZ4 // e ∈ coldDualLinks lo L } → ZMod 2 := fun e => U₀ e.1
    have hExtEq : extendColdZero lo L U = U₀ := funext fun e => by
      unfold extendColdZero; split_ifs with he
      · rfl
      · by_contra hne; exact he (hSuppCold e (Ne.symm hne))
    refine ⟨U, ?_⟩
    ext p; simp only [coldDualExcited, Finset.mem_filter, hExtEq, hCurl₀ p]
    by_cases hp : p ∈ ω
    · simp [hp, hSub hp]
    · simp [hp]

end
end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
