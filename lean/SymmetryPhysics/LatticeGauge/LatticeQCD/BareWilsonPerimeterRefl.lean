/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterSpin
import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterGrassmann
import SymmetryPhysics.LatticeGauge.FradkinShenker.SUNSuperPolymer

/-!
# Transverse `ℤ₂ × ℤ₂` Reflections on 4D Open Boxes

Constructs involutive coordinate reflections along transverse axes `j = 1, 2` on finite 4D open
boxes `L : Fin 4 → ℕ`, generating `G_refl = Bool × Bool`:

1. Site, link, plaquette, and `SU(N)` gauge-configuration reflections
   (`reflAxisSite`, `reflAxisLink`, `reflAxisPlaq`, `reflAxisConfig`).
2. Product Haar measure preservation (`measurePreserving_reflAxisConfig`) and exact plaquette
   Boltzmann-weight covariance (`linkWeight_plaqHol4D_reflAxisConfig`).
3. `G_refl = Bool × Bool` group action (`gActSite`, `gActLink`, `gActPlaq`, `gActConfig`),
   invariance of `(x_0, x_3)` coordinates (`gActSite_preserves_03`), and pointwise fixation of the
   central `(y₀, z₀)` plane under `IsSymmYZ L y₀ z₀`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.FradkinShenkerSUN
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

abbrev Plaq4DZ (L : Fin 4 → ℕ) := Z2D4.Plaq4D L

section TransverseReflections
variable {L : Fin 4 → ℕ}

/-- Symmetry condition placing `(y₀, z₀)` at the center of the `(x_1, x_2)` transverse box axes. -/
def IsSymmYZ (L : Fin 4 → ℕ) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) : Prop :=
  2 * y₀.1 = L 1 ∧ 2 * z₀.1 = L 2

/-- Coordinate reflection of a site along axis `j : Fin 4`: `v j ↦ L j - v j`. -/
def reflAxisSite (j : Fin 4) (v : Site4D L) : Site4D L :=
  Function.update v j ⟨L j - (v j).1, by have := (v j).2; omega⟩

lemma reflAxisSite_apply_self (j : Fin 4) (v : Site4D L) :
    (reflAxisSite j v j).1 = L j - (v j).1 := by simp [reflAxisSite]

lemma reflAxisSite_apply_ne (j : Fin 4) {ρ : Fin 4} (h : ρ ≠ j) (v : Site4D L) :
    reflAxisSite j v ρ = v ρ := by simp [reflAxisSite, h]

lemma reflAxisSite_invol (j : Fin 4) (v : Site4D L) :
    reflAxisSite j (reflAxisSite j v) = v := by
  funext ρ; by_cases h : ρ = j
  · subst h; apply Fin.ext; simp only [reflAxisSite_apply_self]; have := (v ρ).2; omega
  · simp [reflAxisSite_apply_ne j h]

lemma reflAxisSite_comm {j₁ j₂ : Fin 4} (v : Site4D L) :
    reflAxisSite j₁ (reflAxisSite j₂ v) = reflAxisSite j₂ (reflAxisSite j₁ v) := by
  by_cases h : j₁ = j₂
  · subst h; rfl
  · funext ρ; by_cases h1 : ρ = j₁
    · subst h1; simp [reflAxisSite, h]
    · by_cases h2 : ρ = j₂
      · subst h2; simp [reflAxisSite, Ne.symm h]
      · simp [reflAxisSite, h1, h2]

lemma reflAxisSite_stepSite_ne {j μ : Fin 4} (h : μ ≠ j) (v : Site4D L) (hμ : (v μ).1 < L μ) :
    reflAxisSite j (stepSite v μ hμ) =
      stepSite (reflAxisSite j v) μ (by simpa [reflAxisSite_apply_ne j h] using hμ) := by
  funext ρ; by_cases h1 : ρ = j
  · subst h1; apply Fin.ext; simp [reflAxisSite, stepSite, h.symm]
  · by_cases h2 : ρ = μ
    · subst h2; apply Fin.ext; simp [reflAxisSite, stepSite, h1]
    · simp [reflAxisSite, stepSite, h1, h2]

lemma reflAxisSite_stepSite_self (j : Fin 4) (v : Site4D L) (hj : (v j).1 < L j) :
    stepSite (reflAxisSite j (stepSite v j hj)) j
      (by simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; omega) =
      reflAxisSite j v := by
  funext ρ; by_cases h : ρ = j
  · subst h; apply Fin.ext; simp only [stepSite, reflAxisSite, Function.update_self]; omega
  · simp [stepSite, reflAxisSite, h]

/-- Coordinate reflection of a link along axis `j`. -/
def reflAxisLink (j : Fin 4) : Link4D L → Link4D L
  | ⟨μ, ⟨v, hμ⟩⟩ =>
    if h : μ = j then
      ⟨μ, ⟨reflAxisSite j (stepSite v μ hμ),
        by subst h; simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; omega⟩⟩
    else
      ⟨μ, ⟨reflAxisSite j v, by simpa [reflAxisSite_apply_ne j h] using hμ⟩⟩

lemma reflAxisLink_eq_self (j : Fin 4) (v : Site4D L) (hj : (v j).1 < L j) :
    reflAxisLink j ⟨j, ⟨v, hj⟩⟩ = ⟨j, ⟨reflAxisSite j (stepSite v j hj),
      by simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; omega⟩⟩ := by
  simp [reflAxisLink]

lemma reflAxisLink_eq_ne {j μ : Fin 4} (h : μ ≠ j) (v : Site4D L) (hμ : (v μ).1 < L μ) :
    reflAxisLink j ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨reflAxisSite j v, by simpa [reflAxisSite_apply_ne j h] using hμ⟩⟩ := by
  simp [reflAxisLink, h]

lemma reflAxisLink_dir (j : Fin 4) (e : Link4D L) : (reflAxisLink j e).1 = e.1 := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩
  by_cases h : μ = j
  · subst h; rw [reflAxisLink_eq_self]
  · rw [reflAxisLink_eq_ne h]

lemma reflAxisLink_invol (j : Fin 4) (e : Link4D L) :
    reflAxisLink j (reflAxisLink j e) = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩
  have hL : ∀ {u w : Site4D L} {hu hw}, u = w → (⟨μ, ⟨u, hu⟩⟩ : Link4D L) = ⟨μ, ⟨w, hw⟩⟩ := fun he => by subst he; rfl
  by_cases h : μ = j
  · subst h; rw [reflAxisLink_eq_self, reflAxisLink_eq_self]
    exact hL (by rw [reflAxisSite_stepSite_self μ v hμ, reflAxisSite_invol])
  · rw [reflAxisLink_eq_ne h, reflAxisLink_eq_ne h]
    exact hL (reflAxisSite_invol j v)

lemma reflAxisLink_comm {j₁ j₂ : Fin 4} (e : Link4D L) :
    reflAxisLink j₁ (reflAxisLink j₂ e) = reflAxisLink j₂ (reflAxisLink j₁ e) := by
  by_cases h : j₁ = j₂
  · subst h; rfl
  · rcases e with ⟨μ, ⟨v, hμ⟩⟩
    have hL : ∀ {u w : Site4D L} {hu hw}, u = w → (⟨μ, ⟨u, hu⟩⟩ : Link4D L) = ⟨μ, ⟨w, hw⟩⟩ := fun he => by subst he; rfl
    by_cases h1 : μ = j₁
    · subst h1; have h2 : μ ≠ j₂ := h
      rw [reflAxisLink_eq_ne h2, reflAxisLink_eq_self, reflAxisLink_eq_self, reflAxisLink_eq_ne h2]
      exact hL (by rw [← reflAxisSite_stepSite_ne h2, reflAxisSite_comm])
    · by_cases h2 : μ = j₂
      · subst h2
        rw [reflAxisLink_eq_self, reflAxisLink_eq_ne h1, reflAxisLink_eq_ne h1, reflAxisLink_eq_self]
        exact hL (by rw [← reflAxisSite_stepSite_ne h1, reflAxisSite_comm])
      · rw [reflAxisLink_eq_ne h2, reflAxisLink_eq_ne h1, reflAxisLink_eq_ne h1, reflAxisLink_eq_ne h2]
        exact hL (reflAxisSite_comm v)

/-- The two endpoint sites of a 4D link. -/
def linkSites4D (e : Link4D L) : Finset (Site4D L) := {e.2.1, stepSite e.2.1 e.1 e.2.2}

lemma reflAxisLink_linkSites4D (j : Fin 4) (e : Link4D L) :
    linkSites4D (reflAxisLink j e) = (linkSites4D e).image (reflAxisSite j) := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h : μ = j
  · subst h; rw [reflAxisLink_eq_self]; simp only [linkSites4D, Finset.image_insert, Finset.image_singleton]
    rw [reflAxisSite_stepSite_self μ v hμ, Finset.pair_comm]
  · rw [reflAxisLink_eq_ne h]; simp only [linkSites4D, Finset.image_insert, Finset.image_singleton]
    rw [reflAxisSite_stepSite_ne h]

/-- Coordinate reflection of a plaquette along axis `j`. -/
def reflAxisPlaq (j : Fin 4) : Plaq4DZ L → Plaq4DZ L
  | ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ =>
    if hm : μ = j then
      ⟨μ, ν, ⟨reflAxisSite j (stepSite v μ hμ), hlt,
        by subst hm; simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; omega,
        by subst hm; simp only [reflAxisSite_apply_ne μ (ne_of_gt hlt), stepSite, Function.update_of_ne (ne_of_gt hlt)]; exact hν⟩⟩
    else if hn : ν = j then
      ⟨μ, ν, ⟨reflAxisSite j (stepSite v ν hν), hlt,
        by simp only [reflAxisSite_apply_ne j hm, stepSite, Function.update_of_ne (ne_of_lt hlt)]; exact hμ,
        by subst hn; simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; omega⟩⟩
    else
      ⟨μ, ν, ⟨reflAxisSite j v, hlt,
        by simpa [reflAxisSite_apply_ne j hm] using hμ,
        by simpa [reflAxisSite_apply_ne j hn] using hν⟩⟩

lemma reflAxisPlaq_eq_fst {μ ν : Fin 4} {v : Site4D L} {h : μ < ν ∧ (v μ).1 < L μ ∧ (v ν).1 < L ν} :
    reflAxisPlaq μ ⟨μ, ν, ⟨v, h⟩⟩ = ⟨μ, ν, ⟨reflAxisSite μ (stepSite v μ h.2.1), h.1,
      by simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; have := h.2.1; omega,
      by simp only [reflAxisSite_apply_ne μ (ne_of_gt h.1), stepSite, Function.update_of_ne (ne_of_gt h.1)]; exact h.2.2⟩⟩ := by
  rcases h with ⟨hlt, hμ, hν⟩; simp [reflAxisPlaq]

lemma reflAxisPlaq_eq_snd {μ ν : Fin 4} {v : Site4D L} {h : μ < ν ∧ (v μ).1 < L μ ∧ (v ν).1 < L ν} :
    reflAxisPlaq ν ⟨μ, ν, ⟨v, h⟩⟩ = ⟨μ, ν, ⟨reflAxisSite ν (stepSite v ν h.2.2), h.1,
      by simp only [reflAxisSite_apply_ne ν (ne_of_lt h.1), stepSite, Function.update_of_ne (ne_of_lt h.1)]; exact h.2.1,
      by simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; have := h.2.2; omega⟩⟩ := by
  rcases h with ⟨hlt, hμ, hν⟩; simp [reflAxisPlaq, ne_of_lt hlt]

lemma reflAxisPlaq_eq_ne {j μ ν : Fin 4} (hm : μ ≠ j) (hn : ν ≠ j)
    {v : Site4D L} {h : μ < ν ∧ (v μ).1 < L μ ∧ (v ν).1 < L ν} :
    reflAxisPlaq j ⟨μ, ν, ⟨v, h⟩⟩ = ⟨μ, ν, ⟨reflAxisSite j v, h.1,
      by simpa [reflAxisSite_apply_ne j hm] using h.2.1,
      by simpa [reflAxisSite_apply_ne j hn] using h.2.2⟩⟩ := by
  rcases h with ⟨hlt, hμ, hν⟩; simp [reflAxisPlaq, hm, hn]

lemma reflAxisPlaq_invol (j : Fin 4) (p : Plaq4DZ L) :
    reflAxisPlaq j (reflAxisPlaq j p) = p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hP : ∀ {u w : Site4D L} {hu hw}, u = w → (⟨μ, ν, ⟨u, hu⟩⟩ : Plaq4DZ L) = ⟨μ, ν, ⟨w, hw⟩⟩ := fun he => by subst he; rfl
  by_cases hm : μ = j
  · subst hm; rw [reflAxisPlaq_eq_fst, reflAxisPlaq_eq_fst]
    exact hP (by rw [reflAxisSite_stepSite_self μ v hμ, reflAxisSite_invol])
  · by_cases hn : ν = j
    · subst hn; rw [reflAxisPlaq_eq_snd, reflAxisPlaq_eq_snd]
      exact hP (by rw [reflAxisSite_stepSite_self ν v hν, reflAxisSite_invol])
    · rw [reflAxisPlaq_eq_ne hm hn, reflAxisPlaq_eq_ne hm hn]
      exact hP (reflAxisSite_invol j v)

lemma reflAxisPlaq_comm {j₁ j₂ : Fin 4} (p : Plaq4DZ L) :
    reflAxisPlaq j₁ (reflAxisPlaq j₂ p) = reflAxisPlaq j₂ (reflAxisPlaq j₁ p) := by
  by_cases h : j₁ = j₂
  · subst h; rfl
  · rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    have hμν : μ ≠ ν := ne_of_lt hlt
    have hstepComm : ∀ (a b : Fin 4) (hab : a ≠ b) (ha : (v a).1 < L a) (hb : (v b).1 < L b),
        stepSite (stepSite v a ha) b (by simpa [stepSite, hab.symm] using hb) =
        stepSite (stepSite v b hb) a (by simpa [stepSite, hab] using ha) := fun a b hab ha hb => by
      funext ρ; by_cases h1 : ρ = b
      · subst h1; apply Fin.ext; simp [stepSite, hab.symm]
      · by_cases h2 : ρ = a
        · subst h2; apply Fin.ext; simp [stepSite, hab]
        · simp [stepSite, h1, h2]
    have hP : ∀ {u w : Site4D L} {hu hw}, u = w → (⟨μ, ν, ⟨u, hu⟩⟩ : Plaq4DZ L) = ⟨μ, ν, ⟨w, hw⟩⟩ := fun he => by subst he; rfl
    by_cases hm1 : μ = j₁
    · subst hm1; have hm2 : μ ≠ j₂ := h
      by_cases hn2 : ν = j₂
      · subst hn2; rw [reflAxisPlaq_eq_snd, reflAxisPlaq_eq_fst, reflAxisPlaq_eq_fst, reflAxisPlaq_eq_snd]
        exact hP (by rw [← reflAxisSite_stepSite_ne hμν (hμ := by simpa [stepSite, hμν] using hμ),
          ← reflAxisSite_stepSite_ne hμν.symm (hμ := by simpa [stepSite, hμν.symm] using hν), hstepComm ν μ hμν.symm, reflAxisSite_comm])
      · rw [reflAxisPlaq_eq_ne hm2 hn2, reflAxisPlaq_eq_fst, reflAxisPlaq_eq_fst, reflAxisPlaq_eq_ne hm2 hn2]
        exact hP (by rw [← reflAxisSite_stepSite_ne hm2, reflAxisSite_comm])
    · by_cases hn1 : ν = j₁
      · subst hn1; have hn2 : ν ≠ j₂ := h
        by_cases hm2 : μ = j₂
        · subst hm2; rw [reflAxisPlaq_eq_fst, reflAxisPlaq_eq_snd, reflAxisPlaq_eq_snd, reflAxisPlaq_eq_fst]
          exact hP (by rw [← reflAxisSite_stepSite_ne hμν.symm (hμ := by simpa [stepSite, hμν.symm] using hν),
            ← reflAxisSite_stepSite_ne hμν (hμ := by simpa [stepSite, hμν] using hμ), hstepComm μ ν hμν, reflAxisSite_comm])
        · rw [reflAxisPlaq_eq_ne hm2 hn2, reflAxisPlaq_eq_snd, reflAxisPlaq_eq_snd, reflAxisPlaq_eq_ne hm2 hn2]
          exact hP (by rw [← reflAxisSite_stepSite_ne hn2, reflAxisSite_comm])
      · by_cases hm2 : μ = j₂
        · subst hm2; rw [reflAxisPlaq_eq_fst, reflAxisPlaq_eq_ne hm1 hn1, reflAxisPlaq_eq_ne hm1 hn1, reflAxisPlaq_eq_fst]
          exact hP (by rw [← reflAxisSite_stepSite_ne hm1, reflAxisSite_comm])
        · by_cases hn2 : ν = j₂
          · subst hn2; rw [reflAxisPlaq_eq_snd, reflAxisPlaq_eq_ne hm1 hn1, reflAxisPlaq_eq_ne hm1 hn1, reflAxisPlaq_eq_snd]
            exact hP (by rw [← reflAxisSite_stepSite_ne hn1, reflAxisSite_comm])
          · rw [reflAxisPlaq_eq_ne hm2 hn2, reflAxisPlaq_eq_ne hm1 hn1, reflAxisPlaq_eq_ne hm1 hn1, reflAxisPlaq_eq_ne hm2 hn2]
            exact hP (reflAxisSite_comm v)

lemma reflAxisPlaq_edges (j : Fin 4) (p : Plaq4DZ L) :
    plaq4DEdges (reflAxisPlaq j p) = (plaq4DEdges p).image (reflAxisLink j) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hμν : μ ≠ ν := ne_of_lt hlt
  have hlink : ∀ {α : Fin 4} {u w : Site4D L} {hu hw}, u = w → (⟨α, ⟨u, hu⟩⟩ : Link4D L) = ⟨α, ⟨w, hw⟩⟩ := fun h => by subst h; rfl
  have hstepComm : ∀ (a b : Fin 4) (hab : a ≠ b) (ha : (v a).1 < L a) (hb : (v b).1 < L b),
      stepSite (stepSite v a ha) b (by simpa [stepSite, hab.symm] using hb) =
      stepSite (stepSite v b hb) a (by simpa [stepSite, hab] using ha) := fun a b hab ha hb => by
    funext ρ; by_cases h1 : ρ = b
    · subst h1; apply Fin.ext; simp [stepSite, hab.symm]
    · by_cases h2 : ρ = a
      · subst h2; apply Fin.ext; simp [stepSite, hab]
      · simp [stepSite, h1, h2]
  by_cases hm : μ = j
  · subst hm; have hn : ν ≠ μ := hμν.symm
    have e1 : stepSite (reflAxisSite μ (stepSite v μ hμ)) μ
        (by simp [reflAxisSite, stepSite]; omega) = reflAxisSite μ v := reflAxisSite_stepSite_self μ v hμ
    have e2 : stepSite (reflAxisSite μ (stepSite v μ hμ)) ν
        (by simp [reflAxisSite, stepSite, hn]; exact hν) = reflAxisSite μ (stepSite (stepSite v ν hν) μ (by simpa [stepSite, hμν] using hμ)) := by
      rw [← hstepComm μ ν hμν, ← reflAxisSite_stepSite_ne hn]
    rw [reflAxisPlaq_eq_fst]; simp only [plaq4DEdges, Finset.image_insert, Finset.image_singleton,
      reflAxisLink_eq_self, reflAxisLink_eq_ne hn]
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (hlink e1)))
    · exact Or.inr (Or.inr (Or.inl (hlink e2)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (hlink e2.symm)))
    · exact Or.inr (Or.inl (hlink e1.symm))
  · by_cases hn : ν = j
    · subst hn
      have e1 : stepSite (reflAxisSite ν (stepSite v ν hν)) μ
          (by simp [reflAxisSite, stepSite, hm]; exact hμ) = reflAxisSite ν (stepSite (stepSite v μ hμ) ν (by simpa [stepSite, hμν.symm] using hν)) := by
        rw [← hstepComm ν μ hμν.symm, ← reflAxisSite_stepSite_ne hm]
      have e2 : stepSite (reflAxisSite ν (stepSite v ν hν)) ν
          (by simp [reflAxisSite, stepSite]; omega) = reflAxisSite ν v := reflAxisSite_stepSite_self ν v hν
      rw [reflAxisPlaq_eq_snd]; simp only [plaq4DEdges, Finset.image_insert, Finset.image_singleton,
        reflAxisLink_eq_self, reflAxisLink_eq_ne hm]
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl (hlink e1))
      · exact Or.inl (hlink e2)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl (hlink e2.symm)))
      · exact Or.inr (Or.inl (hlink e1.symm))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr rfl))
    · have s1 := reflAxisSite_stepSite_ne hm v hμ
      have s2 := reflAxisSite_stepSite_ne hn v hν
      rw [reflAxisPlaq_eq_ne hm hn]; simp only [plaq4DEdges, Finset.image_insert, Finset.image_singleton,
        reflAxisLink_eq_ne hm, reflAxisLink_eq_ne hn]
      ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hlink s1.symm))
      · exact Or.inr (Or.inr (Or.inl (hlink s2.symm)))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hlink s1))
      · exact Or.inr (Or.inr (Or.inl (hlink s2)))
      · exact Or.inr (Or.inr (Or.inr rfl))

/-- Gauge-field reflection along axis `j` (inverts links along axis `j`). -/
def reflAxisConfig {N : ℕ} (j : Fin 4) (U : Config4D N L) : Config4D N L :=
  fun e => if e.1 = j then (U (reflAxisLink j e))⁻¹ else U (reflAxisLink j e)

lemma reflAxisConfig_invol {N : ℕ} (j : Fin 4) (U : Config4D N L) :
    reflAxisConfig j (reflAxisConfig j U) = U := by
  funext e; simp only [reflAxisConfig, reflAxisLink_dir, reflAxisLink_invol]; split_ifs <;> simp

lemma reflAxisConfig_comm {N : ℕ} {j₁ j₂ : Fin 4} (U : Config4D N L) :
    reflAxisConfig j₁ (reflAxisConfig j₂ U) = reflAxisConfig j₂ (reflAxisConfig j₁ U) := by
  by_cases h : j₁ = j₂
  · subst h; rfl
  · funext e; simp only [reflAxisConfig, reflAxisLink_dir, reflAxisLink_comm]
    split_ifs <;> simp_all

lemma continuous_reflAxisConfig (N : ℕ) (j : Fin 4) : Continuous (@reflAxisConfig L N j) :=
  continuous_pi fun e => by
    unfold reflAxisConfig; split_ifs
    · exact continuous_inv.comp (continuous_apply (reflAxisLink j e))
    · exact continuous_apply (reflAxisLink j e)

/-- `reflAxisConfig j` preserves the product Haar measure `μConfig4D N L`. -/
theorem measurePreserving_reflAxisConfig (N : ℕ) (j : Fin 4) :
    MeasurePreserving (@reflAxisConfig L N j) (μConfig4D N L) (μConfig4D N L) := by
  let perm : Link4D L ≃ Link4D L :=
    ⟨reflAxisLink j, reflAxisLink j, reflAxisLink_invol j, reflAxisLink_invol j⟩
  let invAct : Link4D L → CompactSU N → CompactSU N :=
    fun e u => if e.1 = j then u⁻¹ else u
  have hcomp : (@reflAxisConfig L N j) = (fun U e => invAct e (U e)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link4D L => CompactSU N) perm.symm) := by
    funext U e; simp [reflAxisConfig, invAct, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, perm]
  rw [hcomp]
  have h1 : MeasurePreserving ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link4D L => CompactSU N) perm.symm)
      (μConfig4D N L) (μConfig4D N L) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Link4D L => suNHaarMeasure N) perm.symm
  have h2 : MeasurePreserving (fun U : Config4D N L => fun e => invAct e (U e)) (μConfig4D N L) (μConfig4D N L) :=
    MeasureTheory.measurePreserving_pi _ _ fun e => by
      dsimp only [invAct]; split_ifs
      · exact measurePreserving_inv_suN N
      · exact MeasurePreserving.id _
  exact h2.comp h1

/-- Plaquette Boltzmann weights are covariant under `reflAxisConfig j`. -/
theorem linkWeight_plaqHol4D_reflAxisConfig {N : ℕ} (j : Fin 4) (β : ℝ)
    (U : Config4D N L) (p : Plaq4DZ L) :
    linkWeight N β (plaqHol4D N (reflAxisConfig j U) p) =
      linkWeight N β (plaqHol4D N U (reflAxisPlaq j p)) := by
  have hre_conj : ∀ g W : CompactSU N, linkWeight N β (g⁻¹ * W⁻¹ * g) = linkWeight N β W := fun g W => by
    unfold linkWeight; congr 2
    rw [show g⁻¹ * W⁻¹ * g = g⁻¹ * W⁻¹ * (g⁻¹)⁻¹ by simp, suNReTr_conj, suNReTr_inv]
  have hlink : ∀ {α : Fin 4} {u w : Site4D L} {hu hw}, u = w → (⟨α, ⟨u, hu⟩⟩ : Link4D L) = ⟨α, ⟨w, hw⟩⟩ := fun h => by subst h; rfl
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hμν : μ ≠ ν := ne_of_lt hlt
  have hstepComm : ∀ (a b : Fin 4) (hab : a ≠ b) (ha : (v a).1 < L a) (hb : (v b).1 < L b),
      stepSite (stepSite v a ha) b (by simpa [stepSite, hab.symm] using hb) =
      stepSite (stepSite v b hb) a (by simpa [stepSite, hab] using ha) := fun a b hab ha hb => by
    funext ρ; by_cases h1 : ρ = b
    · subst h1; apply Fin.ext; simp [stepSite, hab.symm]
    · by_cases h2 : ρ = a
      · subst h2; apply Fin.ext; simp [stepSite, hab]
      · simp [stepSite, h1, h2]
  by_cases hm : μ = j
  · subst hm; have hn : ν ≠ μ := hμν.symm
    set p0 : Plaq4DZ L := ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    set p' : Plaq4DZ L := reflAxisPlaq μ p0
    have hp' : p' = ⟨μ, ν, ⟨reflAxisSite μ (stepSite v μ hμ), hlt,
        by simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; omega,
        by simp only [reflAxisSite_apply_ne μ (ne_of_gt hlt), stepSite, Function.update_of_ne (ne_of_gt hlt)]; exact hν⟩⟩ :=
      reflAxisPlaq_eq_fst
    have h1 : reflAxisLink μ (SU2D4Coupled.plaqEdge1 p0) = SU2D4Coupled.plaqEdge1 p' := by
      rw [hp']; exact reflAxisLink_eq_self μ v hμ
    have h2 : reflAxisLink μ (SU2D4Coupled.plaqEdge2 p0) = SU2D4Coupled.plaqEdge4 p' := by
      rw [hp']; exact reflAxisLink_eq_ne hn (stepSite v μ hμ) _
    have h3 : reflAxisLink μ (SU2D4Coupled.plaqEdge3 p0) = SU2D4Coupled.plaqEdge3 p' := by
      rw [hp']; change reflAxisLink μ ⟨μ, ⟨stepSite v ν hν, _⟩⟩ = _
      rw [reflAxisLink_eq_self]
      exact hlink (by rw [← hstepComm μ ν hμν, reflAxisSite_stepSite_ne hn])
    have h4 : reflAxisLink μ (SU2D4Coupled.plaqEdge4 p0) = SU2D4Coupled.plaqEdge2 p' := by
      rw [hp']; change reflAxisLink μ ⟨ν, ⟨v, hν⟩⟩ = _
      rw [reflAxisLink_eq_ne hn]
      exact hlink (reflAxisSite_stepSite_self μ v hμ).symm
    have hhol : plaqHol4D N (reflAxisConfig μ U) p0 =
        (U (SU2D4Coupled.plaqEdge1 p'))⁻¹ * (plaqHol4D N U p')⁻¹ * (U (SU2D4Coupled.plaqEdge1 p')) := by
      have hd1 : (SU2D4Coupled.plaqEdge1 p0).1 = μ := rfl
      have hd2 : (SU2D4Coupled.plaqEdge2 p0).1 = ν := rfl
      have hd3 : (SU2D4Coupled.plaqEdge3 p0).1 = μ := rfl
      have hd4 : (SU2D4Coupled.plaqEdge4 p0).1 = ν := rfl
      simp only [plaqHol4D, reflAxisConfig, hd1, hd2, hd3, hd4, ↓reduceIte, hn, h1, h2, h3, h4]
      group
    rw [hhol]; exact hre_conj _ _
  · by_cases hn : ν = j
    · subst hn
      set p0 : Plaq4DZ L := ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
      set p' : Plaq4DZ L := reflAxisPlaq ν p0
      have hp' : p' = ⟨μ, ν, ⟨reflAxisSite ν (stepSite v ν hν), hlt,
          by simp only [reflAxisSite_apply_ne ν (ne_of_lt hlt), stepSite, Function.update_of_ne (ne_of_lt hlt)]; exact hμ,
          by simp only [reflAxisSite_apply_self, stepSite, Function.update_self]; omega⟩⟩ :=
        reflAxisPlaq_eq_snd
      have h1 : reflAxisLink ν (SU2D4Coupled.plaqEdge1 p0) = SU2D4Coupled.plaqEdge3 p' := by
        rw [hp']; change reflAxisLink ν ⟨μ, ⟨v, hμ⟩⟩ = _
        rw [reflAxisLink_eq_ne hm]; exact hlink (reflAxisSite_stepSite_self ν v hν).symm
      have h2 : reflAxisLink ν (SU2D4Coupled.plaqEdge2 p0) = SU2D4Coupled.plaqEdge2 p' := by
        rw [hp']; change reflAxisLink ν ⟨ν, ⟨stepSite v μ hμ, _⟩⟩ = _
        rw [reflAxisLink_eq_self]
        exact hlink (by rw [← hstepComm ν μ hμν.symm, reflAxisSite_stepSite_ne hm])
      have h3 : reflAxisLink ν (SU2D4Coupled.plaqEdge3 p0) = SU2D4Coupled.plaqEdge1 p' := by
        rw [hp']; exact reflAxisLink_eq_ne hm (stepSite v ν hν) _
      have h4 : reflAxisLink ν (SU2D4Coupled.plaqEdge4 p0) = SU2D4Coupled.plaqEdge4 p' := by
        rw [hp']; exact reflAxisLink_eq_self ν v hν
      have hhol : plaqHol4D N (reflAxisConfig ν U) p0 =
          (U (SU2D4Coupled.plaqEdge4 p'))⁻¹ * (plaqHol4D N U p')⁻¹ * (U (SU2D4Coupled.plaqEdge4 p')) := by
        have hd1 : (SU2D4Coupled.plaqEdge1 p0).1 = μ := rfl
        have hd2 : (SU2D4Coupled.plaqEdge2 p0).1 = ν := rfl
        have hd3 : (SU2D4Coupled.plaqEdge3 p0).1 = μ := rfl
        have hd4 : (SU2D4Coupled.plaqEdge4 p0).1 = ν := rfl
        simp only [plaqHol4D, reflAxisConfig, hd1, hd2, hd3, hd4, ↓reduceIte, hm, h1, h2, h3, h4]
        group
      rw [hhol]; exact hre_conj _ _
    · congr 1
      set p0 : Plaq4DZ L := ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
      set p' : Plaq4DZ L := reflAxisPlaq j p0
      have hp' : p' = ⟨μ, ν, ⟨reflAxisSite j v, hlt,
          by simpa [reflAxisSite_apply_ne j hm] using hμ,
          by simpa [reflAxisSite_apply_ne j hn] using hν⟩⟩ := reflAxisPlaq_eq_ne hm hn
      have h1 : reflAxisLink j (SU2D4Coupled.plaqEdge1 p0) = SU2D4Coupled.plaqEdge1 p' := by
        rw [hp']; exact reflAxisLink_eq_ne hm v hμ
      have h2 : reflAxisLink j (SU2D4Coupled.plaqEdge2 p0) = SU2D4Coupled.plaqEdge2 p' := by
        rw [hp']; change reflAxisLink j ⟨ν, ⟨stepSite v μ hμ, _⟩⟩ = _
        rw [reflAxisLink_eq_ne hn]; exact hlink (reflAxisSite_stepSite_ne hm v hμ)
      have h3 : reflAxisLink j (SU2D4Coupled.plaqEdge3 p0) = SU2D4Coupled.plaqEdge3 p' := by
        rw [hp']; change reflAxisLink j ⟨μ, ⟨stepSite v ν hν, _⟩⟩ = _
        rw [reflAxisLink_eq_ne hm]; exact hlink (reflAxisSite_stepSite_ne hn v hν)
      have h4 : reflAxisLink j (SU2D4Coupled.plaqEdge4 p0) = SU2D4Coupled.plaqEdge4 p' := by
        rw [hp']; exact reflAxisLink_eq_ne hn v hν
      have hd1 : (SU2D4Coupled.plaqEdge1 p0).1 = μ := rfl
      have hd2 : (SU2D4Coupled.plaqEdge2 p0).1 = ν := rfl
      have hd3 : (SU2D4Coupled.plaqEdge3 p0).1 = μ := rfl
      have hd4 : (SU2D4Coupled.plaqEdge4 p0).1 = ν := rfl
      simp only [plaqHol4D, reflAxisConfig, hd1, hd2, hd3, hd4, hm, hn, ↓reduceIte, h1, h2, h3, h4]

/-- `G_refl = Bool × Bool` action on sites, links, plaquettes, and gauge configs via `j = 1, 2`. -/
def gActSite (g : Bool × Bool) (v : Site4D L) : Site4D L :=
  (if g.1 then reflAxisSite 1 else id) ((if g.2 then reflAxisSite 2 else id) v)

def gActLink (g : Bool × Bool) (e : Link4D L) : Link4D L :=
  (if g.1 then reflAxisLink 1 else id) ((if g.2 then reflAxisLink 2 else id) e)

def gActPlaq (g : Bool × Bool) (p : Plaq4DZ L) : Plaq4DZ L :=
  (if g.1 then reflAxisPlaq 1 else id) ((if g.2 then reflAxisPlaq 2 else id) p)

def gActConfig {N : ℕ} (g : Bool × Bool) (U : Config4D N L) : Config4D N L :=
  (if g.1 then reflAxisConfig 1 else id) ((if g.2 then reflAxisConfig 2 else id) U)

lemma gActSite_mul (g h : Bool × Bool) (v : Site4D L) :
    gActSite (Bool.xor g.1 h.1, Bool.xor g.2 h.2) v = gActSite g (gActSite h v) := by
  rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
  cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;>
    simp [gActSite, reflAxisSite_invol, reflAxisSite_comm]

lemma gActLink_mul (g h : Bool × Bool) (e : Link4D L) :
    gActLink (Bool.xor g.1 h.1, Bool.xor g.2 h.2) e = gActLink g (gActLink h e) := by
  rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
  cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;>
    simp [gActLink, reflAxisLink_invol, reflAxisLink_comm]

lemma gActPlaq_mul (g h : Bool × Bool) (p : Plaq4DZ L) :
    gActPlaq (Bool.xor g.1 h.1, Bool.xor g.2 h.2) p = gActPlaq g (gActPlaq h p) := by
  rcases g with ⟨g1, g2⟩; rcases h with ⟨h1, h2⟩
  cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;>
    simp [gActPlaq, reflAxisPlaq_invol, reflAxisPlaq_comm]

lemma gActSite_preserves_03 (g : Bool × Bool) (v : Site4D L) :
    gActSite g v 0 = v 0 ∧ gActSite g v 3 = v 3 := by
  rcases g with ⟨g1, g2⟩; cases g1 <;> cases g2 <;>
    simp [gActSite, reflAxisSite_apply_ne 1 (show (0 : Fin 4) ≠ 1 by decide),
      reflAxisSite_apply_ne 1 (show (3 : Fin 4) ≠ 1 by decide),
      reflAxisSite_apply_ne 2 (show (0 : Fin 4) ≠ 2 by decide),
      reflAxisSite_apply_ne 2 (show (3 : Fin 4) ≠ 2 by decide)]

lemma gActSite_fix_of_yz {y₀ : Fin (L 1 + 1)} {z₀ : Fin (L 2 + 1)}
    (hsym : IsSymmYZ L y₀ z₀) {v : Site4D L} (hv1 : v 1 = y₀) (hv2 : v 2 = z₀) (g : Bool × Bool) :
    gActSite g v = v := by
  have hr1 : reflAxisSite 1 v = v := funext fun ρ => by
    by_cases h : ρ = 1
    · subst h; apply Fin.ext; simp only [reflAxisSite_apply_self, hv1]; have := hsym.1; omega
    · exact reflAxisSite_apply_ne 1 h v
  have hr2 : reflAxisSite 2 v = v := funext fun ρ => by
    by_cases h : ρ = 2
    · subst h; apply Fin.ext; simp only [reflAxisSite_apply_self, hv2]; have := hsym.2; omega
    · exact reflAxisSite_apply_ne 2 h v
  rcases g with ⟨g1, g2⟩; cases g1 <;> cases g2 <;> simp [gActSite, hr1, hr2]

lemma gActLink_linkSites4D (g : Bool × Bool) (e : Link4D L) :
    linkSites4D (gActLink g e) = (linkSites4D e).image (gActSite g) := by
  rcases g with ⟨g1, g2⟩; cases g1 <;> cases g2
  · have h0 : gActSite (L := L) (false, false) = id := funext fun _ => by simp [gActSite]
    simp [gActLink, h0]
  · simp only [gActLink, Bool.false_eq_true, ↓reduceIte, id_eq, reflAxisLink_linkSites4D]; congr 1
  · simp only [gActLink, Bool.false_eq_true, ↓reduceIte, id_eq, reflAxisLink_linkSites4D]; congr 1
  · simp only [gActLink, ↓reduceIte, reflAxisLink_linkSites4D, Finset.image_image]; congr 1

lemma gActPlaq_edges (g : Bool × Bool) (p : Plaq4DZ L) :
    plaq4DEdges (gActPlaq g p) = (plaq4DEdges p).image (gActLink g) := by
  rcases g with ⟨g1, g2⟩; cases g1 <;> cases g2
  · have h0 : gActLink (L := L) (false, false) = id := funext fun _ => by simp [gActLink]
    simp [gActPlaq, h0]
  · simp only [gActPlaq, Bool.false_eq_true, ↓reduceIte, id_eq, reflAxisPlaq_edges]; congr 1
  · simp only [gActPlaq, Bool.false_eq_true, ↓reduceIte, id_eq, reflAxisPlaq_edges]; congr 1
  · simp only [gActPlaq, ↓reduceIte, reflAxisPlaq_edges, Finset.image_image]; congr 1

end TransverseReflections

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
