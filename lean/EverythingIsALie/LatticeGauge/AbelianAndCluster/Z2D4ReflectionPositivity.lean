/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4AreaLaw
import EverythingIsALie.LatticeGauge.AbelianAndCluster.MathlibOSInnerProduct

/-!
# Osterwalder–Seiler Reflection Positivity on the 4D Euclidean `ℤ₂` Lattice Gauge Path Integral

Proves **exact finite-volume Osterwalder–Seiler site-plane
reflection positivity** and **OS Cauchy–Schwarz** directly on the 4D Euclidean `ℤ₂` Wegner lattice
gauge Boltzmann path integral on `symL Lx Ly Lz T := ![Lx, Ly, Lz, 2 * T]` across the Euclidean
time hyperplane `t = T` (`μ = 3`), reusing `Site4D`, `Link4D`, `Plaq4D`, `Z2Config4D`, `plaqZ2_4D`,
`boltzmannWeight4D`, `partitionFn4D`, and `z2Spin` from `LatticeZ2D4AreaLaw.lean`, and bridging
into `OSBilinearForm` and the Mathlib `InnerProductSpace ℝ` `OSPreHilbert` (`MathlibOSInnerProduct`).

## Scope
Proves exact finite-volume Osterwalder–Seiler site-plane reflection positivity
(`z2_4d_reflection_positivity_sum`, `z2_4d_reflection_positivity`), 4D Boltzmann factorization
(`boltzmannWeight4D_split_factorization`), `OSBilinearForm` / `OSPreHilbert` instantiation
(`z2D4OSBilinearForm`, `z2D4OSPreHilbert`), 4D OS Cauchy–Schwarz (`z2_4d_os_cauchy_schwarz`),
positive-half plaquette correlator nonnegativity (`z2_4d_plaquette_correlator_nonneg`), and a
concrete `1 × 1 × 1 × 2` (`T = 1`) witness (`z2_4d_os_prehilbert_nontrivial_witness`) for **4D
Euclidean Abelian `ℤ₂` lattice gauge theory**.
**Scope boundary:** This is not a proof of the 4D non-Abelian continuum Yang–Mills mass gap.
-/

namespace EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge
open scoped BigOperators InnerProductSpace

/-! ### 1. Exact 4D Euclidean Time-Reflection Involution `θ` Across `t = T` (`μ = 3`) -/

/-- Symmetric 4D Euclidean lattice dimensions `![Lx, Ly, Lz, 2 * T]` around `t = T`. -/
def symL (Lx Ly Lz T : ℕ) : Fin 4 → ℕ := ![Lx, Ly, Lz, 2 * T]
@[simp] theorem symL_three (Lx Ly Lz T : ℕ) : symL Lx Ly Lz T 3 = 2 * T := rfl
theorem symL_eq_vec (Lx Ly Lz T : ℕ) : symL Lx Ly Lz T = ![Lx, Ly, Lz, 2 * T] := rfl

section Reflection4D
variable {Lx Ly Lz T : ℕ}

private lemma link4D_mk_eq {L : Fin 4 → ℕ} {μ : Fin 4} {v₁ v₂ : Site4D L} {h₁ : (v₁ μ).1 < L μ} {h₂ : (v₂ μ).1 < L μ} (h : v₁ = v₂) : (⟨μ, ⟨v₁, h₁⟩⟩ : Link4D L) = ⟨μ, ⟨v₂, h₂⟩⟩ := by subst h; rfl
private lemma plaq4D_mk_eq {L : Fin 4 → ℕ} {μ ν : Fin 4} {v₁ v₂ : Site4D L} {h₁ : μ < ν ∧ (v₁ μ).1 < L μ ∧ (v₁ ν).1 < L ν} {h₂ : μ < ν ∧ (v₂ μ).1 < L μ ∧ (v₂ ν).1 < L ν} (h : v₁ = v₂) : (⟨μ, ν, ⟨v₁, h₁⟩⟩ : Plaq4D L) = ⟨μ, ν, ⟨v₂, h₂⟩⟩ := by subst h; rfl
private lemma fin4_ne_three_of_lt {μ ν : Fin 4} (hlt : μ < ν) : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
private lemma site4D_t_le (v : Site4D (symL Lx Ly Lz T)) : (v 3).1 ≤ 2 * T := by have h : (v 3).1 < 2 * T + 1 := (v 3).2; omega
@[simp] private lemma stepSite_self_val {L : Fin 4 → ℕ} (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) : (stepSite v μ h μ).1 = (v μ).1 + 1 := by unfold stepSite; rw [Function.update_self]
@[simp] private lemma stepSite_ne_val {L : Fin 4 → ℕ} (v : Site4D L) {μ ρ : Fin 4} (h : (v μ).1 < L μ) (hne : ρ ≠ μ) : stepSite v μ h ρ = v ρ := Function.update_of_ne hne _ v

/-- Site reflection `t ↦ 2 * T - t` across `t = T` (fixes `t = T`, involutive). -/
def reflectSite4D (v : Site4D (symL Lx Ly Lz T)) : Site4D (symL Lx Ly Lz T) := Function.update v 3 ⟨2 * T - (v 3).1, by show 2 * T - (v 3).1 < 2 * T + 1; omega⟩
/-- Temporal-edge base-site reflection `t ↦ 2 * T - 1 - t` for `t < 2 * T`. -/
def reflectTimeEdge4D (v : Site4D (symL Lx Ly Lz T)) (_ht : (v 3).1 < symL Lx Ly Lz T 3) : Site4D (symL Lx Ly Lz T) := Function.update v 3 ⟨2 * T - 1 - (v 3).1, by show 2 * T - 1 - (v 3).1 < 2 * T + 1; omega⟩
@[simp] private lemma reflectSite4D_three (v : Site4D (symL Lx Ly Lz T)) : (reflectSite4D v 3).1 = 2 * T - (v 3).1 := by unfold reflectSite4D; rw [Function.update_self]
@[simp] private lemma reflectSite4D_ne (v : Site4D (symL Lx Ly Lz T)) {μ : Fin 4} (h : μ ≠ 3) : reflectSite4D v μ = v μ := Function.update_of_ne h _ v
@[simp] private lemma reflectTimeEdge4D_three (v : Site4D (symL Lx Ly Lz T)) (ht : (v 3).1 < symL Lx Ly Lz T 3) : (reflectTimeEdge4D v ht 3).1 = 2 * T - 1 - (v 3).1 := by unfold reflectTimeEdge4D; rw [Function.update_self]
@[simp] private lemma reflectTimeEdge4D_ne (v : Site4D (symL Lx Ly Lz T)) (ht : (v 3).1 < symL Lx Ly Lz T 3) {μ : Fin 4} (h : μ ≠ 3) : reflectTimeEdge4D v ht μ = v μ := Function.update_of_ne h _ v

@[simp] theorem reflectSite4D_invol (v : Site4D (symL Lx Ly Lz T)) : reflectSite4D (reflectSite4D v) = v := by
  funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectSite4D_three]; have := site4D_t_le v; omega
  · simp [h]
private lemma reflectTimeEdge4D_lt (v : Site4D (symL Lx Ly Lz T)) (ht : (v 3).1 < symL Lx Ly Lz T 3) : (reflectTimeEdge4D v ht 3).1 < symL Lx Ly Lz T 3 := by
  have ht' : (v 3).1 < 2 * T := ht; rw [reflectTimeEdge4D_three]; show 2 * T - 1 - (v 3).1 < 2 * T; omega
private lemma reflectTimeEdge4D_invol (v : Site4D (symL Lx Ly Lz T)) (ht : (v 3).1 < symL Lx Ly Lz T 3) :
    reflectTimeEdge4D (reflectTimeEdge4D v ht) (reflectTimeEdge4D_lt v ht) = v := by
  have ht' : (v 3).1 < 2 * T := ht; funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectTimeEdge4D_three]; omega
  · simp [h]
private lemma reflectSite4D_stepSite_spatial (v : Site4D (symL Lx Ly Lz T)) {μ : Fin 4} (hμ3 : μ ≠ 3) (hμ : (v μ).1 < symL Lx Ly Lz T μ) :
    reflectSite4D (stepSite v μ hμ) = stepSite (reflectSite4D v) μ (by simpa [hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [h3]
    · simp [h3, hρ]
private lemma reflectTimeEdge4D_stepSite_spatial (v : Site4D (symL Lx Ly Lz T)) {μ : Fin 4} (hμ3 : μ ≠ 3) (hμ : (v μ).1 < symL Lx Ly Lz T μ) (ht : (v 3).1 < symL Lx Ly Lz T 3) :
    reflectTimeEdge4D (stepSite v μ hμ) (by simpa [hμ3.symm] using ht) = stepSite (reflectTimeEdge4D v ht) μ (by simpa [hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [h3]
    · simp [h3, hρ]
private lemma reflectSite4D_eq_stepSite_reflectTimeEdge4D (v : Site4D (symL Lx Ly Lz T)) (ht : (v 3).1 < symL Lx Ly Lz T 3) :
    reflectSite4D v = stepSite (reflectTimeEdge4D v ht) 3 (reflectTimeEdge4D_lt v ht) := by
  have ht' : (v 3).1 < 2 * T := ht; funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp only [reflectSite4D_three, stepSite_self_val, reflectTimeEdge4D_three]; omega
  · simp [h3]
private lemma reflectSite4D_stepSite_time (v : Site4D (symL Lx Ly Lz T)) (ht : (v 3).1 < symL Lx Ly Lz T 3) :
    reflectSite4D (stepSite v 3 ht) = reflectTimeEdge4D v ht := by
  have ht' : (v 3).1 < 2 * T := ht; funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp only [reflectSite4D_three, stepSite_self_val, reflectTimeEdge4D_three]; omega
  · simp [h3]

private def reflectLink4DFun (e : Link4D (symL Lx Ly Lz T)) : Link4D (symL Lx Ly Lz T) :=
  if h3 : e.1 = 3 then ⟨3, ⟨reflectTimeEdge4D e.2.1 (h3 ▸ e.2.2), reflectTimeEdge4D_lt e.2.1 (h3 ▸ e.2.2)⟩⟩
  else ⟨e.1, ⟨reflectSite4D e.2.1, by simpa [h3] using e.2.2⟩⟩
private lemma reflectLink4DFun_three {v : Site4D (symL Lx Ly Lz T)} {ht : (v 3).1 < symL Lx Ly Lz T 3} :
    reflectLink4DFun ⟨3, ⟨v, ht⟩⟩ = ⟨3, ⟨reflectTimeEdge4D v ht, reflectTimeEdge4D_lt v ht⟩⟩ := by unfold reflectLink4DFun; rw [dif_pos rfl]
private lemma reflectLink4DFun_spatial {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (symL Lx Ly Lz T)} {hμ : (v μ).1 < symL Lx Ly Lz T μ} :
    reflectLink4DFun ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨reflectSite4D v, by simpa [h3] using hμ⟩⟩ := by unfold reflectLink4DFun; rw [dif_neg h3]
private lemma reflectLink4DFun_invol (e : Link4D (symL Lx Ly Lz T)) : reflectLink4DFun (reflectLink4DFun e) = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [reflectLink4DFun_three, reflectLink4DFun_three]; exact link4D_mk_eq (reflectTimeEdge4D_invol v hμ)
  · rw [reflectLink4DFun_spatial h3, reflectLink4DFun_spatial h3]; exact link4D_mk_eq (reflectSite4D_invol v)

/-- Exact 4D site-plane reflection equivalence on `Link4D` across `t = T`. -/
def reflectLink4D : Link4D (symL Lx Ly Lz T) ≃ Link4D (symL Lx Ly Lz T) := ⟨reflectLink4DFun, reflectLink4DFun, reflectLink4DFun_invol, reflectLink4DFun_invol⟩
@[simp] theorem reflectLink4D_invol (e : Link4D (symL Lx Ly Lz T)) : reflectLink4D (reflectLink4D e) = e := reflectLink4D.left_inv e
private lemma reflectLink4D_three {v : Site4D (symL Lx Ly Lz T)} {ht : (v 3).1 < symL Lx Ly Lz T 3} :
    reflectLink4D ⟨3, ⟨v, ht⟩⟩ = ⟨3, ⟨reflectTimeEdge4D v ht, reflectTimeEdge4D_lt v ht⟩⟩ := reflectLink4DFun_three
private lemma reflectLink4D_spatial {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (symL Lx Ly Lz T)} {hμ : (v μ).1 < symL Lx Ly Lz T μ} :
    reflectLink4D ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨reflectSite4D v, by simpa [h3] using hμ⟩⟩ := reflectLink4DFun_spatial h3

private def reflectPlaq4DFun (p : Plaq4D (symL Lx Ly Lz T)) : Plaq4D (symL Lx Ly Lz T) :=
  if h3 : p.2.1 = 3 then
    ⟨p.1, 3, ⟨reflectTimeEdge4D p.2.2.1 (h3 ▸ p.2.2.2.2.2), h3 ▸ p.2.2.2.1,
      by simpa [fin4_ne_three_of_lt p.2.2.2.1] using p.2.2.2.2.1, reflectTimeEdge4D_lt p.2.2.1 (h3 ▸ p.2.2.2.2.2)⟩⟩
  else ⟨p.1, p.2.1, ⟨reflectSite4D p.2.2.1, p.2.2.2.1, by simpa [fin4_ne_three_of_lt p.2.2.2.1] using p.2.2.2.2.1, by simpa [h3] using p.2.2.2.2.2⟩⟩
private lemma reflectPlaq4DFun_three {μ : Fin 4} {v : Site4D (symL Lx Ly Lz T)} {h : μ < 3 ∧ (v μ).1 < symL Lx Ly Lz T μ ∧ (v 3).1 < symL Lx Ly Lz T 3} :
    reflectPlaq4DFun ⟨μ, 3, ⟨v, h⟩⟩ = ⟨μ, 3, ⟨reflectTimeEdge4D v h.2.2, h.1, by simpa [fin4_ne_three_of_lt h.1] using h.2.1, reflectTimeEdge4D_lt v h.2.2⟩⟩ := by unfold reflectPlaq4DFun; rw [dif_pos rfl]
private lemma reflectPlaq4DFun_spatial {μ ν : Fin 4} (h3 : ν ≠ 3) {v : Site4D (symL Lx Ly Lz T)} {h : μ < ν ∧ (v μ).1 < symL Lx Ly Lz T μ ∧ (v ν).1 < symL Lx Ly Lz T ν} :
    reflectPlaq4DFun ⟨μ, ν, ⟨v, h⟩⟩ = ⟨μ, ν, ⟨reflectSite4D v, h.1, by simpa [fin4_ne_three_of_lt h.1] using h.2.1, by simpa [h3] using h.2.2⟩⟩ := by unfold reflectPlaq4DFun; rw [dif_neg h3]
private lemma reflectPlaq4DFun_invol (p : Plaq4D (symL Lx Ly Lz T)) : reflectPlaq4DFun (reflectPlaq4DFun p) = p := by
  rcases p with ⟨μ, ν, ⟨v, h⟩⟩; by_cases h3 : ν = 3
  · subst h3; rw [reflectPlaq4DFun_three, reflectPlaq4DFun_three]; exact plaq4D_mk_eq (reflectTimeEdge4D_invol v h.2.2)
  · rw [reflectPlaq4DFun_spatial h3, reflectPlaq4DFun_spatial h3]; exact plaq4D_mk_eq (reflectSite4D_invol v)

/-- Exact 4D site-plane reflection equivalence on `Plaq4D` across `t = T`. -/
def reflectPlaq4D : Plaq4D (symL Lx Ly Lz T) ≃ Plaq4D (symL Lx Ly Lz T) := ⟨reflectPlaq4DFun, reflectPlaq4DFun, reflectPlaq4DFun_invol, reflectPlaq4DFun_invol⟩
@[simp] theorem reflectPlaq4D_invol (p : Plaq4D (symL Lx Ly Lz T)) : reflectPlaq4D (reflectPlaq4D p) = p := reflectPlaq4D.left_inv p
private lemma reflectPlaq4D_three {μ : Fin 4} {v : Site4D (symL Lx Ly Lz T)} {h : μ < 3 ∧ (v μ).1 < symL Lx Ly Lz T μ ∧ (v 3).1 < symL Lx Ly Lz T 3} :
    reflectPlaq4D ⟨μ, 3, ⟨v, h⟩⟩ = ⟨μ, 3, ⟨reflectTimeEdge4D v h.2.2, h.1, by simpa [fin4_ne_three_of_lt h.1] using h.2.1, reflectTimeEdge4D_lt v h.2.2⟩⟩ := reflectPlaq4DFun_three
private lemma reflectPlaq4D_spatial {μ ν : Fin 4} (h3 : ν ≠ 3) {v : Site4D (symL Lx Ly Lz T)} {h : μ < ν ∧ (v μ).1 < symL Lx Ly Lz T μ ∧ (v ν).1 < symL Lx Ly Lz T ν} :
    reflectPlaq4D ⟨μ, ν, ⟨v, h⟩⟩ = ⟨μ, ν, ⟨reflectSite4D v, h.1, by simpa [fin4_ne_three_of_lt h.1] using h.2.1, by simpa [h3] using h.2.2⟩⟩ := reflectPlaq4DFun_spatial h3

/-- 4D site-plane reflection `θ` acting on `ℤ₂` link configurations (`(θ U)(e) = U(θ e)`). -/
def reflectConfig4D (U : Z2Config4D (symL Lx Ly Lz T)) : Z2Config4D (symL Lx Ly Lz T) := fun e => U (reflectLink4D e)
@[simp] theorem reflectConfig4D_apply (U : Z2Config4D (symL Lx Ly Lz T)) (e : Link4D (symL Lx Ly Lz T)) : reflectConfig4D U e = U (reflectLink4D e) := rfl
@[simp] theorem reflectConfig4D_invol (U : Z2Config4D (symL Lx Ly Lz T)) : reflectConfig4D (reflectConfig4D U) = U := funext fun e => by simp [reflectConfig4D]
def reflectConfig4DEquiv (Lx Ly Lz T : ℕ) : Z2Config4D (symL Lx Ly Lz T) ≃ Z2Config4D (symL Lx Ly Lz T) := ⟨reflectConfig4D, reflectConfig4D, reflectConfig4D_invol, reflectConfig4D_invol⟩

/-- **Exact 4D Plaquette Equivariance (`plaqZ2_4D_reflectConfig`):** `plaqZ2_4D (θ U) p = plaqZ2_4D U (θ p)`. -/
theorem plaqZ2_4D_reflectConfig (U : Z2Config4D (symL Lx Ly Lz T)) (p : Plaq4D (symL Lx Ly Lz T)) :
    plaqZ2_4D (reflectConfig4D U) p = plaqZ2_4D U (reflectPlaq4D p) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt hlt
  by_cases h3 : ν = 3
  · subst h3; rw [reflectPlaq4D_three, plaqZ2_4D_eq_four_sum (reflectConfig4D U), plaqZ2_4D_eq_four_sum U]
    simp only [reflectConfig4D_apply, reflectLink4D_spatial hμ3, reflectLink4D_three]
    have e1 := congrArg U (link4D_mk_eq (μ := μ) (h₁ := by rw [reflectSite4D_ne v hμ3]; exact hμ) (h₂ := by rw [stepSite_ne_val _ _ hμ3, reflectTimeEdge4D_ne v hν hμ3]; exact hμ) (reflectSite4D_eq_stepSite_reflectTimeEdge4D v hν))
    have e2 := congrArg U (link4D_mk_eq (μ := 3) (h₁ := reflectTimeEdge4D_lt (stepSite v μ hμ) (by rw [stepSite_ne_val v hμ hμ3.symm]; exact hν)) (h₂ := by rw [stepSite_ne_val _ _ hμ3.symm]; exact reflectTimeEdge4D_lt v hν) (reflectTimeEdge4D_stepSite_spatial v hμ3 hμ hν))
    have e3 := congrArg U (link4D_mk_eq (μ := μ) (h₁ := by rw [reflectSite4D_ne _ hμ3, stepSite_ne_val v hν hμ3]; exact hμ) (h₂ := by rw [reflectTimeEdge4D_ne v hν hμ3]; exact hμ) (reflectSite4D_stepSite_time v hν))
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) e3) rfl).trans (by ring)
  · rw [reflectPlaq4D_spatial h3, plaqZ2_4D_eq_four_sum (reflectConfig4D U), plaqZ2_4D_eq_four_sum U]
    simp only [reflectConfig4D_apply, reflectLink4D_spatial hμ3, reflectLink4D_spatial h3]
    have e2 := congrArg U (link4D_mk_eq (μ := ν) (h₁ := by rw [reflectSite4D_ne _ h3, stepSite_ne_val v hμ (ne_of_gt hlt)]; exact hν) (h₂ := by rw [stepSite_ne_val _ _ (ne_of_gt hlt), reflectSite4D_ne v h3]; exact hν) (reflectSite4D_stepSite_spatial v hμ3 hμ))
    have e3 := congrArg U (link4D_mk_eq (μ := μ) (h₁ := by rw [reflectSite4D_ne _ hμ3, stepSite_ne_val v hν (ne_of_lt hlt)]; exact hμ) (h₂ := by rw [stepSite_ne_val _ _ (ne_of_lt hlt), reflectSite4D_ne v hμ3]; exact hμ) (reflectSite4D_stepSite_spatial v h3 hν))
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl e2) e3) rfl

/-- Total 4D plaquette action `∑ p, z2Spin (plaqZ2_4D U p)` (matching `boltzmannWeight4D`). -/
def plaquetteAction4D {L : Fin 4 → ℕ} (U : Z2Config4D L) : ℝ := ∑ p : Plaq4D L, z2Spin (plaqZ2_4D U p)
theorem plaquetteAction4D_reflect (U : Z2Config4D (symL Lx Ly Lz T)) : plaquetteAction4D (reflectConfig4D U) = plaquetteAction4D U := by
  simp only [plaquetteAction4D, plaqZ2_4D_reflectConfig]
  exact Equiv.sum_comp (reflectPlaq4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) (fun p => z2Spin (plaqZ2_4D U p))
/-- **Exact 4D Boltzmann Weight Reflection Invariance (`boltzmannWeight4D_reflect`).** -/
theorem boltzmannWeight4D_reflect (β : ℝ) (U : Z2Config4D (symL Lx Ly Lz T)) : boltzmannWeight4D β (reflectConfig4D U) = boltzmannWeight4D β U := by
  change Real.exp (β * plaquetteAction4D (reflectConfig4D U)) = Real.exp (β * plaquetteAction4D U); rw [plaquetteAction4D_reflect]

/-! ### 2. Three-Way Partition Across `t = T`, Configuration Splitting & 4D Boltzmann Factorization -/

/-- Links ON `t = T`, in the positive half, or in the negative half. -/
def isMidLink4D (e : Link4D (symL Lx Ly Lz T)) : Prop := e.1 ≠ 3 ∧ (e.2.1 3).1 = T
def isPosLink4D (e : Link4D (symL Lx Ly Lz T)) : Prop := (e.1 ≠ 3 ∧ T < (e.2.1 3).1) ∨ (e.1 = 3 ∧ T ≤ (e.2.1 3).1)
def isNegLink4D (e : Link4D (symL Lx Ly Lz T)) : Prop := (e.2.1 3).1 < T
instance instDecidablePredIsMidLink4D : DecidablePred (isMidLink4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) := fun _ => by unfold isMidLink4D; infer_instance
instance instDecidablePredIsPosLink4D : DecidablePred (isPosLink4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) := fun _ => by unfold isPosLink4D; infer_instance
instance instDecidablePredIsNegLink4D : DecidablePred (isNegLink4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) := fun _ => by unfold isNegLink4D; infer_instance

private lemma isMidLink4D_not_pos {e : Link4D (symL Lx Ly Lz T)} (h : isMidLink4D e) : ¬ isPosLink4D e := by rcases h with ⟨h3, ht⟩; rintro (⟨_, hlt⟩ | ⟨heq, _⟩) <;> [omega; exact h3 heq]
private lemma isMidLink4D_not_neg {e : Link4D (symL Lx Ly Lz T)} (h : isMidLink4D e) : ¬ isNegLink4D e := by rcases h with ⟨_, ht⟩; unfold isNegLink4D; omega
private lemma isPosLink4D_not_neg {e : Link4D (symL Lx Ly Lz T)} (h : isPosLink4D e) : ¬ isNegLink4D e := by unfold isNegLink4D; rcases h with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> omega
private lemma isNegLink4D_of_not_mid_not_pos {e : Link4D (symL Lx Ly Lz T)} (hm : ¬ isMidLink4D e) (hp : ¬ isPosLink4D e) : isNegLink4D e := by
  simp only [isMidLink4D, isPosLink4D, isNegLink4D] at hm hp ⊢; by_cases h3 : e.1 = 3 <;> [simp_all; (simp_all; omega)]

/-- Reflection fixes every `t = T` hyperplane link pointwise and swaps positive/negative links. -/
theorem isMidLink4D_reflect_eq {e : Link4D (symL Lx Ly Lz T)} (h : isMidLink4D e) : reflectLink4D e = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; rcases h with ⟨h3, ht⟩; dsimp at h3 ht
  rw [reflectLink4D_spatial h3]; refine link4D_mk_eq (funext fun ρ => ?_)
  by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; simp only [reflectSite4D_three]; omega
  · simp [hρ]
theorem isPosLink4D_reflect_iff (e : Link4D (symL Lx Ly Lz T)) : isPosLink4D (reflectLink4D e) ↔ isNegLink4D e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; have ht : (v 3).1 < 2 * T := hμ; rw [reflectLink4D_three]; dsimp only [isPosLink4D, isNegLink4D]
    rw [reflectTimeEdge4D_three]; simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · rw [reflectLink4D_spatial h3]; dsimp only [isPosLink4D, isNegLink4D]
    rw [reflectSite4D_three]; have := site4D_t_le v; simp only [h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
theorem isNegLink4D_reflect_iff (e : Link4D (symL Lx Ly Lz T)) : isNegLink4D (reflectLink4D e) ↔ isPosLink4D e := by
  have h := isPosLink4D_reflect_iff (reflectLink4D e); rw [reflectLink4D_invol] at h; exact h.symm

abbrev MidLink4D (Lx Ly Lz T : ℕ) := { e : Link4D (symL Lx Ly Lz T) // isMidLink4D e }
abbrev PosLink4D (Lx Ly Lz T : ℕ) := { e : Link4D (symL Lx Ly Lz T) // isPosLink4D e }
abbrev NegLink4D (Lx Ly Lz T : ℕ) := { e : Link4D (symL Lx Ly Lz T) // isNegLink4D e }
/-- Explicit bijection `PosLink4D ≃ NegLink4D` induced by 4D time reflection. -/
def posNegLinkEquiv4D (Lx Ly Lz T : ℕ) : PosLink4D Lx Ly Lz T ≃ NegLink4D Lx Ly Lz T where
  toFun e := ⟨reflectLink4D e.1, (isNegLink4D_reflect_iff e.1).mpr e.2⟩
  invFun e := ⟨reflectLink4D e.1, (isPosLink4D_reflect_iff e.1).mpr e.2⟩
  left_inv e := Subtype.ext (reflectLink4D_invol e.1)
  right_inv e := Subtype.ext (reflectLink4D_invol e.1)

def mergeConfig4D (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) : Z2Config4D (symL Lx Ly Lz T) := fun e =>
  if h0 : isMidLink4D e then u0 ⟨e, h0⟩ else if hp : isPosLink4D e then uPlus ⟨e, hp⟩
  else uMinus ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr (isNegLink4D_of_not_mid_not_pos h0 hp)⟩
def splitConfig4D (U : Z2Config4D (symL Lx Ly Lz T)) : (MidLink4D Lx Ly Lz T → ZMod 2) × (PosLink4D Lx Ly Lz T → ZMod 2) × (PosLink4D Lx Ly Lz T → ZMod 2) :=
  (fun e => U e.1, fun e => U e.1, fun e => U (reflectLink4D e.1))
private lemma mergeConfig4D_mid (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) {e : Link4D (symL Lx Ly Lz T)} (h0 : isMidLink4D e) : mergeConfig4D u0 uPlus uMinus e = u0 ⟨e, h0⟩ := by rw [mergeConfig4D, dif_pos h0]
private lemma mergeConfig4D_pos (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) {e : Link4D (symL Lx Ly Lz T)} (hp : isPosLink4D e) : mergeConfig4D u0 uPlus uMinus e = uPlus ⟨e, hp⟩ := by rw [mergeConfig4D, dif_neg (fun h => isMidLink4D_not_pos h hp), dif_pos hp]
private lemma mergeConfig4D_neg (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) {e : Link4D (symL Lx Ly Lz T)} (hn : isNegLink4D e) : mergeConfig4D u0 uPlus uMinus e = uMinus ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr hn⟩ := by rw [mergeConfig4D, dif_neg (fun h => isMidLink4D_not_neg h hn), dif_neg (fun h => isPosLink4D_not_neg h hn)]

/-- **Bijective 4D Configuration Decomposition Across `t = T` (`configSplitEquiv4D`).** -/
def configSplitEquiv4D (Lx Ly Lz T : ℕ) :
    Z2Config4D (symL Lx Ly Lz T) ≃ (MidLink4D Lx Ly Lz T → ZMod 2) × (PosLink4D Lx Ly Lz T → ZMod 2) × (PosLink4D Lx Ly Lz T → ZMod 2) where
  toFun := splitConfig4D
  invFun t := mergeConfig4D t.1 t.2.1 t.2.2
  left_inv U := by
    funext e; dsimp only; by_cases h0 : isMidLink4D e
    · rw [mergeConfig4D_mid _ _ _ h0]; rfl
    · by_cases hp : isPosLink4D e
      · rw [mergeConfig4D_pos _ _ _ hp]; rfl
      · rw [mergeConfig4D_neg _ _ _ (isNegLink4D_of_not_mid_not_pos h0 hp)]; simp [splitConfig4D]
  right_inv t := by
    rcases t with ⟨u0, uPlus, uMinus⟩
    refine Prod.ext (funext fun e => mergeConfig4D_mid u0 uPlus uMinus e.2)
      (Prod.ext (funext fun e => mergeConfig4D_pos u0 uPlus uMinus e.2) (funext fun e => ?_))
    have hn : isNegLink4D (reflectLink4D e.1) := (isNegLink4D_reflect_iff e.1).mpr e.2
    change mergeConfig4D u0 uPlus uMinus (reflectLink4D e.1) = uMinus e
    rw [mergeConfig4D_neg u0 uPlus uMinus hn]; congr 1; exact Subtype.ext (reflectLink4D_invol e.1)

/-- Under `mergeConfig4D`, 4D time reflection swaps `uPlus` and `uMinus`. -/
theorem reflectConfig4D_mergeConfig4D (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) :
    reflectConfig4D (mergeConfig4D u0 uPlus uMinus) = mergeConfig4D u0 uMinus uPlus := by
  funext e; rw [reflectConfig4D_apply]; by_cases h0 : isMidLink4D e
  · rw [isMidLink4D_reflect_eq h0, mergeConfig4D_mid _ _ _ h0, mergeConfig4D_mid _ _ _ h0]
  · by_cases hp : isPosLink4D e
    · rw [mergeConfig4D_neg _ _ _ ((isNegLink4D_reflect_iff e).mpr hp), mergeConfig4D_pos _ _ _ hp]; congr 1; exact Subtype.ext (reflectLink4D_invol e)
    · have hn := isNegLink4D_of_not_mid_not_pos h0 hp
      rw [mergeConfig4D_pos _ _ _ ((isPosLink4D_reflect_iff e).mpr hn), mergeConfig4D_neg _ _ _ hn]
theorem reflectConfig4D_splitEquiv4D (U : Z2Config4D (symL Lx Ly Lz T)) :
    configSplitEquiv4D Lx Ly Lz T (reflectConfig4D U) =
      ((configSplitEquiv4D Lx Ly Lz T U).1, (configSplitEquiv4D Lx Ly Lz T U).2.2, (configSplitEquiv4D Lx Ly Lz T U).2.1) := by
  have hU : U = mergeConfig4D (splitConfig4D U).1 (splitConfig4D U).2.1 (splitConfig4D U).2.2 := ((configSplitEquiv4D Lx Ly Lz T).left_inv U).symm
  conv_lhs => rw [hU, reflectConfig4D_mergeConfig4D]
  exact (configSplitEquiv4D Lx Ly Lz T).right_inv ((splitConfig4D U).1, (splitConfig4D U).2.2, (splitConfig4D U).2.1)

/-- 4D plaquettes ON `t = T` (spatial), in the positive half, or in the negative half. -/
def isMidPlaq4D (p : Plaq4D (symL Lx Ly Lz T)) : Prop := p.2.1 ≠ 3 ∧ (p.2.2.1 3).1 = T
def isPosPlaq4D (p : Plaq4D (symL Lx Ly Lz T)) : Prop := (p.2.1 ≠ 3 ∧ T < (p.2.2.1 3).1) ∨ (p.2.1 = 3 ∧ T ≤ (p.2.2.1 3).1)
def isNegPlaq4D (p : Plaq4D (symL Lx Ly Lz T)) : Prop := (p.2.2.1 3).1 < T
instance instDecidablePredIsMidPlaq4D : DecidablePred (isMidPlaq4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) := fun _ => by unfold isMidPlaq4D; infer_instance
instance instDecidablePredIsPosPlaq4D : DecidablePred (isPosPlaq4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) := fun _ => by unfold isPosPlaq4D; infer_instance
instance instDecidablePredIsNegPlaq4D : DecidablePred (isNegPlaq4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) := fun _ => by unfold isNegPlaq4D; infer_instance

theorem isMidPlaq4D_reflect_eq {p : Plaq4D (symL Lx Ly Lz T)} (h : isMidPlaq4D p) : reflectPlaq4D p = p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; rcases h with ⟨h3, ht⟩; dsimp at h3 ht
  rw [reflectPlaq4D_spatial h3]; refine plaq4D_mk_eq (funext fun ρ => ?_)
  by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; simp only [reflectSite4D_three]; omega
  · simp [hρ]
theorem isPosPlaq4D_reflect_iff (p : Plaq4D (symL Lx Ly Lz T)) : isPosPlaq4D (reflectPlaq4D p) ↔ isNegPlaq4D p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; by_cases h3 : ν = 3
  · subst h3; have ht : (v 3).1 < 2 * T := hν; rw [reflectPlaq4D_three]; dsimp only [isPosPlaq4D, isNegPlaq4D]
    rw [reflectTimeEdge4D_three]; simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · rw [reflectPlaq4D_spatial h3]; dsimp only [isPosPlaq4D, isNegPlaq4D]
    rw [reflectSite4D_three]; have := site4D_t_le v; simp only [h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
theorem isNegPlaq4D_reflect_iff (p : Plaq4D (symL Lx Ly Lz T)) : isNegPlaq4D (reflectPlaq4D p) ↔ isPosPlaq4D p := by
  have h := isPosPlaq4D_reflect_iff (reflectPlaq4D p); rw [reflectPlaq4D_invol] at h; exact h.symm

private lemma plaq4D_trichotomy_sum (f : Plaq4D (symL Lx Ly Lz T) → ℝ) (p : Plaq4D (symL Lx Ly Lz T)) :
    f p = (if isMidPlaq4D p then f p else 0) + (if isPosPlaq4D p then f p else 0) + (if isNegPlaq4D p then f p else 0) := by
  unfold isMidPlaq4D isPosPlaq4D isNegPlaq4D; by_cases h3 : p.2.1 = 3
  · by_cases ht : (p.2.2.1 3).1 < T
    · simp [h3, ht, show ¬ T ≤ (p.2.2.1 3).1 by omega]
    · simp [h3, ht, show T ≤ (p.2.2.1 3).1 by omega]
  · rcases lt_trichotomy (p.2.2.1 3).1 T with hlt | heq | hgt
    · simp [h3, hlt, show (p.2.2.1 3).1 ≠ T by omega, show ¬ T < (p.2.2.1 3).1 by omega]
    · simp [h3, heq]
    · simp [h3, hgt, show (p.2.2.1 3).1 ≠ T by omega, show ¬ (p.2.2.1 3).1 < T by omega]

private lemma boundary_mid_of_isMidPlaq4D {p : Plaq4D (symL Lx Ly Lz T)} (hp : isMidPlaq4D p) {e : Link4D (symL Lx Ly Lz T)} (he : e ∈ plaq4DEdges p) : isMidLink4D e := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt hlt; rcases hp with ⟨hν3, ht⟩; dsimp at hν3 ht
  simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact ⟨hμ3, ht⟩
  · exact ⟨hν3, by simp [hμ3.symm, ht]⟩
  · exact ⟨hμ3, by simp [Ne.symm hν3, ht]⟩
  · exact ⟨hν3, ht⟩
private lemma boundary_not_neg_of_isPosPlaq4D {p : Plaq4D (symL Lx Ly Lz T)} (hp : isPosPlaq4D p) {e : Link4D (symL Lx Ly Lz T)} (he : e ∈ plaq4DEdges p) : ¬ isNegLink4D e := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt hlt
  simp only [isPosPlaq4D] at hp; have hge : T ≤ (v 3).1 := by rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp only [isNegLink4D]
  · omega
  · simp only [stepSite_ne_val v hμ hμ3.symm]; omega
  · by_cases hν3 : ν = 3
    · subst hν3; simp only [stepSite_self_val]; omega
    · simp only [stepSite_ne_val v hν (Ne.symm hν3)]; omega
  · omega

private lemma plaqZ2_4D_mergeConfig4D_mid (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) {p : Plaq4D (symL Lx Ly Lz T)} (hp : isMidPlaq4D p) :
    plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p = plaqZ2_4D (mergeConfig4D u0 0 0) p :=
  Finset.sum_congr rfl fun e he => by have hm := boundary_mid_of_isMidPlaq4D hp he; rw [mergeConfig4D_mid _ _ _ hm, mergeConfig4D_mid _ _ _ hm]
private lemma plaqZ2_4D_mergeConfig4D_pos (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) {p : Plaq4D (symL Lx Ly Lz T)} (hp : isPosPlaq4D p) :
    plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p = plaqZ2_4D (mergeConfig4D u0 uPlus 0) p :=
  Finset.sum_congr rfl fun e he => by
    have hnn := boundary_not_neg_of_isPosPlaq4D hp he
    by_cases hm : isMidLink4D e
    · rw [mergeConfig4D_mid _ _ _ hm, mergeConfig4D_mid _ _ _ hm]
    · have hpos : isPosLink4D e := by by_contra hnp; exact hnn (isNegLink4D_of_not_mid_not_pos hm hnp)
      rw [mergeConfig4D_pos _ _ _ hpos, mergeConfig4D_pos _ _ _ hpos]

/-- 4D hyperplane (`mid`) and positive-half (`pos`) actions and Boltzmann weights. -/
noncomputable def midAction4D (u0 : MidLink4D Lx Ly Lz T → ZMod 2) : ℝ := ∑ p : Plaq4D (symL Lx Ly Lz T), if isMidPlaq4D p then z2Spin (plaqZ2_4D (mergeConfig4D u0 0 0) p) else 0
noncomputable def posAction4D (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus : PosLink4D Lx Ly Lz T → ZMod 2) : ℝ := ∑ p : Plaq4D (symL Lx Ly Lz T), if isPosPlaq4D p then z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus 0) p) else 0
noncomputable def midWeight4D (β : ℝ) (u0 : MidLink4D Lx Ly Lz T → ZMod 2) : ℝ := Real.exp (β * midAction4D u0)
noncomputable def posWeight4D (β : ℝ) (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus : PosLink4D Lx Ly Lz T → ZMod 2) : ℝ := Real.exp (β * posAction4D u0 uPlus)
theorem midWeight4D_pos (β : ℝ) (u0 : MidLink4D Lx Ly Lz T → ZMod 2) : 0 < midWeight4D β u0 := Real.exp_pos _
theorem posWeight4D_pos (β : ℝ) (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus : PosLink4D Lx Ly Lz T → ZMod 2) : 0 < posWeight4D β u0 uPlus := Real.exp_pos _

/-- Exact 4D 3-way action decomposition `S(u0, uPlus, uMinus) = S_mid(u0) + S_pos(u0, uPlus) + S_pos(u0, uMinus)`. -/
theorem plaquetteAction4D_split (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) :
    plaquetteAction4D (mergeConfig4D u0 uPlus uMinus) = midAction4D u0 + posAction4D u0 uPlus + posAction4D u0 uMinus := by
  unfold plaquetteAction4D
  have hTri : (∑ p : Plaq4D (symL Lx Ly Lz T), z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p)) =
      (∑ p, if isMidPlaq4D p then z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p) else 0) +
      (∑ p, if isPosPlaq4D p then z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p) else 0) +
      (∑ p, if isNegPlaq4D p then z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => plaq4D_trichotomy_sum (fun q => z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) q)) p
  have hMid : (∑ p, if isMidPlaq4D p then z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p) else 0) = midAction4D u0 :=
    Finset.sum_congr rfl fun p _ => by split_ifs with hp <;> [rw [plaqZ2_4D_mergeConfig4D_mid u0 uPlus uMinus hp]; rfl]
  have hPos : (∑ p, if isPosPlaq4D p then z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p) else 0) = posAction4D u0 uPlus :=
    Finset.sum_congr rfl fun p _ => by split_ifs with hp <;> [rw [plaqZ2_4D_mergeConfig4D_pos u0 uPlus uMinus hp]; rfl]
  have hNeg : (∑ p, if isNegPlaq4D p then z2Spin (plaqZ2_4D (mergeConfig4D u0 uPlus uMinus) p) else 0) = posAction4D u0 uMinus := by
    rw [← Equiv.sum_comp (reflectPlaq4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))]
    refine Finset.sum_congr rfl fun p _ => ?_; simp only [isNegPlaq4D_reflect_iff]
    split_ifs with hp <;> [rw [← plaqZ2_4D_reflectConfig, reflectConfig4D_mergeConfig4D, plaqZ2_4D_mergeConfig4D_pos u0 uMinus uPlus hp]; rfl]
  rw [hTri, hMid, hPos, hNeg]

/-- **Exact 4D Boltzmann Weight Factorization Across `t = T` (`boltzmannWeight4D_split_factorization`).** -/
theorem boltzmannWeight4D_split_factorization (β : ℝ) (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) :
    boltzmannWeight4D β (mergeConfig4D u0 uPlus uMinus) = midWeight4D β u0 * posWeight4D β u0 uPlus * posWeight4D β u0 uMinus := by
  change Real.exp (β * plaquetteAction4D (mergeConfig4D u0 uPlus uMinus)) = _; simp only [plaquetteAction4D_split, midWeight4D, posWeight4D, mul_add, Real.exp_add]

/-! ### 3. Genuine 4D Osterwalder–Seiler Reflection Positivity on the 4D `ℤ₂` Path Integral -/

/-- Positive-time support: `F (mergeConfig4D u0 uPlus uMinus)` does not depend on `uMinus`. -/
def SupportedInPosHalf4D (F : Z2Config4D (symL Lx Ly Lz T) → ℝ) : Prop :=
  ∀ u0 uPlus uMinus₁ uMinus₂, F (mergeConfig4D u0 uPlus uMinus₁) = F (mergeConfig4D u0 uPlus uMinus₂)
/-- Normalized 4D Osterwalder–Seiler reflection pairing `⟨(θ F) · G⟩_β` on `symL Lx Ly Lz T`. -/
noncomputable def osExpect4D (β : ℝ) (F G : Z2Config4D (symL Lx Ly Lz T) → ℝ) : ℝ :=
  (∑ U : Z2Config4D (symL Lx Ly Lz T), boltzmannWeight4D β U * F (reflectConfig4D U) * G U) / partitionFn4D (symL Lx Ly Lz T) β
/-- **Exact Symmetry of `osExpect4D`:** `⟨(θ F) G⟩_β = ⟨(θ G) F⟩_β` for all 4D observables `F, G`. -/
theorem osExpect4D_symm (β : ℝ) (F G : Z2Config4D (symL Lx Ly Lz T) → ℝ) : osExpect4D β F G = osExpect4D β G F := by
  unfold osExpect4D; refine congrArg (· / partitionFn4D (symL Lx Ly Lz T) β) ?_
  rw [← Equiv.sum_comp (reflectConfig4DEquiv Lx Ly Lz T)]; refine Finset.sum_congr rfl fun U _ => ?_
  change boltzmannWeight4D β (reflectConfig4D U) * F (reflectConfig4D (reflectConfig4D U)) * G (reflectConfig4D U) = boltzmannWeight4D β U * G (reflectConfig4D U) * F U
  rw [boltzmannWeight4D_reflect, reflectConfig4D_invol]; ring

/-- Exact 4D half-space sum factorization for any pair of positive-time observables `F, G`. -/
theorem z2_4d_os_bilinear_sum_factorization (β : ℝ) {F G : Z2Config4D (symL Lx Ly Lz T) → ℝ}
    (hF : SupportedInPosHalf4D F) (hG : SupportedInPosHalf4D G) :
    (∑ U : Z2Config4D (symL Lx Ly Lz T), boltzmannWeight4D β U * F (reflectConfig4D U) * G U) =
    ∑ u0 : MidLink4D Lx Ly Lz T → ZMod 2, midWeight4D β u0 *
      (∑ uMinus : PosLink4D Lx Ly Lz T → ZMod 2, posWeight4D β u0 uMinus * F (mergeConfig4D u0 uMinus uMinus)) *
      (∑ uPlus : PosLink4D Lx Ly Lz T → ZMod 2, posWeight4D β u0 uPlus * G (mergeConfig4D u0 uPlus uPlus)) := by
  let _ : Fintype (MidLink4D Lx Ly Lz T → ZMod 2) := inferInstance
  let _ : Fintype (PosLink4D Lx Ly Lz T → ZMod 2) := inferInstance
  rw [← Equiv.sum_comp (configSplitEquiv4D Lx Ly Lz T).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u0 _ => ?_; rw [Fintype.sum_prod_type]
  calc (∑ uPlus, ∑ uMinus, boltzmannWeight4D β (mergeConfig4D u0 uPlus uMinus) * F (reflectConfig4D (mergeConfig4D u0 uPlus uMinus)) * G (mergeConfig4D u0 uPlus uMinus))
      = ∑ uPlus, ∑ uMinus, midWeight4D β u0 * (posWeight4D β u0 uMinus * F (mergeConfig4D u0 uMinus uMinus)) * (posWeight4D β u0 uPlus * G (mergeConfig4D u0 uPlus uPlus)) :=
        Finset.sum_congr rfl fun uPlus _ => Finset.sum_congr rfl fun uMinus _ => by rw [boltzmannWeight4D_split_factorization, reflectConfig4D_mergeConfig4D, hF u0 uMinus uPlus uMinus, hG u0 uPlus uMinus uPlus]; ring
    _ = ∑ uPlus, (midWeight4D β u0 * ∑ uMinus, posWeight4D β u0 uMinus * F (mergeConfig4D u0 uMinus uMinus)) * (posWeight4D β u0 uPlus * G (mergeConfig4D u0 uPlus uPlus)) :=
        Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by rw [← Finset.mul_sum]

/-- **4D Osterwalder–Seiler Reflection Positivity Sum Identity (`z2_4d_reflection_positivity_sum`).** -/
theorem z2_4d_reflection_positivity_sum (β : ℝ) {F : Z2Config4D (symL Lx Ly Lz T) → ℝ} (hF : SupportedInPosHalf4D F) :
    (∑ U : Z2Config4D (symL Lx Ly Lz T), boltzmannWeight4D β U * F (reflectConfig4D U) * F U) =
    (∑ u0 : MidLink4D Lx Ly Lz T → ZMod 2, midWeight4D β u0 * (∑ uPlus : PosLink4D Lx Ly Lz T → ZMod 2, posWeight4D β u0 uPlus * F (mergeConfig4D u0 uPlus uPlus)) ^ 2) ∧
    0 ≤ ∑ U : Z2Config4D (symL Lx Ly Lz T), boltzmannWeight4D β U * F (reflectConfig4D U) * F U := by
  have hEq : (∑ U : Z2Config4D (symL Lx Ly Lz T), boltzmannWeight4D β U * F (reflectConfig4D U) * F U) =
      ∑ u0 : MidLink4D Lx Ly Lz T → ZMod 2, midWeight4D β u0 * (∑ uPlus : PosLink4D Lx Ly Lz T → ZMod 2, posWeight4D β u0 uPlus * F (mergeConfig4D u0 uPlus uPlus)) ^ 2 := by
    rw [z2_4d_os_bilinear_sum_factorization β hF hF]; exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨hEq, ?_⟩; rw [hEq]; exact Finset.sum_nonneg fun u0 _ => mul_nonneg (le_of_lt (midWeight4D_pos β u0)) (sq_nonneg _)

/-- **Genuine 4D Osterwalder–Seiler Reflection Positivity (`z2_4d_reflection_positivity`):** `0 ≤ osExpect4D β F F`. -/
theorem z2_4d_reflection_positivity (β : ℝ) {F : Z2Config4D (symL Lx Ly Lz T) → ℝ} (hF : SupportedInPosHalf4D F) : 0 ≤ osExpect4D β F F :=
  div_nonneg (z2_4d_reflection_positivity_sum β hF).2 (le_of_lt (partitionFn4D_pos (symL Lx Ly Lz T) β))

/-! ### 4. Direct Bridge to `MathlibOSInnerProduct`, 4D OS Cauchy–Schwarz & `1×1×1×2` Witness -/

abbrev PosHalfConfig4D (Lx Ly Lz T : ℕ) := (MidLink4D Lx Ly Lz T → ZMod 2) × (PosLink4D Lx Ly Lz T → ZMod 2)
abbrev PosHalfObs4D (Lx Ly Lz T : ℕ) := PosHalfConfig4D Lx Ly Lz T → ℝ
def liftPosHalfObs4D (f : PosHalfObs4D Lx Ly Lz T) (U : Z2Config4D (symL Lx Ly Lz T)) : ℝ := f ((splitConfig4D U).1, (splitConfig4D U).2.1)
def restrictPosHalfObs4D (F : Z2Config4D (symL Lx Ly Lz T) → ℝ) : PosHalfObs4D Lx Ly Lz T := fun p => F (mergeConfig4D p.1 p.2 0)
private lemma liftPosHalfObs4D_mergeConfig4D (f : PosHalfObs4D Lx Ly Lz T) (u0 : MidLink4D Lx Ly Lz T → ZMod 2) (uPlus uMinus : PosLink4D Lx Ly Lz T → ZMod 2) :
    liftPosHalfObs4D f (mergeConfig4D u0 uPlus uMinus) = f (u0, uPlus) := by
  have h : splitConfig4D (mergeConfig4D u0 uPlus uMinus) = (u0, uPlus, uMinus) := (configSplitEquiv4D Lx Ly Lz T).right_inv (u0, uPlus, uMinus)
  simp only [liftPosHalfObs4D, h]
theorem liftPosHalfObs4D_supported (f : PosHalfObs4D Lx Ly Lz T) : SupportedInPosHalf4D (liftPosHalfObs4D f) :=
  fun _ _ _ _ => by rw [liftPosHalfObs4D_mergeConfig4D, liftPosHalfObs4D_mergeConfig4D]
private lemma liftPosHalfObs4D_restrict_eq {F : Z2Config4D (symL Lx Ly Lz T) → ℝ} (hF : SupportedInPosHalf4D F) :
    liftPosHalfObs4D (restrictPosHalfObs4D F) = F := by
  funext U; have hU : U = mergeConfig4D (splitConfig4D U).1 (splitConfig4D U).2.1 (splitConfig4D U).2.2 := ((configSplitEquiv4D Lx Ly Lz T).left_inv U).symm
  conv_rhs => rw [hU]
  exact hF (splitConfig4D U).1 (splitConfig4D U).2.1 0 (splitConfig4D U).2.2

/-- **Genuine 4D `ℤ₂` Lattice `OSBilinearForm` (`z2D4OSBilinearForm`).** -/
noncomputable def z2D4OSBilinearForm (Lx Ly Lz T : ℕ) (β : ℝ) : OSBilinearForm (PosHalfObs4D Lx Ly Lz T) where
  toFun f g := osExpect4D β (liftPosHalfObs4D f) (liftPosHalfObs4D g)
  add_left f₁ f₂ g := by
    unfold osExpect4D; rw [← add_div, ← Finset.sum_add_distrib]
    refine congrArg (· / partitionFn4D (symL Lx Ly Lz T) β) (Finset.sum_congr rfl fun U _ => ?_)
    change boltzmannWeight4D β U * (liftPosHalfObs4D f₁ (reflectConfig4D U) + liftPosHalfObs4D f₂ (reflectConfig4D U)) * liftPosHalfObs4D g U = _; ring
  smul_left c f g := by
    unfold osExpect4D; rw [mul_div_assoc', Finset.mul_sum]
    refine congrArg (· / partitionFn4D (symL Lx Ly Lz T) β) (Finset.sum_congr rfl fun U _ => ?_)
    change boltzmannWeight4D β U * (c * liftPosHalfObs4D f (reflectConfig4D U)) * liftPosHalfObs4D g U = _; ring
  symm f g := osExpect4D_symm β (liftPosHalfObs4D f) (liftPosHalfObs4D g)
  pos_semidef f := z2_4d_reflection_positivity β (liftPosHalfObs4D_supported f)

/-- Mathlib `LinearMap.BilinForm ℝ` and `InnerProductSpace ℝ` `OSPreHilbert` on 4D `ℤ₂` observables. -/
noncomputable abbrev z2D4MathlibBilinForm (Lx Ly Lz T : ℕ) (β : ℝ) : LinearMap.BilinForm ℝ (PosHalfObs4D Lx Ly Lz T) := (z2D4OSBilinearForm Lx Ly Lz T β).toMathlibBilinForm
noncomputable abbrev z2D4OSPreHilbert (Lx Ly Lz T : ℕ) (β : ℝ) := OSPreHilbert (z2D4MathlibBilinForm Lx Ly Lz T β) (z2D4OSBilinearForm Lx Ly Lz T β).toMathlibBilinForm_isSymm (z2D4OSBilinearForm Lx Ly Lz T β).toMathlibBilinForm_pos

/-- **Genuine 4D `ℤ₂` OS Cauchy–Schwarz Inequality (`z2_4d_os_cauchy_schwarz`).** -/
theorem z2_4d_os_cauchy_schwarz (β : ℝ) {F G : Z2Config4D (symL Lx Ly Lz T) → ℝ} (hF : SupportedInPosHalf4D F) (hG : SupportedInPosHalf4D G) :
    (osExpect4D β F G) ^ 2 ≤ osExpect4D β F F * osExpect4D β G G := by
  have hCS := bilinForm_cauchy_schwarz (z2D4MathlibBilinForm Lx Ly Lz T β) (z2D4OSBilinearForm Lx Ly Lz T β).toMathlibBilinForm_isSymm (z2D4OSBilinearForm Lx Ly Lz T β).toMathlibBilinForm_pos (restrictPosHalfObs4D F) (restrictPosHalfObs4D G)
  simpa only [z2D4MathlibBilinForm, OSBilinearForm.toMathlibBilinForm_apply, z2D4OSBilinearForm, liftPosHalfObs4D_restrict_eq hF, liftPosHalfObs4D_restrict_eq hG] using hCS

/-- 4D plaquette spin observable `U ↦ σ(U_p) ∈ {-1, +1}` and its positive-time support. -/
def plaqSpinObs4D (p : Plaq4D (symL Lx Ly Lz T)) (U : Z2Config4D (symL Lx Ly Lz T)) : ℝ := z2Spin (plaqZ2_4D U p)
theorem plaqSpinObs4D_supported_of_pos_or_mid {p : Plaq4D (symL Lx Ly Lz T)} (hp : isMidPlaq4D p ∨ isPosPlaq4D p) :
    SupportedInPosHalf4D (plaqSpinObs4D p) := fun u0 uPlus uMinus₁ uMinus₂ => by
  unfold plaqSpinObs4D; rcases hp with hm | hpos
  · rw [plaqZ2_4D_mergeConfig4D_mid u0 uPlus uMinus₁ hm, plaqZ2_4D_mergeConfig4D_mid u0 uPlus uMinus₂ hm]
  · rw [plaqZ2_4D_mergeConfig4D_pos u0 uPlus uMinus₁ hpos, plaqZ2_4D_mergeConfig4D_pos u0 uPlus uMinus₂ hpos]
theorem osExpect4D_plaqSpinObs4D_eq_reflected_correlator (β : ℝ) (p : Plaq4D (symL Lx Ly Lz T)) :
    osExpect4D β (plaqSpinObs4D p) (plaqSpinObs4D p) =
      (∑ U : Z2Config4D (symL Lx Ly Lz T), boltzmannWeight4D β U * z2Spin (plaqZ2_4D U (reflectPlaq4D p)) * z2Spin (plaqZ2_4D U p)) / partitionFn4D (symL Lx Ly Lz T) β := by
  simp only [osExpect4D, plaqSpinObs4D, plaqZ2_4D_reflectConfig]
/-- **4D Positive-Half Plaquette Correlator Nonnegativity (`z2_4d_plaquette_correlator_nonneg`).** -/
theorem z2_4d_plaquette_correlator_nonneg (β : ℝ) {p : Plaq4D (symL Lx Ly Lz T)} (hp : isMidPlaq4D p ∨ isPosPlaq4D p) :
    0 ≤ osExpect4D β (plaqSpinObs4D p) (plaqSpinObs4D p) := z2_4d_reflection_positivity β (plaqSpinObs4D_supported_of_pos_or_mid hp)
private lemma z2Spin_mul_self4D (a : ZMod 2) : z2Spin a * z2Spin a = 1 := by rcases z2_cases a with rfl | rfl <;> simp [z2Spin_zero, z2Spin_one]
/-- **4D Hyperplane Plaquette Normalization (`z2_4d_mid_plaquette_correlator_eq_one`):** `⟨σ(θ p) σ(p)⟩_β = 1 > 0`. -/
theorem z2_4d_mid_plaquette_correlator_eq_one (β : ℝ) {p : Plaq4D (symL Lx Ly Lz T)} (hp : isMidPlaq4D p) :
    osExpect4D β (plaqSpinObs4D p) (plaqSpinObs4D p) = 1 ∧ 0 < osExpect4D β (plaqSpinObs4D p) (plaqSpinObs4D p) := by
  have hEq : osExpect4D β (plaqSpinObs4D p) (plaqSpinObs4D p) = 1 := by
    rw [osExpect4D_plaqSpinObs4D_eq_reflected_correlator, isMidPlaq4D_reflect_eq hp]
    have hNum : (∑ U : Z2Config4D (symL Lx Ly Lz T), boltzmannWeight4D β U * z2Spin (plaqZ2_4D U p) * z2Spin (plaqZ2_4D U p)) = partitionFn4D (symL Lx Ly Lz T) β :=
      Finset.sum_congr rfl fun U _ => by rw [mul_assoc, z2Spin_mul_self4D, mul_one]
    rw [hNum, div_self (ne_of_gt (partitionFn4D_pos (symL Lx Ly Lz T) β))]
  exact ⟨hEq, by linarith⟩
end Reflection4D

private lemma sum_z2Spin_pair4D_eq_zero_of_open {L : Fin 4 → ℕ} {p₁ p₂ : Plaq4D L} (hne : p₁ ≠ p₂) {e₀ : Link4D L} (hIn : e₀ ∈ plaq4DEdges p₁) (hOut : e₀ ∉ plaq4DEdges p₂) :
    (∑ U : Z2Config4D L, z2Spin (plaqZ2_4D U p₂) * z2Spin (plaqZ2_4D U p₁)) = 0 := by
  let flip : Z2Config4D L → Z2Config4D L := fun U e => U e + if e = e₀ then 1 else 0
  have hInv : Function.Involutive flip := fun U => by funext e; simp only [flip, add_assoc]; split_ifs <;> simp [z2_add_self]
  have hBdry : boundary4D {p₁, p₂} e₀ = 1 := by simp only [boundary4D, Finset.sum_pair hne, if_pos hIn, if_neg hOut, add_zero]
  have hNeg : ∀ U : Z2Config4D L, z2Spin (plaqZ2_4D (flip U) p₂) * z2Spin (plaqZ2_4D (flip U) p₁) = -(z2Spin (plaqZ2_4D U p₂) * z2Spin (plaqZ2_4D U p₁)) := fun U => by
    have hProd : ∀ V : Z2Config4D L, z2Spin (plaqZ2_4D V p₂) * z2Spin (plaqZ2_4D V p₁) = z2Spin (∑ e : Link4D L, boundary4D {p₁, p₂} e * V e) := fun V => by
      rw [← sum_plaqZ2_4D_eq_sum_boundary4D, Finset.sum_pair hne, z2Spin_add, mul_comm]
    rw [hProd (flip U), hProd U]
    have hFl : (∑ e : Link4D L, boundary4D {p₁, p₂} e * flip U e) = (∑ e : Link4D L, boundary4D {p₁, p₂} e * U e) + boundary4D {p₁, p₂} e₀ := by simp_rw [flip, mul_add, Finset.sum_add_distrib]; congr 1; simp [mul_ite]
    rw [hFl, hBdry, z2Spin_add, z2Spin_one]; ring
  have hEq := (Equiv.sum_comp hInv.toPerm (fun U => z2Spin (plaqZ2_4D U p₂) * z2Spin (plaqZ2_4D U p₁))).symm.trans ((Finset.sum_congr rfl fun U _ => hNeg U).trans (Finset.sum_neg_distrib _))
  linarith

/-- **Concrete `1 × 1 × 1 × 2` Non-Vacuity & Nontrivial 4D OS Pre-Hilbert Witness:**
On `symL 1 1 1 1 = ![1, 1, 1, 2]` (`T = 1`, plane `t = 1`), the spatial `XY` mid-plane plaquette
`pMid` satisfies `‖mk β fMid‖ = 1` in `z2D4OSPreHilbert 1 1 1 1 β` for all `β`, `pPos` at `t = 2`
obeys 4D reflection positivity and OS Cauchy–Schwarz, and at `β = 0` `fPos ≠ 0` has `mk 0 fPos = 0`. -/
theorem z2_4d_os_prehilbert_nontrivial_witness (β : ℝ) :
    let pMid : Plaq4D (symL 1 1 1 1) := ⟨0, 1, ⟨rectSite4D 0 0 0 ⟨1, by decide⟩, by decide, by decide, by decide⟩⟩
    let pPos : Plaq4D (symL 1 1 1 1) := ⟨0, 1, ⟨rectSite4D 0 0 0 ⟨2, by decide⟩, by decide, by decide, by decide⟩⟩
    let fMid : PosHalfObs4D 1 1 1 1 := restrictPosHalfObs4D (plaqSpinObs4D pMid)
    let fPos : PosHalfObs4D 1 1 1 1 := restrictPosHalfObs4D (plaqSpinObs4D pPos)
    let mk (b : ℝ) := osPreHilbertMk (z2D4MathlibBilinForm 1 1 1 1 b) (z2D4OSBilinearForm 1 1 1 1 b).toMathlibBilinForm_isSymm (z2D4OSBilinearForm 1 1 1 1 b).toMathlibBilinForm_pos
    ‖mk β fMid‖ = 1 ∧ 0 ≤ osExpect4D β (plaqSpinObs4D pPos) (plaqSpinObs4D pPos) ∧
      (osExpect4D β (plaqSpinObs4D pPos) (plaqSpinObs4D pMid)) ^ 2 ≤ osExpect4D β (plaqSpinObs4D pPos) (plaqSpinObs4D pPos) ∧
      fPos ≠ 0 ∧ mk 0 fPos = 0 ∧ ‖mk 0 fMid‖ = 1 := by
  intro pMid pPos fMid fPos mk
  have hMid : isMidPlaq4D pMid := ⟨by decide, rfl⟩; have hPos : isPosPlaq4D pPos := Or.inl ⟨by decide, by decide⟩
  have hMidSupp := plaqSpinObs4D_supported_of_pos_or_mid (Or.inl hMid); have hPosSupp := plaqSpinObs4D_supported_of_pos_or_mid (Or.inr hPos)
  have hNormMid : ∀ b : ℝ, ‖mk b fMid‖ = 1 := fun b => by
    rw [osPreHilbert_norm_mk]; change Real.sqrt (osExpect4D b (liftPosHalfObs4D fMid) (liftPosHalfObs4D fMid)) = 1
    rw [liftPosHalfObs4D_restrict_eq hMidSupp, (z2_4d_mid_plaquette_correlator_eq_one b hMid).1]; exact Real.sqrt_one
  have hCS := z2_4d_os_cauchy_schwarz β hPosSupp hMidSupp; rw [(z2_4d_mid_plaquette_correlator_eq_one β hMid).1, mul_one] at hCS
  have hfPosNe : fPos ≠ 0 := fun h0 => by
    have hv := congrFun h0 (0, 0)
    have hZero : ∀ e : Link4D (symL 1 1 1 1), mergeConfig4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 1) 0 0 0 e = 0 := fun e => by
      by_cases hm : isMidLink4D e
      · rw [mergeConfig4D_mid _ _ _ hm]; rfl
      · by_cases hp : isPosLink4D e
        · rw [mergeConfig4D_pos _ _ _ hp]; rfl
        · rw [mergeConfig4D_neg _ _ _ (isNegLink4D_of_not_mid_not_pos hm hp)]; rfl
    have hVal : fPos (0, 0) = 1 := by change z2Spin (plaqZ2_4D (mergeConfig4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 1) 0 0 0) pPos) = 1; simp [plaqZ2_4D, hZero, z2Spin_zero]
    rw [hVal] at hv; exact one_ne_zero hv
  have hPosZeroBeta : osExpect4D 0 (plaqSpinObs4D pPos) (plaqSpinObs4D pPos) = 0 := by
    rw [osExpect4D_plaqSpinObs4D_eq_reflected_correlator]
    have hRefl : reflectPlaq4D pPos = ⟨0, 1, ⟨reflectSite4D (rectSite4D (L := symL 1 1 1 1) 0 0 0 ⟨2, by decide⟩), by decide, by decide, by decide⟩⟩ := reflectPlaq4D_spatial (by decide : (1 : Fin 4) ≠ 3)
    have hNe : pPos ≠ reflectPlaq4D pPos := fun hEq => by have ht := congrArg (fun p : Plaq4D (symL 1 1 1 1) => (p.2.2.1 3).1) (hEq.trans hRefl); simp only [pPos, reflectSite4D_three] at ht; norm_num [rectSite4D] at ht
    let e₀ : Link4D (symL 1 1 1 1) := ⟨0, ⟨rectSite4D 0 0 0 ⟨2, by decide⟩, by decide⟩⟩
    have hOut : e₀ ∉ plaq4DEdges (reflectPlaq4D pPos) := fun hMem => by
      rw [hRefl] at hMem; simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at hMem
      rcases hMem with h | h | h | h <;> (have ht := congrArg (fun e : Link4D (symL 1 1 1 1) => (e.2.1 3).1) h; simp only [e₀, stepSite_ne_val _ _ (by decide : (3 : Fin 4) ≠ 0), stepSite_ne_val _ _ (by decide : (3 : Fin 4) ≠ 1), reflectSite4D_three] at ht; norm_num [rectSite4D] at ht)
    have hNum : (∑ U : Z2Config4D (symL 1 1 1 1), boltzmannWeight4D 0 U * z2Spin (plaqZ2_4D U (reflectPlaq4D pPos)) * z2Spin (plaqZ2_4D U pPos)) = 0 := by simpa [boltzmannWeight4D] using sum_z2Spin_pair4D_eq_zero_of_open hNe (Finset.mem_insert_self _ _) hOut
    rw [hNum, zero_div]
  have hMkPosZero : mk 0 fPos = 0 := by rw [osPreHilbertMk_eq_zero_iff]; change osExpect4D 0 (liftPosHalfObs4D fPos) (liftPosHalfObs4D fPos) = 0; rw [liftPosHalfObs4D_restrict_eq hPosSupp, hPosZeroBeta]
  exact ⟨hNormMid β, z2_4d_plaquette_correlator_nonneg β (Or.inr hPos), hCS, hfPosNe, hMkPosZero, hNormMid 0⟩

end EverythingIsALie.LatticeGauge.Z2D4
