/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.FiniteLatticeGaugeMeasure

/-!
# 4D `ℤ₂` Wegner Lattice Gauge Theory: Minimal-Surface Theorem & Uniform Peierls Area Law

Works in **4D Euclidean spacetime** (`Fin 4` uniform indexing over all
`C(4,2) = 6` plaquette planes and `C(4,3) = 4` coupled 3-cube Bianchi identities) on arbitrary
finite open-boundary hypercubic lattices `L : Fin 4 → ℕ`.

## Scope
Proves **uniform-in-4D-volume high-temperature Peierls exponential area-law confinement for 4D
Euclidean Abelian `ℤ₂` Wegner lattice gauge theory (Wegner 1971)**: local 4D gauge invariance,
3-cube Bianchi non-decoupling (`cube3Bianchi4D_identity`, `plaqMap4D_not_surjective`), exact
spanning-surface ratio (`wilsonRectExpectation4D_eq_ratio`), 4D hypercolumn minimal-surface lower
bound `R * T ≤ S.card`, universal lower bound `(tanh β)^(R*T) ≤ ⟨W⟩ ≤ 1`, bulk cancellation,
uniform 4D incidence `≤ 6` and degree `≤ 20`, Klarner–Peierls cluster counting, and the
uniform-in-`L` exponential area-law sandwich (`wilsonRectExpectation4D_sandwich_4d_area_law`).
**Scope boundary:** This is not a proof of the 4D non-Abelian continuum Yang–Mills mass gap.
-/

namespace EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge
open scoped BigOperators

/-! ### 1. 4D Finite Hypercubic `ℤ₂` Lattice, Gauge Invariance & 3-Cube Bianchi Identity -/
abbrev Site4D (L : Fin 4 → ℕ) := ∀ μ : Fin 4, Fin (L μ + 1)
abbrev Link4D (L : Fin 4 → ℕ) := Σ μ : Fin 4, {v : Site4D L // (v μ).1 < L μ}
abbrev Plaq4D (L : Fin 4 → ℕ) := Σ (μ ν : Fin 4), {v : Site4D L // μ < ν ∧ (v μ).1 < L μ ∧ (v ν).1 < L ν}
abbrev Z2Config4D (L : Fin 4 → ℕ) := Link4D L → ZMod 2
abbrev Z2GaugeTransform4D (L : Fin 4 → ℕ) := Site4D L → ZMod 2

section Lattice4D
variable {L : Fin 4 → ℕ}
def stepSite (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) : Site4D L := Function.update v μ ⟨(v μ).1 + 1, Nat.succ_lt_succ h⟩
private def unstepSite (v : Site4D L) (μ : Fin 4) (h : 0 < (v μ).1) : Site4D L := Function.update v μ ⟨(v μ).1 - 1, by have := (v μ).2; omega⟩
private lemma stepSite_ne_self (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) : stepSite v μ h ≠ v := fun hEq => by have hv := congrArg (fun s : Site4D L => (s μ).1) hEq; simp [stepSite] at hv
private lemma stepSite_comm (v : Site4D L) {μ ν : Fin 4} (hne : μ ≠ ν) (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν) :
    stepSite (stepSite v μ hμ) ν (by simpa [stepSite, hne.symm] using hν) = stepSite (stepSite v ν hν) μ (by simpa [stepSite, hne] using hμ) := by
  funext ρ; by_cases h1 : ρ = ν
  · subst h1; apply Fin.ext; simp [stepSite, hne.symm]
  · by_cases h2 : ρ = μ
    · subst h2; apply Fin.ext; simp [stepSite, hne]
    · simp [stepSite, h1, h2]
private lemma unstepSite_stepSite (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) (hpos : 0 < (stepSite v μ h μ).1) : unstepSite (stepSite v μ h) μ hpos = v := by
  funext ρ; by_cases hρ : ρ = μ
  · subst hρ; apply Fin.ext; simp [unstepSite, stepSite]
  · simp [unstepSite, stepSite, hρ]
private lemma link4D_eq {μ : Fin 4} {v₁ v₂ : Site4D L} {h₁ : (v₁ μ).1 < L μ} {h₂ : (v₂ μ).1 < L μ} (h : v₁ = v₂) : (⟨μ, ⟨v₁, h₁⟩⟩ : Link4D L) = ⟨μ, ⟨v₂, h₂⟩⟩ := by subst h; rfl
private lemma plaq4D_eq {μ ν : Fin 4} {v₁ v₂ : Site4D L} {h₁ : μ < ν ∧ (v₁ μ).1 < L μ ∧ (v₁ ν).1 < L ν} {h₂ : μ < ν ∧ (v₂ μ).1 < L μ ∧ (v₂ ν).1 < L ν} (h : v₁ = v₂) :
    (⟨μ, ν, ⟨v₁, h₁⟩⟩ : Plaq4D L) = ⟨μ, ν, ⟨v₂, h₂⟩⟩ := by subst h; rfl

/-- The 4 boundary links of an elementary 4D plaquette across all `C(4,2) = 6` planes. -/
def plaq4DEdges : Plaq4D L → Finset (Link4D L)
  | ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ =>
    {⟨μ, ⟨v, hμ⟩⟩, ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩,
     ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩, ⟨ν, ⟨v, hν⟩⟩}
def plaqZ2_4D (U : Z2Config4D L) (p : Plaq4D L) : ZMod 2 := ∑ e ∈ plaq4DEdges p, U e
lemma plaqZ2_4D_eq_four_sum (U : Z2Config4D L) (p : Plaq4D L) :
    plaqZ2_4D U p = U ⟨p.1, ⟨p.2.2.1, p.2.2.2.2.1⟩⟩ + U ⟨p.2.1, ⟨stepSite p.2.2.1 p.1 p.2.2.2.2.1, by simpa [stepSite, ne_of_gt p.2.2.2.1] using p.2.2.2.2.2⟩⟩ +
      U ⟨p.1, ⟨stepSite p.2.2.1 p.2.1 p.2.2.2.2.2, by simpa [stepSite, ne_of_lt p.2.2.2.1] using p.2.2.2.2.1⟩⟩ + U ⟨p.2.1, ⟨p.2.2.1, p.2.2.2.2.2⟩⟩ := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hne : μ ≠ ν := ne_of_lt hlt
  have hD : ∀ {α β : Fin 4} {u w : Site4D L} {hα hβ}, α ≠ β → (⟨α, ⟨u, hα⟩⟩ : Link4D L) ≠ ⟨β, ⟨w, hβ⟩⟩ := fun h hEq => h (congrArg Sigma.fst hEq)
  have h13 : (⟨μ, ⟨v, hμ⟩⟩ : Link4D L) ≠ ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, hne] using hμ⟩⟩ := fun h => (stepSite_ne_self v ν hν).symm (by simpa using congrArg (fun e : Link4D L => e.2.1) h)
  have h24 : (⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, hne.symm] using hν⟩⟩ : Link4D L) ≠ ⟨ν, ⟨v, hν⟩⟩ := fun h => stepSite_ne_self v μ hμ (by simpa using congrArg (fun e : Link4D L => e.2.1) h)
  simp only [plaqZ2_4D, plaq4DEdges, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, hD hne, hD hne.symm, h13, h24, or_self, not_false_eq_true]; ring

def z2GaugeAct4D (g : Z2GaugeTransform4D L) (U : Z2Config4D L) : Z2Config4D L := fun ⟨μ, ⟨v, hμ⟩⟩ => g v + U ⟨μ, ⟨v, hμ⟩⟩ + g (stepSite v μ hμ)
/-- Exact local 4D `ℤ₂` gauge invariance across all `C(4,2) = 6` plaquette planes. -/
theorem plaqZ2_4D_gauge_invariant (g : Z2GaugeTransform4D L) (U : Z2Config4D L) (p : Plaq4D L) : plaqZ2_4D (z2GaugeAct4D g U) p = plaqZ2_4D U p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; rw [plaqZ2_4D_eq_four_sum, plaqZ2_4D_eq_four_sum]; simp only [z2GaugeAct4D]
  rw [congrArg g (stepSite_comm v (ne_of_lt hlt) hμ hν)]; ring_nf; simp [show (2 : ZMod 2) = 0 from rfl]

private lemma z2_bianchi12 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ d₁ d₂ d₃ d₄ : ZMod 2) :
    (a₁ + b₂ + a₂ + b₁) + (a₃ + b₄ + a₄ + b₃) + (a₁ + d₂ + a₃ + d₁) + (a₂ + d₄ + a₄ + d₃) + (b₁ + d₃ + b₃ + d₁) + (b₂ + d₄ + b₄ + d₂) = 0 := by
  calc _ = (a₁ + a₁) + (a₂ + a₂) + (a₃ + a₃) + (a₄ + a₄) + (b₁ + b₁) + (b₂ + b₂) + (b₃ + b₃) + (b₄ + b₄) + (d₁ + d₁) + (d₂ + d₂) + (d₃ + d₃) + (d₄ + d₄) := by ring
    _ = 0 := by simp [z2_add_self]

/-- **4D Elementary 3-Cube Bianchi Identity:** Every 3-cube `(μ < ν < ρ)` has vanishing mod-2 face sum. -/
theorem cube3Bianchi4D_identity (U : Z2Config4D L) {μ ν ρ : Fin 4} (hμν : μ < ν) (hνρ : ν < ρ)
    (v : Site4D L) (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν) (hρ : (v ρ).1 < L ρ) :
    plaqZ2_4D U ⟨μ, ν, ⟨v, hμν, hμ, hν⟩⟩ + plaqZ2_4D U ⟨μ, ν, ⟨stepSite v ρ hρ, hμν, by simpa [stepSite, ne_of_lt (lt_trans hμν hνρ)] using hμ, by simpa [stepSite, ne_of_lt hνρ] using hν⟩⟩ +
    plaqZ2_4D U ⟨μ, ρ, ⟨v, lt_trans hμν hνρ, hμ, hρ⟩⟩ + plaqZ2_4D U ⟨μ, ρ, ⟨stepSite v ν hν, lt_trans hμν hνρ, by simpa [stepSite, ne_of_lt hμν] using hμ, by simpa [stepSite, ne_of_gt hνρ] using hρ⟩⟩ +
    plaqZ2_4D U ⟨ν, ρ, ⟨v, hνρ, hν, hρ⟩⟩ + plaqZ2_4D U ⟨ν, ρ, ⟨stepSite v μ hμ, hνρ, by simpa [stepSite, ne_of_gt hμν] using hν, by simpa [stepSite, ne_of_gt (lt_trans hμν hνρ)] using hρ⟩⟩ = 0 := by
  have hμρ : μ < ρ := lt_trans hμν hνρ
  have c1 := congrArg U (link4D_eq (μ := ρ) (h₁ := by simpa [stepSite, ne_of_gt hμρ, ne_of_gt hνρ] using hρ) (h₂ := by simpa [stepSite, ne_of_gt hμρ, ne_of_gt hνρ] using hρ) (stepSite_comm v (ne_of_lt hμν) hμ hν))
  have c2 := congrArg U (link4D_eq (μ := ν) (h₁ := by simpa [stepSite, ne_of_gt hμν, ne_of_lt hνρ] using hν) (h₂ := by simpa [stepSite, ne_of_gt hμν, ne_of_lt hνρ] using hν) (stepSite_comm v (ne_of_lt hμρ) hμ hρ))
  have c3 := congrArg U (link4D_eq (μ := μ) (h₁ := by simpa [stepSite, ne_of_lt hμν, ne_of_lt hμρ] using hμ) (h₂ := by simpa [stepSite, ne_of_lt hμν, ne_of_lt hμρ] using hμ) (stepSite_comm v (ne_of_lt hνρ) hν hρ))
  have h1 := plaqZ2_4D_eq_four_sum U ⟨μ, ν, ⟨v, hμν, hμ, hν⟩⟩
  have h2 := plaqZ2_4D_eq_four_sum U ⟨μ, ν, ⟨stepSite v ρ hρ, hμν, by simpa [stepSite, ne_of_lt hμρ] using hμ, by simpa [stepSite, ne_of_lt hνρ] using hν⟩⟩
  have h3 := plaqZ2_4D_eq_four_sum U ⟨μ, ρ, ⟨v, hμρ, hμ, hρ⟩⟩
  have h4 := (plaqZ2_4D_eq_four_sum U ⟨μ, ρ, ⟨stepSite v ν hν, hμρ, by simpa [stepSite, ne_of_lt hμν] using hμ, by simpa [stepSite, ne_of_gt hνρ] using hρ⟩⟩).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl c3) rfl)
  have h5 := plaqZ2_4D_eq_four_sum U ⟨ν, ρ, ⟨v, hνρ, hν, hρ⟩⟩
  have h6 := (plaqZ2_4D_eq_four_sum U ⟨ν, ρ, ⟨stepSite v μ hμ, hνρ, by simpa [stepSite, ne_of_gt hμν] using hν, by simpa [stepSite, ne_of_gt hμρ] using hρ⟩⟩).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl c1) c2) rfl)
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) h3) h4) h5) h6).trans (z2_bianchi12 _ _ _ _ _ _ _ _ _ _ _ _)

/-- **4D Non-Decoupling Obstruction:** Whenever `0 < L 0, L 1, L 2`, `U ↦ plaqZ2_4D U` is NOT surjective. -/
theorem plaqMap4D_not_surjective (h0 : 0 < L 0) (h1 : 0 < L 1) (h2 : 0 < L 2) : ¬ Function.Surjective (plaqZ2_4D (L := L)) := by
  intro hSurj; let v0 : Site4D L := fun _ => 0; let p0 : Plaq4D L := ⟨0, 1, ⟨v0, by decide, h0, h1⟩⟩
  rcases hSurj (fun p => if p = p0 then 1 else 0) with ⟨U, hU⟩
  have hB := cube3Bianchi4D_identity U (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) v0 h0 h1 h2
  have hne2 : (⟨0, 1, ⟨stepSite v0 2 h2, by decide, by simpa [stepSite, v0] using h0, by simpa [stepSite, v0] using h1⟩⟩ : Plaq4D L) ≠ p0 :=
    fun h => stepSite_ne_self v0 2 h2 (by simpa [p0] using congrArg (fun p : Plaq4D L => p.2.2.1) h)
  have hne3 : ∀ {v h}, (⟨0, 2, ⟨v, h⟩⟩ : Plaq4D L) ≠ p0 := fun h => by have := congrArg (fun p : Plaq4D L => p.2.1) h; simp [p0] at this
  have hne4 : ∀ {v h}, (⟨1, 2, ⟨v, h⟩⟩ : Plaq4D L) ≠ p0 := fun h => by have := congrArg Sigma.fst h; simp [p0] at this
  have hf := congrFun hU; rw [hf, hf, hf, hf, hf, hf] at hB; simp [show (⟨0, 1, ⟨v0, by decide, h0, h1⟩⟩ : Plaq4D L) = p0 from rfl, hne2, hne3, hne4] at hB

/-! ### 2. 4D Boundary, Discrete Stokes, Boltzmann Measure & Spanning-Surface Ratio -/
def boundary4D (S : Finset (Plaq4D L)) (e : Link4D L) : ZMod 2 := ∑ p ∈ S, if e ∈ plaq4DEdges p then (1 : ZMod 2) else 0
def boundaryLinks4D (S : Finset (Plaq4D L)) : Finset (Link4D L) := Finset.univ.filter (fun e => boundary4D S e = 1)
def closedSurfaces4D (L : Fin 4 → ℕ) : Finset (Finset (Plaq4D L)) := Finset.univ.filter (fun S => ∀ e : Link4D L, boundary4D S e = 0)
def spanningSurfaces4D (rect : Finset (Plaq4D L)) : Finset (Finset (Plaq4D L)) := Finset.univ.filter (fun S => ∀ e : Link4D L, boundary4D S e = boundary4D rect e)
/-- Discrete 4D Stokes pairing: summing plaquette curvatures over `S` pairs `U` with `∂S`. -/
theorem sum_plaqZ2_4D_eq_sum_boundary4D (S : Finset (Plaq4D L)) (U : Z2Config4D L) : (∑ p ∈ S, plaqZ2_4D U p) = ∑ e : Link4D L, boundary4D S e * U e := by
  calc ∑ p ∈ S, plaqZ2_4D U p = ∑ p ∈ S, ∑ e : Link4D L, (if e ∈ plaq4DEdges p then (1 : ZMod 2) else 0) * U e := Finset.sum_congr rfl fun p _ => by simp only [plaqZ2_4D, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ e : Link4D L, ∑ p ∈ S, (if e ∈ plaq4DEdges p then (1 : ZMod 2) else 0) * U e := Finset.sum_comm
    _ = ∑ e : Link4D L, boundary4D S e * U e := Finset.sum_congr rfl fun e _ => by rw [boundary4D, Finset.sum_mul]
theorem boundary4D_symmDiff (A B : Finset (Plaq4D L)) (e : Link4D L) : boundary4D (symmDiff A B) e = boundary4D A e + boundary4D B e := by
  have hR : ∀ S : Finset (Plaq4D L), boundary4D S e = ∑ p : Plaq4D L, if p ∈ S then (if e ∈ plaq4DEdges p then (1 : ZMod 2) else 0) else 0 := fun S => by rw [boundary4D, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hR (symmDiff A B), hR A, hR B, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, z2_add_self]
lemma boundary4D_disjoint_union {A B : Finset (Plaq4D L)} (hDisj : Disjoint A B) (e : Link4D L) : boundary4D (A ∪ B) e = boundary4D A e + boundary4D B e := by rw [boundary4D, boundary4D, boundary4D, Finset.sum_union hDisj]

private def flipLink4D (e₀ : Link4D L) (U : Z2Config4D L) : Z2Config4D L := fun e => U e + if e = e₀ then 1 else 0
private lemma sum_z2Spin_plaqSubset4D_eq_zero (S : Finset (Plaq4D L)) (hOpen : ∃ e₀ : Link4D L, boundary4D S e₀ ≠ 0) : (∑ U : Z2Config4D L, ∏ p ∈ S, z2Spin (plaqZ2_4D U p)) = 0 := by
  rcases hOpen with ⟨e₀, he₀⟩; have hOne : boundary4D S e₀ = 1 := (z2_cases _).resolve_left he₀
  have hInv : Function.Involutive (flipLink4D e₀ : Z2Config4D L → Z2Config4D L) := fun U => by funext e; simp only [flipLink4D, add_assoc]; split_ifs <;> simp [z2_add_self]
  have hNeg : ∀ U : Z2Config4D L, (∏ p ∈ S, z2Spin (plaqZ2_4D (flipLink4D e₀ U) p)) = -(∏ p ∈ S, z2Spin (plaqZ2_4D U p)) := fun U => by
    rw [← z2Spin_sum, ← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D, sum_plaqZ2_4D_eq_sum_boundary4D]
    have hFl : (∑ e : Link4D L, boundary4D S e * flipLink4D e₀ U e) = (∑ e : Link4D L, boundary4D S e * U e) + boundary4D S e₀ := by simp_rw [flipLink4D, mul_add, Finset.sum_add_distrib]; congr 1; simp [mul_ite]
    rw [hFl, hOne, z2Spin_add, z2Spin_one]; ring
  linarith [(Fintype.sum_equiv hInv.toPerm (fun U => ∏ p ∈ S, z2Spin (plaqZ2_4D (flipLink4D e₀ U) p)) (fun U => ∏ p ∈ S, z2Spin (plaqZ2_4D U p)) (fun _ => rfl)).symm.trans ((Finset.sum_congr rfl fun U _ => hNeg U).trans (Finset.sum_neg_distrib _))]
private lemma z2_4d_surface_selection (A : Finset (Plaq4D L)) (w : Finset (Plaq4D L) → ℝ) :
    (∑ S : Finset (Plaq4D L), w S * ∑ U : Z2Config4D L, ∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p)) = (Fintype.card (Z2Config4D L) : ℝ) * ∑ S ∈ spanningSurfaces4D A, w S := by
  rw [Finset.mul_sum, spanningSurfaces4D, Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hSpan : ∀ e : Link4D L, boundary4D S e = boundary4D A e
  · have hOne : ∀ U : Z2Config4D L, (∏ p ∈ symmDiff A S, z2Spin (plaqZ2_4D U p)) = 1 := fun U => by rw [← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D]; simp [boundary4D_symmDiff, hSpan, z2_add_self, z2Spin_zero]
    rw [if_pos hSpan]; simp [hOne, mul_comm]
  · have hOp : ∃ e : Link4D L, boundary4D (symmDiff A S) e ≠ 0 := by
      rcases not_forall.mp hSpan with ⟨e, he⟩; refine ⟨e, fun h0 => he ?_⟩; rw [boundary4D_symmDiff] at h0
      calc boundary4D S e = boundary4D A e + (boundary4D A e + boundary4D S e) := by rw [← add_assoc, z2_add_self, zero_add]
        _ = boundary4D A e := by rw [h0, add_zero]
    rw [if_neg hSpan, sum_z2Spin_plaqSubset4D_eq_zero _ hOp, mul_zero]

noncomputable def boltzmannWeight4D (β : ℝ) (U : Z2Config4D L) : ℝ := Real.exp (β * ∑ p : Plaq4D L, z2Spin (plaqZ2_4D U p))
noncomputable def partitionFn4D (L : Fin 4 → ℕ) (β : ℝ) : ℝ := ∑ U : Z2Config4D L, boltzmannWeight4D β U
private lemma boltzmannWeight4D_expand (β : ℝ) (U : Z2Config4D L) : boltzmannWeight4D β U = (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S : Finset (Plaq4D L), (Real.tanh β) ^ S.card * ∏ p ∈ S, z2Spin (plaqZ2_4D U p) := by
  have hE : ∀ a : ZMod 2, Real.exp (β * z2Spin a) = Real.cosh β * (1 + Real.tanh β * z2Spin a) := fun a => by rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]; have hC := ne_of_gt (Real.cosh_pos β); field_simp [hC]
  rw [boltzmannWeight4D, Finset.mul_sum, Real.exp_sum]; simp_rw [hE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; congr 1
  simp_rw [show ∀ p : Plaq4D L, 1 + Real.tanh β * z2Spin (plaqZ2_4D U p) = Real.tanh β * z2Spin (plaqZ2_4D U p) + 1 from fun _ => add_comm _ _]
  rw [Finset.prod_add, show (Finset.univ : Finset (Plaq4D L)).powerset = Finset.univ by ext S; simp]; exact Finset.sum_congr rfl fun S _ => by simp [Finset.prod_mul_distrib, Finset.prod_const]
theorem partitionFn4D_character_expansion (L : Fin 4 → ℕ) (β : ℝ) : partitionFn4D L β = (Fintype.card (Z2Config4D L) : ℝ) * (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S ∈ closedSurfaces4D L, (Real.tanh β) ^ S.card := by
  have hCEq : closedSurfaces4D L = spanningSurfaces4D ∅ := by ext S; simp [closedSurfaces4D, spanningSurfaces4D, boundary4D]
  rw [partitionFn4D, hCEq]; simp_rw [boltzmannWeight4D_expand]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hS := z2_4d_surface_selection (L := L) ∅ (fun S => (Real.tanh β) ^ S.card)
  simp only [show ∀ S : Finset (Plaq4D L), symmDiff ∅ S = S from fun S => by ext x; simp [Finset.mem_symmDiff]] at hS; rw [hS]; ring
theorem partitionFn4D_pos (L : Fin 4 → ℕ) (β : ℝ) : 0 < partitionFn4D L β := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 0, Finset.mem_univ _⟩
theorem closedSurfaces4D_sum_pos (L : Fin 4 → ℕ) (β : ℝ) : 0 < ∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card := by
  have hZ := partitionFn4D_pos L β; rw [partitionFn4D_character_expansion] at hZ
  exact pos_of_mul_pos_right hZ (le_of_lt (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)) (pow_pos (Real.cosh_pos β) _)))

def rectSite4D (x : Fin (L 0 + 1)) (y : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : Site4D L | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z₀ | ⟨3, _⟩ => t₀
private lemma rectSite4D_0 (x : Fin (L 0 + 1)) (y : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : rectSite4D x y z₀ t₀ 0 = x := rfl
private lemma rectSite4D_1 (x : Fin (L 0 + 1)) (y : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : rectSite4D x y z₀ t₀ 1 = y := rfl
def rectPlaqEmb4D (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : Fin R × Fin T ↪ Plaq4D L :=
  ⟨fun xy => ⟨0, 1, ⟨rectSite4D (Fin.castLE hR xy.1).castSucc (Fin.castLE hT xy.2).castSucc z₀ t₀, by decide, (Fin.castLE hR xy.1).2, (Fin.castLE hT xy.2).2⟩⟩,
   fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by have hv := congrArg (fun p : Plaq4D L => p.2.2.1) h; exact Prod.ext (Fin.ext (by simpa [rectSite4D_0] using congrArg (fun s : Site4D L => (s 0).1) hv)) (Fin.ext (by simpa [rectSite4D_1] using congrArg (fun s : Site4D L => (s 1).1) hv))⟩
def rectPlaq4D (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : Finset (Plaq4D L) := (Finset.univ : Finset (Fin R × Fin T)).map (rectPlaqEmb4D R T hR hT z₀ t₀)
theorem card_rectPlaq4D (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : (rectPlaq4D R T hR hT z₀ t₀).card = R * T := by simp [rectPlaq4D]
def wilsonRect4D (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (U : Z2Config4D L) : ℝ := ∏ p ∈ rectPlaq4D R T hR hT z₀ t₀, z2Spin (plaqZ2_4D U p)
theorem wilsonRect4D_eq_boundary_prod (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (U : Z2Config4D L) :
    wilsonRect4D R T hR hT z₀ t₀ U = ∏ e ∈ boundaryLinks4D (rectPlaq4D R T hR hT z₀ t₀), z2Spin (U e) := by
  rw [wilsonRect4D, ← z2Spin_sum, sum_plaqZ2_4D_eq_sum_boundary4D, ← z2Spin_sum]; congr 1; rw [boundaryLinks4D, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by rcases z2_cases (boundary4D (rectPlaq4D R T hR hT z₀ t₀) e) with h | h <;> simp [h]
theorem wilsonRect4D_gauge_invariant (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (g : Z2GaugeTransform4D L) (U : Z2Config4D L) :
    wilsonRect4D R T hR hT z₀ t₀ (z2GaugeAct4D g U) = wilsonRect4D R T hR hT z₀ t₀ U := by simp only [wilsonRect4D, plaqZ2_4D_gauge_invariant]
noncomputable def wilsonRectExpectation4D (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (β : ℝ) : ℝ :=
  (∑ U : Z2Config4D L, wilsonRect4D R T hR hT z₀ t₀ U * boltzmannWeight4D β U) / partitionFn4D L β

/-- **Exact 4D Spanning-Surface Character Ratio:** `⟨W(R × T)⟩ = (∑_{S ∈ spanning} tanh^|S|) / (∑_{C ∈ closed} tanh^|C|)`. -/
theorem wilsonRectExpectation4D_eq_ratio (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (β : ℝ) :
    wilsonRectExpectation4D L R T hR hT z₀ t₀ β = (∑ S ∈ spanningSurfaces4D (rectPlaq4D R T hR hT z₀ t₀), (Real.tanh β) ^ S.card) / (∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ C.card) := by
  set rect := rectPlaq4D R T hR hT z₀ t₀
  have hMul : ∀ (f : Plaq4D L → ZMod 2) (A B : Finset (Plaq4D L)), (∏ p ∈ A, z2Spin (f p)) * (∏ p ∈ B, z2Spin (f p)) = ∏ p ∈ symmDiff A B, z2Spin (f p) := fun f A B => by
    rw [← z2Spin_sum, ← z2Spin_sum, ← z2Spin_sum, ← z2Spin_add]; congr 1
    have hR : ∀ S : Finset (Plaq4D L), (∑ p ∈ S, f p) = ∑ p : Plaq4D L, if p ∈ S then f p else 0 := fun S => by rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hR A, hR B, hR (symmDiff A B), ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => by by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, z2_add_self]
  have hNum : (∑ U : Z2Config4D L, wilsonRect4D R T hR hT z₀ t₀ U * boltzmannWeight4D β U) = (Fintype.card (Z2Config4D L) : ℝ) * (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S ∈ spanningSurfaces4D rect, (Real.tanh β) ^ S.card := by
    have hTerm : ∀ U : Z2Config4D L, wilsonRect4D R T hR hT z₀ t₀ U * boltzmannWeight4D β U = (Real.cosh β) ^ (Fintype.card (Plaq4D L)) * ∑ S : Finset (Plaq4D L), (Real.tanh β) ^ S.card * ∏ p ∈ symmDiff rect S, z2Spin (plaqZ2_4D U p) := fun U => by
      rw [boltzmannWeight4D_expand, mul_left_comm, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun S _ => by rw [mul_left_comm, wilsonRect4D, hMul]
    simp_rw [hTerm]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]; rw [z2_4d_surface_selection rect (fun S => (Real.tanh β) ^ S.card)]; ring
  rw [wilsonRectExpectation4D, hNum, partitionFn4D_character_expansion]
  exact mul_div_mul_left _ _ (ne_of_gt (mul_pos (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩)) (pow_pos (Real.cosh_pos β) _)))

/-! ### 3. 4D Hypercolumn Cochain, Exact Minimal-Surface Lower Bound & Universal Lower Bound -/
/-- 4D hypercolumn gauge cochain: `1` on `μ = 1` links with `x < v 0 ∧ v 1 = y` (constant in `z, t`), `0` elsewhere. -/
def hypercolumnFluxConfig4D (x : Fin (L 0)) (y : Fin (L 1)) : Z2Config4D L := fun ⟨μ, ⟨v, _⟩⟩ => if μ = 1 ∧ x.1 < (v 0).1 ∧ (v 1).1 = y.1 then 1 else 0
theorem plaqZ2_4D_hypercolumnFluxConfig4D (x : Fin (L 0)) (y : Fin (L 1)) (p : Plaq4D L) :
    plaqZ2_4D (hypercolumnFluxConfig4D x y) p = if p.1 = 0 ∧ p.2.1 = 1 ∧ (p.2.2.1 0).1 = x.1 ∧ (p.2.2.1 1).1 = y.1 then 1 else 0 := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; rw [plaqZ2_4D_eq_four_sum]; simp only [hypercolumnFluxConfig4D]
  fin_cases μ <;> fin_cases ν <;> simp at hlt ⊢
  · simp only [stepSite, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]
    by_cases hy : (v 1).1 = y.1
    · rcases lt_trichotomy (v 0).1 x.1 with h1 | h2 | h3
      · simp [hy, show ¬ x.1 < (v 0).1 + 1 by omega, show ¬ x.1 < (v 0).1 by omega, show (v 0).1 ≠ x.1 by omega]
      · simp [hy, h2]
      · simp [hy, show x.1 < (v 0).1 + 1 by omega, h3, show (v 0).1 ≠ x.1 by omega, z2_add_self]
    · simp [hy]
  · simp [stepSite, z2_add_self]
  · simp [stepSite, z2_add_self]

/-- **Exact 4D Minimal-Surface Area Lower Bound:** Every 4D spanning surface `S` satisfies `R * T ≤ S.card`. -/
theorem minimal_surface_area_4d_ge_rect_area (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1))
    {S : Finset (Plaq4D L)} (hS : S ∈ spanningSurfaces4D (rectPlaq4D R T hR hT z₀ t₀)) : R * T ≤ S.card := by
  have hBdry := (Finset.mem_filter.mp hS).2
  have hCol : ∀ ab : Fin R × Fin T, ∃ p ∈ S, (p.2.2.1 0).1 = ab.1.1 ∧ (p.2.2.1 1).1 = ab.2.1 := by
    rintro ⟨a, b⟩; set U := hypercolumnFluxConfig4D (L := L) (Fin.castLE hR a) (Fin.castLE hT b)
    have hRectSum : (∑ p ∈ rectPlaq4D R T hR hT z₀ t₀, plaqZ2_4D U p) = 1 := by
      rw [rectPlaq4D, Finset.sum_map, Finset.sum_eq_single (a, b)]
      · simp [U, plaqZ2_4D_hypercolumnFluxConfig4D, rectPlaqEmb4D, rectSite4D_0, rectSite4D_1]
      · rintro ⟨a', b'⟩ _ hne; rw [plaqZ2_4D_hypercolumnFluxConfig4D]
        have h0 : ((rectPlaqEmb4D R T hR hT z₀ t₀ (a', b')).2.2.1 0).1 = a'.1 := rfl; have h1 : ((rectPlaqEmb4D R T hR hT z₀ t₀ (a', b')).2.2.1 1).1 = b'.1 := rfl
        split_ifs with hxy
        · exact absurd (Prod.ext (Fin.ext (by rw [← h0, hxy.2.2.1]; rfl)) (Fin.ext (by rw [← h1, hxy.2.2.2]; rfl))) hne
        · rfl
      · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
    have hSSum : (∑ p ∈ S, plaqZ2_4D U p) = 1 := by rw [sum_plaqZ2_4D_eq_sum_boundary4D, Finset.sum_congr rfl (fun e _ => by rw [hBdry e]), ← sum_plaqZ2_4D_eq_sum_boundary4D, hRectSum]
    have hEx : ∃ p ∈ S, plaqZ2_4D U p ≠ 0 := by by_contra hAll; rw [Finset.sum_eq_zero fun p hp => Classical.byContradiction fun hne => hAll ⟨p, hp, hne⟩] at hSSum; exact zero_ne_one hSSum
    rcases hEx with ⟨p, hpS, hpNe⟩; rw [plaqZ2_4D_hypercolumnFluxConfig4D] at hpNe
    split_ifs at hpNe with hCond
    · exact ⟨p, hpS, hCond.2.2.1, hCond.2.2.2⟩
    · exact absurd rfl hpNe
  classical
  let f : Fin R × Fin T → Plaq4D L := fun ab => Classical.choose (hCol ab)
  have hInj : Set.InjOn f (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq => by
    have h1 := (Classical.choose_spec (hCol (a₁, b₁))).2; have h2 := (Classical.choose_spec (hCol (a₂, b₂))).2
    have hEq' : Classical.choose (hCol (a₁, b₁)) = Classical.choose (hCol (a₂, b₂)) := hEq
    exact Prod.ext (Fin.ext (by rw [← h1.1, hEq', h2.1])) (Fin.ext (by rw [← h1.2, hEq', h2.2]))
  simpa using Finset.card_le_card_of_injOn f (fun ab _ => (Classical.choose_spec (hCol ab)).1) hInj

private lemma tanh_nonneg_of_nonneg4D {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β := Or.elim (eq_or_lt_of_le hβ) (fun h => by rw [← h]; simp) (fun h => le_of_lt (tanh_pos_of_pos h))
/-- **Universal 4D Lower Bound:** `(Real.tanh β) ^ (R * T) ≤ ⟨W(R × T)⟩` for all 4D volumes `L` and `β ≥ 0`. -/
theorem wilsonRectExpectation4D_ge_tanh_pow_area (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) {β : ℝ} (hβ : 0 ≤ β) :
    (Real.tanh β) ^ (R * T) ≤ wilsonRectExpectation4D L R T hR hT z₀ t₀ β := by
  set rect := rectPlaq4D R T hR hT z₀ t₀; rw [wilsonRectExpectation4D_eq_ratio, le_div_iff₀ (closedSurfaces4D_sum_pos L β), Finset.mul_sum]
  have hBij : (∑ S ∈ spanningSurfaces4D rect, (Real.tanh β) ^ S.card) = ∑ C ∈ closedSurfaces4D L, (Real.tanh β) ^ (symmDiff rect C).card := by
    refine (Finset.sum_bij (fun C _ => symmDiff rect C) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro C hC; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by rw [boundary4D_symmDiff, (Finset.mem_filter.mp hC).2 e, add_zero]⟩
    · intro _ _ _ _ hEq; simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff rect) hEq
    · intro S hS; exact ⟨symmDiff rect S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by rw [boundary4D_symmDiff, (Finset.mem_filter.mp hS).2 e, z2_add_self]⟩, symmDiff_symmDiff_cancel_left rect S⟩
  rw [hBij]; refine Finset.sum_le_sum fun C _ => ?_; rw [← pow_add]
  have hCard : (symmDiff rect C).card ≤ R * T + C.card := by
    calc (symmDiff rect C).card ≤ (rect ∪ C).card := Finset.card_le_card fun x hx => by rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      _ ≤ rect.card + C.card := Finset.card_union_le rect C
      _ = R * T + C.card := by rw [card_rectPlaq4D]
  exact pow_le_pow_of_le_one (tanh_nonneg_of_nonneg4D hβ) (le_of_lt (tanh_lt_one β)) hCard
theorem wilsonRectExpectation4D_le_one (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (β : ℝ) : wilsonRectExpectation4D L R T hR hT z₀ t₀ β ≤ 1 := by
  rw [wilsonRectExpectation4D, div_le_one (partitionFn4D_pos L β), partitionFn4D]; refine Finset.sum_le_sum fun U _ => ?_
  have hW : wilsonRect4D R T hR hT z₀ t₀ U ≤ 1 := by
    rw [wilsonRect4D, ← z2Spin_sum]; rcases z2_cases (∑ p ∈ rectPlaq4D R T hR hT z₀ t₀, plaqZ2_4D U p) with h | h <;> rw [h]
    · simp [z2Spin_zero]
    · norm_num [z2Spin_one]
  have hPos : 0 < boltzmannWeight4D β U := Real.exp_pos _; nlinarith

/-! ### 4. Volume-Cancelling 4D Peierls Split -/
def plaqSharesEdge4D (p q : Plaq4D L) : Prop := ∃ e ∈ plaq4DEdges p, e ∈ plaq4DEdges q
instance instDecidablePlaqSharesEdge4D (p q : Plaq4D L) : Decidable (plaqSharesEdge4D p q) := by unfold plaqSharesEdge4D; infer_instance
def adjIn4D (S : Finset (Plaq4D L)) (p q : Plaq4D L) : Prop := p ∈ S ∧ q ∈ S ∧ plaqSharesEdge4D p q
def reachIn4D (B : Finset (Link4D L)) (S : Finset (Plaq4D L)) (q : Plaq4D L) : Prop := ∃ p ∈ S, (∃ e ∈ B, e ∈ plaq4DEdges p) ∧ Relation.ReflTransGen (adjIn4D S) p q
noncomputable def bdryComponent4D (B : Finset (Link4D L)) (S : Finset (Plaq4D L)) : Finset (Plaq4D L) := by classical exact S.filter (fun q => reachIn4D B S q)
noncomputable def boundaryConnectedSpans4D (rect : Finset (Plaq4D L)) : Finset (Finset (Plaq4D L)) := by classical exact (spanningSurfaces4D rect).filter (fun S₀ => ∀ q ∈ S₀, reachIn4D (boundaryLinks4D rect) S₀ q)

private lemma bdryComponent4D_split (rect : Finset (Plaq4D L)) {S : Finset (Plaq4D L)} (hS : S ∈ spanningSurfaces4D rect) :
    let S₀ := bdryComponent4D (boundaryLinks4D rect) S
    S₀ ∈ boundaryConnectedSpans4D rect ∧ (S \ S₀) ∈ closedSurfaces4D L ∧ S₀ ∪ (S \ S₀) = S ∧ S.card = S₀.card + (S \ S₀).card := by
  classical
  set B := boundaryLinks4D rect; set S₀ := bdryComponent4D B S; set C₁ := S \ S₀
  have hUnion : S₀ ∪ C₁ = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _); have hDisj : Disjoint S₀ C₁ := disjoint_sdiff_self_right
  have hNoShare : ∀ p ∈ S₀, ∀ q ∈ C₁, ¬ plaqSharesEdge4D p q := fun p hp q hq hSh => by
    rcases (Finset.mem_filter.mp hp).2 with ⟨r, hrS, hrB, hrp⟩
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, r, hrS, hrB, hrp.tail ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_sdiff.mp hq).1, hSh⟩⟩)
  have hC1Closed : C₁ ∈ closedSurfaces4D L := by
    rw [closedSurfaces4D, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun e => ?_⟩
    by_cases hHit : ∃ q ∈ C₁, e ∈ plaq4DEdges q
    · rcases hHit with ⟨q, hqC, heq⟩
      have heNotB : e ∉ B := fun heB => (Finset.mem_sdiff.mp hqC).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqC).1, q, (Finset.mem_sdiff.mp hqC).1, ⟨e, heB, heq⟩, .refl⟩)
      have hRect0 : boundary4D rect e = 0 := Or.elim (z2_cases (boundary4D rect e)) id (fun h1 => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩ : e ∈ B) heNotB)
      have hS0 : boundary4D S e = 0 := by rw [(Finset.mem_filter.mp hS).2 e, hRect0]
      have hS0z : boundary4D S₀ e = 0 := Finset.sum_eq_zero fun p hp => by simp [show e ∉ plaq4DEdges p from fun hep => hNoShare p hp q hqC ⟨e, hep, heq⟩]
      rw [← hUnion, boundary4D_disjoint_union hDisj, hS0z, zero_add] at hS0; exact hS0
    · exact Finset.sum_eq_zero fun q hq => by simp [show e ∉ plaq4DEdges q from fun heq => hHit ⟨q, hq, heq⟩]
  have hS0Span : S₀ ∈ spanningSurfaces4D rect := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => by have hEq := (Finset.mem_filter.mp hS).2 e; rw [← hUnion, boundary4D_disjoint_union hDisj, (Finset.mem_filter.mp hC1Closed).2 e, add_zero] at hEq; exact hEq⟩
  have hS0Conn : ∀ q ∈ S₀, reachIn4D B S₀ q := fun q hq => by
    rcases (Finset.mem_filter.mp hq).2 with ⟨r, hrS, hrB, hrq⟩; clear hq; refine ⟨r, Finset.mem_filter.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b hra hab ih => exact Relation.ReflTransGen.tail ih ⟨Finset.mem_filter.mpr ⟨hab.1, r, hrS, hrB, hra⟩, Finset.mem_filter.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩
  exact ⟨Finset.mem_filter.mpr ⟨hS0Span, hS0Conn⟩, hC1Closed, hUnion, by conv_lhs => rw [← hUnion]; exact Finset.card_union_of_disjoint hDisj⟩

/-- **Exact 4D Bulk-Cancelling Peierls Inequality:** All bulk 4D closed surfaces cancel identically. -/
theorem wilsonRectExpectation4D_le_peierls_sum (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) {β : ℝ} (hβ : 0 ≤ β) :
    wilsonRectExpectation4D L R T hR hT z₀ t₀ β ≤ ∑ S₀ ∈ boundaryConnectedSpans4D (rectPlaq4D R T hR hT z₀ t₀), (Real.tanh β) ^ S₀.card := by
  classical
  set rect := rectPlaq4D R T hR hT z₀ t₀; set B := boundaryLinks4D rect
  rw [wilsonRectExpectation4D_eq_ratio, div_le_iff₀ (closedSurfaces4D_sum_pos L β), Finset.sum_mul_sum, ← Finset.sum_product']
  let g : Finset (Plaq4D L) → Finset (Plaq4D L) × Finset (Plaq4D L) := fun S => (bdryComponent4D B S, S \ bdryComponent4D B S)
  have hMaps : ∀ S ∈ spanningSurfaces4D rect, g S ∈ boundaryConnectedSpans4D rect ×ˢ closedSurfaces4D L := fun S hS => let ⟨h1, h2, _, _⟩ := bdryComponent4D_split rect hS; Finset.mem_product.mpr ⟨h1, h2⟩
  have hInj : Set.InjOn g (spanningSurfaces4D rect) := fun S₁ hS₁ S₂ hS₂ hEq => by
    have h1 : bdryComponent4D B S₁ = bdryComponent4D B S₂ := congrArg Prod.fst hEq; have h2 : S₁ \ bdryComponent4D B S₁ = S₂ \ bdryComponent4D B S₂ := congrArg Prod.snd hEq
    rcases bdryComponent4D_split rect hS₁ with ⟨_, _, hU₁, _⟩; rcases bdryComponent4D_split rect hS₂ with ⟨_, _, hU₂, _⟩; rw [← hU₁, ← hU₂, h2, h1]
  calc ∑ S ∈ spanningSurfaces4D rect, (Real.tanh β) ^ S.card
      = ∑ S ∈ spanningSurfaces4D rect, (Real.tanh β) ^ (g S).1.card * (Real.tanh β) ^ (g S).2.card := Finset.sum_congr rfl fun S hS => by rcases bdryComponent4D_split rect hS with ⟨_, _, _, hCard⟩; rw [← pow_add, ← hCard]
    _ = ∑ x ∈ (spanningSurfaces4D rect).image g, (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card := (Finset.sum_image (f := fun x : Finset (Plaq4D L) × Finset (Plaq4D L) => (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card) (fun x hx y hy h => hInj hx hy h)).symm
    _ ≤ ∑ x ∈ boundaryConnectedSpans4D rect ×ˢ closedSurfaces4D L, (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hMaps) fun _ _ _ => mul_nonneg (pow_nonneg (tanh_nonneg_of_nonneg4D hβ) _) (pow_nonneg (tanh_nonneg_of_nonneg4D hβ) _)

/-! ### 5. Uniform 4D Incidence (`≤ 6`), Degree (`≤ 20`) & Perimeter Bound (`≤ 2*(R+T)`) -/
private def mkPlaq4D (μ ν : Fin 4) (hne : μ ≠ ν) (v : Site4D L) (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν) : Plaq4D L :=
  if h : μ < ν then ⟨μ, ν, ⟨v, h, hμ, hν⟩⟩ else ⟨ν, μ, ⟨v, lt_of_le_of_ne (not_lt.mp h) hne.symm, hν, hμ⟩⟩
private def incidentInDir4D (e : Link4D L) (ν : Fin 4) : Finset (Plaq4D L) :=
  if hne : e.1 ≠ ν then (if hν : (e.2.1 ν).1 < L ν then some (mkPlaq4D e.1 ν hne e.2.1 e.2.2 hν) else none).toFinset ∪
    (if hpos : 0 < (e.2.1 ν).1 then some (mkPlaq4D e.1 ν hne (unstepSite e.2.1 ν hpos) (by simpa [unstepSite, hne] using e.2.2) (by simp [unstepSite]; have := (e.2.1 ν).2; omega)) else none).toFinset else ∅
def incidentPlaqs4D (e : Link4D L) : Finset (Plaq4D L) := (Finset.univ.erase e.1).biUnion (incidentInDir4D e)
/-- **Uniform 4D Link Incidence Bound:** Every 4D link lies in at most `3 × 2 = 6` plaquettes. -/
theorem card_incidentPlaqs4D_le_six (e : Link4D L) : (incidentPlaqs4D e).card ≤ 6 := by
  have hDir : ∀ ν : Fin 4, (incidentInDir4D e ν).card ≤ 2 := fun ν => by
    unfold incidentInDir4D; by_cases hne : e.1 ≠ ν
    · rw [dif_pos hne]; have h1 : ∀ o : Option (Plaq4D L), o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
      exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (h1 _) (h1 _))
    · simp [hne]
  have hErase : (Finset.univ.erase e.1).card = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
  calc (incidentPlaqs4D e).card ≤ ∑ ν ∈ Finset.univ.erase e.1, (incidentInDir4D e ν).card := Finset.card_biUnion_le
    _ ≤ ∑ _ν ∈ Finset.univ.erase e.1, 2 := Finset.sum_le_sum fun ν _ => hDir ν
    _ = 6 := by simp [hErase]

theorem mem_incidentPlaqs4D_of_mem_edges {e : Link4D L} {p : Plaq4D L} (h : e ∈ plaq4DEdges p) : p ∈ incidentPlaqs4D e := by
  rcases p with ⟨α, β, ⟨w, hlt, hα, hβ⟩⟩; simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Finset.mem_biUnion.mpr ⟨β, Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩, by simp [incidentInDir4D, ne_of_lt hlt, hβ, mkPlaq4D, hlt]⟩
  · refine Finset.mem_biUnion.mpr ⟨α, Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩, ?_⟩
    simp only [incidentInDir4D, dif_pos (ne_of_gt hlt), Finset.mem_union]; right; have hpos : 0 < (stepSite w α hα α).1 := by simp [stepSite]
    rw [dif_pos hpos]; simp only [Option.mem_toFinset, Option.mem_def, Option.some.injEq, mkPlaq4D, dif_neg (not_lt.mpr (le_of_lt hlt))]; exact plaq4D_eq (unstepSite_stepSite w α hα hpos)
  · refine Finset.mem_biUnion.mpr ⟨β, Finset.mem_erase.mpr ⟨ne_of_gt hlt, Finset.mem_univ _⟩, ?_⟩
    simp only [incidentInDir4D, dif_pos (ne_of_lt hlt), Finset.mem_union]; right; have hpos : 0 < (stepSite w β hβ β).1 := by simp [stepSite]
    rw [dif_pos hpos]; simp only [Option.mem_toFinset, Option.mem_def, Option.some.injEq, mkPlaq4D, dif_pos hlt]; exact plaq4D_eq (unstepSite_stepSite w β hβ hpos)
  · exact Finset.mem_biUnion.mpr ⟨α, Finset.mem_erase.mpr ⟨ne_of_lt hlt, Finset.mem_univ _⟩, by simp [incidentInDir4D, ne_of_gt hlt, hα, mkPlaq4D, not_lt.mpr (le_of_lt hlt)]⟩

def plaqNeighbors4D (p : Plaq4D L) : Finset (Plaq4D L) := (Finset.univ.filter (fun q => plaqSharesEdge4D p q)).erase p
/-- **Uniform 4D Plaquette Degree Bound:** Every 4D plaquette has at most `4 × 5 = 20` edge-sharing neighbors. -/
theorem card_plaqNeighbors4D_le_twenty (p : Plaq4D L) : (plaqNeighbors4D p).card ≤ 20 := by
  have hSub : plaqNeighbors4D p ⊆ (plaq4DEdges p).biUnion (fun e => (incidentPlaqs4D e).erase p) := fun q hq => by
    rcases Finset.mem_erase.mp hq with ⟨hne, hFilt⟩; rcases (Finset.mem_filter.mp hFilt).2 with ⟨e, hep, heq⟩; exact Finset.mem_biUnion.mpr ⟨e, hep, Finset.mem_erase.mpr ⟨hne, mem_incidentPlaqs4D_of_mem_edges heq⟩⟩
  have hE4 : (plaq4DEdges p).card ≤ 4 := by rcases p with ⟨_, _, ⟨_, _, _, _⟩⟩; exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
  calc (plaqNeighbors4D p).card ≤ ((plaq4DEdges p).biUnion (fun e => (incidentPlaqs4D e).erase p)).card := Finset.card_le_card hSub
    _ ≤ ∑ e ∈ plaq4DEdges p, ((incidentPlaqs4D e).erase p).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ plaq4DEdges p, 5 := Finset.sum_le_sum fun e he => by rw [Finset.card_erase_of_mem (mem_incidentPlaqs4D_of_mem_edges he)]; have := card_incidentPlaqs4D_le_six e; omega
    _ = (plaq4DEdges p).card * 5 := by simp
    _ ≤ 20 := by omega

/-- 4D rectangular perimeter bound via discrete `ZMod 2` telescoping: `|∂(rectPlaq4D R T)| ≤ 2 * (R + T)`. -/
theorem card_boundaryLinks4D_rect_le (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : (boundaryLinks4D (rectPlaq4D R T hR hT z₀ t₀)).card ≤ 2 * (R + T) := by
  set rect := rectPlaq4D R T hR hT z₀ t₀
  let mkX : Fin R → Fin (L 1 + 1) → Link4D L := fun x y => ⟨0, ⟨rectSite4D (Fin.castLE hR x).castSucc y z₀ t₀, by simpa [rectSite4D_0] using (Fin.castLE hR x).2⟩⟩
  let mkY : Fin (L 0 + 1) → Fin T → Link4D L := fun x y => ⟨1, ⟨rectSite4D x (Fin.castLE hT y).castSucc z₀ t₀, by simpa [rectSite4D_1] using (Fin.castLE hT y).2⟩⟩
  let perimX : Finset (Link4D L) := (Finset.univ : Finset (Fin R × Bool)).image (fun xb => mkX xb.1 (if xb.2 then ⟨T, by omega⟩ else 0))
  let perimY : Finset (Link4D L) := (Finset.univ : Finset (Fin T × Bool)).image (fun yb => mkY (if yb.2 then ⟨R, by omega⟩ else 0) yb.1)
  have hStep0 : ∀ (x : Fin R) (y : Fin (L 1 + 1)) (h : ((rectSite4D (Fin.castLE hR x).castSucc y z₀ t₀) 0).1 < L 0), stepSite (rectSite4D (Fin.castLE hR x).castSucc y z₀ t₀) 0 h = rectSite4D (Fin.castLE hR x).succ y z₀ t₀ := fun x y h => by funext ρ; fin_cases ρ <;> apply Fin.ext <;> simp [stepSite, rectSite4D]
  have hStep1 : ∀ (x : Fin (L 0 + 1)) (y : Fin T) (h : ((rectSite4D x (Fin.castLE hT y).castSucc z₀ t₀) 1).1 < L 1), stepSite (rectSite4D x (Fin.castLE hT y).castSucc z₀ t₀) 1 h = rectSite4D x (Fin.castLE hT y).succ z₀ t₀ := fun x y h => by funext ρ; fin_cases ρ <;> apply Fin.ext <;> simp [stepSite, rectSite4D]
  have hTele : ∀ U : Z2Config4D L, (∑ p ∈ rect, plaqZ2_4D U p) = (∑ x : Fin R, (U (mkX x 0) + U (mkX x ⟨T, by omega⟩))) + (∑ y : Fin T, (U (mkY 0 y) + U (mkY ⟨R, by omega⟩ y))) := fun U => by
    dsimp only [rect]; rw [rectPlaq4D, Finset.sum_map, Fintype.sum_prod_type]
    have hSplit : ∀ (x : Fin R) (y : Fin T), plaqZ2_4D U (rectPlaqEmb4D R T hR hT z₀ t₀ (x, y)) = (U (mkX x (Fin.castLE (by omega : T + 1 ≤ L 1 + 1) y.castSucc)) + U (mkX x (Fin.castLE (by omega : T + 1 ≤ L 1 + 1) y.succ))) + (U (mkY (Fin.castLE (by omega : R + 1 ≤ L 0 + 1) x.castSucc) y) + U (mkY (Fin.castLE (by omega : R + 1 ≤ L 0 + 1) x.succ) y)) := fun x y => by
      change plaqZ2_4D U ⟨0, 1, ⟨rectSite4D (Fin.castLE hR x).castSucc (Fin.castLE hT y).castSucc z₀ t₀, by decide, (Fin.castLE hR x).2, (Fin.castLE hT y).2⟩⟩ = _; rw [plaqZ2_4D_eq_four_sum]; dsimp only
      have hL2 : (⟨1, ⟨stepSite (rectSite4D (Fin.castLE hR x).castSucc (Fin.castLE hT y).castSucc z₀ t₀) 0 (Fin.castLE hR x).2, by simpa [stepSite, rectSite4D_1] using (Fin.castLE hT y).2⟩⟩ : Link4D L) = mkY (Fin.castLE (by omega) x.succ) y := link4D_eq ((hStep0 x _ _).trans (by congr 1))
      have hL3 : (⟨0, ⟨stepSite (rectSite4D (Fin.castLE hR x).castSucc (Fin.castLE hT y).castSucc z₀ t₀) 1 (Fin.castLE hT y).2, by simpa [stepSite, rectSite4D_0] using (Fin.castLE hR x).2⟩⟩ : Link4D L) = mkX x (Fin.castLE (by omega) y.succ) := link4D_eq ((hStep1 _ y _).trans (by congr 1))
      rw [show (⟨0, ⟨rectSite4D (Fin.castLE hR x).castSucc (Fin.castLE hT y).castSucc z₀ t₀, (Fin.castLE hR x).2⟩⟩ : Link4D L) = mkX x (Fin.castLE (by omega) y.castSucc) from link4D_eq rfl, hL2, hL3, show (⟨1, ⟨rectSite4D (Fin.castLE hR x).castSucc (Fin.castLE hT y).castSucc z₀ t₀, (Fin.castLE hT y).2⟩⟩ : Link4D L) = mkY (Fin.castLE (by omega) x.castSucc) y from link4D_eq rfl]; ring
    rw [Finset.sum_congr rfl fun x _ => (Finset.sum_congr rfl fun y _ => hSplit x y).trans Finset.sum_add_distrib, Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_; have hT' := z2_sum_telescope T (fun j => U (mkX x (Fin.castLE (by omega : T + 1 ≤ L 1 + 1) j)))
      rw [show Fin.castLE (by omega : T + 1 ≤ L 1 + 1) (0 : Fin (T + 1)) = (0 : Fin (L 1 + 1)) from Fin.ext rfl, show Fin.castLE (by omega : T + 1 ≤ L 1 + 1) (Fin.last T) = ⟨T, by omega⟩ from Fin.ext rfl] at hT'; exact hT'
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_; have hR' := z2_sum_telescope R (fun i => U (mkY (Fin.castLE (by omega : R + 1 ≤ L 0 + 1) i) y))
      rw [show Fin.castLE (by omega : R + 1 ≤ L 0 + 1) (0 : Fin (R + 1)) = (0 : Fin (L 0 + 1)) from Fin.ext rfl, show Fin.castLE (by omega : R + 1 ≤ L 0 + 1) (Fin.last R) = ⟨R, by omega⟩ from Fin.ext rfl] at hR'; exact hR'
  have hSub : boundaryLinks4D rect ⊆ perimX ∪ perimY := fun e he => by
    by_contra hNot; let U : Z2Config4D L := fun e' => if e' = e then 1 else 0
    have hZ : ∀ e' ∈ perimX ∪ perimY, U e' = 0 := fun e' he' => by simp [U, show e' ≠ e from fun h => hNot (h ▸ he')]
    have hLhs : (∑ p ∈ rect, plaqZ2_4D U p) = 1 := by rw [sum_plaqZ2_4D_eq_sum_boundary4D]; simp [U, mul_ite, (Finset.mem_filter.mp he).2]
    have hRhs : (∑ p ∈ rect, plaqZ2_4D U p) = 0 := by
      rw [hTele U]
      have hx0 : ∀ x : Fin R, U (mkX x 0) = 0 := fun x => hZ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, false), Finset.mem_univ _, rfl⟩))
      have hxT : ∀ x : Fin R, U (mkX x ⟨T, by omega⟩) = 0 := fun x => hZ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, true), Finset.mem_univ _, rfl⟩))
      have hy0 : ∀ y : Fin T, U (mkY 0 y) = 0 := fun y => hZ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, false), Finset.mem_univ _, rfl⟩))
      have hyR : ∀ y : Fin T, U (mkY ⟨R, by omega⟩ y) = 0 := fun y => hZ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, true), Finset.mem_univ _, rfl⟩))
      simp only [hx0, hxT, hy0, hyR, add_zero, Finset.sum_const_zero]
    exact one_ne_zero (hLhs.symm.trans hRhs)
  have hX : perimX.card ≤ 2 * R := le_trans Finset.card_image_le (by simp; omega); have hY : perimY.card ≤ 2 * T := le_trans Finset.card_image_le (by simp; omega)
  have := Finset.card_le_card hSub; have := Finset.card_union_le perimX perimY; omega

def rootPlaqs4D (rect : Finset (Plaq4D L)) : Finset (Plaq4D L) := (boundaryLinks4D rect).biUnion incidentPlaqs4D
theorem card_rootPlaqs4D_le (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) : (rootPlaqs4D (rectPlaq4D R T hR hT z₀ t₀)).card ≤ 12 * (R + T) := by
  calc (rootPlaqs4D (rectPlaq4D R T hR hT z₀ t₀)).card ≤ ∑ e ∈ boundaryLinks4D (rectPlaq4D R T hR hT z₀ t₀), (incidentPlaqs4D e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ boundaryLinks4D (rectPlaq4D R T hR hT z₀ t₀), 6 := Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e
    _ = (boundaryLinks4D (rectPlaq4D R T hR hT z₀ t₀)).card * 6 := by simp
    _ ≤ 12 * (R + T) := by linarith [card_boundaryLinks4D_rect_le R T hR hT z₀ t₀]

/-! ### 6. Klarner–Peierls 4D Frontier Induction & Uniform Cluster Counting Bound -/
private noncomputable def frontierClusters4D (F : Finset (Plaq4D L)) (m : ℕ) : Finset (Finset (Plaq4D L)) := by classical exact Finset.univ.filter fun S => S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn4D S) p q
private lemma card_frontierClusters4D_le : ∀ (m : ℕ) (F : Finset (Plaq4D L)), (frontierClusters4D F m).card ≤ 2 ^ F.card * (2 ^ 20) ^ m
  | 0, F => by
    classical
    have hSub : frontierClusters4D F 0 ⊆ {∅} := fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Finset.mem_filter.mp hS).2.1)
    calc (frontierClusters4D F 0).card ≤ ({∅} : Finset (Finset (Plaq4D L))).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 ^ F.card * (2 ^ 20) ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset (Plaq4D L)), G.card = k → (frontierClusters4D G (m + 1)).card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG; have hEmp : frontierClusters4D G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        have hCardS : S.card = m + 1 := (Finset.mem_filter.mp hS).2.1; rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases (Finset.mem_filter.mp hS).2.2 q hq with ⟨p, _, hpG, _⟩; rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C1 := (frontierClusters4D G (m + 1)).filter (fun S => r ∈ S); set C0 := (frontierClusters4D G (m + 1)).filter (fun S => r ∉ S)
      have hSplit : (frontierClusters4D G (m + 1)).card = C1.card + C0.card := by
        simp only [C1, C0, Finset.card_filter, ← Finset.sum_add_distrib]
        calc (frontierClusters4D G (m + 1)).card = ∑ _S ∈ frontierClusters4D G (m + 1), 1 := by simp
          _ = ∑ S ∈ frontierClusters4D G (m + 1), ((if r ∈ S then 1 else 0) + if r ∉ S then 1 else 0) := Finset.sum_congr rfl fun S _ => by by_cases h : r ∈ S <;> simp [h]
      have hC0 : C0.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases (Finset.mem_filter.mp hFC).2 with ⟨hCard, hReach⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard, fun q hq => ?_⟩; rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩; exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * (2 ^ 20) ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ frontierClusters4D (G' ∪ plaqNeighbors4D r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases (Finset.mem_filter.mp hFC).2 with ⟨hCard, hReach⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (adjIn4D S) p₀ b → b ≠ r → ∃ p ∈ S.erase r, p ∈ G' ∪ plaqNeighbors4D r ∧ Relation.ReflTransGen (adjIn4D (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.2.2⟩⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩; exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset (Plaq4D L) => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ plaqNeighbors4D r).card ≤ k + 20 := by have := Finset.card_union_le G' (plaqNeighbors4D r); have := card_plaqNeighbors4D_le_twenty r; omega
        calc C1.card ≤ (frontierClusters4D (G' ∪ plaqNeighbors4D r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ plaqNeighbors4D r).card * (2 ^ 20) ^ m := card_frontierClusters4D_le m _
          _ ≤ 2 ^ (k + 20) * (2 ^ 20) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * (2 ^ 20) ^ (m + 1) := by rw [pow_add, mul_assoc, ← pow_succ']
      rw [hSplit, pow_succ]; linarith

/-- **Uniform-in-4D-Volume Peierls Cluster Count Bound:** At most `2^(12*(R+T)) * (2^20)^m` spans of area `m`. -/
theorem card_boundaryConnectedSpans4D_of_card_le (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) (m : ℕ) :
    ((boundaryConnectedSpans4D (rectPlaq4D R T hR hT z₀ t₀)).filter (fun S => S.card = m)).card ≤ 2 ^ (12 * (R + T)) * (2 ^ 20) ^ m := by
  classical
  set rect := rectPlaq4D R T hR hT z₀ t₀
  have hSub : (boundaryConnectedSpans4D rect).filter (fun S => S.card = m) ⊆ frontierClusters4D (rootPlaqs4D rect) m := fun S hS => by
    rcases Finset.mem_filter.mp hS with ⟨hConn, hCard⟩; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard, fun q hq => ?_⟩
    rcases (Finset.mem_filter.mp hConn).2 q hq with ⟨p, hpS, ⟨e, heB, hep⟩, hpq⟩; exact ⟨p, hpS, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges hep⟩, hpq⟩
  calc ((boundaryConnectedSpans4D rect).filter (fun S => S.card = m)).card ≤ (frontierClusters4D (rootPlaqs4D rect) m).card := Finset.card_le_card hSub
    _ ≤ 2 ^ (rootPlaqs4D rect).card * (2 ^ 20) ^ m := card_frontierClusters4D_le m _
    _ ≤ 2 ^ (12 * (R + T)) * (2 ^ 20) ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (card_rootPlaqs4D_le R T hR hT z₀ t₀))
end Lattice4D

/-! ### 7. Uniform-in-4D-Volume High-Temperature Peierls Area Law & Sandwich Theorem -/
private lemma geom_sum_range_le4D {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : (∑ k ∈ Finset.range n, q ^ k) ≤ 1 / (1 - q) := by
  have hId : (1 - q) * (∑ k ∈ Finset.range n, q ^ k) = 1 - q ^ n := by induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀' (by linarith : 0 < 1 - q), hId]; linarith [pow_nonneg hq0 n]

/-- **Uniform-in-4D-Volume Peierls Area Law:** Holds for ALL 4D volumes `L : Fin 4 → ℕ`, `(2^20) * tanh β < 1`. -/
theorem wilsonRectExpectation4D_uniform_peierls_area_law (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 20 * Real.tanh β < 1) :
    wilsonRectExpectation4D L R T hR hT z₀ t₀ β ≤ (2 : ℝ) ^ (12 * (R + T)) / (1 - (2 : ℝ) ^ 20 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.tanh β) ^ (R * T) := by
  classical
  set rect := rectPlaq4D R T hR hT z₀ t₀; set t := Real.tanh β; set q := (2 : ℝ) ^ 20 * t; set N := Fintype.card (Plaq4D L)
  have ht0 : 0 ≤ t := tanh_nonneg_of_nonneg4D hβ; have hq0 : 0 ≤ q := by positivity
  have hGroup : (∑ S₀ ∈ boundaryConnectedSpans4D rect, t ^ S₀.card) = ∑ m ∈ Finset.Icc (R * T) N, (((boundaryConnectedSpans4D rect).filter (fun S => S.card = m)).card : ℝ) * t ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc (R * T) N)]
    · exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const, nsmul_eq_mul]
    · exact fun S hS => Finset.mem_Icc.mpr ⟨minimal_surface_area_4d_ge_rect_area R T hR hT z₀ t₀ (Finset.mem_filter.mp hS).1, Finset.card_le_univ S⟩
  have hBound : (∑ m ∈ Finset.Icc (R * T) N, (((boundaryConnectedSpans4D rect).filter (fun S => S.card = m)).card : ℝ) * t ^ m) ≤ (2 : ℝ) ^ (12 * (R + T)) * ∑ m ∈ Finset.Icc (R * T) N, q ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
    have hNat : (((boundaryConnectedSpans4D rect).filter (fun S => S.card = m)).card : ℝ) ≤ (2 : ℝ) ^ (12 * (R + T)) * ((2 : ℝ) ^ 20) ^ m := by exact_mod_cast card_boundaryConnectedSpans4D_of_card_le R T hR hT z₀ t₀ m
    calc _ ≤ (2 : ℝ) ^ (12 * (R + T)) * ((2 : ℝ) ^ 20) ^ m * t ^ m := mul_le_mul_of_nonneg_right hNat (pow_nonneg ht0 m)
      _ = (2 : ℝ) ^ (12 * (R + T)) * q ^ m := by rw [mul_assoc, ← mul_pow]
  have hGeom : (∑ m ∈ Finset.Icc (R * T) N, q ^ m) ≤ q ^ (R * T) / (1 - q) := by
    by_cases hLe : R * T ≤ N
    · have hReidx : (∑ m ∈ Finset.Icc (R * T) N, q ^ m) = q ^ (R * T) * ∑ k ∈ Finset.range (N + 1 - R * T), q ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => R * T + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩) (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - R * T, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
      rw [hReidx, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le4D hq0 hHighT _) (pow_nonneg hq0 _)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg (pow_nonneg hq0 _) (by linarith)
  calc wilsonRectExpectation4D L R T hR hT z₀ t₀ β ≤ (2 : ℝ) ^ (12 * (R + T)) * ∑ m ∈ Finset.Icc (R * T) N, q ^ m := le_trans (wilsonRectExpectation4D_le_peierls_sum L R T hR hT z₀ t₀ hβ) (hGroup ▸ hBound)
    _ ≤ (2 : ℝ) ^ (12 * (R + T)) * (q ^ (R * T) / (1 - q)) := mul_le_mul_of_nonneg_left hGeom (by positivity)
    _ = (2 : ℝ) ^ (12 * (R + T)) / (1 - q) * q ^ (R * T) := by ring

noncomputable def wegner4dStringTensionLower (β : ℝ) : ℝ := -Real.log ((2 : ℝ) ^ 44 * Real.tanh β)
theorem wegner4dStringTensionLower_pos {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 44 * Real.tanh β < 1) : 0 < wegner4dStringTensionLower β := by unfold wegner4dStringTensionLower; linarith [Real.log_neg (mul_pos (by positivity) (tanh_pos_of_pos hβ)) hHighT]
/-- **4D Pure Exponential Area-Law Sandwich Theorem (Uniform in ALL 4D Volumes `L : Fin 4 → ℕ`):**
`exp (-σ₂(β) * R * T) ≤ ⟨W(R × T)⟩_{L,β} ≤ (1 / (1 - 2^20 * tanh β)) * exp (-σ₄(β) * R * T)`. -/
theorem wilsonRectExpectation4D_sandwich_4d_area_law (L : Fin 4 → ℕ) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 1) (z₀ : Fin (L 2 + 1)) (t₀ : Fin (L 3 + 1)) {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 44 * Real.tanh β < 1) :
    Real.exp (-wegner2dStringTension β * (R * T : ℝ)) ≤ wilsonRectExpectation4D L R T hR hT z₀ t₀ β ∧ wilsonRectExpectation4D L R T hR hT z₀ t₀ β ≤ (1 / (1 - (2 : ℝ) ^ 20 * Real.tanh β)) * Real.exp (-wegner4dStringTensionLower β * (R * T : ℝ)) := by
  have hTpos := tanh_pos_of_pos hβ; have h20 : (2 : ℝ) ^ 20 * Real.tanh β < 1 := by nlinarith [show (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 44 by norm_num]
  have hLowerExp : Real.exp (-wegner2dStringTension β * (R * T : ℝ)) = (Real.tanh β) ^ (R * T) := by rw [show -wegner2dStringTension β * (R * T : ℝ) = ((R * T : ℕ) : ℝ) * Real.log (Real.tanh β) by unfold wegner2dStringTension; push_cast; ring, ← Real.log_pow, Real.exp_log (pow_pos hTpos _)]
  have hUpperExp : Real.exp (-wegner4dStringTensionLower β * (R * T : ℝ)) = ((2 : ℝ) ^ 44 * Real.tanh β) ^ (R * T) := by rw [show -wegner4dStringTensionLower β * (R * T : ℝ) = ((R * T : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ 44 * Real.tanh β) by unfold wegner4dStringTensionLower; push_cast; ring, ← Real.log_pow, Real.exp_log (pow_pos (mul_pos (by positivity) hTpos) _)]
  have hPowPerim : (2 : ℝ) ^ (12 * (R + T)) ≤ ((2 : ℝ) ^ 24) ^ (R * T) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith : 12 * (R + T) ≤ 24 * (R * T))
  refine ⟨hLowerExp ▸ wilsonRectExpectation4D_ge_tanh_pow_area L R T hR hT z₀ t₀ (le_of_lt hβ), ?_⟩; rw [hUpperExp]
  calc wilsonRectExpectation4D L R T hR hT z₀ t₀ β ≤ (2 : ℝ) ^ (12 * (R + T)) / (1 - (2 : ℝ) ^ 20 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.tanh β) ^ (R * T) := wilsonRectExpectation4D_uniform_peierls_area_law L R T hR hT z₀ t₀ (le_of_lt hβ) h20
    _ ≤ ((2 : ℝ) ^ 24) ^ (R * T) / (1 - (2 : ℝ) ^ 20 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.tanh β) ^ (R * T) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPowPerim (by linarith)) (pow_nonneg (by positivity) _)
    _ = (1 / (1 - (2 : ℝ) ^ 20 * Real.tanh β)) * ((2 : ℝ) ^ 44 * Real.tanh β) ^ (R * T) := by rw [div_eq_mul_one_div, mul_right_comm, ← mul_pow]; norm_num; ring

/-- 4D single-plaquette sanity check: on `L = ![1, 1, 0, 0]`, `⟨W(1 × 1)⟩ = tanh β`. -/
theorem wilsonRectExpectation4D_singlePlaq_sanity (β : ℝ) : wilsonRectExpectation4D ![1, 1, 0, 0] 1 1 (by decide) (by decide) 0 0 β = Real.tanh β := by
  let L : Fin 4 → ℕ := ![1, 1, 0, 0]; have hR : 1 ≤ L 0 := by decide
  have hT : 1 ≤ L 1 := by decide
  let p₀ : Plaq4D L := ⟨0, 1, ⟨rectSite4D 0 0 0 0, by decide, hR, hT⟩⟩
  have hUniq : ∀ p : Plaq4D L, p = p₀ := fun ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ => by fin_cases μ <;> fin_cases ν <;> simp [L] at hlt hμ hν; exact plaq4D_eq (by funext ρ; fin_cases ρ <;> apply Fin.ext <;> simp [rectSite4D, L] at hμ hν ⊢ <;> omega)
  have hRect : rectPlaq4D (L := L) 1 1 hR hT 0 0 = {p₀} := by ext p; simp [rectPlaq4D, hUniq _]
  have hBdryNe : boundary4D {p₀} (⟨0, ⟨rectSite4D 0 0 0 0, hR⟩⟩ : Link4D L) ≠ 0 := by
    have hMem : (⟨0, ⟨rectSite4D 0 0 0 0, hR⟩⟩ : Link4D L) ∈ plaq4DEdges p₀ := Finset.mem_insert_self _ _
    simp only [boundary4D, Finset.sum_singleton, if_pos hMem]; decide
  have hClosed : closedSurfaces4D L = {∅} := by
    ext S; simp only [closedSurfaces4D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by have hS : S = {p₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hUniq p ▸ hp, fun q _ => hUniq q⟩; rw [hS] at h; exact hBdryNe (h _), fun h => by subst h; intro e; simp [boundary4D]⟩
  have hSpan : spanningSurfaces4D (rectPlaq4D (L := L) 1 1 hR hT 0 0) = {{p₀}} := by
    ext S; simp only [spanningSurfaces4D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hRect]
    refine ⟨fun h => ?_, fun h => by subst h; intro _; rfl⟩
    by_cases hE : S = ∅
    · subst hE; have hEq := h ⟨0, ⟨rectSite4D 0 0 0 0, hR⟩⟩; simp only [boundary4D, Finset.sum_empty] at hEq; exact absurd hEq.symm hBdryNe
    · rcases Finset.nonempty_iff_ne_empty.mpr hE with ⟨q, hq⟩; exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hUniq q ▸ hq, fun r _ => hUniq r⟩
  change wilsonRectExpectation4D L 1 1 hR hT 0 0 β = Real.tanh β; rw [wilsonRectExpectation4D_eq_ratio, hClosed, hSpan]; simp

end EverythingIsALie.LatticeGauge.Z2D4
