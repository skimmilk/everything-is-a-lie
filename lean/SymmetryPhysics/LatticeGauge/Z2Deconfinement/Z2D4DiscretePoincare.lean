/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.AbelianAndCluster.Z2D4BulkExpectation

/-!
# 4D `ℤ₂` Lattice Gauge Theory: Discrete Mod-2 Poincaré Lemma & Exact Low-Temperature Expansion

Establishes the exact low-temperature (large-`β`) excited-plaquette cocycle representation of
4D pure `ℤ₂` Wilson lattice gauge theory on arbitrary finite open-boundary boxes `[lo, lo + L]`
using the identical Boltzmann measure `wilsonSurfaceExpect4D` / `wilsonRectBulkExpect`:

1. **Constructive Discrete Mod-2 Poincaré Lemma on `[0, L]`:** A 2-cochain `F : Plaq4D L → ZMod 2`
   lies in `range (plaqZ2_4D)` iff it satisfies the 3-cube Bianchi identity `IsClosed2Cocycle4D F`,
   proved constructively via an explicit 4-direction axial gauge (`axialGaugeConfig`).
2. **Constant Gauge-Fiber Cardinality:** Because `plaqZ2_4D` is additive over `ZMod 2`, every
   closed 2-cocycle has the exact same fiber size `|gaugeKer4D L| > 0`, which cancels identically
   in expectation ratios.
3. **Exact Low-Temperature Cocycle Ratio:** Rewrites `wilsonSurfaceExpect4D L A β` and
   `wilsonRectBulkExpect lo L v₀ R T β` as exact ratios of sums over mod-2 closed plaquette
   cocycles weighted by `(exp (-2 * β)) ^ ω.card` and Wilson-loop sign
   `z2Spin (∑ p ∈ ω ∩ A, 1)`.
-/

namespace SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open scoped BigOperators

/-! ### 1. Constructive Axial-Gauge Mod-2 Poincaré Lemma on `[0, L]` -/

section BoxPoincare
variable {L : Fin 4 → ℕ}

lemma plaq4D_ext' {μ ν : Fin 4} {v₁ v₂ : Site4D L}
    {h₁ : μ < ν ∧ (v₁ μ).1 < L μ ∧ (v₁ ν).1 < L ν}
    {h₂ : μ < ν ∧ (v₂ μ).1 < L μ ∧ (v₂ ν).1 < L ν}
    (h : v₁ = v₂) : (⟨μ, ν, ⟨v₁, h₁⟩⟩ : Plaq4D L) = ⟨μ, ν, ⟨v₂, h₂⟩⟩ := by subst h; rfl

/-- The 3-cube mod-2 Bianchi cocycle condition on `[0, L]`. -/
def IsClosed2Cocycle4D (F : Plaq4D L → ZMod 2) : Prop :=
  ∀ {μ ν ρ : Fin 4} (hμν : μ < ν) (hνρ : ν < ρ)
    (v : Site4D L) (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν) (hρ : (v ρ).1 < L ρ),
    F ⟨μ, ν, ⟨v, hμν, hμ, hν⟩⟩ +
    F ⟨μ, ν, ⟨stepSite v ρ hρ, hμν,
      by simpa [stepSite, ne_of_lt (lt_trans hμν hνρ)] using hμ,
      by simpa [stepSite, ne_of_lt hνρ] using hν⟩⟩ +
    F ⟨μ, ρ, ⟨v, lt_trans hμν hνρ, hμ, hρ⟩⟩ +
    F ⟨μ, ρ, ⟨stepSite v ν hν, lt_trans hμν hνρ,
      by simpa [stepSite, ne_of_lt hμν] using hμ,
      by simpa [stepSite, ne_of_gt hνρ] using hρ⟩⟩ +
    F ⟨ν, ρ, ⟨v, hνρ, hν, hρ⟩⟩ +
    F ⟨ν, ρ, ⟨stepSite v μ hμ, hνρ,
      by simpa [stepSite, ne_of_gt hμν] using hν,
      by simpa [stepSite, ne_of_gt (lt_trans hμν hνρ)] using hρ⟩⟩ = 0

lemma plaqZ2_4D_isClosed2Cocycle4D (U : Z2Config4D L) : IsClosed2Cocycle4D (plaqZ2_4D U) :=
  fun hμν hνρ v hμ hν hρ => cube3Bianchi4D_identity U hμν hνρ v hμ hν hρ

/-- Total natural-coordinate lookup of a 2-cochain `F : Plaq4D L → ZMod 2` (zero outside `[0, L]`). -/
private def evalPlaq (F : Plaq4D L → ZMod 2) (μ ν : Fin 4) (x y z t : ℕ) : ZMod 2 :=
  if h : μ < ν ∧ x ≤ L 0 ∧ y ≤ L 1 ∧ z ≤ L 2 ∧ t ≤ L 3 then
    let v : Site4D L := rectSite4D ⟨x, Nat.lt_succ_of_le h.2.1⟩ ⟨y, Nat.lt_succ_of_le h.2.2.1⟩
      ⟨z, Nat.lt_succ_of_le h.2.2.2.1⟩ ⟨t, Nat.lt_succ_of_le h.2.2.2.2⟩
    if h2 : (v μ).1 < L μ ∧ (v ν).1 < L ν then F ⟨μ, ν, ⟨v, h.1, h2.1, h2.2⟩⟩ else 0
  else 0

private lemma evalPlaq_of_site (F : Plaq4D L → ZMod 2) {μ ν : Fin 4} (hlt : μ < ν)
    (v : Site4D L) (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν) :
    evalPlaq F μ ν (v 0).1 (v 1).1 (v 2).1 (v 3).1 = F ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ := by
  have hle0 := Nat.lt_succ_iff.mp (v 0).2; have hle1 := Nat.lt_succ_iff.mp (v 1).2
  have hle2 := Nat.lt_succ_iff.mp (v 2).2; have hle3 := Nat.lt_succ_iff.mp (v 3).2
  have hv : rectSite4D (L := L) ⟨(v 0).1, Nat.lt_succ_of_le hle0⟩ ⟨(v 1).1, Nat.lt_succ_of_le hle1⟩
      ⟨(v 2).1, Nat.lt_succ_of_le hle2⟩ ⟨(v 3).1, Nat.lt_succ_of_le hle3⟩ = v := by
    funext ρ; fin_cases ρ <;> exact Fin.ext rfl
  unfold evalPlaq; rw [dif_pos ⟨hlt, hle0, hle1, hle2, hle3⟩]
  have h2 : (rectSite4D (L := L) ⟨(v 0).1, Nat.lt_succ_of_le hle0⟩ ⟨(v 1).1, Nat.lt_succ_of_le hle1⟩
      ⟨(v 2).1, Nat.lt_succ_of_le hle2⟩ ⟨(v 3).1, Nat.lt_succ_of_le hle3⟩ μ).1 < L μ ∧
      (rectSite4D (L := L) ⟨(v 0).1, Nat.lt_succ_of_le hle0⟩ ⟨(v 1).1, Nat.lt_succ_of_le hle1⟩
      ⟨(v 2).1, Nat.lt_succ_of_le hle2⟩ ⟨(v 3).1, Nat.lt_succ_of_le hle3⟩ ν).1 < L ν := by
    rw [hv]; exact ⟨hμ, hν⟩
  rw [dif_pos h2]; exact congrArg F (plaq4D_ext' hv)

private lemma range_sum_succ_add (f : ℕ → ZMod 2) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), f i) + (∑ i ∈ Finset.range n, f i) = f n := by
  rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, f i) (f n), add_assoc, z2_add_self, add_zero]

private lemma range_sum_telescope (g : ℕ → ZMod 2) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (g i + g (i + 1)) = g 0 + g n
  | 0 => by simp [z2_add_self]
  | n + 1 => by
      rw [Finset.sum_range_succ, range_sum_telescope g n]
      exact z2_add_cancel_mid (g 0) (g n) (g (n + 1))

private lemma evalPlaq_bianchi {F : Plaq4D L → ZMod 2} (hCl : IsClosed2Cocycle4D F)
    {μ ν ρ : Fin 4} (hμν : μ < ν) (hνρ : ν < ρ)
    (x y z t : ℕ) (hx : x ≤ L 0) (hy : y ≤ L 1) (hz : z ≤ L 2) (ht : t ≤ L 3)
    (hμ : (rectSite4D (L := L) ⟨x, Nat.lt_succ_of_le hx⟩ ⟨y, Nat.lt_succ_of_le hy⟩
      ⟨z, Nat.lt_succ_of_le hz⟩ ⟨t, Nat.lt_succ_of_le ht⟩ μ).1 < L μ)
    (hν : (rectSite4D (L := L) ⟨x, Nat.lt_succ_of_le hx⟩ ⟨y, Nat.lt_succ_of_le hy⟩
      ⟨z, Nat.lt_succ_of_le hz⟩ ⟨t, Nat.lt_succ_of_le ht⟩ ν).1 < L ν)
    (hρ : (rectSite4D (L := L) ⟨x, Nat.lt_succ_of_le hx⟩ ⟨y, Nat.lt_succ_of_le hy⟩
      ⟨z, Nat.lt_succ_of_le hz⟩ ⟨t, Nat.lt_succ_of_le ht⟩ ρ).1 < L ρ) :
    let v : Site4D L := rectSite4D ⟨x, Nat.lt_succ_of_le hx⟩ ⟨y, Nat.lt_succ_of_le hy⟩
      ⟨z, Nat.lt_succ_of_le hz⟩ ⟨t, Nat.lt_succ_of_le ht⟩
    evalPlaq F μ ν (v 0).1 (v 1).1 (v 2).1 (v 3).1 +
    evalPlaq F μ ν (stepSite v ρ hρ 0).1 (stepSite v ρ hρ 1).1 (stepSite v ρ hρ 2).1 (stepSite v ρ hρ 3).1 +
    evalPlaq F μ ρ (v 0).1 (v 1).1 (v 2).1 (v 3).1 +
    evalPlaq F μ ρ (stepSite v ν hν 0).1 (stepSite v ν hν 1).1 (stepSite v ν hν 2).1 (stepSite v ν hν 3).1 =
    evalPlaq F ν ρ (v 0).1 (v 1).1 (v 2).1 (v 3).1 +
    evalPlaq F ν ρ (stepSite v μ hμ 0).1 (stepSite v μ hμ 1).1 (stepSite v μ hμ 2).1 (stepSite v μ hμ 3).1 := by
  intro v
  have hB := hCl hμν hνρ v hμ hν hρ
  rw [evalPlaq_of_site F hμν v hμ hν,
    evalPlaq_of_site F hμν (stepSite v ρ hρ) (by simpa [stepSite, ne_of_lt (lt_trans hμν hνρ)] using hμ)
      (by simpa [stepSite, ne_of_lt hνρ] using hν),
    evalPlaq_of_site F (lt_trans hμν hνρ) v hμ hρ,
    evalPlaq_of_site F (lt_trans hμν hνρ) (stepSite v ν hν) (by simpa [stepSite, ne_of_lt hμν] using hμ)
      (by simpa [stepSite, ne_of_gt hνρ] using hρ),
    evalPlaq_of_site F hνρ v hν hρ,
    evalPlaq_of_site F hνρ (stepSite v μ hμ) (by simpa [stepSite, ne_of_gt hμν] using hν)
      (by simpa [stepSite, ne_of_gt (lt_trans hμν hνρ)] using hρ)]
  set a := F ⟨μ, ν, ⟨v, hμν, hμ, hν⟩⟩
  set b := F ⟨μ, ν, ⟨stepSite v ρ hρ, hμν, by simpa [stepSite, ne_of_lt (lt_trans hμν hνρ)] using hμ, by simpa [stepSite, ne_of_lt hνρ] using hν⟩⟩
  set c := F ⟨μ, ρ, ⟨v, lt_trans hμν hνρ, hμ, hρ⟩⟩
  set d := F ⟨μ, ρ, ⟨stepSite v ν hν, lt_trans hμν hνρ, by simpa [stepSite, ne_of_lt hμν] using hμ, by simpa [stepSite, ne_of_gt hνρ] using hρ⟩⟩
  set e := F ⟨ν, ρ, ⟨v, hνρ, hν, hρ⟩⟩
  set f := F ⟨ν, ρ, ⟨stepSite v μ hμ, hνρ, by simpa [stepSite, ne_of_gt hμν] using hν, by simpa [stepSite, ne_of_gt (lt_trans hμν hνρ)] using hρ⟩⟩
  calc a + b + c + d = (a + b + c + d + e + f) + (e + f) := by
        calc a + b + c + d = a + b + c + d + (e + e) + (f + f) := by simp [z2_add_self]
          _ = _ := by ring
    _ = e + f := by rw [hB, zero_add]

/-- Explicit 4-direction axial-gauge potential reconstructing a link configuration from any
closed 2-cocycle `F : Plaq4D L → ZMod 2` on `[0, L]`. -/
def axialGaugeConfig (F : Plaq4D L → ZMod 2) : Z2Config4D L
  | ⟨⟨0, _⟩, _⟩ => 0
  | ⟨⟨1, _⟩, ⟨v, _⟩⟩ => ∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 (v 2).1 (v 3).1
  | ⟨⟨2, _⟩, ⟨v, _⟩⟩ =>
      (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i (v 1).1 (v 2).1 (v 3).1) +
      (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 2 0 j (v 2).1 (v 3).1)
  | ⟨⟨3, _⟩, ⟨v, _⟩⟩ =>
      (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i (v 1).1 (v 2).1 (v 3).1) +
      (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 3 0 j (v 2).1 (v 3).1) +
      (∑ k ∈ Finset.range (v 2).1, evalPlaq F 2 3 0 0 k (v 3).1)

/-- **Constructive Discrete Mod-2 Poincaré Lemma on `[0, L]`:** Every closed 2-cocycle `F`
on the 4D box `[0, L]` is the exact coboundary of `axialGaugeConfig F`. -/
theorem plaqZ2_4D_axialGaugeConfig {F : Plaq4D L → ZMod 2} (hCl : IsClosed2Cocycle4D F)
    (p : Plaq4D L) : plaqZ2_4D (axialGaugeConfig F) p = F p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  rw [plaqZ2_4D_eq_four_sum, ← evalPlaq_of_site F hlt v hμ hν]
  have hle0 : (v 0).1 ≤ L 0 := Nat.lt_succ_iff.mp (v 0).2; have hle1 : (v 1).1 ≤ L 1 := Nat.lt_succ_iff.mp (v 1).2
  have hle2 : (v 2).1 ≤ L 2 := Nat.lt_succ_iff.mp (v 2).2; have hle3 : (v 3).1 ≤ L 3 := Nat.lt_succ_iff.mp (v 3).2
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
    try (exfalso; revert hlt; decide)
  · simp only [axialGaugeConfig, stepSite, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), zero_add, add_zero]
    exact range_sum_succ_add _ (v 0).1
  · simp only [axialGaugeConfig, stepSite, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), zero_add, add_zero]
    set S1 := ∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 2 0 j (v 2).1 (v 3).1
    calc _ = ((∑ i ∈ Finset.range ((v 0).1 + 1), evalPlaq F 0 2 i (v 1).1 (v 2).1 (v 3).1) +
              (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i (v 1).1 (v 2).1 (v 3).1)) + (S1 + S1) := by ring
      _ = _ := by rw [range_sum_succ_add, z2_add_self, add_zero]
  · simp only [axialGaugeConfig, stepSite, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), zero_add, add_zero]
    set S1 := ∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 3 0 j (v 2).1 (v 3).1
    set S2 := ∑ k ∈ Finset.range (v 2).1, evalPlaq F 2 3 0 0 k (v 3).1
    calc _ = ((∑ i ∈ Finset.range ((v 0).1 + 1), evalPlaq F 0 3 i (v 1).1 (v 2).1 (v 3).1) +
              (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i (v 1).1 (v 2).1 (v 3).1)) + (S1 + S1) + (S2 + S2) := by ring
      _ = _ := by rw [range_sum_succ_add, z2_add_self, z2_add_self, add_zero, add_zero]
  · simp only [axialGaugeConfig, stepSite, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2), Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]
    have hT : (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 (v 2).1 (v 3).1) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i ((v 1).1 + 1) (v 2).1 (v 3).1) +
        (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 ((v 2).1 + 1) (v 3).1) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i (v 1).1 (v 2).1 (v 3).1) =
        evalPlaq F 1 2 0 (v 1).1 (v 2).1 (v 3).1 + evalPlaq F 1 2 (v 0).1 (v 1).1 (v 2).1 (v 3).1 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← range_sum_telescope (fun i => evalPlaq F 1 2 i (v 1).1 (v 2).1 (v 3).1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < L 0 := lt_of_lt_of_le (Finset.mem_range.mp hi) hle0
      have hB := evalPlaq_bianchi hCl (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) i (v 1).1 (v 2).1 (v 3).1 hi'.le hle1 hle2 hle3 hi' hμ hν
      simp only [rectSite4D, stepSite, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true] at hB; linear_combination hB
    calc _ = ((∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 (v 2).1 (v 3).1) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i ((v 1).1 + 1) (v 2).1 (v 3).1) +
              (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 ((v 2).1 + 1) (v 3).1) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i (v 1).1 (v 2).1 (v 3).1)) +
             ((∑ j ∈ Finset.range ((v 1).1 + 1), evalPlaq F 1 2 0 j (v 2).1 (v 3).1) + (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 2 0 j (v 2).1 (v 3).1)) := by ring
      _ = _ := by rw [hT, range_sum_succ_add, add_comm (evalPlaq F 1 2 0 _ _ _), add_assoc, z2_add_self, add_zero]
  · simp only [axialGaugeConfig, stepSite, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3), Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3), Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    have hT : (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 (v 2).1 (v 3).1) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i ((v 1).1 + 1) (v 2).1 (v 3).1) +
        (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 (v 2).1 ((v 3).1 + 1)) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i (v 1).1 (v 2).1 (v 3).1) =
        evalPlaq F 1 3 0 (v 1).1 (v 2).1 (v 3).1 + evalPlaq F 1 3 (v 0).1 (v 1).1 (v 2).1 (v 3).1 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← range_sum_telescope (fun i => evalPlaq F 1 3 i (v 1).1 (v 2).1 (v 3).1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < L 0 := lt_of_lt_of_le (Finset.mem_range.mp hi) hle0
      have hB := evalPlaq_bianchi hCl (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) i (v 1).1 (v 2).1 (v 3).1 hi'.le hle1 hle2 hle3 hi' hμ hν
      simp only [rectSite4D, stepSite, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true] at hB; linear_combination hB
    set S2 := ∑ k ∈ Finset.range (v 2).1, evalPlaq F 2 3 0 0 k (v 3).1
    calc _ = ((∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 (v 2).1 (v 3).1) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i ((v 1).1 + 1) (v 2).1 (v 3).1) +
              (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 1 i (v 1).1 (v 2).1 ((v 3).1 + 1)) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i (v 1).1 (v 2).1 (v 3).1)) +
             ((∑ j ∈ Finset.range ((v 1).1 + 1), evalPlaq F 1 3 0 j (v 2).1 (v 3).1) + (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 3 0 j (v 2).1 (v 3).1)) + (S2 + S2) := by ring
      _ = _ := by rw [hT, range_sum_succ_add, z2_add_self, add_zero, add_comm (evalPlaq F 1 3 0 _ _ _), add_assoc, z2_add_self, add_zero]
  · simp only [axialGaugeConfig, stepSite, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2), Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3), Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3), Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    have hTX : (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i (v 1).1 (v 2).1 (v 3).1) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i (v 1).1 ((v 2).1 + 1) (v 3).1) +
        (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i (v 1).1 (v 2).1 ((v 3).1 + 1)) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i (v 1).1 (v 2).1 (v 3).1) =
        evalPlaq F 2 3 0 (v 1).1 (v 2).1 (v 3).1 + evalPlaq F 2 3 (v 0).1 (v 1).1 (v 2).1 (v 3).1 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← range_sum_telescope (fun i => evalPlaq F 2 3 i (v 1).1 (v 2).1 (v 3).1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < L 0 := lt_of_lt_of_le (Finset.mem_range.mp hi) hle0
      have hB := evalPlaq_bianchi hCl (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) i (v 1).1 (v 2).1 (v 3).1 hi'.le hle1 hle2 hle3 hi' hμ hν
      simp only [rectSite4D, stepSite, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true] at hB; linear_combination hB
    have hTY : (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 2 0 j (v 2).1 (v 3).1) + (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 3 0 j ((v 2).1 + 1) (v 3).1) +
        (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 2 0 j (v 2).1 ((v 3).1 + 1)) + (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 3 0 j (v 2).1 (v 3).1) =
        evalPlaq F 2 3 0 0 (v 2).1 (v 3).1 + evalPlaq F 2 3 0 (v 1).1 (v 2).1 (v 3).1 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← range_sum_telescope (fun j => evalPlaq F 2 3 0 j (v 2).1 (v 3).1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < L 1 := lt_of_lt_of_le (Finset.mem_range.mp hj) hle1
      have hB := evalPlaq_bianchi hCl (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) 0 j (v 2).1 (v 3).1 (Nat.zero_le _) hj'.le hle2 hle3 hj' hμ hν
      simp only [rectSite4D, stepSite, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true] at hB; linear_combination hB
    calc _ = ((∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i (v 1).1 (v 2).1 (v 3).1) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i (v 1).1 ((v 2).1 + 1) (v 3).1) +
              (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 2 i (v 1).1 (v 2).1 ((v 3).1 + 1)) + (∑ i ∈ Finset.range (v 0).1, evalPlaq F 0 3 i (v 1).1 (v 2).1 (v 3).1)) +
             ((∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 2 0 j (v 2).1 (v 3).1) + (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 3 0 j ((v 2).1 + 1) (v 3).1) +
              (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 2 0 j (v 2).1 ((v 3).1 + 1)) + (∑ j ∈ Finset.range (v 1).1, evalPlaq F 1 3 0 j (v 2).1 (v 3).1)) +
             ((∑ k ∈ Finset.range ((v 2).1 + 1), evalPlaq F 2 3 0 0 k (v 3).1) + (∑ k ∈ Finset.range (v 2).1, evalPlaq F 2 3 0 0 k (v 3).1)) := by ring
      _ = evalPlaq F 2 3 (v 0).1 (v 1).1 (v 2).1 (v 3).1 + (evalPlaq F 2 3 0 (v 1).1 (v 2).1 (v 3).1 + evalPlaq F 2 3 0 (v 1).1 (v 2).1 (v 3).1) +
            (evalPlaq F 2 3 0 0 (v 2).1 (v 3).1 + evalPlaq F 2 3 0 0 (v 2).1 (v 3).1) := by rw [hTX, hTY, range_sum_succ_add]; ring
      _ = _ := by simp [z2_add_self]

/-- **Exact Characterization of `range (plaqZ2_4D)` on `[0, L]`:** `F` is a gauge coboundary iff
it satisfies the 3-cube mod-2 Bianchi identity on every 3-cube in `[0, L]`. -/
theorem exists_config_iff_isClosed2Cocycle4D (F : Plaq4D L → ZMod 2) :
    (∃ U : Z2Config4D L, plaqZ2_4D U = F) ↔ IsClosed2Cocycle4D F :=
  ⟨fun ⟨U, hU⟩ => hU ▸ plaqZ2_4D_isClosed2Cocycle4D U,
   fun hCl => ⟨axialGaugeConfig F, funext (plaqZ2_4D_axialGaugeConfig hCl)⟩⟩

/-! ### 2. Constant Fiber Cardinality & Exact Low-Temperature Cocycle Ratio on `[0, L]` -/

lemma plaqZ2_4D_add (U V : Z2Config4D L) (p : Plaq4D L) :
    plaqZ2_4D (fun e => U e + V e) p = plaqZ2_4D U p + plaqZ2_4D V p := by
  simp only [plaqZ2_4D, Finset.sum_add_distrib]

def indicator4D (ω : Finset (Plaq4D L)) : Plaq4D L → ZMod 2 := fun p => if p ∈ ω then 1 else 0

def excitedPlaqs4D (U : Z2Config4D L) : Finset (Plaq4D L) :=
  Finset.univ.filter (fun p : Plaq4D L => plaqZ2_4D U p = 1)

lemma indicator4D_excitedPlaqs4D (U : Z2Config4D L) : indicator4D (excitedPlaqs4D U) = plaqZ2_4D U := by
  funext p; simp only [indicator4D, excitedPlaqs4D, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases z2_cases (plaqZ2_4D U p) with h | h <;> simp [h]

lemma excitedPlaqs4D_eq_iff (U : Z2Config4D L) (ω : Finset (Plaq4D L)) :
    excitedPlaqs4D U = ω ↔ plaqZ2_4D U = indicator4D ω := by
  constructor
  · intro h; rw [← h, indicator4D_excitedPlaqs4D]
  · intro h; ext p; simp only [excitedPlaqs4D, Finset.mem_filter, Finset.mem_univ, true_and, h, indicator4D]
    by_cases hp : p ∈ ω <;> simp [hp]

noncomputable def closedCocycles4D (L : Fin 4 → ℕ) : Finset (Finset (Plaq4D L)) := by
  classical exact Finset.univ.filter (fun ω : Finset (Plaq4D L) => IsClosed2Cocycle4D (indicator4D ω))

def gaugeKer4D (L : Fin 4 → ℕ) : Finset (Z2Config4D L) :=
  Finset.univ.filter (fun U : Z2Config4D L => plaqZ2_4D U = 0)

lemma gaugeKer4D_card_pos (L : Fin 4 → ℕ) : 0 < (gaugeKer4D L).card :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun p => by simp [plaqZ2_4D]⟩⟩

/-- Every closed 2-cocycle `ω ∈ closedCocycles4D L` arises from exactly `|gaugeKer4D L|` link
configurations `U : Z2Config4D L`. -/
theorem card_fiber_excitedPlaqs4D (ω : Finset (Plaq4D L)) (hω : ω ∈ closedCocycles4D L) :
    (Finset.univ.filter (fun U : Z2Config4D L => excitedPlaqs4D U = ω)).card = (gaugeKer4D L).card := by
  classical
  have hCl : IsClosed2Cocycle4D (indicator4D ω) := (Finset.mem_filter.mp hω).2
  set U₀ := axialGaugeConfig (indicator4D ω)
  have hU₀ : plaqZ2_4D U₀ = indicator4D ω := funext (plaqZ2_4D_axialGaugeConfig hCl)
  refine Finset.card_bij (fun U _ => fun e => U e + U₀ e) ?_ ?_ ?_
  · intro U hU
    have hEq : plaqZ2_4D U = indicator4D ω := (excitedPlaqs4D_eq_iff U ω).mp (Finset.mem_filter.mp hU).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun p => ?_⟩
    rw [plaqZ2_4D_add, hEq, hU₀, z2_add_self]; rfl
  · intro U₁ _ U₂ _ hEq; funext e
    have he := congrFun hEq e
    calc U₁ e = (U₁ e + U₀ e) + U₀ e := by rw [add_assoc, z2_add_self, add_zero]
      _ = (U₂ e + U₀ e) + U₀ e := by rw [he]
      _ = U₂ e := by rw [add_assoc, z2_add_self, add_zero]
  · intro V hV
    have hV0 : plaqZ2_4D V = 0 := (Finset.mem_filter.mp hV).2
    refine ⟨fun e => V e + U₀ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (excitedPlaqs4D_eq_iff _ ω).mpr (funext fun p => ?_)⟩, ?_⟩
    · rw [plaqZ2_4D_add, congrFun hV0 p, hU₀]; simp
    · funext e; rw [add_assoc, z2_add_self, add_zero]

private lemma boltzmannWeight4D_eq_lowTemp (β : ℝ) (U : Z2Config4D L) :
    boltzmannWeight4D β U =
      Real.exp (β * (Fintype.card (Plaq4D L) : ℝ)) * (Real.exp (-2 * β)) ^ (excitedPlaqs4D U).card := by
  have hSpin : ∀ p : Plaq4D L, z2Spin (plaqZ2_4D U p) = 1 + if plaqZ2_4D U p = 1 then (-2 : ℝ) else 0 := fun p => by
    rcases z2_cases (plaqZ2_4D U p) with h | h
    · simp [h, z2Spin_zero]
    · simp [h, z2Spin_one]; norm_num
  have hSum : (∑ p : Plaq4D L, z2Spin (plaqZ2_4D U p)) =
      (Fintype.card (Plaq4D L) : ℝ) - 2 * ((excitedPlaqs4D U).card : ℝ) := by
    simp_rw [hSpin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hF : (∑ p : Plaq4D L, if plaqZ2_4D U p = 1 then (-2 : ℝ) else 0) = -2 * ((excitedPlaqs4D U).card : ℝ) := by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun p : Plaq4D L => plaqZ2_4D U p = 1) = excitedPlaqs4D U from rfl,
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [hF]; ring
  rw [boltzmannWeight4D, hSum, mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 2; ring

private lemma wilsonSurface4D_eq_excited_sign (A : Finset (Plaq4D L)) (U : Z2Config4D L) :
    wilsonSurface4D A U = z2Spin (∑ _p ∈ excitedPlaqs4D U ∩ A, (1 : ZMod 2)) := by
  rw [wilsonSurface4D_eq_plaq_prod, ← z2Spin_sum]; congr 1
  rw [← indicator4D_excitedPlaqs4D U]
  simp only [indicator4D, Finset.sum_ite_mem, Finset.inter_comm]

/-- **Exact Low-Temperature Cocycle Ratio on `[0, L]`:** Rewrites `wilsonSurfaceExpect4D L A β`
directly as a ratio of sums over mod-2 closed excited-plaquette configurations `ω`. -/
theorem wilsonSurfaceExpect4D_eq_cocycle_ratio (L : Fin 4 → ℕ) (A : Finset (Plaq4D L)) (β : ℝ) :
    wilsonSurfaceExpect4D L A β =
      (∑ ω ∈ closedCocycles4D L, z2Spin (∑ _p ∈ ω ∩ A, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) /
      (∑ ω ∈ closedCocycles4D L, (Real.exp (-2 * β)) ^ ω.card) := by
  classical
  have hMap : ∀ U ∈ (Finset.univ : Finset (Z2Config4D L)), excitedPlaqs4D U ∈ closedCocycles4D L := fun U _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [indicator4D_excitedPlaqs4D]; exact plaqZ2_4D_isClosed2Cocycle4D U⟩
  set C : ℝ := ((gaugeKer4D L).card : ℝ) * Real.exp (β * (Fintype.card (Plaq4D L) : ℝ))
  have hCpos : C ≠ 0 := ne_of_gt (mul_pos (Nat.cast_pos.mpr (gaugeKer4D_card_pos L)) (Real.exp_pos _))
  have hNum : (∑ U : Z2Config4D L, wilsonSurface4D A U * boltzmannWeight4D β U) =
      C * ∑ ω ∈ closedCocycles4D L, z2Spin (∑ _p ∈ ω ∩ A, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := excitedPlaqs4D) hMap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hFiber : ∀ U ∈ Finset.univ.filter (fun U : Z2Config4D L => excitedPlaqs4D U = ω),
        wilsonSurface4D A U * boltzmannWeight4D β U =
          Real.exp (β * (Fintype.card (Plaq4D L) : ℝ)) *
            (z2Spin (∑ _p ∈ ω ∩ A, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) := fun U hU => by
      have hEq := (Finset.mem_filter.mp hU).2
      rw [wilsonSurface4D_eq_excited_sign, boltzmannWeight4D_eq_lowTemp, hEq]; ring
    rw [Finset.sum_congr rfl hFiber, Finset.sum_const, nsmul_eq_mul, card_fiber_excitedPlaqs4D ω hω]; simp only [C]; ring
  have hDen : partitionFn4D L β = C * ∑ ω ∈ closedCocycles4D L, (Real.exp (-2 * β)) ^ ω.card := by
    rw [partitionFn4D, ← Finset.sum_fiberwise_of_maps_to (g := excitedPlaqs4D) hMap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hFiber : ∀ U ∈ Finset.univ.filter (fun U : Z2Config4D L => excitedPlaqs4D U = ω),
        boltzmannWeight4D β U = Real.exp (β * (Fintype.card (Plaq4D L) : ℝ)) * (Real.exp (-2 * β)) ^ ω.card := fun U hU => by
      rw [boltzmannWeight4D_eq_lowTemp, (Finset.mem_filter.mp hU).2]
    rw [Finset.sum_congr rfl hFiber, Finset.sum_const, nsmul_eq_mul, card_fiber_excitedPlaqs4D ω hω]; simp only [C]; ring
  rw [wilsonSurfaceExpect4D, hNum, hDen, mul_div_mul_left _ _ hCpos]

end BoxPoincare

/-! ### 3. Ambient `ℤ⁴` 3-Cubes & Exact Low-Temperature Cocycle Ratio on `[lo, lo + L]` -/

/-- Ambient 3-cube in `ℤ⁴`: `(σ, v)` where `σ : Fin 4` is the omitted axis and `v` is the base corner. -/
abbrev Cube3Z4 := Fin 4 × SiteZ4

/-- The ordered triple `(μ, ν, ρ)` of axes spanned by a 3-cube omitting direction `σ`. -/
def cube3Dirs : Fin 4 → Fin 4 × Fin 4 × Fin 4
  | ⟨0, _⟩ => (1, 2, 3) | ⟨1, _⟩ => (0, 2, 3) | ⟨2, _⟩ => (0, 1, 3) | ⟨3, _⟩ => (0, 1, 2)

lemma cube3Dirs_lt (σ : Fin 4) : (cube3Dirs σ).1 < (cube3Dirs σ).2.1 ∧ (cube3Dirs σ).2.1 < (cube3Dirs σ).2.2 := by
  fin_cases σ <;> decide

lemma cube3Dirs_ne_omit (σ : Fin 4) : (cube3Dirs σ).1 ≠ σ ∧ (cube3Dirs σ).2.1 ≠ σ ∧ (cube3Dirs σ).2.2 ≠ σ := by
  fin_cases σ <;> decide

/-- The 6 plaquette faces of an elementary 3-cube `c = (σ, v)` in `ℤ⁴`. -/
def cube3FacesZ4 (c : Cube3Z4) : Finset PlaqZ4 :=
  let μ := (cube3Dirs c.1).1; let ν := (cube3Dirs c.1).2.1; let ρ := (cube3Dirs c.1).2.2; let h := cube3Dirs_lt c.1
  {(⟨(μ, ν), h.1⟩, c.2), (⟨(μ, ν), h.1⟩, stepZ4 c.2 ρ),
   (⟨(μ, ρ), lt_trans h.1 h.2⟩, c.2), (⟨(μ, ρ), lt_trans h.1 h.2⟩, stepZ4 c.2 ν),
   (⟨(ν, ρ), h.2⟩, c.2), (⟨(ν, ρ), h.2⟩, stepZ4 c.2 μ)}

lemma card_cube3FacesZ4_le_six (c : Cube3Z4) : (cube3FacesZ4 c).card ≤ 6 := by
  unfold cube3FacesZ4
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))))))

/-- Mod-2 3-cube coboundary `d₂ ω (c) = ∑_{p ∈ ∂c} 1_{p ∈ ω}` in `ℤ⁴`. -/
def coboundaryZ4 (ω : Finset PlaqZ4) (c : Cube3Z4) : ZMod 2 :=
  ∑ p ∈ cube3FacesZ4 c, if p ∈ ω then (1 : ZMod 2) else 0

private lemma sum_six_distinct {α : Type*} [DecidableEq α] {f : α → ZMod 2} {a b c d e g : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hag : a ≠ g) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbg : b ≠ g) (hcd : c ≠ d) (hce : c ≠ e) (hcg : c ≠ g)
    (hde : d ≠ e) (hdg : d ≠ g) (heg : e ≠ g) :
    (∑ x ∈ ({a, b, c, d, e, g} : Finset α), f x) = f a + f b + f c + f d + f e + f g := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    hab, hac, had, hae, hag, hbc, hbd, hbe, hbg, hcd, hce, hcg, hde, hdg, heg, or_self, not_false_eq_true]; ring

lemma coboundaryZ4_eq_six_sum (ω : Finset PlaqZ4) (c : Cube3Z4) :
    let μ := (cube3Dirs c.1).1; let ν := (cube3Dirs c.1).2.1; let ρ := (cube3Dirs c.1).2.2
    let h := cube3Dirs_lt c.1
    coboundaryZ4 ω c =
      (if (⟨(μ, ν), h.1⟩, c.2) ∈ ω then (1 : ZMod 2) else 0) +
      (if (⟨(μ, ν), h.1⟩, stepZ4 c.2 ρ) ∈ ω then 1 else 0) +
      (if (⟨(μ, ρ), lt_trans h.1 h.2⟩, c.2) ∈ ω then 1 else 0) +
      (if (⟨(μ, ρ), lt_trans h.1 h.2⟩, stepZ4 c.2 ν) ∈ ω then 1 else 0) +
      (if (⟨(ν, ρ), h.2⟩, c.2) ∈ ω then 1 else 0) +
      (if (⟨(ν, ρ), h.2⟩, stepZ4 c.2 μ) ∈ ω then 1 else 0) := by
  rcases c with ⟨σ, v⟩
  have hDir : ∀ {a b c d : Fin 4} {h₁ : a < b} {h₂ : c < d} {u w : SiteZ4}, (a, b) ≠ (c, d) →
      ((⟨(a, b), h₁⟩, u) : PlaqZ4) ≠ (⟨(c, d), h₂⟩, w) := fun h hEq => h (congrArg (fun p : PlaqZ4 => p.1.1) hEq)
  have hStep : ∀ {d : DirPair4} {α : Fin 4}, ((d, v) : PlaqZ4) ≠ (d, stepZ4 v α) :=
    fun hEq => (stepZ4_ne_self v _).symm (congrArg Prod.snd hEq)
  unfold coboundaryZ4 cube3FacesZ4
  fin_cases σ <;> dsimp only [cube3Dirs] <;>
    exact sum_six_distinct hStep (hDir (by decide)) (hDir (by decide)) (hDir (by decide)) (hDir (by decide))
      (hDir (by decide)) (hDir (by decide)) (hDir (by decide)) (hDir (by decide))
      hStep (hDir (by decide)) (hDir (by decide)) (hDir (by decide)) (hDir (by decide)) hStep

lemma coboundaryZ4_disjoint_union {A B : Finset PlaqZ4} (h : Disjoint A B) (c : Cube3Z4) :
    coboundaryZ4 (A ∪ B) c = coboundaryZ4 A c + coboundaryZ4 B c := by
  simp only [coboundaryZ4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hA : p ∈ A <;> by_cases hB : p ∈ B
  · exact absurd hB (Finset.disjoint_left.mp h hA)
  · simp [hA, hB]
  · simp [hA, hB]
  · simp [hA, hB]

/-- A 3-cube `c` lies inside the box `[lo, lo + L]` iff all 6 of its faces lie in `[lo, lo + L]`. -/
def cube3InBox (lo : SiteZ4) (L : Fin 4 → ℕ) (c : Cube3Z4) : Prop :=
  cube3FacesZ4 c ⊆ shiftedBoxPlaqs lo L

/-- Explicit coordinate characterization of `cube3InBox lo L (σ, v)`. -/
lemma cube3InBox_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {c : Cube3Z4} :
    cube3InBox lo L c ↔
      (∀ α : Fin 4, lo α ≤ c.2 α) ∧
      c.2 c.1 ≤ lo c.1 + (L c.1 : ℤ) ∧
      (∀ α : Fin 4, α ≠ c.1 → c.2 α + 1 ≤ lo α + (L α : ℤ)) := by
  rcases c with ⟨σ, v⟩
  constructor
  · intro hSub
    have hMem : ∀ p ∈ cube3FacesZ4 (σ, v), ∀ α : Fin 4, lo α ≤ plaqLoZ4 p α ∧ plaqHiZ4 p α ≤ lo α + (L α : ℤ) :=
      fun p hp => mem_shiftedBoxPlaqs_iff.mp (hSub hp)
    fin_cases σ <;> dsimp only
    · have h1 := hMem (⟨(1, 2), by decide⟩, v) (by simp [cube3FacesZ4, cube3Dirs])
      have h2 := hMem (⟨(1, 3), by decide⟩, v) (by simp [cube3FacesZ4, cube3Dirs])
      refine ⟨fun α => by fin_cases α <;> [exact (h1 0).1; exact (h1 1).1; exact (h1 2).1; exact (h2 3).1],
        by simpa [plaqHiZ4] using (h1 0).2,
        fun α hne => by fin_cases α <;> simp at hne <;> [simpa [plaqHiZ4] using (h1 1).2; simpa [plaqHiZ4] using (h1 2).2; simpa [plaqHiZ4] using (h2 3).2]⟩
    · have h1 := hMem (⟨(0, 2), by decide⟩, v) (by simp [cube3FacesZ4, cube3Dirs])
      have h2 := hMem (⟨(0, 3), by decide⟩, v) (by simp [cube3FacesZ4, cube3Dirs])
      refine ⟨fun α => by fin_cases α <;> [exact (h1 0).1; exact (h1 1).1; exact (h1 2).1; exact (h2 3).1],
        by simpa [plaqHiZ4] using (h1 1).2,
        fun α hne => by fin_cases α <;> simp at hne <;> [simpa [plaqHiZ4] using (h1 0).2; simpa [plaqHiZ4] using (h1 2).2; simpa [plaqHiZ4] using (h2 3).2]⟩
    · have h1 := hMem (⟨(0, 1), by decide⟩, v) (by simp [cube3FacesZ4, cube3Dirs])
      have h2 := hMem (⟨(0, 3), by decide⟩, v) (by simp [cube3FacesZ4, cube3Dirs])
      refine ⟨fun α => by fin_cases α <;> [exact (h1 0).1; exact (h1 1).1; exact (h1 2).1; exact (h2 3).1],
        by simpa [plaqHiZ4] using (h1 2).2,
        fun α hne => by fin_cases α <;> simp at hne <;> [simpa [plaqHiZ4] using (h1 0).2; simpa [plaqHiZ4] using (h1 1).2; simpa [plaqHiZ4] using (h2 3).2]⟩
    · have h1 := hMem (⟨(0, 1), by decide⟩, v) (by simp [cube3FacesZ4, cube3Dirs])
      have h2 := hMem (⟨(0, 2), by decide⟩, v) (by simp [cube3FacesZ4, cube3Dirs])
      refine ⟨fun α => by fin_cases α <;> [exact (h1 0).1; exact (h1 1).1; exact (h2 2).1; exact (h1 3).1],
        by simpa [plaqHiZ4] using (h1 3).2,
        fun α hne => by fin_cases α <;> simp at hne <;> [simpa [plaqHiZ4] using (h1 0).2; simpa [plaqHiZ4] using (h1 1).2; simpa [plaqHiZ4] using (h2 2).2]⟩
  · rintro ⟨hLo, hOmit, hHi⟩ p hp
    fin_cases σ <;> dsimp only at hLo hOmit hHi ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hLo hOmit hHi ⊢ <;>
      simp only [cube3FacesZ4, cube3Dirs, Finset.mem_insert, Finset.mem_singleton] at hp <;>
      rw [mem_shiftedBoxPlaqs_iff] <;> intro α <;>
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases α <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp only [plaqLoZ4, plaqHiZ4, stepZ4, Function.update_self, Function.update_of_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true, or_self, or_true, true_or, ↓reduceIte] <;>
      (try exact ⟨hLo _, by linarith [hOmit]⟩) <;>
      have := hLo 0 <;> have := hLo 1 <;> have := hLo 2 <;> have := hLo 3 <;>
      have := fun h => hHi 0 h <;> have := fun h => hHi 1 h <;> have := fun h => hHi 2 h <;> have := fun h => hHi 3 h <;>
      omega

/-- All mod-2 closed excited-plaquette sets inside the shifted box `[lo, lo + L]`. -/
noncomputable def closedCocyclesInBox (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset (Finset PlaqZ4) := by
  classical exact (shiftedBoxPlaqs lo L).powerset.filter (fun ω => ∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 ω c = 0)

private lemma isClosed2Cocycle4D_iff_map (lo : SiteZ4) (L : Fin 4 → ℕ) (ω : Finset (Plaq4D L)) :
    IsClosed2Cocycle4D (indicator4D ω) ↔
      ∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 (ω.map (shiftedEmbedPlaq4D lo)) c = 0 := by
  have hStep : ∀ {v : Site4D L} {α : Fin 4} (h : (v α).1 < L α),
      stepZ4 (shiftSiteZ4 lo (embedSite4D v)) α = shiftSiteZ4 lo (embedSite4D (stepSite v α h)) := fun {v} {α} h => by
    funext ρ; by_cases hρ : ρ = α
    · subst hρ; simp [shiftSiteZ4, embedSite4D, stepSite, stepZ4]; ring
    · simp [shiftSiteZ4, embedSite4D, stepSite, stepZ4, hρ]
  have hEval : ∀ {μ ν : Fin 4} (hlt : μ < ν) (w : Site4D L) (hμ : (w μ).1 < L μ) (hν : (w ν).1 < L ν),
      (if ((⟨(μ, ν), hlt⟩, shiftSiteZ4 lo (embedSite4D w)) : PlaqZ4) ∈ ω.map (shiftedEmbedPlaq4D lo) then (1 : ZMod 2) else 0) =
        indicator4D ω ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩ := fun {μ} {ν} hlt w hμ hν => by
    change (if shiftedEmbedPlaq4D lo ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩ ∈ ω.map (shiftedEmbedPlaq4D lo) then (1 : ZMod 2) else 0) = _
    simp [indicator4D]
  have hSix : ∀ {σ : Fin 4} {μ ν ρ : Fin 4} (hDirs : cube3Dirs σ = (μ, ν, ρ)) (hμν : μ < ν) (hνρ : ν < ρ)
      (w : Site4D L) (hμ : (w μ).1 < L μ) (hν : (w ν).1 < L ν) (hρ : (w ρ).1 < L ρ),
      coboundaryZ4 (ω.map (shiftedEmbedPlaq4D lo)) (σ, shiftSiteZ4 lo (embedSite4D w)) =
        indicator4D ω ⟨μ, ν, ⟨w, hμν, hμ, hν⟩⟩ +
        indicator4D ω ⟨μ, ν, ⟨stepSite w ρ hρ, hμν, by simpa [stepSite, ne_of_lt (lt_trans hμν hνρ)] using hμ, by simpa [stepSite, ne_of_lt hνρ] using hν⟩⟩ +
        indicator4D ω ⟨μ, ρ, ⟨w, lt_trans hμν hνρ, hμ, hρ⟩⟩ +
        indicator4D ω ⟨μ, ρ, ⟨stepSite w ν hν, lt_trans hμν hνρ, by simpa [stepSite, ne_of_lt hμν] using hμ, by simpa [stepSite, ne_of_gt hνρ] using hρ⟩⟩ +
        indicator4D ω ⟨ν, ρ, ⟨w, hνρ, hν, hρ⟩⟩ +
        indicator4D ω ⟨ν, ρ, ⟨stepSite w μ hμ, hνρ, by simpa [stepSite, ne_of_gt hμν] using hν, by simpa [stepSite, ne_of_gt (lt_trans hμν hνρ)] using hρ⟩⟩ := by
    intro σ μ ν ρ hDirs hμν hνρ w hμ hν hρ
    rw [coboundaryZ4_eq_six_sum]; dsimp only
    have h1 : (cube3Dirs σ).1 = μ := congrArg Prod.fst hDirs
    have h2 : (cube3Dirs σ).2.1 = ν := congrArg (fun t => t.2.1) hDirs
    have h3 : (cube3Dirs σ).2.2 = ρ := congrArg (fun t => t.2.2) hDirs
    subst h1; subst h2; subst h3
    rw [hStep hρ, hStep hν, hStep hμ,
      hEval _ _ hμ hν,
      hEval _ _ (by simpa [stepSite, ne_of_lt (lt_trans hμν hνρ)] using hμ) (by simpa [stepSite, ne_of_lt hνρ] using hν),
      hEval _ _ hμ hρ,
      hEval _ _ (by simpa [stepSite, ne_of_lt hμν] using hμ) (by simpa [stepSite, ne_of_gt hνρ] using hρ),
      hEval _ _ hν hρ,
      hEval _ _ (by simpa [stepSite, ne_of_gt hμν] using hν) (by simpa [stepSite, ne_of_gt (lt_trans hμν hνρ)] using hρ)]
  constructor
  · intro hCl ⟨σ, v⟩ hc
    rw [cube3InBox_iff] at hc; rcases hc with ⟨hLo, hOmit, hHi⟩; dsimp only at hLo hOmit hHi
    let w : Site4D L := fun α => ⟨(v α - lo α).toNat, by
      have := hLo α
      by_cases hα : α = σ
      · subst hα; omega
      · have := hHi α hα; omega⟩
    have hw : shiftSiteZ4 lo (embedSite4D w) = v := funext fun α => by simp only [shiftSiteZ4, embedSite4D, w]; have := hLo α; omega
    have hLt : ∀ α : Fin 4, α ≠ σ → (w α).1 < L α := fun α hne => by simp only [w]; have := hLo α; have := hHi α hne; omega
    rw [← hw]; fin_cases σ <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
    · rw [hSix (σ := 0) rfl (by decide) (by decide) w (hLt 1 (by decide)) (hLt 2 (by decide)) (hLt 3 (by decide))]
      exact hCl (by decide) (by decide) w (hLt 1 (by decide)) (hLt 2 (by decide)) (hLt 3 (by decide))
    · rw [hSix (σ := 1) rfl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 2 (by decide)) (hLt 3 (by decide))]
      exact hCl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 2 (by decide)) (hLt 3 (by decide))
    · rw [hSix (σ := 2) rfl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 1 (by decide)) (hLt 3 (by decide))]
      exact hCl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 1 (by decide)) (hLt 3 (by decide))
    · rw [hSix (σ := 3) rfl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 1 (by decide)) (hLt 2 (by decide))]
      exact hCl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 1 (by decide)) (hLt 2 (by decide))
  · intro hZ μ ν ρ hμν hνρ v hμ hν hρ
    have hCube : ∀ σ : Fin 4, (cube3Dirs σ) = (μ, ν, ρ) →
        cube3InBox lo L (σ, shiftSiteZ4 lo (embedSite4D v)) := fun σ hEq => by
      rw [cube3InBox_iff]
      refine ⟨fun α => by simp [shiftSiteZ4, embedSite4D], by simp [shiftSiteZ4, embedSite4D]; have := (v σ).2; omega,
        fun α hne => by
          fin_cases σ <;> simp [cube3Dirs] at hEq <;> rcases hEq with ⟨rfl, rfl, rfl⟩ <;>
            fin_cases α <;> simp at hne <;> simp [shiftSiteZ4, embedSite4D] <;> omega⟩
    fin_cases μ <;> fin_cases ν <;> fin_cases ρ <;> dsimp only at * <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
      try (exfalso; revert hμν hνρ; decide)
    · rw [← hSix (σ := 3) rfl hμν hνρ v hμ hν hρ]; exact hZ _ (hCube 3 rfl)
    · rw [← hSix (σ := 2) rfl hμν hνρ v hμ hν hρ]; exact hZ _ (hCube 2 rfl)
    · rw [← hSix (σ := 1) rfl hμν hνρ v hμ hν hρ]; exact hZ _ (hCube 1 rfl)
    · rw [← hSix (σ := 0) rfl hμν hνρ v hμ hν hρ]; exact hZ _ (hCube 0 rfl)

/-- **Exact Ambient `ℤ⁴` Low-Temperature Cocycle Ratio:** Rewrites `wilsonRectBulkExpect lo L v₀ R T β`
for any box `[lo, lo + L]` containing `(v₀, R, T)` as an exact ratio of sums over
`closedCocyclesInBox lo L`. -/
theorem wilsonRectBulkExpect_eq_cocycle_ratio (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ)
    (hIn : RectInBox lo L v₀ R T) (β : ℝ) :
    wilsonRectBulkExpect lo L v₀ R T β =
      (∑ ω ∈ closedCocyclesInBox lo L,
        z2Spin (∑ _p ∈ ω ∩ rectPlaqAtZ4 v₀ R T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) /
      (∑ ω ∈ closedCocyclesInBox lo L, (Real.exp (-2 * β)) ^ ω.card) := by
  classical
  set A := shiftedRectPlaq4D (L := L) (v₀ 0 - lo 0).toNat (v₀ 1 - lo 1).toNat R T
    (by have := hIn.1; have := hIn.2.1; omega)
    (by have := hIn.2.2.1; have := hIn.2.2.2.1; omega)
    ⟨(v₀ 2 - lo 2).toNat, by have := hIn.2.2.2.2.1; have := hIn.2.2.2.2.2.1; omega⟩
    ⟨(v₀ 3 - lo 3).toNat, by have := hIn.2.2.2.2.2.2.1; have := hIn.2.2.2.2.2.2.2; omega⟩
  have hAmap : A.map (shiftedEmbedPlaq4D lo) = rectPlaqAtZ4 v₀ R T := shiftedRectPlaq4D_map_eq lo L v₀ R T hIn
  rw [wilsonRectBulkExpect, dif_pos hIn, wilsonSurfaceExpect4D_eq_cocycle_ratio]
  have hSumBij : ∀ (f : Finset PlaqZ4 → ℝ),
      (∑ ω ∈ closedCocycles4D L, f (ω.map (shiftedEmbedPlaq4D lo))) = ∑ ω ∈ closedCocyclesInBox lo L, f ω := fun f => by
    refine Finset.sum_bij (fun ω _ => ω.map (shiftedEmbedPlaq4D lo)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (isClosed2Cocycle4D_iff_map lo L ω).mp (Finset.mem_filter.mp hω).2⟩
      rw [shiftedBoxPlaqs_eq_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ ω)
    · intro ω₁ _ ω₂ _ hEq; ext p
      simpa [Finset.mem_map] using congrArg (fun S : Finset PlaqZ4 => shiftedEmbedPlaq4D lo p ∈ S) hEq
    · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hSub, hCl⟩
      let X : Finset (Plaq4D L) := Finset.univ.filter (fun p => shiftedEmbedPlaq4D lo p ∈ ω)
      have hMap : X.map (shiftedEmbedPlaq4D lo) = ω := by
        ext q; simp only [X, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by
          have hq' := Finset.mem_powerset.mp hSub hq; rw [shiftedBoxPlaqs_eq_map] at hq'
          rcases Finset.mem_map.mp hq' with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
      exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isClosed2Cocycle4D_iff_map lo L X).mpr (hMap.symm ▸ hCl)⟩, hMap⟩
  congr 1
  · rw [← hSumBij]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.card_map, ← hAmap, ← Finset.map_inter, Finset.sum_map]
  · rw [← hSumBij]
    refine Finset.sum_congr rfl fun ω _ => by rw [Finset.card_map]

end SymmetryPhysics.LatticeGauge.Z2Deconfinement
