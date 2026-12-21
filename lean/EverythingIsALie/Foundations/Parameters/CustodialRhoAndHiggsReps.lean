/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge

/-!
# Custodial `SU(2)_C`, the Veltman `ρ`-Parameter, Pell Classification of `ρ = 1` Higgs Reps, and Output-Side Predictivity

Derives from first principles the tree-level electroweak `ρ`-parameter for any finite collection of
complex and real `SU(2)_L × U(1)_Y` scalar multiplets, proves the exact Pell classification of all
automatic `ρ = 1` single-multiplet representations (`x² - 3 y² = 1`), establishes the doublet plus
triplet `ρ` ranges and Georgi–Machacek custodial restoration, and proves the output-side parameter
and prediction counts on `O_EW = (m_W², m_Z², cos²θ_W) ∈ Obs (3 + 0)`.

## Normalization Conventions
* **Complex multiplet `(I, Y)`** (`|D_μ Φ|²`, neutral VEV `⟨Φ⁰⟩ = v / √2`, `T₃ = -Y`):
  `Δ m_W² = (g² / 2) (I (I + 1) - Y²) v²`, `Δ (m_Z² cos²θ_W) = g² Y² v²`;
  SM doublet `(1/2, 1/2)` gives `m_W² = m_Z² cos²θ_W = g² v² / 4`.
* **Real `Y = 0` multiplet `(I ∈ ℕ, Y = 0)`** (`(1 / 2) (D_μ ξ)²`, neutral VEV `⟨ξ⁰⟩ = v_ξ`):
  `Δ m_W² = (g² / 2) I (I + 1) v_ξ²`, `Δ (m_Z² cos²θ_W) = 0`;
  real triplet `(1, 0)` gives `Δ m_W² = g² v_ξ²`.
* **Georgi–Machacek alignment** (`|⟨χ⁰⟩| = |⟨ξ⁰⟩|`): `v_χ² = 2 v_ξ²`, giving
  `m_W² = m_Z² cos²θ_W = (g² / 4) (v_H² + 8 v_ξ²)` and `ρ = 1`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace EverythingIsALie.Foundations
open EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 1. General Tree-Level Veltman `ρ`-Parameter Formula -/

/-- Complex `SU(2)_L × U(1)_Y` scalar multiplet (`twoI = 2 I`, `twoY = 2 Y`, `⟨Φ⁰⟩ = vev / √2`). -/
structure ComplexScalarRep where
  twoI : ℕ
  twoY : ℤ
  vev : ℝ

/-- Real `Y = 0` `SU(2)_L` scalar multiplet (`isospinNat = I ∈ ℕ`, `⟨ξ⁰⟩ = vev`). -/
structure RealScalarRep where
  isospinNat : ℕ
  vev : ℝ

def ComplexScalarRep.isospin (c : ComplexScalarRep) : ℝ := (c.twoI : ℝ) / 2
def ComplexScalarRep.hypercharge (c : ComplexScalarRep) : ℝ := (c.twoY : ℝ) / 2
/-- Existence of an electrically neutral component (`T₃ = -Y` is a weight of spin `I`). -/
def ComplexScalarRep.hasNeutral (c : ComplexScalarRep) : Prop :=
  c.twoY.natAbs ≤ c.twoI ∧ (c.twoI + c.twoY.natAbs) % 2 = 0
/-- Tree-level `Δ m_W² / g²` from a complex multiplet (`⟨Φ⁰⟩ = v / √2`). -/
def complexWCoeff (c : ComplexScalarRep) : ℝ :=
  (1 / 2 : ℝ) * (c.isospin * (c.isospin + 1) - c.hypercharge ^ 2) * c.vev ^ 2
/-- Tree-level `Δ (m_Z² cos²θ_W) / g²` from a complex multiplet. -/
def complexZCoeff (c : ComplexScalarRep) : ℝ := c.hypercharge ^ 2 * c.vev ^ 2
/-- Tree-level `Δ m_W² / g²` from a real `Y = 0` multiplet (`⟨ξ⁰⟩ = v_ξ`). -/
def realWCoeff (r : RealScalarRep) : ℝ :=
  (1 / 2 : ℝ) * ((r.isospinNat : ℝ) * ((r.isospinNat : ℝ) + 1)) * r.vev ^ 2
/-- Total tree-level `m_W² / g²`, `m_Z² cos²θ_W / g²`, and Veltman `ρ = m_W² / (m_Z² cos²θ_W)`. -/
def wMassCoeff (cs : List ComplexScalarRep) (rs : List RealScalarRep) : ℝ :=
  (cs.map complexWCoeff).sum + (rs.map realWCoeff).sum
def zCosSqMassCoeff (cs : List ComplexScalarRep) : ℝ := (cs.map complexZCoeff).sum
def veltmanRho (cs : List ComplexScalarRep) (rs : List RealScalarRep) : ℝ :=
  wMassCoeff cs rs / zCosSqMassCoeff cs

def smDoublet (v : ℝ) : ComplexScalarRep := ⟨1, 1, v⟩
def complexTriplet (v : ℝ) : ComplexScalarRep := ⟨2, 2, v⟩
def realTriplet (v : ℝ) : RealScalarRep := ⟨1, v⟩
def sevenPlet (v : ℝ) : ComplexScalarRep := ⟨6, 4, v⟩

/-- Every complex multiplet with a neutral component (and every real `Y = 0` multiplet)
contributes nonnegatively to `m_W²`. -/
theorem complexWCoeff_nonneg {c : ComplexScalarRep} (hn : c.hasNeutral) : 0 ≤ complexWCoeff c := by
  have hsqZ : c.twoY ^ 2 ≤ (c.twoI : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq c.twoY]; exact_mod_cast Nat.pow_le_pow_left hn.1 2
  have hsq : (c.twoY : ℝ) ^ 2 ≤ (c.twoI : ℝ) ^ 2 := by exact_mod_cast hsqZ
  have hdiff : 0 ≤ c.isospin * (c.isospin + 1) - c.hypercharge ^ 2 := by
    simp only [ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; nlinarith [Nat.cast_nonneg (α := ℝ) c.twoI]
  exact mul_nonneg (mul_nonneg (by norm_num) hdiff) (sq_nonneg _)

theorem realWCoeff_nonneg (r : RealScalarRep) : 0 ≤ realWCoeff r := by unfold realWCoeff; positivity

/-- Single-multiplet Veltman `ρ` formula: `ρ = (I (I + 1) - Y²) / (2 Y²)` for `v ≠ 0`. -/
theorem single_multiplet_veltmanRho {c : ComplexScalarRep} (hv : c.vev ≠ 0) :
    veltmanRho [c] [] =
      (c.isospin * (c.isospin + 1) - c.hypercharge ^ 2) / (2 * c.hypercharge ^ 2) := by
  simp only [veltmanRho, wMassCoeff, zCosSqMassCoeff, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, complexWCoeff, complexZCoeff]
  have hv2 : c.vev ^ 2 ≠ 0 := pow_ne_zero 2 hv
  by_cases hY : c.hypercharge = 0
  · simp [hY]
  · have hY2 : c.hypercharge ^ 2 ≠ 0 := pow_ne_zero 2 hY; field_simp [hv2, hY2]

/-- Standard Model doublet sanity check: neutral component exists, `m_W²/g² = m_Z²c_W²/g² = v²/4`,
and `ρ = 1` for `v ≠ 0`. -/
theorem smDoublet_rho_eq_one {v : ℝ} (hv : v ≠ 0) :
    (smDoublet v).hasNeutral ∧ wMassCoeff [smDoublet v] [] = v ^ 2 / 4 ∧
    zCosSqMassCoeff [smDoublet v] = v ^ 2 / 4 ∧ veltmanRho [smDoublet v] [] = 1 := by
  refine ⟨by simp [smDoublet, ComplexScalarRep.hasNeutral],
    by simp [wMassCoeff, complexWCoeff, smDoublet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; ring,
    by simp [zCosSqMassCoeff, complexZCoeff, smDoublet, ComplexScalarRep.hypercharge]; ring,
    by rw [single_multiplet_veltmanRho hv]; norm_num [smDoublet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]⟩

/-! ## 2. Exact Pell-Equation Classification of Automatic `ρ = 1` Higgs Representations -/

/-- Exact Pell criterion for a single complex multiplet with `v ≠ 0, Y ≠ 0`:
`ρ = 1 ↔ (2 I + 1)² - 3 (2 Y)² = 1`. -/
theorem single_multiplet_rho_eq_one_iff {c : ComplexScalarRep} (hv : c.vev ≠ 0) (hY : c.twoY ≠ 0) :
    veltmanRho [c] [] = 1 ↔ ((c.twoI : ℤ) + 1) ^ 2 - 3 * c.twoY ^ 2 = 1 := by
  rw [single_multiplet_veltmanRho hv]
  have hYR : (c.twoY : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hY
  have hden : 2 * c.hypercharge ^ 2 ≠ 0 := by simp only [ComplexScalarRep.hypercharge]; positivity
  rw [div_eq_one_iff_eq hden]
  have hreal : (c.isospin * (c.isospin + 1) - c.hypercharge ^ 2 = 2 * c.hypercharge ^ 2) ↔
      (((c.twoI : ℝ) + 1) ^ 2 - 3 * (c.twoY : ℝ) ^ 2 = 1) := by
    simp only [ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]
    constructor <;> intro h <;> linarith
  rw [hreal]; exact_mod_cast Iff.rfl

/-- Pell generator `(x_k, y_k)` starting at `(2, 1)` via `(2 + √3)^{k+1}`. -/
def pellPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | k + 1 => let p := pellPair k; (2 * p.1 + 3 * p.2, p.1 + 2 * p.2)

/-- The `k`-th automatic `ρ = 1` complex Higgs multiplet generated by `pellPair k`. -/
def pellHiggsRep (k : ℕ) (v : ℝ) : ComplexScalarRep := ⟨(pellPair k).1 - 1, ((pellPair k).2 : ℤ), v⟩

/-- Core invariants of `pellPair k`: `x² = 3 y² + 1`, `1 ≤ y < x`, and `(x - 1 + y) % 2 = 0`. -/
theorem pellPair_spec (k : ℕ) :
    (pellPair k).1 ^ 2 = 3 * (pellPair k).2 ^ 2 + 1 ∧ 1 ≤ (pellPair k).2 ∧
    (pellPair k).2 < (pellPair k).1 ∧ ((pellPair k).1 - 1 + (pellPair k).2) % 2 = 0 := by
  have hcore : ∀ n, (pellPair n).1 ^ 2 = 3 * (pellPair n).2 ^ 2 + 1 ∧
      1 ≤ (pellPair n).2 ∧ (pellPair n).2 < (pellPair n).1 := by
    intro n; induction n with
    | zero => decide
    | succ n ih =>
        rcases ih with ⟨hp, hy, hyx⟩
        exact ⟨by dsimp [pellPair]; zify at hp ⊢; linear_combination hp,
          by dsimp [pellPair]; omega, by dsimp [pellPair]; omega⟩
  rcases hcore k with ⟨hp, hy, hyx⟩
  refine ⟨hp, hy, hyx, ?_⟩
  have hmod : (pellPair k).1 ^ 2 % 2 = (3 * (pellPair k).2 ^ 2 + 1) % 2 := congrArg (· % 2) hp
  rcases Nat.mod_two_eq_zero_or_one (pellPair k).1 with hx0 | hx0 <;>
    rcases Nat.mod_two_eq_zero_or_one (pellPair k).2 with hy0 | hy0 <;>
    simp [pow_two, Nat.mul_mod, Nat.add_mod, hx0, hy0] at hmod <;> omega

/-- `pellPair` is strictly increasing in its first coordinate (infinitely many distinct reps). -/
theorem pellPair_fst_strictMono : StrictMono (fun k => (pellPair k).1) :=
  strictMono_nat_of_lt_succ fun k => by have ⟨_, hy, hyx, _⟩ := pellPair_spec k; dsimp [pellPair]; omega

/-- **Complete Pell Classification for `x² = 3 y² + 1`:** every positive-integer solution `(x, y)`
equals `pellPair k` for a unique `k : ℕ`. -/
theorem pell_nat_solution_iff {x y : ℕ} (hy : 0 < y) :
    x ^ 2 = 3 * y ^ 2 + 1 ↔ ∃ k, pellPair k = (x, y) := by
  constructor
  · induction y using Nat.strong_induction_on generalizing x with
    | h y ih =>
      intro hp
      by_cases hy1 : y = 1
      · subst hy1; have hx2 : x = 2 := by nlinarith
        exact ⟨0, by simp [pellPair, hx2]⟩
      · have hy2 : 2 ≤ y := by omega
        have hxy : y < x := by nlinarith
        have hx2y : x < 2 * y := by nlinarith
        have h3y2x : 3 * y < 2 * x := by nlinarith
        set x' : ℕ := 2 * x - 3 * y; set y' : ℕ := 2 * y - x
        have hp' : x' ^ 2 = 3 * y' ^ 2 + 1 := by
          dsimp only [x', y']
          zify [show 3 * y ≤ 2 * x by omega, show x ≤ 2 * y by omega] at hp ⊢; linear_combination hp
        obtain ⟨k, hk⟩ := ih y' (by omega) (by omega) hp'
        exact ⟨k + 1, by simp only [pellPair, hk]; ext <;> dsimp [x', y'] <;> omega⟩
  · rintro ⟨k, hk⟩; have h := (pellPair_spec k).1; rw [hk] at h; exact h

/-- **Infinite Family of Automatic `ρ = 1` Higgs Representations:** every `pellHiggsRep k v`
has a neutral component, positive hypercharge, and `ρ = 1` for every `v ≠ 0`. -/
theorem pellHiggsRep_automatic_rho_one (k : ℕ) {v : ℝ} (hv : v ≠ 0) :
    (pellHiggsRep k v).hasNeutral ∧ (pellHiggsRep k v).twoY ≠ 0 ∧
    veltmanRho [pellHiggsRep k v] [] = 1 := by
  have ⟨hp, hy, hyx, hpar⟩ := pellPair_spec k
  have hY : (pellHiggsRep k v).twoY ≠ 0 := by simp only [pellHiggsRep]; omega
  refine ⟨⟨by simp only [pellHiggsRep, Int.natAbs_natCast]; omega,
           by simpa [pellHiggsRep] using hpar⟩, hY, ?_⟩
  rw [single_multiplet_rho_eq_one_iff hv hY]
  simp only [pellHiggsRep]; zify [show 1 ≤ (pellPair k).1 by omega] at hp ⊢; linarith

/-- First three automatic `ρ = 1` Higgs reps: SM doublet, 7-plet `(I = 3, Y = 2)`, and 26-plet. -/
theorem pellHiggsRep_first_three (v : ℝ) :
    pellHiggsRep 0 v = smDoublet v ∧ pellHiggsRep 1 v = sevenPlet v ∧
    pellHiggsRep 2 v = ⟨25, 15, v⟩ := ⟨rfl, rfl, rfl⟩

/-- **Exact Classification Theorem for Single-Multiplet `ρ = 1`:** a complex multiplet `(twoI, twoY)`
with `v ≠ 0, twoY ≠ 0` has automatic `ρ = 1` iff `(twoI + 1, |twoY|) = pellPair k` for some `k`. -/
theorem single_multiplet_rho_eq_one_classification {c : ComplexScalarRep}
    (hv : c.vev ≠ 0) (hY : c.twoY ≠ 0) :
    veltmanRho [c] [] = 1 ↔ ∃ k, pellPair k = (c.twoI + 1, c.twoY.natAbs) := by
  rw [single_multiplet_rho_eq_one_iff hv hY, ← pell_nat_solution_iff (Int.natAbs_pos.mpr hY)]
  constructor <;> intro h
  · zify; rw [sq_abs]; linarith
  · zify at h; rw [sq_abs] at h; linarith

/-- **Exhaustive Small-Representation Uniqueness (`dim = 2 I + 1 ≤ 25`):** among all nontrivial
complex `SU(2)_L × U(1)_Y` representations with `twoI ≤ 24`, the ONLY ones with automatic `ρ = 1`
are the SM doublet `(I = 1/2, |Y| = 1/2)` and the 7-plet `(I = 3, |Y| = 2)`. -/
theorem small_rep_rho_eq_one_unique {c : ComplexScalarRep}
    (hv : c.vev ≠ 0) (hY : c.twoY ≠ 0) (hsmall : c.twoI ≤ 24) :
    veltmanRho [c] [] = 1 ↔
      (c.twoI = 1 ∧ c.twoY.natAbs = 1) ∨ (c.twoI = 6 ∧ c.twoY.natAbs = 4) := by
  rw [single_multiplet_rho_eq_one_classification hv hY]
  constructor
  · rintro ⟨k, hk⟩
    match k with
    | 0 => left; simp [pellPair] at hk; omega
    | 1 => right; simp [pellPair] at hk; omega
    | k + 2 =>
      have hge : (pellPair 2).1 ≤ (pellPair (k + 2)).1 := pellPair_fst_strictMono.monotone (Nat.le_add_left 2 k)
      have h26 : (pellPair 2).1 = 26 := rfl
      have hfst : (pellPair (k + 2)).1 = c.twoI + 1 := congrArg Prod.fst hk; omega
  · rintro (⟨hI, hYa⟩ | ⟨hI, hYa⟩)
    · exact ⟨0, by simp [pellPair, hI, hYa]⟩
    · exact ⟨1, by simp [pellPair, hI, hYa]⟩

/-- Explicit non-custodial `ρ` values for triplet `(1/2)` and quartets `(7, 1/3)`, and proof that
no triplet, quartet, quintet, or sextet (`2 ≤ twoI ≤ 5`) yields `ρ = 1`. -/
theorem triplet_quartet_quintet_sextet_rho {v : ℝ} (hv : v ≠ 0) :
    veltmanRho [⟨2, 2, v⟩] [] = 1 / 2 ∧ veltmanRho [⟨3, 1, v⟩] [] = 7 ∧
    veltmanRho [⟨3, 3, v⟩] [] = 1 / 3 ∧
    (∀ c : ComplexScalarRep, c.vev ≠ 0 → c.twoY ≠ 0 → 2 ≤ c.twoI → c.twoI ≤ 5 → veltmanRho [c] [] ≠ 1) := by
  refine ⟨?_, ?_, ?_, fun c hvc hYc hlo hhi hrho => by
    have h := (small_rep_rho_eq_one_unique hvc hYc (by omega)).mp hrho; omega⟩ <;>
    (rw [single_multiplet_veltmanRho hv]; norm_num [ComplexScalarRep.isospin, ComplexScalarRep.hypercharge])

/-! ## 3. Doublet + Triplet Ranges and Georgi–Machacek Custodial Restoration -/

/-- Exact `ρ` formula for SM doublet + complex triplet `(I = 1, Y = 1)`. -/
theorem doublet_complexTriplet_rho (v_H v_χ : ℝ) :
    veltmanRho [smDoublet v_H, complexTriplet v_χ] [] = (v_H ^ 2 + 2 * v_χ ^ 2) / (v_H ^ 2 + 4 * v_χ ^ 2) := by
  have hw : wMassCoeff [smDoublet v_H, complexTriplet v_χ] [] = (v_H ^ 2 + 2 * v_χ ^ 2) / 4 := by
    simp [wMassCoeff, complexWCoeff, smDoublet, complexTriplet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; ring
  have hz : zCosSqMassCoeff [smDoublet v_H, complexTriplet v_χ] = (v_H ^ 2 + 4 * v_χ ^ 2) / 4 := by
    simp [zCosSqMassCoeff, complexZCoeff, smDoublet, complexTriplet, ComplexScalarRep.hypercharge]; ring
  rw [veltmanRho, hw, hz, div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]

/-- **Doublet + Complex Triplet Range Theorem:** for `v_H ≠ 0`, `ρ ∈ (1/2, 1]` with `ρ < 1`
whenever `v_χ ≠ 0`, and every value in `(1/2, 1]` is realized. -/
theorem doublet_complexTriplet_range :
    (∀ v_H v_χ : ℝ, v_H ≠ 0 → 1 / 2 < veltmanRho [smDoublet v_H, complexTriplet v_χ] [] ∧
      veltmanRho [smDoublet v_H, complexTriplet v_χ] [] ≤ 1 ∧
      (v_χ ≠ 0 → veltmanRho [smDoublet v_H, complexTriplet v_χ] [] < 1)) ∧
    (∀ r : ℝ, 1 / 2 < r → r ≤ 1 → ∃ v_χ : ℝ, veltmanRho [smDoublet 1, complexTriplet v_χ] [] = r) := by
  constructor
  · intro v_H v_χ hvH; rw [doublet_complexTriplet_rho]; have hden : 0 < v_H ^ 2 + 4 * v_χ ^ 2 := by positivity
    exact ⟨(lt_div_iff₀ hden).mpr (by nlinarith [sq_pos_of_ne_zero hvH]),
           (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg v_χ]),
           fun hvχ => (div_lt_iff₀ hden).mpr (by nlinarith [sq_pos_of_ne_zero hvχ])⟩
  · intro r hlo hhi; have h4r : 0 < 4 * r - 2 := by linarith
    refine ⟨Real.sqrt ((1 - r) / (4 * r - 2)), ?_⟩
    rw [doublet_complexTriplet_rho, Real.sq_sqrt (div_nonneg (by linarith) h4r.le)]
    have hnum : (1 : ℝ) ^ 2 + 2 * ((1 - r) / (4 * r - 2)) = (2 * r) / (4 * r - 2) := by
      rw [one_pow, ← mul_div_assoc, one_add_div h4r.ne']; ring
    have hden : (1 : ℝ) ^ 2 + 4 * ((1 - r) / (4 * r - 2)) = 2 / (4 * r - 2) := by
      rw [one_pow, ← mul_div_assoc, one_add_div h4r.ne']; ring
    rw [hnum, hden, div_div_div_cancel_right₀ h4r.ne']; ring

/-- Exact `ρ` formula for SM doublet + real triplet `(I = 1, Y = 0)`. -/
theorem doublet_realTriplet_rho (v_H v_ξ : ℝ) :
    veltmanRho [smDoublet v_H] [realTriplet v_ξ] = (v_H ^ 2 + 4 * v_ξ ^ 2) / v_H ^ 2 := by
  have hw : wMassCoeff [smDoublet v_H] [realTriplet v_ξ] = (v_H ^ 2 + 4 * v_ξ ^ 2) / 4 := by
    simp [wMassCoeff, complexWCoeff, realWCoeff, smDoublet, realTriplet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; ring
  have hz : zCosSqMassCoeff [smDoublet v_H] = v_H ^ 2 / 4 := by
    simp [zCosSqMassCoeff, complexZCoeff, smDoublet, ComplexScalarRep.hypercharge]; ring
  rw [veltmanRho, hw, hz, div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]

/-- **Doublet + Real Triplet Range Theorem:** for `v_H ≠ 0`, `ρ ∈ [1, ∞)` with `1 < ρ` whenever
`v_ξ ≠ 0`, and every value in `[1, ∞)` is realized. -/
theorem doublet_realTriplet_range :
    (∀ v_H v_ξ : ℝ, v_H ≠ 0 → 1 ≤ veltmanRho [smDoublet v_H] [realTriplet v_ξ] ∧
      (v_ξ ≠ 0 → 1 < veltmanRho [smDoublet v_H] [realTriplet v_ξ])) ∧
    (∀ r : ℝ, 1 ≤ r → ∃ v_ξ : ℝ, veltmanRho [smDoublet 1] [realTriplet v_ξ] = r) := by
  constructor
  · intro v_H v_ξ hvH; rw [doublet_realTriplet_rho]; have hden : 0 < v_H ^ 2 := sq_pos_of_ne_zero hvH
    exact ⟨(le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg v_ξ]),
           fun hvξ => (lt_div_iff₀ hden).mpr (by nlinarith [sq_pos_of_ne_zero hvξ])⟩
  · intro r hr; exact ⟨Real.sqrt ((r - 1) / 4), by rw [doublet_realTriplet_rho, Real.sq_sqrt (by linarith)]; ring⟩

/-- **Georgi–Machacek Custodial Restoration:** `ρ = (v_H² + 2 v_χ² + 4 v_ξ²) / (v_H² + 4 v_χ²)`,
so `ρ = 1 ↔ v_χ² = 2 v_ξ²` (`|⟨χ⁰⟩| = |⟨ξ⁰⟩|`), with effective mass-squared coeff `(v_H² + 8 v_ξ²) / 4`. -/
theorem georgiMachacek_custodial_restoration (v_H v_χ v_ξ : ℝ) :
    veltmanRho [smDoublet v_H, complexTriplet v_χ] [realTriplet v_ξ] =
      (v_H ^ 2 + 2 * v_χ ^ 2 + 4 * v_ξ ^ 2) / (v_H ^ 2 + 4 * v_χ ^ 2) ∧
    (v_H ^ 2 + 4 * v_χ ^ 2 ≠ 0 →
      (veltmanRho [smDoublet v_H, complexTriplet v_χ] [realTriplet v_ξ] = 1 ↔ v_χ ^ 2 = 2 * v_ξ ^ 2)) ∧
    (v_χ ^ 2 = 2 * v_ξ ^ 2 →
      wMassCoeff [smDoublet v_H, complexTriplet v_χ] [realTriplet v_ξ] = (v_H ^ 2 + 8 * v_ξ ^ 2) / 4 ∧
      zCosSqMassCoeff [smDoublet v_H, complexTriplet v_χ] = (v_H ^ 2 + 8 * v_ξ ^ 2) / 4) := by
  have hw : wMassCoeff [smDoublet v_H, complexTriplet v_χ] [realTriplet v_ξ] = (v_H ^ 2 + 2 * v_χ ^ 2 + 4 * v_ξ ^ 2) / 4 := by
    simp [wMassCoeff, complexWCoeff, realWCoeff, smDoublet, complexTriplet, realTriplet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; ring
  have hz : zCosSqMassCoeff [smDoublet v_H, complexTriplet v_χ] = (v_H ^ 2 + 4 * v_χ ^ 2) / 4 := by
    simp [zCosSqMassCoeff, complexZCoeff, smDoublet, complexTriplet, ComplexScalarRep.hypercharge]; ring
  have hrho : veltmanRho [smDoublet v_H, complexTriplet v_χ] [realTriplet v_ξ] = (v_H ^ 2 + 2 * v_χ ^ 2 + 4 * v_ξ ^ 2) / (v_H ^ 2 + 4 * v_χ ^ 2) := by
    rw [veltmanRho, hw, hz, div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]
  refine ⟨hrho, fun hden => ?_, fun halign => ⟨by rw [hw, halign]; ring, by rw [hz, halign]; ring⟩⟩
  rw [hrho, div_eq_one_iff_eq hden]; constructor <;> intro h <;> linarith

/-! ## 4. Output-Side Parameter and Prediction Counts on `O_EW = (m_W², m_Z², cos²θ_W)` -/

private abbrev proj3 (i : Fin 3) : Obs 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
private lemma isOpen_ew3 : IsOpen ({y : Obs 3 | 0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ y 2 < 1}) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter <|
  (isOpen_lt continuous_const (continuous_apply 1)).inter <|
  (isOpen_lt continuous_const (continuous_apply 2)).inter (isOpen_lt (continuous_apply 2) continuous_const)
private lemma tested_counts_add_zero {α : Type*} {m r : ℕ} {f : α → Obs (m + 0)} {D : Set α}
    (hf : paramsOn f D = r) : testedPredictionsOn m 0 f D = m - r := by
  have ht : testedParamsOn m 0 f D = r := by
    have hproj : testedProj m 0 = id := by funext y i; rfl
    simpa [testedParamsOn, hproj] using hf
  exact (futurePredictionsOn_eq_of_exact hf ht).1
private lemma one_add_gp_sq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    0 < Real.sqrt ((1 - c) / c) ∧ 1 ^ 2 + Real.sqrt ((1 - c) / c) ^ 2 = 1 / c :=
  ⟨Real.sqrt_pos.mpr (div_pos (by linarith) hc0),
   by rw [Real.sq_sqrt (div_nonneg (by linarith) hc0.le), one_pow, one_add_div hc0.ne']; ring⟩

/-- Electroweak boson observable triplet `O_EW = (m_W², m_Z², cos²θ_W) ∈ Obs (3 + 0)`. -/
def ewBosonObs (g gp : ℝ) (cs : List ComplexScalarRep) (rs : List RealScalarRep) : Obs (3 + 0) :=
  ![g ^ 2 * wMassCoeff cs rs, (g ^ 2 + gp ^ 2) * zCosSqMassCoeff cs, g ^ 2 / (g ^ 2 + gp ^ 2)]
/-- Universal custodial surface `m_W² - m_Z² cos²θ_W = 0` on `O_EW`. -/
def custodialConstraint (y : Obs 3) : Fin 1 → ℝ := ![y 0 - y 1 * y 2]
def D_EW3 : Set (Fin 3 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2}
def D_EW4 : Set (Fin 4 → ℝ) := {x | 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3}
def smDoubletObsMap (x : Fin 3 → ℝ) : Obs (3 + 0) := ewBosonObs (x 0) (x 1) [smDoublet (x 2)] []
def sevenPletObsMap (x : Fin 3 → ℝ) : Obs (3 + 0) := ewBosonObs (x 0) (x 1) [sevenPlet (x 2)] []
def gmAlignedObsMap (x : Fin 4 → ℝ) : Obs (3 + 0) :=
  ewBosonObs (x 0) (x 1) [smDoublet (x 2), complexTriplet (Real.sqrt 2 * x 3)] [realTriplet (x 3)]
def doubletComplexTripletObsMap (x : Fin 4 → ℝ) : Obs (3 + 0) :=
  ewBosonObs (x 0) (x 1) [smDoublet (x 2), complexTriplet (x 3)] []
def doubletRealTripletObsMap (x : Fin 4 → ℝ) : Obs (3 + 0) :=
  ewBosonObs (x 0) (x 1) [smDoublet (x 2)] [realTriplet (x 3)]

private lemma ewBosonObs_unit_g {y : Obs 3} {cs : List ComplexScalarRep} {rs : List RealScalarRep}
    (hc0 : 0 < y 2) (hc1 : y 2 < 1) (hw : wMassCoeff cs rs = y 0) (hz : zCosSqMassCoeff cs = y 1 * y 2) :
    ewBosonObs 1 (Real.sqrt ((1 - y 2) / y 2)) cs rs = y := by
  have ⟨_, h1gp⟩ := one_add_gp_sq hc0 hc1
  funext i; fin_cases i
  · change 1 ^ 2 * wMassCoeff cs rs = y 0; rw [hw]; ring
  · change (1 ^ 2 + Real.sqrt ((1 - y 2) / y 2) ^ 2) * zCosSqMassCoeff cs = y 1
    rw [h1gp, hz]; field_simp [hc0.ne']
  · change 1 ^ 2 / (1 ^ 2 + Real.sqrt ((1 - y 2) / y 2) ^ 2) = y 2; rw [h1gp]; field_simp [hc0.ne']

private lemma unconstrained_counts_of_nhds {α : Type*} {f : α → Obs (3 + 0)} {D : Set α}
    {y₀ : Obs 3} (hmem : f '' D ∈ 𝓝 y₀) :
    paramsOn f D = 3 ∧ predictionsOn f D = 0 ∧ testedPredictionsOn 3 0 f D = 0 ∧ volume (f '' D) ≠ 0 := by
  have hPar : paramsOn f D = 3 := paramDim_eq_of_mem_nhds hmem
  exact ⟨hPar, by unfold predictionsOn; omega, tested_counts_add_zero hPar,
    (Measure.measure_pos_of_mem_nhds volume hmem).ne'⟩

/-- Exact custodial constraint `m_W² = m_Z² cos²θ_W` on `smDoubletObsMap`. -/
theorem smDoubletObsMap_custodial {x : Fin 3 → ℝ} (hx : x ∈ D_EW3) :
    custodialConstraint (smDoubletObsMap x) = 0 := by
  have hg2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by linarith [sq_pos_of_pos hx.1, sq_pos_of_pos hx.2.1]
  have hsm := smDoublet_rho_eq_one hx.2.2.ne'
  funext i; fin_cases i
  change x 0 ^ 2 * wMassCoeff [smDoublet (x 2)] [] -
    ((x 0 ^ 2 + x 1 ^ 2) * zCosSqMassCoeff [smDoublet (x 2)]) * (x 0 ^ 2 / (x 0 ^ 2 + x 1 ^ 2)) = 0
  rw [hsm.2.1, hsm.2.2.1]; field_simp [hg2]; ring

/-- **SM Doublet Output-Side Theorem:** 3 Lagrangian inputs `(g, g', v_H)` give `paramsOn = 2`,
`predictionsOn = 1` (`testedPredictionsOn = 1`), and `volume = 0` on `O_EW = (m_W², m_Z², cos²θ_W)`. -/
theorem smDoublet_exact_params_and_volume :
    paramsOn smDoubletObsMap D_EW3 = 2 ∧ predictionsOn smDoubletObsMap D_EW3 = 1 ∧
    testedPredictionsOn 3 0 smDoubletObsMap D_EW3 = 1 ∧ volume (smDoubletObsMap '' D_EW3) = 0 := by
  have hCD : ContDiff ℝ 1 custodialConstraint := contDiff_pi.mpr fun i => by
    fin_cases i; exact (proj3 0).contDiff.sub ((proj3 1).contDiff.mul (proj3 2).contDiff)
  have hreg : ∀ y ∈ smDoubletObsMap '' D_EW3, (fderiv ℝ custodialConstraint y).range = ⊤ := fun y _ => by
    let L0 : Obs 3 →L[ℝ] ℝ := proj3 0 - y 2 • proj3 1 - y 1 • proj3 2
    have hF0 : HasFDerivAt (fun z : Obs 3 => custodialConstraint z 0) L0 y := by
      have h := ((proj3 0).hasFDerivAt (x := y)).sub
        (((proj3 1).hasFDerivAt (x := y)).mul ((proj3 2).hasFDerivAt (x := y)))
      refine Eq.mp (congrArg (fun M => HasFDerivAt (fun z : Obs 3 => custodialConstraint z 0) M y) ?_) h
      ext v; simp [L0, proj3]; ring
    exact fderiv_range_eq_top_of_partial_det_ne_zero (L := ContinuousLinearMap.pi fun _ : Fin 1 => L0)
      (hasFDerivAt_pi.mpr fun i => by fin_cases i; exact hF0) (fun _ => 0) (by simp [L0, proj3])
  let π : Obs 3 → Obs 2 := fun y i => y (![(1 : Fin 3), 2] i)
  let U : Set (Obs 2) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 1 < 1}
  have hOpenU : IsOpen U := (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt (continuous_apply 1) continuous_const)
  have hsub : U ⊆ π '' (smDoubletObsMap '' D_EW3) := fun z ⟨hmZ, hc0, hc1⟩ => by
    set gp := Real.sqrt ((1 - z 1) / z 1); set v := Real.sqrt (4 * z 0 * z 1)
    have ⟨hgp, h1gp⟩ := one_add_gp_sq hc0 hc1
    have hv : 0 < v := Real.sqrt_pos.mpr (by positivity)
    refine ⟨smDoubletObsMap ![1, gp, v], ⟨![1, gp, v], ⟨by norm_num, hgp, hv⟩, rfl⟩, funext fun i => ?_⟩
    fin_cases i
    · change (1 ^ 2 + gp ^ 2) * zCosSqMassCoeff [smDoublet v] = z 0
      rw [(smDoublet_rho_eq_one hv.ne').2.2.1, h1gp, Real.sq_sqrt (by positivity)]; field_simp [hc0.ne']
    · change 1 ^ 2 / (1 ^ 2 + gp ^ 2) = z 1; rw [h1gp]; field_simp [hc0.ne']
  have ⟨hPar, hPred, hVol⟩ := paramDim_and_volume_of_regular_zeros_and_proj_nhds
    (smDoubletObsMap '' D_EW3) (k := 1) (by decide) (by decide) hCD
    (by rintro _ ⟨x, hx, rfl⟩; exact smDoubletObsMap_custodial hx) hreg π
    (differentiable_pi.mpr fun i => (proj3 (![(1 : Fin 3), 2] i)).differentiable)
    (Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num : (![1, 1 / 2] : Obs 2) ∈ U)) hsub)
  exact ⟨hPar, hPred, tested_counts_add_zero hPar, hVol⟩

/-- The custodial 7-plet and aligned Georgi–Machacek models sweep out the exact same observable
surface in `O_EW = (m_W², m_Z², cos²θ_W)` as the SM doublet. -/
theorem sevenPlet_and_gmAligned_image_eq_smDoublet :
    sevenPletObsMap '' D_EW3 = smDoubletObsMap '' D_EW3 ∧
    gmAlignedObsMap '' D_EW4 = smDoubletObsMap '' D_EW3 := by
  have h7w : ∀ v : ℝ, wMassCoeff [sevenPlet v] [] = (4 * v) ^ 2 / 4 := fun v => by
    simp [wMassCoeff, complexWCoeff, sevenPlet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; ring
  have h7z : ∀ v : ℝ, zCosSqMassCoeff [sevenPlet v] = (4 * v) ^ 2 / 4 := fun v => by
    simp [zCosSqMassCoeff, complexZCoeff, sevenPlet, ComplexScalarRep.hypercharge]; ring
  constructor
  · ext y; constructor
    · rintro ⟨x, ⟨hg, hgp, hv⟩, rfl⟩
      have hsm := smDoublet_rho_eq_one (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hv.ne')
      exact ⟨![x 0, x 1, 4 * x 2], ⟨hg, hgp, mul_pos (by norm_num) hv⟩, by
        simp only [smDoubletObsMap, sevenPletObsMap, ewBosonObs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hsm.2.1, hsm.2.2.1, h7w, h7z]⟩
    · rintro ⟨x, ⟨hg, hgp, hv⟩, rfl⟩
      have hsm := smDoublet_rho_eq_one hv.ne'
      have h4 : 4 * (x 2 / 4) = x 2 := by ring
      exact ⟨![x 0, x 1, x 2 / 4], ⟨hg, hgp, div_pos hv (by norm_num)⟩, by
        simp only [smDoubletObsMap, sevenPletObsMap, ewBosonObs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, h7w, h7z, hsm.2.1, hsm.2.2.1, h4]⟩
  · ext y; constructor
    · rintro ⟨x, ⟨hg, hgp, hvH, hvξ⟩, rfl⟩
      set v := Real.sqrt (x 2 ^ 2 + 8 * x 3 ^ 2)
      have hvpos : 0 < v := Real.sqrt_pos.mpr (by positivity)
      have hvsq : v ^ 2 = x 2 ^ 2 + 8 * x 3 ^ 2 := Real.sq_sqrt (by positivity)
      have hgm := (georgiMachacek_custodial_restoration (x 2) (Real.sqrt 2 * x 3) (x 3)).2.2
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)])
      have hsm := smDoublet_rho_eq_one hvpos.ne'
      exact ⟨![x 0, x 1, v], ⟨hg, hgp, hvpos⟩, by
        simp only [smDoubletObsMap, gmAlignedObsMap, ewBosonObs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hsm.2.1, hsm.2.2.1, hgm.1, hgm.2, hvsq]⟩
    · rintro ⟨x, ⟨hg, hgp, hv⟩, rfl⟩
      set vH := x 2 / Real.sqrt 2; set vξ := x 2 / 4
      have hgm := (georgiMachacek_custodial_restoration vH (Real.sqrt 2 * vξ) vξ).2.2
        (by rw [mul_pow, Real.sq_sqrt (by norm_num)])
      have hveff : vH ^ 2 + 8 * vξ ^ 2 = x 2 ^ 2 := by
        simp only [vH, vξ, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      have hsm := smDoublet_rho_eq_one hv.ne'
      exact ⟨![x 0, x 1, vH, vξ], ⟨hg, hgp, div_pos hv (Real.sqrt_pos.mpr (by norm_num)),
        div_pos hv (by norm_num)⟩, by
        simp only [smDoubletObsMap, gmAlignedObsMap, ewBosonObs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, hgm.1, hgm.2, hsm.2.1, hsm.2.2.1, hveff]⟩

/-- **7-plet & Aligned Georgi–Machacek Output-Side Theorem:** both preserve `paramsOn = 2`,
`predictionsOn = 1`, `testedPredictionsOn = 1`, and `volume = 0` on `O_EW`. -/
theorem sevenPlet_and_gmAligned_exact_params_and_volume :
    (paramsOn sevenPletObsMap D_EW3 = 2 ∧ predictionsOn sevenPletObsMap D_EW3 = 1 ∧
      testedPredictionsOn 3 0 sevenPletObsMap D_EW3 = 1 ∧ volume (sevenPletObsMap '' D_EW3) = 0) ∧
    (paramsOn gmAlignedObsMap D_EW4 = 2 ∧ predictionsOn gmAlignedObsMap D_EW4 = 1 ∧
      testedPredictionsOn 3 0 gmAlignedObsMap D_EW4 = 1 ∧ volume (gmAlignedObsMap '' D_EW4) = 0) := by
  have ⟨h7, hgm⟩ := sevenPlet_and_gmAligned_image_eq_smDoublet; have hSM := smDoublet_exact_params_and_volume
  have hPar7 : paramsOn sevenPletObsMap D_EW3 = 2 := by rw [paramsOn, h7]; exact hSM.1
  have hParGM : paramsOn gmAlignedObsMap D_EW4 = 2 := by rw [paramsOn, hgm]; exact hSM.1
  exact ⟨⟨hPar7, by unfold predictionsOn; omega, tested_counts_add_zero hPar7, by rw [h7]; exact hSM.2.2.2⟩,
         ⟨hParGM, by unfold predictionsOn; omega, tested_counts_add_zero hParGM, by rw [hgm]; exact hSM.2.2.2⟩⟩

/-- **Doublet + Unconstrained Complex Triplet Contrast:** covers the open 3D electroweak wedge
`1/2 < ρ < 1`, giving `paramsOn = 3`, `predictionsOn = 0`, and `volume ≠ 0`. -/
theorem doubletComplexTriplet_unconstrained_contrast :
    paramsOn doubletComplexTripletObsMap D_EW4 = 3 ∧ predictionsOn doubletComplexTripletObsMap D_EW4 = 0 ∧
    testedPredictionsOn 3 0 doubletComplexTripletObsMap D_EW4 = 0 ∧
    volume (doubletComplexTripletObsMap '' D_EW4) ≠ 0 := by
  let U : Set (Obs 3) := {y | (0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ y 2 < 1) ∧
    ((1 / 2 : ℝ) * (y 1 * y 2) < y 0 ∧ y 0 < y 1 * y 2)}
  have hOpenU : IsOpen U := isOpen_ew3.inter <|
    (isOpen_lt (continuous_const.mul ((continuous_apply 1).mul (continuous_apply 2))) (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) ((continuous_apply 1).mul (continuous_apply 2)))
  have hsub : U ⊆ doubletComplexTripletObsMap '' D_EW4 := fun y ⟨⟨_, _, hc0, hc1⟩, hlo, hhi⟩ => by
    set vH := Real.sqrt (4 * (2 * y 0 - y 1 * y 2)); set vχ := Real.sqrt (2 * (y 1 * y 2 - y 0))
    have hvH2 : vH ^ 2 = 4 * (2 * y 0 - y 1 * y 2) := Real.sq_sqrt (by linarith)
    have hvχ2 : vχ ^ 2 = 2 * (y 1 * y 2 - y 0) := Real.sq_sqrt (by linarith)
    have hw : wMassCoeff [smDoublet vH, complexTriplet vχ] [] = y 0 := by
      simp [wMassCoeff, complexWCoeff, smDoublet, complexTriplet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; linarith [hvH2, hvχ2]
    have hz : zCosSqMassCoeff [smDoublet vH, complexTriplet vχ] = y 1 * y 2 := by
      simp [zCosSqMassCoeff, complexZCoeff, smDoublet, complexTriplet, ComplexScalarRep.hypercharge]; linarith [hvH2, hvχ2]
    exact ⟨![1, Real.sqrt ((1 - y 2) / y 2), vH, vχ],
      ⟨by norm_num, (one_add_gp_sq hc0 hc1).1, Real.sqrt_pos.mpr (by linarith), Real.sqrt_pos.mpr (by linarith)⟩,
      ewBosonObs_unit_g hc0 hc1 hw hz⟩
  exact unconstrained_counts_of_nhds
    (Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num : (![3 / 8, 1, 1 / 2] : Obs 3) ∈ U)) hsub)

/-- **Doublet + Unconstrained Real Triplet Contrast:** covers the open 3D electroweak wedge
`1 < ρ < ∞`, giving `paramsOn = 3`, `predictionsOn = 0`, and `volume ≠ 0`. -/
theorem doubletRealTriplet_unconstrained_contrast :
    paramsOn doubletRealTripletObsMap D_EW4 = 3 ∧ predictionsOn doubletRealTripletObsMap D_EW4 = 0 ∧
    testedPredictionsOn 3 0 doubletRealTripletObsMap D_EW4 = 0 ∧ volume (doubletRealTripletObsMap '' D_EW4) ≠ 0 := by
  let U : Set (Obs 3) := {y | (0 < y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧ y 2 < 1) ∧ y 1 * y 2 < y 0}
  have hOpenU : IsOpen U := isOpen_ew3.inter (isOpen_lt ((continuous_apply 1).mul (continuous_apply 2)) (continuous_apply 0))
  have hsub : U ⊆ doubletRealTripletObsMap '' D_EW4 := fun y ⟨⟨_, hmZ, hc0, hc1⟩, hgt⟩ => by
    set vH := Real.sqrt (4 * y 1 * y 2); set vξ := Real.sqrt (y 0 - y 1 * y 2)
    have hvH2 : vH ^ 2 = 4 * y 1 * y 2 := Real.sq_sqrt (by positivity)
    have hvξ2 : vξ ^ 2 = y 0 - y 1 * y 2 := Real.sq_sqrt (by linarith)
    have hw : wMassCoeff [smDoublet vH] [realTriplet vξ] = y 0 := by
      simp [wMassCoeff, complexWCoeff, realWCoeff, smDoublet, realTriplet, ComplexScalarRep.isospin, ComplexScalarRep.hypercharge]; linarith [hvH2, hvξ2]
    have hz : zCosSqMassCoeff [smDoublet vH] = y 1 * y 2 := by
      simp [zCosSqMassCoeff, complexZCoeff, smDoublet, ComplexScalarRep.hypercharge]; linarith [hvH2]
    exact ⟨![1, Real.sqrt ((1 - y 2) / y 2), vH, vξ],
      ⟨by norm_num, (one_add_gp_sq hc0 hc1).1, Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by linarith)⟩,
      ewBosonObs_unit_g hc0 hc1 hw hz⟩
  exact unconstrained_counts_of_nhds
    (Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num : (![1, 1, 1 / 2] : Obs 3) ∈ U)) hsub)

/-- **Custodial vs. Unconstrained-Triplet Predictivity Contrast:** custodial sectors preserve
`paramsOn = 2, predictionsOn = 1, volume = 0`, whereas unconstrained triplets yield
`paramsOn = 3, predictionsOn = 0, volume ≠ 0`. -/
theorem custodial_vs_triplet_predictivity_contrast :
    (paramsOn smDoubletObsMap D_EW3 = 2 ∧ predictionsOn smDoubletObsMap D_EW3 = 1 ∧ volume (smDoubletObsMap '' D_EW3) = 0) ∧
    (paramsOn sevenPletObsMap D_EW3 = 2 ∧ predictionsOn sevenPletObsMap D_EW3 = 1 ∧ volume (sevenPletObsMap '' D_EW3) = 0) ∧
    (paramsOn gmAlignedObsMap D_EW4 = 2 ∧ predictionsOn gmAlignedObsMap D_EW4 = 1 ∧ volume (gmAlignedObsMap '' D_EW4) = 0) ∧
    (paramsOn doubletComplexTripletObsMap D_EW4 = 3 ∧ predictionsOn doubletComplexTripletObsMap D_EW4 = 0 ∧
      volume (doubletComplexTripletObsMap '' D_EW4) ≠ 0) ∧
    (paramsOn doubletRealTripletObsMap D_EW4 = 3 ∧ predictionsOn doubletRealTripletObsMap D_EW4 = 0 ∧
      volume (doubletRealTripletObsMap '' D_EW4) ≠ 0) :=
  let hSM := smDoublet_exact_params_and_volume
  let ⟨h7, hGM⟩ := sevenPlet_and_gmAligned_exact_params_and_volume
  let hCT := doubletComplexTriplet_unconstrained_contrast
  let hRT := doubletRealTriplet_unconstrained_contrast
  ⟨⟨hSM.1, hSM.2.1, hSM.2.2.2⟩, ⟨h7.1, h7.2.1, h7.2.2.2⟩, ⟨hGM.1, hGM.2.1, hGM.2.2.2⟩,
   ⟨hCT.1, hCT.2.1, hCT.2.2.2⟩, ⟨hRT.1, hRT.2.1, hRT.2.2.2⟩⟩

/-! ## 5. Master Summary Theorem -/

/-- **Master Custodial `SU(2)_C`, Veltman `ρ`-Parameter, and Higgs-Representation Theorem:**
bundles Pell classification of automatic `ρ = 1` representations, exhaustive small-rep uniqueness
(`twoI ≤ 24` ⇒ SM doublet or 7-plet), Georgi–Machacek restoration `ρ = 1 ↔ v_χ² = 2 v_ξ²`, and
the output-side predictivity contrast on `O_EW = (m_W², m_Z², cos²θ_W)`. -/
theorem custodial_rho_and_higgs_reps_master :
    (∀ k : ℕ, ∀ v : ℝ, v ≠ 0 → (pellHiggsRep k v).hasNeutral ∧ veltmanRho [pellHiggsRep k v] [] = 1) ∧
    (∀ c : ComplexScalarRep, c.vev ≠ 0 → c.twoY ≠ 0 → c.twoI ≤ 24 →
      (veltmanRho [c] [] = 1 ↔ (c.twoI = 1 ∧ c.twoY.natAbs = 1) ∨ (c.twoI = 6 ∧ c.twoY.natAbs = 4))) ∧
    (∀ v_H v_χ v_ξ : ℝ, v_H ^ 2 + 4 * v_χ ^ 2 ≠ 0 →
      (veltmanRho [smDoublet v_H, complexTriplet v_χ] [realTriplet v_ξ] = 1 ↔ v_χ ^ 2 = 2 * v_ξ ^ 2)) ∧
    (paramsOn smDoubletObsMap D_EW3 = 2 ∧ predictionsOn smDoubletObsMap D_EW3 = 1 ∧ volume (smDoubletObsMap '' D_EW3) = 0) ∧
    (paramsOn sevenPletObsMap D_EW3 = 2 ∧ predictionsOn sevenPletObsMap D_EW3 = 1 ∧ volume (sevenPletObsMap '' D_EW3) = 0) ∧
    (paramsOn gmAlignedObsMap D_EW4 = 2 ∧ predictionsOn gmAlignedObsMap D_EW4 = 1 ∧ volume (gmAlignedObsMap '' D_EW4) = 0) ∧
    (paramsOn doubletComplexTripletObsMap D_EW4 = 3 ∧ predictionsOn doubletComplexTripletObsMap D_EW4 = 0 ∧
      volume (doubletComplexTripletObsMap '' D_EW4) ≠ 0) ∧
    (paramsOn doubletRealTripletObsMap D_EW4 = 3 ∧ predictionsOn doubletRealTripletObsMap D_EW4 = 0 ∧
      volume (doubletRealTripletObsMap '' D_EW4) ≠ 0) :=
  let hC := custodial_vs_triplet_predictivity_contrast
  ⟨fun k _ hv => ⟨(pellHiggsRep_automatic_rho_one k hv).1, (pellHiggsRep_automatic_rho_one k hv).2.2⟩,
   fun _ hv hY hle => small_rep_rho_eq_one_unique hv hY hle,
   fun v_H v_χ v_ξ hden => (georgiMachacek_custodial_restoration v_H v_χ v_ξ).2.1 hden,
   hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩

end
end EverythingIsALie.Foundations
