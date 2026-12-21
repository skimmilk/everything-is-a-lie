/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Data.Fintype.Card
import EverythingIsALie.Lie.Algebras.SimpleLieData
import EverythingIsALie.Gauge.StandardModel.OrbifoldAnd6DAnomalies

/-!
# 10D Green–Schwarz Rigidity & Compactification Complexity Re-Entry

Machine-checked 10D Green–Schwarz `dim(G) = 496` uniqueness (`SO(32)` and `E₈ × E₈`),
exact `Tr_adj F⁶` and `I₁₂ = X₄ ∧ X₈` polynomial factorizations, and 10D → 4D
compactification complexity re-entry (moduli vs. `406`-bit flux discretuum).
5D Kawamura orbifold GUTs and 6D box anomalies are imported from
`EverythingIsALie.Gauge.OrbifoldAnd6DAnomalies`.
-/

namespace EverythingIsALie.Gauge.StandardModel
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Gauge.RG
open EverythingIsALie.Lie

/-! ### 1. 10D Green–Schwarz Anomaly Cancellation & `dim(G) = 496` Uniqueness -/

/-- Pure gravitational `tr R⁶` anomaly coefficient in 10D `𝒩 = 1` supergravity coupled to
Yang–Mills with gauge group dimension `dimG`: `A_grav^(10D)(dimG) = 496 - dimG`. -/
def tenDGravAnomaly (dimG : ℕ) : ℤ := 496 - (dimG : ℤ)

/-- Canonical `SimpleLieType` shorthand for `D₁₆ = SO(32)`. -/
def so32Type : SimpleLieType := .D 16 (by omega)

/-- `Spin(32) / ℤ₂` (`SO(32)`) 10D heterotic / Type I gauge algebra (`dim = 496`, `rank = 16`). -/
def so32Algebra : ReductiveGaugeAlgebra :=
  { simpleFactors := [so32Type]
    u1Count := 0
    quotientOrder := 2
    quotientOrder_pos := by omega }

/-- `E₈ × E₈` 10D heterotic gauge algebra (`dim = 496`, `rank = 16`, trivial center). -/
def e8xe8Algebra : ReductiveGaugeAlgebra :=
  { simpleFactors := [.E8, .E8]
    u1Count := 0
    quotientOrder := 1
    quotientOrder_pos := by omega }

/-- Perturbatively anomaly-free Abelian contrast `U(1)⁴⁹⁶` (`dim = 496`, `rank = 496`,
zero non-Abelian simple factors; ruled out by non-Abelian `h^∨ = 30` / Swampland completeness). -/
def u1_496Algebra : ReductiveGaugeAlgebra :=
  { simpleFactors := []
    u1Count := 496
    quotientOrder := 1
    quotientOrder_pos := by omega }

/-- Perturbatively anomaly-free mixed contrast `E₈ × U(1)²⁴⁸` (`dim = 496`, `rank = 256`,
contains `248` Abelian factors lacking non-Abelian `h^∨ = 30`). -/
def e8_u1_248Algebra : ReductiveGaugeAlgebra :=
  { simpleFactors := [.E8]
    u1Count := 248
    quotientOrder := 1
    quotientOrder_pos := by omega }

/-- **Exhaustive Simple Lie Algebra `dim = 496` Uniqueness (`simple_lie_dim_eq_496_iff`):**
Among ALL compact simple Lie algebras in the complete Killing–Cartan classification
(`A_n, B_n, C_n, D_n, G₂, F₄, E₆, E₇, E₈`), the **UNIQUE** simple Lie algebra of dimension
`496` is **`D₁₆ = SO(32)`**. -/
theorem simple_lie_dim_eq_496_iff (g : SimpleLieType) :
    g.dim = 496 ↔ g = so32Type := by
  constructor
  · intro hdim
    cases g with
    | A n hn =>
      simp only [SimpleLieType.dim] at hdim
      have hsplit : n ≤ 21 ∨ 22 ≤ n := by omega
      rcases hsplit with hle | hge <;> nlinarith
    | B n hn =>
      simp only [SimpleLieType.dim] at hdim
      have hsplit : n ≤ 15 ∨ 16 ≤ n := by omega
      rcases hsplit with hle | hge <;> nlinarith
    | C n hn =>
      simp only [SimpleLieType.dim] at hdim
      have hsplit : n ≤ 15 ∨ 16 ≤ n := by omega
      rcases hsplit with hle | hge <;> nlinarith
    | D n hn =>
      simp only [SimpleLieType.dim] at hdim
      have hsplit : n ≤ 15 ∨ n = 16 ∨ 17 ≤ n := by omega
      rcases hsplit with hle | rfl | hge
      · have h1 : 2 * n - 1 ≤ 29 := by omega
        nlinarith
      · rfl
      · have h1 : 33 ≤ 2 * n - 1 := by omega
        nlinarith
    | G2 => simp [SimpleLieType.dim] at hdim
    | F4 => simp [SimpleLieType.dim] at hdim
    | E6 => simp [SimpleLieType.dim] at hdim
    | E7 => simp [SimpleLieType.dim] at hdim
    | E8 => simp [SimpleLieType.dim] at hdim
  · rintro rfl
    decide

/-- **Exhaustive Simple Lie Algebra `dim = 248` Uniqueness (`simple_lie_dim_eq_248_iff`):**
Among ALL compact simple Lie algebras in the complete Killing–Cartan classification, the
**UNIQUE** simple Lie algebra of dimension `248` is **`E₈`**. -/
theorem simple_lie_dim_eq_248_iff (g : SimpleLieType) :
    g.dim = 248 ↔ g = .E8 := by
  constructor
  · intro hdim
    cases g with
    | A n hn =>
      simp only [SimpleLieType.dim] at hdim
      have hsplit : n ≤ 14 ∨ 15 ≤ n := by omega
      rcases hsplit with hle | hge <;> nlinarith
    | B n hn =>
      simp only [SimpleLieType.dim] at hdim
      have hsplit : n ≤ 10 ∨ 11 ≤ n := by omega
      rcases hsplit with hle | hge <;> nlinarith
    | C n hn =>
      simp only [SimpleLieType.dim] at hdim
      have hsplit : n ≤ 10 ∨ 11 ≤ n := by omega
      rcases hsplit with hle | hge <;> nlinarith
    | D n hn =>
      simp only [SimpleLieType.dim] at hdim
      have hsplit : n ≤ 11 ∨ 12 ≤ n := by omega
      rcases hsplit with hle | hge
      · have h1 : 2 * n - 1 ≤ 21 := by omega
        nlinarith
      · have h1 : 23 ≤ 2 * n - 1 := by omega
        nlinarith
    | G2 => simp [SimpleLieType.dim] at hdim
    | F4 => simp [SimpleLieType.dim] at hdim
    | E6 => simp [SimpleLieType.dim] at hdim
    | E7 => simp [SimpleLieType.dim] at hdim
    | E8 => rfl
  · rintro rfl
    decide

/-- **Exhaustive Symmetric Pair `dim(G × G) = 496` Uniqueness (`equal_pair_simple_dim_eq_496_iff`):**
Among all symmetric pairs `G × G` of a compact simple Lie algebra `G`, `2 * dim(G) = 496`
holds if and only if **`G = E₈`** (uniquely selecting **`E₈ × E₈`**). -/
theorem equal_pair_simple_dim_eq_496_iff (g : SimpleLieType) :
    2 * g.dim = 496 ↔ g = .E8 := by
  rw [← simple_lie_dim_eq_248_iff]
  omega

/-- **Exhaustive Dual-Coxeter `h^∨ = 30` & `dim ≤ 496` Classification:**
Among ALL compact simple Lie algebras, having dual Coxeter number `h^∨ = 30` and dimension
`≤ 496` holds if and only if `g = D₁₆ = SO(32)` (`dim = 496`) or `g = E₈` (`dim = 248`).
(The only other `h^∨ = 30` simple algebras are `A₂₉` with `dim = 899` and `C₂₉` with
`dim = 1711`, both exceeding `496`.) -/
theorem simple_dualCoxeter_30_dim_le_496_iff (g : SimpleLieType) :
    (g.dualCoxeter = 30 ∧ g.dim ≤ 496) ↔ g = so32Type ∨ g = .E8 := by
  constructor
  · rintro ⟨hh, hdim⟩
    cases g with
    | A n hn =>
      simp only [SimpleLieType.dualCoxeter, SimpleLieType.dim] at hh hdim
      have : n = 29 := by omega
      subst this
      omega
    | B n hn =>
      simp only [SimpleLieType.dualCoxeter] at hh
      omega
    | C n hn =>
      simp only [SimpleLieType.dualCoxeter, SimpleLieType.dim] at hh hdim
      have : n = 29 := by omega
      subst this
      omega
    | D n hn =>
      simp only [SimpleLieType.dualCoxeter] at hh
      have : n = 16 := by omega
      subst this
      exact Or.inl rfl
    | G2 => simp [SimpleLieType.dualCoxeter] at hh
    | F4 => simp [SimpleLieType.dualCoxeter] at hh
    | E6 => simp [SimpleLieType.dualCoxeter] at hh
    | E7 => simp [SimpleLieType.dualCoxeter] at hh
    | E8 => exact Or.inr rfl
  · rintro (rfl | rfl) <;> decide

/-- **All-Semisimple 10D Green–Schwarz Classification (`semisimple_gs_dualCoxeter30_dim_496_iff`):**
Over **arbitrary finite lists** `factors : List SimpleLieType` (any number of simple factors,
no prior restriction to 1 or 2 factors!), satisfying `∀ g ∈ factors, g.dualCoxeter = 30` and
`(factors.map SimpleLieType.dim).sum = 496` holds **if and only if** `factors = [D₁₆]` (`SO(32)`)
or `factors = [E₈, E₈]` (`E₈ × E₈`)! -/
theorem semisimple_gs_dualCoxeter30_dim_496_iff (factors : List SimpleLieType) :
    ((∀ g ∈ factors, g.dualCoxeter = 30) ∧ (factors.map SimpleLieType.dim).sum = 496) ↔
      factors = [so32Type] ∨ factors = [.E8, .E8] := by
  constructor
  · rintro ⟨hcox, hsum⟩
    have hmem : ∀ g ∈ factors, g = so32Type ∨ g = .E8 := by
      intro g hg
      have hle : g.dim ≤ (factors.map SimpleLieType.dim).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hg)
      rw [hsum] at hle
      exact (simple_dualCoxeter_30_dim_le_496_iff g).mp ⟨hcox g hg, hle⟩
    match factors with
    | [] =>
      simp at hsum
    | [g₁] =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      have hg₁ := (simple_lie_dim_eq_496_iff g₁).mp hsum
      exact Or.inl (by rw [hg₁])
    | [g₁, g₂] =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
      have h1 := hmem g₁ (by simp)
      have h2 := hmem g₂ (by simp)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · simp [so32Type, SimpleLieType.dim] at hsum
      · simp [so32Type, SimpleLieType.dim] at hsum
      · simp [so32Type, SimpleLieType.dim] at hsum
      · exact Or.inr rfl
    | g₁ :: g₂ :: g₃ :: rest =>
      have hd1 : 248 ≤ g₁.dim := by
        rcases hmem g₁ (by simp) with rfl | rfl <;> decide
      have hd2 : 248 ≤ g₂.dim := by
        rcases hmem g₂ (by simp) with rfl | rfl <;> decide
      have hd3 : 248 ≤ g₃.dim := by
        rcases hmem g₃ (by simp) with rfl | rfl <;> decide
      simp only [List.map_cons, List.sum_cons] at hsum
      omega
  · rintro (rfl | rfl)
    · refine ⟨?_, by decide⟩
      intro g hg
      simp only [List.mem_singleton] at hg
      rw [hg]
      decide
    · refine ⟨?_, by decide⟩
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide

/-- Exact 10D `𝒩 = 1` supergravity + Yang–Mills 12-form anomaly polynomial `I₁₂` on the
`dim(G) = 496` gravitational-cancellation slice, written in invariant trace variables
`(r₂ = tr R², r₄ = tr R⁴, f₂ = Tr_adj F², f₄ = Tr_adj F⁴, f₆ = Tr_adj F⁶)`. -/
def tenDI12 (r2 r4 f2 f4 f6 : ℚ) : ℚ :=
  -(1 / 15) * f6 + (1 / 24) * r2 * f4 - (1 / 240) * r4 * f2 -
    (1 / 192) * r2 ^ 2 * f2 + (1 / 8) * r2 * r4 + (1 / 32) * r2 ^ 3

/-- Exact 4-form Green–Schwarz factor `X₄ = tr R² - (1/30) Tr_adj F²`. -/
def tenDX4 (r2 f2 : ℚ) : ℚ := r2 - (1 / 30) * f2

/-- Exact 8-form Green–Schwarz factor
`X₈ = (1/8) tr R⁴ + (1/32)(tr R²)² - (1/240) tr R² Tr_adj F² + (1/24) Tr_adj F⁴ - (1/7200)(Tr_adj F²)²`. -/
def tenDX8 (r2 r4 f2 f4 : ℚ) : ℚ :=
  (1 / 8) * r4 + (1 / 32) * r2 ^ 2 - (1 / 240) * r2 * f2 +
    (1 / 24) * f4 - (1 / 7200) * f2 ^ 2

/-- **Green–Schwarz `dim = 496` Factorization Identities (`green_schwarz_496_factorization_identities`):**
Certifies ALL algebraic invariants and exact trace-factorization identities shared by
`SO(32)` (`D₁₆`) and `E₈ × E₈`, and contrasts them with `U(1)⁴⁹⁶` and `E₈ × U(1)²⁴⁸`:
1. Both `SO(32)` and `E₈ × E₈` have `totalDim = 496` (`tenDGravAnomaly = 0`), `totalRank = 16`,
   `u1Count = 0`, and `dualCoxeter = 30` on every simple factor, with `30 * 496 = 14880 = 14400 + 480`.
2. **Exact `SO(32)` `Tr_adj F⁶` Factorization:** With `Tr_adj F² = 30 t₂`,
   `Tr_adj F⁴ = 24 t₄ + 3 t₂²`, and `Tr_adj F⁶ = 15 t₂ t₄` (`(N - 32) tr_v F⁶ = 0` at `N = 32`),
   `Tr_adj F⁶ = (1/48) Tr_adj F² Tr_adj F⁴ - (1/14400) (Tr_adj F²)³` holds identically.
3. **Exact `E₈ × E₈` `Tr_adj F⁶` Factorization:** With `Tr_adj F² = u₁ + u₂`,
   `Tr_adj F⁴ = (1/100)(u₁² + u₂²)`, and `Tr_adj F⁶ = (1/7200)(u₁³ + u₂³)`,
   `Tr_adj F⁶ = (1/48) Tr_adj F² Tr_adj F⁴ - (1/14400) (Tr_adj F²)³` holds identically (exact
   cancellation of `u₁² u₂` and `u₁ u₂²` cross terms!).
4. **Exact 12-Form Factorization `I₁₂ = X₄ ∧ X₈`:** Whenever
   `f₆ = (1/48) f₂ f₄ - (1/14400) f₂³`, `tenDI12 r2 r4 f2 f4 f6 = tenDX4 r2 f2 * tenDX8 r2 r4 f2 f4`
   identically (including exact cancellation of the `r₂ f₂²` cross term!).
5. **Contrast with Abelian Perturbative Solutions (`U(1)⁴⁹⁶` and `E₈ × U(1)²⁴⁸`):** Both cancel
   pure gravitational `tenDGravAnomaly 496 = 0` via neutral gauginos, yet fail semisimplicity
   (`u1Count > 0`) and fail the shared rank-`16` lattice bound (`totalRank = 496, 256 ≠ 16`). -/
theorem green_schwarz_496_factorization_identities :
    (so32Algebra.totalDim = 496 ∧ so32Algebra.totalRank = 16 ∧ so32Algebra.u1Count = 0 ∧
      so32Type.dualCoxeter = 30 ∧ tenDGravAnomaly so32Algebra.totalDim = 0) ∧
    (e8xe8Algebra.totalDim = 496 ∧ e8xe8Algebra.totalRank = 16 ∧ e8xe8Algebra.u1Count = 0 ∧
      SimpleLieType.E8.dualCoxeter = 30 ∧ tenDGravAnomaly e8xe8Algebra.totalDim = 0) ∧
    (so32Type.dualCoxeter * so32Algebra.totalDim = 14880 ∧ 14400 + 480 = 14880) ∧
    (∀ t2 t4 : ℚ,
      let f2 := 30 * t2
      let f4 := 24 * t4 + 3 * t2 ^ 2
      let f6 := 15 * t2 * t4
      f6 = (1 / 48) * f2 * f4 - (1 / 14400) * f2 ^ 3) ∧
    (∀ u1 u2 : ℚ,
      let f2 := u1 + u2
      let f4 := (1 / 100) * (u1 ^ 2 + u2 ^ 2)
      let f6 := (1 / 7200) * (u1 ^ 3 + u2 ^ 3)
      f6 = (1 / 48) * f2 * f4 - (1 / 14400) * f2 ^ 3) ∧
    (∀ r2 r4 f2 f4 : ℚ,
      let f6 := (1 / 48) * f2 * f4 - (1 / 14400) * f2 ^ 3
      tenDI12 r2 r4 f2 f4 f6 = tenDX4 r2 f2 * tenDX8 r2 r4 f2 f4) ∧
    (u1_496Algebra.totalDim = 496 ∧ u1_496Algebra.totalRank = 496 ∧
      u1_496Algebra.simpleFactors = [] ∧ 0 < u1_496Algebra.u1Count ∧
      e8_u1_248Algebra.totalDim = 496 ∧ e8_u1_248Algebra.totalRank = 256 ∧
      0 < e8_u1_248Algebra.u1Count) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · intro t2 t4; dsimp only; ring
  · intro u1 u2; dsimp only; ring
  · intro r2 r4 f2 f4; dsimp only [tenDI12, tenDX4, tenDX8]; ring

/-- **Master 10D Green–Schwarz `dim(G) = 496` Uniqueness Bundle (`green_schwarz_10d_496_classification`):**
Combines gravitational anomaly cancellation `tenDGravAnomaly dimG = 0 ↔ dimG = 496`,
exhaustive simple uniqueness (`D₁₆ = SO(32)`), exhaustive symmetric-pair uniqueness (`E₈ × E₈`),
exhaustive all-semisimple `h^∨ = 30` uniqueness (`[D₁₆]` or `[E₈, E₈]`), and exact 12-form
factorization `I₁₂ = X₄ ∧ X₈` for both `SO(32)` and `E₈ × E₈`. -/
theorem green_schwarz_10d_496_classification :
    (∀ d : ℕ, tenDGravAnomaly d = 0 ↔ d = 496) ∧
    (∀ g : SimpleLieType, g.dim = 496 ↔ g = so32Type) ∧
    (∀ g : SimpleLieType, 2 * g.dim = 496 ↔ g = .E8) ∧
    (∀ factors : List SimpleLieType,
      ((∀ g ∈ factors, g.dualCoxeter = 30) ∧ (factors.map SimpleLieType.dim).sum = 496) ↔
        factors = [so32Type] ∨ factors = [.E8, .E8]) ∧
    (∀ r2 r4 t2 t4 : ℚ,
      tenDI12 r2 r4 (30 * t2) (24 * t4 + 3 * t2 ^ 2) (15 * t2 * t4) =
        tenDX4 r2 (30 * t2) * tenDX8 r2 r4 (30 * t2) (24 * t4 + 3 * t2 ^ 2)) ∧
    (∀ r2 r4 u1 u2 : ℚ,
      tenDI12 r2 r4 (u1 + u2) ((1 / 100) * (u1 ^ 2 + u2 ^ 2)) ((1 / 7200) * (u1 ^ 3 + u2 ^ 3)) =
        tenDX4 r2 (u1 + u2) * tenDX8 r2 r4 (u1 + u2) ((1 / 100) * (u1 ^ 2 + u2 ^ 2))) := by
  refine ⟨?_, simple_lie_dim_eq_496_iff, equal_pair_simple_dim_eq_496_iff,
    semisimple_gs_dualCoxeter30_dim_496_iff, ?_, ?_⟩
  · intro d; unfold tenDGravAnomaly; omega
  · intro r2 r4 t2 t4; unfold tenDI12 tenDX4 tenDX8; ring
  · intro r2 r4 u1 u2; unfold tenDI12 tenDX4 tenDX8; ring

/-! ### 2. 10D → 4D Compactification Complexity Re-Entry -/

/-- Total description-complexity budget combining continuous EFT parameter count
with explicit discrete vacuum-selection entropy (`discreteBits` in bits, i.e. `log₂ N_vac`). -/
structure TotalComplexityBudget where
  continuousCount : ℕ
  discreteBits : ℕ
  deriving DecidableEq, Repr

/-- Total complexity in bits at `bitsPerContParam` bits of precision per continuous parameter. -/
def TotalComplexityBudget.totalBitsAtPrecision (b : TotalComplexityBudget) (bitsPerContParam : ℕ) : ℕ :=
  b.continuousCount * bitsPerContParam + b.discreteBits

/-- Finite-pigeonhole discretuum lower bound: surjectively covering `10 ^ d` precision bins with
`2 ^ k` discrete vacua forces `10 ^ d ≤ 2 ^ k`, giving `406 ≤ k` for `10 ^ 122` CC bins
(`2 ^ 405 < 10 ^ 122 < 2 ^ 406`) and `100 ≤ k` for `10 ^ 30` EW bins. -/
theorem discretuum_pigeonhole_bit_floor :
    (∀ k d : ℕ, 2 ^ k < 10 ^ d → ¬ ∃ f : Fin (2 ^ k) → Fin (10 ^ d), Function.Surjective f) ∧
    (∀ k d : ℕ, (∃ f : Fin (2 ^ k) → Fin (10 ^ d), Function.Surjective f) → 10 ^ d ≤ 2 ^ k) ∧
    (2 ^ 405 < 10 ^ 122 ∧ 10 ^ 122 < 2 ^ 406) ∧ (∀ k : ℕ, 10 ^ 122 ≤ 2 ^ k → 406 ≤ k) ∧
    (2 ^ 99 < 10 ^ 30 ∧ 10 ^ 30 < 2 ^ 100) ∧ (∀ k : ℕ, 10 ^ 30 ≤ 2 ^ k → 100 ≤ k) := by
  have hsurj : ∀ k d : ℕ, (∃ f : Fin (2 ^ k) → Fin (10 ^ d), Function.Surjective f) → 10 ^ d ≤ 2 ^ k :=
    fun _ _ ⟨f, hf⟩ => by simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f hf
  have hcc_lo : 2 ^ 405 < 10 ^ 122 := by rw [show (405 : ℕ) = 200 + 205 from rfl, pow_add]; norm_num
  have hcc_hi : 10 ^ 122 < 2 ^ 406 := by rw [show (406 : ℕ) = 203 + 203 from rfl, pow_add]; norm_num
  have hpow2 : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by decide) h
  refine ⟨fun k d hlt hex => not_le_of_gt hlt (hsurj k d hex), hsurj, ⟨hcc_lo, hcc_hi⟩, ?_,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro k hk; by_contra hlt
    exact not_le_of_gt (lt_of_le_of_lt (hpow2 (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt))) hcc_lo) hk
  · intro k hk; by_contra hlt
    exact not_le_of_gt (lt_of_le_of_lt (hpow2 (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt))) (by norm_num)) hk

/-- Moduli-stabilization regime of a 10D heterotic (`E₈ × E₈` or `SO(32)`) compactification
to 4D (strictly concrete numeric fields, zero uninterpreted `Prop` fields). -/
inductive CompactificationModuliMode where
  /-- Unstabilized continuous moduli: dilaton (`S`), complex-structure (`h^{2,1}`),
  Kähler (`h^{1,1}`), and Wilson-line / bundle moduli. -/
  | unstabilizedModuli (dilatonCount complexStructureCount kahlerCount wilsonLineCount : ℕ)
  /-- All continuous moduli stabilized by quantized fluxes scanning a discrete landscape of
  `2 ^ fluxBitBudget` vacua (Bousso–Polchinski / KKLT / LVS discretuum). -/
  | fluxDiscretuum (fluxBitBudget : ℕ)
  deriving DecidableEq, Repr

/-- Concrete 10D → 4D heterotic compactification accounting record. -/
structure Heterotic4DCompactification where
  name : String
  uvGauge : ReductiveGaugeAlgebra
  irGauge : ReductiveGaugeAlgebra
  moduliMode : CompactificationModuliMode
  extraMatterParams : ℕ
  extraDiscreteChoices : ℕ
  deriving DecidableEq, Repr

namespace Heterotic4DCompactification

/-- Transparent `TotalComplexityBudget` (`continuousCount` EFT parameters + `discreteBits`
vacuum selection entropy) for a 10D → 4D heterotic compactification. -/
def toComplexityBudget (C : Heterotic4DCompactification) : TotalComplexityBudget :=
  match C.moduliMode with
  | .unstabilizedModuli d cs kh wl =>
    { continuousCount := d + wl + C.extraMatterParams + cs + kh
      discreteBits := 0 }
  | .fluxDiscretuum k =>
    { continuousCount := C.extraMatterParams
      discreteBits := k }

/-- Representative unstabilized `E₈ × E₈` Calabi–Yau 3-fold compactification witness
(standard embedding `E₈ → E₆`, `1` dilaton, `h^{2,1} ≥ 1`, `h^{1,1} ≥ 1`, `2` Wilson lines). -/
def e8StandardCY3Witness : Heterotic4DCompactification :=
  { name := "HeteroticE8StandardCY3Unstabilized"
    uvGauge := e8xe8Algebra
    irGauge := ReductiveGaugeAlgebra.smAlgebra
    moduliMode := .unstabilizedModuli 1 3 1 2
    extraMatterParams := 0
    extraDiscreteChoices := 4 }

/-- Representative flux-stabilized `SO(32)` / heterotic Bousso–Polchinski discretuum witness
(`Δp_cont = 0` continuous parameters, `406` discrete flux-selection bits for `10^{122}` CC bins). -/
def so32FluxDiscretuumWitness : Heterotic4DCompactification :=
  { name := "HeteroticSO32FluxDiscretuum406"
    uvGauge := so32Algebra
    irGauge := ReductiveGaugeAlgebra.smAlgebra
    moduliMode := .fluxDiscretuum 406
    extraMatterParams := 0
    extraDiscreteChoices := 4 }

end Heterotic4DCompactification

/-- **10D → 4D Heterotic Compactification Complexity Re-Entry:**
Although 10D Green–Schwarz anomaly cancellation uniquely rigidifies the UV non-Abelian gauge
algebra to `SO(32)` or `E₈ × E₈` with zero continuous 10D gauge-group freedom, compactifying
to 4D strictly re-enters the 4D parameter / information-complexity obstruction:
1. **Unstabilized moduli branch:** Any compactification with at least one unstabilized
   continuous modulus (`0 < d + cs + kh + wl`, e.g. the universal dilaton or volume modulus)
   obeys `0 < C.toComplexityBudget.continuousCount`.
2. **Flux-discretuum branch:** Any flux-stabilized compactification whose `2^k` discrete vacua
   surjectively cover the `10^{122}` cosmological-constant precision bins obeys `406 ≤ k` and
   `∀ m : ℕ, 406 ≤ C.toComplexityBudget.totalBitsAtPrecision m` (by `discretuum_pigeonhole_bit_floor`).
3. **Combined dichotomy:** Every compactification in either branch violates zero total
   complexity — either paying strictly positive continuous parameters (`0 < continuousCount`)
   or paying at least `406` bits of discrete vacuum-selection entropy (`406 ≤ totalBitsAtPrecision m`).
4. **Non-vacuity:** Both branches are explicitly inhabited by `e8StandardCY3Witness`
   (`uvGauge.totalDim = 496`, `continuousCount = 7 > 0`) and `so32FluxDiscretuumWitness`
   (`uvGauge.totalDim = 496`, `continuousCount = 0`, `∀ m, totalBitsAtPrecision m = 406`). -/
theorem heterotic_4d_compactification_discretuum_complexity_bound :
    (∀ C : Heterotic4DCompactification, ∀ d cs kh wl : ℕ,
      C.moduliMode = .unstabilizedModuli d cs kh wl →
      0 < d + cs + kh + wl →
      0 < C.toComplexityBudget.continuousCount ∧
      C.toComplexityBudget.continuousCount ≠ 0) ∧
    (∀ C : Heterotic4DCompactification, ∀ k : ℕ,
      C.moduliMode = .fluxDiscretuum k →
      (∃ f : Fin (2 ^ k) → Fin (10 ^ 122), Function.Surjective f) →
      406 ≤ k ∧ ∀ m : ℕ, 406 ≤ C.toComplexityBudget.totalBitsAtPrecision m) ∧
    (∀ C : Heterotic4DCompactification,
      ((∃ d cs kh wl : ℕ,
          C.moduliMode = .unstabilizedModuli d cs kh wl ∧ 0 < d + cs + kh + wl) ∨
       (∃ k : ℕ,
          C.moduliMode = .fluxDiscretuum k ∧
          ∃ f : Fin (2 ^ k) → Fin (10 ^ 122), Function.Surjective f)) →
      0 < C.toComplexityBudget.continuousCount ∨
        ∀ m : ℕ, 406 ≤ C.toComplexityBudget.totalBitsAtPrecision m) ∧
    (Heterotic4DCompactification.e8StandardCY3Witness.uvGauge.totalDim = 496 ∧
      Heterotic4DCompactification.e8StandardCY3Witness.toComplexityBudget.continuousCount = 7 ∧
      Heterotic4DCompactification.so32FluxDiscretuumWitness.uvGauge.totalDim = 496 ∧
      Heterotic4DCompactification.so32FluxDiscretuumWitness.toComplexityBudget.continuousCount = 0 ∧
      ∀ m : ℕ, Heterotic4DCompactification.so32FluxDiscretuumWitness.toComplexityBudget.totalBitsAtPrecision m = 406) := by
  have hunstab : ∀ C : Heterotic4DCompactification, ∀ d cs kh wl : ℕ,
      C.moduliMode = .unstabilizedModuli d cs kh wl →
      0 < d + cs + kh + wl →
      0 < C.toComplexityBudget.continuousCount ∧
      C.toComplexityBudget.continuousCount ≠ 0 := by
    intro C d cs kh wl hmode hpos
    simp only [Heterotic4DCompactification.toComplexityBudget, hmode]
    exact ⟨by omega, by omega⟩
  have hflux : ∀ C : Heterotic4DCompactification, ∀ k : ℕ,
      C.moduliMode = .fluxDiscretuum k →
      (∃ f : Fin (2 ^ k) → Fin (10 ^ 122), Function.Surjective f) →
      406 ≤ k ∧ ∀ m : ℕ, 406 ≤ C.toComplexityBudget.totalBitsAtPrecision m := by
    intro C k hmode hsurj
    have hpow : 10 ^ 122 ≤ 2 ^ k := discretuum_pigeonhole_bit_floor.2.1 k 122 hsurj
    have hk : 406 ≤ k := discretuum_pigeonhole_bit_floor.2.2.2.1 k hpow
    refine ⟨hk, fun m => ?_⟩
    simp only [Heterotic4DCompactification.toComplexityBudget, hmode,
      TotalComplexityBudget.totalBitsAtPrecision]
    omega
  refine ⟨hunstab, hflux, ?_, ?_⟩
  · intro C hcases
    rcases hcases with ⟨d, cs, kh, wl, hmode, hpos⟩ | ⟨k, hmode, hsurj⟩
    · exact Or.inl (hunstab C d cs kh wl hmode hpos).1
    · exact Or.inr (hflux C k hmode hsurj).2
  · refine ⟨by decide, by decide, by decide, rfl, fun m => ?_⟩
    simp [Heterotic4DCompactification.so32FluxDiscretuumWitness,
      Heterotic4DCompactification.toComplexityBudget,
      TotalComplexityBudget.totalBitsAtPrecision]

end EverythingIsALie.Gauge.StandardModel