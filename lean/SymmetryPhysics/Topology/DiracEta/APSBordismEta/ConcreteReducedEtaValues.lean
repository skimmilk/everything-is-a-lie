/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.DiracEta.APSBordismEta.SpectralFlowReducedEta
import SymmetryPhysics.Topology.DiracEta.HomogeneousLensSpace5DEta
import SymmetryPhysics.Topology.DiracEta.HomogeneousLensSpace5DClosedForm
import SymmetryPhysics.Topology.DiracEta.InhomogeneousLensSpace5DEta
import SymmetryPhysics.Topology.DiracEta.RP4PinPlusDiracEtaZ16
import SymmetryPhysics.Topology.DiracEta.RP2PinMinusDiracEtaZ8

/-!
# Unconditional Reduced `η`-Invariants `ξ mod ℤ` on `ℝℙ⁵`, `ℝℙ⁴`, `ℝℙ²`, and `L₅(m; w₁, w₂, w₃)`

Connects the proved Donnelly / Abel-limit Dirac `η`-invariants (all with `h = 0` since the
spherical Dirac spectra on `S⁵`, `S⁴`, and `S²` have no zero modes) to the reduced `η`-invariant
`ξ = (η + h) / 2` in `ℝ / ℤ = AddCircle (1 : ℝ)` and computes their exact additive orders:

1. **`ℝℙ⁵ = L₅(2; 1, 1, 1)` (`Spin-ℤ₄`):** `ξ = ±1/16`, exact additive order `16` in `AddCircle 1`.
2. **`ℝℙ⁴` (`Pin⁺`):** `ξ = ±1/16`, exact additive order `16` in `AddCircle 1`.
3. **`ℝℙ²` (`Pin⁻`):** `ξ = ±1/8`, exact additive order `8` in `AddCircle 1`, with Smith cascade
   `ξ(ℝℙ²) = 2 · ξ(ℝℙ⁴)`.
4. **General 5D homogeneous lens spaces `L₅(m; 1, 1, 1)` (`m ≥ 2`):**
   `ξ = -(m² - 1) / (24 m)` with exact order `24m / gcd(m² - 1, 24m)` in `AddCircle 1`, giving
   order `16` at `m = 2`, order `9` at `m = 3` (`ℤ₉`), order `32` at `m = 4`, and order `5` at
   `m = 5` (`ℤ₅`).
5. **Inhomogeneous 5D lens spaces `L₅(m; w₁, w₂, w₃)`:** exact `ξ mod ℤ` separation of
   `L₅(4; 1, 1, 1)` (`-5/32`) vs `L₅(4; 1, 1, 3)` (`-3/32`), orientation-reversal negation on
   `L₅(4; 1, 1, -1)` (`+5/32`), and `L₅(5; 1, 1, 2)` evaluations (`-1/5` of order `5`, and `0`).
-/

namespace SymmetryPhysics.Topology.DiracEta.APSBordismEta

open Filter
open scoped _root_.Topology
open SymmetryPhysics.Topology
open SymmetryPhysics.Topology.InhomogeneousLensSpace5D
open SymmetryPhysics.Topology.RP4PinPlusDiracEta
open SymmetryPhysics.Topology.RP2PinMinusDiracEta

noncomputable section

/-! ## Part 1: 5D Lens Spaces `L₅(m; w₁, w₂, w₃)` and `ℝℙ⁵` -/

/-- Reduced `η`-invariant `ξ = (η + 0) / 2 = η / 2` for the inhomogeneous 5D lens space
`L₅(m; w₁, w₂, w₃)` with twist `q` (no Dirac zero modes on the round quotient of `S⁵`). -/
def xiLens5D (m : ℕ) (w : Fin 3 → ℤ) (q : ℤ) : ℝ :=
  reducedEta (lens5DDonnellyEta m w q) 0

/-- Reduced `η`-invariant of `ℝℙ⁵ = L₅(2; 1, 1, 1)` with canonical `Spin-ℤ₄` twist `q = 1`. -/
def xiRP5 : ℝ := xiLens5D 2 ![1, 1, 1] 1

/-- Reduced `η`-invariant of `ℝℙ⁵` with opposite `Spin-ℤ₄` sign (`-ξ(ℝℙ⁵)`). -/
def xiRP5Rev : ℝ := reducedEta (-lens5DDonnellyEta 2 ![1, 1, 1] 1) 0

/-- Closed form of `ξ(L₅(m; 1, 1, 1))` for every cyclic order `m ≥ 2`. -/
theorem xiLens5D_homogeneous_eq {m : ℕ} (hm : 2 ≤ m) :
    xiLens5D m ![1, 1, 1] 1 = -((m : ℝ) ^ 2 - 1) / (24 * (m : ℝ)) := by
  unfold xiLens5D reducedEta
  rw [lens5DDonnellyEta_homogeneous m hm]
  simp; ring

/-- Exact Abel-limit link: the 5D homogeneous Dirac Abel series converges to `2 * xiLens5D m ![1,1,1] 1`. -/
theorem xiLens5D_homogeneous_abel_bridge {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (homogeneousLensSpace5DAbelSeries (ζ := homogeneousLensSpace5DHalfAngle m)
        (Complex.exp_ne_zero _) (homogeneousLensSpace5DHalfAngle m))
      (𝓝[<] (1 : ℝ)) (𝓝 (((2 * xiLens5D m ![1, 1, 1] 1 : ℝ) : ℂ))) := by
  have h := homogeneousLensSpace5D_canonical_abel_limit hm
  have heq : 2 * xiLens5D m ![1, 1, 1] 1 = -((m : ℝ) ^ 2 - 1) / (12 * (m : ℝ)) := by
    rw [xiLens5D_homogeneous_eq hm]; ring
  rwa [heq]

/-- **All-`m` Exact Additive Order of `ξ(L₅(m; 1, 1, 1)) mod ℤ`:**
For every `m ≥ 2`, `addOrderOf (xiLens5D m ![1, 1, 1] 1 : AddCircle 1) = 24m / gcd(m² - 1, 24m)`. -/
theorem xiLens5D_homogeneous_addOrderOf {m : ℕ} (hm : 2 ≤ m) :
    addOrderOf (xiLens5D m ![1, 1, 1] 1 : AddCircle (1 : ℝ)) =
      24 * m / Nat.gcd (m ^ 2 - 1) (24 * m) := by
  set a : ℤ := -((m ^ 2 - 1 : ℕ) : ℤ)
  set b : ℕ := 24 * m
  have hcast : xiLens5D m ![1, 1, 1] 1 = (a : ℝ) / (b : ℝ) := by
    rw [xiLens5D_homogeneous_eq hm]
    dsimp [a, b]
    rw [Int.cast_neg, Int.cast_natCast, Nat.cast_sub (by nlinarith : 1 ≤ m ^ 2)]
    push_cast; ring
  rw [hcast, addOrderOf_rat_addCircleOne (by omega : 0 < b)]
  have habs : a.natAbs = m ^ 2 - 1 := by simp [a]
  rw [habs]

/-- Exact value and order-16 theorem for `ℝℙ⁵ = L₅(2; 1, 1, 1)` (`Spin-ℤ₄`). -/
theorem xiRP5_values_and_order :
    xiRP5 = -(1 / 16 : ℝ) ∧
    xiRP5Rev = 1 / 16 ∧
    addOrderOf (xiRP5 : AddCircle (1 : ℝ)) = 16 ∧
    addOrderOf (xiRP5Rev : AddCircle (1 : ℝ)) = 16 ∧
    (xiRP5 : AddCircle (1 : ℝ)) ≠ 0 ∧
    16 • (xiRP5 : AddCircle (1 : ℝ)) = 0 ∧
    (∀ k : ℕ, 1 ≤ k → k < 16 → k • (xiRP5 : AddCircle (1 : ℝ)) ≠ 0) := by
  have hval : xiRP5 = -(1 / 16 : ℝ) := by
    unfold xiRP5; rw [xiLens5D_homogeneous_eq (by omega)]; norm_num
  have hrev : xiRP5Rev = 1 / 16 := by
    unfold xiRP5Rev reducedEta; rw [lens5DDonnellyEta_homogeneous 2 (by omega)]; norm_num
  have hord : addOrderOf (xiRP5 : AddCircle (1 : ℝ)) = 16 := by
    unfold xiRP5
    rw [xiLens5D_homogeneous_addOrderOf (by omega)]
    decide
  have hordRev : addOrderOf (xiRP5Rev : AddCircle (1 : ℝ)) = 16 := by
    rw [hrev, show (1 / 16 : ℝ) = ((1 : ℤ) : ℝ) / ((16 : ℕ) : ℝ) by norm_num,
      addOrderOf_rat_addCircleOne (by omega)]
    decide
  have hne : (xiRP5 : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hord; omega
  have h16 : 16 • (xiRP5 : AddCircle (1 : ℝ)) = 0 := by
    rw [← hord, addOrderOf_nsmul_eq_zero]
  have hlt : ∀ k : ℕ, 1 ≤ k → k < 16 → k • (xiRP5 : AddCircle (1 : ℝ)) ≠ 0 := by
    intro k hk1 hk16 h0
    have hdvd : 16 ∣ k := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  exact ⟨hval, hrev, hord, hordRev, hne, h16, hlt⟩

/-- Concrete homogeneous 5D lens-space benchmarks:
- `L₅(2; 1, 1, 1) = ℝℙ⁵`: `ξ = -1/16`, order `16` (`ℤ₁₆`);
- `L₅(3; 1, 1, 1)`: `ξ = -1/9`, order `9` (`ℤ₉`);
- `L₅(4; 1, 1, 1)`: `ξ = -5/32`, order `32` (`ℤ₃₂`);
- `L₅(5; 1, 1, 1)`: `ξ = -1/5`, order `5` (`ℤ₅`). -/
theorem xiLens5D_homogeneous_benchmarks :
    (xiLens5D 2 ![1, 1, 1] 1 = -(1 / 16 : ℝ) ∧
      addOrderOf (xiLens5D 2 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) = 16) ∧
    (xiLens5D 3 ![1, 1, 1] 1 = -(1 / 9 : ℝ) ∧
      addOrderOf (xiLens5D 3 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) = 9) ∧
    (xiLens5D 4 ![1, 1, 1] 1 = -(5 / 32 : ℝ) ∧
      addOrderOf (xiLens5D 4 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) = 32) ∧
    (xiLens5D 5 ![1, 1, 1] 1 = -(1 / 5 : ℝ) ∧
      addOrderOf (xiLens5D 5 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) = 5) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [xiLens5D_homogeneous_eq (by omega)]; norm_num
  · rw [xiLens5D_homogeneous_addOrderOf (by omega)]; decide
  · rw [xiLens5D_homogeneous_eq (by omega)]; norm_num
  · rw [xiLens5D_homogeneous_addOrderOf (by omega)]; decide
  · rw [xiLens5D_homogeneous_eq (by omega)]; norm_num
  · rw [xiLens5D_homogeneous_addOrderOf (by omega)]; decide
  · rw [xiLens5D_homogeneous_eq (by omega)]; norm_num
  · rw [xiLens5D_homogeneous_addOrderOf (by omega)]; decide

/-- Inhomogeneous 5D lens-space reduced `η`-invariants in `AddCircle (1 : ℝ)`:
- `L₅(4; 1, 1, 3)` has `ξ = -3/32` (order `32`), strictly separated from `L₅(4; 1, 1, 1)` (`-5/32`)
  modulo `ℤ`;
- orientation-reversed `L₅(4; 1, 1, -1)` satisfies `ξ = +5/32 = -ξ(L₅(4; 1, 1, 1))`;
- `L₅(5; 1, 1, 2)` has `ξ(q = 2) = -1/5` (order `5` in `AddCircle 1`) and `ξ(q = 4) = 0`. -/
theorem xiLens5D_inhomogeneous_benchmarks :
    xiLens5D 4 ![1, 1, 3] 1 = -(3 / 32 : ℝ) ∧
    addOrderOf (xiLens5D 4 ![1, 1, 3] 1 : AddCircle (1 : ℝ)) = 32 ∧
    (xiLens5D 4 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) ≠ (xiLens5D 4 ![1, 1, 3] 1 : AddCircle (1 : ℝ)) ∧
    (xiLens5D 4 ![1, 1, -1] 1 : AddCircle (1 : ℝ)) = -(xiLens5D 4 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) ∧
    xiLens5D 5 ![1, 1, 2] 2 = -(1 / 5 : ℝ) ∧
    addOrderOf (xiLens5D 5 ![1, 1, 2] 2 : AddCircle (1 : ℝ)) = 5 ∧
    xiLens5D 5 ![1, 1, 2] 4 = 0 := by
  have h413 : xiLens5D 4 ![1, 1, 3] 1 = -(3 / 32 : ℝ) := by
    unfold xiLens5D reducedEta; rw [lens5DDonnellyEta_l54_113]; norm_num
  have hord413 : addOrderOf (xiLens5D 4 ![1, 1, 3] 1 : AddCircle (1 : ℝ)) = 32 := by
    rw [h413, show -(3 / 32 : ℝ) = ((-3 : ℤ) : ℝ) / ((32 : ℕ) : ℝ) by norm_num,
      addOrderOf_rat_addCircleOne (by omega)]
    decide
  have hsep : (xiLens5D 4 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) ≠
      (xiLens5D 4 ![1, 1, 3] 1 : AddCircle (1 : ℝ)) := by
    rw [xiLens5D_homogeneous_benchmarks.2.2.1.1, h413]
    intro hEq
    rcases (addCircleOne_coe_eq_coe_iff _ _).mp hEq with ⟨k, hk⟩
    have h16 : (-1 : ℤ) = 16 * k := by
      exact_mod_cast (show (-1 : ℝ) = ((16 * k : ℤ) : ℝ) by push_cast; linarith)
    omega
  have hrev4 : (xiLens5D 4 ![1, 1, -1] 1 : AddCircle (1 : ℝ)) =
      -(xiLens5D 4 ![1, 1, 1] 1 : AddCircle (1 : ℝ)) := by
    have hv : xiLens5D 4 ![1, 1, -1] 1 = 5 / 32 := by
      unfold xiLens5D reducedEta; rw [lens5DDonnellyEta_l54_11neg1]; norm_num
    rw [hv, xiLens5D_homogeneous_benchmarks.2.2.1.1, ← QuotientAddGroup.mk_neg]
    congr 1; norm_num
  have h52 : xiLens5D 5 ![1, 1, 2] 2 = -(1 / 5 : ℝ) := by
    unfold xiLens5D reducedEta; rw [lens5DDonnellyEta_l55_benchmarks.1]; norm_num
  have hord52 : addOrderOf (xiLens5D 5 ![1, 1, 2] 2 : AddCircle (1 : ℝ)) = 5 := by
    rw [h52, show -(1 / 5 : ℝ) = ((-1 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) by norm_num,
      addOrderOf_rat_addCircleOne (by omega)]
    decide
  have h54 : xiLens5D 5 ![1, 1, 2] 4 = 0 := by
    unfold xiLens5D reducedEta; rw [lens5DDonnellyEta_l55_benchmarks.2.1]; norm_num
  exact ⟨h413, hord413, hsep, hrev4, h52, hord52, h54⟩

/-! ## Part 2: `Pin⁺` `ℝℙ⁴` (`ξ = ±1/16`, Order `16`) and `Pin⁻` `ℝℙ²` (`ξ = ±1/8`, Order `8`) -/

/-- Reduced `η`-invariant `ξ(ℝℙ⁴) = η_{Pin⁺}(ℝℙ⁴) / 2` derived directly from `etaPinPlusRP4`. -/
def xiRP4 : ℝ := reducedEta etaPinPlusRP4.re 0

/-- Opposite-sign `Pin⁺` reduced `η`-invariant `-ξ(ℝℙ⁴)` on `ℝℙ⁴`. -/
def xiRP4Rev : ℝ := reducedEta (-etaPinPlusRP4.re) 0

/-- Reduced `η`-invariant `ξ(ℝℙ²) = η_{Pin⁻}(ℝℙ²) / 2` derived directly from `etaPinMinusRP2`. -/
def xiRP2 : ℝ := reducedEta etaPinMinusRP2 0

/-- Opposite-sign `Pin⁻` reduced `η`-invariant `-ξ(ℝℙ²)` on `ℝℙ²`. -/
def xiRP2Rev : ℝ := reducedEta (-etaPinMinusRP2) 0

/-- Exact values and order-16 theorem for `Pin⁺` `ℝℙ⁴`. -/
theorem xiRP4_values_and_order :
    xiRP4 = 1 / 16 ∧
    xiRP4Rev = -(1 / 16 : ℝ) ∧
    addOrderOf (xiRP4 : AddCircle (1 : ℝ)) = 16 ∧
    addOrderOf (xiRP4Rev : AddCircle (1 : ℝ)) = 16 ∧
    (xiRP4 : AddCircle (1 : ℝ)) ≠ 0 ∧
    16 • (xiRP4 : AddCircle (1 : ℝ)) = 0 ∧
    (∀ k : ℕ, 1 ≤ k → k < 16 → k • (xiRP4 : AddCircle (1 : ℝ)) ≠ 0) := by
  have hval : xiRP4 = 1 / 16 := by
    unfold xiRP4 reducedEta; rw [etaPinPlusRP4_eq]; norm_num
  have hrev : xiRP4Rev = -(1 / 16 : ℝ) := by
    unfold xiRP4Rev reducedEta; rw [etaPinPlusRP4_eq]; norm_num
  have hord : addOrderOf (xiRP4 : AddCircle (1 : ℝ)) = 16 := by
    rw [hval, show (1 / 16 : ℝ) = ((1 : ℤ) : ℝ) / ((16 : ℕ) : ℝ) by norm_num,
      addOrderOf_rat_addCircleOne (by omega)]
    decide
  have hordRev : addOrderOf (xiRP4Rev : AddCircle (1 : ℝ)) = 16 := by
    rw [hrev, show -(1 / 16 : ℝ) = ((-1 : ℤ) : ℝ) / ((16 : ℕ) : ℝ) by norm_num,
      addOrderOf_rat_addCircleOne (by omega)]
    decide
  have hne : (xiRP4 : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hord; omega
  have h16 : 16 • (xiRP4 : AddCircle (1 : ℝ)) = 0 := by
    rw [← hord, addOrderOf_nsmul_eq_zero]
  have hlt : ∀ k : ℕ, 1 ≤ k → k < 16 → k • (xiRP4 : AddCircle (1 : ℝ)) ≠ 0 := by
    intro k hk1 hk16 h0
    have hdvd : 16 ∣ k := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  exact ⟨hval, hrev, hord, hordRev, hne, h16, hlt⟩

/-- Exact values and order-8 theorem for `Pin⁻` `ℝℙ²`, plus the Smith-cascade identity
`ξ(ℝℙ²) = 2 · ξ(ℝℙ⁴)`. -/
theorem xiRP2_values_and_order :
    xiRP2 = 1 / 8 ∧
    xiRP2Rev = -(1 / 8 : ℝ) ∧
    addOrderOf (xiRP2 : AddCircle (1 : ℝ)) = 8 ∧
    addOrderOf (xiRP2Rev : AddCircle (1 : ℝ)) = 8 ∧
    (xiRP2 : AddCircle (1 : ℝ)) ≠ 0 ∧
    8 • (xiRP2 : AddCircle (1 : ℝ)) = 0 ∧
    (∀ k : ℕ, 1 ≤ k → k < 8 → k • (xiRP2 : AddCircle (1 : ℝ)) ≠ 0) ∧
    xiRP2 = 2 * xiRP4 ∧
    (xiRP2 : AddCircle (1 : ℝ)) = 2 • (xiRP4 : AddCircle (1 : ℝ)) := by
  have hval : xiRP2 = 1 / 8 := by
    unfold xiRP2 reducedEta; rw [etaPinMinusRP2_eq]; norm_num
  have hrev : xiRP2Rev = -(1 / 8 : ℝ) := by
    unfold xiRP2Rev reducedEta; rw [etaPinMinusRP2_eq]; norm_num
  have hord : addOrderOf (xiRP2 : AddCircle (1 : ℝ)) = 8 := by
    rw [hval, show (1 / 8 : ℝ) = ((1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) by norm_num,
      addOrderOf_rat_addCircleOne (by omega)]
    decide
  have hordRev : addOrderOf (xiRP2Rev : AddCircle (1 : ℝ)) = 8 := by
    rw [hrev, show -(1 / 8 : ℝ) = ((-1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) by norm_num,
      addOrderOf_rat_addCircleOne (by omega)]
    decide
  have hne : (xiRP2 : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h0; rw [h0, addOrderOf_zero] at hord; omega
  have h8 : 8 • (xiRP2 : AddCircle (1 : ℝ)) = 0 := by
    rw [← hord, addOrderOf_nsmul_eq_zero]
  have hlt : ∀ k : ℕ, 1 ≤ k → k < 8 → k • (xiRP2 : AddCircle (1 : ℝ)) ≠ 0 := by
    intro k hk1 hk8 h0
    have hdvd : 8 ∣ k := hord ▸ addOrderOf_dvd_of_nsmul_eq_zero h0
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hsmith : xiRP2 = 2 * xiRP4 := by rw [hval, xiRP4_values_and_order.1]; norm_num
  have hsmithMod : (xiRP2 : AddCircle (1 : ℝ)) = 2 • (xiRP4 : AddCircle (1 : ℝ)) := by
    rw [hsmith, two_smul, ← QuotientAddGroup.mk_add]; congr 1; ring
  exact ⟨hval, hrev, hord, hordRev, hne, h8, hlt, hsmith, hsmithMod⟩

/-- Exact bridge between Dai–Freed exponential phases and `AddCircle (1 : ℝ)` vanishing on
`ℝℙ⁵`, `ℝℙ⁴`, and `ℝℙ²`. -/
theorem dai_freed_phase_addCircle_bridge (N : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (xiRP5 : ℂ))) = 1 ↔ 16 ∣ N) ∧
    (Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (xiRP4 : ℂ))) = 1 ↔ 16 ∣ N) ∧
    (Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (xiRP2 : ℂ))) = 1 ↔ 8 ∣ N) := by
  have hbridge : ∀ (x : ℝ) (d : ℕ), addOrderOf (x : AddCircle (1 : ℝ)) = d →
      (Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (x : ℂ))) = 1 ↔ d ∣ N) := by
    intro x d hord
    rw [show (N : ℂ) * (x : ℂ) = (((N : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
      exp_two_pi_I_mul_eq_one_iff_addCircleOne_eq_zero,
      show (((N : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) = N • (x : AddCircle (1 : ℝ)) by
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul],
      ← hord]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.symm
  exact ⟨hbridge xiRP5 16 xiRP5_values_and_order.2.2.1,
         hbridge xiRP4 16 xiRP4_values_and_order.2.2.1,
         hbridge xiRP2 8 xiRP2_values_and_order.2.2.1⟩

end

end SymmetryPhysics.Topology.DiracEta.APSBordismEta
