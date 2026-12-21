/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import EverythingIsALie.Lie.Algebras.SimpleLieData
import EverythingIsALie.CompactLie.General.GlobalQuotients

/-!
# `ℤ₁₆` Anomaly Arithmetic Given the Encoded Witten / Wang–Wen–Witten Bordism Table

## Scope
`spinBordism5` and `hasWittenPi4Z2` **encode the published literature values** (`π₄(Sp(n)) ≅ ℤ₂`
and `Ω₅^{Spin-ℤ₄} ≅ ℤ₁₆`) by cases; this file does **not** construct 5D Spin-bordism groups,
`η`-invariants, or Dai–Freed invariants from first principles. Given that encoded literature table,
the proved mathematical content is the exact `ZMod 16` anomaly-cancellation arithmetic and
compatibility checks across all four Standard Model global quotients:

1. **Encoded 5D Spin-Bordism Literature Table (`spinBordism5`):**
   - `SU(2) ≅ Sp(1)`, `Spin(5) ≅ Sp(2)`, and `Sp(n)` (`n ≥ 3`): encoded as `ℤ₂`
     (Witten global anomaly, `π₄(G̃) ≅ ℤ₂`).
   - All other compact simple Lie groups (`SU(3), SU(5), SO(10), E₆, E₇, E₈`, etc.):
     encoded as trivial.
   - Tangential `Spin ×_{ℤ₂} ℤ₄` structure (the Wang–Wen–Witten `ℤ₄^{B-L}` / `X`-charge
     extension of the Standard Model): encoded as `ℤ₁₆`.
2. **Proved Wang–Wen–Witten `ℤ₁₆` Anomaly Arithmetic:**
   - Each Standard Model generation contributes `15` left-handed Weyl fermions of unit
     `ℤ₄` charge (`15 ≡ -1 mod 16`), while each right-handed neutrino `ν_R^c` contributes `+1`.
   - Pure 1-generation and 3-generation SM without `ν_R` are anomalous mod 16
     (`15 ≢ 0 mod 16` and `45 ≡ 13 ≢ 0 mod 16`).
   - Pure SM without `ν_R` or exotics cancels iff `16 ∣ nGen`.
   - Adding one `ν_R` per generation cancels identically for every `nGen`, and in general
     cancellation without exotics selects `nNuR ≡ nGen [MOD 16]` (`16`-plet completion).
3. **Compatibility Across All Four SM Global Quotients (`Γ ∈ {1, ℤ₂, ℤ₃, ℤ₆}`):**
   - Every SM global quotient accommodates all SM fermions and the Higgs doublet,
     satisfies Witten `ℤ₂` parity (`Even (3 * (3 + 1))`), and under `ℤ₄^{B-L}` gauging
     selects `16`-plet completion.
-/

namespace EverythingIsALie.Topology
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.Lie
/-! ### 1. Finite-Order Bordism Groups & Canonical 5D Spin-Bordism Table -/

/-- Finite-order abelian bordism group classifying 4D global gauge/gravitational anomalies
via 5D Spin-bordism `Ω₅^Spin` and Dai–Freed `η`-invariants. -/
inductive FiniteBordismGroup where
  | trivial
  | z2
  | z16
  | zN (n : ℕ) (hn : 1 ≤ n)
  deriving DecidableEq, Repr

namespace FiniteBordismGroup

/-- Exact group order `|Ω₅|`. -/
def order : FiniteBordismGroup → ℕ
  | .trivial => 1
  | .z2 => 2
  | .z16 => 16
  | .zN n _ => n

theorem order_pos (B : FiniteBordismGroup) : 1 ≤ B.order := by
  cases B with
  | trivial => decide
  | z2 => decide
  | z16 => decide
  | zN n hn => exact hn

end FiniteBordismGroup

/-- Gauge / tangential structure evaluated in 5D Spin-bordism: either a compact simply-connected
simple Lie group `G̃` (`Ω̃₅^Spin(BG̃)`) or the twisted `Spin ×_{ℤ₂} ℤ₄` tangential structure
(`Ω₅^{Spin-ℤ₄}`, controlling `ℤ₄^{B-L}` global anomalies). -/
inductive SpinGaugeStructure where
  | simple (g : SimpleLieType)
  | spinZ4
  deriving DecidableEq, Repr

/-- Canonical 5D Spin-bordism group `Ω₅^Spin`:
- `.simple g` with `g.hasWittenPi4Z2 = true` (`SU(2), Spin(5) ≅ Sp(2), Sp(n)`): `ℤ₂`;
- all other compact simple Lie groups (`SU(3), SU(5), SO(10), E₆, E₇, E₈`, etc.): `0`;
- `.spinZ4` (`Spin ×_{ℤ₂} ℤ₄`): `ℤ₁₆`. -/
def spinBordism5 : SpinGaugeStructure → FiniteBordismGroup
  | .simple g => if g.hasWittenPi4Z2 then .z2 else .trivial
  | .spinZ4 => .z16

/-- Among compact simple Lie groups, `spinBordism5 (.simple g) = .z2` iff `g.hasWittenPi4Z2 = true`
(the symplectic series `Sp(n)` for `n ≥ 1`). -/
theorem spinBordism5_simple_eq_z2_iff (g : SimpleLieType) :
    spinBordism5 (.simple g) = .z2 ↔ g.hasWittenPi4Z2 = true := by
  unfold spinBordism5
  cases h : g.hasWittenPi4Z2 <;> simp [h]

/-- Among compact simple Lie groups, `spinBordism5 (.simple g) = .trivial` iff
`g.hasWittenPi4Z2 = false`. -/
theorem spinBordism5_simple_eq_trivial_iff (g : SimpleLieType) :
    spinBordism5 (.simple g) = .trivial ↔ g.hasWittenPi4Z2 = false := by
  unfold spinBordism5
  cases h : g.hasWittenPi4Z2 <;> simp [h]

/-- **Canonical 5D Spin-Bordism Table Verification:**
- `SU(2)` and `Sp(3)` carry Witten `ℤ₂` bordism (`order = 2`);
- `SU(3), SU(5), SO(10), E₆, E₇, E₈` have trivial reduced 5D Spin-bordism (`order = 1`);
- `Spin ×_{ℤ₂} ℤ₄` carries the Wang–Wen–Witten `ℤ₁₆` bordism (`order = 16`). -/
theorem spinBordism5_canonical_table :
    spinBordism5 (.simple SimpleLieType.su2) = .z2 ∧
    spinBordism5 (.simple (.B 2 (by omega))) = .z2 ∧
    spinBordism5 (.simple (.C 3 (by omega))) = .z2 ∧
    spinBordism5 (.simple SimpleLieType.su3) = .trivial ∧
    spinBordism5 (.simple SimpleLieType.su5) = .trivial ∧
    spinBordism5 (.simple SimpleLieType.so10) = .trivial ∧
    spinBordism5 (.simple .E6) = .trivial ∧
    spinBordism5 (.simple .E7) = .trivial ∧
    spinBordism5 (.simple .E8) = .trivial ∧
    spinBordism5 .spinZ4 = .z16 ∧
    (spinBordism5 .spinZ4).order = 16 := by
  decide

/-! ### 2. Wang–Wen–Witten `ℤ₁₆` Global Anomaly Theorem -/

/-- Wang–Wen–Witten `ℤ₁₆` global anomaly index in `Ω₅^{Spin-ℤ₄} ≅ ℤ₁₆`:
each SM generation contributes `15` left-handed Weyl fermions of unit `ℤ₄` charge
(`15 ≡ -1 mod 16`), each left-handed sterile neutrino `ν_R^c` contributes `+1`, and
`nExotic` counts any additional unit-charge left-handed Weyl fermions (or equivalent
fractional `η`-invariant contribution mod 16). -/
def wwwZ16Index (nGen nNuR nExotic : ℕ) : ZMod 16 :=
  ((15 * nGen + nNuR + nExotic : ℕ) : ZMod 16)

/-- **One-Generation SM Without `ν_R` Is `ℤ₁₆`-Anomalous:**
`15 ≢ 0 (mod 16)`. -/
theorem www_sm_one_gen_without_nuR_anomalous :
    wwwZ16Index 1 0 0 ≠ 0 := by
  decide

/-- **Three-Generation SM Without `ν_R` Is `ℤ₁₆`-Anomalous:**
`3 × 15 = 45 ≡ 13 ≢ 0 (mod 16)`. -/
theorem www_sm_three_gen_without_nuR_anomalous :
    wwwZ16Index 3 0 0 ≠ 0 := by
  decide

/-- **Exact `16`-Plet Cancellation for Every Generation Count:**
Adding one right-handed neutrino `ν_R` per generation gives `15 * nGen + nGen = 16 * nGen ≡ 0 (mod 16)`. -/
theorem www_sm_with_one_nuR_per_gen_cancels (nGen : ℕ) :
    wwwZ16Index nGen nGen 0 = 0 := by
  unfold wwwZ16Index
  rw [ZMod.natCast_eq_zero_iff]
  refine ⟨nGen, ?_⟩
  omega

/-- **Pure SM Without `ν_R` or Exotics Cancels Iff `16 ∣ nGen`:**
Since `gcd(15, 16) = 1`, `15 * nGen ≡ 0 (mod 16)` holds iff `16 ∣ nGen`.
In particular, `nGen = 3` cannot cancel without `ν_R` or exotic/topological states. -/
theorem www_pure_sm_no_nuR_iff_dvd_16 (nGen : ℕ) :
    wwwZ16Index nGen 0 0 = 0 ↔ 16 ∣ nGen := by
  unfold wwwZ16Index
  simp only [Nat.add_zero, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hdvd
    have hcop : Nat.Coprime 16 15 := by decide
    exact hcop.dvd_of_dvd_mul_left hdvd
  · intro hdvd
    exact dvd_mul_of_dvd_right hdvd 15

/-- **General Wang–Wen–Witten `ℤ₁₆` Anomaly Cancellation Criterion:**
`wwwZ16Index nGen nNuR nExotic = 0` holds iff `nNuR + nExotic ≡ nGen [MOD 16]`. -/
theorem www_z16_anomaly_cancellation (nGen nNuR nExotic : ℕ) :
    wwwZ16Index nGen nNuR nExotic = 0 ↔ (nNuR + nExotic) ≡ nGen [MOD 16] := by
  unfold wwwZ16Index Nat.ModEq
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro hmod
    have hdiv : (15 * nGen + nNuR + nExotic) % 16 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero hdiv

/-- **Three-Generation Lower Bound on Extra States:**
For `nGen = 3`, cancelling the `ℤ₁₆` global anomaly requires `nNuR + nExotic ≡ 3 [MOD 16]`,
and hence at least `3` additional unit-charge states (e.g., `3` right-handed neutrinos `ν_R`,
completing three `16`-plets of `Spin(10)`). -/
theorem www_three_gen_requires_at_least_three_extra_states (nNuR nExotic : ℕ)
    (hcancel : wwwZ16Index 3 nNuR nExotic = 0) :
    3 ≤ nNuR + nExotic := by
  have hmod : (nNuR + nExotic) ≡ 3 [MOD 16] :=
    (www_z16_anomaly_cancellation 3 nNuR nExotic).mp hcancel
  unfold Nat.ModEq at hmod
  omega

/-! ### 3. Witten `ℤ₂` Parity & Compatibility Across All Four SM Global Quotients -/

/-- Number of fundamental `SU(2)_L` left-handed Weyl doublets in `nGen` SM generations
with `nColors` colors (`Q_L` contributes `nColors` doublets and `L_L` contributes `1`). -/
def smWittenDoubletCount (nGen nColors : ℕ) : ℕ :=
  nGen * (nColors + 1)

/-- For `N_c = 3` colors, every generation carries `3 + 1 = 4` `SU(2)_L` Weyl doublets,
so Witten's `ℤ₂` global anomaly parity condition (`Even`) holds for every `nGen`. -/
theorem sm_witten_parity_even_for_three_colors (nGen : ℕ) :
    Even (smWittenDoubletCount nGen 3) := by
  refine ⟨2 * nGen, ?_⟩
  unfold smWittenDoubletCount
  ring

/-- Non-vacuity contrast: with `N_c = 2` colors and `1` generation, `1 * (2 + 1) = 3` is odd,
so Witten's `π₄(SU(2)) = ℤ₂` anomaly would obstruct the spectrum. -/
theorem sm_witten_two_colors_one_gen_odd :
    ¬ Even (smWittenDoubletCount 1 2) := by
  unfold smWittenDoubletCount
  decide

/-- **Unified Bordism & Global-Quotient Compatibility Summary for the Standard Model:**
Across all four valid global quotients `q : SMGlobalQuotient` (`1, ℤ₂, ℤ₃, ℤ₆`):
1. Every SM fermion multiplet and the Higgs doublet survives `q`.
2. The 3-generation SM satisfies Witten's `SU(2)_L` `ℤ₂` global anomaly parity
   (`Even (3 * (3 + 1))`).
3. Pure 3-generation SM without `ν_R` fails the Wang–Wen–Witten `ℤ₁₆` global anomaly.
4. Gauging `ℤ₄^{B-L}` without exotics selects `16`-plet completion
   (`nNuR ≡ nGen [MOD 16]`), uniquely satisfied minimally for 3 generations by `nNuR = 3`. -/
theorem sm_quotients_witten_and_www_summary :
    (∀ q : SMGlobalQuotient, ∀ m ∈ smFermionsAndHiggs,
      survivesSMQuotient q m.triality m.su2Dim m.y6) ∧
    Even (3 * (3 + 1)) ∧
    wwwZ16Index 3 0 0 ≠ 0 ∧
    (∀ nGen nNuR : ℕ, wwwZ16Index nGen nNuR 0 = 0 ↔ nNuR ≡ nGen [MOD 16]) ∧
    wwwZ16Index 3 3 0 = 0 := by
  refine ⟨sm_matter_survives_all_quotients, ⟨6, by rfl⟩,
    www_sm_three_gen_without_nuR_anomalous, ?_, www_sm_with_one_nuR_per_gen_cancels 3⟩
  intro nGen nNuR
  simpa using www_z16_anomaly_cancellation nGen nNuR 0

end EverythingIsALie.Topology