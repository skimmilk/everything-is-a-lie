/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DVillainAreaLaw
import SymmetryPhysics.LatticeGauge.U1Coulomb.U1CoulombPerimeterLaw

/-!
# 4D Compact `U(1)` Villain Lattice Gauge Theory: Volume-Uniform Finite-Box Area Law at Small `β` and Perimeter Law at Large `β`

Single entry module transitively importing the entire `U1Coulomb/` package and establishing
volume-uniform finite-box area-law and perimeter-law bounds for 4D compact `U(1)` Villain lattice
gauge theory on the **exact same action, free-boundary box geometry `Λ_N = [0, N - 1]^4` (`N ≥ 2`,
where `H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`, contrasting with periodic `T⁴(N)`), and corner/boundary
rectangular `R × T` Wilson loop observable `boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)`
located at transverse coordinates `x₁ = x₂ = 0`**:

1. **Small-`β` Volume-Uniform Area Law (`0 < β ≤ 1 / 210`):**
   `0 < Re⟨W_{q, R×T}⟩ ≤ exp(-(1 / (4β)) R T)` for every `q ≠ 0`, `N ≥ 2`, `1 ≤ R, T < N`, giving
   a strictly positive volume-uniform finite-box area-law decay rate `1 / (4β) > 0`
   (`boxVillain_rect_area_law`).
2. **Large-`β` Volume-Uniform Perimeter Law & Vanishing Finite-Box String Tension (`β ≥ 170`):**
   `exp(-((1 / (2β) + 1) · 108 · q² · (2R + 2T))) ≤ Re⟨W_{q, R×T}⟩ ≤ 1` for every `q : ℤ`,
   `N ≥ 2`, `1 ≤ R, T < N` (`boxVillain_rect_perimeter_law`; note `boxVillain_coulomb_lower_bound`
   also holds for every integer spanning surface `S` in `Λ_N`, interior or boundary), and
   `-(log Re⟨W_{q, R×R}⟩_{Λ_{N R}}) / R² → 0` as `R → ∞` for every box-size sequence `N : ℕ → ℕ`
   satisfying `∀ R, R + 1 ≤ N R` (`boxVillain_rect_vanishing_string_tension`).
3. **Concrete Non-Vacuous Witness (`u1_d4_villain_area_and_perimeter_witness`):**
   Instantiates both regimes on the exact same `N = 2, R = 1, T = 1, q = 1` corner Wilson loop at
   `β = 1 / 1000` (area-law regime) and `β = 170` (perimeter-law regime).

Scope note: these theorems prove volume-uniform finite-box bounds on `Λ_N` for the corner/boundary
`R × T` loop at `x₁ = x₂ = 0`. Position-uniform interior loops, the free-BC infinite-volume
rectangular-Wilson-loop limit for all `β > 0`, and the single threshold `β_c(q) ∈ [1 / 210, 170]`
are proved in `SymmetryPhysics/LatticeGauge/U1Deconfinement/U1DeconfinementMaster.lean`. Limits
for other observables, boundary-condition independence, transition order, exact `β_c`, and a
massless photon ("Coulomb phase") remain open.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

/-- **Master Theorem — Volume-Uniform Finite-Box Area Law at Small `β` and Perimeter Law at Large
`β` for 4D Compact `U(1)` Villain Lattice Gauge Theory on `Λ_N = [0, N - 1]^4`:**

On one and the same 4D compact `U(1)` Villain lattice gauge theory (`boxVillainWilsonExpect`)
and corner/boundary rectangular `R × T` Wilson loop (`boxRectLoopCurrent N R T` at `x₁ = x₂ = 0`)
on the free-boundary box `Λ_N = [0, N - 1]^4` (`H²(Λ_N; ℤ) = H³(Λ_N; ℤ) = 0`):
1. **Small-`β` Area Law (`0 < β ≤ 1 / 210`):** uniformly in `N ≥ 2`, `1 ≤ R, T < N`, and `q ≠ 0`,
   `0 < Re⟨W_{q, R×T}⟩ ≤ exp(-(1 / (4β)) R T)`.
2. **Large-`β` Perimeter Law (`β ≥ 170`):** uniformly in `N ≥ 2`, `1 ≤ R, T < N`, and all `q : ℤ`,
   `exp(-((1 / (2β) + 1) q² · 108 · (2R + 2T))) ≤ Re⟨W_{q, R×T}⟩ ≤ 1`.
3. **Vanishing Finite-Box String Tension (`β ≥ 170`):** for every `q : ℤ` and every sequence
   `N : ℕ → ℕ` with `∀ R, R + 1 ≤ N R`, `-log(Re⟨W_{q, R×R}⟩_{Λ_{N R}}) / R² → 0` as `R → ∞`.

(Interior loops, the free-BC infinite-volume rectangular-Wilson-loop limit, and the threshold
`β_c ∈ [1 / 210, 170]` are proved in `U1DeconfinementMaster.lean`; limits for other observables,
boundary-condition independence, and a massless photon remain open.) -/
theorem u1_d4_villain_area_and_perimeter_master :
    (∀ (β : ℝ), 0 < β → β ≤ 1 / 210 →
      ∀ (q : ℤ), q ≠ 0 →
      ∀ (N R T : ℕ), 2 ≤ N → 1 ≤ R → R < N → 1 ≤ T → T < N →
        0 < (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ∧
        (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ≤
          Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ))) ∧
    (∀ (β : ℝ), 170 ≤ β →
      ∀ (q : ℤ) (N R T : ℕ), 2 ≤ N → 1 ≤ R → R < N → 1 ≤ T → T < N →
        Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
          (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ∧
        (boxVillainWilsonExpect (isoL N) β q (boxRectLoopCurrent N R T)).re ≤ 1) ∧
    (∀ (β : ℝ), 170 ≤ β → ∀ (q : ℤ) (N : ℕ → ℕ), (∀ R : ℕ, R + 1 ≤ N R) →
      Filter.Tendsto
        (fun R : ℕ => -(Real.log (boxVillainWilsonExpect (isoL (N R)) β q (boxRectLoopCurrent (N R) R R)).re) /
          ((R : ℝ) * (R : ℝ)))
        Filter.atTop (nhds 0)) :=
  ⟨fun _ hβ hSmall _ hq N R T hN hR hRN hT hTN =>
    boxVillain_rect_area_law hβ hSmall hq N R T hN hR hRN hT hTN,
   fun _ hβ q N R T hN hR hRN hT hTN =>
    boxVillain_rect_perimeter_law hβ q N R T hN hR hRN hT hTN,
   fun _ hβ q N hN => boxVillain_rect_vanishing_string_tension hβ q N hN⟩

/-- **Concrete Non-Vacuous Sanity-Check Witness (`N = 2, R = 1, T = 1, q = 1`):**
Verifies both the small-`β` area-law bound (`β = 1 / 1000`) and the large-`β` perimeter-law bound
(`β = 170`) on the exact same `1 × 1` corner Wilson loop (`x₁ = x₂ = 0`) in `Λ_2 = [0, 1]^4`. -/
theorem u1_d4_villain_area_and_perimeter_witness :
    (0 < (boxVillainWilsonExpect (isoL 2) (1 / 1000) 1 (boxRectLoopCurrent 2 1 1)).re ∧
      (boxVillainWilsonExpect (isoL 2) (1 / 1000) 1 (boxRectLoopCurrent 2 1 1)).re ≤ Real.exp (-250)) ∧
    (Real.exp (-434) ≤ (boxVillainWilsonExpect (isoL 2) 170 1 (boxRectLoopCurrent 2 1 1)).re ∧
      (boxVillainWilsonExpect (isoL 2) 170 1 (boxRectLoopCurrent 2 1 1)).re ≤ 1) := by
  have hConf := boxVillain_rect_area_law (β := 1 / 1000) (by norm_num) (by norm_num)
    (q := 1) one_ne_zero 2 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hCoul := boxVillain_rect_perimeter_law (β := 170) (by norm_num) (q := 1)
    2 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨hConf.1, hConf.2.trans_eq (by congr 1; norm_num)⟩,
    ⟨le_trans (Real.exp_le_exp.mpr (by norm_num)) hCoul.1, hCoul.2⟩⟩

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
