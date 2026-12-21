/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.HigherForm.PontryaginSquare4D

/-!
# 4D `PSU(N)` & `SO(N)` Fractional Instantons and `θ`-Periodicity Counterterms

This module formalizes four-dimensional fractional instanton numbers on closed oriented 4-manifolds
with symmetric integer intersection form `Q` and background center 2-form flux `B`:

1. **`PSU(N) = SU(N)/ℤ_N` Fractional Instanton Number:**
   `psunFracInstanton N Q B = -((N - 1) / (2N)) * 𝒫(B)` ('t Hooft 1979, Witten 2000), exact
   `ℤ_N`-class invariance mod `ℤ` under `B ↦ B + N • c`, minimal `1/N` quantum on Spin 4-manifolds
   (`S² × S²`, `T⁴`, `K3`), and the non-Spin `1/(2N)` half-integer phenomenon on `ℂℙ²` for even `N`
   (including `SO(3) = PSU(2)` giving `-1/4` on `ℂℙ²`, matching `p₁ ≡ 𝒫(w₂) mod 4`).
2. **`SO(N)` and `PSO(N)` Fractional Instanton Tables:**
   Exact fractional instanton numbers for `SO(3) = PSU(2)`, `SO(2k+1)` (`k ≥ 2`, integer on Spin
   manifolds and half-integer on non-Spin `ℂℙ²`), `PSO(4k+2)` (`ℤ₄` center, matching
   `PSO(6) = PSU(4)` and `PSO(10)`), and `PSO(4k)` (`ℤ₂ × ℤ₂` center with two fluxes `(B_s, B_c)`,
   matching `PSO(4) = SO(3) × SO(3)`, `SO(4k)` on the diagonal, `Ss(4k)` Spin-integrality parity,
   and exact `S₃` triality invariance of `PSO(8)` mod `ℤ`).
3. **4D `ℤ_N^{(1)}`-SPT Counterterm Family and `θ → θ + 2π` Anomaly Phase:**
   `sptCountertermPhase N p Q B = exp (2πi (p / (2N)) 𝒫(B))` with exact `p ↦ p + N` Spin
   periodicity and `thetaShiftPhase N Q B = exp (2πi ((N - 1) / (2N)) 𝒫(B))`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.GKKSAnomaly4D

open Matrix Complex Real EverythingIsALie.Topology.VanDerBlij
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. `U(1)` Rational Phase Primitives -/

/-- Rational-angle `U(1)` phase `exp (2πi x)` for `x ∈ ℚ`. -/
def phaseU1 (x : ℚ) : ℂ :=
  Complex.exp (2 * π * I * (x : ℂ))

lemma phaseU1_zero : phaseU1 0 = 1 := by
  simp [phaseU1]

lemma phaseU1_add (x y : ℚ) : phaseU1 (x + y) = phaseU1 x * phaseU1 y := by
  unfold phaseU1; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma phaseU1_neg (x : ℚ) : phaseU1 (-x) = (phaseU1 x)⁻¹ := by
  unfold phaseU1; rw [← Complex.exp_neg]; congr 1; push_cast; ring

lemma phaseU1_sub (x y : ℚ) : phaseU1 (x - y) = phaseU1 x * (phaseU1 y)⁻¹ := by
  rw [sub_eq_add_neg, phaseU1_add, phaseU1_neg]

lemma star_phaseU1 (x : ℚ) : star (phaseU1 x) = phaseU1 (-x) := by
  unfold phaseU1
  change (starRingEnd ℂ) (Complex.exp (2 * π * I * (x : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_ratCast, Rat.cast_neg]
  ring

lemma norm_phaseU1 (x : ℚ) : ‖phaseU1 x‖ = 1 := by
  unfold phaseU1
  have harg : 2 * π * I * (x : ℂ) = ((2 * π * (x : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma phaseU1_int (m : ℤ) : phaseU1 (m : ℚ) = 1 := by
  unfold phaseU1
  rw [Complex.exp_eq_one_iff]
  exact ⟨m, by push_cast; ring⟩

/-- Exact triviality criterion: `exp (2πi x) = 1` iff `x ∈ ℤ`. -/
theorem phaseU1_eq_one_iff (x : ℚ) : phaseU1 x = 1 ↔ ∃ m : ℤ, x = (m : ℚ) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have h2piI : (2 : ℂ) * π * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
    have hcx : (x : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc (2 : ℂ) * π * I * (x : ℂ) = (m : ℂ) * (2 * π * I) := hm
        _ = (2 : ℂ) * π * I * (m : ℂ) := by ring
    exact ⟨m, Rat.cast_injective (α := ℂ) (by simpa using hcx)⟩
  · rintro ⟨m, rfl⟩
    exact phaseU1_int m

lemma phaseU1_eq_iff_sub_int (x y : ℚ) : phaseU1 x = phaseU1 y ↔ ∃ m : ℤ, x - y = (m : ℚ) := by
  have hne : phaseU1 y ≠ 0 := Complex.exp_ne_zero _
  rw [← phaseU1_eq_one_iff (x - y), phaseU1_sub]
  constructor
  · intro h; rw [h, mul_inv_cancel₀ hne]
  · intro h
    calc phaseU1 x = (phaseU1 x * (phaseU1 y)⁻¹) * phaseU1 y := by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = 1 * phaseU1 y := by rw [h]
      _ = phaseU1 y := one_mul _

lemma phaseU1_half : phaseU1 (1 / 2) = -1 := by
  unfold phaseU1
  have harg : (2 : ℂ) * π * I * ((1 / 2 : ℚ) : ℂ) = π * I := by push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

lemma phaseU1_neg_half : phaseU1 (-(1 / 2)) = -1 := by
  rw [phaseU1_neg, phaseU1_half, inv_neg, inv_one]

/-! ### 2. 4D `PSU(N) = SU(N)/ℤ_N` Fractional Instanton Number -/

/-- Exact 4D `PSU(N) = SU(N)/ℤ_N` fractional instanton number
`ν(B) = -((N - 1) / (2N)) · 𝒫(B)` for an integer intersection form `Q` and flux lift `B`. -/
def psunFracInstanton (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) : ℚ :=
  -(((N : ℚ) - 1) / (2 * (N : ℚ))) * (pontryaginSquareLift Q B : ℚ)

/-- **Exact `ℤ_N`-Class Invariance mod `ℤ` (General Symmetric `Q`):** Shifting the integer lift
`B ↦ B + N • c` changes `psunFracInstanton N Q B` by an exact integer for every `N ≥ 1` and
every symmetric intersection form `Q` (Spin or non-Spin). -/
theorem psunFracInstanton_mod_int_well_defined_general {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (B c : Fin r → ℤ) :
    ∃ m : ℤ, psunFracInstanton N Q (B + (N : ℤ) • c) - psunFracInstanton N Q B = (m : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2dvd : (2 : ℤ) ∣ ((N : ℤ) * ((N : ℤ) - 1)) := by
    rcases Int.even_or_odd (N : ℤ) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * ((N : ℤ) - 1), by rw [hk]; ring⟩
    · exact ⟨(N : ℤ) * k, by rw [hk]; ring⟩
  obtain ⟨q, hq⟩ := h2dvd
  refine ⟨-((N : ℤ) - 1) * intersectionPairing Q B c - q * pontryaginSquareLift Q c, ?_⟩
  unfold psunFracInstanton
  rw [pontryaginSquareLift_shift hSymm (N : ℤ) B c]
  have hq_rat : ((N : ℚ) * ((N : ℚ) - 1)) = 2 * (q : ℚ) := by exact_mod_cast hq
  push_cast
  field_simp [hN0]
  linear_combination -((N : ℚ) * (pontryaginSquareLift Q c : ℚ)) * hq_rat

/-- **Spin `ℤ_N`-Class Invariance mod `ℤ`:** On any Spin 4-manifold (even symmetric `Q`) and any
`N ≥ 2`, shifting `B ↦ B + N • c` changes `psunFracInstanton N Q B` by an integer. -/
theorem psunFracInstanton_mod_int_well_defined {N r : ℕ} (hN : 2 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (_hEven : IsEvenIntersectionForm Q)
    (B c : Fin r → ℤ) :
    ∃ m : ℤ, psunFracInstanton N Q (B + (N : ℤ) • c) - psunFracInstanton N Q B = (m : ℚ) :=
  psunFracInstanton_mod_int_well_defined_general (by omega) hSymm B c

/-- **Spin `1/N` Denominator Quantization:** On any Spin 4-manifold (even symmetric `Q`),
`psunFracInstanton N Q B` is always an integer multiple of `1 / N`. -/
theorem psunFracInstanton_spin_denom {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q)
    (B : Fin r → ℤ) :
    ∃ k : ℤ, psunFracInstanton N Q B = (k : ℚ) / (N : ℚ) := by
  obtain ⟨m, hm⟩ := (isEvenIntersectionForm_iff_quad_even hSymm).mp hEven B
  refine ⟨-(((N : ℤ) - 1) * m), ?_⟩
  unfold psunFracInstanton
  rw [hm]
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hN0]

/-- Minimal `1/N` fractional instanton quantum achieved by unit flux `𝒫(B) = 2` on `S² × S²`,
`T⁴`, and `K3`: `ν = -(N - 1)/N = 1/N - 1`. -/
theorem psunFracInstanton_spin_unit_quantum {N : ℕ} (hN : 2 ≤ N) :
    psunFracInstanton N s2xs2Form s2xs2UnitFlux = -((N : ℚ) - 1) / (N : ℚ) ∧
    psunFracInstanton N t4Form t4UnitFlux = -((N : ℚ) - 1) / (N : ℚ) ∧
    psunFracInstanton N k3Form k3UnitFlux = -((N : ℚ) - 1) / (N : ℚ) ∧
    psunFracInstanton N s2xs2Form s2xs2UnitFlux + 1 = 1 / (N : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : ∀ {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ),
      pontryaginSquareLift Q B = 2 →
      psunFracInstanton N Q B = -((N : ℚ) - 1) / (N : ℚ) := by
    intro r Q B hP
    unfold psunFracInstanton
    rw [hP]; push_cast; field_simp [hN0]
  have hs := hval s2xs2Form s2xs2UnitFlux s2xs2_pontryagin_unit
  have ht := hval t4Form t4UnitFlux t4_pontryagin_unit
  have hk := hval k3Form k3UnitFlux k3_pontryagin_unit
  refine ⟨hs, ht, hk, ?_⟩
  rw [hs]; field_simp [hN0]; ring

/-- **Non-Spin `ℂℙ²` `1/(2N)` Half-Integer Dichotomy:** On `ℂℙ²` (`𝒫(![1]) = 1`),
`ν = -(N - 1)/(2N)` lies outside `(1/N) ℤ` iff `N` is even; for `SO(3) = PSU(2)` this yields
the exact quarter-instanton `ν = -1/4` matching `p₁ ≡ 𝒫(w₂) (mod 4)`. -/
theorem psunFracInstanton_cp2_dichotomy {N : ℕ} (hN : 2 ≤ N) :
    psunFracInstanton N cp2Form cp2UnitFlux = -((N : ℚ) - 1) / (2 * (N : ℚ)) ∧
    (Even N → ¬ ∃ k : ℤ, psunFracInstanton N cp2Form cp2UnitFlux = (k : ℚ) / (N : ℚ)) ∧
    (Odd N → ∃ k : ℤ, psunFracInstanton N cp2Form cp2UnitFlux = (k : ℚ) / (N : ℚ)) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : psunFracInstanton N cp2Form cp2UnitFlux = -((N : ℚ) - 1) / (2 * (N : ℚ)) := by
    unfold psunFracInstanton
    rw [cp2_pontryagin_unit]; push_cast; ring
  refine ⟨hval, ?_, ?_⟩
  · rintro ⟨m, hm⟩ ⟨k, hk⟩
    rw [hval] at hk
    have hmul : -((N : ℚ) - 1) = 2 * (k : ℚ) := by
      have := congrArg (fun x : ℚ => x * (2 * (N : ℚ))) hk
      field_simp [hN0] at this
      linarith
    have hint : -((N : ℤ) - 1) = 2 * k := by exact_mod_cast hmul
    omega
  · rintro ⟨m, hm⟩
    refine ⟨-(m : ℤ), ?_⟩
    rw [hval, hm]; push_cast; field_simp [hN0]; ring

/-- `SO(3) = PSU(2)` on `ℂℙ²` with `w₂ = 1` achieves exact quarter-instanton `ν = -1/4`. -/
theorem psu2_cp2_quarter_instanton :
    psunFracInstanton 2 cp2Form cp2UnitFlux = -(1 / 4) ∧
    4 * psunFracInstanton 2 cp2Form cp2UnitFlux = -(pontryaginSquareLift cp2Form cp2UnitFlux : ℚ) := by
  unfold psunFracInstanton
  rw [cp2_pontryagin_unit]
  norm_num

/-! ### 3. Exact 4D `SO(N)` and `PSO(N)` Fractional Instanton Numbers -/

/-- `SO(3) = PSU(2)` fractional instanton number `-(1/4) 𝒫(w₂)`. -/
def so3FracInstanton {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (w₂ : Fin r → ℤ) : ℚ :=
  -(1 / 4 : ℚ) * (pontryaginSquareLift Q w₂ : ℚ)

/-- `SO(2k + 1)` (`k ≥ 2`, `B_k` with center `ℤ₂`) fractional instanton number `-(1/2) 𝒫(w₂)`. -/
def soOddFracInstanton {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (w₂ : Fin r → ℤ) : ℚ :=
  -(1 / 2 : ℚ) * (pontryaginSquareLift Q w₂ : ℚ)

/-- `PSO(4k + 2) = Spin(4k + 2) / ℤ₄` (`D_{2k+1}`) fractional instanton number
`-((2k + 1) / 8) 𝒫(w₂)`. -/
def pso4kPlus2FracInstanton (k : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (w₂ : Fin r → ℤ) : ℚ :=
  -((2 * (k : ℚ) + 1) / 8) * (pontryaginSquareLift Q w₂ : ℚ)

/-- `PSO(4k) = Spin(4k) / (ℤ₂ × ℤ₂)` (`D_{2k}`) fractional instanton number for the two chiral
spinor `ℤ₂` background fluxes `(B_s, B_c)`:
`-(k / 4) 𝒫(B_s) - ((k - 1) / 2) (B_sᵀ Q B_c) - (k / 4) 𝒫(B_c)`. -/
def pso4kFracInstanton (k : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B_s B_c : Fin r → ℤ) : ℚ :=
  -((k : ℚ) / 4) * (pontryaginSquareLift Q B_s : ℚ) -
    (((k : ℚ) - 1) / 2) * (intersectionPairing Q B_s B_c : ℚ) -
    ((k : ℚ) / 4) * (pontryaginSquareLift Q B_c : ℚ)

theorem so3FracInstanton_eq_psu2 {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (w₂ : Fin r → ℤ) :
    so3FracInstanton Q w₂ = psunFracInstanton 2 Q w₂ := by
  unfold so3FracInstanton psunFracInstanton; norm_num

/-- `SO(2k + 1)` (`k ≥ 2`) fractional instanton number is `ℤ₂`-invariant mod `ℤ`, integral on every
Spin 4-manifold, and half-integral (`-1/2`) on non-Spin `ℂℙ²`. -/
theorem soOddFracInstanton_properties {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (w₂ c : Fin r → ℤ) :
    (∃ m : ℤ, soOddFracInstanton Q (w₂ + (2 : ℤ) • c) - soOddFracInstanton Q w₂ = (m : ℚ)) ∧
    (IsEvenIntersectionForm Q → ∃ m : ℤ, soOddFracInstanton Q w₂ = (m : ℚ)) ∧
    soOddFracInstanton cp2Form cp2UnitFlux = -(1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨-(2 * intersectionPairing Q w₂ c + 2 * pontryaginSquareLift Q c), ?_⟩
    unfold soOddFracInstanton
    rw [pontryaginSquareLift_shift hSymm 2 w₂ c]
    push_cast; ring
  · intro hEven
    obtain ⟨m, hm⟩ := (isEvenIntersectionForm_iff_quad_even hSymm).mp hEven w₂
    refine ⟨-m, ?_⟩
    unfold soOddFracInstanton; rw [hm]; push_cast; ring
  · unfold soOddFracInstanton; rw [cp2_pontryagin_unit]; norm_num

/-- `PSO(4k + 2)` (`ℤ₄` center): exact `ℤ₄`-invariance mod `ℤ`, isomorphism `PSO(6) = PSU(4)`,
`SO(4k + 2)` index-2 subgroup matching `SO(2k + 1)` mod `ℤ`, and `PSO(10)` benchmark on `S² × S²`. -/
theorem pso4kPlus2FracInstanton_properties (k : ℕ) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) (w₂ c : Fin r → ℤ) :
    (∃ m : ℤ, pso4kPlus2FracInstanton k Q (w₂ + (4 : ℤ) • c) -
        pso4kPlus2FracInstanton k Q w₂ = (m : ℚ)) ∧
    (pso4kPlus2FracInstanton 1 Q w₂ = psunFracInstanton 4 Q w₂) ∧
    (∃ m : ℤ, pso4kPlus2FracInstanton k Q ((2 : ℤ) • w₂) - soOddFracInstanton Q w₂ = (m : ℚ)) ∧
    (pso4kPlus2FracInstanton 2 s2xs2Form s2xs2UnitFlux = -(5 / 4)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨-(2 * (k : ℤ) + 1) * (intersectionPairing Q w₂ c + 2 * pontryaginSquareLift Q c), ?_⟩
    unfold pso4kPlus2FracInstanton
    rw [pontryaginSquareLift_shift hSymm 4 w₂ c]
    push_cast; ring
  · unfold pso4kPlus2FracInstanton psunFracInstanton; norm_num
  · refine ⟨-(k : ℤ) * pontryaginSquareLift Q w₂, ?_⟩
    unfold pso4kPlus2FracInstanton soOddFracInstanton
    rw [pontryaginSquareLift_smul]
    push_cast; ring
  · unfold pso4kPlus2FracInstanton; rw [s2xs2_pontryagin_unit]; norm_num

/-- `PSO(4k)` (`ℤ₂ × ℤ₂` center): exact `ℤ₂ × ℤ₂`-invariance mod `ℤ`, `PSO(4) = SO(3) × SO(3)`
factorization, diagonal `SO(4k)` matching `-(1/2) 𝒫(w₂)` mod `ℤ`, `PSO(8)` `S₃` triality invariance
mod `ℤ`, and `Ss(4k)` Spin-integrality parity. -/
theorem pso4kFracInstanton_properties (k : ℕ) {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) (B_s B_c c_s c_c : Fin r → ℤ) :
    (∃ m : ℤ, pso4kFracInstanton k Q (B_s + (2 : ℤ) • c_s) (B_c + (2 : ℤ) • c_c) -
        pso4kFracInstanton k Q B_s B_c = (m : ℚ)) ∧
    (pso4kFracInstanton 1 Q B_s B_c = so3FracInstanton Q B_s + so3FracInstanton Q B_c) ∧
    (∃ m : ℤ, pso4kFracInstanton k Q B_s B_s - soOddFracInstanton Q B_s = (m : ℚ)) ∧
    (∃ m : ℤ, pso4kFracInstanton 2 Q B_s (B_s + B_c) - pso4kFracInstanton 2 Q B_s B_c = (m : ℚ)) ∧
    (pso4kFracInstanton k Q B_c B_s = pso4kFracInstanton k Q B_s B_c) ∧
    (pso4kFracInstanton k s2xs2Form s2xs2UnitFlux 0 = -(k : ℚ) / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨-(k : ℤ) * (intersectionPairing Q B_s c_s + pontryaginSquareLift Q c_s +
        intersectionPairing Q B_c c_c + pontryaginSquareLift Q c_c) -
      ((k : ℤ) - 1) * (intersectionPairing Q B_s c_c + intersectionPairing Q c_s B_c +
        2 * intersectionPairing Q c_s c_c), ?_⟩
    unfold pso4kFracInstanton
    rw [pontryaginSquareLift_shift hSymm 2 B_s c_s, pontryaginSquareLift_shift hSymm 2 B_c c_c,
      intersectionPairing_add_left, intersectionPairing_add_right, intersectionPairing_add_right,
      intersectionPairing_smul_left, intersectionPairing_smul_left,
      intersectionPairing_smul_right, intersectionPairing_smul_right]
    push_cast; ring
  · unfold pso4kFracInstanton so3FracInstanton; push_cast; ring
  · refine ⟨-((k : ℤ) - 1) * pontryaginSquareLift Q B_s, ?_⟩
    unfold pso4kFracInstanton soOddFracInstanton pontryaginSquareLift
    push_cast; ring
  · refine ⟨-(pontryaginSquareLift Q B_s + intersectionPairing Q B_s B_c), ?_⟩
    unfold pso4kFracInstanton
    rw [pontryaginSquareLift_add hSymm B_s B_c, intersectionPairing_add_right]
    change -(2 / 4 : ℚ) * _ - _ - _ - _ = _
    unfold pontryaginSquareLift
    push_cast; ring
  · unfold pso4kFracInstanton
    rw [intersectionPairing_symm hSymm B_c B_s]; ring
  · unfold pso4kFracInstanton
    rw [s2xs2_pontryagin_unit, pontryaginSquareLift_zero]
    simp [intersectionPairing, Matrix.mulVec_zero, dotProduct_zero]
    ring

/-! ### 4. Local 4D SPT Counterterm Family and `θ → θ + 2π` Anomalous Shift -/

/-- Local 4D `ℤ_N^{(1)}`-SPT counterterm phase `exp (2πi (p / (2N)) 𝒫(B))` for level `p ∈ ℤ`. -/
def sptCountertermPhase (N : ℕ) (p : ℤ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) : ℂ :=
  phaseU1 (((p : ℚ) / (2 * (N : ℚ))) * (pontryaginSquareLift Q B : ℚ))

/-- Anomalous `θ → θ + 2π` transformation phase `exp (2πi ((N - 1) / (2N)) 𝒫(B))` of 4D `SU(N)`
Yang–Mills coupled to a background `ℤ_N^{(1)}` 2-form gauge field `B`. -/
def thetaShiftPhase (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) : ℂ :=
  phaseU1 ((((N : ℚ) - 1) / (2 * (N : ℚ))) * (pontryaginSquareLift Q B : ℚ))

lemma sptCountertermPhase_zero_level (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) :
    sptCountertermPhase N 0 Q B = 1 := by
  simp [sptCountertermPhase, phaseU1_zero]

lemma sptCountertermPhase_add_level (N : ℕ) (p₁ p₂ : ℤ) {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    sptCountertermPhase N (p₁ + p₂) Q B =
      sptCountertermPhase N p₁ Q B * sptCountertermPhase N p₂ Q B := by
  unfold sptCountertermPhase
  rw [← phaseU1_add]; congr 1; push_cast; ring

lemma sptCountertermPhase_neg_level (N : ℕ) (p : ℤ) {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    sptCountertermPhase N (-p) Q B = (sptCountertermPhase N p Q B)⁻¹ := by
  unfold sptCountertermPhase
  rw [← phaseU1_neg]; congr 1; push_cast; ring

lemma star_sptCountertermPhase (N : ℕ) (p : ℤ) {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    star (sptCountertermPhase N p Q B) = sptCountertermPhase N (-p) Q B := by
  unfold sptCountertermPhase
  rw [star_phaseU1]; congr 1; push_cast; ring

lemma norm_sptCountertermPhase (N : ℕ) (p : ℤ) {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    ‖sptCountertermPhase N p Q B‖ = 1 :=
  norm_phaseU1 _

/-- **Exact Spin `p ↦ p + N` Periodicity of 4D `ℤ_N^{(1)}`-SPT Counterterms:** On every Spin
4-manifold (even symmetric `Q`), `𝒫(B)` is even, so shifting `p ↦ p + N` is strictly trivial. -/
theorem sptCountertermPhase_shift_N {N r : ℕ} (hN : 1 ≤ N) (p : ℤ)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q)
    (B : Fin r → ℤ) :
    sptCountertermPhase N (p + (N : ℤ)) Q B = sptCountertermPhase N p Q B := by
  rw [sptCountertermPhase_add_level]
  suffices h1 : sptCountertermPhase N (N : ℤ) Q B = 1 by rw [h1, mul_one]
  obtain ⟨m, hm⟩ := (isEvenIntersectionForm_iff_quad_even hSymm).mp hEven B
  unfold sptCountertermPhase
  rw [phaseU1_eq_one_iff]
  refine ⟨m, ?_⟩
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hm]; push_cast; field_simp [hN0]

/-- **Spin Gauge Invariance of 4D SPT Counterterms:** Shifting `B ↦ B + N • c` leaves
`sptCountertermPhase N p Q B` strictly invariant on every Spin 4-manifold. -/
theorem sptCountertermPhase_well_defined_Spin {N r : ℕ} (hN : 1 ≤ N) (p : ℤ)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q)
    (B c : Fin r → ℤ) :
    sptCountertermPhase N p Q (B + (N : ℤ) • c) = sptCountertermPhase N p Q B := by
  unfold sptCountertermPhase
  rw [phaseU1_eq_iff_sub_int]
  have hmod := pontryaginSquare_mod_2N_well_defined hSymm hEven (N : ℤ) B c
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
  refine ⟨p * k, ?_⟩
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiff : (pontryaginSquareLift Q (B + (N : ℤ) • c) : ℚ) - (pontryaginSquareLift Q B : ℚ) =
      2 * (N : ℚ) * (k : ℚ) := by exact_mod_cast hk
  calc ((p : ℚ) / (2 * (N : ℚ))) * (pontryaginSquareLift Q (B + (N : ℤ) • c) : ℚ) -
        ((p : ℚ) / (2 * (N : ℚ))) * (pontryaginSquareLift Q B : ℚ)
      = ((p : ℚ) / (2 * (N : ℚ))) *
          ((pontryaginSquareLift Q (B + (N : ℤ) • c) : ℚ) - (pontryaginSquareLift Q B : ℚ)) := by ring
    _ = ((p : ℚ) / (2 * (N : ℚ))) * (2 * (N : ℚ) * (k : ℚ)) := by rw [hdiff]
    _ = ((p * k : ℤ) : ℚ) := by push_cast; field_simp [hN0]

lemma thetaShiftPhase_eq_neg_instanton (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) :
    thetaShiftPhase N Q B = phaseU1 (-psunFracInstanton N Q B) := by
  unfold thetaShiftPhase psunFracInstanton; congr 1; ring

lemma thetaShiftPhase_eq_spt (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    thetaShiftPhase N Q B = sptCountertermPhase N ((N : ℤ) - 1) Q B := by
  unfold thetaShiftPhase sptCountertermPhase; congr 1; push_cast; ring

lemma norm_thetaShiftPhase (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    ‖thetaShiftPhase N Q B‖ = 1 :=
  norm_phaseU1 _

/-- On any Spin 4-manifold, `(thetaShiftPhase N Q B)⁻¹ = sptCountertermPhase N 1 Q B`: shifting
`θ → θ + 2π` multiplies `Z(θ; B)` by the generator `p = 1` of the 4D `ℤ_N^{(1)}`-SPT group `ℤ_N`. -/
theorem thetaShiftPhase_inv_eq_spt_one {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q)
    (B : Fin r → ℤ) :
    (thetaShiftPhase N Q B)⁻¹ = sptCountertermPhase N 1 Q B := by
  rw [thetaShiftPhase_eq_spt, ← sptCountertermPhase_neg_level]
  have hshift := sptCountertermPhase_shift_N hN (-((N : ℤ) - 1)) hSymm hEven B
  have h1 : -((N : ℤ) - 1) + (N : ℤ) = 1 := by ring
  rw [h1] at hshift
  exact hshift.symm

/-- `thetaShiftPhase N Q B` is strictly invariant under `B ↦ B + N • c` on every symmetric
4-manifold (Spin or non-Spin). -/
theorem thetaShiftPhase_well_defined {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (B c : Fin r → ℤ) :
    thetaShiftPhase N Q (B + (N : ℤ) • c) = thetaShiftPhase N Q B := by
  rw [thetaShiftPhase_eq_neg_instanton, thetaShiftPhase_eq_neg_instanton, phaseU1_eq_iff_sub_int]
  obtain ⟨m, hm⟩ := psunFracInstanton_mod_int_well_defined_general hN hSymm B c
  exact ⟨-m, by push_cast; linarith⟩

/-- For every `N ≥ 2`, `thetaShiftPhase` is nontrivial on `S² × S²` (`P(B) = 2`), establishing
that `θ → θ + 2π` is anomalous in the presence of a `ℤ_N^{(1)}` background field `B`. -/
theorem thetaShiftPhase_s2xs2_ne_one {N : ℕ} (hN : 2 ≤ N) :
    thetaShiftPhase N s2xs2Form s2xs2UnitFlux ≠ 1 := by
  intro h1
  rw [thetaShiftPhase_eq_neg_instanton, phaseU1_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have hu := (psunFracInstanton_spin_unit_quantum hN).1
  rw [hu] at hm
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ((N : ℚ) - 1) = (m : ℚ) * (N : ℚ) := by
    have := congrArg (fun x : ℚ => x * (N : ℚ)) hm
    field_simp [hN0] at this
    linarith
  have hint : (N : ℤ) - 1 = m * (N : ℤ) := by exact_mod_cast hmul
  have hdvd : (N : ℤ) ∣ 1 := ⟨1 - m, by linarith⟩
  have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd
  omega

/-! ### 5. Master Summary Theorem -/

/-- **Master Summary Theorem for 4D `PSU(N)` & `SO(N)` Fractional Instantons and `θ`-Shift
Phases.** -/
theorem psun_fractional_instantons_4d_master :
    (∀ {N r : ℕ} (_ : 2 ≤ N) (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm →
      IsEvenIntersectionForm Q → ∀ B c : Fin r → ℤ,
        ∃ m : ℤ, psunFracInstanton N Q (B + (N : ℤ) • c) - psunFracInstanton N Q B = (m : ℚ)) ∧
    (∀ {N : ℕ}, 2 ≤ N →
      psunFracInstanton N s2xs2Form s2xs2UnitFlux + 1 = 1 / (N : ℚ) ∧
      thetaShiftPhase N s2xs2Form s2xs2UnitFlux ≠ 1) ∧
    (psunFracInstanton 2 cp2Form cp2UnitFlux = -(1 / 4)) ∧
    (∀ {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}, Q.IsSymm → ∀ w₂ : Fin r → ℤ,
      so3FracInstanton Q w₂ = psunFracInstanton 2 Q w₂ ∧
      pso4kPlus2FracInstanton 1 Q w₂ = psunFracInstanton 4 Q w₂) ∧
    (∀ {N r : ℕ} (_ : 1 ≤ N) (p : ℤ) (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm →
      IsEvenIntersectionForm Q → ∀ B : Fin r → ℤ,
        sptCountertermPhase N (p + (N : ℤ)) Q B = sptCountertermPhase N p Q B ∧
        (thetaShiftPhase N Q B)⁻¹ = sptCountertermPhase N 1 Q B) :=
  ⟨fun hN _ hS hE B c => psunFracInstanton_mod_int_well_defined hN hS hE B c,
   fun hN => ⟨(psunFracInstanton_spin_unit_quantum hN).2.2.2, thetaShiftPhase_s2xs2_ne_one hN⟩,
   psu2_cp2_quarter_instanton.1,
   fun hS w₂ => ⟨so3FracInstanton_eq_psu2 _ _, (pso4kPlus2FracInstanton_properties 1 hS w₂ 0).2.1⟩,
   fun hN p _ hS hE B => ⟨sptCountertermPhase_shift_N hN p hS hE B,
     thetaShiftPhase_inv_eq_spt_one hN hS hE B⟩⟩

end

end EverythingIsALie.GeneralizedSymmetries.GKKSAnomaly4D
