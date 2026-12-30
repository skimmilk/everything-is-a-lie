/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.PSUNFractionalInstantons4D
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.MaximalTorusChernWeil4D

/-!
# Intersection-Lattice Characteristic-Number Formulas for `SO(N)` and `PSO(N)` Families

This module derives the 4D fractional instanton coefficients of `SO(3)`, `SO(2k + 1)` (`k ≥ 2`),
`PSO(4k + 2)`, and `PSO(4k)` from basic-coroot trace normalizations, spinor weight pairings, and
the maximal-torus characteristic-number quadratic form computed on an abstract symmetric integer
intersection lattice `(ℤʳ, Q)`:

1. **Basic-Coroot Normalization & `B_1` vs. `B_k`/`D_n` Factor-of-2 Jump:** In the vector
   representation (`Tr_vec(h²) = 2 ∑ h_a²`), the minimal `Spin(3)` coroot `h = (2)` has
   `Tr_vec(H_α²) = 8` (giving `-(1/4) p₁`), whereas for `Spin(2k + 1)` (`k ≥ 2`) and `Spin(2n)`
   (`n ≥ 2`) the long coroot `h = e₀ - e₁` has `Tr_vec(H_α²) = 4` (giving `-(1/2) p₁`).
2. **`SO(3)` and `SO(2k + 1)` (`k ≥ 2`):** On integer vectors `x_a ∈ ℤʳ` representing 2-plane Euler
   classes with `w₂ = ∑ x_a`, we prove exact mod-`ℤ` agreement with `so3FracInstanton = psunFracInstanton 2`
   and `soOddFracInstanton`.
3. **`PSO(4k + 2) = Spin(4k + 2) / ℤ₄` (`D_{2k+1}`):** On half-integer coweight vectors
   `h_a = (1/2) u_a` with root-lattice integrality (`u_a ≡ u_b [ZMOD 2]`) and `ℤ₄` spinor flux
   `w₂ ≡ ∑ u_a [ZMOD 4]`, we prove `-(1/2) ∑ h_aᵀ Q h_a ≡ pso4kPlus2FracInstanton k Q w₂ (mod ℤ)`.
4. **`PSO(4k) = Spin(4k) / (ℤ₂ × ℤ₂)` (`D_{2k}`, `k ≥ 1`):** On half-integer coweight vectors with
   chiral spinor fluxes `(B_s, B_c)`, we prove exact mod-`ℤ` agreement with `pso4kFracInstanton`,
   recover `PSO(4) = SO(3) × SO(3)`, and derive `PSO(8)` triality invariance from an explicit
   orthogonal `4 × 4` Cartan automorphism.

Scope: This module proves the characteristic-number formulas on an abstract symmetric integer
intersection lattice `(ℤʳ, Q)`. No smooth `SO(N)`/`PSO(N)` bundle or curvature integral is
constructed here.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open scoped Matrix BigOperators

/-! ### 1. Basic-Coroot Normalization (`B_1` vs. `B_k` (`k ≥ 2`) and `D_n` (`n ≥ 2`)) -/

/-- Quadratic trace `Tr_vec(h²) = 2 ∑ h_a²` of a rank-`m` orthogonal Cartan element `h : Fin m → ℚ`
in the complexified vector representation (`2 × 2` blocks with eigenvalues `±h_a`). -/
def vecTraceSq {m : ℕ} (h : Fin m → ℚ) : ℚ :=
  2 * ∑ a : Fin m, (h a) ^ 2

/-- Minimal `Spin(3)` (`B_1`) coroot `H_α = (2)` (pairs to `±1` with spinor weight `±1/2`). -/
def so3BasicCoroot : Fin 1 → ℚ := ![2]

/-- Long-root coroot `H_α = e₀ - e₁` of `Spin(2m + 1)` (`m ≥ 2`) and `Spin(2m)` (`m ≥ 2`). -/
def longBasicCoroot (m : ℕ) : Fin m → ℚ :=
  fun a => if a.1 = 0 then 1 else if a.1 = 1 then -1 else 0

/-- Exact factor-of-2 Dynkin-index jump between `B_1` (`Tr_vec(H_α²) = 8`, giving `-(1/4) p₁`)
and `B_m`/`D_m` (`m ≥ 2`, `Tr_vec(H_α²) = 4`, giving `-(1/2) p₁`). -/
theorem basicCoroot_normalization_jump {m : ℕ} (hm : 2 ≤ m) :
    vecTraceSq so3BasicCoroot = 8 ∧
    vecTraceSq (longBasicCoroot m) = 4 ∧
    (∀ h : Fin 1 → ℚ, -(1 / vecTraceSq so3BasicCoroot) * vecTraceSq h = -(1 / 4 : ℚ) * (h 0) ^ 2) ∧
    (∀ h : Fin m → ℚ,
      -(1 / vecTraceSq (longBasicCoroot m)) * vecTraceSq h =
        -(1 / 2 : ℚ) * ∑ a : Fin m, (h a) ^ 2) := by
  have hso3 : vecTraceSq so3BasicCoroot = 8 := by
    unfold vecTraceSq so3BasicCoroot; norm_num
  have hlong : vecTraceSq (longBasicCoroot m) = 4 := by
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hne : i1 ≠ i0 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    unfold vecTraceSq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩)]
    have h0 : (longBasicCoroot m i0) ^ 2 = 1 := by simp [longBasicCoroot, i0]
    have h1 : (longBasicCoroot m i1) ^ 2 = 1 := by simp [longBasicCoroot, i1]
    have hrest : ∑ a ∈ (Finset.univ.erase i0).erase i1, (longBasicCoroot m a) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have ha1 : a ≠ i1 := (Finset.mem_erase.mp ha).1
      have ha0 : a ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      have hne0 : a.1 ≠ 0 := fun h => ha0 (Fin.ext h)
      have hne1 : a.1 ≠ 1 := fun h => ha1 (Fin.ext h)
      simp [longBasicCoroot, hne0, hne1]
    rw [h0, h1, hrest]; norm_num
  refine ⟨hso3, hlong, ?_, ?_⟩
  · intro h; rw [hso3]; unfold vecTraceSq; simp; ring
  · intro h; rw [hlong]; unfold vecTraceSq; ring

/-! ### 2. `SO(3)` (`B_1`) and `SO(2k + 1)` (`B_k`, `k ≥ 2`) Split Bundles -/

/-- First Pontryagin class `p₁(E₁ ⊕ ⋯ ⊕ E_m ⊕ ℝ) = ∑ 𝒫(x_a) ∈ ℤ` of a split oriented bundle. -/
def p1OfEulerClasses {m r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (x : Fin m → Fin r → ℤ) : ℤ :=
  ∑ a : Fin m, pontryaginSquareLift Q (x a)

/-- Integer lift of `w₂(E₁ ⊕ ⋯ ⊕ E_m ⊕ ℝ) = ∑ x_a (mod 2)`. -/
def w2OfEulerClasses {m r : ℕ} (x : Fin m → Fin r → ℤ) : Fin r → ℤ :=
  ∑ a : Fin m, x a

/-- First-principles `Spin(3)` (`B_1`) Chern–Weil instanton number `-(1/4) p₁(E)` of a split
`SO(3)` bundle `E = E₁ ⊕ ℝ`. -/
def so3ChernWeilInstanton {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (x : Fin 1 → Fin r → ℤ) : ℚ :=
  -(1 / 4 : ℚ) * (p1OfEulerClasses Q x : ℚ)

/-- First-principles `Spin(2k + 1)` (`B_k`, `k ≥ 2`) Chern–Weil instanton number `-(1/2) p₁(E)`
of a split `SO(2k + 1)` bundle `E = E₁ ⊕ ⋯ ⊕ E_k ⊕ ℝ`. -/
def soOddChernWeilInstanton {k r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (x : Fin k → Fin r → ℤ) : ℚ :=
  -(1 / 2 : ℚ) * (p1OfEulerClasses Q x : ℚ)

/-- Exact derivation of `so3FracInstanton = psunFracInstanton 2` (and mod-`ℤ` invariance under
changing the `w₂` lift) from `-(1/4) p₁(E)`. -/
theorem so3ChernWeilInstanton_derivation {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (x : Fin 1 → Fin r → ℤ) (w₂ : Fin r → ℤ)
    (hw : ∀ c : Fin r, w2OfEulerClasses x c ≡ w₂ c [ZMOD 2]) :
    so3ChernWeilInstanton Q x = so3FracInstanton Q (w2OfEulerClasses x) ∧
    so3ChernWeilInstanton Q x = psunFracInstanton 2 Q (w2OfEulerClasses x) ∧
    (∃ m : ℤ, so3ChernWeilInstanton Q x - so3FracInstanton Q w₂ = (m : ℚ)) := by
  have hex : so3ChernWeilInstanton Q x = so3FracInstanton Q (w2OfEulerClasses x) := by
    unfold so3ChernWeilInstanton p1OfEulerClasses so3FracInstanton w2OfEulerClasses
    simp
  refine ⟨hex, hex.trans (so3FracInstanton_eq_psu2 Q _), ?_⟩
  have hdiff : ∀ c : Fin r, ∃ q : ℤ, w2OfEulerClasses x c = w₂ c + 2 * q := by
    intro c
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hw c).symm
    exact ⟨q, by linarith⟩
  choose q hq using hdiff
  have hvec : w2OfEulerClasses x = w₂ + (2 : ℤ) • q := by ext c; simp [hq c]
  obtain ⟨m, hm⟩ := psunFracInstanton_mod_int_well_defined_general (N := 2) (by omega) hSymm w₂ q
  refine ⟨m, ?_⟩
  rw [hex, hvec, so3FracInstanton_eq_psu2, so3FracInstanton_eq_psu2]
  exact hm

/-- Exact first-principles derivation of `soOddFracInstanton` for `SO(2k + 1)` (`k ≥ 2`) from
`-(1/2) p₁(E)`: exact splitting identity `-(1/2) p₁(E) = c₂(x) + soOddFracInstanton Q (∑ x_a)` and
unconditional mod-`ℤ` equality for every `w₂` lift. -/
theorem soOddChernWeilInstanton_derivation {k r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) (x : Fin k → Fin r → ℤ) (w₂ : Fin r → ℤ)
    (hw : ∀ c : Fin r, w2OfEulerClasses x c ≡ w₂ c [ZMOD 2]) :
    soOddChernWeilInstanton Q x =
      (c2OfLineSum Q x : ℚ) + soOddFracInstanton Q (w2OfEulerClasses x) ∧
    (∃ m : ℤ, soOddChernWeilInstanton Q x - soOddFracInstanton Q w₂ = (m : ℚ)) := by
  have hex : soOddChernWeilInstanton Q x =
      (c2OfLineSum Q x : ℚ) + soOddFracInstanton Q (w2OfEulerClasses x) := by
    unfold soOddChernWeilInstanton p1OfEulerClasses soOddFracInstanton w2OfEulerClasses
    have hsp : (pontryaginSquareLift Q (∑ a : Fin k, x a) : ℚ) =
        (∑ a : Fin k, (pontryaginSquareLift Q (x a) : ℚ)) + 2 * (c2OfLineSum Q x : ℚ) := by
      exact_mod_cast pontryaginSquareLift_sum_eq hSymm x
    push_cast; linarith
  refine ⟨hex, ?_⟩
  have hdiff : ∀ c : Fin r, ∃ q : ℤ, w2OfEulerClasses x c = w₂ c + 2 * q := by
    intro c
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hw c).symm
    exact ⟨q, by linarith⟩
  choose q hq using hdiff
  have hvec : w2OfEulerClasses x = w₂ + (2 : ℤ) • q := by ext c; simp [hq c]
  obtain ⟨m, hm⟩ := (soOddFracInstanton_properties hSymm w₂ q).1
  refine ⟨c2OfLineSum Q x + m, ?_⟩
  rw [hex, hvec]; push_cast; linarith

/-! ### 3. `PSO(4k + 2) = Spin(4k + 2) / ℤ₄` (`D_{2k+1}`) Spinor-Weight Derivation -/

/-- Root-lattice parity equivalence: `u : Fin n → Fin r → ℤ` has all components of the same
parity (`∀ a b c, u a c ≡ u b c [ZMOD 2]`, ensuring `h_a = (1/2) u_a` pairs integrally with every
`D_n` root `±e_a ± e_b`) iff `u a = base + 2 • m a` for some `base` and `m`. -/
lemma same_parity_iff_exists_base_m {n r : ℕ} (hn : 1 ≤ n) (u : Fin n → Fin r → ℤ) :
    (∀ a b : Fin n, ∀ c : Fin r, u a c ≡ u b c [ZMOD 2]) ↔
      ∃ (base : Fin r → ℤ) (m : Fin n → Fin r → ℤ), ∀ a : Fin n, u a = base + (2 : ℤ) • m a := by
  constructor
  · intro hpar
    let a0 : Fin n := ⟨0, by omega⟩
    have hex : ∀ (a : Fin n) (c : Fin r), ∃ q : ℤ, u a c = u a0 c + 2 * q := by
      intro a c
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hpar a a0 c).symm
      exact ⟨q, by linarith⟩
    refine ⟨u a0, fun a c => Classical.choose (hex a c), fun a => ?_⟩
    ext c
    exact (Classical.choose_spec (hex a c)).trans (by simp)
  · rintro ⟨base, m, hu⟩ a b c
    rw [hu a, hu b, Int.modEq_iff_dvd]
    refine ⟨m b c - m a c, ?_⟩
    simp; ring

/-- First-principles `Spin(2n)` Chern–Weil instanton number `-(1/2) ∑ (u_a / 2)ᵀ Q (u_a / 2)`
for a maximal-torus `PSO(2n)` bundle with Cartan curvature classes `h_a = (1/2) u_a`. -/
def psoEvenChernWeilInstanton (n : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (u : Fin n → Fin r → ℤ) : ℚ :=
  -(1 / 2 : ℚ) * ∑ a : Fin n, quadFormRat Q (fun c => (u a c : ℚ) / 2)

lemma psoEvenChernWeilInstanton_eq (n : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (u : Fin n → Fin r → ℤ) :
    psoEvenChernWeilInstanton n Q u =
      -(1 / 8 : ℚ) * ∑ a : Fin n, (pontryaginSquareLift Q (u a) : ℚ) := by
  unfold psoEvenChernWeilInstanton
  have hterm : ∀ a : Fin n,
      quadFormRat Q (fun c => (u a c : ℚ) / 2) =
        (1 / 4 : ℚ) * (pontryaginSquareLift Q (u a) : ℚ) := by
    intro a
    have hsmul : (fun c => (u a c : ℚ) / 2) = (1 / 2 : ℚ) • (fun c => (u a c : ℚ)) := by
      ext c; simp [div_eq_mul_inv, mul_comm]
    rw [hsmul]
    unfold quadFormRat
    rw [intersectionPairingRat_smul_left, intersectionPairingRat_smul_right,
      intersectionPairingRat_cast]
    change (1 / 2 : ℚ) * ((1 / 2 : ℚ) * (pontryaginSquareLift Q (u a) : ℚ)) = _
    ring
  simp_rw [hterm, ← Finset.mul_sum]; ring

/-- Exact `ℤ₄` spinor center flux `w₂ = ∑_{a=1}^{2k+1} u_a (mod 4)` of a maximal-torus
`PSO(4k + 2)` bundle `h_a = (1/2) u_a`, arising from `⟨h, ω_+⟩ = (1/4) ∑ u_a`. -/
def pso4kPlus2SpinorFlux {k r : ℕ} (u : Fin (2 * k + 1) → Fin r → ℤ) : Fin r → ℤ :=
  ∑ a : Fin (2 * k + 1), u a

/-- **First-Principles `PSO(4k + 2)` Derivation (`D_{2k+1}`, `ℤ₄` Center):**
For EVERY `k : ℕ`, EVERY symmetric integer intersection form `Q` (Spin or non-Spin), EVERY
maximal-torus `PSO(4k + 2)` bundle `u` satisfying root-lattice integrality
(`∀ a b c, u a c ≡ u b c [ZMOD 2]`), and EVERY `w₂ : Fin r → ℤ` representing its `ℤ₄` spinor
center flux (`∀ c, pso4kPlus2SpinorFlux u c ≡ w₂ c [ZMOD 4]`),
`psoEvenChernWeilInstanton (2k + 1) Q u ≡ pso4kPlus2FracInstanton k Q w₂ = -((2k + 1)/8) 𝒫(w₂) (mod ℤ)`. -/
theorem pso4kPlus2ChernWeilInstanton_mod_int (k : ℕ) {r : ℕ}
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (u : Fin (2 * k + 1) → Fin r → ℤ)
    (hpar : ∀ a b : Fin (2 * k + 1), ∀ c : Fin r, u a c ≡ u b c [ZMOD 2])
    (w₂ : Fin r → ℤ)
    (hw : ∀ c : Fin r, pso4kPlus2SpinorFlux u c ≡ w₂ c [ZMOD 4]) :
    ∃ m_int : ℤ,
      psoEvenChernWeilInstanton (2 * k + 1) Q u - pso4kPlus2FracInstanton k Q w₂ = (m_int : ℚ) := by
  obtain ⟨base, m, hu⟩ := (same_parity_iff_exists_base_m (by omega) u).mp hpar
  set M : Fin r → ℤ := ∑ a : Fin (2 * k + 1), m a
  have hflux_eq : pso4kPlus2SpinorFlux u = (2 * (k : ℤ) + 1) • base + (2 : ℤ) • M := by
    ext c
    unfold pso4kPlus2SpinorFlux
    simp only [Finset.sum_apply, hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, nsmul_eq_mul, M]
    push_cast; ring
  have h2dvd : (2 : ℤ) ∣ ((k : ℤ) * ((k : ℤ) + 1)) := by
    rcases Int.even_or_odd (k : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * ((k : ℤ) + 1), by rw [ht]; ring⟩
    · exact ⟨(k : ℤ) * (t + 1), by rw [ht]; ring⟩
  obtain ⟨t, ht⟩ := h2dvd
  have hbase_diff :
      psoEvenChernWeilInstanton (2 * k + 1) Q u -
        pso4kPlus2FracInstanton k Q (pso4kPlus2SpinorFlux u) =
      (((2 * (k : ℤ) + 1) * t * pontryaginSquareLift Q base +
        2 * (k : ℤ) * ((k : ℤ) + 1) * intersectionPairing Q base M +
        (k : ℤ) * pontryaginSquareLift Q M + c2OfLineSum Q m : ℤ) : ℚ) := by
    rw [psoEvenChernWeilInstanton_eq, hflux_eq]
    have hsum_u : (∑ a : Fin (2 * k + 1), (pontryaginSquareLift Q (u a) : ℚ)) =
        (2 * (k : ℚ) + 1) * (pontryaginSquareLift Q base : ℚ) +
          4 * (intersectionPairing Q base M : ℚ) +
          4 * (∑ a : Fin (2 * k + 1), (pontryaginSquareLift Q (m a) : ℚ)) := by
      have hterm : ∀ a : Fin (2 * k + 1),
          (pontryaginSquareLift Q (u a) : ℚ) =
            (pontryaginSquareLift Q base : ℚ) +
              4 * (intersectionPairing Q base (m a) : ℚ) +
              4 * (pontryaginSquareLift Q (m a) : ℚ) := by
        intro a
        rw [hu a, pontryaginSquareLift_shift hSymm 2 base (m a)]
        push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
      have hpair : (∑ a : Fin (2 * k + 1), (intersectionPairing Q base (m a) : ℚ)) =
          (intersectionPairing Q base M : ℚ) := by
        have hZ : ∑ a : Fin (2 * k + 1), intersectionPairing Q base (m a) =
            intersectionPairing Q base M := (intersectionPairing_sum_right Q _ base m).symm
        exact_mod_cast hZ
      rw [hpair]; push_cast; ring
    have hPflux : (pontryaginSquareLift Q ((2 * (k : ℤ) + 1) • base + (2 : ℤ) • M) : ℚ) =
        (2 * (k : ℚ) + 1) ^ 2 * (pontryaginSquareLift Q base : ℚ) +
          4 * (2 * (k : ℚ) + 1) * (intersectionPairing Q base M : ℚ) +
          4 * (pontryaginSquareLift Q M : ℚ) := by
      rw [pontryaginSquareLift_add hSymm, pontryaginSquareLift_smul, pontryaginSquareLift_smul,
        intersectionPairing_smul_left, intersectionPairing_smul_right]
      push_cast; ring
    have hsplitM : (pontryaginSquareLift Q M : ℚ) =
        (∑ a : Fin (2 * k + 1), (pontryaginSquareLift Q (m a) : ℚ)) + 2 * (c2OfLineSum Q m : ℚ) := by
      exact_mod_cast pontryaginSquareLift_sum_eq hSymm m
    have htQ : (k : ℚ) * ((k : ℚ) + 1) = 2 * (t : ℚ) := by exact_mod_cast ht
    unfold pso4kPlus2FracInstanton
    rw [hsum_u, hPflux]
    push_cast
    linear_combination
      ((2 * (k : ℚ) + 1) * (pontryaginSquareLift Q base : ℚ) / 2) * htQ + (1 / 2 : ℚ) * hsplitM
  have hdiff : ∀ c : Fin r, ∃ q : ℤ, pso4kPlus2SpinorFlux u c = w₂ c + 4 * q := by
    intro c
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hw c).symm
    exact ⟨q, by linarith⟩
  choose q hq using hdiff
  have hvec : pso4kPlus2SpinorFlux u = w₂ + (4 : ℤ) • q := by ext c; simp [hq c]
  obtain ⟨s, hs⟩ := (pso4kPlus2FracInstanton_properties k hSymm w₂ q).1
  refine ⟨(2 * (k : ℤ) + 1) * t * pontryaginSquareLift Q base +
      2 * (k : ℤ) * ((k : ℤ) + 1) * intersectionPairing Q base M +
      (k : ℤ) * pontryaginSquareLift Q M + c2OfLineSum Q m + s, ?_⟩
  rw [hvec] at hbase_diff
  push_cast at hbase_diff ⊢
  linarith

/-- Explicit uniform spinor-coweight witness `u_a = w₂` (`∀ a`) for `PSO(4k + 2)`: achieves
`psoEvenChernWeilInstanton (2k + 1) Q (fun _ => w₂) = pso4kPlus2FracInstanton k Q w₂` identically
(and for `k = 1` equals `psunFracInstanton 4 Q w₂`, matching `PSO(6) = PSU(4)`). -/
theorem pso4kPlus2_uniform_witness (k : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (w₂ : Fin r → ℤ) :
    (∀ (_a _b : Fin (2 * k + 1)) (c : Fin r), w₂ c ≡ w₂ c [ZMOD 2]) ∧
    psoEvenChernWeilInstanton (2 * k + 1) Q (fun _ => w₂) = pso4kPlus2FracInstanton k Q w₂ := by
  refine ⟨fun _ _ _ => Int.ModEq.refl _, ?_⟩
  rw [psoEvenChernWeilInstanton_eq]
  unfold pso4kPlus2FracInstanton
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-! ### 4. `PSO(4k) = Spin(4k) / (ℤ₂ × ℤ₂)` (`D_{2k}`) Chiral-Spinor Derivation & `PSO(8)` Triality -/

/-- Exact chiral spinor flux `B_s = (1/2) ∑ u_a = k · base + ∑ m_a` (from `⟨h, ω_+⟩`) for a
maximal-torus `PSO(4k)` bundle `u_a = base + 2 m_a`. -/
def pso4kChiralFluxS (k : ℕ) {r : ℕ} (base : Fin r → ℤ) (m : Fin (2 * k) → Fin r → ℤ) :
    Fin r → ℤ :=
  (k : ℤ) • base + ∑ a : Fin (2 * k), m a

/-- Exact antichiral spinor flux `B_c = (1/2)(∑_{a < 2k-1} u_a - u_{2k-1})` (from `⟨h, ω_-⟩`)
for a maximal-torus `PSO(4k)` bundle `u_a = base + 2 m_a` (`k ≥ 1`). -/
def pso4kChiralFluxC (k : ℕ) (hk : 1 ≤ k) {r : ℕ} (base : Fin r → ℤ)
    (m : Fin (2 * k) → Fin r → ℤ) : Fin r → ℤ :=
  ((k : ℤ) - 1) • base + (∑ a : Fin (2 * k), m a) - (2 : ℤ) • m ⟨2 * k - 1, by omega⟩

/-- Verification that `2 B_s = ∑ u_a` and `2 B_c = (∑ u_a) - 2 u_{2k-1}`, matching the half-spin
highest weight pairings `⟨h, ω_+⟩ = B_s / 2` and `⟨h, ω_-⟩ = B_c / 2`. -/
theorem pso4kChiralFlux_spinor_pairings {k r : ℕ} (hk : 1 ≤ k) (base : Fin r → ℤ)
    (m : Fin (2 * k) → Fin r → ℤ) :
    let u : Fin (2 * k) → Fin r → ℤ := fun a => base + (2 : ℤ) • m a
    (2 : ℤ) • pso4kChiralFluxS k base m = ∑ a : Fin (2 * k), u a ∧
    (2 : ℤ) • pso4kChiralFluxC k hk base m =
      (∑ a : Fin (2 * k), u a) - (2 : ℤ) • u ⟨2 * k - 1, by omega⟩ := by
  intro u
  constructor
  · ext c
    unfold pso4kChiralFluxS
    simp only [Finset.sum_apply, u, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, nsmul_eq_mul]
    push_cast; ring
  · ext c
    unfold pso4kChiralFluxC
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, u]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.mul_sum, nsmul_eq_mul]
    push_cast; ring

/-- **First-Principles `PSO(4k)` Derivation (`D_{2k}`, `ℤ₂ × ℤ₂` Center):**
For EVERY `k ≥ 1`, EVERY symmetric integer intersection form `Q` (Spin or non-Spin), EVERY
maximal-torus `PSO(4k)` bundle `u_a = base + 2 m_a`, and EVERY chiral spinor flux lift
`(B_s, B_c)` matching `(pso4kChiralFluxS, pso4kChiralFluxC)` modulo `2`,
`psoEvenChernWeilInstanton (2k) Q u ≡ pso4kFracInstanton k Q B_s B_c (mod ℤ)`. -/
theorem pso4kChernWeilInstanton_mod_int {k r : ℕ} (hk : 1 ≤ k)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (base : Fin r → ℤ) (m : Fin (2 * k) → Fin r → ℤ)
    (B_s B_c : Fin r → ℤ)
    (hs : ∀ c : Fin r, pso4kChiralFluxS k base m c ≡ B_s c [ZMOD 2])
    (hc : ∀ c : Fin r, pso4kChiralFluxC k hk base m c ≡ B_c c [ZMOD 2]) :
    ∃ m_int : ℤ,
      psoEvenChernWeilInstanton (2 * k) Q (fun a => base + (2 : ℤ) • m a) -
        pso4kFracInstanton k Q B_s B_c = (m_int : ℚ) := by
  set M : Fin r → ℤ := ∑ a : Fin (2 * k), m a
  set Bs0 : Fin r → ℤ := (k : ℤ) • base + M
  set Bc0 : Fin r → ℤ := ((k : ℤ) - 1) • base + M
  have h2dvd : (2 : ℤ) ∣ ((k : ℤ) * ((k : ℤ) - 1)) := by
    rcases Int.even_or_odd (k : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * ((k : ℤ) - 1), by rw [ht]; ring⟩
    · exact ⟨(k : ℤ) * t, by rw [ht]; ring⟩
  obtain ⟨t, ht⟩ := h2dvd
  have hbase_diff :
      psoEvenChernWeilInstanton (2 * k) Q (fun a => base + (2 : ℤ) • m a) -
        pso4kFracInstanton k Q Bs0 Bc0 =
      ((t * (2 * (k : ℤ) - 1) * pontryaginSquareLift Q base +
        2 * (k : ℤ) * ((k : ℤ) - 1) * intersectionPairing Q base M +
        ((k : ℤ) - 1) * pontryaginSquareLift Q M + c2OfLineSum Q m : ℤ) : ℚ) := by
    rw [psoEvenChernWeilInstanton_eq]
    have hsum_u : (∑ a : Fin (2 * k), (pontryaginSquareLift Q (base + (2 : ℤ) • m a) : ℚ)) =
        2 * (k : ℚ) * (pontryaginSquareLift Q base : ℚ) +
          4 * (intersectionPairing Q base M : ℚ) +
          4 * (∑ a : Fin (2 * k), (pontryaginSquareLift Q (m a) : ℚ)) := by
      have hterm : ∀ a : Fin (2 * k),
          (pontryaginSquareLift Q (base + (2 : ℤ) • m a) : ℚ) =
            (pontryaginSquareLift Q base : ℚ) +
              4 * (intersectionPairing Q base (m a) : ℚ) +
              4 * (pontryaginSquareLift Q (m a) : ℚ) := by
        intro a; rw [pontryaginSquareLift_shift hSymm 2 base (m a)]; push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
      have hpair : (∑ a : Fin (2 * k), (intersectionPairing Q base (m a) : ℚ)) =
          (intersectionPairing Q base M : ℚ) := by
        exact_mod_cast (intersectionPairing_sum_right Q _ base m).symm
      rw [hpair]; push_cast; ring
    have hPBs : (pontryaginSquareLift Q Bs0 : ℚ) =
        (k : ℚ) ^ 2 * (pontryaginSquareLift Q base : ℚ) +
          2 * (k : ℚ) * (intersectionPairing Q base M : ℚ) +
          (pontryaginSquareLift Q M : ℚ) := by
      dsimp [Bs0]
      rw [pontryaginSquareLift_add hSymm, pontryaginSquareLift_smul, intersectionPairing_smul_left]
      push_cast; ring
    have hPBc : (pontryaginSquareLift Q Bc0 : ℚ) =
        ((k : ℚ) - 1) ^ 2 * (pontryaginSquareLift Q base : ℚ) +
          2 * ((k : ℚ) - 1) * (intersectionPairing Q base M : ℚ) +
          (pontryaginSquareLift Q M : ℚ) := by
      dsimp [Bc0]
      rw [pontryaginSquareLift_add hSymm, pontryaginSquareLift_smul, intersectionPairing_smul_left]
      push_cast; ring
    have hPair : (intersectionPairing Q Bs0 Bc0 : ℚ) =
        (k : ℚ) * ((k : ℚ) - 1) * (pontryaginSquareLift Q base : ℚ) +
          (2 * (k : ℚ) - 1) * (intersectionPairing Q base M : ℚ) +
          (pontryaginSquareLift Q M : ℚ) := by
      dsimp [Bs0, Bc0]
      rw [intersectionPairing_add_left, intersectionPairing_add_right, intersectionPairing_add_right,
        intersectionPairing_smul_left, intersectionPairing_smul_right,
        intersectionPairing_smul_left, intersectionPairing_smul_right,
        intersectionPairing_symm hSymm M base]
      unfold pontryaginSquareLift; push_cast; ring
    have hsplitM : (pontryaginSquareLift Q M : ℚ) =
        (∑ a : Fin (2 * k), (pontryaginSquareLift Q (m a) : ℚ)) + 2 * (c2OfLineSum Q m : ℚ) := by
      exact_mod_cast pontryaginSquareLift_sum_eq hSymm m
    have htQ : (k : ℚ) * ((k : ℚ) - 1) = 2 * (t : ℚ) := by exact_mod_cast ht
    unfold pso4kFracInstanton
    rw [hsum_u, hPBs, hPBc, hPair]
    push_cast
    linear_combination
      ((2 * (k : ℚ) - 1) * (pontryaginSquareLift Q base : ℚ) / 2) * htQ + (1 / 2 : ℚ) * hsplitM
  have hdiffS : ∀ c : Fin r, ∃ qs : ℤ, Bs0 c = B_s c + 2 * qs := by
    intro c
    obtain ⟨qs, hqs⟩ := Int.modEq_iff_dvd.mp (hs c).symm
    exact ⟨qs, by dsimp [Bs0, pso4kChiralFluxS, M] at *; linarith⟩
  have hdiffC : ∀ c : Fin r, ∃ qc : ℤ, Bc0 c = B_c c + 2 * qc := by
    intro c
    obtain ⟨qc, hqc⟩ := Int.modEq_iff_dvd.mp (hc c).symm
    refine ⟨qc + m ⟨2 * k - 1, by omega⟩ c, ?_⟩
    dsimp [Bc0, pso4kChiralFluxC, M] at *; linarith
  choose qs hqs using hdiffS
  choose qc hqc using hdiffC
  have hvecS : Bs0 = B_s + (2 : ℤ) • qs := by ext c; simp [hqs c]
  have hvecC : Bc0 = B_c + (2 : ℤ) • qc := by ext c; simp [hqc c]
  obtain ⟨s, hs'⟩ := (pso4kFracInstanton_properties k hSymm B_s B_c qs qc).1
  refine ⟨t * (2 * (k : ℤ) - 1) * pontryaginSquareLift Q base +
      2 * (k : ℤ) * ((k : ℤ) - 1) * intersectionPairing Q base M +
      ((k : ℤ) - 1) * pontryaginSquareLift Q M + c2OfLineSum Q m + s, ?_⟩
  rw [hvecS, hvecC] at hbase_diff
  push_cast at hbase_diff ⊢; linarith

/-- Explicit `PSO(4k)` witness realizing any prescribed `(B_s, B_c)` exactly, and recovering
`PSO(4) = SO(3) × SO(3)` identically at `k = 1`. -/
theorem pso4k_explicit_witness {k r : ℕ} (hk : 1 ≤ k) {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) (B_s B_c : Fin r → ℤ) :
    let base : Fin r → ℤ := B_s - B_c
    let m : Fin (2 * k) → Fin r → ℤ := fun a => if a.1 = 0 then B_s - (k : ℤ) • (B_s - B_c) else 0
    pso4kChiralFluxS k base m = B_s ∧
    pso4kChiralFluxC k hk base m = B_c ∧
    (∃ m_int : ℤ,
      psoEvenChernWeilInstanton (2 * k) Q (fun a => base + (2 : ℤ) • m a) -
        pso4kFracInstanton k Q B_s B_c = (m_int : ℚ)) := by
  intro base m
  let a0 : Fin (2 * k) := ⟨0, by omega⟩
  have hsum_m : ∑ a : Fin (2 * k), m a = B_s - (k : ℤ) • (B_s - B_c) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    have h0 : m a0 = B_s - (k : ℤ) • (B_s - B_c) := by simp [m, a0]
    have hrest : ∑ a ∈ Finset.univ.erase a0, m a = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a.1 ≠ 0 := fun h => Finset.ne_of_mem_erase ha (Fin.ext h)
      simp [m, hne]
    rw [h0, hrest, add_zero]
  have hlast : m ⟨2 * k - 1, by omega⟩ = 0 := by
    have hne : 2 * k - 1 ≠ 0 := by omega
    simp [m, hne]
  have hS : pso4kChiralFluxS k base m = B_s := by
    unfold pso4kChiralFluxS; rw [hsum_m]; ext c; simp [base]
  have hC : pso4kChiralFluxC k hk base m = B_c := by
    unfold pso4kChiralFluxC; rw [hsum_m, hlast]; ext c; simp [base]; ring
  refine ⟨hS, hC, pso4kChernWeilInstanton_mod_int hk hSymm base m B_s B_c
    (fun c => by rw [hS]) (fun c => by rw [hC])⟩

/-- Exact `PSO(4) = SO(3) × SO(3)` Chern–Weil factorization: at `k = 1`, the explicit witness
`u = (B_s + B_c, B_s - B_c)` satisfies
`psoEvenChernWeilInstanton 2 Q u = pso4kFracInstanton 1 Q B_s B_c = so3FracInstanton Q B_s + so3FracInstanton Q B_c`
IDENTICALLY in `ℚ`! -/
theorem pso4_chernWeil_eq_so3_add_so3 {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (B_s B_c : Fin r → ℤ) :
    psoEvenChernWeilInstanton 2 Q ![B_s + B_c, B_s - B_c] = pso4kFracInstanton 1 Q B_s B_c ∧
    psoEvenChernWeilInstanton 2 Q ![B_s + B_c, B_s - B_c] =
      so3FracInstanton Q B_s + so3FracInstanton Q B_c := by
  have h1 : psoEvenChernWeilInstanton 2 Q ![B_s + B_c, B_s - B_c] =
      so3FracInstanton Q B_s + so3FracInstanton Q B_c := by
    rw [psoEvenChernWeilInstanton_eq]
    unfold so3FracInstanton
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsub : pontryaginSquareLift Q (B_s - B_c) =
        pontryaginSquareLift Q B_s + pontryaginSquareLift Q B_c -
          2 * intersectionPairing Q B_s B_c := by
      have h := pontryaginSquareLift_add hSymm B_s (-B_c)
      rw [← sub_eq_add_neg, pontryaginSquareLift_neg] at h
      have hneg : intersectionPairing Q B_s (-B_c) = -intersectionPairing Q B_s B_c := by
        simpa [neg_one_smul] using intersectionPairing_smul_right Q (-1) B_s B_c
      rw [hneg] at h; linarith
    rw [pontryaginSquareLift_add hSymm B_s B_c, hsub]
    push_cast; ring
  exact ⟨h1.trans (pso4kFracInstanton_properties 1 hSymm B_s B_c 0 0).2.1.symm, h1⟩

/-- Orthogonal `4 × 4` Cartan triality matrix of `Spin(8)` (`D_4`). -/
def trialityMatrix : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1 / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, 1 / 2, -(1 / 2), -(1 / 2);
     1 / 2, -(1 / 2), 1 / 2, -(1 / 2);
     1 / 2, -(1 / 2), -(1 / 2), 1 / 2]

private lemma intersectionPairingRat_sum_left {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) {ι : Type*}
    (s : Finset ι) (f : ι → Fin r → ℚ) (y : Fin r → ℚ) :
    intersectionPairingRat Q (∑ i ∈ s, f i) y = ∑ i ∈ s, intersectionPairingRat Q (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intersectionPairingRat]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [intersectionPairingRat, add_dotProduct]

private lemma intersectionPairingRat_sum_right {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) {ι : Type*}
    (s : Finset ι) (x : Fin r → ℚ) (f : ι → Fin r → ℚ) :
    intersectionPairingRat Q x (∑ i ∈ s, f i) = ∑ i ∈ s, intersectionPairingRat Q x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intersectionPairingRat]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [intersectionPairingRat, Matrix.mulVec_add, dotProduct_add]

/-- **`PSO(8)` Orthogonal Cartan Triality Theorem:** `trialityMatrix` is orthogonal
(`Tᵀ T = I₄`) and preserves the `Spin(8)` Chern–Weil instanton number `-(1/2) ∑ h_aᵀ Q h_a`
IDENTICALLY on `ℚ` for every Cartan curvature `h : Fin 4 → Fin r → ℚ` and every symmetric `Q`. -/
theorem pso8_triality_orthogonal_invariant {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (_hSymm : Q.IsSymm) (h : Fin 4 → Fin r → ℚ) :
    trialityMatrixᵀ * trialityMatrix = 1 ∧
    (∑ a : Fin 4, quadFormRat Q (fun c => ∑ b : Fin 4, trialityMatrix a b * h b c)) =
      ∑ a : Fin 4, quadFormRat Q (h a) := by
  have horth : trialityMatrixᵀ * trialityMatrix = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [trialityMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  refine ⟨horth, ?_⟩
  have hQ : ∀ a : Fin 4,
      quadFormRat Q (fun c => ∑ b : Fin 4, trialityMatrix a b * h b c) =
        ∑ b : Fin 4, ∑ d : Fin 4,
          trialityMatrix a b * trialityMatrix a d * intersectionPairingRat Q (h b) (h d) := by
    intro a
    have hvec : (fun c => ∑ b : Fin 4, trialityMatrix a b * h b c) =
        ∑ b : Fin 4, (trialityMatrix a b) • h b := by
      ext c; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    unfold quadFormRat
    rw [hvec, intersectionPairingRat_sum_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [intersectionPairingRat_sum_right]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [intersectionPairingRat_smul_left, intersectionPairingRat_smul_right]; ring
  simp_rw [hQ]
  calc ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
        trialityMatrix a b * trialityMatrix a d * intersectionPairingRat Q (h b) (h d)
      = ∑ b : Fin 4, ∑ d : Fin 4,
          (∑ a : Fin 4, trialityMatrix a b * trialityMatrix a d) *
            intersectionPairingRat Q (h b) (h d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]
    _ = ∑ b : Fin 4, ∑ d : Fin 4,
          ((trialityMatrixᵀ * trialityMatrix) b d) * intersectionPairingRat Q (h b) (h d) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
        simp [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ b : Fin 4, ∑ d : Fin 4,
          (if b = d then (1 : ℚ) else 0) * intersectionPairingRat Q (h b) (h d) := by
        rw [horth]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
        simp [Matrix.one_apply]
    _ = ∑ a : Fin 4, quadFormRat Q (h a) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp [quadFormRat]

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
