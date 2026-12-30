/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.PSUNFractionalInstantons4D
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.THooftTorusBundle4D

/-!
# Intersection-Lattice Splitting-Principle Formula for Sums of Line Bundles (`PSU(N)`)

This module proves the characteristic-number / splitting-principle formula
`psunChernWeilInstanton N Q c ≡ -((N - 1) / (2N)) · 𝒫(B) (mod ℤ)` on an abstract symmetric
integer intersection lattice `(ℤʳ, Q)` for `N`-tuples of integer classes `c : Fin N → (Fin r → ℤ)`
(modeling sums of line bundles `V = L₁ ⊕ ⋯ ⊕ L_N`):

1. **Splitting-Principle Identity (`c2OfLineSum`, `pontryaginSquareLift_sum_eq`):** For `N` integer
   classes `c : Fin N → (Fin r → ℤ)` with sum `c₁ = ∑ c_i ∈ ℤʳ`, defining the integer characteristic
   number `c2OfLineSum Q c := ∑_{i < j} c_iᵀ Q c_j ∈ ℤ` satisfies
   `𝒫(∑ c_i) = (∑ 𝒫(c_i)) + 2 c2OfLineSum Q c`.
2. **Traceless Lattice Characteristic Formula (`psunChernWeilInstanton_eq_c2_add_frac`):**
   Setting `f_i = c_i - (1 / N) (∑ c_j)`, the lattice quadratic form
   `psunChernWeilInstanton N Q c = -(1 / 2) ∑ f_iᵀ Q f_i` satisfies the exact rational identity
   `psunChernWeilInstanton N Q c = c2OfLineSum Q c + psunFracInstanton N Q (∑ c_i)`.
3. **Mod-`ℤ` Universality & Lift-Independence:** For every `N ≥ 1`, every symmetric integer matrix
   `Q`, and every `c` with `∑ c_i ≡ B [ZMOD N]`,
   `psunChernWeilInstanton N Q c ≡ psunFracInstanton N Q B (mod ℤ)`.
4. **Explicit Minimal Lift (`minimalLineLift`):** Every integer vector `B ∈ ℤʳ` has the lift
   `c_0 = B`, `c_i = 0` (`i > 0`) with `c2OfLineSum = 0` and exact equality
   `psunChernWeilInstanton = psunFracInstanton`, matching the actual `T⁴` Lebesgue curvature
   integral `thooftChernWeilIntegral` in `THooftTorusBundle4D.lean`.

Scope: This module works on the algebraic intersection lattice `(ℤʳ, Q)` rather than constructing
smooth bundles on general 4-manifolds; `c2OfLineSum` is defined as an integer via the splitting
formula. Actual smooth connections, cocycles, and 4D curvature integrals are proved for `PSU(N)`
on `T⁴` in `THooftTorusBundle4D.lean`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open scoped Matrix BigOperators

/-! ### 1. Rational Intersection Form and Splitting Principle on `(ℤʳ, Q)` -/

/-- Rational bilinear intersection pairing `v₁ᵀ Q v₂` on `ℚʳ` extending `intersectionPairing`. -/
def intersectionPairingRat {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (v₁ v₂ : Fin r → ℚ) : ℚ :=
  v₁ ⬝ᵥ (Q.map (Int.cast : ℤ → ℚ) *ᵥ v₂)

/-- Rational quadratic form `vᵀ Q v` on `ℚʳ` extending `pontryaginSquareLift`. -/
def quadFormRat {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (v : Fin r → ℚ) : ℚ :=
  intersectionPairingRat Q v v

lemma intersectionPairingRat_cast {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (x y : Fin r → ℤ) :
    intersectionPairingRat Q (fun a => (x a : ℚ)) (fun a => (y a : ℚ)) =
      (intersectionPairing Q x y : ℚ) := by
  unfold intersectionPairingRat intersectionPairing
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

lemma quadFormRat_cast {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → ℤ) :
    quadFormRat Q (fun a => (x a : ℚ)) = (pontryaginSquareLift Q x : ℚ) :=
  intersectionPairingRat_cast Q x x

lemma intersectionPairingRat_symm {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (v₁ v₂ : Fin r → ℚ) :
    intersectionPairingRat Q v₁ v₂ = intersectionPairingRat Q v₂ v₁ := by
  unfold intersectionPairingRat
  have hSymmQ : (Q.map (Int.cast : ℤ → ℚ)).IsSymm := by
    ext a b; simp [hSymm.apply a b]
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymmQ.eq]

lemma intersectionPairingRat_sub_left {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (v₁ v₂ v₃ : Fin r → ℚ) :
    intersectionPairingRat Q (v₁ - v₂) v₃ =
      intersectionPairingRat Q v₁ v₃ - intersectionPairingRat Q v₂ v₃ := by
  simp [intersectionPairingRat, sub_dotProduct]

lemma intersectionPairingRat_sub_right {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (v₁ v₂ v₃ : Fin r → ℚ) :
    intersectionPairingRat Q v₁ (v₂ - v₃) =
      intersectionPairingRat Q v₁ v₂ - intersectionPairingRat Q v₁ v₃ := by
  simp [intersectionPairingRat, Matrix.mulVec_sub, dotProduct_sub]

lemma intersectionPairingRat_smul_left {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (k : ℚ) (v₁ v₂ : Fin r → ℚ) :
    intersectionPairingRat Q (k • v₁) v₂ = k * intersectionPairingRat Q v₁ v₂ := by
  unfold intersectionPairingRat
  rw [smul_dotProduct, smul_eq_mul]

lemma intersectionPairingRat_smul_right {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (k : ℚ) (v₁ v₂ : Fin r → ℚ) :
    intersectionPairingRat Q v₁ (k • v₂) = k * intersectionPairingRat Q v₁ v₂ := by
  unfold intersectionPairingRat
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma quadFormRat_sub {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (v₁ v₂ : Fin r → ℚ) :
    quadFormRat Q (v₁ - v₂) =
      quadFormRat Q v₁ - 2 * intersectionPairingRat Q v₁ v₂ + quadFormRat Q v₂ := by
  unfold quadFormRat
  rw [intersectionPairingRat_sub_left, intersectionPairingRat_sub_right,
    intersectionPairingRat_sub_right, intersectionPairingRat_symm hSymm v₂ v₁]
  ring

lemma intersectionPairing_sum_left {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) {ι : Type*}
    (s : Finset ι) (f : ι → Fin r → ℤ) (y : Fin r → ℤ) :
    intersectionPairing Q (∑ i ∈ s, f i) y = ∑ i ∈ s, intersectionPairing Q (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intersectionPairing]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, intersectionPairing_add_left, Finset.sum_insert ha, ih]

lemma intersectionPairing_sum_right {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) {ι : Type*}
    (s : Finset ι) (x : Fin r → ℤ) (f : ι → Fin r → ℤ) :
    intersectionPairing Q x (∑ i ∈ s, f i) = ∑ i ∈ s, intersectionPairing Q x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intersectionPairing]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, intersectionPairing_add_right, Finset.sum_insert ha, ih]

/-- Explicit integer second Chern class `c₂(L₁ ⊕ ⋯ ⊕ L_N) = ∑_{i < j} c₁(L_i)ᵀ Q c₁(L_j) ∈ ℤ`
of a split `U(N)` vector bundle with line-bundle first Chern classes `c : Fin N → (Fin r → ℤ)`. -/
def c2OfLineSum {N r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (c : Fin N → Fin r → ℤ) : ℤ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), intersectionPairing Q (c i) (c j)

/-- **General 4-Manifold Splitting Principle Identity:** For any symmetric integer intersection
form `Q` and any `N` integer cohomology classes `c : Fin N → Fin r → ℤ`,
`𝒫(∑ c_i) = (∑ 𝒫(c_i)) + 2 c₂(⊕ L_i)`. -/
theorem pontryaginSquareLift_sum_eq {N r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (c : Fin N → Fin r → ℤ) :
    pontryaginSquareLift Q (∑ i : Fin N, c i) =
      (∑ i : Fin N, pontryaginSquareLift Q (c i)) + 2 * c2OfLineSum Q c := by
  unfold pontryaginSquareLift c2OfLineSum
  rw [intersectionPairing_sum_left]
  simp_rw [intersectionPairing_sum_right]
  have hsplit : ∀ i : Fin N,
      ∑ j : Fin N, intersectionPairing Q (c i) (c j) =
        intersectionPairing Q (c i) (c i) +
          (∑ j ∈ Finset.univ.filter (fun j => i < j), intersectionPairing Q (c i) (c j)) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i), intersectionPairing Q (c i) (c j)) := by
    intro i
    have htri : (Finset.univ : Finset (Fin N)) =
        {i} ∪ (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hd1 : Disjoint ({i} : Finset (Fin N))
        (Finset.univ.filter (fun j => i < j) ∪ Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_singleton_left]; simp
    have hd2 : Disjoint (Finset.univ.filter (fun j => i < j))
        (Finset.univ.filter (fun j => j < i)) := by
      rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
    conv_lhs => rw [htri]
    rw [Finset.sum_union hd1, Finset.sum_singleton, Finset.sum_union hd2, add_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j < i),
      intersectionPairing Q (c i) (c j)) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        intersectionPairing Q (c i) (c j) := by
    calc (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => j < i),
          intersectionPairing Q (c i) (c j))
        = ∑ i : Fin N, ∑ j : Fin N, if j < i then intersectionPairing Q (c i) (c j) else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_filter]
      _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then intersectionPairing Q (c i) (c j) else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin N, ∑ i ∈ Finset.univ.filter (fun i => j < i),
            intersectionPairing Q (c j) (c i) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs
            · exact intersectionPairing_symm hSymm (c i) (c j)
            · rfl
  rw [hswap]; ring

/-! ### 2. Maximal-Torus `PSU(N)` Chern–Weil Instanton Number & Universality -/

/-- Total first Chern class `B = c₁(L₁ ⊕ ⋯ ⊕ L_N) = ∑ c_i ∈ ℤʳ` of a split `U(N)` lift. -/
def totalFlux {N r : ℕ} (c : Fin N → Fin r → ℤ) : Fin r → ℤ :=
  ∑ i : Fin N, c i

/-- Traceless `i 𝔰𝔲(N)` curvature-class component `f_i = c_i - (1 / N) B ∈ ℚʳ` of the projective
bundle `P(L₁ ⊕ ⋯ ⊕ L_N)`. -/
def tracelessFlux (N : ℕ) {r : ℕ} (c : Fin N → Fin r → ℤ) (i : Fin N) : Fin r → ℚ :=
  (fun a => (c i a : ℚ)) - ((1 / (N : ℚ)) • (fun a => (totalFlux c a : ℚ)))

/-- First-principles 4D Chern–Weil instanton number of a maximal-torus `PSU(N)` bundle built from
`N` line bundles `(L₁, …, L_N)` on `(ℤʳ, Q)`:
`Q_{CW}(c) = -(1 / 2) ∑_i (c_i - (1 / N) B)ᵀ Q (c_i - (1 / N) B)`. -/
def psunChernWeilInstanton (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (c : Fin N → Fin r → ℤ) : ℚ :=
  -(1 / 2 : ℚ) * ∑ i : Fin N, quadFormRat Q (tracelessFlux N c i)

/-- Exact trace-squared simplification:
`∑_i (c_i - (1/N) B)ᵀ Q (c_i - (1/N) B) = (∑_i 𝒫(c_i)) - (1 / N) 𝒫(B)`. -/
theorem sum_quadFormRat_tracelessFlux {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (c : Fin N → Fin r → ℤ) :
    (∑ i : Fin N, quadFormRat Q (tracelessFlux N c i)) =
      (∑ i : Fin N, (pontryaginSquareLift Q (c i) : ℚ)) -
        (1 / (N : ℚ)) * (pontryaginSquareLift Q (totalFlux c) : ℚ) := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i : Fin N,
      quadFormRat Q (tracelessFlux N c i) =
        (pontryaginSquareLift Q (c i) : ℚ) -
          (2 / (N : ℚ)) * (intersectionPairing Q (c i) (totalFlux c) : ℚ) +
          (1 / (N : ℚ) ^ 2) * (pontryaginSquareLift Q (totalFlux c) : ℚ) := by
    intro i
    unfold tracelessFlux
    rw [quadFormRat_sub hSymm, quadFormRat_cast, intersectionPairingRat_smul_right,
      intersectionPairingRat_cast]
    unfold quadFormRat
    rw [intersectionPairingRat_smul_left, intersectionPairingRat_smul_right,
      intersectionPairingRat_cast]
    change (pontryaginSquareLift Q (c i) : ℚ) -
        2 * (1 / (N : ℚ) * (intersectionPairing Q (c i) (totalFlux c) : ℚ)) +
        1 / (N : ℚ) * (1 / (N : ℚ) * (pontryaginSquareLift Q (totalFlux c) : ℚ)) = _
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcross : (∑ i : Fin N, (intersectionPairing Q (c i) (totalFlux c) : ℚ)) =
      (pontryaginSquareLift Q (totalFlux c) : ℚ) := by
    have hZ : ∑ i : Fin N, intersectionPairing Q (c i) (totalFlux c) =
        pontryaginSquareLift Q (totalFlux c) := by
      unfold pontryaginSquareLift totalFlux
      rw [intersectionPairing_sum_left]
    exact_mod_cast hZ
  rw [hcross]
  field_simp [hN0]; ring

/-- **Exact Maximal-Torus Bogomolov–Chern–Weil Identity:**
For EVERY `N ≥ 1`, EVERY symmetric integer intersection form `Q`, and EVERY split `U(N)` lift
`c : Fin N → Fin r → ℤ`,
`psunChernWeilInstanton N Q c = c₂(⊕ L_i) + psunFracInstanton N Q (∑ c_i)` EXACTLY in `ℚ`. -/
theorem psunChernWeilInstanton_eq_c2_add_frac {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (c : Fin N → Fin r → ℤ) :
    psunChernWeilInstanton N Q c =
      (c2OfLineSum Q c : ℚ) + psunFracInstanton N Q (totalFlux c) := by
  unfold psunChernWeilInstanton psunFracInstanton
  rw [sum_quadFormRat_tracelessFlux hN hSymm c]
  have hsplit : (pontryaginSquareLift Q (totalFlux c) : ℚ) =
      (∑ i : Fin N, (pontryaginSquareLift Q (c i) : ℚ)) + 2 * (c2OfLineSum Q c : ℚ) := by
    have hZ := pontryaginSquareLift_sum_eq hSymm c
    unfold totalFlux; exact_mod_cast hZ
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0]
  linear_combination (N : ℚ) * hsplit

/-- **First-Principles Mod-`ℤ` Universality Theorem (Maximal-Torus `PSU(N)` Bundles):**
For EVERY `N ≥ 1`, EVERY symmetric integer intersection form `Q` (Spin or non-Spin), EVERY target
flux `B : Fin r → ℤ`, and EVERY maximal-torus lift `c : Fin N → Fin r → ℤ` representing the same
`ℤ_N` flux (`∀ a, totalFlux c a ≡ B a [ZMOD N]`), the Chern–Weil instanton number equals
`psunFracInstanton N Q B = -((N - 1) / (2N)) 𝒫(B)` modulo `ℤ`. -/
theorem psunChernWeilInstanton_mod_int_eq_psunFracInstanton {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (B : Fin r → ℤ)
    (c : Fin N → Fin r → ℤ) (hflux : ∀ a : Fin r, totalFlux c a ≡ B a [ZMOD (N : ℤ)]) :
    ∃ m : ℤ, psunChernWeilInstanton N Q c - psunFracInstanton N Q B = (m : ℚ) := by
  have hdiff : ∀ a : Fin r, ∃ q : ℤ, totalFlux c a = B a + (N : ℤ) * q := by
    intro a
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hflux a).symm
    exact ⟨q, by linarith⟩
  choose q hq using hdiff
  have hvec : totalFlux c = B + (N : ℤ) • q := by
    ext a; simp [hq a]
  obtain ⟨k, hk⟩ := psunFracInstanton_mod_int_well_defined_general hN hSymm B q
  refine ⟨c2OfLineSum Q c + k, ?_⟩
  rw [psunChernWeilInstanton_eq_c2_add_frac hN hSymm c, hvec]
  push_cast
  linarith

/-- **Lift-Independence Modulo `ℤ`:** Any two maximal-torus `PSU(N)` bundles with the same
`ℤ_N`-valued magnetic flux (`∑ c₁_i ≡ ∑ c₂_i [ZMOD N]`) have Chern–Weil instanton numbers
differing by an exact integer. -/
theorem psunChernWeilInstanton_lift_independent {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (c₁ c₂ : Fin N → Fin r → ℤ)
    (hflux : ∀ a : Fin r, totalFlux c₁ a ≡ totalFlux c₂ a [ZMOD (N : ℤ)]) :
    ∃ m : ℤ, psunChernWeilInstanton N Q c₁ - psunChernWeilInstanton N Q c₂ = (m : ℚ) := by
  obtain ⟨m₁, hm₁⟩ := psunChernWeilInstanton_mod_int_eq_psunFracInstanton hN hSymm
    (totalFlux c₂) c₁ hflux
  have h₂ := psunChernWeilInstanton_eq_c2_add_frac hN hSymm c₂
  refine ⟨m₁ - c2OfLineSum Q c₂, ?_⟩
  push_cast; linarith

/-! ### 3. Universal Explicit `U(N)` Lift `E = L_B ⊕ ℂ^{N-1}` and `T⁴` Integral Bridge -/

/-- Explicit minimal split `U(N)` lift `E = L_B ⊕ ℂ^{N-1}` of any integer flux `B ∈ ℤʳ`:
`c_0 = B` and `c_i = 0` for `i ≠ 0`. -/
def minimalLineLift (N : ℕ) {r : ℕ} (B : Fin r → ℤ) : Fin N → Fin r → ℤ :=
  fun i => if i.1 = 0 then B else 0

/-- `E = L_B ⊕ ℂ^{N-1}` has exact first Chern class `c₁(E) = B`, vanishing second Chern class
`c₂(E) = 0`, and achieves `psunChernWeilInstanton = psunFracInstanton` identically. -/
theorem minimalLineLift_exact {N r : ℕ} (hN : 1 ≤ N)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (B : Fin r → ℤ) :
    totalFlux (minimalLineLift N B) = B ∧
    c2OfLineSum Q (minimalLineLift N B) = 0 ∧
    psunChernWeilInstanton N Q (minimalLineLift N B) = psunFracInstanton N Q B := by
  let i0 : Fin N := ⟨0, by omega⟩
  have htot : totalFlux (minimalLineLift N B) = B := by
    unfold totalFlux
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : minimalLineLift N B i0 = B := by simp [minimalLineLift, i0]
    have hrest : ∑ i ∈ Finset.univ.erase i0, minimalLineLift N B i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
      simp [minimalLineLift, hne]
    rw [h0, hrest, add_zero]
  have hc2 : c2OfLineSum Q (minimalLineLift N B) = 0 := by
    unfold c2OfLineSum
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
    have hlt : i < j := (Finset.mem_filter.mp hj).2
    have hjne : j.1 ≠ 0 := by
      have : i.1 < j.1 := hlt
      omega
    simp [minimalLineLift, hjne, intersectionPairing, Matrix.mulVec_zero, dotProduct_zero]
  refine ⟨htot, hc2, ?_⟩
  rw [psunChernWeilInstanton_eq_c2_add_frac hN hSymm, hc2, htot, Int.cast_zero, zero_add]

/-- **Exact Bridge Between `T⁴` Lebesgue Integral and Maximal-Torus Chern–Weil Formula:**
For every `N ≥ 1` and every antisymmetric `'t Hooft` flux tensor `n`, the 4D Lebesgue Chern–Weil
integral `thooftChernWeilIntegral N n` equals the maximal-torus Chern–Weil instanton number of the
explicit `U(N)` lift `E = L_B ⊕ ℂ^{N-1}` on `T⁴`. -/
theorem thooftChernWeilIntegral_eq_minimalLineLift {N : ℕ} (hN : 1 ≤ N) (n : THooftFluxTensor) :
    thooftChernWeilIntegral N n =
      (psunChernWeilInstanton N t4Form (minimalLineLift N (fluxVecOfTensor n)) : ℝ) := by
  rw [thooftChernWeilIntegral_eq_psunFracInstanton hN n,
    (minimalLineLift_exact hN t4Form_isSymm (fluxVecOfTensor n)).2.2]

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
