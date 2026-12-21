/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import EverythingIsALie.TQFT.MTC.EvenOrderAbelianTQFT

/-!
# Dijkgraaf–Witten Group 3-Cohomology `H³(G, U(1))`, Slant Product, and `𝒟^ω(ℤ_N)`

Formalizes 2+1D Dijkgraaf–Witten cohomology and Abelian twisted quantum doubles from first
principles:
1. **Normalized 2- and 3-Cocycles, Coboundaries, Slant Product, and Commutator Bicharacter:**
   Defines normalized `U(1)`-valued 2-cocycles `Is2Cocycle`, 3-cocycles `Is3Cocycle`, coboundaries,
   and cohomology equivalence on any additive group `G`. For Abelian `G` and `Is3Cocycle ω`, proves
   that `slant ω g h k = ω g h k * star (ω h g k) * ω h k g` is a normalized 2-cocycle for every
   `g : G`, that cohomologous 3-cocycles induce cohomologous slant 2-cocycles, and that
   `commBichar ω g h k = slant ω g h k * star (slant ω g k h)` is alternating, bimultiplicative in
   `(h, k)`, gauge-invariant in `H³(G, U(1))`, and trivial on 3-coboundaries.
2. **All-`N` Type-I 3-Cocycles `omegaZN N p` on `ℤ_N`:**
   Constructs `ω_{N, p}(a, b, c) = exp(2πi p a (b + c - [b + c]_N) / N²)`, proves
   `Is3Cocycle (omegaZN N p)` for every `N ≥ 1, p : ℤ`, constructs the `N²` 1D projective irreps of
   `slant (omegaZN N p) g`, proves `θ_{(g, q)} = exp(2πi (g q + p g² / N) / N)`, and proves
   unitarity of the `N² × N²` Dijkgraaf–Witten modular `S`-matrix.
3. **Case `G = ℤ₂` — Double Semion `𝒟^ω(ℤ₂)` vs. Toric Code `𝒟(ℤ₂)`:**
   Constructs `omegaZ2`, proves `Is3Cocycle omegaZ2` and `¬ Is3Coboundary omegaZ2`, derives the
   4-anyon Double Semion modular data (spins `(1, 1, i, -i)`, symmetric unitary `S` with `S² = 1`,
   `(S T)³ = S²`, Verlinde integrality), constructs an exact braided modular equivalence to
   `Semion ⊠ SemionBar`, and proves strict non-equivalence to untwisted Toric Code `𝒟(ℤ₂)`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.DijkgraafWitten

open EverythingIsALie.Gauge EverythingIsALie.TQFT.AbelianTQFT EverythingIsALie.TQFT.EvenAbelianTQFT
open scoped Matrix

/-! ### 1. Group 2- and 3-Cohomology, Slant Product, and Commutator Bicharacter -/

private lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  have h : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  simpa [Complex.star_def, h] using Complex.mul_conj z

private lemma unit_star_mul {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]; exact unit_mul_star hz

private lemma unit_eq_of_mul_star_eq_one {z w : ℂ} (hw : ‖w‖ = 1) (h : z * star w = 1) : z = w := by
  calc z = (z * star w) * w := by rw [mul_assoc, unit_star_mul hw, mul_one]
    _ = w := by rw [h, one_mul]

/-- Normalized `U(1)`-valued 2-cocycle on an additive group `G`. -/
structure Is2Cocycle {G : Type*} [AddGroup G] (β : G → G → ℂ) : Prop where
  unit : ∀ g h, ‖β g h‖ = 1
  norm_left : ∀ h, β 0 h = 1
  norm_right : ∀ g, β g 0 = 1
  cocycle : ∀ g h k, β h k * β g (h + k) = β (g + h) k * β g h

/-- `U(1)`-valued 2-coboundary `dε(g, h) = ε(g) ε(h) ε(g + h)⁻¹`, coboundary and cohomology predicates. -/
def coboundary2 {G : Type*} [AddGroup G] (ε : G → ℂ) (g h : G) : ℂ := ε g * ε h * star (ε (g + h))
def Is2Coboundary {G : Type*} [AddGroup G] (β : G → G → ℂ) : Prop :=
  ∃ ε : G → ℂ, (∀ g, ‖ε g‖ = 1) ∧ ∀ g h, β g h = coboundary2 ε g h
def Is2Cohomologous {G : Type*} [AddGroup G] (β₁ β₂ : G → G → ℂ) : Prop :=
  ∃ ε : G → ℂ, (∀ g, ‖ε g‖ = 1) ∧ ∀ g h, β₁ g h = β₂ g h * coboundary2 ε g h

/-- Normalized `U(1)`-valued 3-cocycle on an additive group `G`. -/
structure Is3Cocycle {G : Type*} [AddGroup G] (ω : G → G → G → ℂ) : Prop where
  unit : ∀ g h k, ‖ω g h k‖ = 1
  norm₁ : ∀ h k, ω 0 h k = 1
  norm₂ : ∀ g k, ω g 0 k = 1
  norm₃ : ∀ g h, ω g h 0 = 1
  cocycle : ∀ g h k l, ω g h k * ω g (h + k) l * ω h k l = ω (g + h) k l * ω g h (k + l)

/-- `U(1)`-valued 3-coboundary `dη(g, h, k) = η(h, k) η(g + h, k)⁻¹ η(g, h + k) η(g, h)⁻¹`,
coboundary and cohomology predicates. -/
def coboundary3 {G : Type*} [AddGroup G] (η : G → G → ℂ) (g h k : G) : ℂ :=
  η h k * star (η (g + h) k) * η g (h + k) * star (η g h)
def Is3Coboundary {G : Type*} [AddGroup G] (ω : G → G → G → ℂ) : Prop :=
  ∃ η : G → G → ℂ, (∀ g h, ‖η g h‖ = 1) ∧ ∀ g h k, ω g h k = coboundary3 η g h k
def Is3Cohomologous {G : Type*} [AddGroup G] (ω₁ ω₂ : G → G → G → ℂ) : Prop :=
  ∃ η : G → G → ℂ, (∀ g h, ‖η g h‖ = 1) ∧ ∀ g h k, ω₁ g h k = ω₂ g h k * coboundary3 η g h k

/-- Any normalized 2-cochain `η` produces a normalized 3-cocycle `coboundary3 η`. -/
theorem coboundary3_is3Cocycle {G : Type*} [AddGroup G] {η : G → G → ℂ}
    (hunit : ∀ g h, ‖η g h‖ = 1) (h0L : ∀ h, η 0 h = 1) (h0R : ∀ g, η g 0 = 1) :
    Is3Cocycle (coboundary3 η) where
  unit g h k := by unfold coboundary3; simp only [norm_mul, norm_star, hunit, mul_one]
  norm₁ h k := by unfold coboundary3; rw [zero_add, h0L (h + k), h0L h, star_one, mul_one, mul_one, unit_mul_star (hunit h k)]
  norm₂ g k := by unfold coboundary3; rw [add_zero, zero_add, h0L k, h0R g, star_one, one_mul, mul_one, unit_star_mul (hunit g k)]
  norm₃ g h := by unfold coboundary3; rw [add_zero, h0R h, h0R (g + h), star_one, one_mul, one_mul, unit_mul_star (hunit g h)]
  cocycle g h k l := by
    unfold coboundary3; rw [add_assoc g h k, add_assoc h k l]
    have u1 := unit_mul_star (hunit h k); have u2 := unit_mul_star (hunit g (h + k))
    have u3 := unit_mul_star (hunit (h + k) l); have u4 := unit_mul_star (hunit (g + h) (k + l))
    calc _ = (star (η (g + (h + k)) l) * η g (h + (k + l)) * star (η g h) * star (η (g + h) k) *
          η k l * η h (k + l)) * (η h k * star (η h k)) * (η g (h + k) * star (η g (h + k))) *
          (η (h + k) l * star (η (h + k) l)) := by ring
      _ = (star (η (g + (h + k)) l) * η g (h + (k + l)) * star (η g h) * star (η (g + h) k) *
          η k l * η h (k + l)) * (η (g + h) (k + l) * star (η (g + h) (k + l))) := by rw [u1, u2, u3, u4]; ring
      _ = _ := by ring

/-- Dijkgraaf–Witten slant product `i_g ω(h, k) = ω(g, h, k) ω(h, g, k)⁻¹ ω(h, k, g)`. -/
def slant {G : Type*} [AddCommGroup G] (ω : G → G → G → ℂ) (g h k : G) : ℂ :=
  ω g h k * star (ω h g k) * ω h k g

/-- **Slant-Product 2-Cocycle Theorem:** For every additive Abelian group `G` and normalized
3-cocycle `ω`, `slant ω g` is a normalized 2-cocycle for every flux `g : G`. -/
theorem slant_is2Cocycle {G : Type*} [AddCommGroup G] {ω : G → G → G → ℂ}
    (hω : Is3Cocycle ω) (g : G) : Is2Cocycle (slant ω g) where
  unit h k := by unfold slant; simp only [norm_mul, norm_star, hω.unit, mul_one]
  norm_left k := by unfold slant; simp [hω.norm₁, hω.norm₂]
  norm_right h := by unfold slant; simp [hω.norm₂, hω.norm₃]
  cocycle h k l := by
    unfold slant
    have c1 := hω.cocycle g h k l; have c2 := congrArg star (hω.cocycle h g k l)
    have c3 := hω.cocycle h k g l; have c4 := congrArg star (hω.cocycle h k l g)
    simp only [star_mul] at c2 c4
    have hmul :
        (ω g h k * ω g (h + k) l * ω h k l) * (star (ω g k l) * (star (ω h (g + k) l) * star (ω h g k))) *
        (ω h k g * ω h (k + g) l * ω k g l) * (star (ω k l g) * (star (ω h (k + l) g) * star (ω h k l))) =
        (ω (g + h) k l * ω g h (k + l)) * (star (ω h g (k + l)) * star (ω (h + g) k l)) *
        (ω (h + k) g l * ω h k (g + l)) * (star (ω h k (l + g)) * star (ω (h + k) l g)) := by rw [c1, c2, c3, c4]
    rw [add_comm h g, add_comm k g, add_comm l g] at hmul
    have hden : ω h k l * star (ω h k l) * (ω (g + h) k l * star (ω (g + h) k l)) *
        (ω h (g + k) l * star (ω h (g + k) l)) * (ω h k (g + l) * star (ω h k (g + l))) = 1 := by
      rw [unit_mul_star (hω.unit h k l), unit_mul_star (hω.unit (g + h) k l),
        unit_mul_star (hω.unit h (g + k) l), unit_mul_star (hω.unit h k (g + l))]; ring
    have h5 :
        ((ω (g + h) k l * ω g h (k + l)) * (star (ω h g (k + l)) * star (ω (g + h) k l)) *
          (ω (h + k) g l * ω h k (g + l)) * (star (ω h k (g + l)) * star (ω (h + k) l g))) *
        star ((ω g h k * ω g (h + k) l * ω h k l) * (star (ω g k l) * (star (ω h (g + k) l) * star (ω h g k))) *
          (ω h k g * ω h (g + k) l * ω k g l) * (star (ω k l g) * (star (ω h (k + l) g) * star (ω h k l)))) = 1 := by
      rw [← hmul]; exact unit_mul_star (by simp only [norm_mul, norm_star, hω.unit, mul_one])
    have hprod :
        (ω g k l * star (ω k g l) * ω k l g * (ω g h (k + l) * star (ω h g (k + l)) * ω h (k + l) g)) *
        star (ω g (h + k) l * star (ω (h + k) g l) * ω (h + k) l g * (ω g h k * star (ω h g k) * ω h k g)) = 1 := by
      simp only [star_mul, star_star] at h5 ⊢
      calc _ = _ * 1 := (mul_one _).symm
        _ = _ * (ω h k l * star (ω h k l) * (ω (g + h) k l * star (ω (g + h) k l)) *
            (ω h (g + k) l * star (ω h (g + k) l)) * (ω h k (g + l) * star (ω h k (g + l)))) := by rw [hden]
        _ = _ := by ring
        _ = 1 := h5
    exact unit_eq_of_mul_star_eq_one (by simp only [norm_mul, norm_star, hω.unit, mul_one]) hprod

/-- Slant product of a 3-coboundary `coboundary3 η` is the 2-coboundary of `x ↦ η(x, g) η(g, x)⁻¹`. -/
theorem slant_coboundary3 {G : Type*} [AddCommGroup G] {η : G → G → ℂ}
    (hη : ∀ g h, ‖η g h‖ = 1) (g h k : G) :
    slant (coboundary3 η) g h k = coboundary2 (fun x => η x g * star (η g x)) h k := by
  unfold slant coboundary3 coboundary2; simp only [star_mul, star_star]; rw [add_comm h g, add_comm k g]
  have u1 := unit_mul_star (hη h k); have u2 := unit_mul_star (hη (g + h) k); have u3 := unit_mul_star (hη h (g + k))
  calc _ = (η h g * star (η g h) * (η k g * star (η g k)) * (η g (h + k) * star (η (h + k) g))) *
        (η h k * star (η h k)) * (η (g + h) k * star (η (g + h) k)) * (η h (g + k) * star (η h (g + k))) := by ring
    _ = _ := by rw [u1, u2, u3]; ring

/-- Cohomologous 3-cocycles induce cohomologous slant 2-cocycles for every flux `g : G`. -/
theorem slant_cohomologous_of_cohomologous {G : Type*} [AddCommGroup G] {ω₁ ω₂ : G → G → G → ℂ}
    (h : Is3Cohomologous ω₁ ω₂) (g : G) : Is2Cohomologous (slant ω₁ g) (slant ω₂ g) := by
  rcases h with ⟨η, hη, heq⟩
  refine ⟨fun x => η x g * star (η g x), fun x => by rw [norm_mul, norm_star, hη, hη, mul_one], fun h k => ?_⟩
  rw [← slant_coboundary3 hη g h k]; unfold slant; rw [heq g h k, heq h g k, heq h k g, star_mul]; ring

/-- Commutator alternating bicharacter `c_ω(g; h, k) = slant ω g h k * star (slant ω g k h)`
and its 2-cocycle analogue `commBichar2 β h k = β h k * star (β k h)`. -/
def commBichar {G : Type*} [AddCommGroup G] (ω : G → G → G → ℂ) (g h k : G) : ℂ :=
  slant ω g h k * star (slant ω g k h)
def commBichar2 {G : Type*} [AddCommGroup G] (β : G → G → ℂ) (h k : G) : ℂ := β h k * star (β k h)

theorem commBichar_eq_commBichar2 {G : Type*} [AddCommGroup G] (ω : G → G → G → ℂ) (g h k : G) :
    commBichar ω g h k = commBichar2 (slant ω g) h k := rfl
theorem commBichar2_self {G : Type*} [AddCommGroup G] {β : G → G → ℂ} (hβ : Is2Cocycle β) (h : G) :
    commBichar2 β h h = 1 := unit_mul_star (hβ.unit h h)
theorem commBichar2_swap {G : Type*} [AddCommGroup G] (β : G → G → ℂ) (h k : G) :
    commBichar2 β k h = star (commBichar2 β h k) := by unfold commBichar2; rw [star_mul, star_star, mul_comm]

/-- For every normalized 2-cocycle `β` on an Abelian group `G`, `commBichar2 β` is bimultiplicative. -/
theorem commBichar2_add_right {G : Type*} [AddCommGroup G] {β : G → G → ℂ} (hβ : Is2Cocycle β)
    (h k l : G) : commBichar2 β h (k + l) = commBichar2 β h k * commBichar2 β h l := by
  unfold commBichar2
  have c1 := hβ.cocycle h k l; have c2 := congrArg star (hβ.cocycle k l h); have c3 := hβ.cocycle k h l
  simp only [star_mul] at c2
  have hmul :
      (β k l * β h (k + l)) * (star (β k l) * star (β (k + l) h)) * (β (k + h) l * β k h) =
      (β (h + k) l * β h k) * (star (β k (l + h)) * star (β l h)) * (β h l * β k (h + l)) := by rw [c1, ← c2, ← c3]
  rw [add_comm k h, add_comm l h] at hmul
  have hunit : ∀ a b, β a b * star (β a b) = 1 := fun a b => unit_mul_star (hβ.unit a b)
  have hinv :
      (β k l * β h (k + l)) * (star (β k l) * star (β (k + l) h)) * (β (h + k) l * β k h) *
      star ((β (h + k) l * β h k) * (star (β k (h + l)) * star (β l h)) * (β h l * β k (h + l))) = 1 := by
    rw [hmul]; exact unit_mul_star (by simp only [norm_mul, norm_star, hβ.unit, mul_one])
  have hprod : (β h (k + l) * star (β (k + l) h)) * star (β h k * star (β k h) * (β h l * star (β l h))) = 1 := by
    simp only [star_mul, star_star] at hinv ⊢
    have hnorm : (β k l * star (β k l)) * (β (h + k) l * star (β (h + k) l)) *
        (β k (h + l) * star (β k (h + l))) = 1 := by rw [hunit, hunit, hunit]; ring
    calc _ = _ * 1 := (mul_one _).symm
      _ = _ * ((β k l * star (β k l)) * (β (h + k) l * star (β (h + k) l)) * (β k (h + l) * star (β k (h + l)))) := by rw [hnorm]
      _ = _ := by ring
      _ = 1 := hinv
  exact unit_eq_of_mul_star_eq_one (by simp only [norm_mul, norm_star, hβ.unit, mul_one]) hprod

theorem commBichar2_add_left {G : Type*} [AddCommGroup G] {β : G → G → ℂ} (hβ : Is2Cocycle β)
    (h₁ h₂ k : G) : commBichar2 β (h₁ + h₂) k = commBichar2 β h₁ k * commBichar2 β h₂ k := by
  rw [commBichar2_swap, commBichar2_add_right hβ, star_mul, ← commBichar2_swap, ← commBichar2_swap, mul_comm]

theorem commBichar_self {G : Type*} [AddCommGroup G] {ω : G → G → G → ℂ} (hω : Is3Cocycle ω)
    (g h : G) : commBichar ω g h h = 1 := commBichar2_self (slant_is2Cocycle hω g) h
theorem commBichar_swap {G : Type*} [AddCommGroup G] (ω : G → G → G → ℂ) (g h k : G) :
    commBichar ω g k h = star (commBichar ω g h k) := commBichar2_swap (slant ω g) h k
theorem commBichar_add_right {G : Type*} [AddCommGroup G] {ω : G → G → G → ℂ} (hω : Is3Cocycle ω)
    (g h k l : G) : commBichar ω g h (k + l) = commBichar ω g h k * commBichar ω g h l :=
  commBichar2_add_right (slant_is2Cocycle hω g) h k l
theorem commBichar_add_left {G : Type*} [AddCommGroup G] {ω : G → G → G → ℂ} (hω : Is3Cocycle ω)
    (g h₁ h₂ k : G) : commBichar ω g (h₁ + h₂) k = commBichar ω g h₁ k * commBichar ω g h₂ k :=
  commBichar2_add_left (slant_is2Cocycle hω g) h₁ h₂ k

/-- `commBichar` is gauge-invariant across 3-cohomology classes `H³(G, U(1))`. -/
theorem commBichar_eq_of_cohomologous {G : Type*} [AddCommGroup G] {ω₁ ω₂ : G → G → G → ℂ}
    (h : Is3Cohomologous ω₁ ω₂) (g h₁ k : G) : commBichar ω₁ g h₁ k = commBichar ω₂ g h₁ k := by
  rcases slant_cohomologous_of_cohomologous h g with ⟨ε, hε, hβ⟩
  unfold commBichar; rw [hβ h₁ k, hβ k h₁]; unfold coboundary2; rw [add_comm k h₁, star_mul, star_mul, star_mul, star_star]
  have u1 := unit_mul_star (hε h₁); have u2 := unit_mul_star (hε k); have u3 := unit_mul_star (hε (h₁ + k))
  calc _ = (slant ω₂ g h₁ k * star (slant ω₂ g k h₁)) *
        (ε h₁ * star (ε h₁)) * (ε k * star (ε k)) * (ε (h₁ + k) * star (ε (h₁ + k))) := by ring
    _ = slant ω₂ g h₁ k * star (slant ω₂ g k h₁) := by rw [u1, u2, u3]; ring

/-- Every 3-coboundary on an Abelian group has trivial commutator bicharacter `commBichar ≡ 1`. -/
theorem commBichar_eq_one_of_is3Coboundary {G : Type*} [AddCommGroup G] {ω : G → G → G → ℂ}
    (h : Is3Coboundary ω) (g h₁ k : G) : commBichar ω g h₁ k = 1 := by
  have hcoh : Is3Cohomologous ω (fun _ _ _ => 1) := by
    rcases h with ⟨η, hη, heq⟩; exact ⟨η, hη, fun a b c => by rw [one_mul]; exact heq a b c⟩
  rw [commBichar_eq_of_cohomologous hcoh g h₁ k]; simp [commBichar, slant]

/-! ### 2. All-`N` Type-I 3-Cocycles `omegaZN N p` and `𝒟^{ω_{N,p}}(ℤ_N)` -/

/-- Canonical Type-I 3-cocycle `ω_{N, p}(a, b, c) = exp(2πi p a (b + c - [b + c]_N) / N²)` on `ℤ_N`. -/
noncomputable def omegaZN (N : ℕ) (p : ℤ) (a b c : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) *
    (((b.val : ℂ) + (c.val : ℂ)) - ((b + c).val : ℂ)) / ((N : ℂ) ^ 2))

private lemma zmod_carry_C {N : ℕ} [NeZero N] (b c : ZMod N) :
    (b.val : ℂ) + (c.val : ℂ) - ((b + c).val : ℂ) = (N : ℂ) * (((b.val + c.val) / N : ℕ) : ℂ) := by
  have hnat : b.val + c.val = N * ((b.val + c.val) / N) + (b + c).val := by
    rw [ZMod.val_add]; exact (Nat.div_add_mod (b.val + c.val) N).symm
  have hC : (b.val : ℂ) + (c.val : ℂ) = (N : ℂ) * (((b.val + c.val) / N : ℕ) : ℂ) + ((b + c).val : ℂ) := by
    exact_mod_cast hnat
  linear_combination hC

/-- For EVERY `N ≥ 1` and `p : ℤ`, `omegaZN N p` is a normalized `U(1)`-valued 3-cocycle on `ℤ_N`. -/
theorem omegaZN_is3Cocycle {N : ℕ} (hN : 1 ≤ N) (p : ℤ) : Is3Cocycle (omegaZN N p) := by
  have : NeZero N := ⟨by omega⟩; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun a b c => ?_, fun _ _ => by simp [omegaZN], fun _ _ => by simp [omegaZN],
    fun _ _ => by simp [omegaZN], fun a b c d => ?_⟩
  · unfold omegaZN
    rw [show 2 * Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) * ((b.val : ℂ) + (c.val : ℂ) - ((b + c).val : ℂ)) / ((N : ℂ) ^ 2) =
        (((2 * Real.pi * (p : ℝ) * (a.val : ℝ) * ((b.val : ℝ) + (c.val : ℝ) - ((b + c).val : ℝ)) / ((N : ℝ) ^ 2) : ℝ) : ℂ)) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · unfold omegaZN; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have hab := zmod_carry_C a b; have hcd := zmod_carry_C c d
    have hassoc : (b + (c + d)).val = (b + c + d).val := by rw [add_assoc]
    have hnum :
        (a.val : ℂ) * ((b.val : ℂ) + (c.val : ℂ) - ((b + c).val : ℂ)) +
        (a.val : ℂ) * (((b + c).val : ℂ) + (d.val : ℂ) - ((b + c + d).val : ℂ)) +
        (b.val : ℂ) * ((c.val : ℂ) + (d.val : ℂ) - ((c + d).val : ℂ)) =
        ((a + b).val : ℂ) * ((c.val : ℂ) + (d.val : ℂ) - ((c + d).val : ℂ)) +
        (a.val : ℂ) * ((b.val : ℂ) + ((c + d).val : ℂ) - ((b + c + d).val : ℂ)) +
        ((N : ℂ) ^ 2) * ((((a.val + b.val) / N : ℕ) : ℂ) * (((c.val + d.val) / N : ℕ) : ℂ)) := by
      have h1 : (a.val : ℂ) * ((b.val : ℂ) + (c.val : ℂ) - ((b + c).val : ℂ)) +
          (a.val : ℂ) * (((b + c).val : ℂ) + (d.val : ℂ) - ((b + c + d).val : ℂ)) +
          (b.val : ℂ) * ((c.val : ℂ) + (d.val : ℂ) - ((c + d).val : ℂ)) -
          (((a + b).val : ℂ) * ((c.val : ℂ) + (d.val : ℂ) - ((c + d).val : ℂ)) +
           (a.val : ℂ) * ((b.val : ℂ) + ((c + d).val : ℂ) - ((b + c + d).val : ℂ))) =
          ((a.val : ℂ) + (b.val : ℂ) - ((a + b).val : ℂ)) * ((c.val : ℂ) + (d.val : ℂ) - ((c + d).val : ℂ)) := by ring
      linear_combination h1 + ((a.val : ℂ) + (b.val : ℂ) - ((a + b).val : ℂ)) * hcd +
        ((N : ℂ) * (((c.val + d.val) / N : ℕ) : ℂ)) * hab
    have hdiff :
        2 * Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) * ((b.val : ℂ) + (c.val : ℂ) - ((b + c).val : ℂ)) / ((N : ℂ) ^ 2) +
        2 * Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) * (((b + c).val : ℂ) + (d.val : ℂ) - ((b + c + d).val : ℂ)) / ((N : ℂ) ^ 2) +
        2 * Real.pi * Complex.I * (p : ℂ) * (b.val : ℂ) * ((c.val : ℂ) + (d.val : ℂ) - ((c + d).val : ℂ)) / ((N : ℂ) ^ 2) =
        (2 * Real.pi * Complex.I * (p : ℂ) * ((a + b).val : ℂ) * ((c.val : ℂ) + (d.val : ℂ) - ((c + d).val : ℂ)) / ((N : ℂ) ^ 2) +
         2 * Real.pi * Complex.I * (p : ℂ) * (a.val : ℂ) * ((b.val : ℂ) + ((c + d).val : ℂ) - ((b + (c + d)).val : ℂ)) / ((N : ℂ) ^ 2)) +
        ((p * (((a.val + b.val) / N : ℕ) : ℤ) * (((c.val + d.val) / N : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hassoc]; simp only [Int.cast_mul, Int.cast_natCast]; field_simp [hN0]; linear_combination (p : ℂ) * hnum
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The slant product of `omegaZN N p` equals `omegaZN N p` itself and is symmetric, so its
commutator bicharacter vanishes identically (all projective irreps are 1-dimensional). -/
theorem slant_omegaZN_eq {N : ℕ} (hN : 1 ≤ N) (p : ℤ) (g h k : ZMod N) :
    slant (omegaZN N p) g h k = omegaZN N p g h k ∧ commBichar (omegaZN N p) g h k = 1 := by
  have hsymm : ∀ a b c : ZMod N, omegaZN N p a b c = omegaZN N p a c b := fun a b c => by
    unfold omegaZN; rw [add_comm (b.val : ℂ) (c.val : ℂ), add_comm b c]
  have hsl : ∀ x y z, slant (omegaZN N p) x y z = omegaZN N p x y z := fun x y z => by
    unfold slant; rw [hsymm y x z, mul_assoc, unit_star_mul ((omegaZN_is3Cocycle hN p).unit y z x), mul_one]
  exact ⟨hsl g h k, by unfold commBichar; rw [hsl g h k, hsl g k h, hsymm g k h, unit_mul_star ((omegaZN_is3Cocycle hN p).unit g h k)]⟩

/-- The `N²` 1-dimensional projective characters `χ_{(g, q)}(h)` of `slant (omegaZN N p) g`,
twisted spins `θ_{(g, q)} = χ_{(g, q)}(g)`, and modular `S`-matrix of `𝒟^{ω_{N, p}}(ℤ_N)`. -/
noncomputable def dwZNChar (N : ℕ) (p : ℤ) (a : ZMod N × ZMod N) (h : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((a.2.val : ℂ) * (h.val : ℂ) / (N : ℂ) + (p : ℂ) * (a.1.val : ℂ) * (h.val : ℂ) / ((N : ℂ) ^ 2)))
noncomputable def dwZNSpin (N : ℕ) (p : ℤ) (a : ZMod N × ZMod N) : ℂ := dwZNChar N p a a.1
noncomputable def dwZNS (N : ℕ) (p : ℤ) : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
  Matrix.of fun a b => (1 / (N : ℂ)) * star (dwZNChar N p a b.1) * star (dwZNChar N p b a.1)

/-- Each `dwZNChar N p (g, q)` is a genuine 1D projective representation for `slant (omegaZN N p) g`. -/
theorem dwZNChar_proj_mul {N : ℕ} (hN : 1 ≤ N) (p : ℤ) (a : ZMod N × ZMod N) (h k : ZMod N) :
    dwZNChar N p a h * dwZNChar N p a k = slant (omegaZN N p) a.1 h k * dwZNChar N p a (h + k) := by
  have : NeZero N := ⟨by omega⟩; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [(slant_omegaZN_eq hN p a.1 h k).1]; unfold dwZNChar omegaZN; rw [← Complex.exp_add, ← Complex.exp_add]
  have hhk := zmod_carry_C h k
  have hdiff :
      2 * Real.pi * Complex.I * ((a.2.val : ℂ) * (h.val : ℂ) / (N : ℂ) + (p : ℂ) * (a.1.val : ℂ) * (h.val : ℂ) / ((N : ℂ) ^ 2)) +
      2 * Real.pi * Complex.I * ((a.2.val : ℂ) * (k.val : ℂ) / (N : ℂ) + (p : ℂ) * (a.1.val : ℂ) * (k.val : ℂ) / ((N : ℂ) ^ 2)) =
      (2 * Real.pi * Complex.I * (p : ℂ) * (a.1.val : ℂ) * ((h.val : ℂ) + (k.val : ℂ) - ((h + k).val : ℂ)) / ((N : ℂ) ^ 2) +
       2 * Real.pi * Complex.I * ((a.2.val : ℂ) * ((h + k).val : ℂ) / (N : ℂ) + (p : ℂ) * (a.1.val : ℂ) * ((h + k).val : ℂ) / ((N : ℂ) ^ 2))) +
      (((a.2.val * ((h.val + k.val) / N) : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]; field_simp [hN0]
    linear_combination (a.2.val : ℂ) * (N : ℂ) * hhk
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Closed-form twisted spin `θ_{(g, q)} = exp(2πi (g q + p g² / N) / N)` for all `N ≥ 1, p : ℤ`. -/
theorem dwZNSpin_eq_exp {N : ℕ} (hN : 1 ≤ N) (p : ℤ) (g q : ZMod N) :
    dwZNSpin N p (g, q) = Complex.exp (2 * Real.pi * Complex.I *
      ((g.val : ℂ) * (q.val : ℂ) + (p : ℂ) * ((g.val : ℂ) ^ 2) / (N : ℂ)) / (N : ℂ)) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold dwZNSpin dwZNChar; congr 1; field_simp [hN0]

private lemma dwZNChar_star (N : ℕ) (p : ℤ) (a : ZMod N × ZMod N) (h : ZMod N) :
    star (dwZNChar N p a h) = Complex.exp (-(2 * Real.pi * Complex.I *
      ((a.2.val : ℂ) * (h.val : ℂ) / (N : ℂ) + (p : ℂ) * (a.1.val : ℂ) * (h.val : ℂ) / ((N : ℂ) ^ 2)))) := by
  unfold dwZNChar; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_add, map_div₀, map_pow, map_natCast, map_intCast, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]; ring

/-- **All-`N` Unitarity of `𝒟^{ω_{N, p}}(ℤ_N)`:** `Sᴴ * S = 1` for every `N ≥ 1` and `p : ℤ`. -/
theorem dwZNS_unitary {N : ℕ} [NeZero N] (p : ℤ) : (dwZNS N p)ᴴ * dwZNS N p = 1 := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hχ := zmodBicharacter_spec hN
  have hphase : ∀ u v : ZMod N,
      Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℂ) * (v.val : ℂ) / (N : ℂ))) =
      zmodBicharacter N u v := fun u v => by
    unfold zmodBicharacter zmodPhase
    rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp :
        (N : ℤ) ∣ (((u.val * v.val : ℕ) : ℤ) - (((u * v).val : ℕ) : ℤ))) with ⟨q, hq⟩
    have hqC : (u.val : ℂ) * (v.val : ℂ) = ((u * v).val : ℂ) + (N : ℂ) * (q : ℂ) := by
      exact_mod_cast (by linarith : ((u.val * v.val : ℕ) : ℤ) = (((u * v).val : ℕ) : ℤ) + (N : ℤ) * q)
    rw [hqC, show 2 * Real.pi * Complex.I * ((((u * v).val : ℂ) + (N : ℂ) * (q : ℂ)) / (N : ℂ)) =
        2 * Real.pi * Complex.I * (((u * v).val : ℂ) / (N : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN0],
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hdiffB : ∀ u₁ u₂ v : ZMod N,
      Complex.exp (2 * Real.pi * Complex.I * (((u₁.val : ℂ) - (u₂.val : ℂ)) * (v.val : ℂ) / (N : ℂ))) =
      zmodBicharacter N (u₁ - u₂) v := fun u₁ u₂ v => by
    rw [show u₁ - u₂ = u₁ + -u₂ from sub_eq_add_neg u₁ u₂, hχ.add_left, ← hχ.star_eq,
      ← hphase u₁ v, ← hphase u₂ v, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1; simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  ext ⟨g₁, q₁⟩ ⟨g₂, q₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hterm : ∀ h r : ZMod N, (dwZNS N p)ᴴ (g₁, q₁) (h, r) * dwZNS N p (h, r) (g₂, q₂) =
      (1 / ((N : ℂ) ^ 2)) * (Complex.exp (2 * Real.pi * Complex.I *
        (((q₁.val : ℂ) - (q₂.val : ℂ)) * (h.val : ℂ) / (N : ℂ) +
         2 * (p : ℂ) * ((g₁.val : ℂ) - (g₂.val : ℂ)) * (h.val : ℂ) / ((N : ℂ) ^ 2))) *
       zmodBicharacter N (g₁ - g₂) r) := fun h r => by
    simp only [Matrix.conjTranspose_apply, dwZNS, Matrix.of_apply, star_mul, star_star]
    rw [show star (1 / (N : ℂ)) = 1 / (N : ℂ) by simp, dwZNChar_star, dwZNChar_star, ← hdiffB g₁ g₂ r]
    unfold dwZNChar
    calc _ = (1 / ((N : ℂ) ^ 2)) *
          (Complex.exp (2 * Real.pi * Complex.I * ((q₁.val : ℂ) * (h.val : ℂ) / (N : ℂ) + (p : ℂ) * (g₁.val : ℂ) * (h.val : ℂ) / ((N : ℂ) ^ 2))) *
           Complex.exp (2 * Real.pi * Complex.I * ((r.val : ℂ) * (g₁.val : ℂ) / (N : ℂ) + (p : ℂ) * (h.val : ℂ) * (g₁.val : ℂ) / ((N : ℂ) ^ 2))) *
           Complex.exp (-(2 * Real.pi * Complex.I * ((r.val : ℂ) * (g₂.val : ℂ) / (N : ℂ) + (p : ℂ) * (h.val : ℂ) * (g₂.val : ℂ) / ((N : ℂ) ^ 2)))) *
           Complex.exp (-(2 * Real.pi * Complex.I * ((q₂.val : ℂ) * (h.val : ℂ) / (N : ℂ) + (p : ℂ) * (g₂.val : ℂ) * (h.val : ℂ) / ((N : ℂ) ^ 2))))) := by ring
      _ = _ := by rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, bicharacter_sum_eq hχ, ZMod.card]
  by_cases hg : g₁ = g₂
  · subst hg
    simp only [sub_self, ite_true, mul_zero, zero_mul, zero_div, add_zero, Prod.mk.injEq, true_and]
    simp_rw [hdiffB q₁ q₂, ← Finset.sum_mul, bicharacter_sum_eq hχ, ZMod.card]
    by_cases hqq : q₁ = q₂
    · subst hqq; simp only [sub_self, ite_true]; field_simp [hN0]
    · simp [hqq, sub_ne_zero.mpr hqq]
  · simp [hg, sub_ne_zero.mpr hg]

/-! ### 3. Case 1: `G = ℤ₂` — Double Semion `𝒟^ω(ℤ₂)` vs. Toric Code `𝒟(ℤ₂)` -/

/-- The nontrivial Type-I 3-cocycle on `ℤ₂`: `ω(a, b, c) = -1` iff `a = b = c = 1`, else `1`. -/
def omegaZ2 (a b c : ZMod 2) : ℂ := if a = 1 ∧ b = 1 ∧ c = 1 then -1 else 1

/-- `omegaZ2` coincides pointwise with `omegaZN 2 1` and is a normalized 3-cocycle. -/
theorem omegaZ2_eq_omegaZN (a b c : ZMod 2) : omegaZ2 a b c = omegaZN 2 1 a b c := by
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> rcases hz2 c with rfl | rfl
  all_goals unfold omegaZ2 omegaZN; try (simp [show (1 : ZMod 2) + 1 = 0 by decide]; done)
  simp only [and_self, ↓reduceIte, ZMod.val_one, Nat.cast_one, Int.cast_one, Nat.cast_ofNat,
    show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, Nat.cast_zero, sub_zero]
  rw [show 2 * Real.pi * Complex.I * 1 * 1 * (1 + 1) / 2 ^ 2 = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]

theorem omegaZ2_is3Cocycle : Is3Cocycle omegaZ2 := by
  have heq : omegaZ2 = omegaZN 2 1 := funext fun a => funext fun b => funext fun c => omegaZ2_eq_omegaZN a b c
  rw [heq]; exact omegaZN_is3Cocycle (by omega) 1

/-- **Nontriviality in `H³(ℤ₂, U(1)) ≅ ℤ₂`:** `omegaZ2` is NOT a 3-coboundary. -/
theorem omegaZ2_not_is3Coboundary : ¬ Is3Coboundary omegaZ2 := by
  rintro ⟨η, hη, h⟩
  have h100 := h 1 0 0; have h001 := h 0 0 1; have h111 := h 1 1 1
  simp only [omegaZ2, coboundary3, add_zero, zero_add, show (1 : ZMod 2) + 1 = 0 by decide,
    show (0 : ZMod 2) ≠ 1 by decide, and_false, false_and, ↓reduceIte, and_self] at h100 h001 h111
  have e10 : η 1 0 = η 0 0 := (unit_eq_of_mul_star_eq_one (hη 1 0) (by
    linear_combination -h100 - η 0 0 * star (η 1 0) * unit_mul_star (hη 1 0))).symm
  have e01 : η 0 1 = η 0 0 := unit_eq_of_mul_star_eq_one (hη 0 0) (by
    linear_combination -h001 - η 0 1 * star (η 0 0) * unit_mul_star (hη 0 1))
  have h1 : (1 : ℂ) = -1 := by
    calc (1 : ℂ) = (η 1 1 * star (η 1 1)) * (η 0 0 * star (η 0 0)) := by rw [unit_mul_star (hη 1 1), unit_mul_star (hη 0 0), mul_one]
      _ = η 1 1 * star (η 0 1) * η 1 0 * star (η 1 1) := by rw [e10, e01]; ring
      _ = -1 := h111.symm
  norm_num at h1

/-- Simple anyons, characters, spins, and modular `S, T` matrices of `𝒟^{ω}(ℤ₂)`. -/
abbrev DWZ2Anyon := ZMod 2 × ZMod 2
noncomputable def dwZ2Char (a : DWZ2Anyon) (h : ZMod 2) : ℂ := dwZNChar 2 1 a h
noncomputable def dwZ2Spin (a : DWZ2Anyon) : ℂ := dwZNSpin 2 1 a
noncomputable def dwZ2S : Matrix DWZ2Anyon DWZ2Anyon ℂ := dwZNS 2 1
noncomputable def dwZ2T : Matrix DWZ2Anyon DWZ2Anyon ℂ := Matrix.diagonal dwZ2Spin

private lemma dwZNChar21_eval (a : DWZ2Anyon) (h : ZMod 2) :
    dwZNChar 2 1 a h = if h = 0 then 1 else if a = (0, 0) then 1 else if a = (0, 1) then -1
      else if a = (1, 0) then Complex.I else -Complex.I := by
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases a with ⟨g, q⟩
  rcases hz2 g with rfl | rfl <;> rcases hz2 q with rfl | rfl <;> rcases hz2 h with rfl | rfl
  · simp [dwZNChar]
  · simp [dwZNChar]
  · simp [dwZNChar]
  · simp only [dwZNChar, show (1 : ZMod 2) ≠ 0 by decide, Prod.mk.injEq, and_false, ↓reduceIte,
      ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
    rw [show 2 * Real.pi * Complex.I * (1 * 1 / 2 + 1 * 0 * 1 / 2 ^ 2) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
  · simp [dwZNChar]
  · simp only [dwZNChar, show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide, Prod.mk.injEq, false_and,
      and_self, ↓reduceIte, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
    rw [show 2 * Real.pi * Complex.I * (0 * 1 / 2 + 1 * 1 * 1 / 2 ^ 2) = Real.pi / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  · simp [dwZNChar]
  · simp only [dwZNChar, show (1 : ZMod 2) ≠ 0 by decide, Prod.mk.injEq, false_and, and_false, ↓reduceIte,
      ZMod.val_one, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
    rw [show 2 * Real.pi * Complex.I * (1 * 1 / 2 + 1 * 1 * 1 / 2 ^ 2) = Real.pi * Complex.I + Real.pi / 2 * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_one_mul]

/-- Exact topological spin spectrum `(1, 1, i, -i)` of `𝒟^{ω}(ℤ₂)`. -/
theorem dwZ2Spin_values :
    dwZ2Spin (0, 0) = 1 ∧ dwZ2Spin (0, 1) = 1 ∧ dwZ2Spin (1, 0) = Complex.I ∧ dwZ2Spin (1, 1) = -Complex.I := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dwZ2Spin, dwZNSpin, dwZNChar21_eval]

private def dwZ2STable (a b : DWZ2Anyon) : ℤ := if a.1 * b.2 + a.2 * b.1 + a.1 * b.1 = 0 then 1 else -1

private lemma dwZ2S_eq_table (a b : DWZ2Anyon) : dwZ2S a b = (dwZ2STable a b : ℂ) / 2 := by
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases a with ⟨g₁, q₁⟩; rcases b with ⟨g₂, q₂⟩
  rcases hz2 g₁ with rfl | rfl <;> rcases hz2 q₁ with rfl | rfl <;>
    rcases hz2 g₂ with rfl | rfl <;> rcases hz2 q₂ with rfl | rfl <;>
    (simp only [dwZ2S, dwZNS, Matrix.of_apply, dwZNChar21_eval, dwZ2STable, show (1 : ZMod 2) ≠ 0 by decide,
      show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) + 1 = 0 by decide, Prod.mk.injEq, and_self, and_false,
      false_and, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add, Complex.star_def, map_one, map_neg,
      Complex.conj_I, Nat.cast_ofNat, Int.cast_one, Int.cast_neg]; try ring_nf; try (rw [Complex.I_sq]; ring))

private lemma sum_dwZ2Anyon (f : DWZ2Anyon → ℂ) : ∑ x : DWZ2Anyon, f x = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [show (Finset.univ : Finset DWZ2Anyon) = {(0, 0), (0, 1), (1, 0), (1, 1)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

/-- Modular `S, T` axioms of `𝒟^{ω}(ℤ₂)`: symmetric, real, unitary, `S² = 1`, `(S T)³ = S²`. -/
theorem dwZ2_modular_axioms :
    (∀ a b, dwZ2S a b = dwZ2S b a) ∧ (∀ a b, star (dwZ2S a b) = dwZ2S a b) ∧
    dwZ2Sᴴ * dwZ2S = 1 ∧ dwZ2S * dwZ2S = 1 ∧ (dwZ2S * dwZ2T) ^ 3 = dwZ2S * dwZ2S := by
  have hsymm : ∀ a b, dwZ2S a b = dwZ2S b a := fun a b => by
    rw [dwZ2S_eq_table, dwZ2S_eq_table]; congr 1; exact_mod_cast (by revert a b; decide : dwZ2STable a b = dwZ2STable b a)
  have hreal : ∀ a b, star (dwZ2S a b) = dwZ2S a b := fun a b => by rw [dwZ2S_eq_table]; simp
  have hunit : dwZ2Sᴴ * dwZ2S = 1 := dwZNS_unitary 1
  have hH : dwZ2Sᴴ = dwZ2S := by ext a b; rw [Matrix.conjTranspose_apply, hreal, hsymm]
  have hsq : dwZ2S * dwZ2S = 1 := by simpa [hH] using hunit
  have hTinvT : Matrix.diagonal (fun x => star (dwZ2Spin x)) * dwZ2T = 1 := by
    ext a b; simp only [dwZ2T, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · rcases dwZ2Spin_values with ⟨h00, h01, h10, h11⟩; rcases a with ⟨g, q⟩
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) g with rfl | rfl <;>
        rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) q with rfl | rfl <;> simp [h00, h01, h10, h11, Complex.conj_I]
    · rfl
  have hSTS : dwZ2S * dwZ2T * dwZ2S =
      Matrix.diagonal (fun x => star (dwZ2Spin x)) * dwZ2S * Matrix.diagonal (fun x => star (dwZ2Spin x)) := by
    ext a b; rw [Matrix.mul_apply]; simp only [dwZ2T, Matrix.mul_diagonal, Matrix.diagonal_mul, sum_dwZ2Anyon]
    rcases dwZ2Spin_values with ⟨h00, h01, h10, h11⟩; rcases a with ⟨g₁, q₁⟩; rcases b with ⟨g₂, q₂⟩
    have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases hz2 g₁ with rfl | rfl <;> rcases hz2 q₁ with rfl | rfl <;>
      rcases hz2 g₂ with rfl | rfl <;> rcases hz2 q₂ with rfl | rfl <;>
      (simp only [dwZ2S_eq_table, dwZ2STable, h00, h01, h10, h11, star_one, star_neg, Complex.star_def,
        Complex.conj_I, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide,
        mul_zero, mul_one, one_mul, add_zero, zero_add, ↓reduceIte, Int.cast_one, Int.cast_neg]; ring_nf; try (rw [Complex.I_sq]; ring))
  have hST3 : (dwZ2S * dwZ2T) ^ 3 = dwZ2S * dwZ2S := by
    calc (dwZ2S * dwZ2T) ^ 3 = (dwZ2S * dwZ2T * dwZ2S) * (dwZ2T * dwZ2S * dwZ2T) := by simp only [pow_three, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun x => star (dwZ2Spin x)) * dwZ2S *
            (Matrix.diagonal (fun x => star (dwZ2Spin x)) * dwZ2T) * dwZ2S * dwZ2T := by rw [hSTS]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun x => star (dwZ2Spin x)) * (dwZ2S * dwZ2S) * dwZ2T := by rw [hTinvT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = dwZ2S * dwZ2S := by rw [hsq, Matrix.mul_one, hTinvT]
  exact ⟨hsymm, hreal, hunit, hsq, hST3⟩

/-- Verlinde fusion integrality for `𝒟^{ω}(ℤ₂)`: every Verlinde sum equals `if a + b = c then 1 else 0`. -/
theorem dwZ2_verlinde_nonneg_int (a b c : DWZ2Anyon) :
    ∑ x : DWZ2Anyon, dwZ2S a x * dwZ2S b x * star (dwZ2S c x) / dwZ2S (0, 0) x =
      ((if a + b = c then 1 else 0 : ℕ) : ℂ) := by
  have hint : ∑ x : DWZ2Anyon, dwZ2STable a x * dwZ2STable b x * dwZ2STable c x = if a + b = c then 4 else 0 := by revert a b c; decide
  have hterm : ∀ x : DWZ2Anyon, dwZ2S a x * dwZ2S b x * star (dwZ2S c x) / dwZ2S (0, 0) x =
      ((dwZ2STable a x * dwZ2STable b x * dwZ2STable c x : ℤ) : ℂ) / 4 := fun x => by
    rw [dwZ2_modular_axioms.2.1, dwZ2S_eq_table a x, dwZ2S_eq_table b x, dwZ2S_eq_table c x,
      dwZ2S_eq_table (0, 0) x, show dwZ2STable (0, 0) x = 1 by simp [dwZ2STable]]; push_cast; ring
  simp_rw [hterm, ← Finset.sum_div, ← Int.cast_sum]; rw [hint]; split_ifs <;> norm_num

/-- Explicit additive isomorphism `𝒟^{ω}(ℤ₂) ≃+ Semion ⊠ SemionBar`, `(g, q) ↦ (g + q, q)`. -/
def dwZ2ToDoubleSemion : DWZ2Anyon ≃+ (ZMod 2 × ZMod 2) where
  toFun a := (a.1 + a.2, a.2)
  invFun b := (b.1 + b.2, b.2)
  left_inv a := by rcases a with ⟨g, q⟩; revert g q; decide
  right_inv b := by rcases b with ⟨g, q⟩; revert g q; decide
  map_add' a b := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring

/-- **Exact Braided Modular Equivalence `𝒟^{ω}(ℤ₂) ≃ Semion ⊠ SemionBar` & Separation from Toric
Code `𝒟(ℤ₂)`:** `dwZ2ToDoubleSemion` preserves BOTH `T` (`evenStackedSpin 2 1`) and `S`
(`(1/2) * stackedBraiding 2 1`), whereas NO spin-preserving bijection exists to untwisted `𝒟(ℤ₂)`. -/
theorem dwZ2_equiv_doubleSemion_and_ne_toricCode :
    (∀ a : DWZ2Anyon, dwZ2Spin a = evenStackedSpin 2 1 (dwZ2ToDoubleSemion a)) ∧
    (∀ a b : DWZ2Anyon, dwZ2S a b = (1 / 2 : ℂ) * stackedBraiding 2 1 (dwZ2ToDoubleSemion a) (dwZ2ToDoubleSemion b)) ∧
    (¬ ∃ f : DWZ2Anyon ≃ LineCharge 2, ∀ a : DWZ2Anyon, topologicalSpin 2 (f a) = dwZ2Spin a) := by
  have hT : ∀ a : DWZ2Anyon, dwZ2Spin a = evenStackedSpin 2 1 (dwZ2ToDoubleSemion a) := fun a => by
    rcases dwZ2Spin_values with ⟨w00, w01, w10, w11⟩; rcases doubleSemion_vs_toricCode with ⟨e00, e10, e01, e11, _⟩
    rcases a with ⟨g, q⟩
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) g with rfl | rfl <;>
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) q with rfl | rfl
    · simpa [dwZ2ToDoubleSemion] using w00.trans e00.symm
    · simpa [dwZ2ToDoubleSemion] using w01.trans e11.symm
    · simpa [dwZ2ToDoubleSemion] using w10.trans e10.symm
    · simpa [dwZ2ToDoubleSemion, show (1 : ZMod 2) + 1 = 0 by decide] using w11.trans e01.symm
  have hS : ∀ a b : DWZ2Anyon, dwZ2S a b = (1 / 2 : ℂ) * stackedBraiding 2 1 (dwZ2ToDoubleSemion a) (dwZ2ToDoubleSemion b) := by
    have hph : ∀ x : ZMod 2, zmodPhase 2 x = if x = 0 then 1 else -1 := fun x => by
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) x with rfl | rfl
      · simp [zmodPhase]
      · simp only [zmodPhase, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, ZMod.val_one, Nat.cast_one, Nat.cast_ofNat]
        rw [show 2 * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    intro ⟨g₁, q₁⟩ ⟨g₂, q₂⟩; have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases hz2 g₁ with rfl | rfl <;> rcases hz2 q₁ with rfl | rfl <;>
      rcases hz2 g₂ with rfl | rfl <;> rcases hz2 q₂ with rfl | rfl <;>
      (simp only [dwZ2S_eq_table, dwZ2STable, dwZ2ToDoubleSemion, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        stackedBraiding, tqftBraiding, hph, show (1 : ZMod 2) + 1 = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide,
        show (-1 : ZMod 2) = 1 by decide, Int.cast_one, Int.cast_neg, mul_zero, mul_one, one_mul, add_zero, zero_add, ↓reduceIte]; try norm_num)
  refine ⟨hT, hS, ?_⟩
  rintro ⟨f, hf⟩; apply doubleSemion_vs_toricCode.2.2.2.2.2.2
  refine ⟨dwZ2ToDoubleSemion.symm.toEquiv.trans f, fun x => ?_⟩
  change topologicalSpin 2 (f (dwZ2ToDoubleSemion.symm x)) = _; rw [hf, hT, dwZ2ToDoubleSemion.apply_symm_apply]

/-! ### 4. Master Summary Theorem -/

/-- **Master Summary Theorem for Dijkgraaf–Witten 3-Cohomology and Abelian Twisted Doubles.** -/
theorem dijkgraaf_witten_cohomology_master :
    (∀ (N : ℕ), 1 ≤ N → ∀ (p : ℤ),
      Is3Cocycle (omegaZN N p) ∧ (∀ g : ZMod N, Is2Cocycle (slant (omegaZN N p) g)) ∧
      (∀ g q : ZMod N, dwZNSpin N p (g, q) = Complex.exp (2 * Real.pi * Complex.I *
        ((g.val : ℂ) * (q.val : ℂ) + (p : ℂ) * ((g.val : ℂ) ^ 2) / (N : ℂ)) / (N : ℂ)))) ∧
    (Is3Cocycle omegaZ2 ∧ ¬ Is3Coboundary omegaZ2) ∧
    (dwZ2Spin (0, 0) = 1 ∧ dwZ2Spin (0, 1) = 1 ∧ dwZ2Spin (1, 0) = Complex.I ∧ dwZ2Spin (1, 1) = -Complex.I) ∧
    (dwZ2Sᴴ * dwZ2S = 1 ∧ dwZ2S * dwZ2S = 1 ∧ (dwZ2S * dwZ2T) ^ 3 = dwZ2S * dwZ2S) ∧
    (∀ a : DWZ2Anyon, dwZ2Spin a = evenStackedSpin 2 1 (dwZ2ToDoubleSemion a)) ∧
    (∀ a b : DWZ2Anyon, dwZ2S a b = (1 / 2 : ℂ) * stackedBraiding 2 1 (dwZ2ToDoubleSemion a) (dwZ2ToDoubleSemion b)) ∧
    (¬ ∃ f : DWZ2Anyon ≃ LineCharge 2, ∀ a : DWZ2Anyon, topologicalSpin 2 (f a) = dwZ2Spin a) :=
  ⟨fun _ hN p => ⟨omegaZN_is3Cocycle hN p, fun g => slant_is2Cocycle (omegaZN_is3Cocycle hN p) g, dwZNSpin_eq_exp hN p⟩,
   ⟨omegaZ2_is3Cocycle, omegaZ2_not_is3Coboundary⟩, dwZ2Spin_values,
   ⟨dwZ2_modular_axioms.2.2.1, dwZ2_modular_axioms.2.2.2.1, dwZ2_modular_axioms.2.2.2.2⟩,
   dwZ2_equiv_doubleSemion_and_ne_toricCode.1, dwZ2_equiv_doubleSemion_and_ne_toricCode.2.1,
   dwZ2_equiv_doubleSemion_and_ne_toricCode.2.2⟩

end EverythingIsALie.GeneralizedSymmetries.DijkgraafWitten
