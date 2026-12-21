/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.DijkgraafWittenTypeIII

/-!
# 4D Dijkgraaf–Witten Group Cohomology `H⁴(G, U(1))`, Slant Product, and Type-IV `ℤ₂⁴` SPT

Formalizes 3+1D bosonic symmetry-protected topological phases and 4D Dijkgraaf–Witten
cohomology from first principles:

1. **Normalized 4-Cocycles, Coboundaries, and `H⁴(G, U(1))`:**
   Defines normalized `U(1)`-valued 4-cocycles `Is4Cocycle`, 4-coboundaries `coboundary4`,
   cohomologous equivalence `Is4Cohomologous`, and the pointwise-multiplication abelian group
   `H4U1 G` on any additive group `G`.
2. **Exact 3+1D → 2+1D Slant Product `slant4 : Z⁴(G, U(1)) → Z³(G, U(1))`:**
   Defines `slant4 ν g a b c = star (ν g a b c) * ν a g b c * star (ν a b g c) * ν a b c g` on
   any additive abelian group `G`. Proves unconditionally that `slant4` sends 4-cocycles to
   normalized 3-cocycles, satisfies the Cartan coboundary identity
   `slant4 (coboundary4 ω) g = coboundary3 (slant ω g)`, and descends to `H⁴ → H³`.
3. **Iterated Double Slant Product & Alternating 4-Commutator Invariant `comm4`:**
   Proves that `doubleSlant4 ν g h = slant (slant4 ν g) h` is a normalized 2-cocycle invariant
   up to 2-coboundaries under 4-coboundaries, and that `comm4 ν g h k l = commBichar (slant4 ν g) h k l`
   is completely alternating, multilinear in all four arguments, invariant on `H⁴(G, U(1))`, and
   trivial on 4-coboundaries.
4. **Nontrivial Type-IV 4-Cocycle `omegaIV` on `ℤ₂⁴` vs. Triviality of `H⁴(ℤ₂, U(1))`:**
   Constructs `omegaIV a b c d = (-1)^(a 0 * b 1 * c 2 * d 3)` on `G4 := Fin 4 → ZMod 2`, proves
   `Is4Cocycle omegaIV`, proves its slant product `slant4 omegaIV e0` restricts on `ℤ₂³ ⊂ ℤ₂⁴`
   literally to the nontrivial Type-III 3-cocycle `omegaTypeIII` of `𝒟^{ω_III}(ℤ₂³) ≃ 𝒟(D₈)`,
   derives `¬ Is3Coboundary (slant4 omegaIV e0)`, `comm4 omegaIV e0 e1 e2 e3 = -1`, and
   `¬ Is4Coboundary omegaIV` (`Nontrivial (H4U1 G4)`). Contrasts this with an unconditional proof
   that every normalized 4-cocycle on `ℤ₂` is a 4-coboundary (`Subsingleton (H4U1 (ZMod 2))`).
-/

namespace EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D

open EverythingIsALie.GeneralizedSymmetries.DijkgraafWitten EverythingIsALie.GeneralizedSymmetries.DijkgraafWittenTypeIII

/-! ### 1. Normalized 4-Cocycles, 4-Coboundaries, and the Abelian Group `H⁴(G, U(1))` -/

private lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  have h : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  simpa [Complex.star_def, h] using Complex.mul_conj z

private lemma unit_star_mul {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]; exact unit_mul_star hz

private lemma unit_eq_of_mul_star_eq_one {z w : ℂ} (hw : ‖w‖ = 1) (h : z * star w = 1) : z = w := by
  calc z = (z * star w) * w := by rw [mul_assoc, unit_star_mul hw, mul_one]
    _ = w := by rw [h, one_mul]

/-- Normalized `U(1)`-valued 4-cocycle on an additive group `G`. -/
structure Is4Cocycle {G : Type*} [AddGroup G] (ν : G → G → G → G → ℂ) : Prop where
  unit : ∀ g₁ g₂ g₃ g₄, ‖ν g₁ g₂ g₃ g₄‖ = 1
  norm₁ : ∀ g₂ g₃ g₄, ν 0 g₂ g₃ g₄ = 1
  norm₂ : ∀ g₁ g₃ g₄, ν g₁ 0 g₃ g₄ = 1
  norm₃ : ∀ g₁ g₂ g₄, ν g₁ g₂ 0 g₄ = 1
  norm₄ : ∀ g₁ g₂ g₃, ν g₁ g₂ g₃ 0 = 1
  cocycle : ∀ g₁ g₂ g₃ g₄ g₅,
    ν g₂ g₃ g₄ g₅ * ν g₁ (g₂ + g₃) g₄ g₅ * ν g₁ g₂ g₃ (g₄ + g₅) =
      ν (g₁ + g₂) g₃ g₄ g₅ * ν g₁ g₂ (g₃ + g₄) g₅ * ν g₁ g₂ g₃ g₄

/-- `U(1)`-valued 4-coboundary
`dω(g₁, g₂, g₃, g₄) = ω(g₂,g₃,g₄) ω(g₁+g₂,g₃,g₄)⁻¹ ω(g₁,g₂+g₃,g₄) ω(g₁,g₂,g₃+g₄)⁻¹ ω(g₁,g₂,g₃)`. -/
def coboundary4 {G : Type*} [AddGroup G] (ω : G → G → G → ℂ) (g₁ g₂ g₃ g₄ : G) : ℂ :=
  ω g₂ g₃ g₄ * star (ω (g₁ + g₂) g₃ g₄) * ω g₁ (g₂ + g₃) g₄ *
    star (ω g₁ g₂ (g₃ + g₄)) * ω g₁ g₂ g₃

/-- Predicate that a 4-cochain is a `U(1)`-valued 4-coboundary. -/
def Is4Coboundary {G : Type*} [AddGroup G] (ν : G → G → G → G → ℂ) : Prop :=
  ∃ ω : G → G → G → ℂ, (∀ a b c, ‖ω a b c‖ = 1) ∧
    ∀ g₁ g₂ g₃ g₄, ν g₁ g₂ g₃ g₄ = coboundary4 ω g₁ g₂ g₃ g₄

/-- Cohomologous equivalence of 4-cocycles modulo `U(1)`-valued 4-coboundaries. -/
def Is4Cohomologous {G : Type*} [AddGroup G] (ν₁ ν₂ : G → G → G → G → ℂ) : Prop :=
  ∃ ω : G → G → G → ℂ, (∀ a b c, ‖ω a b c‖ = 1) ∧
    ∀ g₁ g₂ g₃ g₄, ν₁ g₁ g₂ g₃ g₄ = ν₂ g₁ g₂ g₃ g₄ * coboundary4 ω g₁ g₂ g₃ g₄

lemma coboundary4_unit {G : Type*} [AddGroup G] {ω : G → G → G → ℂ}
    (hω : ∀ a b c, ‖ω a b c‖ = 1) (g₁ g₂ g₃ g₄ : G) : ‖coboundary4 ω g₁ g₂ g₃ g₄‖ = 1 := by
  unfold coboundary4; simp only [norm_mul, norm_star, hω, mul_one]

lemma coboundary4_one {G : Type*} [AddGroup G] (g₁ g₂ g₃ g₄ : G) :
    coboundary4 (fun _ _ _ : G => (1 : ℂ)) g₁ g₂ g₃ g₄ = 1 := by
  simp [coboundary4]

lemma coboundary4_mul {G : Type*} [AddGroup G] (ω₁ ω₂ : G → G → G → ℂ) (g₁ g₂ g₃ g₄ : G) :
    coboundary4 (fun a b c => ω₁ a b c * ω₂ a b c) g₁ g₂ g₃ g₄ =
      coboundary4 ω₁ g₁ g₂ g₃ g₄ * coboundary4 ω₂ g₁ g₂ g₃ g₄ := by
  unfold coboundary4; simp only [star_mul]; ring

lemma coboundary4_star {G : Type*} [AddGroup G] (ω : G → G → G → ℂ) (g₁ g₂ g₃ g₄ : G) :
    coboundary4 (fun a b c => star (ω a b c)) g₁ g₂ g₃ g₄ = star (coboundary4 ω g₁ g₂ g₃ g₄) := by
  unfold coboundary4; simp only [star_mul, star_star]; ring

/-- Every normalized unit-modulus 3-cochain `ω` produces a normalized 4-cocycle `coboundary4 ω`. -/
theorem coboundary4_is4Cocycle {G : Type*} [AddGroup G] {ω : G → G → G → ℂ}
    (hunit : ∀ a b c, ‖ω a b c‖ = 1)
    (h1 : ∀ b c, ω 0 b c = 1) (h2 : ∀ a c, ω a 0 c = 1) (h3 : ∀ a b, ω a b 0 = 1) :
    Is4Cocycle (coboundary4 ω) where
  unit := coboundary4_unit hunit
  norm₁ b c d := by
    unfold coboundary4
    rw [zero_add, h1 (b + c) d, h1 b (c + d), h1 b c, star_one, mul_one, mul_one, mul_one,
      unit_mul_star (hunit b c d)]
  norm₂ a c d := by
    unfold coboundary4
    rw [add_zero, zero_add, h1 c d, h2 a (c + d), h2 a c, star_one, one_mul, mul_one, mul_one,
      unit_star_mul (hunit a c d)]
  norm₃ a b d := by
    unfold coboundary4
    rw [add_zero, zero_add, h2 b d, h2 (a + b) d, h3 a b, star_one, one_mul, one_mul, mul_one,
      unit_mul_star (hunit a b d)]
  norm₄ a b c := by
    unfold coboundary4
    rw [add_zero, h3 b c, h3 (a + b) c, h3 a (b + c), star_one, one_mul, one_mul, one_mul,
      unit_star_mul (hunit a b c)]
  cocycle g₁ g₂ g₃ g₄ g₅ := by
    have u : ∀ a b c, ω a b c * star (ω a b c) = 1 := fun a b c => unit_mul_star (hunit a b c)
    have hL : coboundary4 ω g₂ g₃ g₄ g₅ * coboundary4 ω g₁ (g₂ + g₃) g₄ g₅ *
        coboundary4 ω g₁ g₂ g₃ (g₄ + g₅) *
        star (coboundary4 ω (g₁ + g₂) g₃ g₄ g₅ * coboundary4 ω g₁ g₂ (g₃ + g₄) g₅ *
          coboundary4 ω g₁ g₂ g₃ g₄) = 1 := by
      unfold coboundary4
      simp only [star_mul, star_star, add_assoc g₁ g₂ g₃, add_assoc g₂ g₃ g₄, add_assoc g₃ g₄ g₅]
      calc _ =
          (ω g₃ g₄ g₅ * star (ω g₃ g₄ g₅)) * (ω (g₂ + g₃) g₄ g₅ * star (ω (g₂ + g₃) g₄ g₅)) *
          (ω g₂ (g₃ + g₄) g₅ * star (ω g₂ (g₃ + g₄) g₅)) * (ω g₂ g₃ (g₄ + g₅) * star (ω g₂ g₃ (g₄ + g₅))) *
          (ω g₂ g₃ g₄ * star (ω g₂ g₃ g₄)) * (ω (g₁ + (g₂ + g₃)) g₄ g₅ * star (ω (g₁ + (g₂ + g₃)) g₄ g₅)) *
          (ω g₁ (g₂ + (g₃ + g₄)) g₅ * star (ω g₁ (g₂ + (g₃ + g₄)) g₅)) *
          (ω g₁ (g₂ + g₃) (g₄ + g₅) * star (ω g₁ (g₂ + g₃) (g₄ + g₅))) *
          (ω g₁ (g₂ + g₃) g₄ * star (ω g₁ (g₂ + g₃) g₄)) *
          (ω (g₁ + g₂) (g₃ + g₄) g₅ * star (ω (g₁ + g₂) (g₃ + g₄) g₅)) *
          (ω (g₁ + g₂) g₃ (g₄ + g₅) * star (ω (g₁ + g₂) g₃ (g₄ + g₅))) *
          (ω (g₁ + g₂) g₃ g₄ * star (ω (g₁ + g₂) g₃ g₄)) *
          (ω g₁ g₂ (g₃ + (g₄ + g₅)) * star (ω g₁ g₂ (g₃ + (g₄ + g₅)))) *
          (ω g₁ g₂ (g₃ + g₄) * star (ω g₁ g₂ (g₃ + g₄))) * (ω g₁ g₂ g₃ * star (ω g₁ g₂ g₃)) := by ring
        _ = 1 := by simp only [u, mul_one]
    exact unit_eq_of_mul_star_eq_one
      (by simp only [norm_mul, coboundary4_unit hunit, mul_one]) hL

/-- Bundled normalized `U(1)`-valued 4-cocycle on `G`. -/
@[ext] structure Cocycle4 (G : Type*) [AddGroup G] where
  toFun : G → G → G → G → ℂ
  is4Cocycle : Is4Cocycle toFun

namespace Cocycle4

variable {G : Type*} [AddGroup G]

instance : One (Cocycle4 G) where
  one := ⟨fun _ _ _ _ => 1,
    ⟨fun _ _ _ _ => by simp, fun _ _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => by ring⟩⟩

instance : Mul (Cocycle4 G) where
  mul ν₁ ν₂ := ⟨fun a b c d => ν₁.toFun a b c d * ν₂.toFun a b c d,
    ⟨fun a b c d => by rw [norm_mul, ν₁.is4Cocycle.unit, ν₂.is4Cocycle.unit, mul_one],
     fun b c d => by rw [ν₁.is4Cocycle.norm₁, ν₂.is4Cocycle.norm₁, mul_one],
     fun a c d => by rw [ν₁.is4Cocycle.norm₂, ν₂.is4Cocycle.norm₂, mul_one],
     fun a b d => by rw [ν₁.is4Cocycle.norm₃, ν₂.is4Cocycle.norm₃, mul_one],
     fun a b c => by rw [ν₁.is4Cocycle.norm₄, ν₂.is4Cocycle.norm₄, mul_one],
     fun g₁ g₂ g₃ g₄ g₅ => by
       have h1 := ν₁.is4Cocycle.cocycle g₁ g₂ g₃ g₄ g₅
       have h2 := ν₂.is4Cocycle.cocycle g₁ g₂ g₃ g₄ g₅
       calc _ = (ν₁.toFun g₂ g₃ g₄ g₅ * ν₁.toFun g₁ (g₂ + g₃) g₄ g₅ * ν₁.toFun g₁ g₂ g₃ (g₄ + g₅)) *
             (ν₂.toFun g₂ g₃ g₄ g₅ * ν₂.toFun g₁ (g₂ + g₃) g₄ g₅ * ν₂.toFun g₁ g₂ g₃ (g₄ + g₅)) := by ring
         _ = (ν₁.toFun (g₁ + g₂) g₃ g₄ g₅ * ν₁.toFun g₁ g₂ (g₃ + g₄) g₅ * ν₁.toFun g₁ g₂ g₃ g₄) *
             (ν₂.toFun (g₁ + g₂) g₃ g₄ g₅ * ν₂.toFun g₁ g₂ (g₃ + g₄) g₅ * ν₂.toFun g₁ g₂ g₃ g₄) := by rw [h1, h2]
         _ = _ := by ring⟩⟩

instance : Inv (Cocycle4 G) where
  inv ν := ⟨fun a b c d => star (ν.toFun a b c d),
    ⟨fun a b c d => by rw [norm_star, ν.is4Cocycle.unit],
     fun b c d => by rw [ν.is4Cocycle.norm₁, star_one],
     fun a c d => by rw [ν.is4Cocycle.norm₂, star_one],
     fun a b d => by rw [ν.is4Cocycle.norm₃, star_one],
     fun a b c => by rw [ν.is4Cocycle.norm₄, star_one],
     fun g₁ g₂ g₃ g₄ g₅ => by
       have h := congrArg star (ν.is4Cocycle.cocycle g₁ g₂ g₃ g₄ g₅)
       simp only [star_mul] at h; linear_combination h⟩⟩

instance : CommGroup (Cocycle4 G) where
  mul_assoc a b c := by ext g₁ g₂ g₃ g₄; exact mul_assoc _ _ _
  one_mul a := by ext g₁ g₂ g₃ g₄; exact one_mul _
  mul_one a := by ext g₁ g₂ g₃ g₄; exact mul_one _
  inv_mul_cancel a := by ext g₁ g₂ g₃ g₄; exact unit_star_mul (a.is4Cocycle.unit g₁ g₂ g₃ g₄)
  mul_comm a b := by ext g₁ g₂ g₃ g₄; exact mul_comm _ _

/-- Subgroup of normalized 4-coboundaries inside `Cocycle4 G`. -/
def coboundarySubgroup (G : Type*) [AddGroup G] : Subgroup (Cocycle4 G) where
  carrier := {ν | Is4Coboundary ν.toFun}
  one_mem' := ⟨fun _ _ _ => 1, fun _ _ _ => by simp, fun _ _ _ _ => (coboundary4_one _ _ _ _).symm⟩
  mul_mem' {ν₁ ν₂} h₁ h₂ := by
    rcases h₁ with ⟨ω₁, hu₁, he₁⟩; rcases h₂ with ⟨ω₂, hu₂, he₂⟩
    refine ⟨fun a b c => ω₁ a b c * ω₂ a b c,
      fun a b c => by rw [norm_mul, hu₁, hu₂, mul_one], fun a b c d => ?_⟩
    change ν₁.toFun a b c d * ν₂.toFun a b c d = _
    rw [he₁, he₂, coboundary4_mul]
  inv_mem' {ν} h := by
    rcases h with ⟨ω, hu, he⟩
    refine ⟨fun a b c => star (ω a b c), fun a b c => by rw [norm_star, hu], fun a b c d => ?_⟩
    change star (ν.toFun a b c d) = _
    rw [he, coboundary4_star]

end Cocycle4

/-- The fourth group cohomology `H⁴(G, U(1)) = Z⁴(G, U(1)) / B⁴(G, U(1))` as an abelian group. -/
abbrev H4U1 (G : Type*) [AddGroup G] := Cocycle4 G ⧸ Cocycle4.coboundarySubgroup G

/-- Projection of a normalized 4-cocycle to its cohomology class in `H⁴(G, U(1))`. -/
def H4U1.mk {G : Type*} [AddGroup G] (ν : Cocycle4 G) : H4U1 G :=
  QuotientGroup.mk ν

theorem H4U1.mk_eq_one_iff {G : Type*} [AddGroup G] (ν : Cocycle4 G) :
    H4U1.mk ν = 1 ↔ Is4Coboundary ν.toFun :=
  QuotientGroup.eq_one_iff ν

theorem H4U1.mk_eq_iff {G : Type*} [AddGroup G] (ν₁ ν₂ : Cocycle4 G) :
    H4U1.mk ν₁ = H4U1.mk ν₂ ↔ Is4Cohomologous ν₁.toFun ν₂.toFun := by
  rw [H4U1.mk, H4U1.mk, QuotientGroup.eq]
  change Is4Coboundary (fun a b c d => star (ν₁.toFun a b c d) * ν₂.toFun a b c d) ↔
    Is4Cohomologous ν₁.toFun ν₂.toFun
  constructor
  · rintro ⟨ω, hω, heq⟩
    refine ⟨fun a b c => star (ω a b c), fun a b c => by rw [norm_star, hω], fun a b c d => ?_⟩
    have h := congrArg star (heq a b c d)
    simp only [star_mul, star_star] at h
    rw [coboundary4_star, ← h, ← mul_assoc, unit_mul_star (ν₂.is4Cocycle.unit a b c d), one_mul]
  · rintro ⟨ω, hω, heq⟩
    refine ⟨fun a b c => star (ω a b c), fun a b c => by rw [norm_star, hω], fun a b c d => ?_⟩
    dsimp only; rw [heq a b c d, star_mul, coboundary4_star, mul_assoc,
      unit_star_mul (ν₂.is4Cocycle.unit a b c d), mul_one]

/-! ### 2. Exact 3+1D → 2+1D Slant Product `slant4 : Z⁴(G, U(1)) → Z³(G, U(1))` -/

/-- Exact 4-to-3 Dijkgraaf–Witten slant product on an additive abelian group `G`:
`slant4 ν g a b c = ν(g,a,b,c)⁻¹ · ν(a,g,b,c) · ν(a,b,g,c)⁻¹ · ν(a,b,c,g)`. -/
def slant4 {G : Type*} [AddCommGroup G] (ν : G → G → G → G → ℂ) (g a b c : G) : ℂ :=
  star (ν g a b c) * ν a g b c * star (ν a b g c) * ν a b c g

/-- **Slant-Product 3-Cocycle Theorem:** For every additive abelian group `G` and normalized
4-cocycle `ν`, `slant4 ν g` is a normalized 3-cocycle for every background flux `g : G`. -/
theorem slant4_is3Cocycle {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g : G) : DijkgraafWitten.Is3Cocycle (slant4 ν g) where
  unit a b c := by unfold slant4; simp only [norm_mul, norm_star, hν.unit, mul_one]
  norm₁ b c := by unfold slant4; simp [hν.norm₁, hν.norm₂]
  norm₂ a c := by unfold slant4; simp [hν.norm₂, hν.norm₃]
  norm₃ a b := by unfold slant4; simp [hν.norm₃, hν.norm₄]
  cocycle a b c d := by
    unfold slant4
    have c1 := congrArg star (hν.cocycle g a b c d)
    have c2 := hν.cocycle a g b c d
    have c3 := congrArg star (hν.cocycle a b g c d)
    have c4 := hν.cocycle a b c g d
    have c5 := congrArg star (hν.cocycle a b c d g)
    simp only [star_mul] at c1 c3 c5
    have hmul :
        (star (ν g a b (c + d)) * (star (ν g (a + b) c d) * star (ν a b c d))) *
        (ν g b c d * ν a (g + b) c d * ν a g b (c + d)) *
        (star (ν a b g (c + d)) * (star (ν a (b + g) c d) * star (ν b g c d))) *
        (ν b c g d * ν a (b + c) g d * ν a b c (g + d)) *
        (star (ν a b c (d + g)) * (star (ν a (b + c) d g) * star (ν b c d g))) =
        (star (ν g a b c) * (star (ν g a (b + c) d) * star (ν (g + a) b c d))) *
        (ν (a + g) b c d * ν a g (b + c) d * ν a g b c) *
        (star (ν a b g c) * (star (ν a b (g + c) d) * star (ν (a + b) g c d))) *
        (ν (a + b) c g d * ν a b (c + g) d * ν a b c g) *
        (star (ν a b c d) * (star (ν a b (c + d) g) * star (ν (a + b) c d g))) := by
      rw [c1, c2, c3, c4, c5]
    rw [add_comm a g, add_comm b g, add_comm c g, add_comm d g] at hmul
    have u : ∀ x y z w, ν x y z w * star (ν x y z w) = 1 := fun x y z w => unit_mul_star (hν.unit x y z w)
    have h1 :
        ((star (ν g a b c) * (star (ν g a (b + c) d) * star (ν (g + a) b c d))) *
         (ν (g + a) b c d * ν a g (b + c) d * ν a g b c) *
         (star (ν a b g c) * (star (ν a b (g + c) d) * star (ν (a + b) g c d))) *
         (ν (a + b) c g d * ν a b (g + c) d * ν a b c g) *
         (star (ν a b c d) * (star (ν a b (c + d) g) * star (ν (a + b) c d g)))) *
        star ((star (ν g a b (c + d)) * (star (ν g (a + b) c d) * star (ν a b c d))) *
          (ν g b c d * ν a (g + b) c d * ν a g b (c + d)) *
          (star (ν a b g (c + d)) * (star (ν a (g + b) c d) * star (ν b g c d))) *
          (ν b c g d * ν a (b + c) g d * ν a b c (g + d)) *
          (star (ν a b c (g + d)) * (star (ν a (b + c) d g) * star (ν b c d g)))) = 1 := by
      rw [← hmul]; exact unit_mul_star (by simp only [norm_mul, norm_star, hν.unit, mul_one])
    have hprod :
        ((star (ν g a b c) * ν a g b c * star (ν a b g c) * ν a b c g) *
         (star (ν g a (b + c) d) * ν a g (b + c) d * star (ν a (b + c) g d) * ν a (b + c) d g) *
         (star (ν g b c d) * ν b g c d * star (ν b c g d) * ν b c d g)) *
        star ((star (ν g (a + b) c d) * ν (a + b) g c d * star (ν (a + b) c g d) * ν (a + b) c d g) *
          (star (ν g a b (c + d)) * ν a g b (c + d) * star (ν a b g (c + d)) * ν a b (c + d) g)) = 1 := by
      simp only [star_mul, star_star] at h1 ⊢
      have hden :
          (ν a b c d * star (ν a b c d)) *
          (ν (g + a) b c d * star (ν (g + a) b c d)) *
          (ν a (g + b) c d * star (ν a (g + b) c d)) *
          (ν a b (g + c) d * star (ν a b (g + c) d)) *
          (ν a b c (g + d) * star (ν a b c (g + d))) = 1 := by
        simp only [u, mul_one]
      calc _ = _ * 1 := (mul_one _).symm
        _ = _ * ((ν a b c d * star (ν a b c d)) *
            (ν (g + a) b c d * star (ν (g + a) b c d)) *
            (ν a (g + b) c d * star (ν a (g + b) c d)) *
            (ν a b (g + c) d * star (ν a b (g + c) d)) *
            (ν a b c (g + d) * star (ν a b c (g + d)))) := by rw [hden]
        _ = _ := by ring
        _ = 1 := h1
    exact unit_eq_of_mul_star_eq_one (by simp only [norm_mul, norm_star, hν.unit, mul_one]) hprod

/-- **Exact Cartan Coboundary Identity for `slant4`:**
`slant4 (coboundary4 ω) g = coboundary3 (slant ω g)` for every unit-modulus 3-cochain `ω`. -/
theorem slant4_coboundary4 {G : Type*} [AddCommGroup G] {ω : G → G → G → ℂ}
    (hω : ∀ a b c, ‖ω a b c‖ = 1) (g a b c : G) :
    slant4 (coboundary4 ω) g a b c = coboundary3 (slant ω g) a b c := by
  unfold slant4 coboundary4 coboundary3 slant
  simp only [star_mul, star_star]
  rw [add_comm a g, add_comm b g, add_comm c g]
  have u1 := unit_mul_star (hω a b c)
  have u2 := unit_mul_star (hω (g + a) b c)
  have u3 := unit_mul_star (hω a (g + b) c)
  have u4 := unit_mul_star (hω a b (g + c))
  calc _ = (ω g b c * star (ω b g c) * ω b c g *
        (star (ω g (a + b) c) * ω (a + b) g c * star (ω (a + b) c g)) *
        (ω g a (b + c) * star (ω a g (b + c)) * ω a (b + c) g) *
        (star (ω g a b) * ω a g b * star (ω a b g))) *
        (ω a b c * star (ω a b c)) *
        (ω (g + a) b c * star (ω (g + a) b c)) *
        (ω a (g + b) c * star (ω a (g + b) c)) *
        (ω a b (g + c) * star (ω a b (g + c))) := by ring
    _ = _ := by rw [u1, u2, u3, u4]; ring

/-- Every 4-coboundary maps to a 3-coboundary under `slant4`. -/
theorem slant4_is3Coboundary {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (h : Is4Coboundary ν) (g : G) : Is3Coboundary (slant4 ν g) := by
  rcases h with ⟨ω, hω, heq⟩
  refine ⟨slant ω g, fun a b => by unfold slant; simp only [norm_mul, norm_star, hω, mul_one],
    fun a b c => ?_⟩
  rw [← slant4_coboundary4 hω g a b c]
  unfold slant4; rw [heq g a b c, heq a g b c, heq a b g c, heq a b c g]

/-- Cohomologous 4-cocycles induce cohomologous slant 3-cocycles for every flux `g : G`. -/
theorem slant4_cohomologous {G : Type*} [AddCommGroup G] {ν₁ ν₂ : G → G → G → G → ℂ}
    (h : Is4Cohomologous ν₁ ν₂) (g : G) : Is3Cohomologous (slant4 ν₁ g) (slant4 ν₂ g) := by
  rcases h with ⟨ω, hω, heq⟩
  refine ⟨slant ω g, fun a b => by unfold slant; simp only [norm_mul, norm_star, hω, mul_one],
    fun a b c => ?_⟩
  rw [← slant4_coboundary4 hω g a b c]
  unfold slant4; rw [heq g a b c, heq a g b c, heq a b g c, heq a b c g, star_mul, star_mul]; ring

/-! ### 3. Iterated Double Slant Product & Alternating 4-Commutator Invariant `comm4` -/

/-- Iterated 4→3→2 slant product `doubleSlant4 ν g h = slant (slant4 ν g) h`. -/
def doubleSlant4 {G : Type*} [AddCommGroup G] (ν : G → G → G → G → ℂ) (g h a b : G) : ℂ :=
  slant (slant4 ν g) h a b

/-- Gauge-invariant alternating 4-commutator (3-loop braiding invariant)
`comm4 ν g h k l = commBichar (slant4 ν g) h k l`. -/
def comm4 {G : Type*} [AddCommGroup G] (ν : G → G → G → G → ℂ) (g h k l : G) : ℂ :=
  commBichar (slant4 ν g) h k l

theorem doubleSlant4_is2Cocycle {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g h : G) : Is2Cocycle (doubleSlant4 ν g h) :=
  slant_is2Cocycle (slant4_is3Cocycle hν g) h

theorem doubleSlant4_cohomologous {G : Type*} [AddCommGroup G] {ν₁ ν₂ : G → G → G → G → ℂ}
    (h : Is4Cohomologous ν₁ ν₂) (g k : G) :
    Is2Cohomologous (doubleSlant4 ν₁ g k) (doubleSlant4 ν₂ g k) :=
  slant_cohomologous_of_cohomologous (slant4_cohomologous h g) k

theorem doubleSlant4_swap {G : Type*} [AddCommGroup G] (ν : G → G → G → G → ℂ) (g h a b : G) :
    doubleSlant4 ν h g a b = star (doubleSlant4 ν g h a b) := by
  unfold doubleSlant4 slant slant4; simp only [star_mul, star_star]; ring

theorem comm4_eq_of_cohomologous {G : Type*} [AddCommGroup G] {ν₁ ν₂ : G → G → G → G → ℂ}
    (h : Is4Cohomologous ν₁ ν₂) (g h₁ k l : G) : comm4 ν₁ g h₁ k l = comm4 ν₂ g h₁ k l :=
  commBichar_eq_of_cohomologous (slant4_cohomologous h g) h₁ k l

theorem comm4_eq_one_of_is4Coboundary {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (h : Is4Coboundary ν) (g h₁ k l : G) : comm4 ν g h₁ k l = 1 :=
  commBichar_eq_one_of_is3Coboundary (slant4_is3Coboundary h g) h₁ k l

/-- Full antisymmetry of `comm4` under all three adjacent transpositions. -/
theorem comm4_swap₁₂ {G : Type*} [AddCommGroup G] (ν : G → G → G → G → ℂ) (g h k l : G) :
    comm4 ν h g k l = star (comm4 ν g h k l) := by
  unfold comm4 commBichar; change doubleSlant4 ν h g k l * star (doubleSlant4 ν h g l k) = _
  rw [doubleSlant4_swap ν g h k l, doubleSlant4_swap ν g h l k, star_mul, star_star, star_star, mul_comm]; rfl

theorem comm4_swap₂₃ {G : Type*} [AddCommGroup G] (ν : G → G → G → G → ℂ) (g h k l : G) :
    comm4 ν g k h l = star (comm4 ν g h k l) := by
  unfold comm4 commBichar slant slant4; simp only [star_mul, star_star]; ring

theorem comm4_swap₃₄ {G : Type*} [AddCommGroup G] (ν : G → G → G → G → ℂ) (g h k l : G) :
    comm4 ν g h l k = star (comm4 ν g h k l) :=
  commBichar_swap (slant4 ν g) h k l

/-- Full alternating property and 4-multilinearity of `comm4` for every normalized 4-cocycle `ν`. -/
theorem comm4_self₃₄ {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g h k : G) : comm4 ν g h k k = 1 :=
  commBichar_self (slant4_is3Cocycle hν g) h k

theorem comm4_self₂₃ {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g h l : G) : comm4 ν g h h l = 1 := by
  rw [comm4_swap₃₄, comm4_swap₂₃, star_star, comm4_self₃₄ hν]

theorem comm4_self₁₂ {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g k l : G) : comm4 ν g g k l = 1 := by
  rw [comm4_swap₂₃, comm4_swap₁₂, star_star, comm4_self₂₃ hν]

theorem comm4_add₄ {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g h k l₁ l₂ : G) :
    comm4 ν g h k (l₁ + l₂) = comm4 ν g h k l₁ * comm4 ν g h k l₂ :=
  commBichar_add_right (slant4_is3Cocycle hν g) h k l₁ l₂

theorem comm4_add₃ {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g h k₁ k₂ l : G) :
    comm4 ν g h (k₁ + k₂) l = comm4 ν g h k₁ l * comm4 ν g h k₂ l :=
  commBichar_add_left (slant4_is3Cocycle hν g) h k₁ k₂ l

theorem comm4_add₂ {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g h₁ h₂ k l : G) :
    comm4 ν g (h₁ + h₂) k l = comm4 ν g h₁ k l * comm4 ν g h₂ k l := by
  rw [comm4_swap₂₃, comm4_add₃ hν, star_mul, ← comm4_swap₂₃, ← comm4_swap₂₃, mul_comm]

theorem comm4_add₁ {G : Type*} [AddCommGroup G] {ν : G → G → G → G → ℂ}
    (hν : Is4Cocycle ν) (g₁ g₂ h k l : G) :
    comm4 ν (g₁ + g₂) h k l = comm4 ν g₁ h k l * comm4 ν g₂ h k l := by
  rw [comm4_swap₁₂, comm4_add₂ hν, star_mul, ← comm4_swap₁₂, ← comm4_swap₁₂, mul_comm]

/-! ### 4. Explicit Type-IV 4-Cocycle `omegaIV` on `ℤ₂⁴`, Slant to Type-III, and Nontriviality -/

/-- The elementary abelian 2-group `ℤ₂⁴ = Fin 4 → ZMod 2`. -/
abbrev G4 := Fin 4 → ZMod 2

private lemma z2Sign_zero' : z2Sign 0 = 1 := by simp [z2Sign]
private lemma z2Sign_one' : z2Sign 1 = -1 := by simp [z2Sign]
private lemma z2Sign_norm' (b : ZMod 2) : ‖z2Sign b‖ = 1 := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl <;> simp [z2Sign]
private lemma z2Sign_star' (b : ZMod 2) : star (z2Sign b) = z2Sign b := by
  rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) b with rfl | rfl <;> simp [z2Sign]
private lemma z2Sign_add' (a b : ZMod 2) : z2Sign (a + b) = z2Sign a * z2Sign b := by
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
    simp [z2Sign, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Canonical basis vectors `e₀, e₁, e₂, e₃` of `ℤ₂⁴`. -/
def e4 (i : Fin 4) : G4 := Pi.single i 1

/-- Explicit Type-IV 4-cocycle `omegaIV(a, b, c, d) = (-1)^{a₀ b₁ c₂ d₃}` on `ℤ₂⁴`. -/
def omegaIV (a b c d : G4) : ℂ := z2Sign (a 0 * b 1 * c 2 * d 3)

/-- `omegaIV` is a normalized `U(1)`-valued 4-cocycle on `ℤ₂⁴`. -/
theorem omegaIV_is4Cocycle : Is4Cocycle omegaIV where
  unit a b c d := z2Sign_norm' _
  norm₁ b c d := by simp [omegaIV, z2Sign_zero']
  norm₂ a c d := by simp [omegaIV, z2Sign_zero']
  norm₃ a b d := by simp [omegaIV, z2Sign_zero']
  norm₄ a b c := by simp [omegaIV, z2Sign_zero']
  cocycle g₁ g₂ g₃ g₄ g₅ := by
    simp only [omegaIV, ← z2Sign_add', Pi.add_apply]
    congr 1; ring

/-- Bundled Type-IV 4-cocycle in `Cocycle4 G4`. -/
def omegaIVCocycle : Cocycle4 G4 := ⟨omegaIV, omegaIV_is4Cocycle⟩

/-- Additive subgroup embedding `ℤ₂³ ↪ ℤ₂⁴` into coordinates `(1, 2, 3)`. -/
def embedG3 : G3 →+ G4 where
  toFun x := ![0, x.1, x.2.1, x.2.2]
  map_zero' := by ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> simp

/-- **Slant Product to Type-III:** Compactifying `omegaIV` on a background `e₀` flux restricts on
`ℤ₂³ ⊂ ℤ₂⁴` literally to the nontrivial Type-III 3-cocycle `omegaTypeIII` of
`𝒟^{ω_III}(ℤ₂³) ≃ 𝒟(D₈)`. -/
theorem slant4_omegaIV_e0_eq_omegaTypeIII (a b c : G3) :
    slant4 omegaIV (e4 0) (embedG3 a) (embedG3 b) (embedG3 c) = omegaTypeIII a b c := by
  have he0 : ∀ i : Fin 4, e4 0 i = if i = 0 then 1 else 0 := fun i => by
    fin_cases i <;> decide
  have h1 : omegaIV (e4 0) (embedG3 a) (embedG3 b) (embedG3 c) = omegaTypeIII a b c := by
    unfold omegaIV omegaTypeIII
    simp only [he0, ↓reduceIte, embedG3, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, one_mul]
    have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
    rcases hz2 a.1 with h1 | h1 <;> rcases hz2 b.2.1 with h2 | h2 <;> rcases hz2 c.2.2 with h3 | h3 <;>
      simp [z2Sign, h1, h2, h3]
  have h2 : omegaIV (embedG3 a) (e4 0) (embedG3 b) (embedG3 c) = 1 := by
    simp [omegaIV, embedG3, z2Sign_zero']
  have h3 : omegaIV (embedG3 a) (embedG3 b) (e4 0) (embedG3 c) = 1 := by
    simp [omegaIV, embedG3, z2Sign_zero']
  have h4 : omegaIV (embedG3 a) (embedG3 b) (embedG3 c) (e4 0) = 1 := by
    simp [omegaIV, embedG3, z2Sign_zero']
  unfold slant4; rw [h1, h2, h3, h4, star_one, mul_one, mul_one, mul_one]
  unfold omegaTypeIII; split_ifs <;> simp

/-- `slant4 omegaIV e0` is NOT a 3-coboundary on `ℤ₂⁴`. -/
theorem slant4_omegaIV_e0_not_is3Coboundary : ¬ Is3Coboundary (slant4 omegaIV (e4 0)) := by
  rintro ⟨η, hη, heq⟩
  apply omegaTypeIII_not_is3Coboundary
  refine ⟨fun x y => η (embedG3 x) (embedG3 y), fun x y => hη _ _, fun a b c => ?_⟩
  rw [← slant4_omegaIV_e0_eq_omegaTypeIII, heq]
  simp [coboundary3, map_add]

/-- Exact 4-commutator (3-loop braiding / Borromean-ring) witness `comm4 omegaIV e₀ e₁ e₂ e₃ = -1`. -/
theorem comm4_omegaIV_witness : comm4 omegaIV (e4 0) (e4 1) (e4 2) (e4 3) = -1 := by
  have he1 : e4 1 = embedG3 (1, 0, 0) := by ext i; fin_cases i <;> decide
  have he2 : e4 2 = embedG3 (0, 1, 0) := by ext i; fin_cases i <;> decide
  have he3 : e4 3 = embedG3 (0, 0, 1) := by ext i; fin_cases i <;> decide
  rw [he1, he2, he3]
  unfold comm4 commBichar slant
  simp only [slant4_omegaIV_e0_eq_omegaTypeIII]
  exact commBichar_omegaTypeIII_witness

/-- **Nontriviality in `H⁴(ℤ₂⁴, U(1))`:** `omegaIV` is NOT a 4-coboundary, establishing a
nontrivial 3+1D bosonic SPT / 4D Dijkgraaf–Witten phase whose dimensionally reduced 2+1D theory
is the non-Abelian `𝒟^{ω_III}(ℤ₂³) ≃ 𝒟(D₈)` topological order. -/
theorem omegaIV_not_is4Coboundary : ¬ Is4Coboundary omegaIV := fun h =>
  slant4_omegaIV_e0_not_is3Coboundary (slant4_is3Coboundary h (e4 0))

theorem nontrivial_H4U1_G4 : Nontrivial (H4U1 G4) :=
  ⟨⟨H4U1.mk omegaIVCocycle, 1, (H4U1.mk_eq_one_iff omegaIVCocycle).not.mpr omegaIV_not_is4Coboundary⟩⟩

/-! ### 5. Triviality of `H⁴(ℤ₂, U(1))` (Contrast with `ℤ₂⁴`) -/

/-- Every normalized `U(1)`-valued 4-cocycle on `ℤ₂` is a 4-coboundary (`H⁴(ℤ₂, U(1)) ≅ 1`). -/
theorem zmod2_is4Coboundary_of_is4Cocycle {ν : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℂ}
    (hν : Is4Cocycle ν) : Is4Coboundary ν := by
  let ζ : ℂ := ν 1 1 1 1
  let α : ℂ := Complex.exp (((Complex.arg ζ / 2 : ℝ) : ℂ) * Complex.I)
  have hα_norm : ‖α‖ = 1 := Complex.norm_exp_ofReal_mul_I (Complex.arg ζ / 2)
  have hα_sq : α * α = ζ := by
    rw [show α * α = Complex.exp (↑(Complex.arg ζ) * Complex.I) by
      unfold α; rw [← Complex.exp_add]; congr 1; push_cast; ring]
    have h := Complex.norm_mul_exp_arg_mul_I ζ
    rw [hν.unit 1 1 1 1, Complex.ofReal_one, one_mul] at h
    exact h
  let ω : ZMod 2 → ZMod 2 → ZMod 2 → ℂ := fun a b c => if a = 1 ∧ b = 1 ∧ c = 1 then α else 1
  have hω_norm : ∀ a b c, ‖ω a b c‖ = 1 := fun a b c => by
    unfold ω; split_ifs
    · exact hα_norm
    · simp
  refine ⟨ω, hω_norm, fun a b c d => ?_⟩
  have hz2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have hα1 : α * (starRingEnd ℂ) α = 1 := by simpa [Complex.star_def] using unit_mul_star hα_norm
  have hα2 : (starRingEnd ℂ) α * α = 1 := by simpa [Complex.star_def] using unit_star_mul hα_norm
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
    rcases hz2 c with rfl | rfl <;> rcases hz2 d with rfl | rfl
  all_goals
    try (simp [hν.norm₁, hν.norm₂, hν.norm₃, hν.norm₄, coboundary4, ω,
      show (1 : ZMod 2) + 1 = 0 by decide, hα1, hα2]; done)
  simp only [coboundary4, ω, show (1 : ZMod 2) + 1 = 0 by decide,
    show (0 : ZMod 2) ≠ 1 by decide, and_false, false_and, ↓reduceIte, and_self, star_one, mul_one]
  exact hα_sq.symm

/-- `H⁴(ℤ₂, U(1))` is trivial (a subsingleton): no nontrivial 4-cocycle exists on `ℤ₂`. -/
theorem subsingleton_H4U1_ZMod2 : Subsingleton (H4U1 (ZMod 2)) := by
  refine ⟨fun x y => ?_⟩
  refine QuotientGroup.induction_on x fun ν₁ => QuotientGroup.induction_on y fun ν₂ => ?_
  have h1 : H4U1.mk ν₁ = 1 := (H4U1.mk_eq_one_iff ν₁).mpr (zmod2_is4Coboundary_of_is4Cocycle ν₁.is4Cocycle)
  have h2 : H4U1.mk ν₂ = 1 := (H4U1.mk_eq_one_iff ν₂).mpr (zmod2_is4Coboundary_of_is4Cocycle ν₂.is4Cocycle)
  exact h1.trans h2.symm

theorem comm4_eq_one_of_ZMod2 {ν : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℂ}
    (hν : Is4Cocycle ν) (g h k l : ZMod 2) : comm4 ν g h k l = 1 :=
  comm4_eq_one_of_is4Coboundary (zmod2_is4Coboundary_of_is4Cocycle hν) g h k l

/-! ### 6. Master Summary Theorem for 4D Dijkgraaf–Witten Cohomology -/

theorem dijkgraaf_witten_4d_master :
    Is4Cocycle omegaIV ∧
    ¬ Is4Coboundary omegaIV ∧
    Nontrivial (H4U1 G4) ∧
    (∀ a b c : G3, slant4 omegaIV (e4 0) (embedG3 a) (embedG3 b) (embedG3 c) = omegaTypeIII a b c) ∧
    ¬ Is3Coboundary (slant4 omegaIV (e4 0)) ∧
    comm4 omegaIV (e4 0) (e4 1) (e4 2) (e4 3) = -1 ∧
    Subsingleton (H4U1 (ZMod 2)) :=
  ⟨omegaIV_is4Cocycle, omegaIV_not_is4Coboundary, nontrivial_H4U1_G4,
   slant4_omegaIV_e0_eq_omegaTypeIII, slant4_omegaIV_e0_not_is3Coboundary,
   comm4_omegaIV_witness, subsingleton_H4U1_ZMod2⟩

end EverythingIsALie.GeneralizedSymmetries.HigherTwoGroup4D
