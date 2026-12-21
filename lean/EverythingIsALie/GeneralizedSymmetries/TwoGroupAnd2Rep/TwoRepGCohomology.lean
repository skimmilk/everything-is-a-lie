/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.DijkgraafWittenCohomology

/-!
# Multiplicative `U(1)` 2-Cohomology `H²(H, U(1))` and Ostrik Simple Objects of `2Rep(G)`

Foundation for the general finite-group higher 2-representation theory `2Rep(G)`:
1. Normalized multiplicative `U(1)`-valued 2-cocycles `Is2CocycleMult`, 2-coboundaries, cohomology
   equivalence `Is2CohomologousMult`, and the exact bridge to `DijkgraafWitten.Is2Cocycle` /
   `Is2Cohomologous`.
2. Bundled 2-cocycles `Cocycle2Mult H`, gauge transforms, pullbacks, and the Abelian second
   cohomology group `H2U1 H`.
3. General cyclic triviality theorem (`is2CoboundaryMult_of_cyclic`): `H²(C_n, U(1)) = 1` for
   every finite cyclic group.
4. Ostrik pairs `OstrikPair G` = `(H, ψ)`, subgroup conjugation `conjSubgroup`, cocycle transport
   `conjCocycle`, equivalence relation `OstrikEquiv`, and the quotient `SimpleTwoRep G`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.TwoRepG

open EverythingIsALie.GeneralizedSymmetries.DijkgraafWitten

universe u

/-! ### 1. Unit-Norm Complex Helpers and Multiplicative `U(1)` 2-Cocycles -/

lemma unit_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  have h : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  simpa [Complex.star_def, h] using Complex.mul_conj z

lemma unit_star_mul {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]; exact unit_mul_star hz

lemma unit_eq_of_mul_star_eq_one {z w : ℂ} (hw : ‖w‖ = 1) (h : z * star w = 1) : z = w := by
  calc z = (z * star w) * w := by rw [mul_assoc, unit_star_mul hw, mul_one]
    _ = w := by rw [h, one_mul]

/-- Every unit-norm complex number admits a unit-norm `n`-th root for `n > 0`. -/
theorem exists_unit_pow_eq {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (hn : 0 < n) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ ^ n = z := by
  refine ⟨Complex.exp (↑(Complex.arg z / (n : ℝ)) * Complex.I),
    Complex.norm_exp_ofReal_mul_I _, ?_⟩
  rw [← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show (n : ℂ) * (↑(Complex.arg z / (n : ℝ)) * Complex.I) = ↑(Complex.arg z) * Complex.I by
    push_cast; field_simp [hn0]]
  simpa [hz] using Complex.norm_mul_exp_arg_mul_I z

/-- Normalized `U(1)`-valued 2-cocycle on a multiplicative group `H`. -/
structure Is2CocycleMult {H : Type*} [Group H] (ψ : H → H → ℂ) : Prop where
  unit : ∀ a b, ‖ψ a b‖ = 1
  norm_left : ∀ b, ψ 1 b = 1
  norm_right : ∀ a, ψ a 1 = 1
  cocycle : ∀ a b c, ψ a b * ψ (a * b) c = ψ a (b * c) * ψ b c

/-- Multiplicative `U(1)`-valued 2-coboundary `dε(a, b) = ε(a) ε(b) ε(a b)⁻¹`. -/
def coboundary2Mult {H : Type*} [Group H] (ε : H → ℂ) (a b : H) : ℂ :=
  ε a * ε b * star (ε (a * b))

/-- Cohomology equivalence and coboundary predicates for multiplicative 2-cocycles. -/
def Is2CohomologousMult {H : Type*} [Group H] (ψ₁ ψ₂ : H → H → ℂ) : Prop :=
  ∃ ε : H → ℂ, (∀ h, ‖ε h‖ = 1) ∧ ∀ a b, ψ₁ a b = ψ₂ a b * coboundary2Mult ε a b

def Is2CoboundaryMult {H : Type*} [Group H] (ψ : H → H → ℂ) : Prop :=
  Is2CohomologousMult ψ (fun _ _ => 1)

/-- Bridge between multiplicative `Is2CocycleMult` on `Multiplicative A` and additive
`DijkgraafWitten.Is2Cocycle` on `A`. -/
theorem is2CocycleMult_iff_dw {A : Type*} [AddGroup A] (β : A → A → ℂ) :
    Is2CocycleMult (H := Multiplicative A)
        (fun a b => β (Multiplicative.toAdd a) (Multiplicative.toAdd b)) ↔ Is2Cocycle β := by
  refine ⟨fun h => ⟨h.unit, h.norm_left, h.norm_right, fun g h' k => ?_⟩,
    fun h => ⟨h.unit, h.norm_left, h.norm_right, fun a b c => ?_⟩⟩
  · simpa [mul_comm] using
      (h.cocycle (Multiplicative.ofAdd g) (Multiplicative.ofAdd h') (Multiplicative.ofAdd k)).symm
  · simpa [mul_comm] using
      (h.cocycle (Multiplicative.toAdd a) (Multiplicative.toAdd b) (Multiplicative.toAdd c)).symm

theorem is2CohomologousMult_iff_dw {A : Type*} [AddGroup A] (β₁ β₂ : A → A → ℂ) :
    Is2CohomologousMult (H := Multiplicative A)
      (fun a b => β₁ (Multiplicative.toAdd a) (Multiplicative.toAdd b))
      (fun a b => β₂ (Multiplicative.toAdd a) (Multiplicative.toAdd b)) ↔ Is2Cohomologous β₁ β₂ :=
  ⟨fun ⟨ε, hε, h⟩ => ⟨fun a => ε (Multiplicative.ofAdd a), fun _ => hε _, fun _ _ => h _ _⟩,
   fun ⟨ε, hε, h⟩ => ⟨fun a => ε (Multiplicative.toAdd a), fun _ => hε _, fun _ _ => h _ _⟩⟩

theorem is2CohomologousMult_refl {H : Type*} [Group H] (ψ : H → H → ℂ) : Is2CohomologousMult ψ ψ :=
  ⟨fun _ => 1, fun _ => by simp, fun _ _ => by simp [coboundary2Mult]⟩

theorem is2CohomologousMult_symm {H : Type*} [Group H] {ψ₁ ψ₂ : H → H → ℂ}
    (h : Is2CohomologousMult ψ₁ ψ₂) : Is2CohomologousMult ψ₂ ψ₁ := by
  rcases h with ⟨ε, hε, heq⟩
  refine ⟨fun x => star (ε x), fun x => by rw [norm_star, hε], fun a b => ?_⟩
  rw [heq a b]; unfold coboundary2Mult; rw [star_star]
  have u1 := unit_mul_star (hε a); have u2 := unit_mul_star (hε b); have u3 := unit_mul_star (hε (a * b))
  calc ψ₂ a b = ψ₂ a b * (ε a * star (ε a)) * (ε b * star (ε b)) * (ε (a * b) * star (ε (a * b))) := by
        rw [u1, u2, u3]; ring
    _ = _ := by ring

theorem is2CohomologousMult_trans {H : Type*} [Group H] {ψ₁ ψ₂ ψ₃ : H → H → ℂ}
    (h₁₂ : Is2CohomologousMult ψ₁ ψ₂) (h₂₃ : Is2CohomologousMult ψ₂ ψ₃) :
    Is2CohomologousMult ψ₁ ψ₃ := by
  rcases h₁₂ with ⟨ε₁, hε₁, heq₁⟩; rcases h₂₃ with ⟨ε₂, hε₂, heq₂⟩
  refine ⟨fun x => ε₁ x * ε₂ x, fun x => by rw [norm_mul, hε₁, hε₂, mul_one], fun a b => ?_⟩
  rw [heq₁ a b, heq₂ a b]; unfold coboundary2Mult; rw [star_mul]; ring

/-- Commutator pairing `ψ(a, b) / ψ(b, a)` on commuting pairs is cohomology-invariant. -/
theorem comm_ratio_eq_of_cohomologous {H : Type*} [Group H] {ψ₁ ψ₂ : H → H → ℂ}
    (h : Is2CohomologousMult ψ₁ ψ₂) {a b : H} (hab : a * b = b * a) :
    ψ₁ a b * star (ψ₁ b a) = ψ₂ a b * star (ψ₂ b a) := by
  rcases h with ⟨ε, hε, heq⟩
  rw [heq a b, heq b a]; unfold coboundary2Mult; rw [← hab]; simp only [star_mul, star_star]
  have u1 := unit_mul_star (hε a); have u2 := unit_mul_star (hε b); have u3 := unit_mul_star (hε (a * b))
  calc _ = (ψ₂ a b * star (ψ₂ b a)) * (ε a * star (ε a)) * (ε b * star (ε b)) *
        (ε (a * b) * star (ε (a * b))) := by ring
    _ = _ := by rw [u1, u2, u3]; ring

/-! ### 2. Bundled 2-Cocycles `Cocycle2Mult H`, `H2U1 H`, and Cyclic Triviality -/

/-- Bundled normalized `U(1)`-valued 2-cocycle on a group `H`. -/
@[ext] structure Cocycle2Mult (H : Type*) [Group H] where
  val : H → H → ℂ
  isCocycle : Is2CocycleMult val

namespace Cocycle2Mult

variable {H : Type*} [Group H]

instance : One (Cocycle2Mult H) where
  one := ⟨fun _ _ => 1, ⟨fun _ _ => by simp, fun _ => rfl, fun _ => rfl, fun _ _ _ => by ring⟩⟩

instance : Mul (Cocycle2Mult H) where
  mul ψ₁ ψ₂ := ⟨fun a b => ψ₁.val a b * ψ₂.val a b,
    ⟨fun a b => by rw [norm_mul, ψ₁.isCocycle.unit, ψ₂.isCocycle.unit, mul_one],
     fun b => by simp [ψ₁.isCocycle.norm_left, ψ₂.isCocycle.norm_left],
     fun a => by simp [ψ₁.isCocycle.norm_right, ψ₂.isCocycle.norm_right],
     fun a b c => by
       have c1 := ψ₁.isCocycle.cocycle a b c; have c2 := ψ₂.isCocycle.cocycle a b c
       calc _ = (ψ₁.val a b * ψ₁.val (a * b) c) * (ψ₂.val a b * ψ₂.val (a * b) c) := by ring
         _ = (ψ₁.val a (b * c) * ψ₁.val b c) * (ψ₂.val a (b * c) * ψ₂.val b c) := by rw [c1, c2]
         _ = _ := by ring⟩⟩

instance : Inv (Cocycle2Mult H) where
  inv ψ := ⟨fun a b => star (ψ.val a b),
    ⟨fun a b => by rw [norm_star, ψ.isCocycle.unit],
     fun b => by simp [ψ.isCocycle.norm_left],
     fun a => by simp [ψ.isCocycle.norm_right],
     fun a b c => by
       have hc := congrArg star (ψ.isCocycle.cocycle a b c)
       simp only [star_mul] at hc; linear_combination hc⟩⟩

def gauge (ψ : Cocycle2Mult H) (ε : H → ℂ) (hε : ∀ x, ‖ε x‖ = 1) (h1 : ε 1 = 1) : Cocycle2Mult H where
  val a b := ψ.val a b * star (coboundary2Mult ε a b)
  isCocycle :=
    { unit := fun a b => by unfold coboundary2Mult; simp only [norm_mul, norm_star, ψ.isCocycle.unit, hε, mul_one]
      norm_left := fun b => by
        unfold coboundary2Mult; simp only [one_mul, ψ.isCocycle.norm_left, h1, star_mul, star_star]
        exact unit_mul_star (hε b)
      norm_right := fun a => by
        unfold coboundary2Mult; simp only [mul_one, ψ.isCocycle.norm_right, h1, star_mul, star_star]
        rw [one_mul]; exact unit_mul_star (hε a)
      cocycle := fun a b c => by
        unfold coboundary2Mult; simp only [star_mul, star_star]
        have hc := ψ.isCocycle.cocycle a b c
        have u1 := unit_mul_star (hε (a * b)); have u2 := unit_mul_star (hε (b * c))
        have hass : ε (a * b * c) = ε (a * (b * c)) := by rw [mul_assoc]
        calc _ = (ψ.val a b * ψ.val (a * b) c) * (ε (a * b) * star (ε (a * b))) *
              (star (ε a) * star (ε b) * star (ε c) * ε (a * b * c)) := by ring
          _ = (ψ.val a (b * c) * ψ.val b c) * (ε (b * c) * star (ε (b * c))) *
              (star (ε a) * star (ε b) * star (ε c) * ε (a * (b * c))) := by rw [hc, u1, u2, hass]
          _ = _ := by ring }

def pullback {K : Type*} [Group K] (f : K →* H) (ψ : Cocycle2Mult H) : Cocycle2Mult K where
  val a b := ψ.val (f a) (f b)
  isCocycle :=
    { unit := fun _ _ => ψ.isCocycle.unit _ _
      norm_left := fun _ => by rw [map_one]; exact ψ.isCocycle.norm_left _
      norm_right := fun _ => by rw [map_one]; exact ψ.isCocycle.norm_right _
      cocycle := fun _ _ _ => by rw [map_mul, map_mul]; exact ψ.isCocycle.cocycle _ _ _ }

end Cocycle2Mult

def cocycle2Setoid (H : Type*) [Group H] : Setoid (Cocycle2Mult H) where
  r ψ₁ ψ₂ := Is2CohomologousMult ψ₁.val ψ₂.val
  iseqv := ⟨fun ψ => is2CohomologousMult_refl ψ.val,
            fun h => is2CohomologousMult_symm h,
            fun h₁ h₂ => is2CohomologousMult_trans h₁ h₂⟩

/-- Second group cohomology `H²(H, U(1))` as an Abelian group. -/
abbrev H2U1 (H : Type*) [Group H] := Quotient (cocycle2Setoid H)

instance {H : Type*} [Group H] : CommGroup (H2U1 H) where
  one := Quotient.mk (cocycle2Setoid H) 1
  mul := Quotient.map₂ (· * ·) fun a₁ a₂ ⟨ε₁, hε₁, ha⟩ b₁ b₂ ⟨ε₂, hε₂, hb⟩ =>
    ⟨fun x => ε₁ x * ε₂ x, fun x => by rw [norm_mul, hε₁, hε₂, mul_one], fun x y => by
      change a₁.val x y * b₁.val x y = (a₂.val x y * b₂.val x y) * coboundary2Mult (fun z => ε₁ z * ε₂ z) x y
      rw [ha x y, hb x y]; unfold coboundary2Mult; rw [star_mul]; ring⟩
  inv := Quotient.map (·⁻¹) fun a₁ a₂ ⟨ε, hε, ha⟩ =>
    ⟨fun x => star (ε x), fun x => by rw [norm_star, hε], fun x y => by
      change star (a₁.val x y) = star (a₂.val x y) * coboundary2Mult (fun z => star (ε z)) x y
      rw [ha x y]; unfold coboundary2Mult; simp only [star_mul, star_star]; ring⟩
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    Quotient.sound (by
      change Is2CohomologousMult ((x * y) * z).val (x * (y * z)).val
      rw [show ((x * y) * z).val = (x * (y * z)).val by funext _ _; exact mul_assoc _ _ _]
      exact is2CohomologousMult_refl _)
  one_mul a := Quotient.inductionOn a fun x =>
    Quotient.sound (by
      change Is2CohomologousMult ((1 : Cocycle2Mult H) * x).val x.val
      rw [show ((1 : Cocycle2Mult H) * x).val = x.val by funext _ _; exact one_mul _]
      exact is2CohomologousMult_refl _)
  mul_one a := Quotient.inductionOn a fun x =>
    Quotient.sound (by
      change Is2CohomologousMult (x * (1 : Cocycle2Mult H)).val x.val
      rw [show (x * (1 : Cocycle2Mult H)).val = x.val by funext _ _; exact mul_one _]
      exact is2CohomologousMult_refl _)
  mul_comm a b := Quotient.inductionOn₂ a b fun x y =>
    Quotient.sound (by
      change Is2CohomologousMult (x * y).val (y * x).val
      rw [show (x * y).val = (y * x).val by funext _ _; exact mul_comm _ _]
      exact is2CohomologousMult_refl _)
  inv_mul_cancel a := Quotient.inductionOn a fun x =>
    Quotient.sound (by
      change Is2CohomologousMult (x⁻¹ * x).val (1 : Cocycle2Mult H).val
      rw [show (x⁻¹ * x).val = (1 : Cocycle2Mult H).val by funext u v; exact unit_star_mul (x.isCocycle.unit u v)]
      exact is2CohomologousMult_refl _)

/-- **Cyclic Triviality Theorem:** Every finite cyclic group satisfies `H²(C_n, U(1)) = 1`. -/
theorem is2CoboundaryMult_of_cyclic {H : Type*} [Group H] [Fintype H]
    (g : H) (hg : ∀ x : H, ∃ k : Fin (Fintype.card H), x = g ^ k.val)
    {ψ : H → H → ℂ} (hψ : Is2CocycleMult ψ) : Is2CoboundaryMult ψ := by
  let n := Fintype.card H
  have hn : 0 < n := Fintype.card_pos
  have hsurj : Function.Surjective (fun k : Fin n => g ^ k.val) := fun x =>
    let ⟨k, hk⟩ := hg x; ⟨k, hk.symm⟩
  let e : Fin n ≃ H := Equiv.ofBijective (fun k : Fin n => g ^ k.val)
    ⟨(Finite.injective_iff_surjective_of_equiv (Fintype.equivFin H).symm).mpr hsurj, hsurj⟩
  let lam : ℂ := ∏ i ∈ Finset.range n, ψ g (g ^ i)
  have hlam : ‖lam‖ = 1 := by
    change ‖∏ i ∈ Finset.range n, ψ g (g ^ i)‖ = 1
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => hψ.unit g (g ^ i)
  rcases exists_unit_pow_eq hlam hn with ⟨ζ, hζ, hζn⟩
  let f : ℕ → ℂ := fun m => ζ ^ m * star (∏ i ∈ Finset.range m, ψ g (g ^ i))
  have hf_unit : ∀ m, ‖f m‖ = 1 := fun m => by
    simp only [f, norm_mul, norm_pow, hζ, one_pow, one_mul, norm_star, norm_prod]
    exact Finset.prod_eq_one fun i _ => hψ.unit g (g ^ i)
  have hf_step : ∀ m, f (m + 1) = f m * ζ * star (ψ g (g ^ m)) := fun m => by
    simp only [f, pow_succ, Finset.prod_range_succ, star_mul]; ring
  have hf_n : f n = 1 := by simp only [f, hζn]; exact unit_mul_star hlam
  let ε : H → ℂ := fun x => f (e.symm x).val
  have hε_unit : ∀ x, ‖ε x‖ = 1 := fun x => hf_unit _
  have hε_one : ε 1 = 1 := by
    have hs : e.symm 1 = ⟨0, hn⟩ := e.symm_apply_eq.mpr (by change (1 : H) = g ^ (0 : ℕ); simp)
    simp [ε, hs, f]
  have hε_step : ∀ x : H, ε (g * x) = ε x * ζ * star (ψ g x) := fun x => by
    let k := e.symm x; have hx : x = g ^ k.val := (e.apply_symm_apply x).symm
    have hgx : g * x = g ^ (k.val + 1) := by rw [hx, pow_succ']
    by_cases hlt : k.val + 1 < n
    · have hs : e.symm (g * x) = ⟨k.val + 1, hlt⟩ := e.symm_apply_eq.mpr hgx
      change f (e.symm (g * x)).val = f k.val * ζ * star (ψ g x)
      rw [hs, hf_step, ← hx]
    · have hkn : k.val + 1 = n := by omega
      have hgx1 : g * x = 1 := by rw [hgx, hkn]; exact pow_card_eq_one
      rw [hgx1, hε_one, ← hf_n, ← hkn, hf_step, ← hx]
  have hε_g : ε g = ζ := by
    have := hε_step 1; rw [mul_one, hε_one, one_mul, hψ.norm_right, star_one, mul_one] at this; exact this
  let φ : Cocycle2Mult H := Cocycle2Mult.gauge ⟨ψ, hψ⟩ ε hε_unit hε_one
  have hφ_g : ∀ y : H, φ.val g y = 1 := fun y => by
    change ψ g y * star (ε g * ε y * star (ε (g * y))) = 1
    rw [hε_g, hε_step y]; simp only [star_mul, star_star]
    have u1 := unit_mul_star hζ; have u2 := unit_mul_star (hε_unit y); have u3 := unit_mul_star (hψ.unit g y)
    calc _ = (ψ g y * star (ψ g y)) * (ζ * star ζ) * (ε y * star (ε y)) := by ring
      _ = 1 := by rw [u1, u2, u3]; ring
  have hφ_pow : ∀ (m : ℕ) (y : H), φ.val (g ^ m) y = 1 := fun m => by
    induction m with
    | zero => intro y; simpa using φ.isCocycle.norm_left y
    | succ m ih =>
      intro y; have hc := φ.isCocycle.cocycle g (g ^ m) y
      rw [hφ_g (g ^ m), one_mul, hφ_g (g ^ m * y), one_mul, ih y] at hc
      rw [pow_succ']; exact hc
  refine ⟨ε, hε_unit, fun a b => ?_⟩
  rcases hg a with ⟨k, rfl⟩
  change ψ (g ^ k.val) b = 1 * coboundary2Mult ε (g ^ k.val) b; rw [one_mul]
  exact unit_eq_of_mul_star_eq_one
    (by unfold coboundary2Mult; simp only [norm_mul, norm_star, hε_unit, mul_one]) (hφ_pow k.val b)

/-! ### 3. Ostrik Pairs `(H, ψ)`, Conjugation Equivalence, and `SimpleTwoRep G` -/

/-- Subgroup conjugation `g H g⁻¹`. -/
def conjSubgroup {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

theorem mem_conjSubgroup_iff {G : Type*} [Group G] (g : G) (H : Subgroup G) (x : G) :
    x ∈ conjSubgroup g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨h, hh, rfl⟩; change g⁻¹ * (g * h * g⁻¹) * g ∈ H; simpa [mul_assoc] using hh
  · intro hx; exact ⟨g⁻¹ * x * g, hx, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩

/-- Subgroup–cocycle pair `(H, ψ)` classifying a simple object of `2Rep(G)`. -/
structure OstrikPair (G : Type u) [Group G] where
  H : Subgroup G
  ψ : Cocycle2Mult H

/-- Transport of a 2-cocycle `ψ` on `H` to the conjugated subgroup `g H g⁻¹`. -/
def conjCocycle {G : Type*} [Group G] (g : G) (H : Subgroup G) (ψ : Cocycle2Mult H) :
    Cocycle2Mult (conjSubgroup g H) where
  val a b := ψ.val ⟨g⁻¹ * a.1 * g, (mem_conjSubgroup_iff g H a.1).mp a.2⟩
                   ⟨g⁻¹ * b.1 * g, (mem_conjSubgroup_iff g H b.1).mp b.2⟩
  isCocycle :=
    { unit := fun _ _ => ψ.isCocycle.unit _ _
      norm_left := fun _ => by
        rw [show (⟨g⁻¹ * (1 : conjSubgroup g H).1 * g, _⟩ : H) = 1 from Subtype.ext (by simp)]
        exact ψ.isCocycle.norm_left _
      norm_right := fun _ => by
        rw [show (⟨g⁻¹ * (1 : conjSubgroup g H).1 * g, _⟩ : H) = 1 from Subtype.ext (by simp)]
        exact ψ.isCocycle.norm_right _
      cocycle := fun a b c => by
        have hm : ∀ u v : conjSubgroup g H,
            (⟨g⁻¹ * (u * v).1 * g, (mem_conjSubgroup_iff g H (u * v).1).mp (u * v).2⟩ : H) =
            ⟨g⁻¹ * u.1 * g, (mem_conjSubgroup_iff g H u.1).mp u.2⟩ *
            ⟨g⁻¹ * v.1 * g, (mem_conjSubgroup_iff g H v.1).mp v.2⟩ := fun u v =>
          Subtype.ext (by change g⁻¹ * (u.1 * v.1) * g = (g⁻¹ * u.1 * g) * (g⁻¹ * v.1 * g); group)
        rw [hm a b, hm b c]; exact ψ.isCocycle.cocycle _ _ _ }

lemma mem_of_conjSubgroup_eq {G : Type*} [Group G] {g : G} {H₁ H₂ : Subgroup G}
    (hH : conjSubgroup g H₁ = H₂) {x : G} (hx : x ∈ H₂) : g⁻¹ * x * g ∈ H₁ :=
  (mem_conjSubgroup_iff g H₁ x).mp (by rwa [hH])

lemma conj_mem_of_conjSubgroup_eq {G : Type*} [Group G] {g : G} {H₁ H₂ : Subgroup G}
    (hH : conjSubgroup g H₁ = H₂) {x : G} (hx : x ∈ H₁) : g * x * g⁻¹ ∈ H₂ := by
  rw [← hH, mem_conjSubgroup_iff]; simpa [mul_assoc] using hx

/-- Equivalence of Ostrik pairs `(H₁, ψ₁) ~ (H₂, ψ₂)` up to `G`-conjugation and 2-coboundaries. -/
def OstrikEquiv {G : Type u} [Group G] (p₁ p₂ : OstrikPair G) : Prop :=
  ∃ (g : G) (hH : conjSubgroup g p₁.H = p₂.H),
    Is2CohomologousMult
      (fun a b : p₂.H =>
        p₁.ψ.val ⟨g⁻¹ * a.1 * g, mem_of_conjSubgroup_eq hH a.2⟩
                 ⟨g⁻¹ * b.1 * g, mem_of_conjSubgroup_eq hH b.2⟩)
      p₂.ψ.val

theorem ostrikEquiv_equivalence (G : Type u) [Group G] : Equivalence (OstrikEquiv (G := G)) where
  refl p := by
    have hH : conjSubgroup (1 : G) p.H = p.H := by ext x; simp [mem_conjSubgroup_iff]
    refine ⟨1, hH, fun _ => 1, fun _ => by simp, fun a b => ?_⟩
    have ha : (⟨(1 : G)⁻¹ * a.1 * 1, mem_of_conjSubgroup_eq hH a.2⟩ : p.H) = a := Subtype.ext (by simp)
    have hb : (⟨(1 : G)⁻¹ * b.1 * 1, mem_of_conjSubgroup_eq hH b.2⟩ : p.H) = b := Subtype.ext (by simp)
    dsimp only; rw [ha, hb]; simp [coboundary2Mult]
  symm := by
    rintro p₁ p₂ ⟨g, hH, ε, hε, heq⟩
    have hH' : conjSubgroup g⁻¹ p₂.H = p₁.H := by
      ext x; rw [mem_conjSubgroup_iff, inv_inv, ← hH, mem_conjSubgroup_iff]; simp [mul_assoc]
    refine ⟨g⁻¹, hH', fun x => star (ε ⟨g * x.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH x.2⟩),
      fun x => by rw [norm_star, hε], fun a b => ?_⟩
    let a' : p₂.H := ⟨g * a.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH a.2⟩
    let b' : p₂.H := ⟨g * b.1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH b.2⟩
    have hab' : (⟨g * (a * b).1 * g⁻¹, conj_mem_of_conjSubgroup_eq hH (a * b).2⟩ : p₂.H) = a' * b' :=
      Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group)
    have ha1 : (⟨g⁻¹ * a'.1 * g, mem_of_conjSubgroup_eq hH a'.2⟩ : p₁.H) = a :=
      Subtype.ext (by change g⁻¹ * (g * a.1 * g⁻¹) * g = a.1; group)
    have hb1 : (⟨g⁻¹ * b'.1 * g, mem_of_conjSubgroup_eq hH b'.2⟩ : p₁.H) = b :=
      Subtype.ext (by change g⁻¹ * (g * b.1 * g⁻¹) * g = b.1; group)
    have h0 := heq a' b'; dsimp only at h0; rw [ha1, hb1] at h0
    change p₂.ψ.val ⟨(g⁻¹)⁻¹ * a.1 * g⁻¹, _⟩ ⟨(g⁻¹)⁻¹ * b.1 * g⁻¹, _⟩ =
      p₁.ψ.val a b * (star (ε a') * star (ε b') * star (star (ε ⟨g * (a * b).1 * g⁻¹, _⟩)))
    rw [show (⟨(g⁻¹)⁻¹ * a.1 * g⁻¹, mem_of_conjSubgroup_eq hH' a.2⟩ : p₂.H) = a' from Subtype.ext (by simp [a']),
      show (⟨(g⁻¹)⁻¹ * b.1 * g⁻¹, mem_of_conjSubgroup_eq hH' b.2⟩ : p₂.H) = b' from Subtype.ext (by simp [b']),
      hab', star_star, h0]; unfold coboundary2Mult
    have u1 := unit_mul_star (hε a'); have u2 := unit_mul_star (hε b'); have u3 := unit_mul_star (hε (a' * b'))
    calc p₂.ψ.val a' b' = p₂.ψ.val a' b' * (ε a' * star (ε a')) * (ε b' * star (ε b')) * (ε (a' * b') * star (ε (a' * b'))) := by
          rw [u1, u2, u3]; ring
      _ = _ := by ring
  trans := by
    rintro p₁ p₂ p₃ ⟨g₁, hH₁, ε₁, hε₁, heq₁⟩ ⟨g₂, hH₂, ε₂, hε₂, heq₂⟩
    have hH : conjSubgroup (g₂ * g₁) p₁.H = p₃.H := by
      ext x; rw [mem_conjSubgroup_iff, ← hH₂, mem_conjSubgroup_iff, ← hH₁, mem_conjSubgroup_iff]; simp [mul_assoc]
    refine ⟨g₂ * g₁, hH, fun x => ε₁ ⟨g₂⁻¹ * x.1 * g₂, mem_of_conjSubgroup_eq hH₂ x.2⟩ * ε₂ x,
      fun x => by rw [norm_mul, hε₁, hε₂, mul_one], fun a b => ?_⟩
    let a₂ : p₂.H := ⟨g₂⁻¹ * a.1 * g₂, mem_of_conjSubgroup_eq hH₂ a.2⟩
    let b₂ : p₂.H := ⟨g₂⁻¹ * b.1 * g₂, mem_of_conjSubgroup_eq hH₂ b.2⟩
    have hab₂ : (⟨g₂⁻¹ * (a * b).1 * g₂, mem_of_conjSubgroup_eq hH₂ (a * b).2⟩ : p₂.H) = a₂ * b₂ :=
      Subtype.ext (by change g₂⁻¹ * (a.1 * b.1) * g₂ = (g₂⁻¹ * a.1 * g₂) * (g₂⁻¹ * b.1 * g₂); group)
    have ha₁ : (⟨(g₂ * g₁)⁻¹ * a.1 * (g₂ * g₁), mem_of_conjSubgroup_eq hH a.2⟩ : p₁.H) =
        ⟨g₁⁻¹ * a₂.1 * g₁, mem_of_conjSubgroup_eq hH₁ a₂.2⟩ :=
      Subtype.ext (by change (g₂ * g₁)⁻¹ * a.1 * (g₂ * g₁) = g₁⁻¹ * (g₂⁻¹ * a.1 * g₂) * g₁; group)
    have hb₁ : (⟨(g₂ * g₁)⁻¹ * b.1 * (g₂ * g₁), mem_of_conjSubgroup_eq hH b.2⟩ : p₁.H) =
        ⟨g₁⁻¹ * b₂.1 * g₁, mem_of_conjSubgroup_eq hH₁ b₂.2⟩ :=
      Subtype.ext (by change (g₂ * g₁)⁻¹ * b.1 * (g₂ * g₁) = g₁⁻¹ * (g₂⁻¹ * b.1 * g₂) * g₁; group)
    have h1 := heq₁ a₂ b₂; have h2 := heq₂ a b; dsimp only at h1 h2 ⊢
    rw [ha₁, hb₁, h1, h2]; unfold coboundary2Mult; dsimp only; rw [hab₂, star_mul]; ring

instance ostrikSetoid (G : Type u) [Group G] : Setoid (OstrikPair G) where
  r := OstrikEquiv
  iseqv := ostrikEquiv_equivalence G

/-- Isomorphism classes of simple objects of `2Rep(G)`. -/
abbrev SimpleTwoRep (G : Type u) [Group G] := Quotient (ostrikSetoid G)

theorem ostrikEquiv_of_same_subgroup {G : Type u} [Group G] {H : Subgroup G}
    {ψ₁ ψ₂ : Cocycle2Mult H} (h : Is2CohomologousMult ψ₁.val ψ₂.val) :
    OstrikEquiv ⟨H, ψ₁⟩ ⟨H, ψ₂⟩ := by
  have hH : conjSubgroup (1 : G) H = H := by ext x; simp [mem_conjSubgroup_iff]
  rcases h with ⟨ε, hε, heq⟩
  refine ⟨1, hH, ε, hε, fun a b => ?_⟩
  have ha : (⟨(1 : G)⁻¹ * a.1 * 1, mem_of_conjSubgroup_eq hH a.2⟩ : H) = a := Subtype.ext (by simp)
  have hb : (⟨(1 : G)⁻¹ * b.1 * 1, mem_of_conjSubgroup_eq hH b.2⟩ : H) = b := Subtype.ext (by simp)
  dsimp only; rw [ha, hb]; exact heq a b

end EverythingIsALie.GeneralizedSymmetries.TwoRepG
