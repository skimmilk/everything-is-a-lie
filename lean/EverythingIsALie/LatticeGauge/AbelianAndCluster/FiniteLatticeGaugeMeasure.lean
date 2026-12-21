/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Finite-Volume Lattice Gauge Measure: 2D `ℤ₂` Wegner Lattice Gauge Theory

Constructs a **genuine finite-volume Boltzmann
path-integral measure** over all link configurations on arbitrary finite open-boundary 2D
lattices `Lx × Ly` — with **no closed-form shortcut definitions** for the partition function,
Wilson loop expectation, or area-law decay.

## Scope

This module formalizes **2D Abelian `ℤ₂` lattice gauge theory (Wegner 1971)** on finite
open-boundary rectangular grids `Lx × Ly` (`Lx, Ly : ℕ`). It proves:
1. Exact local `ℤ₂` gauge invariance of every plaquette variable, the Boltzmann action, and
   every rectangular `R × T` Wilson loop (via a discrete 2D Stokes theorem).
2. An explicit axial-gauge bijection `toPlaqCoords` from the `2^(Lx*(Ly+1) + (Lx+1)*Ly)` link
   configurations to `(plaquettes) × (bottom horizontal links) × (vertical links)`.
3. Exact path-integral evaluation of the finite-volume partition function
   `partitionFn Lx Ly β = 2^(Lx*(Ly+1) + (Lx+1)*Ly) * (cosh β)^(Lx*Ly)` (`wegner2d_partitionFn_exact`).
4. Exact derivation of the Wilson area law `wilsonExpectation β rect = (tanh β)^(R*T)` directly
   from the finite-volume Boltzmann sum (`wegner2d_wilson_area_law_derived`).
5. Positive string tension `σ(β) = -log (tanh β) > 0` for all `β > 0`, exponential area-law
   decay `exp (-σ(β) * R * T)`, exact volume independence, and the thermodynamic limit
   `Lx, Ly → ∞` (`wegner2d_string_tension_and_thermodynamic_limit`).

**Scope boundary:** This is not a proof of the 4D non-Abelian continuum Yang–Mills mass gap. In 2D
with open boundary conditions, the `ℤ₂` plaquette variables decouple completely under the
axial-gauge change of variables; 4D non-Abelian `SU(N)` lattice gauge theory has Bianchi
constraints and a non-trivial continuum limit.
-/

namespace EverythingIsALie.LatticeGauge

open scoped BigOperators

/-! ### 1. `ℤ₂` Spin Variables and Single-Plaquette Hyperbolic Identities -/

/-- Multiplicative spin `±1 ∈ ℝ` associated to an additive gauge variable `a ∈ ZMod 2`. -/
def z2Spin (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma z2_add_self (a : ZMod 2) : a + a = 0 := by rcases z2_cases a with rfl | rfl <;> decide
lemma z2_univ_eq : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
lemma z2Spin_zero : z2Spin 0 = 1 := rfl
lemma z2Spin_one : z2Spin 1 = -1 := by simp [z2Spin]
lemma z2_add_cancel_mid (a b c : ZMod 2) : (a + b) + (b + c) = a + c := by
  calc (a + b) + (b + c) = (b + b) + (a + c) := by ring
    _ = a + c := by simp [z2_add_self]
lemma z2_plaq_cancel (a b c d : ZMod 2) : (a + b + c + d) + a + d + b = c := by
  calc (a + b + c + d) + a + d + b = (a + a) + (b + b) + (d + d) + c := by ring
    _ = c := by simp [z2_add_self]
lemma z2_plaq_cancel' (a b c d : ZMod 2) : a + b + (c + a + d + b) + d = c := by
  calc a + b + (c + a + d + b) + d = (a + a) + (b + b) + (d + d) + c := by ring
    _ = c := by simp [z2_add_self]
lemma z2Spin_add (a b : ZMod 2) : z2Spin (a + b) = z2Spin a * z2Spin b := by
  rcases z2_cases a with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [z2Spin_zero, z2Spin_one, z2_add_self]

lemma z2Spin_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    z2Spin (∑ i ∈ s, f i) = ∏ i ∈ s, z2Spin (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z2Spin_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, z2Spin_add, ih]

lemma exp_mul_z2Spin (β : ℝ) (a : ZMod 2) :
    Real.exp (β * z2Spin a) = Real.cosh β + Real.sinh β * z2Spin a := by
  rcases z2_cases a with rfl | rfl
  · simp [z2Spin_zero, Real.cosh_eq, Real.sinh_eq]; ring
  · simp [z2Spin_one, Real.cosh_eq, Real.sinh_eq]; ring

lemma sum_exp_mul_z2Spin (β : ℝ) :
    ∑ a : ZMod 2, Real.exp (β * z2Spin a) = 2 * Real.cosh β := by
  rw [z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp [z2Spin_zero, z2Spin_one, Real.cosh_eq]; ring

lemma sum_z2Spin_mul_exp (β : ℝ) :
    ∑ a : ZMod 2, z2Spin a * Real.exp (β * z2Spin a) = 2 * Real.sinh β := by
  rw [z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp [z2Spin_zero, z2Spin_one, Real.sinh_eq]; ring

/-- Telescoping sum in `ZMod 2`: interior consecutive terms cancel pairwise (`a + a = 0`). -/
lemma z2_sum_telescope : ∀ (n : ℕ) (f : Fin (n + 1) → ZMod 2),
    ∑ k : Fin n, (f k.castSucc + f k.succ) = f 0 + f (Fin.last n)
  | 0, f => by simp [z2_add_self]
  | n + 1, f => by
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.succ_castSucc]
      rw [z2_sum_telescope n (fun k => f k.castSucc)]
      exact z2_add_cancel_mid (f 0) (f (Fin.last n).castSucc) (f (Fin.last (n + 1)))

/-! ### 2. Finite 2D Open-Boundary Lattice, Gauge Group Action & Plaquette Variables -/

abbrev LatticeVertex (Lx Ly : ℕ) := Fin (Lx + 1) × Fin (Ly + 1)
abbrev HLink (Lx Ly : ℕ) := Fin Lx × Fin (Ly + 1)
abbrev VLink (Lx Ly : ℕ) := Fin (Lx + 1) × Fin Ly
abbrev Plaq (Lx Ly : ℕ) := Fin Lx × Fin Ly

/-- A `ℤ₂` gauge link configuration on the finite `Lx × Ly` open-boundary lattice. -/
@[ext]
structure Z2LinkConfig (Lx Ly : ℕ) where
  h : HLink Lx Ly → ZMod 2
  v : VLink Lx Ly → ZMod 2

def Z2LinkConfig.toProdEquiv (Lx Ly : ℕ) :
    Z2LinkConfig Lx Ly ≃ (HLink Lx Ly → ZMod 2) × (VLink Lx Ly → ZMod 2) where
  toFun U := (U.h, U.v)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeZ2LinkConfig (Lx Ly : ℕ) :
    Fintype (Z2LinkConfig Lx Ly) :=
  Fintype.ofEquiv _ (Z2LinkConfig.toProdEquiv Lx Ly).symm

/-- Exact configuration space cardinality `|Ω| = 2^|E| = 2^(Lx*(Ly+1) + (Lx+1)*Ly)`. -/
theorem card_Z2LinkConfig (Lx Ly : ℕ) :
    Fintype.card (Z2LinkConfig Lx Ly) = 2 ^ (Lx * (Ly + 1) + (Lx + 1) * Ly) := by
  rw [Fintype.card_congr (Z2LinkConfig.toProdEquiv Lx Ly)]
  simp [Fintype.card_prod, ZMod.card, pow_add]

abbrev Z2GaugeTransform (Lx Ly : ℕ) := LatticeVertex Lx Ly → ZMod 2

/-- Local gauge transformation acting on link variables. -/
def z2GaugeAct {Lx Ly : ℕ} (g : Z2GaugeTransform Lx Ly)
    (U : Z2LinkConfig Lx Ly) : Z2LinkConfig Lx Ly where
  h e := g (e.1.castSucc, e.2) + U.h e + g (e.1.succ, e.2)
  v e := g (e.1, e.2.castSucc) + U.v e + g (e.1, e.2.succ)

theorem z2GaugeAct_zero {Lx Ly : ℕ} (U : Z2LinkConfig Lx Ly) : z2GaugeAct 0 U = U := by
  ext e <;> simp [z2GaugeAct]

theorem z2GaugeAct_add {Lx Ly : ℕ} (g₁ g₂ : Z2GaugeTransform Lx Ly)
    (U : Z2LinkConfig Lx Ly) :
    z2GaugeAct (g₁ + g₂) U = z2GaugeAct g₁ (z2GaugeAct g₂ U) := by
  ext e <;> (simp only [z2GaugeAct, Pi.add_apply]; ring)

/-- Plaquette holonomy (circulation around the 4 boundary links of plaquette `p`) in `ZMod 2`. -/
def plaqVar {Lx Ly : ℕ} (U : Z2LinkConfig Lx Ly) (p : Plaq Lx Ly) : ZMod 2 :=
  U.h (p.1, p.2.castSucc) + U.v (p.1.succ, p.2) +
  U.h (p.1, p.2.succ) + U.v (p.1.castSucc, p.2)

/-- Exact local gauge invariance of every elementary plaquette variable. -/
theorem plaqVar_gauge_invariant {Lx Ly : ℕ}
    (g : Z2GaugeTransform Lx Ly) (U : Z2LinkConfig Lx Ly) (p : Plaq Lx Ly) :
    plaqVar (z2GaugeAct g U) p = plaqVar U p := by
  calc
    plaqVar (z2GaugeAct g U) p
        = (g (p.1.castSucc, p.2.castSucc) + g (p.1.castSucc, p.2.castSucc)) +
          (g (p.1.succ, p.2.castSucc) + g (p.1.succ, p.2.castSucc)) +
          (g (p.1.succ, p.2.succ) + g (p.1.succ, p.2.succ)) +
          (g (p.1.castSucc, p.2.succ) + g (p.1.castSucc, p.2.succ)) +
          plaqVar U p := by simp only [plaqVar, z2GaugeAct]; ring
    _ = plaqVar U p := by simp [z2_add_self]

/-! ### 3. Finite-Volume Boltzmann Measure, Partition Function & Wilson Loops -/

/-- Total plaquette action `S(U) = ∑_p σ(U_p)` summed over all `Lx * Ly` plaquettes. -/
noncomputable def plaquetteAction {Lx Ly : ℕ} (U : Z2LinkConfig Lx Ly) : ℝ :=
  ∑ p : Plaq Lx Ly, z2Spin (plaqVar U p)

/-- Unnormalized Boltzmann weight `exp (β * ∑_p σ(U_p))` of link configuration `U`. -/
noncomputable def boltzmannWeight {Lx Ly : ℕ} (β : ℝ) (U : Z2LinkConfig Lx Ly) : ℝ :=
  Real.exp (β * plaquetteAction U)

/-- Finite-volume partition function `Z_{Lx, Ly}(β) = ∑_U exp (β * S(U))` over all `2^|E|`
link configurations (defined directly as the finite-volume path-integral sum). -/
noncomputable def partitionFn (Lx Ly : ℕ) (β : ℝ) : ℝ :=
  ∑ U : Z2LinkConfig Lx Ly, boltzmannWeight β U

/-- Finite-volume Boltzmann expectation `⟨O⟩_{Lx, Ly, β} = (∑_U O(U) e^{β S(U)}) / Z_{Lx, Ly}(β)`. -/
noncomputable def latticeExpectation (Lx Ly : ℕ) (β : ℝ)
    (O : Z2LinkConfig Lx Ly → ℝ) : ℝ :=
  (∑ U : Z2LinkConfig Lx Ly, O U * boltzmannWeight β U) / partitionFn Lx Ly β

theorem plaquetteAction_gauge_invariant {Lx Ly : ℕ}
    (g : Z2GaugeTransform Lx Ly) (U : Z2LinkConfig Lx Ly) :
    plaquetteAction (z2GaugeAct g U) = plaquetteAction U := by
  simp only [plaquetteAction, plaqVar_gauge_invariant]
theorem boltzmannWeight_gauge_invariant {Lx Ly : ℕ} (β : ℝ)
    (g : Z2GaugeTransform Lx Ly) (U : Z2LinkConfig Lx Ly) :
    boltzmannWeight β (z2GaugeAct g U) = boltzmannWeight β U := by
  simp only [boltzmannWeight, plaquetteAction_gauge_invariant]
theorem boltzmannWeight_pos {Lx Ly : ℕ} (β : ℝ) (U : Z2LinkConfig Lx Ly) :
    0 < boltzmannWeight β U := Real.exp_pos _
theorem boltzmannWeight_eq_prod {Lx Ly : ℕ} (β : ℝ) (U : Z2LinkConfig Lx Ly) :
    boltzmannWeight β U = ∏ p : Plaq Lx Ly, Real.exp (β * z2Spin (plaqVar U p)) := by
  rw [boltzmannWeight, plaquetteAction, Finset.mul_sum, Real.exp_sum]

/-- A rectangular `R × T` Wilson loop region `[x0, x0 + R] × [y0, y0 + T]` inside `Lx × Ly`. -/
structure LatticeRect (Lx Ly : ℕ) where
  x0 : ℕ
  y0 : ℕ
  R : ℕ
  T : ℕ
  hx : x0 + R ≤ Lx
  hy : y0 + T ≤ Ly

/-- Rectangular Wilson loop holonomy in `ZMod 2`: sum of link variables along all 4 sides. -/
def rectWilsonLoop {Lx Ly : ℕ} (U : Z2LinkConfig Lx Ly) (rect : LatticeRect Lx Ly) : ZMod 2 :=
  have hx := rect.hx; have hy := rect.hy
  (∑ i : Fin rect.R, U.h (⟨rect.x0 + i.1, by omega⟩, ⟨rect.y0, by omega⟩)) +
  (∑ j : Fin rect.T, U.v (⟨rect.x0 + rect.R, by omega⟩, ⟨rect.y0 + j.1, by omega⟩)) +
  (∑ i : Fin rect.R, U.h (⟨rect.x0 + i.1, by omega⟩, ⟨rect.y0 + rect.T, by omega⟩)) +
  (∑ j : Fin rect.T, U.v (⟨rect.x0, by omega⟩, ⟨rect.y0 + j.1, by omega⟩))

/-- Embedding of `Fin R × Fin T` onto the interior plaquettes of `rect`. -/
def rectPlaqEmbed {Lx Ly : ℕ} (rect : LatticeRect Lx Ly) :
    Fin rect.R × Fin rect.T → Plaq Lx Ly :=
  have hx := rect.hx; have hy := rect.hy
  fun ij => (⟨rect.x0 + ij.1.1, by omega⟩, ⟨rect.y0 + ij.2.1, by omega⟩)

lemma rectPlaqEmbed_injective {Lx Ly : ℕ} (rect : LatticeRect Lx Ly) :
    Function.Injective (rectPlaqEmbed rect) := by
  rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ h
  simp only [rectPlaqEmbed, Prod.mk.injEq, Fin.mk.injEq] at h
  ext <;> simp <;> omega

/-- Finite set of all `R * T` plaquettes enclosed by `rect`. -/
def rectPlaqs {Lx Ly : ℕ} (rect : LatticeRect Lx Ly) : Finset (Plaq Lx Ly) :=
  Finset.univ.image (rectPlaqEmbed rect)

theorem card_rectPlaqs {Lx Ly : ℕ} (rect : LatticeRect Lx Ly) :
    (rectPlaqs rect).card = rect.R * rect.T := by
  rw [rectPlaqs, Finset.card_image_of_injective _ (rectPlaqEmbed_injective rect)]
  simp [Fintype.card_prod]

/-- Discrete 2D Stokes theorem on the finite lattice: the boundary Wilson loop equals the
sum of all enclosed plaquette variables in `ZMod 2`. -/
theorem rectWilsonLoop_eq_sum_plaqVar {Lx Ly : ℕ}
    (U : Z2LinkConfig Lx Ly) (rect : LatticeRect Lx Ly) :
    rectWilsonLoop U rect = ∑ p ∈ rectPlaqs rect, plaqVar U p := by
  rcases rect with ⟨x0, y0, R, T, hx, hy⟩
  rw [rectPlaqs, Finset.sum_image (fun a _ b _ h => rectPlaqEmbed_injective ⟨x0, y0, R, T, hx, hy⟩ h),
    Fintype.sum_prod_type]
  have hsplit : ∀ i : Fin R,
      (∑ j : Fin T, plaqVar U (rectPlaqEmbed ⟨x0, y0, R, T, hx, hy⟩ (i, j))) =
      (∑ j : Fin T,
        (U.h (⟨x0 + i.1, by omega⟩, ⟨y0 + j.1, by omega⟩) +
         U.h (⟨x0 + i.1, by omega⟩, ⟨y0 + j.1 + 1, by omega⟩))) +
      (∑ j : Fin T,
        (U.v (⟨x0 + i.1, by omega⟩, ⟨y0 + j.1, by omega⟩) +
         U.v (⟨x0 + i.1 + 1, by omega⟩, ⟨y0 + j.1, by omega⟩))) := by
    intro i; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [plaqVar, rectPlaqEmbed, Fin.castSucc_mk, Fin.succ_mk]; ring
  simp_rw [hsplit]; rw [Finset.sum_add_distrib]
  have hHoriz :
      (∑ i : Fin R, ∑ j : Fin T,
        (U.h (⟨x0 + i.1, by omega⟩, ⟨y0 + j.1, by omega⟩) +
         U.h (⟨x0 + i.1, by omega⟩, ⟨y0 + j.1 + 1, by omega⟩))) =
      (∑ i : Fin R, U.h (⟨x0 + i.1, by omega⟩, ⟨y0, by omega⟩)) +
      (∑ i : Fin R, U.h (⟨x0 + i.1, by omega⟩, ⟨y0 + T, by omega⟩)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    let f : Fin (T + 1) → ZMod 2 := fun k => U.h (⟨x0 + i.1, by omega⟩, ⟨y0 + k.1, by omega⟩)
    simpa [f, Nat.add_assoc] using z2_sum_telescope T f
  have hVert :
      (∑ i : Fin R, ∑ j : Fin T,
        (U.v (⟨x0 + i.1, by omega⟩, ⟨y0 + j.1, by omega⟩) +
         U.v (⟨x0 + i.1 + 1, by omega⟩, ⟨y0 + j.1, by omega⟩))) =
      (∑ j : Fin T, U.v (⟨x0, by omega⟩, ⟨y0 + j.1, by omega⟩)) +
      (∑ j : Fin T, U.v (⟨x0 + R, by omega⟩, ⟨y0 + j.1, by omega⟩)) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    let f : Fin (R + 1) → ZMod 2 := fun k => U.v (⟨x0 + k.1, by omega⟩, ⟨y0 + j.1, by omega⟩)
    simpa [f, Nat.add_assoc] using z2_sum_telescope R f
  rw [hHoriz, hVert, rectWilsonLoop]; ring

/-- Multiplicative form of discrete Stokes: Wilson loop spin = product of enclosed plaquette spins. -/
theorem rectWilsonLoop_eq_prod_plaquettes {Lx Ly : ℕ}
    (U : Z2LinkConfig Lx Ly) (rect : LatticeRect Lx Ly) :
    z2Spin (rectWilsonLoop U rect) = ∏ p ∈ rectPlaqs rect, z2Spin (plaqVar U p) := by
  rw [rectWilsonLoop_eq_sum_plaqVar, z2Spin_sum]

/-- Exact local gauge invariance of every rectangular Wilson loop. -/
theorem rectWilsonLoop_gauge_invariant {Lx Ly : ℕ}
    (g : Z2GaugeTransform Lx Ly) (U : Z2LinkConfig Lx Ly) (rect : LatticeRect Lx Ly) :
    rectWilsonLoop (z2GaugeAct g U) rect = rectWilsonLoop U rect := by
  rw [rectWilsonLoop_eq_sum_plaqVar, rectWilsonLoop_eq_sum_plaqVar]
  exact Finset.sum_congr rfl fun p _ => plaqVar_gauge_invariant g U p

/-- Exact finite-volume Wilson loop expectation value `⟨W(R × T)⟩_{Lx, Ly, β}` defined directly
from the Boltzmann path-integral sum over all `2^|E|` link configurations. -/
noncomputable def wilsonExpectation {Lx Ly : ℕ} (β : ℝ) (rect : LatticeRect Lx Ly) : ℝ :=
  latticeExpectation Lx Ly β (fun U => z2Spin (rectWilsonLoop U rect))

/-! ### 4. Exact Axial-Gauge Plaquette Bijection (All Finite `Lx, Ly : ℕ`) -/

/-- Recursively reconstruct horizontal links upward from `y = 0` given plaquette variables `P`,
bottom horizontal links `b`, and all vertical links `v`. -/
def reconstructH {Lx Ly : ℕ}
    (P : Plaq Lx Ly → ZMod 2) (b : Fin Lx → ZMod 2) (v : VLink Lx Ly → ZMod 2)
    (x : Fin Lx) : (y : ℕ) → y ≤ Ly → ZMod 2
  | 0, _ => b x
  | y + 1, hy =>
      P (x, ⟨y, hy⟩) + reconstructH P b v x y (Nat.le_of_succ_le hy) +
      v (x.castSucc, ⟨y, hy⟩) + v (x.succ, ⟨y, hy⟩)

lemma reconstructH_eq_h {Lx Ly : ℕ} (U : Z2LinkConfig Lx Ly) (x : Fin Lx) :
    ∀ (y : ℕ) (hy : y ≤ Ly),
      reconstructH (plaqVar U) (fun x' => U.h (x', 0)) U.v x y hy =
        U.h (x, ⟨y, Nat.lt_succ_of_le hy⟩)
  | 0, _ => rfl
  | y + 1, hy => by
      simp only [reconstructH]
      rw [reconstructH_eq_h U x y (Nat.le_of_succ_le hy)]
      exact z2_plaq_cancel _ _ _ _

/-- Exact change-of-variables bijection between link configurations and
`(plaquette variables, bottom horizontal links, vertical links)`. Every plaquette configuration
has the exact same gauge-orbit multiplicity `2^(Lx + (Lx + 1) * Ly)`. -/
def toPlaqCoords (Lx Ly : ℕ) :
    Z2LinkConfig Lx Ly ≃
      (Plaq Lx Ly → ZMod 2) × (Fin Lx → ZMod 2) × (VLink Lx Ly → ZMod 2) where
  toFun U := (plaqVar U, fun x => U.h (x, 0), U.v)
  invFun q :=
    { h := fun e => reconstructH q.1 q.2.1 q.2.2 e.1 e.2.1 (Nat.lt_succ_iff.mp e.2.2)
      v := q.2.2 }
  left_inv U := by
    ext e
    · exact reconstructH_eq_h U e.1 e.2.1 (Nat.lt_succ_iff.mp e.2.2)
    · rfl
  right_inv q := by
    rcases q with ⟨P, b, v⟩
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    funext ⟨x, ⟨y, hy⟩⟩
    change reconstructH P b v x y (Nat.le_of_succ_le hy) + v (x.succ, ⟨y, hy⟩) +
        reconstructH P b v x (y + 1) hy + v (x.castSucc, ⟨y, hy⟩) = P (x, ⟨y, hy⟩)
    simp only [reconstructH]
    exact z2_plaq_cancel' _ _ _ _

/-- Any gauge-invariant sum over all `2^|E|` link configurations that depends only on plaquette
variables factorizes with exact multiplicity `2^(Lx + (Lx + 1) * Ly)`. -/
theorem sum_over_configs_eq_mul_sum_plaqs (Lx Ly : ℕ)
    (F : (Plaq Lx Ly → ZMod 2) → ℝ) :
    ∑ U : Z2LinkConfig Lx Ly, F (plaqVar U) =
      (2 : ℝ) ^ (Lx + (Lx + 1) * Ly) * ∑ P : Plaq Lx Ly → ZMod 2, F P := by
  have hEq : ∑ U : Z2LinkConfig Lx Ly, F (plaqVar U) =
      ∑ q : (Plaq Lx Ly → ZMod 2) × (Fin Lx → ZMod 2) × (VLink Lx Ly → ZMod 2), F q.1 :=
    Fintype.sum_equiv (toPlaqCoords Lx Ly) _ _ (fun _ => rfl)
  rw [hEq, Fintype.sum_prod_type]
  have hCard : (Fintype.card ((Fin Lx → ZMod 2) × (VLink Lx Ly → ZMod 2)) : ℝ) =
      (2 : ℝ) ^ (Lx + (Lx + 1) * Ly) := by
    simp [Fintype.card_prod, ZMod.card, pow_add]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCard, ← Finset.mul_sum]

/-! ### 5. Exact Partition Function, Derived Area Law & Thermodynamic Limit -/

lemma two_pow_edge_factor (Lx Ly : ℕ) :
    (2 : ℝ) ^ (Lx + (Lx + 1) * Ly) * (2 : ℝ) ^ (Lx * Ly) =
      (2 : ℝ) ^ (Lx * (Ly + 1) + (Lx + 1) * Ly) := by
  rw [← pow_add]; congr 1; ring

/-- Master plaquette-space Boltzmann evaluation: summing `(∏_{p ∈ S} σ_p) ∏_p exp(β σ_p)` over
all `2^(Lx * Ly)` independent plaquette configurations yields
`2^(Lx * Ly) * (sinh β)^|S| * (cosh β)^(Lx * Ly - |S|)`. -/
theorem sum_plaq_prod_boltzmann (Lx Ly : ℕ) (β : ℝ) (S : Finset (Plaq Lx Ly)) :
    ∑ P : Plaq Lx Ly → ZMod 2,
      (∏ p ∈ S, z2Spin (P p)) * ∏ p : Plaq Lx Ly, Real.exp (β * z2Spin (P p)) =
    (2 : ℝ) ^ (Lx * Ly) * (Real.sinh β) ^ S.card * (Real.cosh β) ^ (Lx * Ly - S.card) := by
  have hRew : ∀ P : Plaq Lx Ly → ZMod 2,
      (∏ p ∈ S, z2Spin (P p)) * ∏ p : Plaq Lx Ly, Real.exp (β * z2Spin (P p)) =
      ∏ p : Plaq Lx Ly, (if p ∈ S then z2Spin (P p) else 1) * Real.exp (β * z2Spin (P p)) := by
    intro P; rw [Finset.prod_mul_distrib]; congr 1
    rw [← Finset.prod_filter]; congr 1; ext p; simp
  simp_rw [hRew]
  rw [← Fintype.prod_sum (fun (p : Plaq Lx Ly) (a : ZMod 2) =>
    (if p ∈ S then z2Spin a else 1) * Real.exp (β * z2Spin a))]
  have hFactor : ∀ p : Plaq Lx Ly,
      (∑ a : ZMod 2, (if p ∈ S then z2Spin a else 1) * Real.exp (β * z2Spin a)) =
        if p ∈ S then 2 * Real.sinh β else 2 * Real.cosh β := by
    intro p; by_cases hp : p ∈ S
    · simp only [hp, ↓reduceIte, sum_z2Spin_mul_exp]
    · simp only [hp, ↓reduceIte, one_mul, sum_exp_mul_z2Spin]
  simp_rw [hFactor]
  have hSplit : (∏ p : Plaq Lx Ly, if p ∈ S then 2 * Real.sinh β else 2 * Real.cosh β) =
      (∏ p ∈ S, (2 * Real.sinh β)) * ∏ p ∈ Sᶜ, (2 * Real.cosh β) := by
    rw [← Finset.prod_mul_prod_compl S (fun p => if p ∈ S then 2 * Real.sinh β else 2 * Real.cosh β)]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun p hp => by simp [hp])
      (Finset.prod_congr rfl fun p hp => by simp [Finset.mem_compl.mp hp])
  rw [hSplit, Finset.prod_const, Finset.prod_const]
  have hCardPlaq : Fintype.card (Plaq Lx Ly) = Lx * Ly := by simp [Fintype.card_prod]
  have hCompl : Sᶜ.card = Lx * Ly - S.card := by rw [Finset.card_compl, hCardPlaq]
  have hLe : S.card ≤ Lx * Ly := by simpa [hCardPlaq] using S.card_le_univ
  rw [hCompl, mul_pow, mul_pow]
  calc
    (2 : ℝ) ^ S.card * Real.sinh β ^ S.card *
        ((2 : ℝ) ^ (Lx * Ly - S.card) * Real.cosh β ^ (Lx * Ly - S.card))
        = ((2 : ℝ) ^ S.card * (2 : ℝ) ^ (Lx * Ly - S.card)) *
          Real.sinh β ^ S.card * Real.cosh β ^ (Lx * Ly - S.card) := by ring
    _ = (2 : ℝ) ^ (Lx * Ly) * Real.sinh β ^ S.card * Real.cosh β ^ (Lx * Ly - S.card) := by
          rw [← pow_add, Nat.add_sub_of_le hLe]

/-- **Theorem 1 (Exact Finite-Volume Partition Function):**
For all `Lx, Ly : ℕ` and all `β : ℝ`, the Boltzmann sum over all `2^(Lx*(Ly+1) + (Lx+1)*Ly)`
link configurations evaluates to `2^(Lx*(Ly+1) + (Lx+1)*Ly) * (cosh β)^(Lx * Ly)`. -/
theorem wegner2d_partitionFn_exact (Lx Ly : ℕ) (β : ℝ) :
    partitionFn Lx Ly β =
      (2 : ℝ) ^ (Lx * (Ly + 1) + (Lx + 1) * Ly) * (Real.cosh β) ^ (Lx * Ly) := by
  have hBoltz : partitionFn Lx Ly β =
      ∑ U : Z2LinkConfig Lx Ly, ∏ p : Plaq Lx Ly, Real.exp (β * z2Spin (plaqVar U p)) :=
    Finset.sum_congr rfl fun U _ => boltzmannWeight_eq_prod β U
  rw [hBoltz, sum_over_configs_eq_mul_sum_plaqs Lx Ly
    (fun P => ∏ p : Plaq Lx Ly, Real.exp (β * z2Spin (P p)))]
  have hEmpty := sum_plaq_prod_boltzmann Lx Ly β ∅
  simp only [Finset.prod_empty, one_mul, Finset.card_empty, pow_zero, mul_one, Nat.sub_zero] at hEmpty
  rw [hEmpty, ← mul_assoc, two_pow_edge_factor]

theorem wegner2d_partitionFn_pos (Lx Ly : ℕ) (β : ℝ) : 0 < partitionFn Lx Ly β := by
  rw [wegner2d_partitionFn_exact]
  exact mul_pos (by positivity) (pow_pos (Real.cosh_pos β) _)

/-- The finite-volume Boltzmann measure is normalized (`⟨1⟩ = 1`). -/
theorem latticeExpectation_one (Lx Ly : ℕ) (β : ℝ) :
    latticeExpectation Lx Ly β (fun _ => 1) = 1 := by
  unfold latticeExpectation partitionFn
  simp only [one_mul]
  exact div_self (ne_of_gt (wegner2d_partitionFn_pos Lx Ly β))

/-- **Theorem 2 (Derived Exact Wilson Area Law):**
For all finite lattices `Lx × Ly`, all rectangular `R × T` loops fitting inside `Lx × Ly`, and
all `β : ℝ`, the finite-volume Boltzmann path-integral expectation equals `(tanh β)^(R * T)`. -/
theorem wegner2d_wilson_area_law_derived {Lx Ly : ℕ} (β : ℝ) (rect : LatticeRect Lx Ly) :
    wilsonExpectation β rect = (Real.tanh β) ^ (rect.R * rect.T) := by
  unfold wilsonExpectation latticeExpectation
  have hNumRew :
      (∑ U : Z2LinkConfig Lx Ly, z2Spin (rectWilsonLoop U rect) * boltzmannWeight β U) =
        ∑ U : Z2LinkConfig Lx Ly,
          (∏ p ∈ rectPlaqs rect, z2Spin (plaqVar U p)) *
          ∏ p : Plaq Lx Ly, Real.exp (β * z2Spin (plaqVar U p)) :=
    Finset.sum_congr rfl fun U _ => by rw [rectWilsonLoop_eq_prod_plaquettes, boltzmannWeight_eq_prod]
  rw [hNumRew, sum_over_configs_eq_mul_sum_plaqs Lx Ly
    (fun P => (∏ p ∈ rectPlaqs rect, z2Spin (P p)) * ∏ p : Plaq Lx Ly, Real.exp (β * z2Spin (P p))),
    sum_plaq_prod_boltzmann Lx Ly β (rectPlaqs rect), wegner2d_partitionFn_exact, card_rectPlaqs]
  have hLe : rect.R * rect.T ≤ Lx * Ly :=
    Nat.mul_le_mul (by have := rect.hx; omega) (by have := rect.hy; omega)
  have hCoshSplit : Real.cosh β ^ (Lx * Ly) =
      Real.cosh β ^ (rect.R * rect.T) * Real.cosh β ^ (Lx * Ly - rect.R * rect.T) := by
    rw [← pow_add, Nat.add_sub_of_le hLe]
  have hTwoNe : (2 : ℝ) ^ (Lx * (Ly + 1) + (Lx + 1) * Ly) ≠ 0 := by positivity
  have hCoshRemNe : Real.cosh β ^ (Lx * Ly - rect.R * rect.T) ≠ 0 :=
    ne_of_gt (pow_pos (Real.cosh_pos β) _)
  have hCoshAreaNe : Real.cosh β ^ (rect.R * rect.T) ≠ 0 :=
    ne_of_gt (pow_pos (Real.cosh_pos β) _)
  rw [hCoshSplit, Real.tanh_eq_sinh_div_cosh, div_pow,
    show (2 : ℝ) ^ (Lx + (Lx + 1) * Ly) *
        ((2 : ℝ) ^ (Lx * Ly) * Real.sinh β ^ (rect.R * rect.T) *
          Real.cosh β ^ (Lx * Ly - rect.R * rect.T)) =
      (2 : ℝ) ^ (Lx * (Ly + 1) + (Lx + 1) * Ly) * Real.sinh β ^ (rect.R * rect.T) *
        Real.cosh β ^ (Lx * Ly - rect.R * rect.T) by rw [← two_pow_edge_factor Lx Ly]; ring]
  field_simp [hTwoNe, hCoshRemNe, hCoshAreaNe]

/-- Exact 2D `ℤ₂` Wegner string tension `σ(β) = -log (tanh β)` for `β > 0`. -/
noncomputable def wegner2dStringTension (β : ℝ) : ℝ := -Real.log (Real.tanh β)

lemma tanh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq]
  exact div_pos (by linarith [Real.exp_lt_exp.mpr (by linarith : -β < β)])
    (by linarith [Real.exp_pos β, Real.exp_pos (-β)])

lemma tanh_lt_one (β : ℝ) : Real.tanh β < 1 := by
  rw [Real.tanh_eq, div_lt_one (by linarith [Real.exp_pos β, Real.exp_pos (-β)])]
  linarith [Real.exp_pos (-β)]

theorem wegner2dStringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < wegner2dStringTension β := by
  unfold wegner2dStringTension
  linarith [Real.log_neg (tanh_pos_of_pos hβ) (tanh_lt_one β)]

/-- **Theorem 3 (String Tension, Exponential Area Law & Exact Thermodynamic Limit):**
For every `β > 0`:
1. The string tension `σ(β) = -log (tanh β)` is strictly positive;
2. Every rectangular `R × T` Wilson loop satisfies `⟨W(R × T)⟩ = exp (-σ(β) * R * T)`;
3. The expectation is completely independent of the finite lattice size `(Lx, Ly)` and
   converges in the thermodynamic limit `L → ∞` to `exp (-σ(β) * R * T)`. -/
theorem wegner2d_string_tension_and_thermodynamic_limit
    {β : ℝ} (hβ : 0 < β) (x0 y0 R T : ℕ) :
    0 < wegner2dStringTension β ∧
    (∀ (Lx Ly : ℕ) (rect : LatticeRect Lx Ly),
      rect.R = R → rect.T = T →
      wilsonExpectation β rect = Real.exp (-wegner2dStringTension β * (R * T : ℝ))) ∧
    (∀ (Lx₁ Ly₁ Lx₂ Ly₂ : ℕ) (r₁ : LatticeRect Lx₁ Ly₁) (r₂ : LatticeRect Lx₂ Ly₂),
      r₁.R = R → r₁.T = T → r₂.R = R → r₂.T = T →
      wilsonExpectation β r₁ = wilsonExpectation β r₂) ∧
    Filter.Tendsto
      (fun L : ℕ =>
        wilsonExpectation (Lx := x0 + R + L) (Ly := y0 + T + L) β
          ⟨x0, y0, R, T, by omega, by omega⟩)
      Filter.atTop
      (nhds (Real.exp (-wegner2dStringTension β * (R * T : ℝ)))) := by
  have hExpForm : (Real.tanh β) ^ (R * T) = Real.exp (-wegner2dStringTension β * (R * T : ℝ)) := by
    calc (Real.tanh β) ^ (R * T)
        = Real.exp (Real.log ((Real.tanh β) ^ (R * T))) :=
          (Real.exp_log (pow_pos (tanh_pos_of_pos hβ) _)).symm
      _ = Real.exp ((R * T : ℕ) * Real.log (Real.tanh β)) := by rw [Real.log_pow]
      _ = Real.exp (-wegner2dStringTension β * (R * T : ℝ)) := by
          unfold wegner2dStringTension; push_cast; ring_nf
  refine ⟨wegner2dStringTension_pos hβ, ?_, ?_, ?_⟩
  · intro Lx Ly rect hR hT; rw [wegner2d_wilson_area_law_derived, hR, hT, hExpForm]
  · intro Lx₁ Ly₁ Lx₂ Ly₂ r₁ r₂ hR₁ hT₁ hR₂ hT₂
    rw [wegner2d_wilson_area_law_derived, wegner2d_wilson_area_law_derived, hR₁, hT₁, hR₂, hT₂]
  · have hConst : (fun L : ℕ =>
        wilsonExpectation (Lx := x0 + R + L) (Ly := y0 + T + L) β
          ⟨x0, y0, R, T, by omega, by omega⟩) =
        fun _ => Real.exp (-wegner2dStringTension β * (R * T : ℝ)) := by
      funext L; rw [wegner2d_wilson_area_law_derived, hExpForm]
    rw [hConst]; exact tendsto_const_nhds

/-! ### 6. Concrete Non-Vacuity & Small-Lattice Verification -/

/-- Sanity check on a single `1 × 1` plaquette lattice (`4` links, `16` configurations):
`Z_{1,1}(β) = 16 cosh β` and `⟨W(1 × 1)⟩ = tanh β`. -/
theorem wegner2d_unit_plaquette_sanity (β : ℝ) :
    Fintype.card (Z2LinkConfig 1 1) = 16 ∧
    partitionFn 1 1 β = 16 * Real.cosh β ∧
    wilsonExpectation β (⟨0, 0, 1, 1, le_rfl, le_rfl⟩ : LatticeRect 1 1) = Real.tanh β := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_Z2LinkConfig]; norm_num
  · rw [wegner2d_partitionFn_exact]; norm_num
  · rw [wegner2d_wilson_area_law_derived]; norm_num

/-- Infinite-temperature (`β = 0`) disorder check: any non-degenerate loop (`R * T ≥ 1`) has
vanishing expectation value `⟨W(R × T)⟩_{β=0} = 0`. -/
theorem wegner2d_wilson_zero_beta {Lx Ly : ℕ} (rect : LatticeRect Lx Ly)
    (hArea : 0 < rect.R * rect.T) :
    wilsonExpectation 0 rect = 0 := by
  rw [wegner2d_wilson_area_law_derived, Real.tanh_zero, zero_pow (Nat.ne_of_gt hArea)]

end EverythingIsALie.LatticeGauge
