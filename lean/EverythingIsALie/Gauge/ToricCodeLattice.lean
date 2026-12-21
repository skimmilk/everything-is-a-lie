/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Kitaev's 2D Toric Code Lattice, Ground Space (`dim = 4`), and Spectral Gap (`Δ = 4`)

Constructs Kitaev's 2D toric code on the periodic square torus `T²(L_x, L_y)` for arbitrary
`L_x, L_y ≥ 1` (with tight excitations for `L_x, L_y ≥ 2`):

- 2D periodic torus vertices `V`, plaquettes `P`, edges `E`, `ℤ₂` gauge configurations `Config`,
  many-body Hilbert space `Hilb`, and local Pauli operators `pauliX`, `pauliZ`;
- Kitaev star stabilizers `A_v = ∏_{e ∋ v} X_e` and plaquette stabilizers `B_p = ∏_{e ∈ ∂p} Z_e`,
  pairwise commutation (`[A_v, B_p] = 0`), global torus constraints (`∏_v A_v = 1`, `∏_p B_p = 1`),
  and Hamiltonian `H_TC = -∑_v A_v - ∑_p B_p`;
- Discrete `ℤ₂` gauge-fixing cohomology (`H¹(T², ℤ₂) ≅ ℤ₂ × ℤ₂`), proving exact 4-fold
  topological ground-state degeneracy `Module.finrank ℂ (groundSpace Lx Ly) = 4`;
- Simultaneous-eigenstate and unconditional full-Hilbert-space volume-uniform spectral gap
  `E ≥ E₀ + 4`.

Concrete 1-form Wilson and 't Hooft loop operators, the mixed `ℤ₂^(1) × ℤ₂^(1)` 't Hooft
anomaly (`4 ∣ dim`), gap tightness witness (`E = E₀ + 4`), single-edge error
indistinguishability, and the master summary theorem live in `ToricCodeOneFormSymmetry.lean`.
-/

namespace EverythingIsALie.Gauge.ToricCode

/-! ### 1. 2D Periodic Torus Lattice, Pauli Operators, Stars, Plaquettes, and Hamiltonian -/

/-- Vertices of the periodic `L_x × L_y` square torus. -/
abbrev V (Lx Ly : ℕ) := ZMod Lx × ZMod Ly
/-- Plaquettes of the periodic `L_x × L_y` square torus, indexed by bottom-left vertex. -/
abbrev P (Lx Ly : ℕ) := ZMod Lx × ZMod Ly
/-- Oriented edges: `false` = horizontal `(x,y)→(x+1,y)`, `true` = vertical `(x,y)→(x,y+1)`. -/
abbrev E (Lx Ly : ℕ) := V Lx Ly × Bool
/-- `ℤ₂` gauge-field configurations on the edges of `T²(L_x, L_y)`. -/
abbrev Config (Lx Ly : ℕ) := E Lx Ly → ZMod 2
/-- Many-body Hilbert space `(ℂ²)^⊗|E|` realized as `Config Lx Ly → ℂ`. -/
abbrev Hilb (Lx Ly : ℕ) := Config Lx Ly → ℂ
/-- Linear operators on `Hilb Lx Ly`. -/
abbrev Op (Lx Ly : ℕ) := Module.End ℂ (Hilb Lx Ly)

/-- Single-edge bit-flip configuration `δ_e`. -/
def basisFlip {Lx Ly : ℕ} (e : E Lx Ly) : Config Lx Ly := Pi.single e (1 : ZMod 2)
/-- Parity sign `(-1)^b ∈ {1, -1} ⊂ ℂ` for `b : ZMod 2`. -/
def signZ2 (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

lemma op_ext {Lx Ly : ℕ} {A B : Op Lx Ly}
    (h : ∀ (ψ : Hilb Lx Ly) (s : Config Lx Ly), A ψ s = B ψ s) : A = B :=
  LinearMap.ext fun ψ => funext (h ψ)
lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0 | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : b = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp_all
lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 :=
  (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z = 0)).resolve_left (by norm_num)
lemma signZ2_zero : signZ2 0 = 1 := rfl
lemma signZ2_one : signZ2 1 = -1 := by simp [signZ2]
lemma signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [signZ2, zmod2_add_self]
lemma signZ2_mul_self (a : ZMod 2) : signZ2 a * signZ2 a = 1 := by rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]
lemma star_signZ2 (a : ZMod 2) : star (signZ2 a) = signZ2 a := by rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]
lemma config_add_self {Lx Ly : ℕ} (s : Config Lx Ly) : s + s = 0 := funext fun e => zmod2_add_self (s e)
lemma config_add_cancel_right {Lx Ly : ℕ} (a b : Config Lx Ly) : a + b + b = a := by rw [add_assoc, config_add_self, add_zero]
lemma zmod_one_ne_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero

/-- Local Pauli `Z_e` operator: `(Z_e ψ)(s) = (-1)^{s_e} ψ(s)`. -/
def pauliZ {Lx Ly : ℕ} (e : E Lx Ly) : Op Lx Ly where
  toFun ψ s := signZ2 (s e) * ψ s; map_add' ψ φ := by funext s; simp [mul_add]
  map_smul' c ψ := by funext s; simp; ring
/-- Local Pauli `X_e` operator: `(X_e ψ)(s) = ψ(s + δ_e)`. -/
def pauliX {Lx Ly : ℕ} (e : E Lx Ly) : Op Lx Ly where
  toFun ψ s := ψ (s + basisFlip e); map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem pauliZ_sq {Lx Ly : ℕ} (e : E Lx Ly) : pauliZ e * pauliZ e = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliZ, ← mul_assoc, signZ2_mul_self]
theorem pauliX_sq {Lx Ly : ℕ} (e : E Lx Ly) : pauliX e * pauliX e = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliX, config_add_cancel_right]
theorem pauliZ_comm {Lx Ly : ℕ} (e₁ e₂ : E Lx Ly) : pauliZ e₁ * pauliZ e₂ = pauliZ e₂ * pauliZ e₁ :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliZ]; ring
theorem pauliX_comm {Lx Ly : ℕ} (e₁ e₂ : E Lx Ly) : pauliX e₁ * pauliX e₂ = pauliX e₂ * pauliX e₁ :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliX, add_right_comm]
theorem pauliX_pauliZ_anticomm {Lx Ly : ℕ} (e : E Lx Ly) : pauliX e * pauliZ e = -(pauliZ e * pauliX e) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, pauliX, pauliZ,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, basisFlip, Pi.single_eq_same, signZ2_add,
      signZ2_one]; ring
theorem pauliX_pauliZ_comm_of_ne {Lx Ly : ℕ} {e₁ e₂ : E Lx Ly} (hne : e₁ ≠ e₂) :
    pauliX e₁ * pauliZ e₂ = pauliZ e₂ * pauliX e₁ :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliX, pauliZ, basisFlip, Pi.single_eq_of_ne (Ne.symm hne)]

/-- Discrete coboundary (gauge transformation) `df` of a vertex potential `f : V → ℤ₂`. -/
def coboundary {Lx Ly : ℕ} (f : V Lx Ly → ZMod 2) : Config Lx Ly
  | ((x, y), false) => f (x, y) + f (x + 1, y)
  | ((x, y), true)  => f (x, y) + f (x, y + 1)
/-- Bit-flip vector of the 4 edges incident to vertex `v`. -/
def starFlip {Lx Ly : ℕ} (v : V Lx Ly) : Config Lx Ly :=
  basisFlip ((v.1, v.2), false) + basisFlip ((v.1 - 1, v.2), false) +
  basisFlip ((v.1, v.2), true) + basisFlip ((v.1, v.2 - 1), true)
/-- Discrete `ℤ₂` flux (curl) of configuration `s` around plaquette `p`. -/
def plaqCurl {Lx Ly : ℕ} (s : Config Lx Ly) (p : P Lx Ly) : ZMod 2 :=
  s ((p.1, p.2), false) + s ((p.1 + 1, p.2), true) + s ((p.1, p.2 + 1), false) + s ((p.1, p.2), true)
/-- Kitaev star stabilizer `A_v = ∏_{e ∋ v} X_e`. -/
def starOp (Lx Ly : ℕ) (v : V Lx Ly) : Op Lx Ly :=
  pauliX ((v.1, v.2), false) * pauliX ((v.1 - 1, v.2), false) *
  pauliX ((v.1, v.2), true) * pauliX ((v.1, v.2 - 1), true)
/-- Kitaev plaquette stabilizer `B_p = ∏_{e ∈ ∂p} Z_e`. -/
def plaqOp (Lx Ly : ℕ) (p : P Lx Ly) : Op Lx Ly :=
  pauliZ ((p.1, p.2), false) * pauliZ ((p.1 + 1, p.2), true) *
  pauliZ ((p.1, p.2 + 1), false) * pauliZ ((p.1, p.2), true)

lemma starOp_apply {Lx Ly : ℕ} (v : V Lx Ly) (ψ : Hilb Lx Ly) (s : Config Lx Ly) :
    starOp Lx Ly v ψ s = ψ (s + starFlip v) := by
  simp only [starOp, Module.End.mul_apply, pauliX, LinearMap.coe_mk, AddHom.coe_mk, starFlip]; congr 1; abel
lemma plaqOp_apply {Lx Ly : ℕ} (p : P Lx Ly) (ψ : Hilb Lx Ly) (s : Config Lx Ly) :
    plaqOp Lx Ly p ψ s = signZ2 (plaqCurl s p) * ψ s := by
  simp only [plaqOp, Module.End.mul_apply, pauliZ, LinearMap.coe_mk, AddHom.coe_mk, plaqCurl, signZ2_add]; ring
lemma plaqCurl_add {Lx Ly : ℕ} (s t : Config Lx Ly) (p : P Lx Ly) :
    plaqCurl (s + t) p = plaqCurl s p + plaqCurl t p := by simp only [plaqCurl, Pi.add_apply]; ring

/-- Fundamental coboundary identity: `starFlip v = d(δ_v)`. -/
lemma starFlip_eq_coboundary_single {Lx Ly : ℕ} (v : V Lx Ly) :
    starFlip v = coboundary (Pi.single v (1 : ZMod 2)) := by
  rcases v with ⟨vx, vy⟩; funext ⟨⟨x, y⟩, b⟩; cases b
  · have hsub : x = vx - 1 ↔ x + 1 = vx := eq_sub_iff_add_eq
    simp only [starFlip, coboundary, Pi.add_apply, basisFlip, Pi.single_apply, Prod.mk.injEq,
      Bool.false_eq_true, and_false, and_true, ↓reduceIte, add_zero, hsub]
  · have hsub : y = vy - 1 ↔ y + 1 = vy := eq_sub_iff_add_eq
    simp only [starFlip, coboundary, Pi.add_apply, basisFlip, Pi.single_apply, Prod.mk.injEq,
      Bool.true_eq_false, and_false, and_true, ↓reduceIte, zero_add, hsub]

lemma coboundary_sum {Lx Ly : ℕ} {ι : Type*} (S : Finset ι) (f : ι → V Lx Ly → ZMod 2) :
    coboundary (fun v => ∑ i ∈ S, f i v) = ∑ i ∈ S, coboundary (f i) := by
  funext ⟨⟨x, y⟩, b⟩; cases b <;> simp [coboundary, Finset.sum_add_distrib]

lemma coboundary_eq_sum_starFlip {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (f : V Lx Ly → ZMod 2) :
    coboundary f = ∑ v ∈ Finset.univ.filter (fun v => f v = 1), starFlip v := by
  have hf : f = fun w => ∑ v ∈ Finset.univ.filter (fun v => f v = 1),
      (Pi.single v (1 : ZMod 2) : V Lx Ly → ZMod 2) w := funext fun w => by
    by_cases hw : f w = 1
    · rw [Finset.sum_eq_single w (fun _ _ hv => by simp [hv.symm])
        (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩) h)]; simp [hw]
    · rw [(zmod2_eq_zero_or_one _).resolve_right hw, Finset.sum_eq_zero]
      exact fun v hv => by simp [show w ≠ v from fun h => hw (h ▸ (Finset.mem_filter.mp hv).2)]
  conv_lhs => rw [hf]
  rw [coboundary_sum]; exact Finset.sum_congr rfl fun v _ => (starFlip_eq_coboundary_single v).symm

/-- Exactness `d² = 0`: every coboundary has zero `ℤ₂` curl around every plaquette. -/
lemma plaqCurl_coboundary {Lx Ly : ℕ} (f : V Lx Ly → ZMod 2) (p : P Lx Ly) :
    plaqCurl (coboundary f) p = 0 := by
  simp only [plaqCurl, coboundary]
  set a := f (p.1, p.2); set b := f (p.1 + 1, p.2); set c := f (p.1 + 1, p.2 + 1); set d := f (p.1, p.2 + 1)
  calc (a + b) + (b + c) + (d + c) + (a + d) = (a + a) + (b + b) + (c + c) + (d + d) := by ring
    _ = 0 := by simp [zmod2_add_self]
lemma plaqCurl_starFlip {Lx Ly : ℕ} (v : V Lx Ly) (p : P Lx Ly) : plaqCurl (starFlip v) p = 0 := by
  rw [starFlip_eq_coboundary_single]; exact plaqCurl_coboundary _ p

theorem starOp_sq (Lx Ly : ℕ) (v : V Lx Ly) : starOp Lx Ly v * starOp Lx Ly v = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, starOp_apply, config_add_cancel_right]
theorem plaqOp_sq (Lx Ly : ℕ) (p : P Lx Ly) : plaqOp Lx Ly p * plaqOp Lx Ly p = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, plaqOp_apply, ← mul_assoc, signZ2_mul_self]
theorem starOp_comm (Lx Ly : ℕ) (v₁ v₂ : V Lx Ly) :
    starOp Lx Ly v₁ * starOp Lx Ly v₂ = starOp Lx Ly v₂ * starOp Lx Ly v₁ :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, starOp_apply, add_right_comm]
theorem plaqOp_comm (Lx Ly : ℕ) (p₁ p₂ : P Lx Ly) :
    plaqOp Lx Ly p₁ * plaqOp Lx Ly p₂ = plaqOp Lx Ly p₂ * plaqOp Lx Ly p₁ :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, plaqOp_apply]; ring
/-- Every star stabilizer commutes with every plaquette stabilizer (`[A_v, B_p] = 0`). -/
theorem starOp_plaqOp_comm (Lx Ly : ℕ) (v : V Lx Ly) (p : P Lx Ly) :
    starOp Lx Ly v * plaqOp Lx Ly p = plaqOp Lx Ly p * starOp Lx Ly v :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, starOp_apply, plaqOp_apply, plaqCurl_add, plaqCurl_starFlip]

lemma starOp_pairwise_comm (Lx Ly : ℕ) (S : Finset (V Lx Ly)) :
    (S : Set (V Lx Ly)).Pairwise (Function.onFun Commute (starOp Lx Ly)) := fun _ _ _ _ _ => starOp_comm Lx Ly _ _
lemma plaqOp_pairwise_comm (Lx Ly : ℕ) (S : Finset (P Lx Ly)) :
    (S : Set (P Lx Ly)).Pairwise (Function.onFun Commute (plaqOp Lx Ly)) := fun _ _ _ _ _ => plaqOp_comm Lx Ly _ _

private lemma noncommProd_starOp_apply {Lx Ly : ℕ} (S : Finset (V Lx Ly))
    (ψ : Hilb Lx Ly) (s : Config Lx Ly) :
    S.noncommProd (starOp Lx Ly) (starOp_pairwise_comm Lx Ly S) ψ s = ψ (s + ∑ v ∈ S, starFlip v) := by
  classical
  induction S using Finset.induction_on generalizing s with
  | empty => rw [Finset.noncommProd_empty]; simp
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a (starOp Lx Ly) (starOp_pairwise_comm Lx Ly _) ha,
      Module.End.mul_apply, starOp_apply, ih, Finset.sum_insert ha, add_assoc]

private lemma noncommProd_plaqOp_apply {Lx Ly : ℕ} (S : Finset (P Lx Ly))
    (ψ : Hilb Lx Ly) (s : Config Lx Ly) :
    S.noncommProd (plaqOp Lx Ly) (plaqOp_pairwise_comm Lx Ly S) ψ s = signZ2 (∑ p ∈ S, plaqCurl s p) * ψ s := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty]; simp [signZ2_zero]
  | insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem S a (plaqOp Lx Ly) (plaqOp_pairwise_comm Lx Ly _) ha,
      Module.End.mul_apply, plaqOp_apply, ih, Finset.sum_insert ha, signZ2_add, mul_assoc]

/-- Global star constraint on the closed torus: `∏_v A_v = 1`. -/
theorem prod_starOp_eq_one (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Finset.univ.noncommProd (starOp Lx Ly) (starOp_pairwise_comm Lx Ly Finset.univ) = 1 := by
  refine op_ext fun ψ s => ?_; rw [noncommProd_starOp_apply]
  have h1 := coboundary_eq_sum_starFlip (Lx := Lx) (Ly := Ly) (fun _ => 1)
  simp only [Finset.filter_true] at h1
  have hsum : (∑ v : V Lx Ly, starFlip v) = 0 := by
    rw [← h1]; funext ⟨⟨x, y⟩, b⟩; cases b <;> simp [coboundary, zmod2_add_self]
  simp [hsum]

/-- Global plaquette constraint on the closed torus: `∏_p B_p = 1`. -/
theorem prod_plaqOp_eq_one (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Finset.univ.noncommProd (plaqOp Lx Ly) (plaqOp_pairwise_comm Lx Ly Finset.univ) = 1 := by
  refine op_ext fun ψ s => ?_; rw [noncommProd_plaqOp_apply]
  have hsum : (∑ p : P Lx Ly, plaqCurl s p) = 0 := by
    simp only [plaqCurl, Finset.sum_add_distrib]
    have hH : (∑ p : P Lx Ly, s ((p.1, p.2 + 1), false)) = ∑ p : P Lx Ly, s ((p.1, p.2), false) :=
      Fintype.sum_equiv (Equiv.addRight ((0 : ZMod Lx), (1 : ZMod Ly))) _ _ fun p => by simp
    have hV : (∑ p : P Lx Ly, s ((p.1 + 1, p.2), true)) = ∑ p : P Lx Ly, s ((p.1, p.2), true) :=
      Fintype.sum_equiv (Equiv.addRight ((1 : ZMod Lx), (0 : ZMod Ly))) _ _ fun p => by simp
    rw [hH, hV]
    set a := ∑ p : P Lx Ly, s ((p.1, p.2), false); set b := ∑ p : P Lx Ly, s ((p.1, p.2), true)
    calc a + b + a + b = (a + a) + (b + b) := by ring
      _ = 0 := by simp [zmod2_add_self]
  simp [hsum, signZ2_zero]

/-- Kitaev's 2D toric code Hamiltonian `H_TC = -∑_v A_v - ∑_p B_p`. -/
def toricHamiltonian (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Op Lx Ly :=
  -(∑ v : V Lx Ly, starOp Lx Ly v) - (∑ p : P Lx Ly, plaqOp Lx Ly p)
/-- Exact ground-state energy `E₀ = -2 L_x L_y`. -/
def groundEnergy (Lx Ly : ℕ) : ℝ := -(2 * (Lx : ℝ) * (Ly : ℝ))

lemma comm_toricHamiltonian {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (U : Op Lx Ly)
    (hA : ∀ v, U * starOp Lx Ly v = starOp Lx Ly v * U)
    (hB : ∀ p, U * plaqOp Lx Ly p = plaqOp Lx Ly p * U) :
    U * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * U := by
  have hS : U * ∑ v : V Lx Ly, starOp Lx Ly v = (∑ v : V Lx Ly, starOp Lx Ly v) * U := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ => hA v
  have hP : U * ∑ p : P Lx Ly, plaqOp Lx Ly p = (∑ p : P Lx Ly, plaqOp Lx Ly p) * U := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => hB p
  refine op_ext fun ψ s => ?_
  have h1 := congrFun (LinearMap.congr_fun hS ψ) s; have h2 := congrFun (LinearMap.congr_fun hP ψ) s
  simp only [toricHamiltonian, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    map_sub, map_neg, Pi.sub_apply, Pi.neg_apply] at h1 h2 ⊢
  rw [h1, h2]

/-! ### 2. Exact Ground Space & Discrete `ℤ₂` Cohomology (`Module.finrank ℂ = 4`) -/

/-- Exact ground-state subspace `{ψ | ∀ v, A_v ψ = ψ ∧ ∀ p, B_p ψ = ψ}`. -/
def groundSpace (Lx Ly : ℕ) : Submodule ℂ (Hilb Lx Ly) where
  carrier := {ψ | (∀ v, starOp Lx Ly v ψ = ψ) ∧ (∀ p, plaqOp Lx Ly p ψ = ψ)}
  add_mem' hψ hφ := ⟨fun v => by rw [map_add, hψ.1 v, hφ.1 v], fun p => by rw [map_add, hψ.2 p, hφ.2 p]⟩
  zero_mem' := ⟨fun v => by simp, fun p => by simp⟩
  smul_mem' _ _ hψ := ⟨fun v => by rw [map_smul, hψ.1 v], fun p => by rw [map_smul, hψ.2 p]⟩

theorem toricHamiltonian_groundSpace {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {ψ : Hilb Lx Ly} (hψ : ψ ∈ groundSpace Lx Ly) :
    toricHamiltonian Lx Ly ψ = (groundEnergy Lx Ly : ℂ) • ψ := by
  simp only [toricHamiltonian, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
    hψ.1, hψ.2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, groundEnergy]
  ext s; simp; ring

/-- Flat `ℤ₂` gauge connections (`B_p = +1` on every plaquette). -/
abbrev isFlat {Lx Ly : ℕ} (s : Config Lx Ly) : Prop := ∀ p : P Lx Ly, plaqCurl s p = 0
/-- `x`-cycle holonomy `∑_x s((x, 0), false)`. -/
def holX {Lx Ly : ℕ} [NeZero Lx] (s : Config Lx Ly) : ZMod 2 := ∑ x : ZMod Lx, s ((x, 0), false)
/-- `y`-cycle holonomy `∑_y s((0, y), true)`. -/
def holY {Lx Ly : ℕ} [NeZero Ly] (s : Config Lx Ly) : ZMod 2 := ∑ y : ZMod Ly, s ((0, y), true)
/-- Canonical flat connection representing cohomology class `(a, b) ∈ ℤ₂ × ℤ₂`. -/
def canonConfig {Lx Ly : ℕ} (a b : ZMod 2) : Config Lx Ly
  | ((x, _), false) => if x = 0 then a else 0
  | ((_, y), true)  => if y = 0 then b else 0

lemma isFlat_canonConfig {Lx Ly : ℕ} (a b : ZMod 2) :
    isFlat (canonConfig (Lx := Lx) (Ly := Ly) a b) := fun p => by
  simp only [plaqCurl, canonConfig]
  set u : ZMod 2 := if p.1 = 0 then a else 0; set w : ZMod 2 := if p.2 = 0 then b else 0
  calc u + w + u + w = (u + u) + (w + w) := by ring
    _ = 0 := by simp [zmod2_add_self]
lemma holX_add {Lx Ly : ℕ} [NeZero Lx] (s t : Config Lx Ly) : holX (s + t) = holX s + holX t := by simp [holX, Finset.sum_add_distrib]
lemma holY_add {Lx Ly : ℕ} [NeZero Ly] (s t : Config Lx Ly) : holY (s + t) = holY s + holY t := by simp [holY, Finset.sum_add_distrib]
lemma holX_canonConfig {Lx Ly : ℕ} [NeZero Lx] (a b : ZMod 2) : holX (canonConfig (Lx := Lx) (Ly := Ly) a b) = a := by simp [holX, canonConfig]
lemma holY_canonConfig {Lx Ly : ℕ} [NeZero Ly] (a b : ZMod 2) : holY (canonConfig (Lx := Lx) (Ly := Ly) a b) = b := by simp [holY, canonConfig]
lemma holX_coboundary {Lx Ly : ℕ} [NeZero Lx] (f : V Lx Ly → ZMod 2) : holX (coboundary f) = 0 := by
  simp only [holX, coboundary, Finset.sum_add_distrib]
  have hsh : (∑ x : ZMod Lx, f (x + 1, 0)) = ∑ x : ZMod Lx, f (x, 0) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod Lx)) _ _ fun _ => rfl
  rw [hsh, zmod2_add_self]
lemma holY_coboundary {Lx Ly : ℕ} [NeZero Ly] (f : V Lx Ly → ZMod 2) : holY (coboundary f) = 0 := by
  simp only [holY, coboundary, Finset.sum_add_distrib]
  have hsh : (∑ y : ZMod Ly, f (0, y + 1)) = ∑ y : ZMod Ly, f (0, y) :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod Ly)) _ _ fun _ => rfl
  rw [hsh, zmod2_add_self]
lemma holX_starFlip {Lx Ly : ℕ} [NeZero Lx] (v : V Lx Ly) : holX (starFlip v) = 0 := by rw [starFlip_eq_coboundary_single]; exact holX_coboundary _
lemma holY_starFlip {Lx Ly : ℕ} [NeZero Ly] (v : V Lx Ly) : holY (starFlip v) = 0 := by rw [starFlip_eq_coboundary_single]; exact holY_coboundary _

private lemma zmod_const_of_step {L : ℕ} [NeZero L] (g : ZMod L → ZMod 2)
    (hstep : ∀ x, g (x + 1) = g x) (x : ZMod L) : g x = g 0 := by
  have hnat : ∀ n : ℕ, g (n : ZMod L) = g 0 := fun n => by
    induction n with | zero => simp | succ n ih => rw [Nat.cast_succ, hstep, ih]
  simpa [ZMod.natCast_zmod_val] using hnat x.val

private lemma sum_range_diff_zmod {L : ℕ} [NeZero L] (u : ZMod L → ZMod 2)
    (htot : ∑ i : ZMod L, u i = 0) (x : ZMod L) :
    (∑ i ∈ Finset.range x.val, u i) + (∑ i ∈ Finset.range (x + 1).val, u i) = u x := by
  have hxlt : x.val < L := ZMod.val_lt x
  have htotR : ∑ i ∈ Finset.range L, u i = 0 := by
    rw [← htot]; symm
    exact Finset.sum_bij (fun (a : ZMod L) _ => a.val) (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
      (fun _ _ _ _ h => ZMod.val_injective L h)
      (fun b hb => ⟨(b : ZMod L), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩)
      (fun a _ => by simp)
  by_cases hwrap : x.val + 1 < L
  · have hv : (x + 1).val = x.val + 1 := by
      have hc : ((x.val + 1 : ℕ) : ZMod L) = x + 1 := by push_cast; simp
      rw [← hc, ZMod.val_natCast_of_lt hwrap]
    rw [hv, Finset.sum_range_succ, ← add_assoc, zmod2_add_self, zero_add, ZMod.natCast_zmod_val]
  · have hxe : x.val + 1 = L := by omega
    have hv : (x + 1).val = 0 := by
      have hc : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by push_cast; simp
      rw [hc, hxe, ZMod.natCast_self, ZMod.val_zero]
    rw [hv, Finset.range_zero, Finset.sum_empty, add_zero]
    have hR : ∑ i ∈ Finset.range (x.val + 1), u (i : ZMod L) = 0 := by rw [hxe]; exact htotR
    rw [Finset.sum_range_succ, ZMod.natCast_zmod_val] at hR
    exact (zmod2_eq_of_add_eq_zero hR).symm

/-- Discrete `H¹(T², ℤ₂) ≅ ℤ₂ × ℤ₂`: every flat `ℤ₂` gauge field equals its canonical
holonomy representative plus a gauge transformation `coboundary f`. -/
theorem flat_eq_canon_add_coboundary {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {s : Config Lx Ly} (hs : isFlat s) :
    ∃ f : V Lx Ly → ZMod 2, s = canonConfig (holX s) (holY s) + coboundary f := by
  set t : Config Lx Ly := s + canonConfig (holX s) (holY s)
  have ht_flat : isFlat t := fun p => by rw [plaqCurl_add, hs p, isFlat_canonConfig, add_zero]
  have ht_holX : holX t = 0 := by rw [holX_add, holX_canonConfig, zmod2_add_self]
  have ht_holY : holY t = 0 := by rw [holY_add, holY_canonConfig, zmod2_add_self]
  have hcol : ∀ x : ZMod Lx, ∑ y : ZMod Ly, t ((x, y), true) = 0 := fun x =>
    (zmod_const_of_step (fun x => ∑ y : ZMod Ly, t ((x, y), true)) (fun x' =>
      zmod2_eq_of_add_eq_zero <| by
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ y : ZMod Ly, t ((x', y), true) + t ((x' + 1, y), true) =
            t ((x', y), false) + t ((x', y + 1), false) := fun y => zmod2_eq_of_add_eq_zero <| by
          have := ht_flat (x', y); simp only [plaqCurl] at this; linear_combination this
        simp_rw [hterm, Finset.sum_add_distrib]
        have hsh : (∑ y : ZMod Ly, t ((x', y + 1), false)) = ∑ y : ZMod Ly, t ((x', y), false) :=
          Fintype.sum_equiv (Equiv.addRight (1 : ZMod Ly)) _ _ fun _ => rfl
        rw [hsh, zmod2_add_self]) x).trans ht_holY
  let f : V Lx Ly → ZMod 2 := fun v =>
    (∑ i ∈ Finset.range v.1.val, t (((i : ZMod Lx), 0), false)) +
    (∑ j ∈ Finset.range v.2.val, t ((v.1, (j : ZMod Ly)), true))
  have hvert : ∀ x y, f (x, y) + f (x, y + 1) = t ((x, y), true) := fun x y => by
    simp only [f]; set a := ∑ i ∈ Finset.range x.val, t (((i : ZMod Lx), 0), false)
    calc (a + ∑ j ∈ Finset.range y.val, t ((x, (j : ZMod Ly)), true)) +
          (a + ∑ j ∈ Finset.range (y + 1).val, t ((x, (j : ZMod Ly)), true))
        = (a + a) + ((∑ j ∈ Finset.range y.val, t ((x, (j : ZMod Ly)), true)) +
            (∑ j ∈ Finset.range (y + 1).val, t ((x, (j : ZMod Ly)), true))) := by ring
      _ = t ((x, y), true) := by rw [zmod2_add_self, zero_add]; exact sum_range_diff_zmod _ (hcol x) y
  have hhoriz : ∀ x y, f (x, y) + f (x + 1, y) = t ((x, y), false) := fun x y => by
    let g : ZMod Ly → ZMod 2 := fun y' => f (x, y') + f (x + 1, y') + t ((x, y'), false)
    have h0 : g 0 = 0 := by
      simp only [g, f, ZMod.val_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [sum_range_diff_zmod (fun i => t ((i, 0), false)) ht_holX x, zmod2_add_self]
    have hstep : ∀ y' : ZMod Ly, g (y' + 1) = g y' := fun y' => zmod2_eq_of_add_eq_zero <| by
      calc g y' + g (y' + 1)
          = (f (x, y') + f (x, y' + 1)) + (f (x + 1, y') + f (x + 1, y' + 1)) +
            t ((x, y'), false) + t ((x, y' + 1), false) := by simp only [g]; ring
        _ = plaqCurl t (x, y') := by rw [hvert, hvert]; simp only [plaqCurl]; ring
        _ = 0 := ht_flat (x, y')
    exact (zmod2_eq_of_add_eq_zero ((zmod_const_of_step g hstep y).trans h0)).symm
  refine ⟨f, ?_⟩
  have hcb : coboundary f = t := by funext ⟨⟨x, y⟩, b⟩; cases b <;> simp [coboundary, hhoriz, hvert]
  rw [hcb]; simp only [t]; rw [add_comm (canonConfig _ _), add_assoc, config_add_self, add_zero]

/-- Unnormalized topological ground-state vector for holonomy sector `(a, b) ∈ ℤ₂ × ℤ₂`. -/
def gsVec (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (ab : ZMod 2 × ZMod 2) : Hilb Lx Ly :=
  fun s => if isFlat s ∧ holX s = ab.1 ∧ holY s = ab.2 then 1 else 0

lemma gsVec_mem_groundSpace {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (ab : ZMod 2 × ZMod 2) :
    gsVec Lx Ly ab ∈ groundSpace Lx Ly :=
  ⟨fun v => funext fun s => by
    rw [starOp_apply]; unfold gsVec
    have hfl : isFlat (s + starFlip v) ↔ isFlat s :=
      forall_congr' fun p => by rw [plaqCurl_add, plaqCurl_starFlip, add_zero]
    simp only [hfl, holX_add, holX_starFlip, add_zero, holY_add, holY_starFlip],
   fun p => funext fun s => by
    rw [plaqOp_apply]; unfold gsVec; split_ifs with h
    · rw [h.1 p, signZ2_zero, one_mul]
    · simp⟩

lemma gsVec_ne_zero {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (ab : ZMod 2 × ZMod 2) :
    gsVec Lx Ly ab ≠ 0 := fun h => by
  have h1 := congrFun h (canonConfig ab.1 ab.2)
  simp [gsVec, isFlat_canonConfig, holX_canonConfig, holY_canonConfig] at h1

/-- Explicit linear isomorphism `groundSpace Lx Ly ≃ₗ[ℂ] (ℤ₂ × ℤ₂ → ℂ)`. -/
def groundSpaceEquiv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    groundSpace Lx Ly ≃ₗ[ℂ] (ZMod 2 × ZMod 2 → ℂ) where
  toFun ψ ab := ψ.1 (canonConfig ab.1 ab.2)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun c := ⟨∑ ab : ZMod 2 × ZMod 2, c ab • gsVec Lx Ly ab,
    Submodule.sum_mem _ fun ab _ => Submodule.smul_mem _ _ (gsVec_mem_groundSpace ab)⟩
  left_inv ψ := by
    apply Subtype.ext; funext s; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hfl : isFlat s
    · rcases flat_eq_canon_add_coboundary hfl with ⟨f, hsf⟩
      have hinv : ∀ S : Finset (V Lx Ly), ∀ u, ψ.1 (u + ∑ v ∈ S, starFlip v) = ψ.1 u := fun S => by
        classical
        induction S using Finset.induction_on with
        | empty => intro u; simp
        | insert a S ha ih =>
          intro u; rw [Finset.sum_insert ha, ← add_assoc, ih]
          simpa [starOp_apply] using congrFun (ψ.2.1 a) u
      have hψs : ψ.1 s = ψ.1 (canonConfig (holX s) (holY s)) := by
        conv_lhs => rw [hsf, coboundary_eq_sum_starFlip]
        exact hinv _ _
      rw [Finset.sum_eq_single (holX s, holY s) (fun ab _ hab => by
        unfold gsVec; rw [if_neg (fun h => hab (Prod.ext h.2.1.symm h.2.2.symm)), mul_zero]) (by simp)]
      unfold gsVec; rw [if_pos ⟨hfl, rfl, rfl⟩, mul_one, hψs]
    · have hψ0 : ψ.1 s = 0 := by
        rcases (show ∃ p, plaqCurl s p ≠ 0 by simpa [isFlat] using hfl) with ⟨p, hp⟩
        have hbp := congrFun (ψ.2.2 p) s
        rw [plaqOp_apply, (zmod2_eq_zero_or_one _).resolve_left hp, signZ2_one, neg_one_mul] at hbp
        exact complex_eq_zero_of_eq_neg hbp.symm
      rw [hψ0, Finset.sum_eq_zero]; exact fun ab _ => by unfold gsVec; rw [if_neg (fun h => hfl h.1), mul_zero]
  right_inv c := funext fun ab => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ab (fun ab' _ hab' => by
      unfold gsVec
      rw [if_neg (fun h => by rw [holX_canonConfig, holY_canonConfig] at h; exact hab' (Prod.ext h.2.1.symm h.2.2.symm)),
        mul_zero]) (by simp)]
    unfold gsVec
    rw [if_pos ⟨isFlat_canonConfig ab.1 ab.2, holX_canonConfig ab.1 ab.2, holY_canonConfig ab.1 ab.2⟩, mul_one]

/-- Exact 4-fold topological ground-state degeneracy on every torus `T²(L_x, L_y)`. -/
theorem finrank_groundSpace (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.finrank ℂ (groundSpace Lx Ly) = 4 := by
  rw [(groundSpaceEquiv Lx Ly).finrank_eq, Module.finrank_pi, Fintype.card_prod, ZMod.card]

/-! ### 3. Volume-Uniform Spectral Gap (`Δ = 4`) and Tightness Witness -/

private lemma prod_pm_one_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℂ) (hpm : ∀ i, α i = 1 ∨ α i = -1) (hprod : ∏ i, α i = 1) :
    Even (Finset.univ.filter (fun i => α i = -1)).card := by
  have hval : ∏ i : ι, α i = (-1 : ℂ) ^ (Finset.univ.filter (fun i => α i = -1)).card := by
    rw [(Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => α i = -1) α).symm,
      Finset.prod_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.prod_const,
      Finset.prod_eq_one fun i hi => (hpm i).resolve_right (Finset.mem_filter.mp hi).2, mul_one]
  rw [hval] at hprod; by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
  rw [hodd.neg_one_pow] at hprod; norm_num at hprod

private lemma sum_pm_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℂ) (hpm : ∀ i, α i = 1 ∨ α i = -1) :
    ∑ i : ι, α i = (Fintype.card ι : ℂ) - 2 * ((Finset.univ.filter (fun i => α i = -1)).card : ℂ) := by
  set S := Finset.univ.filter (fun i => α i = -1)
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => α i = -1) α).symm]
  have h1 : ∑ i ∈ S, α i = -(S.card : ℂ) := by
    rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ α i = -1), α i =
      ((Finset.univ.filter (fun i => ¬ α i = -1)).card : ℂ) := by
    rw [Finset.sum_congr rfl fun i hi => (hpm i).resolve_right (Finset.mem_filter.mp hi).2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcardC : (S.card : ℂ) + ((Finset.univ.filter (fun i => ¬ α i = -1)).card : ℂ) = (Fintype.card ι : ℂ) := by
    simpa [S] using Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => α i = -1) (fun _ => (1 : ℂ))
  rw [h1, h2]; linear_combination hcardC

private lemma eig_pm_one_of_sq_one {Lx Ly : ℕ} {U : Op Lx Ly} (hsq : U * U = 1)
    {ψ : Hilb Lx Ly} (hψ0 : ψ ≠ 0) {c : ℂ} (hU : U ψ = c • ψ) : c = 1 ∨ c = -1 := by
  have h : (c * c) • ψ = (1 : ℂ) • ψ := by
    calc (c * c) • ψ = c • U ψ := by rw [mul_smul, hU]
      _ = U (c • ψ) := (map_smul _ _ _).symm
      _ = (U * U) ψ := by rw [← hU]; rfl
      _ = (1 : ℂ) • ψ := by rw [hsq]; simp
  exact sq_eq_one_iff.mp (by simpa [sq] using smul_left_injective ℂ hψ0 h)

private lemma prod_eig_eq_one {Lx Ly : ℕ} {ι : Type*} [Fintype ι]
    (U : ι → Op Lx Ly) (hcm : ∀ S : Finset ι, (S : Set ι).Pairwise (Function.onFun Commute U))
    (hprod : Finset.univ.noncommProd U (hcm Finset.univ) = 1)
    {ψ : Hilb Lx Ly} (hψ0 : ψ ≠ 0) (α : ι → ℂ) (hU : ∀ i, U i ψ = α i • ψ) : ∏ i : ι, α i = 1 := by
  have hsub : ∀ S : Finset ι, S.noncommProd U (hcm S) ψ = (∏ i ∈ S, α i) • ψ := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => rw [Finset.noncommProd_empty, Finset.prod_empty, one_smul]; rfl
    | insert a S ha ih =>
      rw [Finset.noncommProd_insert_of_notMem S a U (hcm _) ha, Module.End.mul_apply, ih,
        map_smul, hU a, smul_smul, Finset.prod_insert ha, mul_comm]
  have h1 := hsub Finset.univ; rw [hprod] at h1
  exact (smul_left_injective ℂ hψ0 (by simpa using h1)).symm

lemma toricHamiltonian_simultaneous_eigenstate {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {ψ : Hilb Lx Ly} (α : V Lx Ly → ℂ) (β : P Lx Ly → ℂ)
    (hα_pm : ∀ v, α v = 1 ∨ α v = -1) (hβ_pm : ∀ p, β p = 1 ∨ β p = -1)
    (hA : ∀ v, starOp Lx Ly v ψ = α v • ψ) (hB : ∀ p, plaqOp Lx Ly p ψ = β p • ψ) :
    toricHamiltonian Lx Ly ψ = ((groundEnergy Lx Ly +
      2 * (((Finset.univ.filter (fun v => α v = -1)).card +
            (Finset.univ.filter (fun p => β p = -1)).card : ℕ) : ℝ) : ℝ) : ℂ) • ψ := by
  have hsumA : (∑ v : V Lx Ly, starOp Lx Ly v) ψ = (∑ v : V Lx Ly, α v) • ψ := by
    simp [LinearMap.sum_apply, hA, Finset.sum_smul]
  have hsumB : (∑ p : P Lx Ly, plaqOp Lx Ly p) ψ = (∑ p : P Lx Ly, β p) • ψ := by
    simp [LinearMap.sum_apply, hB, Finset.sum_smul]
  rw [toricHamiltonian, LinearMap.sub_apply, LinearMap.neg_apply, hsumA, hsumB,
    sum_pm_one_eq α hα_pm, sum_pm_one_eq β hβ_pm]
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, groundEnergy, ← neg_smul, ← sub_smul]
  congr 1; push_cast; ring

/-- Exact energy formula and volume-uniform spectral gap `E ≥ E₀ + 4` for every excited
simultaneous eigenstate of all `A_v, B_p`. -/
theorem spectral_gap_simultaneous_eigenstate {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {ψ : Hilb Lx Ly} (hψ0 : ψ ≠ 0) (hnot : ψ ∉ groundSpace Lx Ly)
    (α : V Lx Ly → ℂ) (β : P Lx Ly → ℂ)
    (hA : ∀ v, starOp Lx Ly v ψ = α v • ψ) (hB : ∀ p, plaqOp Lx Ly p ψ = β p • ψ)
    {E : ℝ} (hE : toricHamiltonian Lx Ly ψ = (E : ℂ) • ψ) : groundEnergy Lx Ly + 4 ≤ E := by
  have hα_pm := fun v => eig_pm_one_of_sq_one (starOp_sq Lx Ly v) hψ0 (hA v)
  have hβ_pm := fun p => eig_pm_one_of_sq_one (plaqOp_sq Lx Ly p) hψ0 (hB p)
  have hevenA := prod_pm_one_even α hα_pm
    (prod_eig_eq_one (starOp Lx Ly) (starOp_pairwise_comm Lx Ly) (prod_starOp_eq_one Lx Ly) hψ0 α hA)
  have hevenB := prod_pm_one_even β hβ_pm
    (prod_eig_eq_one (plaqOp Lx Ly) (plaqOp_pairwise_comm Lx Ly) (prod_plaqOp_eq_one Lx Ly) hψ0 β hB)
  set nA := (Finset.univ.filter (fun v => α v = -1)).card
  set nB := (Finset.univ.filter (fun p => β p = -1)).card
  have hge2 : 2 ≤ nA + nB := by
    have hex : (∃ v, α v = -1) ∨ (∃ p, β p = -1) := by
      by_contra hall; push Not at hall; apply hnot
      exact ⟨fun v => by rw [hA v, (hα_pm v).resolve_right (hall.1 v), one_smul],
             fun p => by rw [hB p, (hβ_pm p).resolve_right (hall.2 p), one_smul]⟩
    rcases hex with ⟨v, hv⟩ | ⟨p, hp⟩
    · have : 0 < nA := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      rcases hevenA with ⟨k, hk⟩; omega
    · have : 0 < nB := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      rcases hevenB with ⟨k, hk⟩; omega
  have hEeq : E = groundEnergy Lx Ly + 2 * ((nA + nB : ℕ) : ℝ) := Complex.ofReal_injective
    (smul_left_injective ℂ hψ0 (hE.symm.trans (toricHamiltonian_simultaneous_eigenstate α β hα_pm hβ_pm hA hB)))
  have hge2R : (2 : ℝ) ≤ ((nA + nB : ℕ) : ℝ) := by exact_mod_cast hge2
  linarith

private lemma joint_eigenvector_of_comm_involutions {Lx Ly : ℕ} {ι : Type*}
    (U : ι → Op Lx Ly) (hsq : ∀ i, U i * U i = 1) (hcm : ∀ i j, U i * U j = U j * U i)
    (S : Finset ι) (φ : Hilb Lx Ly) (hφ0 : φ ≠ 0) :
    ∃ φ' : Hilb Lx Ly, φ' ≠ 0 ∧ (∀ i ∈ S, ∃ c : ℂ, U i φ' = c • φ') ∧
      (∀ (T : Op Lx Ly) (lam : ℂ), (∀ i, U i * T = T * U i) → T φ = lam • φ → T φ' = lam • φ') := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨φ, hφ0, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ h => h⟩
  | insert a S ha ih =>
    rcases ih with ⟨φ₁, hφ₁0, hS, hpres⟩
    have hproj : ∀ c : ℂ, c = 1 ∨ c = -1 → U a (φ₁ + c • U a φ₁) = c • (φ₁ + c • U a φ₁) ∧
        ∀ (T : Op Lx Ly) (lam : ℂ), U a * T = T * U a → T φ₁ = lam • φ₁ →
          T (φ₁ + c • U a φ₁) = lam • (φ₁ + c • U a φ₁) := fun c hc =>
      ⟨by rcases hc with rfl | rfl <;> simp [map_add, ← Module.End.mul_apply, hsq a, add_comm],
       fun T lam hUT hT => by
        simp only [map_add, map_smul, hT, smul_add]
        rw [← Module.End.mul_apply, ← hUT, Module.End.mul_apply, hT, map_smul, smul_comm]⟩
    have hpick : ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ φ₁ + c • U a φ₁ ≠ 0 := by
      by_cases hp : φ₁ + (1 : ℂ) • U a φ₁ ≠ 0
      · exact ⟨1, Or.inl rfl, hp⟩
      · refine ⟨-1, Or.inr rfl, fun h => hφ₁0 ?_⟩
        have hs : (φ₁ + (1 : ℂ) • U a φ₁) + (φ₁ + (-1 : ℂ) • U a φ₁) = (2 : ℂ) • φ₁ := by ext s; simp; ring
        rw [not_not.mp hp, h, add_zero] at hs
        exact smul_right_injective (Hilb Lx Ly) (by norm_num : (2 : ℂ) ≠ 0) (by simpa using hs.symm)
    rcases hpick with ⟨c, hc, hne⟩; rcases hproj c hc with ⟨hUa, hT⟩
    refine ⟨φ₁ + c • U a φ₁, hne, fun i hi => ?_, fun T lam hTU hTφ => hT T lam (hTU a) (hpres T lam hTU hTφ)⟩
    rcases Finset.mem_insert.mp hi with rfl | hiS
    · exact ⟨c, hUa⟩
    · rcases hS i hiS with ⟨ci, hci⟩; exact ⟨ci, hT (U i) ci (hcm a i) hci⟩

/-- Unconditional volume-uniform spectral gap `Δ = 4`: every eigenstate of `H_TC`
outside `groundSpace` has energy `E ≥ E₀ + 4`. -/
theorem spectral_gap_unconditional {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly]
    {ψ : Hilb Lx Ly} (hnot : ψ ∉ groundSpace Lx Ly)
    {E : ℝ} (hE : toricHamiltonian Lx Ly ψ = (E : ℂ) • ψ) : groundEnergy Lx Ly + 4 ≤ E := by
  let stab : V Lx Ly ⊕ P Lx Ly → Op Lx Ly | .inl v => starOp Lx Ly v | .inr p => plaqOp Lx Ly p
  have hsq : ∀ i, stab i * stab i = 1 := fun i => by cases i <;> [exact starOp_sq _ _ _; exact plaqOp_sq _ _ _]
  have hcm : ∀ i j, stab i * stab j = stab j * stab i := fun i j => by
    cases i <;> cases j
    exacts [starOp_comm _ _ _ _, starOp_plaqOp_comm _ _ _ _,
      (starOp_plaqOp_comm _ _ _ _).symm, plaqOp_comm _ _ _ _]
  have hcmH : ∀ i, stab i * toricHamiltonian Lx Ly = toricHamiltonian Lx Ly * stab i := fun i =>
    comm_toricHamiltonian (stab i) (fun v => hcm i (.inl v)) (fun p => hcm i (.inr p))
  have hex : ∃ i₀, stab i₀ ψ ≠ ψ := by
    by_contra hall; push Not at hall; exact hnot ⟨fun v => hall (.inl v), fun p => hall (.inr p)⟩
  rcases hex with ⟨i₀, hi₀⟩
  set φ₀ : Hilb Lx Ly := ψ - stab i₀ ψ
  have hU₀φ₀ : stab i₀ φ₀ = (-1 : ℂ) • φ₀ := by
    simp only [φ₀, map_sub, neg_one_smul]; rw [← Module.End.mul_apply, hsq i₀]; simp
  have hHφ₀ : toricHamiltonian Lx Ly φ₀ = (E : ℂ) • φ₀ := by
    simp only [φ₀, map_sub, smul_sub, hE]
    rw [← Module.End.mul_apply, ← hcmH i₀, Module.End.mul_apply, hE, map_smul]
  rcases joint_eigenvector_of_comm_involutions stab hsq hcm Finset.univ φ₀ (sub_ne_zero.mpr hi₀.symm) with
    ⟨φ', hφ'0, hall, hpres⟩
  have hnot' : φ' ∉ groundSpace Lx Ly := fun hmem => by
    have h1 : stab i₀ φ' = φ' := by cases i₀ <;> [exact hmem.1 _; exact hmem.2 _]
    rw [hpres (stab i₀) (-1) (fun i => hcm i i₀) hU₀φ₀, neg_one_smul] at h1
    exact hφ'0 (funext fun s => complex_eq_zero_of_eq_neg (congrFun h1.symm s))
  exact spectral_gap_simultaneous_eigenstate hφ'0 hnot'
    (fun v => Classical.choose (hall (.inl v) (Finset.mem_univ _)))
    (fun p => Classical.choose (hall (.inr p) (Finset.mem_univ _)))
    (fun v => Classical.choose_spec (hall (.inl v) (Finset.mem_univ _)))
    (fun p => Classical.choose_spec (hall (.inr p) (Finset.mem_univ _)))
    (hpres (toricHamiltonian Lx Ly) (E : ℂ) hcmH hHφ₀)

end EverythingIsALie.Gauge.ToricCode
