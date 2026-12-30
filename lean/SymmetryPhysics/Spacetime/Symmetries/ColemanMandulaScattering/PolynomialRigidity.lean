/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.MassShellNormalForm
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Polynomial 2 → 2 Elastic Scattering Conservation Rigidity

This module proves the **kinematic 2 → 2 elastic scattering rigidity step** of Coleman–Mandula in
`3 + 1` dimensions (restricting additive polynomial momentum charges to affine functions of
4-momentum on the mass shell; it does not formalize cluster decomposition or the analytic S-matrix
axioms of the full Coleman–Mandula theorem).

1. **Open-Angle-to-Full-Sphere Extension (`conservation_extend_sphere2`):** Pulling back boosted
   CM kinematics to `ℝ[u₀, u₁, u₂]` extends conservation from any nonempty open `U ⊆ S²` to `S²`.
2. **Unequal-Mass Two-Species Rigidity (`poly_charge_2to2_rigidity_unequal`):** Conservation of
   `Q₁(p₁) + Q₂(p₂) = Q₁(p₁') + Q₂(p₂')` on boosted elastic pairs forces both `Q₁` and `Q₂` to be
   affine on `MassShell m₁` and `MassShell m₂` with the **same** 4-momentum coefficient `b`.
3. **Equal-Mass Rigidity (`poly_charge_2to2_rigidity_fixed_k`, `poly_charge_2to2_rigidity`):**
   Every polynomial charge conserved on boosted elastic 2 → 2 pairs over a nonempty open angle set
   `U ⊆ S²` (at a fixed `k > 0` or across an open interval `k ∈ (k₁, k₂)`) agrees with
   `a + minkDot b p` on `MassShell m`.
-/

namespace SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering

open SymmetryPhysics.Spacetime.Wigner
open MvPolynomial Filter Topology
open scoped BigOperators

noncomputable section

/-! ### Section 1: Pullback to `S²` and Open-to-Full-Sphere Extension -/

/-- Affine linear polynomial in `(u₀, u₁, u₂)` giving the `μ`-th coordinate of `A · cmMomentum m k u`. -/
def cmBoostLinearPoly (A : SL2C) (m k : ℝ) (μ : Fin 4) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C (cmEnergy m k * sl2Act A (Pi.single 0 1) μ) +
    MvPolynomial.C (k * sl2Act A (Pi.single 1 1) μ) * MvPolynomial.X 0 +
    MvPolynomial.C (k * sl2Act A (Pi.single 2 1) μ) * MvPolynomial.X 1 +
    MvPolynomial.C (k * sl2Act A (Pi.single 3 1) μ) * MvPolynomial.X 2

lemma eval_cmBoostLinearPoly (A : SL2C) (m k : ℝ) (u : Fin 3 → ℝ) (μ : Fin 4) :
    MvPolynomial.eval u (cmBoostLinearPoly A m k μ) = sl2Act A (cmMomentum m k u) μ := by
  have hdecomp : cmMomentum m k u =
      cmEnergy m k • (Pi.single 0 1 : Momentum) +
      (k * u 0) • (Pi.single 1 1 : Momentum) +
      (k * u 1) • (Pi.single 2 1 : Momentum) +
      (k * u 2) • (Pi.single 3 1 : Momentum) := by
    ext i; fin_cases i <;> simp [cmMomentum]
  rw [hdecomp, sl2Act_add, sl2Act_add, sl2Act_add,
    sl2Act_smul, sl2Act_smul, sl2Act_smul, sl2Act_smul]
  simp only [cmBoostLinearPoly, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Polynomial pullback `u ↦ eval (sl2Act A (cmMomentum m k u)) P` as an element of `ℝ[u₀, u₁, u₂]`. -/
def cmBoostPullback (A : SL2C) (m k : ℝ) (P : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.bind₁ (cmBoostLinearPoly A m k) P

lemma eval_cmBoostPullback (A : SL2C) (m k : ℝ) (P : MvPolynomial (Fin 4) ℝ) (u : Fin 3 → ℝ) :
    MvPolynomial.eval u (cmBoostPullback A m k P) =
      MvPolynomial.eval (sl2Act A (cmMomentum m k u)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [cmBoostPullback]
  | add p q hp hq =>
    dsimp only [cmBoostPullback] at hp hq ⊢
    rw [map_add, map_add, map_add, hp, hq]
  | mul_X p μ hp =>
    dsimp only [cmBoostPullback] at hp ⊢
    rw [map_mul, map_mul, map_mul, hp, MvPolynomial.bind₁_X_right, eval_cmBoostLinearPoly,
      MvPolynomial.eval_X]

private lemma cmMomentum_neg_k (m k : ℝ) (u : Fin 3 → ℝ) :
    cmMomentum m (-k) u = cmMomentum m k (-u) := by
  ext i
  fin_cases i <;> simp [cmMomentum, cmEnergy]

/-- Extending boosted unequal-mass conservation from a nonempty open `U ⊆ S²` to all of `S²`. -/
theorem conservation_extend_sphere2 {m₁ m₂ k : ℝ} {U : Set UnitSphere2}
    (hU : IsOpen U) (hne : U.Nonempty) (P₁ P₂ : MvPolynomial (Fin 4) ℝ) (A : SL2C)
    (hcons : ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmInUnequal₁ m₁ k)) P₁ +
        MvPolynomial.eval (sl2Act A (cmInUnequal₂ m₂ k)) P₂ =
      MvPolynomial.eval (sl2Act A (cmOutUnequal₁ m₁ k u.1)) P₁ +
        MvPolynomial.eval (sl2Act A (cmOutUnequal₂ m₂ k u.1)) P₂) :
    ∀ u ∈ UnitSphere2,
      MvPolynomial.eval (sl2Act A (cmInUnequal₁ m₁ k)) P₁ +
        MvPolynomial.eval (sl2Act A (cmInUnequal₂ m₂ k)) P₂ =
      MvPolynomial.eval (sl2Act A (cmOutUnequal₁ m₁ k u)) P₁ +
        MvPolynomial.eval (sl2Act A (cmOutUnequal₂ m₂ k u)) P₂ := by
  set c : ℝ := MvPolynomial.eval (sl2Act A (cmInUnequal₁ m₁ k)) P₁ +
      MvPolynomial.eval (sl2Act A (cmInUnequal₂ m₂ k)) P₂
  let R : MvPolynomial (Fin 3) ℝ :=
    cmBoostPullback A m₁ k P₁ + cmBoostPullback A m₂ (-k) P₂ - MvPolynomial.C c
  have hR : ∀ u ∈ U, MvPolynomial.eval u.1 R = 0 := by
    intro u hu
    simp only [R, map_sub, map_add, eval_cmBoostPullback, MvPolynomial.eval_C, cmMomentum_neg_k]
    change MvPolynomial.eval (sl2Act A (cmOutUnequal₁ m₁ k u.1)) P₁ +
        MvPolynomial.eval (sl2Act A (cmOutUnequal₂ m₂ k u.1)) P₂ - c = 0
    linarith [hcons u hu]
  have hall := mvPoly_eq_zero_of_eq_zero_on_open_sphere2 hU hne R hR
  intro u hu
  have h := hall u hu
  simp only [R, map_sub, map_add, eval_cmBoostPullback, MvPolynomial.eval_C, cmMomentum_neg_k] at h
  change MvPolynomial.eval (sl2Act A (cmOutUnequal₁ m₁ k u)) P₁ +
      MvPolynomial.eval (sl2Act A (cmOutUnequal₂ m₂ k u)) P₂ - c = 0 at h
  linarith

/-! ### Section 2: Boost-Limit Helpers and Polynomial Derivative Elimination -/

/-- Scaled limit along the longitudinal boost family `R * boostZ t ht` as `t → ∞`. -/
private lemma tendsto_boost_eval {D : ℕ} (R : SL2C) (p : Momentum)
    (Q : MvPolynomial (Fin 4) ℝ) (hQ : Q.totalDegree ≤ D) :
    Tendsto
      (fun t : ℝ => if ht : 0 < t then (t ^ D)⁻¹ * MvPolynomial.eval (sl2Act (R * boostZ t ht) p) Q else 0)
      atTop
      (nhds (((p 0 + p 3) / 2) ^ D *
        MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q))) := by
  let x : ℝ → Momentum := fun t => if ht : 0 < t then sl2Act (R * boostZ t ht) p else 0
  have hx : Tendsto (fun t : ℝ => t⁻¹ • x t) atTop
      (nhds (((p 0 + p 3) / 2) • sl2Act R masslessRep)) := by
    have htr : Tendsto (fun t : ℝ => t⁻¹ • sl2Act R (transversePart p)) atTop (nhds 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (sl2Act R (transversePart p))
      rwa [zero_smul] at h
    have hinv2 : Tendsto (fun t : ℝ => (t ^ 2)⁻¹) atTop (nhds 0) := by
      have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
      rw [zero_pow (by norm_num)] at h
      exact h.congr fun t => inv_pow t 2
    have hanti : Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (((p 0 - p 3) / 2) • sl2Act R antiMasslessRep))
        atTop (nhds 0) := by
      have h := hinv2.smul_const (((p 0 - p 3) / 2) • sl2Act R antiMasslessRep)
      rwa [zero_smul] at h
    have h0 := (tendsto_const_nhds (x := ((p 0 + p 3) / 2) • sl2Act R masslessRep)).add htr |>.add hanti
    simp only [add_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [x, dif_pos ht]
    exact (sl2Act_mul_boostZ_scaled R t ht p).symm
  have htend := tendsto_inv_pow_mul_eval Q hQ hx
  rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous D Q)] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [x, dif_pos ht]

/-- Polynomial-derivative elimination: if `c₁ ((E₁ + k s)/2)^D + c₂ ((E₂ - k s)/2)^D` is constant
for `s ∈ (-1, 1)` with `D ≥ 2`, `E₁, E₂ > 0`, `k > 0`, then `c₁ = 0 ∧ c₂ = 0`. -/
private lemma coeff_eq_zero_of_boost_const {D : ℕ} (hD : 2 ≤ D) {E₁ E₂ k c₁ c₂ constVal : ℝ}
    (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hk : 0 < k)
    (h : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      ((E₁ + k * s) / 2) ^ D * c₁ + ((E₂ - k * s) / 2) ^ D * c₂ = constVal) :
    c₁ = 0 ∧ c₂ = 0 := by
  let L₁ : Polynomial ℝ := Polynomial.C (E₁ / 2) + Polynomial.C (k / 2) * Polynomial.X
  let L₂ : Polynomial ℝ := Polynomial.C (E₂ / 2) - Polynomial.C (k / 2) * Polynomial.X
  let f : Polynomial ℝ :=
    Polynomial.C c₁ * L₁ ^ D + Polynomial.C c₂ * L₂ ^ D - Polynomial.C constVal
  have hf_zero : f = 0 := by
    by_contra hne
    have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ (f.roots.toFinset : Set ℝ) := by
      intro s hs
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
      have hval := h s hs
      have hL₁ : L₁.eval s = (E₁ + k * s) / 2 := by simp [L₁]; ring
      have hL₂ : L₂.eval s = (E₂ - k * s) / 2 := by simp [L₂]; ring
      simp only [Polynomial.IsRoot, f, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, hL₁, hL₂]
      linarith
    exact (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)) ((f.roots.toFinset.finite_toSet).subset hsub)
  have hderiv : Polynomial.derivative f = 0 := by rw [hf_zero, map_zero]
  have hdL₁ : Polynomial.derivative L₁ = Polynomial.C (k / 2) := by
    simp [L₁, Polynomial.derivative_C, Polynomial.derivative_X]
  have hdL₂ : Polynomial.derivative L₂ = -Polynomial.C (k / 2) := by
    simp [L₂, Polynomial.derivative_C, Polynomial.derivative_X]
  have hdf : Polynomial.derivative f =
      Polynomial.C ((D : ℝ) * (k / 2)) *
        (Polynomial.C c₁ * L₁ ^ (D - 1) - Polynomial.C c₂ * L₂ ^ (D - 1)) := by
    simp only [f, map_sub, map_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_pow, hdL₁, hdL₂, zero_mul, zero_add, sub_zero]
    rw [Polynomial.C_mul, Polynomial.C_eq_natCast]
    ring
  rw [hdf] at hderiv
  have hDk_ne : ((D : ℝ) * (k / 2)) ≠ 0 := by
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
    positivity
  have hval_at : ∀ x : ℝ,
      c₁ * ((E₁ + k * x) / 2) ^ (D - 1) - c₂ * ((E₂ - k * x) / 2) ^ (D - 1) = 0 := by
    intro x
    have hx := congr_arg (fun q : Polynomial ℝ => q.eval x) hderiv
    have hL₁ : L₁.eval x = (E₁ + k * x) / 2 := by simp [L₁]; ring
    have hL₂ : L₂.eval x = (E₂ - k * x) / 2 := by simp [L₂]; ring
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_zero, hL₁, hL₂] at hx
    exact (mul_eq_zero.mp hx).resolve_left hDk_ne
  have h2 : c₂ = 0 := by
    have hx := hval_at (-E₁ / k)
    have h0 : (E₁ + k * (-E₁ / k)) / 2 = 0 := by field_simp [hk.ne']; ring
    have hpos : 0 < (E₂ - k * (-E₁ / k)) / 2 := by
      have : E₂ - k * (-E₁ / k) = E₂ + E₁ := by field_simp [hk.ne']; ring
      linarith
    rw [h0, zero_pow (by omega : D - 1 ≠ 0), mul_zero, zero_sub, neg_eq_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ hpos.ne')
  have h1 : c₁ = 0 := by
    have hx := hval_at 0
    rw [h2, zero_mul, sub_zero, mul_zero, add_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ (by positivity))
  exact ⟨h1, h2⟩

/-- Species universality of the 4-momentum coefficient `b`: if `b₁ - b₂` is orthogonal to all
boosted momentum transfers `A · (p₁ - p₁'(u))`, then `b₁ = b₂`. -/
private lemma eq_of_minkDot_transfer_zero {m₁ k : ℝ} (hk : 0 < k) {b₁ b₂ : Momentum}
    (hdot : ∀ (A : SL2C), ∀ u ∈ UnitSphere2,
      minkDot (b₁ - b₂) (sl2Act A (cmInUnequal₁ m₁ k - cmOutUnequal₁ m₁ k u)) = 0) :
    b₁ = b₂ := by
  have hk_ne : k ≠ 0 := hk.ne'
  have h3 : b₁ 3 - b₂ 3 = 0 := by
    have h := hdot 1 (-e3Dir) (neg_mem_unitSphere2 e3Dir_mem_unitSphere2)
    rw [sl2Act_one] at h
    simp only [cmInUnequal₁, cmOutUnequal₁, cmMomentum, e3Dir, minkDot,
      Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    have h' : -(2 * k) * (b₁ 3 - b₂ 3) = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left (by linarith)
  have h1 : b₁ 1 - b₂ 1 = 0 := by
    have h := hdot 1 e1Dir e1Dir_mem_unitSphere2
    rw [sl2Act_one] at h
    simp only [cmInUnequal₁, cmOutUnequal₁, cmMomentum, e3Dir, e1Dir, minkDot,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [h3] at h
    have h' : k * (b₁ 1 - b₂ 1) = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left hk_ne
  have h2 : b₁ 2 - b₂ 2 = 0 := by
    have h := hdot 1 e2Dir e2Dir_mem_unitSphere2
    rw [sl2Act_one] at h
    simp only [cmInUnequal₁, cmOutUnequal₁, cmMomentum, e3Dir, e2Dir, minkDot,
      Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [h3] at h
    have h' : k * (b₁ 2 - b₂ 2) = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left hk_ne
  have h0 : b₁ 0 - b₂ 0 = 0 := by
    have h := hdot (boostZ 2 (by norm_num)) (-e3Dir) (neg_mem_unitSphere2 e3Dir_mem_unitSphere2)
    rw [boostZ_act] at h
    simp only [cmInUnequal₁, cmOutUnequal₁, cmMomentum, e3Dir, minkDot,
      Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    rw [h3] at h
    have h' : (3 / 2 : ℝ) * k * (b₁ 0 - b₂ 0) = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left (by positivity)
  ext i; fin_cases i <;> (dsimp; linarith)

/-- Taking the `t → ∞` boost limit of an additive conservation identity for two polynomials. -/
private lemma boost_limit_sum_eq {D : ℕ} (R : SL2C) (Q₁ Q₂ : MvPolynomial (Fin 4) ℝ)
    (hQ₁ : Q₁.totalDegree ≤ D) (hQ₂ : Q₂.totalDegree ≤ D)
    (p₁ p₂ p₁' p₂' : Momentum)
    (hcons : ∀ (t : ℝ) (ht : 0 < t),
      MvPolynomial.eval (sl2Act (R * boostZ t ht) p₁) Q₁ +
        MvPolynomial.eval (sl2Act (R * boostZ t ht) p₂) Q₂ =
      MvPolynomial.eval (sl2Act (R * boostZ t ht) p₁') Q₁ +
        MvPolynomial.eval (sl2Act (R * boostZ t ht) p₂') Q₂) :
    ((p₁' 0 + p₁' 3) / 2) ^ D *
        MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q₁) +
      ((p₂' 0 + p₂' 3) / 2) ^ D *
        MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q₂) =
    ((p₁ 0 + p₁ 3) / 2) ^ D *
        MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q₁) +
      ((p₂ 0 + p₂ 3) / 2) ^ D *
        MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q₂) := by
  have hL := (tendsto_boost_eval (D := D) R p₁ Q₁ hQ₁).add (tendsto_boost_eval (D := D) R p₂ Q₂ hQ₂)
  have hR := (tendsto_boost_eval (D := D) R p₁' Q₁ hQ₁).add (tendsto_boost_eval (D := D) R p₂' Q₂ hQ₂)
  have hEq : (fun t : ℝ =>
        (if ht : 0 < t then (t ^ D)⁻¹ * MvPolynomial.eval (sl2Act (R * boostZ t ht) p₁) Q₁ else 0) +
        (if ht : 0 < t then (t ^ D)⁻¹ * MvPolynomial.eval (sl2Act (R * boostZ t ht) p₂) Q₂ else 0)) =
      (fun t : ℝ =>
        (if ht : 0 < t then (t ^ D)⁻¹ * MvPolynomial.eval (sl2Act (R * boostZ t ht) p₁') Q₁ else 0) +
        (if ht : 0 < t then (t ^ D)⁻¹ * MvPolynomial.eval (sl2Act (R * boostZ t ht) p₂') Q₂ else 0)) := by
    ext t
    by_cases ht : 0 < t
    · simp only [dif_pos ht, ← mul_add, hcons t ht]
    · simp [dif_neg ht]
  rw [hEq] at hL
  exact tendsto_nhds_unique hR hL

/-! ### Section 3: Main Polynomial 2 → 2 Conservation Rigidity Theorems -/

/-- **Unequal-Mass 2 → 2 Polynomial Conservation Rigidity:** If `P₁, P₂ : MvPolynomial (Fin 4) ℝ`
satisfy boosted 2 → 2 elastic conservation `Q₁(A · p₁) + Q₂(A · p₂) = Q₁(A · p₁'(u)) + Q₂(A · p₂'(u))`
for all `A ∈ SL(2, ℂ)` and all `u` in a nonempty open subset `U ⊆ S²` at a fixed `k > 0` (`m₁, m₂ > 0`),
then BOTH `Q₁` and `Q₂` are affine on their mass shells with the **same** 4-momentum vector `b`. -/
theorem poly_charge_2to2_rigidity_unequal {m₁ m₂ k : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    (P₁ P₂ : MvPolynomial (Fin 4) ℝ)
    (hcons : ∀ (A : SL2C), ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmInUnequal₁ m₁ k)) P₁ +
        MvPolynomial.eval (sl2Act A (cmInUnequal₂ m₂ k)) P₂ =
      MvPolynomial.eval (sl2Act A (cmOutUnequal₁ m₁ k u.1)) P₁ +
        MvPolynomial.eval (sl2Act A (cmOutUnequal₂ m₂ k u.1)) P₂) :
    ∃ (a₁ a₂ : ℝ) (b : Momentum),
      (∀ p ∈ MassShell m₁, MvPolynomial.eval p P₁ = a₁ + minkDot b p) ∧
      (∀ p ∈ MassShell m₂, MvPolynomial.eval p P₂ = a₂ + minkDot b p) := by
  have hall := fun A => conservation_extend_sphere2 hU hne P₁ P₂ A (hcons A)
  set Q₁ := canonicalPoly m₁ P₁
  set Q₂ := canonicalPoly m₂ P₂
  set D := max Q₁.totalDegree Q₂.totalDegree
  have hD_le1 : D ≤ 1 := by
    by_contra hgt
    have hD2 : 2 ≤ D := by omega
    have hvan : ∀ R : SL2C,
        MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q₁) = 0 ∧
        MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q₂) = 0 := by
      intro R
      set c₁ := MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q₁)
      set c₂ := MvPolynomial.eval (sl2Act R masslessRep) (MvPolynomial.homogeneousComponent D Q₂)
      let constVal : ℝ :=
        ((cmEnergy m₁ k + k) / 2) ^ D * c₁ + ((cmEnergy m₂ k - k) / 2) ^ D * c₂
      refine coeff_eq_zero_of_boost_const hD2 (cmEnergy_pos hm₁ k) (cmEnergy_pos hm₂ k) hk
        (constVal := constVal) fun s hs => ?_
      let u : Fin 3 → ℝ := ![Real.sqrt (1 - s ^ 2), 0, s]
      have hu : u ∈ UnitSphere2 := by
        have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        change (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1
        simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Real.sq_sqrt h1s]; ring
      have hlim := boost_limit_sum_eq (D := D) R Q₁ Q₂ (le_max_left _ _) (le_max_right _ _)
        (cmInUnequal₁ m₁ k) (cmInUnequal₂ m₂ k) (cmOutUnequal₁ m₁ k u) (cmOutUnequal₂ m₂ k u)
        fun t ht => by
          obtain ⟨h1, h2, h3, h4⟩ := boosted_cmPairUnequal_onShell (R * boostZ t ht) hm₁ hm₂ k hu
          rw [eval_canonicalPoly_eq P₁ h1, eval_canonicalPoly_eq P₂ h2,
            eval_canonicalPoly_eq P₁ h3, eval_canonicalPoly_eq P₂ h4]
          exact hall (R * boostZ t ht) u hu
      simp only [cmInUnequal₁, cmInUnequal₂, cmOutUnequal₁, cmOutUnequal₂, cmMomentum,
        e3Dir, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.neg_apply, mul_one, mul_neg] at hlim
      simpa [c₁, c₂, constVal, sub_eq_add_neg] using hlim
    have hH1 : MvPolynomial.homogeneousComponent D Q₁ = 0 :=
      canonical_homogeneous_eq_zero_of_vanish_futureLightCone hD2 P₁ (fun R => (hvan R).1)
    have hH2 : MvPolynomial.homogeneousComponent D Q₂ = 0 :=
      canonical_homogeneous_eq_zero_of_vanish_futureLightCone hD2 P₂ (fun R => (hvan R).2)
    rcases le_total Q₁.totalDegree Q₂.totalDegree with hle | hle
    · rw [show D = Q₂.totalDegree from max_eq_right hle] at hH2
      exact homogeneousComponent_totalDegree_ne_zero (by omega) hH2
    · rw [show D = Q₁.totalDegree from max_eq_left hle] at hH1
      exact homogeneousComponent_totalDegree_ne_zero (by omega) hH1
  obtain ⟨a₁, b₁, hb₁⟩ := eval_eq_affine_of_totalDegree_le_one Q₁ (le_trans (le_max_left _ _) hD_le1)
  obtain ⟨a₂, b₂, hb₂⟩ := eval_eq_affine_of_totalDegree_le_one Q₂ (le_trans (le_max_right _ _) hD_le1)
  have hP₁ : ∀ p ∈ MassShell m₁, MvPolynomial.eval p P₁ = a₁ + minkDot b₁ p := fun p hp => by
    rw [← eval_canonicalPoly_eq P₁ hp]; exact hb₁ p
  have hP₂ : ∀ p ∈ MassShell m₂, MvPolynomial.eval p P₂ = a₂ + minkDot b₂ p := fun p hp => by
    rw [← eval_canonicalPoly_eq P₂ hp]; exact hb₂ p
  have hb_eq : b₁ = b₂ := eq_of_minkDot_transfer_zero hk fun A u hu => by
    obtain ⟨h1, h2, h3, h4⟩ := boosted_cmPairUnequal_onShell A hm₁ hm₂ k hu
    have hc := hall A u hu
    rw [hP₁ _ h1, hP₂ _ h2, hP₁ _ h3, hP₂ _ h4] at hc
    have hmom := boosted_cmPairUnequal_momentum_conserved A m₁ m₂ k u
    have hdiff : sl2Act A (cmOutUnequal₂ m₂ k u) - sl2Act A (cmInUnequal₂ m₂ k) =
        sl2Act A (cmInUnequal₁ m₁ k) - sl2Act A (cmOutUnequal₁ m₁ k u) := by
      ext i; have hi := congr_fun hmom i; simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
    have hsub : sl2Act A (cmInUnequal₁ m₁ k - cmOutUnequal₁ m₁ k u) =
        sl2Act A (cmInUnequal₁ m₁ k) - sl2Act A (cmOutUnequal₁ m₁ k u) := by
      rw [sub_eq_add_neg, sl2Act_add, sl2Act_neg, ← sub_eq_add_neg]
    rw [hsub]
    have hdot1 : minkDot b₁ (sl2Act A (cmInUnequal₁ m₁ k) - sl2Act A (cmOutUnequal₁ m₁ k u)) =
        minkDot b₂ (sl2Act A (cmOutUnequal₂ m₂ k u) - sl2Act A (cmInUnequal₂ m₂ k)) := by
      rw [minkDot_sub_right, minkDot_sub_right]; linarith
    rw [hdiff] at hdot1
    simp only [minkDot, Pi.sub_apply] at hdot1 ⊢; linarith
  exact ⟨a₁, a₂, b₁, hP₁, fun p hp => by rw [hP₂ p hp, hb_eq]⟩

/-- **Equal-Mass 2 → 2 Polynomial Conservation Rigidity (Fixed CM Momentum):** Any real polynomial
momentum charge `P : MvPolynomial (Fin 4) ℝ` conserved on boosted 2 → 2 elastic scattering pairs
for all `A ∈ SL(2, ℂ)` and all `u` in a nonempty open subset `U ⊆ S²` at a fixed `k > 0` (`m > 0`)
agrees on the entire mass shell `MassShell m` with an affine function `a + minkDot b p`. -/
theorem poly_charge_2to2_rigidity_fixed_k {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    (P : MvPolynomial (Fin 4) ℝ)
    (hcons : ∀ (A : SL2C), ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmIn₁ m k)) P + MvPolynomial.eval (sl2Act A (cmIn₂ m k)) P =
      MvPolynomial.eval (sl2Act A (cmOut₁ m k u.1)) P + MvPolynomial.eval (sl2Act A (cmOut₂ m k u.1)) P) :
    ∃ (a : ℝ) (b : Momentum), ∀ p ∈ MassShell m, MvPolynomial.eval p P = a + minkDot b p := by
  obtain ⟨a₁, _, b, hP₁, _⟩ := poly_charge_2to2_rigidity_unequal hm hm hk hU hne P P hcons
  exact ⟨a₁, b, hP₁⟩

/-- **Equal-Mass 2 → 2 Polynomial Conservation Rigidity (Open Energy Interval):** Any real
polynomial momentum charge `P : MvPolynomial (Fin 4) ℝ` conserved on boosted 2 → 2 elastic
scattering pairs across an open interval `k ∈ (k₁, k₂)` (`0 ≤ k₁ < k₂`) and a nonempty open
scattering-angle neighborhood `U ⊆ S²` agrees on `MassShell m` (`m > 0`) with `a + minkDot b p`. -/
theorem poly_charge_2to2_rigidity {m k₁ k₂ : ℝ} (hm : 0 < m) (hk₁ : 0 ≤ k₁) (hk12 : k₁ < k₂)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    (P : MvPolynomial (Fin 4) ℝ)
    (hcons : ∀ (A : SL2C), ∀ k ∈ Set.Ioo k₁ k₂, ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmIn₁ m k)) P + MvPolynomial.eval (sl2Act A (cmIn₂ m k)) P =
      MvPolynomial.eval (sl2Act A (cmOut₁ m k u.1)) P + MvPolynomial.eval (sl2Act A (cmOut₂ m k u.1)) P) :
    ∃ (a : ℝ) (b : Momentum), ∀ p ∈ MassShell m, MvPolynomial.eval p P = a + minkDot b p := by
  let k₀ : ℝ := (k₁ + k₂) / 2
  have hk₀_pos : 0 < k₀ := by dsimp [k₀]; linarith
  have hk₀_mem : k₀ ∈ Set.Ioo k₁ k₂ := ⟨by dsimp [k₀]; linarith, by dsimp [k₀]; linarith⟩
  exact poly_charge_2to2_rigidity_fixed_k hm hk₀_pos hU hne P (fun A u hu => hcons A k₀ hk₀_mem u hu)

end

end SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering
