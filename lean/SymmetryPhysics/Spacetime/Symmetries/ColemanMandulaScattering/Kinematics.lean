/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.Orbits

/-!
# Center-of-Mass 2 → 2 Elastic Scattering Kinematics in 3 + 1 Dimensions

This module sets up the kinematic foundation for the **kinematic 2 → 2 elastic scattering rigidity
step** of the Coleman–Mandula theorem (restricting additive polynomial momentum charges to affine
functions of 4-momentum; it does not formalize the full analytic S-matrix Coleman–Mandula theorem).

1. **Future Mass Shell and 2-Sphere of Unit Directions:** `MassShell m`, `UnitSphere2`, standard directions
   `e1S2`, `e2S2`, `e3S2`, and basic `minkDot` / `sl2Act` linearity and mass-shell invariance.
2. **Explicit `SL(2, ℂ)` Longitudinal Boost (`boostZ`):** Exact action of `diag(√t, (√t)⁻¹)` on
   4-momenta and its light-cone decomposition `t • v₊ + w + t⁻¹ • v₋`.
3. **Center-of-Mass 2 → 2 Elastic Scattering Pairs:** Equal-mass (`m > 0`) and unequal-mass
   (`m₁, m₂ > 0`) parameterizations `cmMomentum`, `cmIn₁`, `cmIn₂`, `cmOut₁`, `cmOut₂` over
   `u ∈ UnitSphere2`, with exact on-shell conditions (`cmPair_onShell`, `cmPairUnequal_onShell`)
   and exact 4-momentum conservation (`cmPair_momentum_conserved`, `cmPairUnequal_momentum_conserved`),
   including arbitrary `SL(2, ℂ)` boosts.
-/

namespace SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering

open SymmetryPhysics.Spacetime.Wigner
open Complex Matrix
open scoped Matrix

noncomputable section

/-! ### Section 1: Future Mass Shell, 2-Sphere of Unit Directions, and `SL(2, ℂ)` Linearity -/

/-- The future mass shell `H_m⁺ = { p ∈ ℝ^{1,3} | p₀ > 0 ∧ p² = m² }`. -/
def MassShell (m : ℝ) : Set Momentum :=
  { p | 0 < p 0 ∧ minkNormSq p = m ^ 2 }

/-- The unit 2-sphere `S² ⊂ ℝ³` of spatial scattering directions. -/
def UnitSphere2 : Set (Fin 3 → ℝ) :=
  { u | u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 }

/-- Standard orthonormal basis directions `e₁, e₂, e₃ ∈ S²`. -/
def e1Dir : Fin 3 → ℝ := ![1, 0, 0]
def e2Dir : Fin 3 → ℝ := ![0, 1, 0]
def e3Dir : Fin 3 → ℝ := ![0, 0, 1]

lemma e1Dir_mem_unitSphere2 : e1Dir ∈ UnitSphere2 := by
  simp [UnitSphere2, e1Dir]

lemma e2Dir_mem_unitSphere2 : e2Dir ∈ UnitSphere2 := by
  simp [UnitSphere2, e2Dir]

lemma e3Dir_mem_unitSphere2 : e3Dir ∈ UnitSphere2 := by
  simp [UnitSphere2, e3Dir]

lemma neg_mem_unitSphere2 {u : Fin 3 → ℝ} (hu : u ∈ UnitSphere2) : -u ∈ UnitSphere2 := by
  simpa [UnitSphere2] using hu

lemma minkDot_symm (p q : Momentum) : minkDot p q = minkDot q p := by
  unfold minkDot; ring

lemma minkDot_add_right (b p q : Momentum) :
    minkDot b (p + q) = minkDot b p + minkDot b q := by
  simp only [minkDot, Pi.add_apply]; ring

lemma minkDot_sub_right (b p q : Momentum) :
    minkDot b (p - q) = minkDot b p - minkDot b q := by
  simp only [minkDot, Pi.sub_apply]; ring

lemma minkDot_smul_right (b : Momentum) (c : ℝ) (p : Momentum) :
    minkDot b (c • p) = c * minkDot b p := by
  simp only [minkDot, Pi.smul_apply, smul_eq_mul]; ring

lemma massiveRep_mem_massShell {m : ℝ} (hm : 0 < m) : massiveRep m ∈ MassShell m := by
  refine ⟨by simp [massiveRep, hm], ?_⟩
  simp [minkNormSq_eq, massiveRep]

lemma sl2Act_add (A : SL2C) (p q : Momentum) :
    sl2Act A (p + q) = sl2Act A p + sl2Act A q :=
  pauliMat_injective (by
    rw [pauliMat_add, pauliMat_sl2Act, pauliMat_sl2Act, pauliMat_sl2Act,
      pauliMat_add, Matrix.mul_add, Matrix.add_mul])

lemma sl2Act_smul (A : SL2C) (c : ℝ) (p : Momentum) :
    sl2Act A (c • p) = c • sl2Act A p :=
  pauliMat_injective (by
    rw [pauliMat_smul, pauliMat_sl2Act, pauliMat_sl2Act, pauliMat_smul,
      Matrix.mul_smul, Matrix.smul_mul])

lemma sl2Act_mem_massShell (A : SL2C) {m : ℝ} {p : Momentum} (hp : p ∈ MassShell m) :
    sl2Act A p ∈ MassShell m := by
  refine ⟨sl2Act_preserves_future_causal A ?_ hp.1, ?_⟩
  · rw [hp.2]; exact sq_nonneg m
  · rw [sl2Act_preserves_minkNormSq, hp.2]

/-! ### Section 2: Explicit `SL(2, ℂ)` Boost Along the Third Spatial Axis -/

/-- Explicit longitudinal Lorentz boost `diag(√t, (√t)⁻¹) ∈ SL(2, ℂ)` for `t > 0`. -/
def boostZ (t : ℝ) (ht : 0 < t) : SL2C :=
  ⟨!![((Real.sqrt t : ℝ) : ℂ), 0; 0, (((Real.sqrt t)⁻¹ : ℝ) : ℂ)], by
    rw [Matrix.det_fin_two]
    have hs : (Real.sqrt t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    simp [mul_inv_cancel₀ hs]⟩

/-- Opposite light-cone reference vector `(1, 0, 0, -1)`. -/
def antiMasslessRep : Momentum := ![1, 0, 0, -1]

/-- Transverse part `(0, p₁, p₂, 0)` of a 4-momentum `p`. -/
def transversePart (p : Momentum) : Momentum := ![0, p 1, p 2, 0]

/-- Coordinate formula for `boostZ t ht` acting on an arbitrary 4-momentum. -/
theorem boostZ_act (t : ℝ) (ht : 0 < t) (p : Momentum) :
    sl2Act (boostZ t ht) p =
      ![((t + t⁻¹) / 2) * p 0 + ((t - t⁻¹) / 2) * p 3,
        p 1,
        p 2,
        ((t - t⁻¹) / 2) * p 0 + ((t + t⁻¹) / 2) * p 3] := by
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hs_sq : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht.le
  have hsi_sq : ((Real.sqrt t)⁻¹ : ℂ) * ((Real.sqrt t)⁻¹ : ℂ) = (t⁻¹ : ℂ) := by
    have h1 : ((Real.sqrt t)⁻¹ : ℝ) * (Real.sqrt t)⁻¹ = t⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt ht.le]
    exact_mod_cast h1
  apply pauliMat_injective
  rw [pauliMat_sl2Act]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [boostZ, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · calc (Real.sqrt t : ℂ) * ((p 0 : ℂ) + (p 3 : ℂ)) * (Real.sqrt t : ℂ)
        = ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) * ((p 0 : ℂ) + (p 3 : ℂ)) := by ring
      _ = (t : ℂ) * ((p 0 : ℂ) + (p 3 : ℂ)) := by rw [hs_sq]
      _ = ((t : ℂ) + (t : ℂ)⁻¹) / 2 * (p 0 : ℂ) + ((t : ℂ) - (t : ℂ)⁻¹) / 2 * (p 3 : ℂ) +
            (((t : ℂ) - (t : ℂ)⁻¹) / 2 * (p 0 : ℂ) + ((t : ℂ) + (t : ℂ)⁻¹) / 2 * (p 3 : ℂ)) := by
          ring
  · calc (Real.sqrt t : ℂ) * ((p 1 : ℂ) - (p 2 : ℂ) * I) * (Real.sqrt t : ℂ)⁻¹
        = ((Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)⁻¹) * ((p 1 : ℂ) - (p 2 : ℂ) * I) := by ring
      _ = (p 1 : ℂ) - (p 2 : ℂ) * I := by rw [mul_inv_cancel₀ hs_ne, one_mul]
  · calc (Real.sqrt t : ℂ)⁻¹ * ((p 1 : ℂ) + (p 2 : ℂ) * I) * (Real.sqrt t : ℂ)
        = ((Real.sqrt t : ℂ)⁻¹ * (Real.sqrt t : ℂ)) * ((p 1 : ℂ) + (p 2 : ℂ) * I) := by ring
      _ = (p 1 : ℂ) + (p 2 : ℂ) * I := by rw [inv_mul_cancel₀ hs_ne, one_mul]
  · calc (Real.sqrt t : ℂ)⁻¹ * ((p 0 : ℂ) - (p 3 : ℂ)) * (Real.sqrt t : ℂ)⁻¹
        = (((Real.sqrt t : ℂ)⁻¹ * (Real.sqrt t : ℂ)⁻¹)) * ((p 0 : ℂ) - (p 3 : ℂ)) := by ring
      _ = (t⁻¹ : ℂ) * ((p 0 : ℂ) - (p 3 : ℂ)) := by rw [hsi_sq]
      _ = ((t : ℂ) + (t : ℂ)⁻¹) / 2 * (p 0 : ℂ) + ((t : ℂ) - (t : ℂ)⁻¹) / 2 * (p 3 : ℂ) -
            (((t : ℂ) - (t : ℂ)⁻¹) / 2 * (p 0 : ℂ) + ((t : ℂ) + (t : ℂ)⁻¹) / 2 * (p 3 : ℂ)) := by
          ring

/-- Light-cone decomposition of a longitudinal boost `boostZ t ht` acting on `p`. -/
theorem boostZ_act_decomp (t : ℝ) (ht : 0 < t) (p : Momentum) :
    sl2Act (boostZ t ht) p =
      (t * ((p 0 + p 3) / 2)) • masslessRep + transversePart p +
        (t⁻¹ * ((p 0 - p 3) / 2)) • antiMasslessRep := by
  rw [boostZ_act]
  ext i
  fin_cases i <;> simp [masslessRep, antiMasslessRep, transversePart] <;> ring

/-- Scaled light-cone decomposition for `R * boostZ t ht`, used for the `t → ∞` boost limit. -/
theorem sl2Act_mul_boostZ_scaled (R : SL2C) (t : ℝ) (ht : 0 < t) (p : Momentum) :
    t⁻¹ • sl2Act (R * boostZ t ht) p =
      ((p 0 + p 3) / 2) • sl2Act R masslessRep +
        t⁻¹ • sl2Act R (transversePart p) +
        (t ^ 2)⁻¹ • (((p 0 - p 3) / 2) • sl2Act R antiMasslessRep) := by
  have ht0 : t ≠ 0 := ht.ne'
  rw [sl2Act_mul, boostZ_act_decomp, sl2Act_add, sl2Act_add,
    sl2Act_smul, sl2Act_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : t⁻¹ * (t * ((p 0 + p 3) / 2)) = (p 0 + p 3) / 2 := by field_simp [ht0]
  have h2 : t⁻¹ * (t⁻¹ * ((p 0 - p 3) / 2)) = (t ^ 2)⁻¹ * ((p 0 - p 3) / 2) := by
    field_simp [ht0]
  rw [h1, h2]

/-! ### Section 3: Center-of-Mass 2 → 2 Elastic Scattering Kinematics (Equal & Unequal Mass) -/

/-- Relativistic on-shell energy `E(m, k) = √(m² + k²)`. -/
def cmEnergy (m k : ℝ) : ℝ := Real.sqrt (m ^ 2 + k ^ 2)

lemma cmEnergy_pos {m : ℝ} (hm : 0 < m) (k : ℝ) : 0 < cmEnergy m k := by
  unfold cmEnergy
  exact Real.sqrt_pos.mpr (by positivity)

lemma cmEnergy_sq (m k : ℝ) : cmEnergy m k ^ 2 = m ^ 2 + k ^ 2 := by
  unfold cmEnergy
  exact Real.sq_sqrt (by positivity)

lemma cmEnergy_gt_k {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : k < cmEnergy m k := by
  have h1 : k ^ 2 < cmEnergy m k ^ 2 := by
    rw [cmEnergy_sq]
    nlinarith
  nlinarith [cmEnergy_pos hm k, sq_nonneg (cmEnergy m k - k)]

/-- Center-of-mass 4-momentum `(√(m² + k²), k u₁, k u₂, k u₃)` along spatial direction `u`. -/
def cmMomentum (m k : ℝ) (u : Fin 3 → ℝ) : Momentum :=
  ![cmEnergy m k, k * u 0, k * u 1, k * u 2]

/-- Incoming and outgoing center-of-mass 4-momenta for equal-mass 2 → 2 elastic scattering. -/
def cmIn₁ (m k : ℝ) : Momentum := cmMomentum m k e3Dir
def cmIn₂ (m k : ℝ) : Momentum := cmMomentum m k (-e3Dir)
def cmOut₁ (m k : ℝ) (u : Fin 3 → ℝ) : Momentum := cmMomentum m k u
def cmOut₂ (m k : ℝ) (u : Fin 3 → ℝ) : Momentum := cmMomentum m k (-u)

/-- Incoming and outgoing center-of-mass 4-momenta for unequal-mass (`m₁, m₂`) 2 → 2 elastic scattering. -/
def cmInUnequal₁ (m₁ k : ℝ) : Momentum := cmMomentum m₁ k e3Dir
def cmInUnequal₂ (m₂ k : ℝ) : Momentum := cmMomentum m₂ k (-e3Dir)
def cmOutUnequal₁ (m₁ k : ℝ) (u : Fin 3 → ℝ) : Momentum := cmMomentum m₁ k u
def cmOutUnequal₂ (m₂ k : ℝ) (u : Fin 3 → ℝ) : Momentum := cmMomentum m₂ k (-u)

/-- Every `cmMomentum m k u` with `m > 0` and `u ∈ S²` lies on the future mass shell `H_m⁺`. -/
theorem cmMomentum_onShell {m : ℝ} (hm : 0 < m) (k : ℝ) {u : Fin 3 → ℝ} (hu : u ∈ UnitSphere2) :
    cmMomentum m k u ∈ MassShell m := by
  refine ⟨by simpa [cmMomentum] using cmEnergy_pos hm k, ?_⟩
  rw [minkNormSq_eq]
  simp only [cmMomentum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : cmEnergy m k ^ 2 = m ^ 2 + k ^ 2 := cmEnergy_sq m k
  have hu' : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := hu
  nlinarith

/-- On-shell verification for all four equal-mass CM momenta `(p₁, p₂, p₁'(u), p₂'(u))`. -/
theorem cmPair_onShell {m : ℝ} (hm : 0 < m) (k : ℝ) {u : Fin 3 → ℝ} (hu : u ∈ UnitSphere2) :
    cmIn₁ m k ∈ MassShell m ∧ cmIn₂ m k ∈ MassShell m ∧
      cmOut₁ m k u ∈ MassShell m ∧ cmOut₂ m k u ∈ MassShell m :=
  ⟨cmMomentum_onShell hm k e3Dir_mem_unitSphere2,
   cmMomentum_onShell hm k (neg_mem_unitSphere2 e3Dir_mem_unitSphere2),
   cmMomentum_onShell hm k hu,
   cmMomentum_onShell hm k (neg_mem_unitSphere2 hu)⟩

/-- Exact 4-momentum conservation `p₁ + p₂ = p₁'(u) + p₂'(u)` in equal-mass CM 2 → 2 scattering. -/
theorem cmPair_momentum_conserved (m k : ℝ) (u : Fin 3 → ℝ) :
    cmIn₁ m k + cmIn₂ m k = cmOut₁ m k u + cmOut₂ m k u := by
  ext i
  fin_cases i <;> simp [cmIn₁, cmIn₂, cmOut₁, cmOut₂, cmMomentum, e3Dir]

/-- On-shell verification for all four unequal-mass CM momenta `(p₁, p₂, p₁'(u), p₂'(u))`. -/
theorem cmPairUnequal_onShell {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (k : ℝ)
    {u : Fin 3 → ℝ} (hu : u ∈ UnitSphere2) :
    cmInUnequal₁ m₁ k ∈ MassShell m₁ ∧ cmInUnequal₂ m₂ k ∈ MassShell m₂ ∧
      cmOutUnequal₁ m₁ k u ∈ MassShell m₁ ∧ cmOutUnequal₂ m₂ k u ∈ MassShell m₂ :=
  ⟨cmMomentum_onShell hm₁ k e3Dir_mem_unitSphere2,
   cmMomentum_onShell hm₂ k (neg_mem_unitSphere2 e3Dir_mem_unitSphere2),
   cmMomentum_onShell hm₁ k hu,
   cmMomentum_onShell hm₂ k (neg_mem_unitSphere2 hu)⟩

/-- Exact 4-momentum conservation `p₁ + p₂ = p₁'(u) + p₂'(u)` in unequal-mass CM 2 → 2 scattering. -/
theorem cmPairUnequal_momentum_conserved (m₁ m₂ k : ℝ) (u : Fin 3 → ℝ) :
    cmInUnequal₁ m₁ k + cmInUnequal₂ m₂ k = cmOutUnequal₁ m₁ k u + cmOutUnequal₂ m₂ k u := by
  ext i
  fin_cases i <;> simp [cmInUnequal₁, cmInUnequal₂, cmOutUnequal₁, cmOutUnequal₂, cmMomentum, e3Dir]

/-- Lorentz-boosted equal-mass CM 2 → 2 pairs remain on-shell for all `A ∈ SL(2, ℂ)`. -/
theorem boosted_cmPair_onShell (A : SL2C) {m : ℝ} (hm : 0 < m) (k : ℝ)
    {u : Fin 3 → ℝ} (hu : u ∈ UnitSphere2) :
    sl2Act A (cmIn₁ m k) ∈ MassShell m ∧ sl2Act A (cmIn₂ m k) ∈ MassShell m ∧
      sl2Act A (cmOut₁ m k u) ∈ MassShell m ∧ sl2Act A (cmOut₂ m k u) ∈ MassShell m := by
  obtain ⟨h1, h2, h3, h4⟩ := cmPair_onShell hm k hu
  exact ⟨sl2Act_mem_massShell A h1, sl2Act_mem_massShell A h2,
    sl2Act_mem_massShell A h3, sl2Act_mem_massShell A h4⟩

/-- Lorentz-boosted equal-mass CM 2 → 2 pairs preserve 4-momentum conservation. -/
theorem boosted_cmPair_momentum_conserved (A : SL2C) (m k : ℝ) (u : Fin 3 → ℝ) :
    sl2Act A (cmIn₁ m k) + sl2Act A (cmIn₂ m k) =
      sl2Act A (cmOut₁ m k u) + sl2Act A (cmOut₂ m k u) := by
  rw [← sl2Act_add, ← sl2Act_add, cmPair_momentum_conserved]

/-- Lorentz-boosted unequal-mass CM 2 → 2 pairs remain on-shell for all `A ∈ SL(2, ℂ)`. -/
theorem boosted_cmPairUnequal_onShell (A : SL2C) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (k : ℝ) {u : Fin 3 → ℝ} (hu : u ∈ UnitSphere2) :
    sl2Act A (cmInUnequal₁ m₁ k) ∈ MassShell m₁ ∧ sl2Act A (cmInUnequal₂ m₂ k) ∈ MassShell m₂ ∧
      sl2Act A (cmOutUnequal₁ m₁ k u) ∈ MassShell m₁ ∧
      sl2Act A (cmOutUnequal₂ m₂ k u) ∈ MassShell m₂ := by
  obtain ⟨h1, h2, h3, h4⟩ := cmPairUnequal_onShell hm₁ hm₂ k hu
  exact ⟨sl2Act_mem_massShell A h1, sl2Act_mem_massShell A h2,
    sl2Act_mem_massShell A h3, sl2Act_mem_massShell A h4⟩

/-- Lorentz-boosted unequal-mass CM 2 → 2 pairs preserve 4-momentum conservation. -/
theorem boosted_cmPairUnequal_momentum_conserved (A : SL2C) (m₁ m₂ k : ℝ) (u : Fin 3 → ℝ) :
    sl2Act A (cmInUnequal₁ m₁ k) + sl2Act A (cmInUnequal₂ m₂ k) =
      sl2Act A (cmOutUnequal₁ m₁ k u) + sl2Act A (cmOutUnequal₂ m₂ k u) := by
  rw [← sl2Act_add, ← sl2Act_add, cmPairUnequal_momentum_conserved]

end

end SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering
