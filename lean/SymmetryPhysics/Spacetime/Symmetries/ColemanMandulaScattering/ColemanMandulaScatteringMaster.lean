/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.Kinematics
import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.SphereZariski
import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.MassShellNormalForm
import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.PolynomialRigidity
import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.HomogeneousCharges
import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.TensorCharges
import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.SMatrixBridgeAndSanity

/-!
# Kinematic 2 → 2 Elastic Scattering Rigidity Step of Coleman–Mandula (Master Module)

This master module transitively imports and exports the complete **kinematic 2 → 2 elastic
scattering rigidity step** of the Coleman–Mandula theorem in `3 + 1` dimensions, stated together
with the algebraic last step in `ColemanMandulaAlgebra.lean`.

**Explicit Scope:** This formalization establishes the kinematic rigidity of additive polynomial
momentum charges under 2 → 2 elastic scattering in `3 + 1` dimensions (showing that conservation on
a nonempty open set of boosted elastic scattering angles forces every polynomial charge to be affine
`a + b · p` on the mass shell `H_m⁺`, eliminates all traceless symmetric rank-`n` (`n ≥ 2`) tensor
charges, fixes the conserved polynomial charge space to dimension `5 = 1 + 4`, and states this
result alongside the independent Lie-algebraic direct-product theorem for massive Lorentz-invariant
internal symmetries sharing the mass parameter `m > 0`). It does **not** formalize the full
analytic S-matrix Coleman–Mandula theorem (which additionally derives additivity from cluster
decomposition and excludes non-polynomial / analytic-S-matrix loopholes).

## Exported Architecture
- `Kinematics.lean`: 4D CM 2 → 2 equal- and unequal-mass kinematics, `SL(2, ℂ)` boosts `boostZ`.
- `SphereZariski.lean`: Open-box, future-timelike-cone, and `S²` Zariski density via stereographic
  projection.
- `MassShellNormalForm.lean`: Canonical normal form `A(p⃗) + p₀ B(p⃗)` on `MassShell m`, homogeneous
  boost asymptotics, light-cone parity vanishing, and affine uniqueness.
- `PolynomialRigidity.lean`: `poly_charge_2to2_rigidity_unequal` (species-universal `b`),
  `poly_charge_2to2_rigidity_fixed_k`, and `poly_charge_2to2_rigidity`.
- `TensorCharges.lean`: Pure-trace classification of homogeneous degree-`n` (`n ≥ 2`) conserved
  polynomials and unconditional vanishing `symmetric_traceless_tensor_charge_eq_zero` of traceless
  symmetric rank-`n` Lorentz tensor charges.
- `SMatrixBridgeAndSanity.lean`: S-matrix intertwining theorem `smatrix_commuting_poly_charge_affine`,
  5D charge-space isomorphism `conservedPolyChargesEquiv`, combined kinematic/algebraic summary
  `kinematic_algebraic_coleman_mandula_bridge`, and four sharp sanity checks / counterexamples
  (positive affine + s-wave witness, `1 + 1`D loophole, forward/backward loophole, and fixed
  unboosted CM-frame loophole).
-/

namespace SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering

open SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open MvPolynomial

noncomputable section

/-- **Master Summary Theorem (Kinematic 2 → 2 Elastic Scattering Rigidity Step of Coleman–Mandula):**
Combines:
1. Exact 4D CM 2 → 2 on-shell conditions and 4-momentum conservation (equal and unequal mass);
2. Unequal-mass and equal-mass polynomial conservation rigidity (`Q(p) = a + minkDot b p` on
   `MassShell m`, with species-universal 4-momentum coefficient `b`);
3. Unconditional vanishing of symmetric `η`-traceless rank-`n` (`n ≥ 2`) tensor charges;
4. Exact 5D classification `dim_ℝ (ConservedPolyCharges m k U) = 5` and S-matrix operator bridge;
5. All four sharp sanity checks and counterexamples (positive affine + s-wave witness, `1 + 1`D
   integrability loophole, forward/backward scattering loophole, and fixed unboosted CM-frame
   `Q(p) = p₀²` loophole). -/
theorem coleman_mandula_2to2_kinematic_rigidity_master :
    -- 1. 4D CM 2 → 2 kinematics (equal & unequal mass, boosted on-shell & conserved)
    (∀ (A : SL2C) (m₁ m₂ k : ℝ), 0 < m₁ → 0 < m₂ → ∀ u ∈ UnitSphere2,
      sl2Act A (cmInUnequal₁ m₁ k) ∈ MassShell m₁ ∧
      sl2Act A (cmInUnequal₂ m₂ k) ∈ MassShell m₂ ∧
      sl2Act A (cmOutUnequal₁ m₁ k u) ∈ MassShell m₁ ∧
      sl2Act A (cmOutUnequal₂ m₂ k u) ∈ MassShell m₂ ∧
      sl2Act A (cmInUnequal₁ m₁ k) + sl2Act A (cmInUnequal₂ m₂ k) =
        sl2Act A (cmOutUnequal₁ m₁ k u) + sl2Act A (cmOutUnequal₂ m₂ k u)) ∧
    -- 2. Polynomial 2 → 2 conservation rigidity (unequal mass with universal 4-momentum coeff)
    (∀ (m₁ m₂ k : ℝ), 0 < m₁ → 0 < m₂ → 0 < k →
      ∀ (U : Set UnitSphere2), IsOpen U → U.Nonempty →
      ∀ (P₁ P₂ : MvPolynomial (Fin 4) ℝ),
      (∀ (A : SL2C), ∀ u ∈ U,
        MvPolynomial.eval (sl2Act A (cmInUnequal₁ m₁ k)) P₁ +
          MvPolynomial.eval (sl2Act A (cmInUnequal₂ m₂ k)) P₂ =
        MvPolynomial.eval (sl2Act A (cmOutUnequal₁ m₁ k u.1)) P₁ +
          MvPolynomial.eval (sl2Act A (cmOutUnequal₂ m₂ k u.1)) P₂) →
      ∃ (a₁ a₂ : ℝ) (b : Momentum),
        (∀ p ∈ MassShell m₁, MvPolynomial.eval p P₁ = a₁ + minkDot b p) ∧
        (∀ p ∈ MassShell m₂, MvPolynomial.eval p P₂ = a₂ + minkDot b p)) ∧
    -- 3. Traceless symmetric rank-(n + 2) tensor charges vanish identically
    (∀ (m k : ℝ), 0 < m → 0 < k →
      ∀ (U : Set UnitSphere2), IsOpen U → U.Nonempty →
      ∀ (n : ℕ) (T : (Fin (n + 2) → Fin 4) → ℝ),
      IsSymmetricTensor T → IsEtaTraceless T →
      (∀ (A : SL2C), ∀ u ∈ U,
        tensorCharge T (sl2Act A (cmIn₁ m k)) + tensorCharge T (sl2Act A (cmIn₂ m k)) =
        tensorCharge T (sl2Act A (cmOut₁ m k u.1)) + tensorCharge T (sl2Act A (cmOut₂ m k u.1))) →
      tensorPoly T = 0 ∧ ∀ p : Momentum, tensorCharge T p = 0) ∧
    -- 4. Exact 5D conserved polynomial charge space and S-matrix operator bridge
    (∀ (m k : ℝ), 0 < m → 0 < k →
      ∀ (U : Set UnitSphere2), IsOpen U → U.Nonempty →
      Module.finrank ℝ (ConservedPolyCharges m k U) = 5) ∧
    (∀ (m k₁ k₂ : ℝ), 0 < m → 0 ≤ k₁ → k₁ < k₂ →
      ∀ (U : Set UnitSphere2), IsOpen U → U.Nonempty →
      ∀ (T : Momentum → Momentum → Momentum → Momentum → ℂ),
      (∀ (A : SL2C), ∀ k ∈ Set.Ioo k₁ k₂, ∀ u ∈ U,
        T (sl2Act A (cmIn₁ m k)) (sl2Act A (cmIn₂ m k))
          (sl2Act A (cmOut₁ m k u.1)) (sl2Act A (cmOut₂ m k u.1)) ≠ 0) →
      ∀ (P : MvPolynomial (Fin 4) ℝ),
      (∀ p₁ p₂ p₁' p₂' : Momentum,
        p₁ ∈ MassShell m → p₂ ∈ MassShell m → p₁' ∈ MassShell m → p₂' ∈ MassShell m →
        p₁ + p₂ = p₁' + p₂' →
        ((MvPolynomial.eval p₁ P + MvPolynomial.eval p₂ P -
          MvPolynomial.eval p₁' P - MvPolynomial.eval p₂' P : ℝ) : ℂ) * T p₁ p₂ p₁' p₂' = 0) →
      ∃! ab : ℝ × Momentum, ∀ p ∈ MassShell m, MvPolynomial.eval p P = ab.1 + minkDot ab.2 p) ∧
    -- 5. Four sharp sanity checks and loophole counterexamples
    ((∀ (a : ℝ) (b : Momentum) (p₁ p₂ p₁' p₂' : Momentum),
        swaveAmplitude p₁ p₂ p₁' p₂' ≠ 0 ∧
        (p₁ + p₂ = p₁' + p₂' →
          ((MvPolynomial.eval p₁ (affinePoly a b) + MvPolynomial.eval p₂ (affinePoly a b) -
            MvPolynomial.eval p₁' (affinePoly a b) - MvPolynomial.eval p₂' (affinePoly a b) : ℝ) : ℂ) *
            swaveAmplitude p₁ p₂ p₁' p₂' = 0)) ∧
     (∀ (m : ℝ), 0 < m →
        (∀ (Q : Momentum2D → ℝ) (p₁ p₂ p₁' p₂' : Momentum2D),
          p₁ ∈ MassShell2D m → p₂ ∈ MassShell2D m → p₁' ∈ MassShell2D m → p₂' ∈ MassShell2D m →
          p₁ + p₂ = p₁' + p₂' → Q p₁ + Q p₂ = Q p₁' + Q p₂') ∧
        (¬ ∃ (a b₀ b₁ : ℝ), ∀ p ∈ MassShell2D m, p 1 ^ 3 = a + b₀ * p 0 - b₁ * p 1) ∧
        (¬ ∃ (a b₀ b₁ : ℝ), ∀ p ∈ MassShell2D m, p 0 ^ 2 = a + b₀ * p 0 - b₁ * p 1)) ∧
     (∀ (m : ℝ), 0 < m →
        (∀ (A : SL2C) (k : ℝ) (u : Fin 3 → ℝ), u = e3Dir ∨ u = -e3Dir →
          (sl2Act A (cmIn₁ m k) 3) ^ 2 + (sl2Act A (cmIn₂ m k) 3) ^ 2 =
            (sl2Act A (cmOut₁ m k u) 3) ^ 2 + (sl2Act A (cmOut₂ m k u) 3) ^ 2) ∧
        (¬ ∃ (a : ℝ) (b : Momentum), ∀ p ∈ MassShell m, p 3 ^ 2 = a + minkDot b p)) ∧
     (∀ (m : ℝ), 0 < m →
        (∀ (k : ℝ) (u : Fin 3 → ℝ),
          (cmIn₁ m k 0) ^ 2 + (cmIn₂ m k 0) ^ 2 =
            (cmOut₁ m k u 0) ^ 2 + (cmOut₂ m k u 0) ^ 2) ∧
        (¬ ∃ (a : ℝ) (b : Momentum), ∀ p ∈ MassShell m, p 0 ^ 2 = a + minkDot b p))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A m₁ m₂ k hm₁ hm₂ u hu
    obtain ⟨h1, h2, h3, h4⟩ := boosted_cmPairUnequal_onShell A hm₁ hm₂ k hu
    exact ⟨h1, h2, h3, h4, boosted_cmPairUnequal_momentum_conserved A m₁ m₂ k u⟩
  · intro m₁ m₂ k hm₁ hm₂ hk U hU hne P₁ P₂ hcons
    exact poly_charge_2to2_rigidity_unequal hm₁ hm₂ hk hU hne P₁ P₂ hcons
  · intro m k hm hk U hU hne n T hsym htrace hcons
    exact symmetric_traceless_tensor_charge_eq_zero hm hk hU hne T hsym htrace hcons
  · intro m k hm hk U hU hne
    exact finrank_conservedPolyCharges hm hk hU hne
  · intro m k₁ k₂ hm hk₁ hk12 U hU hne T hT P hP
    exact smatrix_commuting_poly_charge_affine hm hk₁ hk12 hU hne T hT P hP
  · refine ⟨fun a b p₁ p₂ p₁' p₂' =>
        ⟨(swaveAmplitude_witness a b).1 p₁ p₂ p₁' p₂',
         (swaveAmplitude_witness a b).2 p₁ p₂ p₁' p₂'⟩,
      fun m hm => ⟨fun Q _ _ _ _ h1 h2 h1' h2' hmom =>
          elastic2D_every_function_conserved hm Q h1 h2 h1' h2' hmom,
        (elastic2D_nonaffine_higher_charges hm).1,
        (elastic2D_nonaffine_higher_charges hm).2⟩,
      fun m hm => ⟨fun A k u hu =>
          forwardBackward_every_function_conserved (fun p => p 3 ^ 2) A m k hu,
        p3Sq_not_affine_on_massShell hm⟩,
      fun m hm => ⟨fun k u => fixedCM_energySq_conserved_all_angles_all_energies m k u,
        p0Sq_not_affine_on_massShell hm⟩⟩

end

end SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering
