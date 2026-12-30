/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Induced

/-!
# Mackey-Induced Tachyonic Poincaré Representations for All `SU(1, 1)` Bargmann Families

Instantiates `wignerTachyonicInducedRep` and `wignerTachyonicInducedRep_strongly_continuous` on
all seven irreducible Bargmann families of `SU(1, 1)`:
1. Trivial 1D representation (`wignerTachyonicTrivialInduced`),
2. Principal series `P_s^ε` (`wignerTachyonicPrincipalInduced`),
3. Limits of discrete series `D_{1/2}^±` (`wignerTachyonicLimitDiscretePosInduced` / `Neg`),
4. Bergman discrete series `D_{n/2}^±` (`n ≥ 2`, `wignerTachyonicDiscretePosInduced` / `Neg`),
5. Complementary series `C_σ` (`0 < σ < 1/2`, `wignerTachyonicComplementaryInduced`),
together with strong continuity on `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}` for each family.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
noncomputable section

/-- Induced tachyonic Poincaré representation from the trivial 1D `SU(1, 1)` rep. -/
def wignerTachyonicTrivialInduced (μ : ℝ) (hμ : 0 < μ) :
    PoincareCover →* (TachyonicInducedL2 μ ℂ →ₗᵢ[ℂ] TachyonicInducedL2 μ ℂ) :=
  wignerTachyonicInducedRep μ hμ su11TrivialRep su11TrivialRep_strongly_continuous

theorem wignerTachyonicTrivialInduced_strongly_continuous (μ : ℝ) (hμ : 0 < μ)
    (ψ : TachyonicInducedL2 μ ℂ) :
    Continuous fun g : PoincareCover => wignerTachyonicTrivialInduced μ hμ g ψ :=
  wignerTachyonicInducedRep_strongly_continuous μ hμ su11TrivialRep su11TrivialRep_strongly_continuous ψ

/-- Induced tachyonic Poincaré representation from the `SU(1, 1)` principal series `P_s^ε`. -/
def wignerTachyonicPrincipalInduced (μ : ℝ) (hμ : 0 < μ) (s : ℝ) (ε : Bool) :
    PoincareCover →* (TachyonicInducedL2 μ SU11CircleL2 →ₗᵢ[ℂ] TachyonicInducedL2 μ SU11CircleL2) :=
  wignerTachyonicInducedRep μ hμ (su11PrincipalRep s ε) (su11PrincipalRep_strongly_continuous s ε)

theorem wignerTachyonicPrincipalInduced_strongly_continuous (μ : ℝ) (hμ : 0 < μ) (s : ℝ) (ε : Bool)
    (ψ : TachyonicInducedL2 μ SU11CircleL2) :
    Continuous fun g : PoincareCover => wignerTachyonicPrincipalInduced μ hμ s ε g ψ :=
  wignerTachyonicInducedRep_strongly_continuous μ hμ (su11PrincipalRep s ε) (su11PrincipalRep_strongly_continuous s ε) ψ

/-- Induced tachyonic Poincaré representation from the `SU(1, 1)` limit of discrete series `D_{1/2}^+`. -/
def wignerTachyonicLimitDiscretePosInduced (μ : ℝ) (hμ : 0 < μ) :
    PoincareCover →* (TachyonicInducedL2 μ SU11HardyPos →ₗᵢ[ℂ] TachyonicInducedL2 μ SU11HardyPos) :=
  wignerTachyonicInducedRep μ hμ su11LimitDiscretePosRep su11LimitDiscretePosRep_strongly_continuous

theorem wignerTachyonicLimitDiscretePosInduced_strongly_continuous (μ : ℝ) (hμ : 0 < μ)
    (ψ : TachyonicInducedL2 μ SU11HardyPos) :
    Continuous fun g : PoincareCover => wignerTachyonicLimitDiscretePosInduced μ hμ g ψ :=
  wignerTachyonicInducedRep_strongly_continuous μ hμ su11LimitDiscretePosRep su11LimitDiscretePosRep_strongly_continuous ψ

/-- Induced tachyonic Poincaré representation from the `SU(1, 1)` limit of discrete series `D_{1/2}^-`. -/
def wignerTachyonicLimitDiscreteNegInduced (μ : ℝ) (hμ : 0 < μ) :
    PoincareCover →* (TachyonicInducedL2 μ SU11HardyNeg →ₗᵢ[ℂ] TachyonicInducedL2 μ SU11HardyNeg) :=
  wignerTachyonicInducedRep μ hμ su11LimitDiscreteNegRep su11LimitDiscreteNegRep_strongly_continuous

theorem wignerTachyonicLimitDiscreteNegInduced_strongly_continuous (μ : ℝ) (hμ : 0 < μ)
    (ψ : TachyonicInducedL2 μ SU11HardyNeg) :
    Continuous fun g : PoincareCover => wignerTachyonicLimitDiscreteNegInduced μ hμ g ψ :=
  wignerTachyonicInducedRep_strongly_continuous μ hμ su11LimitDiscreteNegRep su11LimitDiscreteNegRep_strongly_continuous ψ

/-- Induced tachyonic Poincaré representation from the `SU(1, 1)` discrete series `D_{n/2}^+` (`n ≥ 2`). -/
def wignerTachyonicDiscretePosInduced (μ : ℝ) (hμ : 0 < μ) (n : ℕ) (hn : 2 ≤ n) :
    PoincareCover →* (TachyonicInducedL2 μ (SU11BergmanSpace n) →ₗᵢ[ℂ] TachyonicInducedL2 μ (SU11BergmanSpace n)) :=
  wignerTachyonicInducedRep μ hμ (su11DiscretePosRep n hn) (su11DiscretePosRep_strongly_continuous n hn)

theorem wignerTachyonicDiscretePosInduced_strongly_continuous (μ : ℝ) (hμ : 0 < μ) (n : ℕ) (hn : 2 ≤ n)
    (ψ : TachyonicInducedL2 μ (SU11BergmanSpace n)) :
    Continuous fun g : PoincareCover => wignerTachyonicDiscretePosInduced μ hμ n hn g ψ :=
  wignerTachyonicInducedRep_strongly_continuous μ hμ (su11DiscretePosRep n hn) (su11DiscretePosRep_strongly_continuous n hn) ψ

/-- Induced tachyonic Poincaré representation from the `SU(1, 1)` discrete series `D_{n/2}^-` (`n ≥ 2`). -/
def wignerTachyonicDiscreteNegInduced (μ : ℝ) (hμ : 0 < μ) (n : ℕ) (hn : 2 ≤ n) :
    PoincareCover →* (TachyonicInducedL2 μ (SU11BergmanSpace n) →ₗᵢ[ℂ] TachyonicInducedL2 μ (SU11BergmanSpace n)) :=
  wignerTachyonicInducedRep μ hμ (su11DiscreteNegRep n hn) (su11DiscreteNegRep_strongly_continuous n hn)

theorem wignerTachyonicDiscreteNegInduced_strongly_continuous (μ : ℝ) (hμ : 0 < μ) (n : ℕ) (hn : 2 ≤ n)
    (ψ : TachyonicInducedL2 μ (SU11BergmanSpace n)) :
    Continuous fun g : PoincareCover => wignerTachyonicDiscreteNegInduced μ hμ n hn g ψ :=
  wignerTachyonicInducedRep_strongly_continuous μ hμ (su11DiscreteNegRep n hn) (su11DiscreteNegRep_strongly_continuous n hn) ψ

/-- Induced tachyonic Poincaré representation from the `SU(1, 1)` complementary series `C_σ` (`0 < σ < 1/2`). -/
def wignerTachyonicComplementaryInduced (μ : ℝ) (hμ : 0 < μ) (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) :
    PoincareCover →* (TachyonicInducedL2 μ SU11ComplementaryHilb →ₗᵢ[ℂ] TachyonicInducedL2 μ SU11ComplementaryHilb) :=
  wignerTachyonicInducedRep μ hμ (su11ComplementaryRep σ hσ0 hσ1) (su11ComplementaryRep_strongly_continuous σ hσ0 hσ1)

theorem wignerTachyonicComplementaryInduced_strongly_continuous (μ : ℝ) (hμ : 0 < μ)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2) (ψ : TachyonicInducedL2 μ SU11ComplementaryHilb) :
    Continuous fun g : PoincareCover => wignerTachyonicComplementaryInduced μ hμ σ hσ0 hσ1 g ψ :=
  wignerTachyonicInducedRep_strongly_continuous μ hμ (su11ComplementaryRep σ hσ0 hσ1)
    (su11ComplementaryRep_strongly_continuous σ hσ0 hσ1) ψ

end
end SymmetryPhysics.Spacetime.Wigner
