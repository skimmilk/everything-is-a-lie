/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BargmannHallWightmanNPaths
import SymmetryPhysics.Spacetime.Wightman.WightmanNPointTube

/-!
# Unconditional `n`-Point Bargmann–Hall–Wightman Theorem and Forward-Tube Dynamical CPT

Assembles the unconditional `n`-point Bargmann–Hall–Wightman analytic continuation theorem and the
forward-tube-to-Dynamical-CPT theorem in four dimensions for arbitrary `m : ℕ` difference variables
and arbitrary holomorphic finite-dimensional spinor representations `(j₁, j₂)`:

1. **Unconditional Fiber Path-Connectedness (`isPathConnected_sl2cForwardFiber_n`):** Bridges
   Streater–Wightman overlap path-connectedness (`bhw_overlap_path_connected`) into
   `IsPathConnected (sl2cForwardFiber m z)` and `IsPathConnected (sl2cTubeFiber m z)` for every
   `m : ℕ` and `z ∈ ExtendedTube m`.
2. **Unconditional `n`-Point Bargmann–Hall–Wightman Theorem (`bargmann_hall_wightman_npt` &
   `bargmann_hall_wightman_npt_scalar`):** Every forward-tube holomorphic function covariant under
   real `SL(2, ℂ)` with a holomorphic spinor representation `ρ : SpinorRep d` extends uniquely to a
   globally holomorphic `SL(2, ℂ) × SL(2, ℂ)`-covariant function `bhwExtendSpinor ρ W` on the
   entire `ExtendedTube m` (satisfying complex `PT = -I₄` covariance and unique continuation from
   either `ForwardTube m` or real Jost points).
3. **Unconditional Forward-Tube → Jost Dynamical CPT (`dynamical_cpt_from_forwardTube_spinor` &
   `dynamical_cpt_from_forwardTube_scalar`):** Derives Jost's bidirectional WLC `↔` CPT equivalence
   purely from forward-tube holomorphy, boundary continuity on `ClosedForwardTube m`, and real
   `SL(2, ℂ)` covariance.
4. **Master Theorem & Concrete Non-Vacuous Witnesses (`bargmann_hall_wightman_npt_master`):**
   Unconditional instantiations at `m = 2` (3-point scalar `W(z₀, z₁) = z₀ · z₁`, `η = +1`) and
   `m = 1` (2-point chiral Weyl `(1/2, 0)` spinor `ε_{α₀α₁} z₀²`, `η = -1`).
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

/-! ### Section 1: Unconditional Forward-Tube Fiber Path-Connectedness -/

/-- **Unconditional Fiber Path-Connectedness (`SpinorRep`-Aligned Convention):** For every `m : ℕ`
and every `z ∈ ExtendedTube m`, the fiber `{ g ∈ SL(2, ℂ)² | g · z ∈ ForwardTube m }` is
path-connected. -/
theorem isPathConnected_sl2cForwardFiber_n {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
    IsPathConnected (sl2cForwardFiber m z) :=
  isPathConnected_sl2cForwardFiber_of_overlap bhw_overlap_path_connected z hz

/-- **Unconditional Fiber Path-Connectedness (`sl2cPairToComplexLorentz` Convention):** For every
`m : ℕ` and every `z ∈ ExtendedTube m`, `sl2cTubeFiber m z` is path-connected. -/
theorem isPathConnected_sl2cTubeFiber_n {m : ℕ} {z : Fin m → (Fin 4 → ℂ)}
    (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
    IsPathConnected (sl2cTubeFiber m z) :=
  (isPathConnected_sl2cForwardFiber_iff z).mp (isPathConnected_sl2cForwardFiber_n hz)

/-! ### Section 2: Unconditional `n`-Point Bargmann–Hall–Wightman Theorem -/

/-- **Unconditional `n`-Point Bargmann–Hall–Wightman Theorem (General Holomorphic Spinors):**
For every `m : ℕ`, every holomorphic spinor representation `ρ : SpinorRep d`, and every
`(m + 1)`-point function `W` holomorphic on `ForwardTube m` and covariant under real `SL(2, ℂ)`,
`bhwExtendSpinor ρ W` is:
1. given by `spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)` on every fiber point `g`,
2. holomorphic on all of `ExtendedTube m`,
3. equal to `W` on `ForwardTube m`,
4. globally covariant under `SL(2, ℂ) × SL(2, ℂ)` on `ExtendedTube m`,
5. covariant under complex total inversion `PT = -I₄` via `ρ.holoRep (-1, 1)` on `ExtendedTube m`,
6. the unique holomorphic extension from `ForwardTube m` to `ExtendedTube m`, and
7. uniquely determined on `ExtendedTube m` by its values on real Jost points. -/
theorem bargmann_hall_wightman_npt {d m : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) =
        spinorProdAction ρ (realSL2CEmbed A) W α z) :
    let W_ext := bhwExtendSpinor ρ W
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = spinorProdAction ρ g⁻¹ W α (sl2cPairActConfig g z)) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = spinorProdAction ρ g W_ext α z) ∧
    (∀ (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (-z) = spinorProdAction ρ (-1, 1) W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' α z = W α z) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ ξ : Fin m → Momentum, IsJostPoint m ξ → W' α (ofRealConfig ξ) = W_ext α (ofRealConfig ξ)) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) := by
  have hreal' : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (sl2cPairActConfig (realSL2CEmbed A) z) = spinorProdAction ρ (realSL2CEmbed A) W α z :=
    fun A α _ hz => by rw [sl2cPairActConfig_real]; exact hreal A α hz
  obtain ⟨hform, hdh, hft, hcov, huniq_ft⟩ :=
    bhw_extend_of_real_sl2c_and_path_connected hρ hholo hreal' (fun _ hz => isPathConnected_sl2cForwardFiber_n hz)
  refine ⟨hform, hdh, hft, hcov, fun z hz α => ?_, huniq_ft, fun W' hW' hW'_jost α z hz => ?_⟩
  · rw [← sl2cPairActConfig_neg_one_one z]; exact hcov (-1, 1) z hz α
  · exact extendedTube_eqOn_of_jost (hW' α) (hdh α) (hW'_jost α) z hz

/-- **Unconditional `n`-Point Bargmann–Hall–Wightman Theorem (Scalar Specialization):**
For every `m : ℕ` and every scalar function `W` holomorphic on `ForwardTube m` and invariant
under real `SO⁺(1, 3)`, `bhwExtendScalar W` is the unique globally holomorphic,
`SL(2, ℂ) × SL(2, ℂ)`-invariant (in particular `PT = -I₄`-invariant) extension to `ExtendedTube m`. -/
theorem bargmann_hall_wightman_npt_scalar {m : ℕ} {W : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : DifferentiableOn ℂ W (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) {z : Fin m → (Fin 4 → ℂ)}, z ∈ Spacetime.WightmanTube.ForwardTube m →
      W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = W z) :
    let W_ext := bhwExtendScalar W
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube m) ∧
    (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext z = W z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      W_ext (sl2cPairActConfig g z) = W_ext z) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W_ext (-z) = W_ext z) ∧
    (∀ W' : (Fin m → (Fin 4 → ℂ)) → ℂ,
      DifferentiableOn ℂ W' (Spacetime.WightmanTube.ExtendedTube m) →
      (∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' z = W z) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' z = W_ext z) ∧
    (∀ W' : (Fin m → (Fin 4 → ℂ)) → ℂ,
      DifferentiableOn ℂ W' (Spacetime.WightmanTube.ExtendedTube m) →
      (∀ ξ : Fin m → Momentum, IsJostPoint m ξ → W' (ofRealConfig ξ) = W_ext (ofRealConfig ξ)) →
      ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' z = W_ext z) := by
  obtain ⟨hdh, hft, hcov, huniq_ft⟩ :=
    bhw_extend_scalar_of_path_connected hholo hreal (fun _ hz => isPathConnected_sl2cForwardFiber_n hz)
  refine ⟨hdh, hft, hcov, fun z hz => ?_, huniq_ft, fun W' hW' hW'_jost z hz => ?_⟩
  · rw [← sl2cPairActConfig_neg_one_one z]; exact hcov (-1, 1) z hz
  · exact extendedTube_eqOn_of_jost hW' hdh hW'_jost z hz

/-! ### Section 3: Unconditional Forward-Tube → Jost Dynamical CPT Theorem -/

/-- **Unconditional Forward-Tube → Jost Dynamical CPT Theorem (General Holomorphic Spinors):**
Purely from forward-tube holomorphy, boundary continuity on `ClosedForwardTube m`, and real
`SL(2, ℂ)` covariance under a holomorphic spinor representation `ρ`, weak local commutativity at
Jost points is equivalent to global spinor CPT symmetry with `ρ.holoRep (-1, 1)`. -/
theorem dynamical_cpt_from_forwardTube_spinor {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ} {η : ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hcont : ∀ α, ContinuousOn (W α) (ClosedForwardTube m))
    (hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) =
        spinorProdAction ρ (realSL2CEmbed A) W α z) :
    SatisfiesSpinorWLC W η ↔
      ∀ (α : Fin (m + 1) → Fin d) (x : Fin (m + 1) → Momentum),
        W α (ofRealConfig (diffConfig x)) =
          η * spinorProdAction ρ (-1, 1) W (fun k => α (Fin.rev k))
            (ofRealConfig (diffConfig fun k => -x (Fin.rev k))) :=
  forwardTube_bhw_cpt_spinor_equiv hρ hholo hcont
    (fun A α _ hz => by rw [sl2cPairActConfig_real]; exact hreal A α hz)
    (fun _ hz => isPathConnected_sl2cForwardFiber_n hz)

/-- **Unconditional Forward-Tube → Jost Dynamical CPT Theorem (Scalar Specialization):**
Purely from forward-tube holomorphy, boundary continuity on `ClosedForwardTube m`, and real
`SO⁺(1, 3)` invariance, scalar weak local commutativity at Jost points is equivalent to global CPT
symmetry `W(x₁, …, xₙ) = η W(-xₙ, …, -x₁)`. -/
theorem dynamical_cpt_from_forwardTube_scalar {m : ℕ} {W : (Fin m → (Fin 4 → ℂ)) → ℂ} {η : ℂ}
    (hholo : DifferentiableOn ℂ W (Spacetime.WightmanTube.ForwardTube m))
    (hcont : ContinuousOn W (ClosedForwardTube m))
    (hreal : ∀ (A : SL2C) {z : Fin m → (Fin 4 → ℂ)}, z ∈ Spacetime.WightmanTube.ForwardTube m →
      W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = W z) :
    SatisfiesWLC m W η ↔
      ∀ x : Fin (m + 1) → Momentum,
        W (ofRealConfig (diffConfig x)) = η * W (ofRealConfig (diffConfig fun k => -x (Fin.rev k))) :=
  forwardTube_bhw_cpt_wightman_equiv hholo hcont hreal (fun _ hz => isPathConnected_sl2cForwardFiber_n hz)

/-! ### Section 4: Concrete Non-Vacuous Witnesses & Master Theorem -/

/-- The left-handed chiral Weyl `(1/2, 0)` representation is holomorphic on `SL(2, ℂ) × SL(2, ℂ)`. -/
lemma isHolomorphicSpinorRep_weylLeft_n : IsHolomorphicSpinorRep weylLeftSpinorRep :=
  ⟨fun a _ => mat2OfVec a, fun i j => by
    fin_cases i <;> fin_cases j <;>
      exact (differentiable_apply _).comp (ContinuousLinearMap.fst ℂ (Fin 4 → ℂ) (Fin 4 → ℂ)).differentiable,
    fun A _ => (mat2OfVec_vecOfMat2 A.1).symm⟩

/-- Antisymmetric `SL(2, ℂ)`-invariant spinor metric `ε_{αβ}` and chiral Weyl `(1/2, 0)` 2-point
function `W_{α₀α₁}(z₀) = ε_{α₀α₁} z₀²` (`m = 1` difference variable). -/
def weylEps : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

def weylTwoPointW (α : Fin 2 → Fin 2) (z : Fin 1 → (Fin 4 → ℂ)) : ℂ :=
  weylEps (α 0) (α 1) * minkowskiQuadC (z 0)

private lemma differentiable_twoPointPolyW : Differentiable ℂ twoPointPolyW := by
  have hcoord (k : Fin 2) (μ : Fin 4) : Differentiable ℂ (fun z : Fin 2 → (Fin 4 → ℂ) => z k μ) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 4 → ℂ) k)).differentiable
  unfold twoPointPolyW minkowskiBilinC
  exact ((((hcoord 0 0).mul (hcoord 1 0)).sub ((hcoord 0 1).mul (hcoord 1 1))).sub
    ((hcoord 0 2).mul (hcoord 1 2))).sub ((hcoord 0 3).mul (hcoord 1 3))

private lemma differentiable_weylTwoPointW (α : Fin 2 → Fin 2) : Differentiable ℂ (weylTwoPointW α) := by
  have hcoord (μ : Fin 4) : Differentiable ℂ (fun z : Fin 1 → (Fin 4 → ℂ) => z 0 μ) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) μ).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => Fin 4 → ℂ) 0)).differentiable
  unfold weylTwoPointW minkowskiQuadC minkowskiBilinC
  exact (differentiable_const _).mul
    (((((hcoord 0).mul (hcoord 0)).sub ((hcoord 1).mul (hcoord 1))).sub
      ((hcoord 2).mul (hcoord 2))).sub ((hcoord 3).mul (hcoord 3)))

private lemma weylTwoPointW_real_cov (A : SL2C) (α : Fin 2 → Fin 2) (z : Fin 1 → (Fin 4 → ℂ)) :
    weylTwoPointW α (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) =
      spinorProdAction weylLeftSpinorRep (realSL2CEmbed A) weylTwoPointW α z := by
  have hq : minkowskiQuadC ((ofRealLorentz (sl2cToLorentz A)).val *ᵥ z 0) = minkowskiQuadC (z 0) :=
    complexLorentz_preserves_quad (ofRealLorentz (sl2cToLorentz A)) (z 0)
  have heps : ∑ β : Fin 2 → Fin 2, (A.1 (α 0) (β 0) * A.1 (α 1) (β 1)) * weylEps (β 0) (β 1) =
      weylEps (α 0) (α 1) := by
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have := A.2; rwa [Matrix.det_fin_two] at this
    let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      ⟨fun f => (f 0, f 1), fun p => ![p.1, p.2], fun f => by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ => rfl⟩
    have hsum := Fintype.sum_equiv e2
      (fun β : Fin 2 → Fin 2 => (A.1 (α 0) (β 0) * A.1 (α 1) (β 1)) * weylEps (β 0) (β 1))
      (fun p : Fin 2 × Fin 2 => (A.1 (α 0) p.1 * A.1 (α 1) p.2) * weylEps p.1 p.2) (fun _ => rfl)
    rw [hsum, Fintype.sum_prod_type]
    generalize α 0 = i₀; generalize α 1 = i₁
    fin_cases i₀ <;> fin_cases i₁ <;>
      simp [Fin.sum_univ_two, weylEps] <;> first | linear_combination hdet | linear_combination -hdet | ring
  have hprod_eq (β : Fin 2 → Fin 2) :
      (∏ k : Fin 2, weylLeftSpinorRep.holoRep (realSL2CEmbed A) (α k) (β k)) =
        A.1 (α 0) (β 0) * A.1 (α 1) (β 1) := by
    rw [Fin.prod_univ_two]; rfl
  dsimp only [weylTwoPointW, spinorProdAction, complexLorentzActConfig]
  rw [hq]
  simp_rw [hprod_eq]
  rw [show (∑ β : Fin 2 → Fin 2, A.1 (α 0) (β 0) * A.1 (α 1) (β 1) * (weylEps (β 0) (β 1) * minkowskiQuadC (z 0))) =
    (∑ β : Fin 2 → Fin 2, (A.1 (α 0) (β 0) * A.1 (α 1) (β 1)) * weylEps (β 0) (β 1)) * minkowskiQuadC (z 0) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, heps]

/-- **Unconditional `m = 2` (3-Point Scalar) Witness:** `twoPointPolyW (z₀, z₁) = z₀ · z₁` is
nontrivial, its BHW extension `bhwExtendScalar twoPointPolyW` is globally holomorphic and
`PT`-invariant on `ExtendedTube 2` (agreeing with `twoPointPolyW`), and satisfies the unconditional
WLC `↔` CPT equivalence with Bose sign `η = +1` (with both sides verified). -/
theorem bhw_npt_scalar_m2_witness :
    let W_ext := bhwExtendScalar twoPointPolyW
    (twoPointPolyW (fun _ => ![I, 0, 0, 0]) ≠ twoPointPolyW 0) ∧
    DifferentiableOn ℂ W_ext (Spacetime.WightmanTube.ExtendedTube 2) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 2, W_ext z = twoPointPolyW z) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 2, W_ext (-z) = W_ext z) ∧
    (SatisfiesWLC 2 twoPointPolyW 1 ↔
      ∀ x : Fin 3 → Momentum,
        twoPointPolyW (ofRealConfig (diffConfig x)) =
          1 * twoPointPolyW (ofRealConfig (diffConfig fun k => -x (Fin.rev k)))) ∧
    SatisfiesWLC 2 twoPointPolyW 1 ∧
    (∀ x : Fin 3 → Momentum,
      twoPointPolyW (ofRealConfig (diffConfig x)) =
        1 * twoPointPolyW (ofRealConfig (diffConfig fun k => -x (Fin.rev k)))) := by
  have hreal : ∀ (A : SL2C) {z : Fin 2 → (Fin 4 → ℂ)}, z ∈ Spacetime.WightmanTube.ForwardTube 2 →
      twoPointPolyW (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = twoPointPolyW z :=
    fun A z _ => complexLorentz_preserves_bilin (ofRealLorentz (sl2cToLorentz A)) (z 0) (z 1)
  obtain ⟨hdh, _, _, hpt, huniq, _⟩ :=
    bargmann_hall_wightman_npt_scalar differentiable_twoPointPolyW.differentiableOn hreal
  have heqv := dynamical_cpt_from_forwardTube_scalar (η := 1)
    differentiable_twoPointPolyW.differentiableOn
    differentiable_twoPointPolyW.continuous.continuousOn hreal
  have hwlc : SatisfiesWLC 2 twoPointPolyW 1 := fun ξ _ => by
    simp only [one_mul, twoPointPolyW, ofRealConfig, ofRealVec, revRealConfig, Pi.neg_apply,
      minkowskiBilinC]
    have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
    rw [h0, h1]; push_cast; ring
  refine ⟨by simp [twoPointPolyW, minkowskiBilinC], hdh,
    fun z hz => (huniq twoPointPolyW differentiable_twoPointPolyW.differentiableOn (fun _ _ => rfl) z hz).symm,
    hpt, heqv, hwlc, heqv.mp hwlc⟩

/-- **Unconditional `m = 1` (2-Point Chiral Weyl `(1/2, 0)` Spinor) Witness:**
`weylTwoPointW α z = ε_{α₀α₁} z₀²` is nontrivial, its BHW extension `bhwExtendSpinor
weylLeftSpinorRep weylTwoPointW` is globally holomorphic and `PT`-covariant on `ExtendedTube 1`
(agreeing with `weylTwoPointW`), and satisfies the unconditional spinor WLC `↔` CPT equivalence
with Fermi sign `η = -1` (with both sides verified). -/
theorem bhw_npt_weyl_m1_witness :
    let W_ext := bhwExtendSpinor weylLeftSpinorRep weylTwoPointW
    (weylTwoPointW ![0, 1] (fun _ => ![I, 0, 0, 0]) ≠ 0) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube 1)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1, W_ext α z = weylTwoPointW α z) ∧
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1, ∀ α,
      W_ext α (-z) = spinorProdAction weylLeftSpinorRep (-1, 1) W_ext α z) ∧
    (SatisfiesSpinorWLC weylTwoPointW (-1) ↔
      ∀ (α : Fin 2 → Fin 2) (x : Fin 2 → Momentum),
        weylTwoPointW α (ofRealConfig (diffConfig x)) =
          (-1) * spinorProdAction weylLeftSpinorRep (-1, 1) weylTwoPointW (fun k => α (Fin.rev k))
            (ofRealConfig (diffConfig fun k => -x (Fin.rev k)))) ∧
    SatisfiesSpinorWLC weylTwoPointW (-1) ∧
    (∀ (α : Fin 2 → Fin 2) (x : Fin 2 → Momentum),
      weylTwoPointW α (ofRealConfig (diffConfig x)) =
        (-1) * spinorProdAction weylLeftSpinorRep (-1, 1) weylTwoPointW (fun k => α (Fin.rev k))
          (ofRealConfig (diffConfig fun k => -x (Fin.rev k)))) := by
  have hreal : ∀ (A : SL2C) (α : Fin 2 → Fin 2) {z : Fin 1 → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube 1 →
      weylTwoPointW α (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) =
        spinorProdAction weylLeftSpinorRep (realSL2CEmbed A) weylTwoPointW α z :=
    fun A α z _ => weylTwoPointW_real_cov A α z
  obtain ⟨_, hdh, _, _, hpt, huniq, _⟩ :=
    bargmann_hall_wightman_npt isHolomorphicSpinorRep_weylLeft_n
      (fun α => (differentiable_weylTwoPointW α).differentiableOn) hreal
  have heqv := dynamical_cpt_from_forwardTube_spinor isHolomorphicSpinorRep_weylLeft_n (η := -1)
    (fun α => (differentiable_weylTwoPointW α).differentiableOn)
    (fun α => (differentiable_weylTwoPointW α).continuous.continuousOn) hreal
  have hwlc : SatisfiesSpinorWLC weylTwoPointW (-1) := fun α ξ _ => by
    have heps_anti : weylEps (α 1) (α 0) = -weylEps (α 0) (α 1) := by
      generalize α 0 = i₀; generalize α 1 = i₁; fin_cases i₀ <;> fin_cases i₁ <;> simp [weylEps]
    have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have h1 : Fin.rev (1 : Fin 2) = 0 := rfl
    have hq : minkowskiQuadC (ofRealConfig (-revRealConfig ξ) 0) = minkowskiQuadC (ofRealConfig ξ 0) := by
      simp only [minkowskiQuadC, minkowskiBilinC, ofRealConfig, ofRealVec, revRealConfig, Pi.neg_apply,
        show Fin.rev (0 : Fin 1) = 0 from rfl]
      push_cast; ring
    simp only [weylTwoPointW, h0, h1, heps_anti, hq]; ring
  refine ⟨by simp [weylTwoPointW, weylEps, minkowskiQuadC, minkowskiBilinC], hdh,
    fun α z hz => (huniq weylTwoPointW (fun β => (differentiable_weylTwoPointW β).differentiableOn)
      (fun _ _ _ => rfl) α z hz).symm,
    hpt, heqv, hwlc, heqv.mp hwlc⟩

/-- **Master Theorem for the Unconditional `n`-Point Bargmann–Hall–Wightman & Dynamical CPT Stack:**
Bundles:
1. Unconditional forward-tube fiber path-connectedness for all `m : ℕ` and `z ∈ ExtendedTube m`,
2. The unconditional `n`-point BHW analytic continuation theorem for all `m : ℕ` and all
   holomorphic spinor representations `ρ : SpinorRep d`,
3. The unconditional forward-tube → Jost dynamical CPT equivalence for all `m : ℕ` and all
   holomorphic spinor representations `ρ : SpinorRep d`,
4. Concrete non-vacuous `m = 2` (3-point scalar `z₀ · z₁`) and `m = 1` (chiral Weyl `(1/2, 0)`
   spinor `ε_{α₀α₁} z₀²`) witnesses. -/
theorem bargmann_hall_wightman_npt_master :
    (∀ (m : ℕ) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      IsPathConnected (sl2cForwardFiber m z)) ∧
    (∀ {d m : ℕ} (ρ : SpinorRep d), IsHolomorphicSpinorRep ρ →
      ∀ (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ),
        (∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m)) →
        (∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
          z ∈ Spacetime.WightmanTube.ForwardTube m →
          W α (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) =
            spinorProdAction ρ (realSL2CEmbed A) W α z) →
        (∀ α, DifferentiableOn ℂ (bhwExtendSpinor ρ W α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
        (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, bhwExtendSpinor ρ W α z = W α z) ∧
        (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
          ∀ α, bhwExtendSpinor ρ W α (sl2cPairActConfig g z) =
            spinorProdAction ρ g (bhwExtendSpinor ρ W) α z) ∧
        (∀ (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
          ∀ α, bhwExtendSpinor ρ W α (-z) = spinorProdAction ρ (-1, 1) (bhwExtendSpinor ρ W) α z)) ∧
    (∀ {d m : ℕ} (ρ : SpinorRep d), IsHolomorphicSpinorRep ρ →
      ∀ (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ) (η : ℂ),
        (∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m)) →
        (∀ α, ContinuousOn (W α) (ClosedForwardTube m)) →
        (∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
          z ∈ Spacetime.WightmanTube.ForwardTube m →
          W α (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) =
            spinorProdAction ρ (realSL2CEmbed A) W α z) →
        (SatisfiesSpinorWLC W η ↔
          ∀ (α : Fin (m + 1) → Fin d) (x : Fin (m + 1) → Momentum),
            W α (ofRealConfig (diffConfig x)) =
              η * spinorProdAction ρ (-1, 1) W (fun k => α (Fin.rev k))
                (ofRealConfig (diffConfig fun k => -x (Fin.rev k))))) ∧
    (twoPointPolyW (fun _ => ![I, 0, 0, 0]) ≠ twoPointPolyW 0 ∧
      DifferentiableOn ℂ (bhwExtendScalar twoPointPolyW) (Spacetime.WightmanTube.ExtendedTube 2) ∧
      (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 2,
        bhwExtendScalar twoPointPolyW (-z) = bhwExtendScalar twoPointPolyW z) ∧
      (SatisfiesWLC 2 twoPointPolyW 1 ↔
        ∀ x : Fin 3 → Momentum,
          twoPointPolyW (ofRealConfig (diffConfig x)) =
            1 * twoPointPolyW (ofRealConfig (diffConfig fun k => -x (Fin.rev k))))) ∧
    (weylTwoPointW ![0, 1] (fun _ => ![I, 0, 0, 0]) ≠ 0 ∧
      (∀ α, DifferentiableOn ℂ (bhwExtendSpinor weylLeftSpinorRep weylTwoPointW α)
        (Spacetime.WightmanTube.ExtendedTube 1)) ∧
      (∀ z ∈ Spacetime.WightmanTube.ExtendedTube 1, ∀ α,
        bhwExtendSpinor weylLeftSpinorRep weylTwoPointW α (-z) =
          spinorProdAction weylLeftSpinorRep (-1, 1) (bhwExtendSpinor weylLeftSpinorRep weylTwoPointW) α z) ∧
      (SatisfiesSpinorWLC weylTwoPointW (-1) ↔
        ∀ (α : Fin 2 → Fin 2) (x : Fin 2 → Momentum),
          weylTwoPointW α (ofRealConfig (diffConfig x)) =
            (-1) * spinorProdAction weylLeftSpinorRep (-1, 1) weylTwoPointW (fun k => α (Fin.rev k))
              (ofRealConfig (diffConfig fun k => -x (Fin.rev k))))) := by
  have hsc := bhw_npt_scalar_m2_witness
  have hwl := bhw_npt_weyl_m1_witness
  refine ⟨fun _ _ hz => isPathConnected_sl2cForwardFiber_n hz,
    fun ρ hρ W hholo hreal => ?_,
    fun ρ hρ W η hholo hcont hreal => dynamical_cpt_from_forwardTube_spinor hρ hholo hcont hreal,
    ⟨hsc.1, hsc.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1⟩,
    ⟨hwl.1, hwl.2.1, hwl.2.2.2.1, hwl.2.2.2.2.1⟩⟩
  obtain ⟨_, hdh, hft, hcov, hpt, _, _⟩ := bargmann_hall_wightman_npt hρ hholo hreal
  exact ⟨hdh, hft, hcov, hpt⟩

end
end SymmetryPhysics.Spacetime.Wightman
