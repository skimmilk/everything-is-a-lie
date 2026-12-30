/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSStrongContinuity
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.StrictNonGaussian
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.HilbertComplexification
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.SemigroupAnalyticCont

/-!
# Complex-Time Analytic Continuation and Minkowski Time Evolution for Interacting `φ⁴₂`

Constructs the complex-time analytic continuation and Minkowski time-evolution unitary group on
the infinite-volume `ℝ²` interacting `φ⁴₂` OS Hilbert space `Phi4R2OSHilbert m hm lam hlam` for
EVERY mass `m > 0` and EVERY coupling `lam > 0`:

1. **Strong Continuity of `T_t` and `U_a` (`phi4R2TransferCLM_strong_continuous`,
   `phi4R2SpaceCLM_strong_continuous`):** lifts `torusSchwinger_sub_abs_le` (`SchwingerEquicont`)
   to `phi4R2Schwinger`, uses uniform continuity of compactly supported `TestFnR2` under
   translations, and proves strong continuity of both the transfer semigroup `T_t` (`t ≥ 0`) and
   the spatial translation unitary group `U_a` (`a ∈ ℝ`) on `Phi4R2OSHilbert`.
2. **Complexified OS Hilbert Space & Holomorphic Semigroup (`Phi4R2OSHilbertC`,
   `phi4R2TransferHolC`, `phi4R2TimeUnitaryC`, `phi4R2SpacetimeUnitaryC`):** complexifies
   `Phi4R2OSHilbert`, analytically continues `T_t` to a norm-holomorphic contraction semigroup `T_z`
   on `{z : ℂ | 0 < z.re}` with strongly continuous Minkowski boundary unitary group `e^{-i t H}`
   (`t ∈ ℝ`) commuting with spatial translations `U_a` and preserving `Ω_ℂ`.
3. **Complex-Time Correlations at Fixed Real Spatial Shift (`phi4R2TimeCorr`,
   `phi4R2ComplexTimeCorr`):** for all `P, Q : PosPolyR2`, proves holomorphy in complex time on
   `{z : ℂ | 0 < z.re}` (equivalently `{ζ : ℂ | ζ.im < 0}` at fixed real spatial shift `a ∈ ℝ`),
   uniform bound `‖u‖ · ‖v‖`, exact agreement with `phi4R2OSBilinFun` on positive Euclidean time
   `t > 0`, and boundary-value convergence to `⟪u, e^{-i t H} v⟫_ℂ` on `z = i t`.
   (Note: this establishes complex-time holomorphy at fixed real spatial shift, not the full 2D
   forward tube `{|Im x| < -Im t}`, joint energy-momentum spectrum, or 2D Lorentz covariance.)
4. **Fixed-Support Factorial Bound & Strictly Non-Gaussian OS-Hilbert Witness:** proves the
   fixed-support factorial bound `|S^{(n)}_{ℝ²}(f)| ≤ C(m, lam, R) · 2^n · n! · ∏ ‖f_i‖_∞` on
   `[-R, R]²` (note: `C(m, lam, R)` grows super-polynomially in `R`, so this is a fixed-support
   bound rather than full OS `E0'` linear growth on `𝒮(ℝ²)`), constructs explicit `P₂, P₄`
   witnessing strict non-Gaussianity on `Phi4R2OSHilbertC`, and proves strict positivity of the
   two-time correlation `⟪u₂, e^{-i t H} u₂⟫_ℂ` in a neighborhood of `t = 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Topology Complex

noncomputable section

/-! ### 1. Complexified OS Hilbert Space, Holomorphic Semigroup `T_z`, and `e^{-i t H}` -/

/-- Complexified physical OS Hilbert space `Phi4R2OSHilbert ⊗_ℝ ℂ` for infinite-volume `φ⁴₂`. -/
abbrev Phi4R2OSHilbertC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :=
  HilbertComplexification (Phi4R2OSHilbert m hm lam hlam)

/-- Canonical embedding `PosPolyR2 → Phi4R2OSHilbertC`. -/
def phi4R2OSMkC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    Phi4R2OSHilbertC m hm lam hlam :=
  HilbertComplexification.ofReal (phi4R2OSMk m hm lam hlam P)

/-- Complexified physical vacuum `Ω_ℂ ∈ Phi4R2OSHilbertC`. -/
def phi4R2OSVacuumC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    Phi4R2OSHilbertC m hm lam hlam :=
  phi4R2OSMkC m hm lam hlam posPolyOne

theorem phi4R2OSMkC_inner (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P Q : PosPolyR2) :
    ⟪phi4R2OSMkC m hm lam hlam P, phi4R2OSMkC m hm lam hlam Q⟫_ℂ =
      (phi4R2OSBilinFun m hm lam hlam P Q : ℂ) := by
  rw [phi4R2OSMkC, phi4R2OSMkC, HilbertComplexification.inner_ofReal_ofReal, phi4R2OSMk_inner]

theorem phi4R2OSVacuumC_norm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    ‖phi4R2OSVacuumC m hm lam hlam‖ = 1 := by
  rw [phi4R2OSVacuumC, phi4R2OSMkC, LinearIsometry.norm_map, ← phi4R2OSVacuum, phi4R2OSVacuum_norm]

/-- Complexified spatial translation CLM `U_a^ℂ` on `Phi4R2OSHilbertC`. -/
def phi4R2SpaceCLMC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ) :
    Phi4R2OSHilbertC m hm lam hlam →L[ℂ] Phi4R2OSHilbertC m hm lam hlam :=
  HilbertComplexification.complexifyCLM (phi4R2SpaceCLM m hm lam hlam a)

/-- Complexified spatial translation unitary group `U_a^ℂ : Phi4R2OSHilbertC ≃ₗᵢ[ℂ] Phi4R2OSHilbertC`. -/
def phi4R2SpaceUnitaryC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (a : ℝ) :
    Phi4R2OSHilbertC m hm lam hlam ≃ₗᵢ[ℂ] Phi4R2OSHilbertC m hm lam hlam where
  toLinearEquiv :=
    { toLinearMap := (phi4R2SpaceCLMC m hm lam hlam a).toLinearMap
      invFun := phi4R2SpaceCLMC m hm lam hlam (-a)
      left_inv := fun u => by
        change phi4R2SpaceCLMC m hm lam hlam (-a) (phi4R2SpaceCLMC m hm lam hlam a u) = u
        rw [← ContinuousLinearMap.comp_apply, phi4R2SpaceCLMC, phi4R2SpaceCLMC,
          ← HilbertComplexification.complexifyCLM_comp, ← phi4R2SpaceCLM_add, neg_add_cancel,
          phi4R2SpaceCLM_zero, HilbertComplexification.complexifyCLM_id]; rfl
      right_inv := fun u => by
        change phi4R2SpaceCLMC m hm lam hlam a (phi4R2SpaceCLMC m hm lam hlam (-a) u) = u
        rw [← ContinuousLinearMap.comp_apply, phi4R2SpaceCLMC, phi4R2SpaceCLMC,
          ← HilbertComplexification.complexifyCLM_comp, ← phi4R2SpaceCLM_add, add_neg_cancel,
          phi4R2SpaceCLM_zero, HilbertComplexification.complexifyCLM_id]; rfl }
  norm_map' := HilbertComplexification.complexifyCLM_norm_of_isometry _ (phi4R2SpaceCLM_norm m hm lam hlam a)

theorem phi4R2SpaceUnitaryC_strong_continuous (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (u : Phi4R2OSHilbertC m hm lam hlam) :
    Continuous (fun a : ℝ => phi4R2SpaceUnitaryC m hm lam hlam a u) :=
  HilbertComplexification.complexifyCLM_continuous_apply (phi4R2SpaceCLM m hm lam hlam)
    (phi4R2SpaceCLM_strong_continuous m hm lam hlam) u

/-- Strongly continuous self-adjoint contraction transfer semigroup on `Phi4R2OSHilbertC`. -/
def phi4R2TransferSemigroupC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    SelfAdjointContractionSemigroup (Phi4R2OSHilbertC m hm lam hlam) where
  op t ht := HilbertComplexification.complexifyCLM (phi4R2TransferCLM m hm lam hlam t ht)
  op_zero := by rw [phi4R2TransferCLM_zero, HilbertComplexification.complexifyCLM_id]; rfl
  op_add hs ht := by rw [phi4R2TransferCLM_add, HilbertComplexification.complexifyCLM_comp]
  op_selfAdjoint ht := HilbertComplexification.complexifyCLM_isSelfAdjoint _ (phi4R2TransferCLM_symm m hm lam hlam ht)
  op_norm_le ht := (HilbertComplexification.complexifyCLM_opNorm_le _).trans (phi4R2TransferCLM_opNorm_le m hm lam hlam ht)
  op_strongContinuous u := HilbertComplexification.complexifyCLM_continuous_apply
    (fun t : {t : ℝ // 0 ≤ t} => phi4R2TransferCLM m hm lam hlam t.1 t.2)
    (phi4R2TransferCLM_strong_continuous m hm lam hlam) u

/-- Holomorphic contraction semigroup `T_z` on `{z : ℂ | 0 < z.re}` for interacting `φ⁴₂`. -/
def phi4R2TransferHolC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (z : ℂ) :
    Phi4R2OSHilbertC m hm lam hlam →L[ℂ] Phi4R2OSHilbertC m hm lam hlam :=
  (phi4R2TransferSemigroupC m hm lam hlam).holOp z

/-- Minkowski time-evolution unitary group `e^{-i t H}` (`t ∈ ℝ`) for interacting `φ⁴₂`. -/
def phi4R2TimeUnitaryC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (t : ℝ) :
    Phi4R2OSHilbertC m hm lam hlam ≃ₗᵢ[ℂ] Phi4R2OSHilbertC m hm lam hlam :=
  (phi4R2TransferSemigroupC m hm lam hlam).unitaryOp t

/-- Closed right half-plane contraction semigroup `T_z = T_{Re z} ∘ e^{-i Im(z) H}` on `{Re z ≥ 0}`. -/
def phi4R2TransferClosedC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (z : ℂ) (hz : 0 ≤ z.re) :
    Phi4R2OSHilbertC m hm lam hlam →L[ℂ] Phi4R2OSHilbertC m hm lam hlam :=
  (phi4R2TransferSemigroupC m hm lam hlam).closedOp z hz

private lemma phi4R2TransferSemigroupC_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (t : ℝ) (ht : 0 ≤ t) :
    (phi4R2TransferSemigroupC m hm lam hlam).op t ht (phi4R2OSVacuumC m hm lam hlam) =
      phi4R2OSVacuumC m hm lam hlam := by
  change HilbertComplexification.complexifyCLM (phi4R2TransferCLM m hm lam hlam t ht)
    (HilbertComplexification.ofReal (phi4R2OSVacuum m hm lam hlam)) = _
  rw [HilbertComplexification.complexifyCLM_ofReal, phi4R2TransferCLM_vacuum]; rfl

private lemma phi4R2TransferSemigroupC_comm_space (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (a t : ℝ) (ht : 0 ≤ t) (u : Phi4R2OSHilbertC m hm lam hlam) :
    (phi4R2TransferSemigroupC m hm lam hlam).op t ht (phi4R2SpaceCLMC m hm lam hlam a u) =
      phi4R2SpaceCLMC m hm lam hlam a ((phi4R2TransferSemigroupC m hm lam hlam).op t ht u) := by
  ext <;> exact phi4R2TransferCLM_comm_spaceUnitary m hm lam hlam a ht _

theorem phi4R2TransferHolC_differentiableOn (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    DifferentiableOn ℂ (phi4R2TransferHolC m hm lam hlam) {z : ℂ | 0 < z.re} :=
  (phi4R2TransferSemigroupC m hm lam hlam).holOp_differentiableOn

theorem phi4R2TransferHolC_norm_le (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.re) :
    ‖phi4R2TransferHolC m hm lam hlam z‖ ≤ 1 :=
  (phi4R2TransferSemigroupC m hm lam hlam).holOp_norm_le hz

theorem phi4R2TransferHolC_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {z : ℂ} (hz : 0 < z.re) :
    phi4R2TransferHolC m hm lam hlam z (phi4R2OSVacuumC m hm lam hlam) = phi4R2OSVacuumC m hm lam hlam :=
  (phi4R2TransferSemigroupC m hm lam hlam).holOp_fixed (phi4R2TransferSemigroupC_vacuum m hm lam hlam) hz

theorem phi4R2TransferClosedC_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {z : ℂ} (hz : 0 ≤ z.re) :
    phi4R2TransferClosedC m hm lam hlam z hz (phi4R2OSVacuumC m hm lam hlam) = phi4R2OSVacuumC m hm lam hlam :=
  (phi4R2TransferSemigroupC m hm lam hlam).closedOp_fixed (phi4R2TransferSemigroupC_vacuum m hm lam hlam) hz

theorem phi4R2TimeUnitaryC_vacuum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (t : ℝ) :
    phi4R2TimeUnitaryC m hm lam hlam t (phi4R2OSVacuumC m hm lam hlam) = phi4R2OSVacuumC m hm lam hlam :=
  (phi4R2TransferSemigroupC m hm lam hlam).unitaryOp_fixed (phi4R2TransferSemigroupC_vacuum m hm lam hlam) t

theorem phi4R2TimeUnitaryC_comm_space (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (t a : ℝ) (u : Phi4R2OSHilbertC m hm lam hlam) :
    phi4R2TimeUnitaryC m hm lam hlam t (phi4R2SpaceUnitaryC m hm lam hlam a u) =
      phi4R2SpaceUnitaryC m hm lam hlam a (phi4R2TimeUnitaryC m hm lam hlam t u) :=
  (phi4R2TransferSemigroupC m hm lam hlam).unitaryOp_comm (phi4R2TransferSemigroupC_comm_space m hm lam hlam a) t u

theorem phi4R2TimeUnitaryC_strong_continuous (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (u : Phi4R2OSHilbertC m hm lam hlam) :
    Continuous (fun t : ℝ => phi4R2TimeUnitaryC m hm lam hlam t u) :=
  (phi4R2TransferSemigroupC m hm lam hlam).unitaryOp_strongContinuous u

/-- 2D Minkowski spacetime translation unitary group `W(t, a) = e^{-i t H} U_a^ℂ`. -/
def phi4R2SpacetimeUnitaryC (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (t a : ℝ) :
    Phi4R2OSHilbertC m hm lam hlam ≃ₗᵢ[ℂ] Phi4R2OSHilbertC m hm lam hlam :=
  (phi4R2SpaceUnitaryC m hm lam hlam a).trans (phi4R2TimeUnitaryC m hm lam hlam t)

theorem phi4R2SpacetimeUnitaryC_add (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (t₁ a₁ t₂ a₂ : ℝ) (u : Phi4R2OSHilbertC m hm lam hlam) :
    phi4R2SpacetimeUnitaryC m hm lam hlam (t₁ + t₂) (a₁ + a₂) u =
      phi4R2SpacetimeUnitaryC m hm lam hlam t₁ a₁ (phi4R2SpacetimeUnitaryC m hm lam hlam t₂ a₂ u) := by
  simp only [phi4R2SpacetimeUnitaryC, LinearIsometryEquiv.trans_apply]
  have hsp : phi4R2SpaceUnitaryC m hm lam hlam (a₁ + a₂) u =
      phi4R2SpaceUnitaryC m hm lam hlam a₁ (phi4R2SpaceUnitaryC m hm lam hlam a₂ u) := by
    change phi4R2SpaceCLMC m hm lam hlam (a₁ + a₂) u =
      phi4R2SpaceCLMC m hm lam hlam a₁ (phi4R2SpaceCLMC m hm lam hlam a₂ u)
    rw [← ContinuousLinearMap.comp_apply, phi4R2SpaceCLMC, phi4R2SpaceCLMC, phi4R2SpaceCLMC,
      ← HilbertComplexification.complexifyCLM_comp, phi4R2SpaceCLM_add]
  rw [hsp]
  change (phi4R2TransferSemigroupC m hm lam hlam).unitaryOp (t₁ + t₂) _ = _
  rw [(phi4R2TransferSemigroupC m hm lam hlam).unitaryOp_add]
  change phi4R2TimeUnitaryC m hm lam hlam t₁
    (phi4R2TimeUnitaryC m hm lam hlam t₂
      (phi4R2SpaceUnitaryC m hm lam hlam a₁ (phi4R2SpaceUnitaryC m hm lam hlam a₂ u))) = _
  rw [phi4R2TimeUnitaryC_comm_space m hm lam hlam t₂ a₁]

/-! ### 3. Complex-Time Correlations at Fixed Real Spatial Shift -/

/-- Analytic Euclidean-to-Minkowski time correlation `z ↦ ⟪u_P, T_z u_Q⟫_ℂ` on `{Re z > 0}`. -/
def phi4R2TimeCorr (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P Q : PosPolyR2) (z : ℂ) : ℂ :=
  ⟪phi4R2OSMkC m hm lam hlam P, phi4R2TransferHolC m hm lam hlam z (phi4R2OSMkC m hm lam hlam Q)⟫_ℂ

/-- Complex-time correlation `W(ζ, a) = ⟪u_P, T_{i ζ} U_a u_Q⟫_ℂ` on the lower complex-time
half-plane `{ζ : ℂ | ζ.im < 0}` at a fixed real spatial shift `a ∈ ℝ`. -/
def phi4R2ComplexTimeCorr (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (P Q : PosPolyR2) (ζ : ℂ) (a : ℝ) : ℂ :=
  ⟪phi4R2OSMkC m hm lam hlam P,
    phi4R2TransferHolC m hm lam hlam (Complex.I * ζ)
      (phi4R2SpaceUnitaryC m hm lam hlam a (phi4R2OSMkC m hm lam hlam Q))⟫_ℂ

theorem phi4R2TimeCorr_holomorphic (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P Q : PosPolyR2) :
    DifferentiableOn ℂ (phi4R2TimeCorr m hm lam hlam P Q) {z : ℂ | 0 < z.re} := fun z hz => by
  have h1 : DifferentiableAt ℂ (fun w => phi4R2TransferHolC m hm lam hlam w (phi4R2OSMkC m hm lam hlam Q)) z :=
    ((phi4R2TransferSemigroupC m hm lam hlam).holOp_hasDerivAt hz).differentiableAt.clm_apply
      (differentiableAt_const _)
  exact ((innerSL ℂ (phi4R2OSMkC m hm lam hlam P)).differentiableAt.comp z h1).differentiableWithinAt

theorem phi4R2TimeCorr_norm_le (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P Q : PosPolyR2)
    {z : ℂ} (hz : 0 < z.re) :
    ‖phi4R2TimeCorr m hm lam hlam P Q z‖ ≤
      ‖phi4R2OSMkC m hm lam hlam P‖ * ‖phi4R2OSMkC m hm lam hlam Q‖ := by
  calc ‖phi4R2TimeCorr m hm lam hlam P Q z‖
      ≤ ‖phi4R2OSMkC m hm lam hlam P‖ * ‖phi4R2TransferHolC m hm lam hlam z (phi4R2OSMkC m hm lam hlam Q)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖phi4R2OSMkC m hm lam hlam P‖ * (‖phi4R2TransferHolC m hm lam hlam z‖ * ‖phi4R2OSMkC m hm lam hlam Q‖) :=
        mul_le_mul_of_nonneg_left ((phi4R2TransferHolC m hm lam hlam z).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖phi4R2OSMkC m hm lam hlam P‖ * (1 * ‖phi4R2OSMkC m hm lam hlam Q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (phi4R2TransferHolC_norm_le m hm lam hlam hz)
          (norm_nonneg _)) (norm_nonneg _)
    _ = ‖phi4R2OSMkC m hm lam hlam P‖ * ‖phi4R2OSMkC m hm lam hlam Q‖ := by rw [one_mul]

theorem phi4R2TimeCorr_eq_euclidean (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P Q : PosPolyR2)
    {t : ℝ} (ht : 0 < t) :
    phi4R2TimeCorr m hm lam hlam P Q (t : ℂ) =
      (phi4R2OSBilinFun m hm lam hlam P (posPolyTimeShift t ht.le Q) : ℂ) := by
  unfold phi4R2TimeCorr phi4R2TransferHolC
  rw [(phi4R2TransferSemigroupC m hm lam hlam).holOp_ofReal ht]
  change ⟪phi4R2OSMkC m hm lam hlam P,
    HilbertComplexification.complexifyCLM (phi4R2TransferCLM m hm lam hlam t ht.le)
      (HilbertComplexification.ofReal (phi4R2OSMk m hm lam hlam Q))⟫_ℂ = _
  rw [HilbertComplexification.complexifyCLM_ofReal, phi4R2TransferCLM_mk, ← phi4R2OSMkC, phi4R2OSMkC_inner]

theorem phi4R2TimeCorr_tendsto_minkowski (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (P Q : PosPolyR2) (t : ℝ) :
    Tendsto (phi4R2TimeCorr m hm lam hlam P Q) (𝓝[{z : ℂ | 0 < z.re}] (Complex.I * (t : ℂ)))
      (𝓝 ⟪phi4R2OSMkC m hm lam hlam P, phi4R2TimeUnitaryC m hm lam hlam t (phi4R2OSMkC m hm lam hlam Q)⟫_ℂ) :=
  ((innerSL ℂ (phi4R2OSMkC m hm lam hlam P)).continuous.tendsto _).comp
    ((phi4R2TransferSemigroupC m hm lam hlam).holOp_tendsto_unitaryOp t (phi4R2OSMkC m hm lam hlam Q))

theorem phi4R2TimeCorr_tendsto_minkowski_radial (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (P Q : PosPolyR2) (t : ℝ) :
    Tendsto (fun σ : ℝ => phi4R2TimeCorr m hm lam hlam P Q ((σ : ℂ) + Complex.I * (t : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ⟪phi4R2OSMkC m hm lam hlam P, phi4R2TimeUnitaryC m hm lam hlam t (phi4R2OSMkC m hm lam hlam Q)⟫_ℂ) :=
  ((innerSL ℂ (phi4R2OSMkC m hm lam hlam P)).continuous.tendsto _).comp
    ((phi4R2TransferSemigroupC m hm lam hlam).holOp_tendsto_unitaryOp_radial t (phi4R2OSMkC m hm lam hlam Q))

theorem phi4R2ComplexTimeCorr_holomorphic (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (P Q : PosPolyR2) (a : ℝ) :
    DifferentiableOn ℂ (fun ζ => phi4R2ComplexTimeCorr m hm lam hlam P Q ζ a) {ζ : ℂ | ζ.im < 0} := fun ζ hζ => by
  have hre : 0 < (Complex.I * ζ).re := by simp; exact hζ
  have h1 : DifferentiableAt ℂ (fun w => phi4R2TransferHolC m hm lam hlam w
      (phi4R2SpaceUnitaryC m hm lam hlam a (phi4R2OSMkC m hm lam hlam Q))) (Complex.I * ζ) :=
    ((phi4R2TransferSemigroupC m hm lam hlam).holOp_hasDerivAt hre).differentiableAt.clm_apply
      (differentiableAt_const _)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.I * z) ζ := (differentiableAt_const _).mul differentiableAt_id
  exact ((innerSL ℂ (phi4R2OSMkC m hm lam hlam P)).differentiableAt.comp ζ (h1.comp ζ h2)).differentiableWithinAt

theorem phi4R2ComplexTimeCorr_wick_rotation (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (P Q : PosPolyR2) {τ : ℝ} (hτ : 0 < τ) (a : ℝ) :
    phi4R2ComplexTimeCorr m hm lam hlam P Q (-Complex.I * (τ : ℂ)) a =
      (phi4R2OSBilinFun m hm lam hlam P (posPolyTimeShift τ hτ.le (posPolySpaceShift a Q)) : ℂ) := by
  unfold phi4R2ComplexTimeCorr phi4R2TransferHolC
  have hmul : Complex.I * (-Complex.I * (τ : ℂ)) = (τ : ℂ) := by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hmul, (phi4R2TransferSemigroupC m hm lam hlam).holOp_ofReal hτ]
  change ⟪phi4R2OSMkC m hm lam hlam P,
    HilbertComplexification.complexifyCLM (phi4R2TransferCLM m hm lam hlam τ hτ.le)
      (HilbertComplexification.complexifyCLM (phi4R2SpaceCLM m hm lam hlam a)
        (HilbertComplexification.ofReal (phi4R2OSMk m hm lam hlam Q)))⟫_ℂ = _
  rw [HilbertComplexification.complexifyCLM_ofReal, phi4R2SpaceCLM_mk,
    HilbertComplexification.complexifyCLM_ofReal, phi4R2TransferCLM_mk, ← phi4R2OSMkC, phi4R2OSMkC_inner]

/-! ### 4. Fixed-Support Factorial Bound and Non-Gaussian OS-Hilbert Witness -/

/-- `n`-independent fixed-support factorial constant on `[-R, R]²`. Because this constant grows
as `exp(((2 R)² / m)²)` in `R`, it yields a fixed-support factorial bound rather than a single
Schwartz seminorm bound (OS `E0'`) over all of `ℝ²`. -/
def fixedSupportFactorialConst (m lam : ℝ) (R : ℕ) : ℝ :=
  2 * (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2))

theorem fixedSupportFactorialConst_ge_one {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (R : ℕ) :
    1 ≤ fixedSupportFactorialConst m lam R := by
  unfold fixedSupportFactorialConst
  have h1 : 1 ≤ neuExpBound m (2 * lam) 0 := by
    unfold neuExpBound nelsonExpBound
    exact le_add_of_le_of_nonneg (Real.one_le_exp (by have := neuLogConst_pos hm (by positivity : 0 < 2 * lam) 0; positivity))
      (tsum_nonneg fun _ => by positivity)
  have hsq : 1 ≤ Real.sqrt (neuExpBound m (2 * lam) 0) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  have hex : 1 ≤ Real.exp ((((2 * R) ^ 2 : ℝ) / m) ^ 2) := Real.one_le_exp (sq_nonneg _)
  nlinarith

private lemma phi4R2Schwinger_smul_all (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {n : ℕ} (c : Fin n → ℝ) (f : Fin n → TestFnR2) :
    phi4R2Schwinger m hm lam hlam n (fun i => c i • f i) =
      (∏ i : Fin n, c i) * phi4R2Schwinger m hm lam hlam n f := by
  have htor : ∀ k : ℕ, torusSchwinger k hm hlam n (fun i => c i • f i) =
      (∏ i : Fin n, c i) * torusSchwinger k hm hlam n f := fun k => by
    unfold torusSchwinger
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    have hall : ∀ᵐ ω ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm,
        ∀ i : Fin n, phiTorusFn k hm (c i • f i) ω = c i * phiTorusFn k hm (f i) ω :=
      ae_all_iff.mpr fun i => phiTorusFn_smul_ae k hm (c i) (f i)
    filter_upwards [ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le hall] with ω hω
    calc ∏ i : Fin n, phiTorusFn k hm (c i • f i) ω
        = ∏ i : Fin n, (c i * phiTorusFn k hm (f i) ω) := Finset.prod_congr rfl fun i _ => hω i
      _ = (∏ i : Fin n, c i) * ∏ i : Fin n, phiTorusFn k hm (f i) ω := Finset.prod_mul_distrib
  exact tendsto_nhds_unique ((tendsto_torusSchwinger_subseq m hm lam hlam n _).congr fun j => htor _)
    ((tendsto_torusSchwinger_subseq m hm lam hlam n f).const_mul _)

/-- **Fixed-Support Factorial Moment Bound (`phi4R2Schwinger_fixed_support_factorial_bound`):**
for EVERY `m > 0`, `lam > 0`, `R ≥ 1`, `n : ℕ`, and `f : Fin n → TestFnR2` supported in `[-R, R]²`,
`|S^{(n)}_{ℝ²}(f_0, ..., f_{n-1})| ≤ fixedSupportFactorialConst m lam R · 2^n · n! · ∏ i, ‖f_i‖_∞`.
This gives `n!`-growth in `n` at fixed support radius `R` (the prefactor grows super-polynomially
in `R`, so it does not by itself yield the full Schwartz-seminorm OS `E0'` condition). -/
theorem phi4R2Schwinger_fixed_support_factorial_bound {R : ℕ} (hR : 1 ≤ R)
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {n : ℕ} (f : Fin n → TestFnR2)
    (hf : ∀ i, (f i).SupportedIn R) :
    |phi4R2Schwinger m hm lam hlam n f| ≤
      fixedSupportFactorialConst m lam R * (2 : ℝ) ^ n * (n.factorial : ℝ) * ∏ i : Fin n, (f i).supNorm := by
  have hC1 : 1 ≤ fixedSupportFactorialConst m lam R := fixedSupportFactorialConst_ge_one hm hlam R
  cases n with
  | zero =>
    rw [phi4R2Schwinger_zero]
    simp only [abs_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Fin.prod_univ_zero]
    exact hC1
  | succ d =>
    by_cases hzero : ∃ i : Fin (d + 1), (f i).supNorm = 0
    · obtain ⟨i₀, hi₀⟩ := hzero
      have hf0 : ∀ x, (f i₀).toFun x = 0 := (TestFnR2.supNorm_eq_zero_iff _).mp hi₀
      let c : Fin (d + 1) → ℝ := fun i => if i = i₀ then 0 else 1
      have hfeq : (fun i => c i • f i) = f := funext fun i => by
        dsimp only [c]; split_ifs with h
        · subst h; ext x; simp [hf0 x]
        · ext x; simp
      have hprod0 : (∏ i : Fin (d + 1), c i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [c])
      have hS0 : phi4R2Schwinger m hm lam hlam (d + 1) f = 0 := by
        rw [← hfeq, phi4R2Schwinger_smul_all, hprod0, zero_mul]
      rw [hS0, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _))
        (Finset.prod_nonneg fun i _ => (f i).supNorm_nonneg)
    · push Not at hzero
      have hpos : ∀ i : Fin (d + 1), 0 < (f i).supNorm := fun i =>
        lt_of_le_of_ne (f i).supNorm_nonneg (Ne.symm (hzero i))
      let g : Fin (d + 1) → TestFnR2 := fun i => (f i).supNorm⁻¹ • f i
      have hg_supp : ∀ i, (g i).SupportedIn R := fun i => TestFnR2.supportedIn_smul _ (hf i)
      have hg_norm : ∀ i, (g i).supNorm = 1 := fun i => by
        dsimp only [g]; rw [TestFnR2.supNorm_smul, abs_of_pos (inv_pos.mpr (hpos i)), inv_mul_cancel₀ (hpos i).ne']
      have hf_eq : f = fun i => (f i).supNorm • g i := funext fun i => by
        ext x; dsimp only [g]; simp only [TestFnR2.smul_toFun]
        rw [← mul_assoc, mul_inv_cancel₀ (hpos i).ne', one_mul]
      conv_lhs => rw [hf_eq]
      rw [phi4R2Schwinger_smul_all, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => (f i).supNorm_nonneg)]
      have hbd := phi4R2Schwinger_abs_le hR m hm lam hlam g hg_supp
      rw [if_neg (Nat.succ_ne_zero d)] at hbd
      simp_rw [hg_norm, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hbd
      have h2n : ((d + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        exact_mod_cast Nat.lt_two_pow_self.le
      calc (∏ i : Fin (d + 1), (f i).supNorm) * |phi4R2Schwinger m hm lam hlam (d + 1) g|
          ≤ (∏ i : Fin (d + 1), (f i).supNorm) * (phiMomentConst m lam R (d + 1) * ((d + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (Finset.prod_nonneg fun i _ => (f i).supNorm_nonneg)
        _ ≤ (∏ i : Fin (d + 1), (f i).supNorm) * (phiMomentConst m lam R (d + 1) * (2 : ℝ) ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2n (phiMomentConst_nonneg _ _ _ _))
              (Finset.prod_nonneg fun i _ => (f i).supNorm_nonneg)
        _ = fixedSupportFactorialConst m lam R * (2 : ℝ) ^ (d + 1) * ((d + 1).factorial : ℝ) *
            ∏ i : Fin (d + 1), (f i).supNorm := by
            unfold phiMomentConst fixedSupportFactorialConst; ring

/-- **Strictly Non-Gaussian OS-Hilbert Witness & Separated-Time Persistence
(`phi4R2_os_hilbert_strict_nonGaussian_witness`):**
for EVERY `m > 0` and `lam > 0`, constructs concrete positive-time polynomials `P₂, P₄ : PosPolyR2`
built from `u4Scale` and `scaledBumpR2` (`StrictNonGaussian`) such that:
1. `phi4R2OSMkC P₂ ≠ 0` and `0 < ‖phi4R2OSMkC P₂‖`;
2. on `Phi4R2OSHilbertC`, the vacuum pairings satisfy `0 < (⟪Ω_ℂ, mkC P₂⟫_ℂ).re` and the
   connected 4-point Ursell combination is strictly negative:
   `(⟪Ω_ℂ, mkC P₄⟫_ℂ - 3 * (⟪Ω_ℂ, mkC P₂⟫_ℂ) ^ 2).re < 0` (reflecting the Euclidean `StrictNonGaussian`
   witness inside the complexified OS Hilbert space);
3. for the genuinely two-time excited correlation `t ↦ ⟪mkC P₂, e^{-i t H} mkC P₂⟫_ℂ`, there exists
   `δ > 0` such that `0 < (⟪mkC P₂, e^{-i t H} mkC P₂⟫_ℂ).re` for all `|t| < δ`. -/
theorem phi4R2_os_hilbert_strict_nonGaussian_witness (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    ∃ P₂ P₄ : PosPolyR2,
      phi4R2OSMkC m hm lam hlam P₂ ≠ 0 ∧ 0 < ‖phi4R2OSMkC m hm lam hlam P₂‖ ∧
      0 < (⟪phi4R2OSVacuumC m hm lam hlam, phi4R2OSMkC m hm lam hlam P₂⟫_ℂ).re ∧
      (⟪phi4R2OSVacuumC m hm lam hlam, phi4R2OSMkC m hm lam hlam P₄⟫_ℂ -
        3 * (⟪phi4R2OSVacuumC m hm lam hlam, phi4R2OSMkC m hm lam hlam P₂⟫_ℂ) ^ 2).re < 0 ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        0 < (⟪phi4R2OSMkC m hm lam hlam P₂,
          phi4R2TimeUnitaryC m hm lam hlam t (phi4R2OSMkC m hm lam hlam P₂)⟫_ℂ).re := by
  let ε₀ : ℝ := u4Scale m lam
  have hε0 : 0 < ε₀ := u4Scale_pos hm hlam
  have hε1 : ε₀ ≤ 1 := u4Scale_le_one m lam
  let h₀ : TestFnR2 := (scaledBumpR2 ε₀ hε0).massiveLap m
  have hh₀_posSupp : ∀ x : ℝ × ℝ, x.1 ≤ 0 → h₀.toFun x = 0 := fun x hx =>
    massiveLap_eq_zero_outside (m := m) (fun _ hy => scaledBumpR2_eq_zero_outside hε0 hε1 hy) x fun hmem => by
      simp only [Set.mem_prod, Set.mem_Icc] at hmem; linarith [hmem.1.1]
  let h₀p : PosTestFnR2 := ⟨h₀, hh₀_posSupp⟩
  let P₂ : PosPolyR2 := Finsupp.single [h₀p, h₀p] 1
  let P₄ : PosPolyR2 := Finsupp.single [h₀p, h₀p, h₀p, h₀p] 1
  have hS2_eq : phi4R2OSBilinFun m hm lam hlam posPolyOne P₂ =
      phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀] := by
    simp only [phi4R2OSBilinFun, posPolyOne, P₂, Finsupp.sum_single_index, zero_mul,
      one_mul, phi4R2ListSchwinger]
    congr 1; funext i; fin_cases i <;> rfl
  have hS4_eq : phi4R2OSBilinFun m hm lam hlam posPolyOne P₄ =
      phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] := by
    simp only [phi4R2OSBilinFun, posPolyOne, P₄, Finsupp.sum_single_index, zero_mul,
      one_mul, phi4R2ListSchwinger]
    congr 1; funext i; fin_cases i <;> rfl
  have hu4_neg : phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] -
      3 * (phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀]) ^ 2 < 0 := by
    have hlim : Tendsto (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 4 ![h₀, h₀, h₀, h₀] -
        3 * (torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 2 ![h₀, h₀]) ^ 2) atTop
        (nhds (phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] -
          3 * (phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀]) ^ 2)) :=
      (tendsto_torusSchwinger_subseq m hm lam hlam 4 ![h₀, h₀, h₀, h₀]).sub
        (((tendsto_torusSchwinger_subseq m hm lam hlam 2 ![h₀, h₀]).pow 2).const_mul 3)
    have hev : ∀ᶠ j in atTop,
        torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 4 ![h₀, h₀, h₀, h₀] -
          3 * (torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 2 ![h₀, h₀]) ^ 2 ≤
          -12 * lam * bumpL4 * ε₀ ^ (-(6 : ℝ)) :=
      (eventually_ge_atTop 3).mono fun j hj =>
        torus_u4_uniform_neg hm hlam (phi4R2Subseq m hm lam hlam j)
          (hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j))
    exact (le_of_tendsto hlim hev).trans_lt (by
      have h4 := bumpL4_pos; have hp : 0 < ε₀ ^ (-(6 : ℝ)) := Real.rpow_pos_of_pos hε0 _
      nlinarith [mul_pos (mul_pos hlam h4) hp])
  have hh₀_ne : ∃ x, h₀.toFun x ≠ 0 := by
    by_contra h0; push Not at h0
    have hsn : h₀.supNorm = 0 := (TestFnR2.supNorm_eq_zero_iff h₀).mpr h0
    have hsupp1 : h₀.SupportedIn 1 := TestFnR2.massiveLap_supportedIn m (scaledBumpR2_supportedIn hε0 hε1)
    have h40 : phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] = 0 := by
      have hb := phi4R2Schwinger_abs_le (R := 1) le_rfl m hm lam hlam ![h₀, h₀, h₀, h₀]
        (fun i => by fin_cases i <;> exact hsupp1)
      simp [Fin.sum_univ_four, hsn] at hb; exact hb
    have h20 : phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀] = 0 := by
      have hb := phi4R2Schwinger_abs_le (R := 1) le_rfl m hm lam hlam ![h₀, h₀]
        (fun i => by fin_cases i <;> exact hsupp1)
      simp [Fin.sum_univ_two, hsn] at hb; exact hb
    rw [h40, h20] at hu4_neg; norm_num at hu4_neg
  have hS2_pos : 0 < phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀] := phi4R2Schwinger2_pos m hm lam hlam hh₀_ne
  have hnorm_pos : 0 < ‖phi4R2OSMkC m hm lam hlam P₂‖ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (phi4R2OSVacuumC m hm lam hlam) (phi4R2OSMkC m hm lam hlam P₂)
    rw [phi4R2OSVacuumC_norm, one_mul, phi4R2OSVacuumC, phi4R2OSMkC_inner, hS2_eq,
      Complex.norm_real, Real.norm_of_nonneg hS2_pos.le] at hcs
    linarith
  have hcont : Continuous (fun t : ℝ => (⟪phi4R2OSMkC m hm lam hlam P₂,
      phi4R2TimeUnitaryC m hm lam hlam t (phi4R2OSMkC m hm lam hlam P₂)⟫_ℂ).re) :=
    Complex.continuous_re.comp ((innerSL ℂ (phi4R2OSMkC m hm lam hlam P₂)).continuous.comp
      (phi4R2TimeUnitaryC_strong_continuous m hm lam hlam (phi4R2OSMkC m hm lam hlam P₂)))
  have h0_pos : 0 < (⟪phi4R2OSMkC m hm lam hlam P₂,
      phi4R2TimeUnitaryC m hm lam hlam 0 (phi4R2OSMkC m hm lam hlam P₂)⟫_ℂ).re := by
    have hU0 : phi4R2TimeUnitaryC m hm lam hlam 0 (phi4R2OSMkC m hm lam hlam P₂) =
        phi4R2OSMkC m hm lam hlam P₂ := by
      unfold phi4R2TimeUnitaryC
      exact (phi4R2TransferSemigroupC m hm lam hlam).unitaryOp_zero _
    rw [hU0, inner_self_eq_norm_sq_to_K]
    change 0 < (((‖phi4R2OSMkC m hm lam hlam P₂‖ : ℝ) : ℂ) ^ 2).re
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_pos hnorm_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds h0_pos))
  refine ⟨P₂, P₄, norm_pos_iff.mp hnorm_pos, hnorm_pos, ?_, ?_, δ, hδ_pos, fun t ht =>
    hδ (by simpa [Real.dist_eq] using ht)⟩
  · rw [phi4R2OSVacuumC, phi4R2OSMkC_inner, hS2_eq]; simpa using hS2_pos
  · rw [phi4R2OSVacuumC, phi4R2OSMkC_inner, phi4R2OSMkC_inner, hS4_eq, hS2_eq]
    rw [show ((phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] : ℂ) -
        3 * (phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀] : ℂ) ^ 2) =
        ((phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] -
          3 * (phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀]) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    exact hu4_neg

/-- **Master Theorem (`phi4_2d_os_complex_time_master`):**
For EVERY mass `m > 0` and EVERY coupling `lam > 0`, packages the complex-time analytic
continuation and Minkowski time-evolution bridge for infinite-volume `ℝ²` interacting `φ⁴₂`:
1. Strong continuity of `T_t` (`t ≥ 0`) and `U_a` (`a ∈ ℝ`) on `Phi4R2OSHilbert`;
2. Holomorphic contraction semigroup `T_z` on `{z : ℂ | 0 < z.re}` with strongly continuous
   boundary Minkowski unitary group `e^{-i t H}` preserving `Ω_ℂ` and commuting with `U_a^ℂ`;
3. Complex-time correlations holomorphic on `{z | 0 < z.re}` (at fixed real spatial shift),
   bounded by `‖u‖ · ‖v‖`, matching `phi4R2OSBilinFun` on positive Euclidean time `t > 0`, and
   converging to `⟪u, e^{-i t H} v⟫_ℂ` on the imaginary axis `z = i t`;
4. Fixed-support factorial moment bound, strictly non-Gaussian OS-Hilbert witness with separated
   two-time positivity near `t = 0`, and non-Gaussianity against every Gaussian covariance. -/
theorem phi4_2d_os_complex_time_master (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    -- (1) Strong continuity on Phi4R2OSHilbert
    (∀ u : Phi4R2OSHilbert m hm lam hlam,
      Continuous (fun t : {t : ℝ // 0 ≤ t} => phi4R2TransferCLM m hm lam hlam t.1 t.2 u) ∧
      Continuous (fun a : ℝ => phi4R2SpaceCLM m hm lam hlam a u)) ∧
    -- (2) Holomorphic contraction semigroup T_z and boundary Minkowski unitary group e^{-i t H}
    (DifferentiableOn ℂ (phi4R2TransferHolC m hm lam hlam) {z : ℂ | 0 < z.re} ∧
     (∀ {z : ℂ}, 0 < z.re → ‖phi4R2TransferHolC m hm lam hlam z‖ ≤ 1) ∧
     (∀ u : Phi4R2OSHilbertC m hm lam hlam, Continuous (fun t : ℝ => phi4R2TimeUnitaryC m hm lam hlam t u)) ∧
     (∀ t : ℝ, phi4R2TimeUnitaryC m hm lam hlam t (phi4R2OSVacuumC m hm lam hlam) = phi4R2OSVacuumC m hm lam hlam) ∧
     (∀ t a u, phi4R2TimeUnitaryC m hm lam hlam t (phi4R2SpaceUnitaryC m hm lam hlam a u) =
       phi4R2SpaceUnitaryC m hm lam hlam a (phi4R2TimeUnitaryC m hm lam hlam t u))) ∧
    -- (3) Complex-time correlations at fixed real spatial shift
    (∀ P Q : PosPolyR2,
      DifferentiableOn ℂ (phi4R2TimeCorr m hm lam hlam P Q) {z : ℂ | 0 < z.re} ∧
      (∀ {z : ℂ}, 0 < z.re → ‖phi4R2TimeCorr m hm lam hlam P Q z‖ ≤
        ‖phi4R2OSMkC m hm lam hlam P‖ * ‖phi4R2OSMkC m hm lam hlam Q‖) ∧
      (∀ {t : ℝ} (ht : 0 < t), phi4R2TimeCorr m hm lam hlam P Q (t : ℂ) =
        (phi4R2OSBilinFun m hm lam hlam P (posPolyTimeShift t ht.le Q) : ℂ)) ∧
      (∀ t : ℝ, Tendsto (phi4R2TimeCorr m hm lam hlam P Q)
        (𝓝[{z : ℂ | 0 < z.re}] (Complex.I * (t : ℂ)))
        (𝓝 ⟪phi4R2OSMkC m hm lam hlam P, phi4R2TimeUnitaryC m hm lam hlam t (phi4R2OSMkC m hm lam hlam Q)⟫_ℂ))) ∧
    -- (4) Fixed-support factorial bound and strict non-Gaussian OS-Hilbert witness
    (∀ {R : ℕ}, 1 ≤ R → ∀ {n : ℕ} (f : Fin n → TestFnR2), (∀ i, (f i).SupportedIn R) →
      |phi4R2Schwinger m hm lam hlam n f| ≤
        fixedSupportFactorialConst m lam R * (2 : ℝ) ^ n * (n.factorial : ℝ) * ∏ i : Fin n, (f i).supNorm) ∧
    (∃ P₂ P₄ : PosPolyR2,
      phi4R2OSMkC m hm lam hlam P₂ ≠ 0 ∧
      (⟪phi4R2OSVacuumC m hm lam hlam, phi4R2OSMkC m hm lam hlam P₄⟫_ℂ -
        3 * (⟪phi4R2OSVacuumC m hm lam hlam, phi4R2OSMkC m hm lam hlam P₂⟫_ℂ) ^ 2).re < 0 ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        0 < (⟪phi4R2OSMkC m hm lam hlam P₂,
          phi4R2TimeUnitaryC m hm lam hlam t (phi4R2OSMkC m hm lam hlam P₂)⟫_ℂ).re) ∧
    (∀ G : TestFnR2 → TestFnR2 → ℝ,
      ¬ ((∀ f g : TestFnR2, phi4R2Schwinger m hm lam hlam 2 ![f, g] = G f g) ∧
         (∀ f : TestFnR2, phi4R2Schwinger m hm lam hlam 4 ![f, f, f, f] = 3 * (G f f) ^ 2))) := by
  refine ⟨fun u => ⟨phi4R2TransferCLM_strong_continuous m hm lam hlam u,
      phi4R2SpaceCLM_strong_continuous m hm lam hlam u⟩,
    ⟨phi4R2TransferHolC_differentiableOn m hm lam hlam,
     fun hz => phi4R2TransferHolC_norm_le m hm lam hlam hz,
     phi4R2TimeUnitaryC_strong_continuous m hm lam hlam,
     phi4R2TimeUnitaryC_vacuum m hm lam hlam,
     phi4R2TimeUnitaryC_comm_space m hm lam hlam⟩,
    fun P Q => ⟨phi4R2TimeCorr_holomorphic m hm lam hlam P Q,
     fun hz => phi4R2TimeCorr_norm_le m hm lam hlam P Q hz,
     fun ht => phi4R2TimeCorr_eq_euclidean m hm lam hlam P Q ht,
     phi4R2TimeCorr_tendsto_minkowski m hm lam hlam P Q⟩,
    fun {_} hR {_} f hf => phi4R2Schwinger_fixed_support_factorial_bound hR m hm lam hlam f hf, ?_,
    phi4R2_not_gaussian_any_covariance m hm lam hlam⟩
  obtain ⟨P₂, P₄, hne, _, _, hu4, htwo⟩ := phi4R2_os_hilbert_strict_nonGaussian_witness m hm lam hlam
  exact ⟨P₂, P₄, hne, hu4, htwo⟩

end

end SymmetryPhysics.QFT2D.Phi42D
