/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.CylinderOSMeasure
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# OS Null-Space Quotient, Cauchy Completion, Reconstructed Transfer Semigroup, and Unitary Equivalence for 2D `SU(2)` Yang–Mills

Completes the Osterwalder–Schrader (OS) reconstruction of 2D continuum `SU(2)` Yang–Mills theory
on the cylinder `S¹_L × ℝ` from the Euclidean cylinder form `cylOSForm` of
`YangMills2DCylinderOSMeasure`:

1. **OS Null-Space Quotient and Cauchy Completion (`CylOSPre`, `CylinderOSHilbert`, `cylOSEmbed`):**
   equips `CylPosObs` with the `SeminormedAddCommGroup` and `InnerProductSpace ℂ` induced by
   `cylOSForm`, forms the Hausdorff null-space quotient `SeparationQuotient (CylOSPre g2 L)`,
   and completes it to `CylinderOSHilbert := UniformSpace.Completion (SeparationQuotient ...)`.
2. **Reconstructed Time-Translation Transfer Semigroup (`cylTimeShift`, `cylTransferOp`):**
   proves direct `cylOSForm` contraction for positive Euclidean time shifts, extends uniquely to a
   bounded self-adjoint positive `C₀`-contraction semigroup `cylTransferOp` on `CylinderOSHilbert`.
3. **Unitary Equivalence with `YM2DHilbert` and Continuum Mass Gap:**
   constructs the explicit surjective linear isometry `cylinderOS_equiv_ym2dHilbert` intertwining
   `cylTransferOp` with `transferOp`, proves the reconstructed continuum mass gap theorem
   `cylinder_os_reconstructed_mass_gap` directly on `CylinderOSHilbert`, and proves the
   coupling-normalization comparison `su2_standard_vs_unscaled_gap_convention`.
-/

namespace EverythingIsALie.YangMills2D.CylinderOS
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix Real ENNReal BigOperators InnerProductSpace
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.YangMills2D.ContinuumOS
open MeasureTheory Filter _root_.Topology

noncomputable section

/-! ### 1. OS Pre-Hilbert Null-Space Quotient and Cauchy Completion (`CylinderOSHilbert`) -/

/-- Type synonym for `CylPosObs` carrying the OS pre-inner product induced by `cylOSForm g2 L`. -/
@[nolint unusedArguments]
def CylOSPre (g2 L : ℝ) (_hg2 : 0 < g2) (_hL : 0 < L) : Type := CylPosObs

instance instAddCommGroupCylOSPre (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    AddCommGroup (CylOSPre g2 L hg2 hL) :=
  inferInstanceAs (AddCommGroup CylPosObs)

instance instModuleCylOSPre (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    Module ℂ (CylOSPre g2 L hg2 hL) :=
  inferInstanceAs (Module ℂ CylPosObs)

instance instPreInnerProductSpaceCoreCylOSPre (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    PreInnerProductSpace.Core ℂ (CylOSPre g2 L hg2 hL) where
  inner F G := cylOSForm g2 L F G
  conj_inner_symm F G := cylOSForm_conj_symm hg2 hL G F
  re_inner_nonneg F := (cylOSForm_nonneg hg2 hL F).1
  add_left F₁ F₂ G := cylOSForm_add_left g2 L F₁ F₂ G
  smul_left F G c := cylOSForm_smul_left g2 L c F G

instance instSeminormedAddCommGroupCylOSPre (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    SeminormedAddCommGroup (CylOSPre g2 L hg2 hL) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance instInnerProductSpaceCylOSPre (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    InnerProductSpace ℂ (CylOSPre g2 L hg2 hL) :=
  InnerProductSpace.ofCore _

/-- **Reconstructed Continuum Physical Hilbert Space (`CylinderOSHilbert`):**
Cauchy completion of the Hausdorff OS null-space quotient `SeparationQuotient (CylOSPre g2 L)`,
carrying native Mathlib `InnerProductSpace ℂ` and `CompleteSpace` instances. -/
abbrev CylinderOSHilbert (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) : Type :=
  UniformSpace.Completion (SeparationQuotient (CylOSPre g2 L hg2 hL))

theorem cylinderOSHilbert_complete (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    CompleteSpace (CylinderOSHilbert g2 L hg2 hL) :=
  inferInstance

/-- Canonical linear identification `CylPosObs →ₗ[ℂ] CylOSPre g2 L hg2 hL`. -/
def toCylOSPre (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    CylPosObs →ₗ[ℂ] CylOSPre g2 L hg2 hL :=
  LinearMap.id

/-- Canonical linear embedding `CylPosObs →ₗ[ℂ] CylinderOSHilbert g2 L hg2 hL` through the
OS null-space quotient and completion. -/
def cylOSEmbed (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    CylPosObs →ₗ[ℂ] CylinderOSHilbert g2 L hg2 hL where
  toFun F :=
    UniformSpace.Completion.coe'
      (SeparationQuotient.mk (toCylOSPre g2 L hg2 hL F))
  map_add' F G := by
    change UniformSpace.Completion.coe'
      (SeparationQuotient.mk (toCylOSPre g2 L hg2 hL F + toCylOSPre g2 L hg2 hL G)) = _
    rw [SeparationQuotient.mk_add, UniformSpace.Completion.coe_add]
  map_smul' c F := by
    change UniformSpace.Completion.coe'
      (SeparationQuotient.mk (c • toCylOSPre g2 L hg2 hL F)) = _
    rw [SeparationQuotient.mk_smul, UniformSpace.Completion.coe_smul, RingHom.id_apply]

@[simp] theorem cylOSEmbed_inner {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F G : CylPosObs) :
    ⟪cylOSEmbed g2 L hg2 hL F, cylOSEmbed g2 L hg2 hL G⟫_ℂ = cylOSForm g2 L F G := by
  change ⟪UniformSpace.Completion.coe' (SeparationQuotient.mk (toCylOSPre g2 L hg2 hL F)),
    UniformSpace.Completion.coe' (SeparationQuotient.mk (toCylOSPre g2 L hg2 hL G))⟫_ℂ = _
  rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]; rfl

theorem cylOSEmbed_norm_sq {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F : CylPosObs) :
    ‖cylOSEmbed g2 L hg2 hL F‖ ^ 2 = (cylOSForm g2 L F F).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), cylOSEmbed_inner]; rfl

theorem cylOSEmbed_denseRange {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) :
    DenseRange (cylOSEmbed g2 L hg2 hL) := by
  change DenseRange (fun F : CylOSPre g2 L hg2 hL =>
    UniformSpace.Completion.coe'
      (SeparationQuotient.mk F : SeparationQuotient (CylOSPre g2 L hg2 hL)))
  exact UniformSpace.Completion.denseRange_coe.comp
    SeparationQuotient.surjective_mk.denseRange (UniformSpace.Completion.continuous_coe _)

/-! ### 2. Reconstructed Euclidean Time-Translation Transfer Semigroup (`cylTransferOp`) -/

/-- Raw Euclidean positive-time translation `t ↦ t + max 0 τ` on `CylPosObs`. -/
def cylTimeShift (τ : ℝ) : CylPosObs →ₗ[ℂ] CylPosObs :=
  Finsupp.lmapDomain ℂ ℂ fun a =>
    (⟨a.1.1 + max 0 τ, add_nonneg a.1.2 (le_max_left 0 τ)⟩, a.2)

lemma cylTimeShift_single {τ : ℝ} (hτ : 0 ≤ τ) (t : Set.Ici (0 : ℝ)) (n : ℕ) (c : ℂ) :
    cylTimeShift τ (Finsupp.single (t, n) c) =
      Finsupp.single (⟨t.1 + τ, add_nonneg t.2 hτ⟩, n) c := by
  simp only [cylTimeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, max_eq_right hτ]

lemma cylTimeShift_zero : cylTimeShift 0 = LinearMap.id := by
  refine LinearMap.ext fun F => ?_
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single a c =>
    simp [cylTimeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma cylTimeShift_add {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    cylTimeShift (τ₁ + τ₂) = (cylTimeShift τ₁).comp (cylTimeShift τ₂) := by
  refine LinearMap.ext fun F => ?_
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single a c =>
    simp only [LinearMap.comp_apply, cylTimeShift, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, max_eq_right (add_nonneg hτ₁ hτ₂), max_eq_right hτ₁,
      max_eq_right hτ₂]
    congr 2; ext; ring

lemma cylSliceCoeff_cylTimeShift (g2 L τ : ℝ) (F : CylPosObs) (n : ℕ) :
    cylSliceCoeff g2 L (cylTimeShift τ F) n =
      (Real.exp (-(g2 * L * su2Casimir n) * max 0 τ) : ℂ) * cylSliceCoeff g2 L F n := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]; ring
  | single a c =>
    simp only [cylTimeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      cylSliceCoeff_single, Finsupp.single_apply]
    by_cases h : a.2 = n
    · subst h
      rw [if_pos rfl, if_pos rfl]
      have hexp : -(g2 * L * su2Casimir a.2) * (a.1.1 + max 0 τ) =
          -(g2 * L * su2Casimir a.2) * max 0 τ + -(g2 * L * su2Casimir a.2) * a.1.1 := by ring
      rw [hexp, Real.exp_add, Complex.ofReal_mul]; ring
    · simp [h]

/-- Exact diagonal Fourier-sum evaluation of `(cylOSForm g2 L F F).re`. -/
lemma cylOSForm_self_eq_coeff_sum {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F : CylPosObs) :
    (cylOSForm g2 L F F).re =
      ∑ n ∈ (cylSliceCoeff g2 L F).support, ‖cylSliceCoeff g2 L F n‖ ^ 2 := by
  have h1 : cylOSForm g2 L F F =
      ⟪classFnToHilbert (charPoly (cylSliceCoeff g2 L F)),
        classFnToHilbert (charPoly (cylSliceCoeff g2 L F))⟫_ℂ := by
    rw [inner_classFnToHilbert_charPoly, cylOSForm_eq_slice_integral hg2 hL F F]
    exact integral_congr_ae (Eventually.of_forall fun U₀ => by
      simp [cylSliceFn_eq_charPoly])
  rw [h1, lp2_inner_eq_tsum]
  simp_rw [classFnToHilbert_charPoly_apply]
  rw [tsum_eq_sum (s := (cylSliceCoeff g2 L F).support) fun m hm => by
    simp [Finsupp.notMem_support_iff.mp hm]]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Direct contraction estimate for Euclidean time translation on `CylPosObs`. -/
theorem cylOSEmbed_cylTimeShift_norm_le {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (τ : ℝ)
    (F : CylPosObs) :
    ‖cylOSEmbed g2 L hg2 hL (cylTimeShift τ F)‖ ≤ ‖cylOSEmbed g2 L hg2 hL F‖ := by
  have hsq : ‖cylOSEmbed g2 L hg2 hL (cylTimeShift τ F)‖ ^ 2 ≤ ‖cylOSEmbed g2 L hg2 hL F‖ ^ 2 := by
    rw [cylOSEmbed_norm_sq, cylOSEmbed_norm_sq, cylOSForm_self_eq_coeff_sum hg2 hL,
      cylOSForm_self_eq_coeff_sum hg2 hL]
    have hsub : (cylSliceCoeff g2 L (cylTimeShift τ F)).support ⊆ (cylSliceCoeff g2 L F).support := by
      intro n hn
      rw [Finsupp.mem_support_iff, cylSliceCoeff_cylTimeShift] at hn
      rw [Finsupp.mem_support_iff]
      exact fun h0 => hn (by simp [h0])
    calc ∑ n ∈ (cylSliceCoeff g2 L (cylTimeShift τ F)).support,
            ‖cylSliceCoeff g2 L (cylTimeShift τ F) n‖ ^ 2
        ≤ ∑ n ∈ (cylSliceCoeff g2 L F).support,
            ‖cylSliceCoeff g2 L (cylTimeShift τ F) n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ ∑ n ∈ (cylSliceCoeff g2 L F).support, ‖cylSliceCoeff g2 L F n‖ ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [cylSliceCoeff_cylTimeShift, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), mul_pow]
          have hle : Real.exp (-(g2 * L * su2Casimir n) * max 0 τ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have h1 : 0 ≤ g2 * L * su2Casimir n :=
                mul_nonneg (mul_nonneg hg2.le hL.le) (su2Casimir_nonneg n)
              nlinarith [le_max_left (0 : ℝ) τ])
          exact mul_le_of_le_one_left (sq_nonneg _)
            (by nlinarith [Real.exp_pos (-(g2 * L * su2Casimir n) * max 0 τ)])
  nlinarith [norm_nonneg (cylOSEmbed g2 L hg2 hL (cylTimeShift τ F)),
    norm_nonneg (cylOSEmbed g2 L hg2 hL F)]

/-- Reconstructed Euclidean time-translation transfer semigroup on `CylinderOSHilbert`, obtained by
extending `cylTimeShift τ` uniquely from the dense subspace `cylOSEmbed` via contraction. -/
def cylTransferOp (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) (τ : ℝ) :
    CylinderOSHilbert g2 L hg2 hL →L[ℂ] CylinderOSHilbert g2 L hg2 hL :=
  ((cylOSEmbed g2 L hg2 hL).comp (cylTimeShift τ)).extendOfNorm (cylOSEmbed g2 L hg2 hL)

@[simp] theorem cylTransferOp_apply_embed {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (τ : ℝ)
    (F : CylPosObs) :
    cylTransferOp g2 L hg2 hL τ (cylOSEmbed g2 L hg2 hL F) =
      cylOSEmbed g2 L hg2 hL (cylTimeShift τ F) :=
  LinearMap.extendOfNorm_eq (cylOSEmbed_denseRange hg2 hL)
    ⟨1, fun F => by simpa using cylOSEmbed_cylTimeShift_norm_le hg2 hL τ F⟩ F

theorem cylTransferOp_norm_le_one {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (τ : ℝ) :
    ‖cylTransferOp g2 L hg2 hL τ‖ ≤ 1 :=
  LinearMap.opNorm_extendOfNorm_le (cylOSEmbed_denseRange hg2 hL) zero_le_one
    (fun F => by simpa using cylOSEmbed_cylTimeShift_norm_le hg2 hL τ F)

theorem cylTransferOp_zero {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) :
    cylTransferOp g2 L hg2 hL 0 = 1 := by
  ext v
  refine (cylOSEmbed_denseRange hg2 hL).induction_on v
    (isClosed_eq (cylTransferOp g2 L hg2 hL 0).continuous continuous_id) fun F => ?_
  rw [cylTransferOp_apply_embed, cylTimeShift_zero]; rfl

theorem cylTransferOp_add {g2 L τ₁ τ₂ : ℝ} (hg2 : 0 < g2) (hL : 0 < L)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    cylTransferOp g2 L hg2 hL (τ₁ + τ₂) =
      (cylTransferOp g2 L hg2 hL τ₁).comp (cylTransferOp g2 L hg2 hL τ₂) := by
  ext v
  refine (cylOSEmbed_denseRange hg2 hL).induction_on v
    (isClosed_eq (cylTransferOp g2 L hg2 hL (τ₁ + τ₂)).continuous
      ((cylTransferOp g2 L hg2 hL τ₁).comp (cylTransferOp g2 L hg2 hL τ₂)).continuous) fun F => ?_
  simp only [ContinuousLinearMap.comp_apply, cylTransferOp_apply_embed]
  rw [cylTimeShift_add hτ₁ hτ₂, LinearMap.comp_apply]

lemma cylOSForm_cylTimeShift_symm {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (τ : ℝ)
    (F G : CylPosObs) :
    cylOSForm g2 L (cylTimeShift τ F) G = cylOSForm g2 L F (cylTimeShift τ G) := by
  have heq : ∀ H₁ H₂ : CylPosObs,
      cylOSForm g2 L H₁ H₂ =
        ⟪classFnToHilbert (charPoly (cylSliceCoeff g2 L H₁)),
          classFnToHilbert (charPoly (cylSliceCoeff g2 L H₂))⟫_ℂ := fun H₁ H₂ => by
    rw [inner_classFnToHilbert_charPoly, cylOSForm_eq_slice_integral hg2 hL H₁ H₂]
    exact integral_congr_ae (Eventually.of_forall fun U₀ => by
      simp [cylSliceFn_eq_charPoly])
  rw [heq, heq, lp2_inner_eq_tsum, lp2_inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [classFnToHilbert_charPoly_apply, cylSliceCoeff_cylTimeShift, map_mul,
    Complex.conj_ofReal]; ring

theorem cylTransferOp_selfAdjoint {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (τ : ℝ)
    (u v : CylinderOSHilbert g2 L hg2 hL) :
    ⟪cylTransferOp g2 L hg2 hL τ u, v⟫_ℂ = ⟪u, cylTransferOp g2 L hg2 hL τ v⟫_ℂ := by
  refine (cylOSEmbed_denseRange hg2 hL).induction_on₂
    (isClosed_eq
      ((cylTransferOp g2 L hg2 hL τ).continuous.comp continuous_fst |>.inner continuous_snd)
      (continuous_fst.inner ((cylTransferOp g2 L hg2 hL τ).continuous.comp continuous_snd)))
    (fun F G => ?_) u v
  simp only [cylTransferOp_apply_embed, cylOSEmbed_inner]
  exact cylOSForm_cylTimeShift_symm hg2 hL τ F G

theorem cylTransferOp_pos {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (τ : ℝ)
    (v : CylinderOSHilbert g2 L hg2 hL) :
    0 ≤ (⟪v, cylTransferOp g2 L hg2 hL τ v⟫_ℂ).re ∧
      (⟪v, cylTransferOp g2 L hg2 hL τ v⟫_ℂ).im = 0 := by
  by_cases hτ : 0 ≤ τ
  · have hhalf : 0 ≤ τ / 2 := by linarith
    have hsplit : cylTransferOp g2 L hg2 hL τ v =
        cylTransferOp g2 L hg2 hL (τ / 2) (cylTransferOp g2 L hg2 hL (τ / 2) v) := by
      have hcomp := congr_arg (fun T => T v) (cylTransferOp_add hg2 hL hhalf hhalf)
      simpa [add_halves] using hcomp
    rw [hsplit, ← cylTransferOp_selfAdjoint hg2 hL (τ / 2)]
    exact ⟨inner_self_nonneg (𝕜 := ℂ) (x := cylTransferOp g2 L hg2 hL (τ / 2) v),
      inner_self_im (𝕜 := ℂ) (cylTransferOp g2 L hg2 hL (τ / 2) v)⟩
  · have hle : τ ≤ 0 := le_of_not_ge hτ
    have hshift : cylTimeShift τ = cylTimeShift 0 := by
      unfold cylTimeShift; simp [max_eq_left hle]
    have hop : cylTransferOp g2 L hg2 hL τ = 1 := by
      rw [cylTransferOp, hshift, ← cylTransferOp, cylTransferOp_zero]
    rw [hop]
    exact ⟨inner_self_nonneg (𝕜 := ℂ) (x := v), inner_self_im (𝕜 := ℂ) v⟩

/-! ### 3. Unitary Equivalence with `YM2DHilbert` and Strong Continuity -/

/-- Linear map sending a positive-time cylinder observable `F` to its `t = 0` time-slice state in
`YM2DHilbert = ℓ²(ℕ, ℂ)`. -/
def cylObsToYM2D (g2 L : ℝ) : CylPosObs →ₗ[ℂ] YM2DHilbert where
  toFun F := classFnToHilbert (charPoly (cylSliceCoeff g2 L F))
  map_add' F₁ F₂ := lp.ext <| funext fun n => by
    simp [classFnToHilbert_charPoly_apply, map_add]
  map_smul' c F := lp.ext <| funext fun n => by
    simp [classFnToHilbert_charPoly_apply, map_smul]

lemma cylObsToYM2D_inner {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F G : CylPosObs) :
    ⟪cylObsToYM2D g2 L F, cylObsToYM2D g2 L G⟫_ℂ = cylOSForm g2 L F G := by
  change ⟪classFnToHilbert (charPoly (cylSliceCoeff g2 L F)),
    classFnToHilbert (charPoly (cylSliceCoeff g2 L G))⟫_ℂ = cylOSForm g2 L F G
  rw [inner_classFnToHilbert_charPoly, cylOSForm_eq_slice_integral hg2 hL F G]
  exact integral_congr_ae (Eventually.of_forall fun U₀ => by
    simp [cylSliceFn_eq_charPoly])

lemma cylObsToYM2D_norm {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F : CylPosObs) :
    ‖cylObsToYM2D g2 L F‖ = ‖cylOSEmbed g2 L hg2 hL F‖ := by
  have hsq : ‖cylObsToYM2D g2 L F‖ ^ 2 = ‖cylOSEmbed g2 L hg2 hL F‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), cylObsToYM2D_inner hg2 hL, cylOSEmbed_norm_sq]; rfl
  nlinarith [norm_nonneg (cylObsToYM2D g2 L F), norm_nonneg (cylOSEmbed g2 L hg2 hL F)]

private def cylOSMapToYM2DCLM (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    CylinderOSHilbert g2 L hg2 hL →L[ℂ] YM2DHilbert :=
  (cylObsToYM2D g2 L).extendOfNorm (cylOSEmbed g2 L hg2 hL)

private def cylOSMapToYM2D (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    CylinderOSHilbert g2 L hg2 hL →ₗᵢ[ℂ] YM2DHilbert where
  toLinearMap := (cylOSMapToYM2DCLM g2 L hg2 hL).toLinearMap
  norm_map' v := by
    refine (cylOSEmbed_denseRange hg2 hL).induction_on v
      (isClosed_eq (cylOSMapToYM2DCLM g2 L hg2 hL).continuous.norm continuous_norm) fun F => ?_
    change ‖(cylObsToYM2D g2 L).extendOfNorm (cylOSEmbed g2 L hg2 hL)
        (cylOSEmbed g2 L hg2 hL F)‖ = ‖cylOSEmbed g2 L hg2 hL F‖
    rw [LinearMap.extendOfNorm_eq (cylOSEmbed_denseRange hg2 hL)
      ⟨1, fun H => by simp [cylObsToYM2D_norm hg2 hL H]⟩ F]
    exact cylObsToYM2D_norm hg2 hL F

private lemma cylOSMapToYM2D_apply_embed {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F : CylPosObs) :
    cylOSMapToYM2D g2 L hg2 hL (cylOSEmbed g2 L hg2 hL F) = cylObsToYM2D g2 L F :=
  LinearMap.extendOfNorm_eq (cylOSEmbed_denseRange hg2 hL)
    ⟨1, fun H => by simp [cylObsToYM2D_norm hg2 hL H]⟩ F

private lemma cylOSMapToYM2D_surjective {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) :
    Function.Surjective (cylOSMapToYM2D g2 L hg2 hL) := by
  let U := cylOSMapToYM2D g2 L hg2 hL
  let K : Submodule ℂ YM2DHilbert := LinearMap.range U.toLinearMap
  have hcomp : CompleteSpace K :=
    (U.isometry.isUniformInducing.isComplete_range).completeSpace_coe
  have hchar : ∀ n : ℕ, charKet n ∈ K := fun n => by
    refine ⟨cylOSEmbed g2 L hg2 hL (Finsupp.single (cylTimeZero, n) 1), ?_⟩
    change U (cylOSEmbed g2 L hg2 hL (Finsupp.single (cylTimeZero, n) 1)) =
      charKet n
    rw [cylOSMapToYM2D_apply_embed]
    refine lp.ext <| funext fun m => ?_
    simp [cylObsToYM2D, classFnToHilbert_charPoly_apply, cylSliceCoeff_single,
      charKet, lp.single_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]
  have horth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ψ hψ
    refine lp.ext <| funext fun n => ?_
    have h0 := (Submodule.mem_orthogonal K ψ).mp hψ (charKet n) (hchar n)
    simpa [inner_charKet_left] using h0
  have htop : K = ⊤ := by
    have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
    rw [← Submodule.orthogonal_orthogonal K, horth, Submodule.bot_orthogonal_eq_top]
  intro ψ
  have hmem : ψ ∈ K := htop ▸ Submodule.mem_top
  exact hmem

/-- **Explicit Unitary Equivalence between the OS-Reconstructed Hilbert Space and `YM2DHilbert`:**
surjective linear isometry `CylinderOSHilbert g2 L hg2 hL ≃ₗᵢ[ℂ] YM2DHilbert`. -/
def cylinderOS_equiv_ym2dHilbert (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    CylinderOSHilbert g2 L hg2 hL ≃ₗᵢ[ℂ] YM2DHilbert :=
  LinearIsometryEquiv.ofSurjective (cylOSMapToYM2D g2 L hg2 hL)
    (cylOSMapToYM2D_surjective hg2 hL)

@[simp] theorem cylinderOS_equiv_apply_embed {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L)
    (F : CylPosObs) :
    cylinderOS_equiv_ym2dHilbert g2 L hg2 hL (cylOSEmbed g2 L hg2 hL F) = cylObsToYM2D g2 L F :=
  cylOSMapToYM2D_apply_embed hg2 hL F

@[simp] theorem cylinderOS_equiv_apply_single_zero {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L)
    (n : ℕ) :
    cylinderOS_equiv_ym2dHilbert g2 L hg2 hL
      (cylOSEmbed g2 L hg2 hL (Finsupp.single (cylTimeZero, n) 1)) = charKet n := by
  rw [cylinderOS_equiv_apply_embed]
  refine lp.ext <| funext fun m => ?_
  simp [cylObsToYM2D, classFnToHilbert_charPoly_apply, cylSliceCoeff_single,
    charKet, lp.single_apply, Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- **Exact Intertwining of Transfer Semigroups:** the unitary equivalence
`cylinderOS_equiv_ym2dHilbert` intertwines the OS-reconstructed transfer semigroup `cylTransferOp`
with `transferOp` for every `τ : ℝ`. -/
theorem cylinderOS_equiv_intertwines_transferOp {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (τ : ℝ)
    (v : CylinderOSHilbert g2 L hg2 hL) :
    cylinderOS_equiv_ym2dHilbert g2 L hg2 hL (cylTransferOp g2 L hg2 hL τ v) =
      transferOp g2 L τ (cylinderOS_equiv_ym2dHilbert g2 L hg2 hL v) := by
  let U := cylinderOS_equiv_ym2dHilbert g2 L hg2 hL
  refine (cylOSEmbed_denseRange hg2 hL).induction_on v
    (isClosed_eq (U.continuous.comp (cylTransferOp g2 L hg2 hL τ).continuous)
      ((transferOp g2 L τ).continuous.comp U.continuous)) fun F => ?_
  rw [cylTransferOp_apply_embed, cylinderOS_equiv_apply_embed, cylinderOS_equiv_apply_embed]
  refine lp.ext <| funext fun n => ?_
  simp only [cylObsToYM2D, LinearMap.coe_mk, AddHom.coe_mk, classFnToHilbert_charPoly_apply,
    cylSliceCoeff_cylTimeShift, transferOp, diagOp_apply, transferWeight, Complex.real_smul]
  have hmax : max 0 (g2 * L * τ) = g2 * L * max 0 τ := by
    have hpos : 0 < g2 * L := mul_pos hg2 hL
    by_cases hτ : 0 ≤ τ
    · rw [max_eq_right hτ, max_eq_right (mul_nonneg hpos.le hτ)]
    · have hle : τ ≤ 0 := le_of_not_ge hτ
      rw [max_eq_left hle, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hpos.le hle), mul_zero]
  rw [hmax]
  congr 1; congr 1; congr 1; ring

/-- **Strong Continuity (`C₀`-Semigroup) of the OS-Reconstructed Transfer Semigroup:**
`cylTransferOp g2 L hg2 hL τ v → v` as `τ → 0⁺` for every `v : CylinderOSHilbert g2 L hg2 hL`. -/
theorem cylTransferOp_tendsto_zero {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L)
    (v : CylinderOSHilbert g2 L hg2 hL) :
    Tendsto (fun τ : ℝ => cylTransferOp g2 L hg2 hL τ v) (nhdsWithin 0 (Set.Ici 0)) (nhds v) := by
  let U := cylinderOS_equiv_ym2dHilbert g2 L hg2 hL
  have hlim : Tendsto (fun τ : ℝ => U.symm (transferOp g2 L τ (U v)))
      (nhdsWithin 0 (Set.Ici 0)) (nhds v) := by
    simpa [Function.comp_def, U.symm_apply_apply] using
      (U.symm.continuous.tendsto (U v)).comp (transferOp_tendsto_zero g2 L (U v))
  refine hlim.congr fun τ => ?_
  rw [← cylinderOS_equiv_intertwines_transferOp hg2 hL τ v, U.symm_apply_apply]

/-! ### 4. Reconstructed Continuum Mass Gap on `CylinderOSHilbert` and Coupling Convention -/

/-- Reconstructed gauge-invariant vacuum state `|Ω⟩ = cylOSEmbed(δ_{(0,0)})` in `CylinderOSHilbert`. -/
def cylVacuumState (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) : CylinderOSHilbert g2 L hg2 hL :=
  cylOSEmbed g2 L hg2 hL (Finsupp.single (cylTimeZero, 0) 1)

/-- Orthogonal complement `(ℂ ∙ cylVacuumState)ᗮ` in `CylinderOSHilbert`. -/
def cylVacuumOrth (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) :
    Submodule ℂ (CylinderOSHilbert g2 L hg2 hL) :=
  (ℂ ∙ cylVacuumState g2 L hg2 hL)ᗮ

/-- Vacuum-subtracted orthogonal projection in `CylinderOSHilbert`. -/
def cylVacuumSubtracted (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L)
    (v : CylinderOSHilbert g2 L hg2 hL) : CylinderOSHilbert g2 L hg2 hL :=
  v - ⟪cylVacuumState g2 L hg2 hL, v⟫_ℂ • cylVacuumState g2 L hg2 hL

/-- Fundamental spin-`1/2` Polyakov-loop state `cylOSEmbed(δ_{(0,1)})` in `CylinderOSHilbert`. -/
def cylFundState (g2 L : ℝ) (hg2 : 0 < g2) (hL : 0 < L) : CylinderOSHilbert g2 L hg2 hL :=
  cylOSEmbed g2 L hg2 hL (Finsupp.single (cylTimeZero, 1) 1)

/-- **Reconstructed Continuum Mass Gap Theorem Directly on `CylinderOSHilbert`:**
establishes strict positivity `Δ = (3/4) g² L > 0`, unique vacuum for all `τ > 0`, exact spectral
gap contraction on `cylVacuumOrth`, exact sharpness on `cylFundState`, and exponential clustering
of all connected correlators directly on the OS-reconstructed Hilbert space. -/
theorem cylinder_os_reconstructed_mass_gap {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) :
    0 < su2ContinuumMassGap g2 L ∧
    (∀ τ : ℝ, 0 < τ → ∀ v : CylinderOSHilbert g2 L hg2 hL,
      cylTransferOp g2 L hg2 hL τ v = v ↔ v ∈ ℂ ∙ cylVacuumState g2 L hg2 hL) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∀ v ∈ cylVacuumOrth g2 L hg2 hL,
      ‖cylTransferOp g2 L hg2 hL τ v‖ ≤ Real.exp (-su2ContinuumMassGap g2 L * τ) * ‖v‖) ∧
    (cylFundState g2 L hg2 hL ∈ cylVacuumOrth g2 L hg2 hL ∧
      ‖cylFundState g2 L hg2 hL‖ = 1 ∧
      ∀ τ : ℝ, 0 ≤ τ →
        ‖cylTransferOp g2 L hg2 hL τ (cylFundState g2 L hg2 hL)‖ =
          Real.exp (-su2ContinuumMassGap g2 L * τ)) ∧
    (∀ τ : ℝ, 0 ≤ τ → ∀ u v : CylinderOSHilbert g2 L hg2 hL,
      ‖⟪u, cylTransferOp g2 L hg2 hL τ v⟫_ℂ -
          ⟪u, cylVacuumState g2 L hg2 hL⟫_ℂ * ⟪cylVacuumState g2 L hg2 hL, v⟫_ℂ‖ ≤
        Real.exp (-su2ContinuumMassGap g2 L * τ) *
          ‖cylVacuumSubtracted g2 L hg2 hL u‖ * ‖cylVacuumSubtracted g2 L hg2 hL v‖) := by
  let U := cylinderOS_equiv_ym2dHilbert g2 L hg2 hL
  have hΩ : U (cylVacuumState g2 L hg2 hL) = vacuumState :=
    cylinderOS_equiv_apply_single_zero hg2 hL 0
  have hF1 : U (cylFundState g2 L hg2 hL) = charKet 1 :=
    cylinderOS_equiv_apply_single_zero hg2 hL 1
  have hmem_orth : ∀ v : CylinderOSHilbert g2 L hg2 hL,
      v ∈ cylVacuumOrth g2 L hg2 hL ↔ U v ∈ vacuumOrth := fun v => by
    rw [cylVacuumOrth, vacuumOrth, Submodule.mem_orthogonal_singleton_iff_inner_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right, ← hΩ, U.inner_map_map]
  obtain ⟨hpos, hgap, ⟨hf1_orth, hf1_norm, hf1_sharp⟩, hclust⟩ :=
    ym2d_su2_continuum_mass_gap hg2 hL
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · intro τ hτ v
    have hfix : cylTransferOp g2 L hg2 hL τ v = v ↔ transferOp g2 L τ (U v) = U v := by
      rw [← cylinderOS_equiv_intertwines_transferOp hg2 hL τ v]
      exact U.injective.eq_iff.symm
    rw [hfix, transferOp_unique_vacuum hg2 hL hτ (U v), Submodule.mem_span_singleton,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, U.injective ?_⟩
      rw [map_smul, hΩ, hc]
    · rintro ⟨c, rfl⟩
      exact ⟨c, by rw [map_smul, hΩ]⟩
  · intro τ hτ v hv
    rw [← U.norm_map (cylTransferOp g2 L hg2 hL τ v),
      cylinderOS_equiv_intertwines_transferOp hg2 hL τ v, ← U.norm_map v]
    exact hgap τ hτ (U v) ((hmem_orth v).mp hv)
  · refine ⟨(hmem_orth _).mpr (hF1 ▸ hf1_orth), ?_, fun τ hτ => ?_⟩
    · rw [← U.norm_map, hF1, hf1_norm]
    · rw [← U.norm_map, cylinderOS_equiv_intertwines_transferOp hg2 hL τ, hF1]
      exact hf1_sharp τ hτ
  · intro τ hτ u v
    have hsub : ∀ w : CylinderOSHilbert g2 L hg2 hL,
        U (cylVacuumSubtracted g2 L hg2 hL w) = vacuumSubtracted (U w) := fun w => by
      simp only [cylVacuumSubtracted, vacuumSubtracted, map_sub, map_smul, hΩ]
      rw [← U.inner_map_map, hΩ]
    have hinner1 : ⟪u, cylTransferOp g2 L hg2 hL τ v⟫_ℂ = ⟪U u, transferOp g2 L τ (U v)⟫_ℂ := by
      rw [← U.inner_map_map, cylinderOS_equiv_intertwines_transferOp hg2 hL τ v]
    have hinner2 : ⟪u, cylVacuumState g2 L hg2 hL⟫_ℂ = ⟪U u, vacuumState⟫_ℂ := by
      rw [← U.inner_map_map, hΩ]
    have hinner3 : ⟪cylVacuumState g2 L hg2 hL, v⟫_ℂ = ⟪vacuumState, U v⟫_ℂ := by
      rw [← U.inner_map_map, hΩ]
    rw [hinner1, hinner2, hinner3, ← U.norm_map (cylVacuumSubtracted g2 L hg2 hL u),
      ← U.norm_map (cylVacuumSubtracted g2 L hg2 hL v), hsub u, hsub v]
    exact hclust τ hτ (U u) (U v)

/-- **Coupling-Normalization Comparison (`e^{-g² L C₂ t}` vs. Standard `H = (g² L / 2) C₂`):**
in the unscaled heat-kernel convention `e^{-g² L C₂ t}`, the `SU(2)` mass gap is `(3 / 4) g² L`;
under the standard Hamiltonian normalization `H = (g² L / 2) C₂` (obtained at `g2_std = g2 / 2`,
matching `U(1)`'s `H = (g² L / 2) n²` whose gap is `u1ContinuumMassGap g2 L = (1 / 2) g² L`),
the `SU(2)` transfer eigenvalues are `exp(-((g² L / 2) C₂(n/2)) τ)` and the `SU(2)` mass gap is
`(3 / 8) g² L = (3 / 4) * u1ContinuumMassGap g2 L`. -/
theorem su2_standard_vs_unscaled_gap_convention {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) :
    su2ContinuumMassGap g2 L = (3 / 4 : ℝ) * g2 * L ∧
    su2ContinuumMassGap (g2 / 2) L = (3 / 8 : ℝ) * g2 * L ∧
    u1ContinuumMassGap g2 L = (1 / 2 : ℝ) * g2 * L ∧
    su2ContinuumMassGap (g2 / 2) L / u1ContinuumMassGap g2 L = 3 / 4 ∧
    (∀ τ : ℝ, 0 ≤ τ → ∀ n : ℕ,
      (transferOp (g2 / 2) L τ (charKet n)) n =
        (Real.exp (-((g2 * L / 2) * su2Casimir n) * τ) : ℂ)) := by
  refine ⟨rfl, ?_, rfl, ?_, fun τ hτ n => ?_⟩
  · unfold su2ContinuumMassGap; ring
  · unfold su2ContinuumMassGap u1ContinuumMassGap
    field_simp [hg2.ne', hL.ne']
  · rw [transferOp_apply (by linarith) hL.le hτ]
    simp only [charKet, lp.single_apply, Pi.single_apply, ite_true, Complex.real_smul, mul_one]
    congr 2; ring

end

end EverythingIsALie.YangMills2D.CylinderOS
