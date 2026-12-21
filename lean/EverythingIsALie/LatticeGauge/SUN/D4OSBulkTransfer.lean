/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4OSBulkSemigroup
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Single-Plaquette OS Sector Transfer Semigroup, 3D Spatial Unitaries & Prefactor-Free Bound `‖T_1‖ ≤ e⁻¹`

Constructs the infinite-volume Osterwalder–Schrader (OS) Euclidean time-transfer semigroup and
3D spatial translation unitary group on `BulkOSHilbert` (the closed span of single-plaquette
fields with the vacuum removed; multi-plaquette products and Wilson loops are outside this sector)
for coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory for all `N ≥ 2` (including pure
`SU(3)` Yang–Mills, the QCD gauge group), and establishes the prefactor-free operator-norm bound
`‖T_1‖ ≤ e⁻¹` on this sector:

1. **Bounded Self-Adjoint Transfer Semigroup `bulkTransferOp` & Prefactor-Free Norm Bound:** Extends
   `timeShiftObs k` to `bulkTransferOp N hW k : BulkOSHilbert N β hW →L[ℂ] BulkOSHilbert N β hW`,
   proving the semigroup law `T_k = T_1^k`, self-adjointness `T_k† = T_k`, positivity on even steps
   `0 ≤ ⟪u, T_{2k} u⟫`, prefactor-free operator-norm bound `‖T_k‖ ≤ e⁻ᵏ` (`‖T_1‖ ≤ e⁻¹ < 1`), real
   eigenvalue bound `|λ| ≤ e⁻¹` (excitation energy `E = -log |λ| ≥ 1`), and strict non-vacuity on
   `InVarPosWindow N β`.
2. **3D Spatial Translation Unitary Group `bulkSpatialShift`:** Constructs the unitary group
   `bulkSpatialShift N hW a : BulkOSHilbert N β hW ≃ₗᵢ[ℂ] BulkOSHilbert N β hW` for `a : Fin 3 → ℤ`,
   proving the group law and exact commutation with `bulkTransferOp`.
3. **Benchmarks & Master Theorem:** `su3_ym_os_bulk_transfer_gap_benchmark` (pure `SU(3)`
   Yang–Mills, the QCD gauge group) and `coupled_4d_suN_os_bulk_transfer_master` (`∀ N ≥ 2`).
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators InnerProductSpace
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.SUND4Bulk Filter Topology
open EverythingIsALie.LatticeGauge.SU2D4Bulk (shiftSiteZ4)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 PlaqZ4)
noncomputable section

/-! ### 1. Bounded Self-Adjoint Transfer Semigroup & Spectral Mass Gap on `BulkOSHilbert` -/

private def preBulkTransferLinear (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    BulkOSPreHilbert N β hW →ₗ[ℂ] BulkOSPreHilbert N β hW :=
  (osNullInf N β hW).liftQ ((osPreEmbedInf N β hW).comp (timeShiftObs k)) fun _ hf =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (osNullInf N β hW)).mpr
      (timeShiftObs_mem_osNullInf N hW k hf))

private lemma preBulkTransferLinear_mk (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (f : PosTimePlaqObsZ4) :
    preBulkTransferLinear N hW k (osPreEmbedInf N β hW f) = osPreEmbedInf N β hW (timeShiftObs k f) := rfl

private lemma preBulkTransferLinear_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (u : BulkOSPreHilbert N β hW) :
    ‖preBulkTransferLinear N hW k u‖ ≤ Real.exp (-(k : ℝ)) * ‖u‖ := by
  rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
  have hEq : ∀ g : PosTimePlaqObsZ4, ‖osPreEmbedInf N β hW g‖ = ‖osEmbedInf N β hW g‖ := fun g =>
    ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := BulkOSPreHilbert N β hW)).norm_map _).symm
  change ‖preBulkTransferLinear N hW k (osPreEmbedInf N β hW f)‖ ≤ Real.exp (-(k : ℝ)) * ‖osPreEmbedInf N β hW f‖
  rw [preBulkTransferLinear_mk, hEq, hEq]
  exact osEmbedInf_timeShift_norm_le N hW k f

private def preBulkTransferOp (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    BulkOSPreHilbert N β hW →L[ℂ] BulkOSPreHilbert N β hW :=
  (preBulkTransferLinear N hW k).mkContinuous (Real.exp (-(k : ℝ))) (preBulkTransferLinear_norm_le N hW k)

/-- **Infinite-Volume OS Transfer Semigroup `bulkTransferOp`:** unique continuous linear extension
of the `k`-step Euclidean time shift to the complete complex OS Hilbert space `BulkOSHilbert`. -/
def bulkTransferOp (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    BulkOSHilbert N β hW →L[ℂ] BulkOSHilbert N β hW :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp (preBulkTransferOp N hW k)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ))

@[simp] lemma bulkTransferOp_coe (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (u : BulkOSPreHilbert N β hW) :
    bulkTransferOp N hW k (u : BulkOSHilbert N β hW) = (preBulkTransferOp N hW k u : BulkOSHilbert N β hW) := by
  unfold bulkTransferOp
  exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

@[simp] theorem bulkTransferOp_osEmbedInf (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (f : PosTimePlaqObsZ4) :
    bulkTransferOp N hW k (osEmbedInf N β hW f) = osEmbedInf N β hW (timeShiftObs k f) :=
  bulkTransferOp_coe N hW k (osPreEmbedInf N β hW f)

/-- **Semigroup Identity:** `bulkTransferOp 0 = 1`. -/
theorem bulkTransferOp_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    bulkTransferOp N hW 0 = 1 := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (bulkTransferOp N hW 0).continuous continuous_id) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change bulkTransferOp N hW 0 (osEmbedInf N β hW f) = osEmbedInf N β hW f
  rw [bulkTransferOp_osEmbedInf, timeShiftObs_apply_zero]

/-- **Semigroup Composition Law:** `bulkTransferOp (k₁ + k₂) = bulkTransferOp k₁ ∘L bulkTransferOp k₂`. -/
theorem bulkTransferOp_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k₁ k₂ : ℕ) :
    bulkTransferOp N hW (k₁ + k₂) = (bulkTransferOp N hW k₁).comp (bulkTransferOp N hW k₂) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (bulkTransferOp N hW (k₁ + k₂)).continuous
      ((bulkTransferOp N hW k₁).comp (bulkTransferOp N hW k₂)).continuous) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change bulkTransferOp N hW (k₁ + k₂) (osEmbedInf N β hW f) =
    bulkTransferOp N hW k₁ (bulkTransferOp N hW k₂ (osEmbedInf N β hW f))
  rw [bulkTransferOp_osEmbedInf, bulkTransferOp_osEmbedInf, bulkTransferOp_osEmbedInf, timeShiftObs_apply_add]

/-- **Power Form of the Transfer Semigroup:** `bulkTransferOp k = (bulkTransferOp 1) ^ k`. -/
theorem bulkTransferOp_eq_pow (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    bulkTransferOp N hW k = (bulkTransferOp N hW 1) ^ k := by
  induction k with
  | zero => simp [bulkTransferOp_zero]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ← ih, ← bulkTransferOp_add, add_comm]

/-- **Exact Symmetry / Self-Adjointness on `BulkOSHilbert`:**
`⟪T_k u, v⟫ = ⟪u, T_k v⟫` for all `u, v : BulkOSHilbert N β hW`. -/
theorem bulkTransferOp_inner_left (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (u v : BulkOSHilbert N β hW) :
    ⟪bulkTransferOp N hW k u, v⟫_ℂ = ⟪u, bulkTransferOp N hW k v⟫_ℂ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq (((bulkTransferOp N hW k).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((bulkTransferOp N hW k).continuous.comp continuous_snd))) fun x y => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ y with ⟨g, rfl⟩
  change ⟪bulkTransferOp N hW k (osEmbedInf N β hW f), osEmbedInf N β hW g⟫_ℂ =
    ⟪osEmbedInf N β hW f, bulkTransferOp N hW k (osEmbedInf N β hW g)⟫_ℂ
  rw [bulkTransferOp_osEmbedInf, bulkTransferOp_osEmbedInf, osEmbedInf_inner, osEmbedInf_inner]
  exact osInnerInf_timeShift_left_eq_right N hW k f g

theorem bulkTransferOp_isSymmetric (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    (bulkTransferOp N hW k).toLinearMap.IsSymmetric :=
  bulkTransferOp_inner_left N hW k

theorem bulkTransferOp_isSelfAdjoint (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    IsSelfAdjoint (bulkTransferOp N hW k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (bulkTransferOp_isSymmetric N hW k)

theorem bulkTransferOp_adjoint (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    ContinuousLinearMap.adjoint (bulkTransferOp N hW k) = bulkTransferOp N hW k :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (bulkTransferOp_isSelfAdjoint N hW k)

/-- **Positivity on Even Steps (`T_{2k} = T_k† T_k ≥ 0`):** for every `k : ℕ` and
`u : BulkOSHilbert N β hW`, `⟪u, T_{2k} u⟫` is real and nonnegative (`= ‖T_k u‖²`). -/
theorem bulkTransferOp_even_pos (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (u : BulkOSHilbert N β hW) :
    0 ≤ (⟪u, bulkTransferOp N hW (2 * k) u⟫_ℂ).re ∧ (⟪u, bulkTransferOp N hW (2 * k) u⟫_ℂ).im = 0 := by
  have hEq : ⟪u, bulkTransferOp N hW (2 * k) u⟫_ℂ = ⟪bulkTransferOp N hW k u, bulkTransferOp N hW k u⟫_ℂ := by
    rw [two_mul, bulkTransferOp_add, ContinuousLinearMap.comp_apply, bulkTransferOp_inner_left]
  rw [hEq, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact sq_nonneg _

/-- **Pointwise Sharp Contraction on `BulkOSHilbert`:** `‖T_k u‖ ≤ e⁻ᵏ ‖u‖` for all `u`. -/
theorem bulkTransferOp_norm_apply_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (u : BulkOSHilbert N β hW) :
    ‖bulkTransferOp N hW k u‖ ≤ Real.exp (-(k : ℝ)) * ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (bulkTransferOp N hW k).continuous.norm (continuous_const.mul continuous_norm)) fun x => ?_
  rw [bulkTransferOp_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact preBulkTransferLinear_norm_le N hW k x

/-- **Sharp Operator-Norm Mass Gap:** `‖bulkTransferOp k‖ ≤ e⁻ᵏ` (no `10²⁰` prefactor,
uniform in `N ≥ 2` and `β ∈ InGapWindow`). -/
theorem bulkTransferOp_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    ‖bulkTransferOp N hW k‖ ≤ Real.exp (-(k : ℝ)) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le (bulkTransferOp_norm_apply_le N hW k)

/-- **One-Step Operator-Norm Spectral Gap:** `‖bulkTransferOp 1‖ ≤ e⁻¹`. -/
theorem bulkTransferOp_one_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    ‖bulkTransferOp N hW 1‖ ≤ Real.exp (-1) := by
  simpa using bulkTransferOp_norm_le N hW 1

theorem bulkTransferOp_one_norm_lt_one (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    ‖bulkTransferOp N hW 1‖ < 1 :=
  (bulkTransferOp_one_norm_le N hW).trans_lt
    (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num))

/-- **Spectral / Eigenvalue Mass-Gap Corollary:** every eigenvalue `μ : ℂ` of `bulkTransferOp 1`
on `BulkOSHilbert` is real and satisfies `|μ.re| ≤ e⁻¹`. -/
theorem bulkTransferOp_eigenvalue_bound (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : BulkOSHilbert N β hW} (hv : v ≠ 0) {μ : ℂ} (hEig : bulkTransferOp N hW 1 v = μ • v) :
    μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1) := by
  have hIm : μ.im = 0 := by
    have h1 : ⟪bulkTransferOp N hW 1 v, v⟫_ℂ = ⟪v, bulkTransferOp N hW 1 v⟫_ℂ :=
      bulkTransferOp_inner_left N hW 1 v v
    rw [hEig, inner_smul_left, inner_smul_right] at h1
    have hvv : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    have hConj : starRingEnd ℂ μ = μ := mul_right_cancel₀ hvv h1
    have hImEq := congrArg Complex.im hConj
    simp only [Complex.conj_im] at hImEq; linarith
  have hNorm : ‖μ‖ ≤ Real.exp (-1) := by
    have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 : ‖μ‖ * ‖v‖ ≤ Real.exp (-1) * ‖v‖ := by
      calc ‖μ‖ * ‖v‖ = ‖μ • v‖ := (norm_smul μ v).symm
        _ = ‖bulkTransferOp N hW 1 v‖ := by rw [hEig]
        _ ≤ Real.exp (-1) * ‖v‖ := by simpa using bulkTransferOp_norm_apply_le N hW 1 v
    exact le_of_mul_le_mul_right h1 hvPos
  have hAbs : |μ.re| = ‖μ‖ := by
    have hμ : μ = (μ.re : ℂ) := Complex.ext rfl hIm
    conv_rhs => rw [hμ]
    rw [Complex.norm_real, Real.norm_eq_abs]
  exact ⟨hIm, hAbs.le.trans hNorm⟩

/-- **Physical Excitation Energy Gap (`E = -log |μ| ≥ 1`):** every nonzero eigenvalue `μ` of
`bulkTransferOp 1` has energy `-log |μ.re| ≥ 1`. -/
theorem bulkTransferOp_energy_gap (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : BulkOSHilbert N β hW} (hv : v ≠ 0) {μ : ℂ} (hμ : μ ≠ 0)
    (hEig : bulkTransferOp N hW 1 v = μ • v) :
    1 ≤ -Real.log |μ.re| := by
  obtain ⟨hIm, hLe⟩ := bulkTransferOp_eigenvalue_bound N hW hv hEig
  have hReNe : μ.re ≠ 0 := fun h0 => hμ (Complex.ext h0 hIm)
  have hLog := Real.log_le_log (abs_pos.mpr hReNe) hLe
  rw [Real.log_exp] at hLog; linarith

/-- **Strict Non-Vacuity of the Transfer Semigroup Domain:** for all `N ≥ 2` and
`β ∈ InVarPosWindow N β`, there exists `v ≠ 0` in `BulkOSHilbert` with `1 / (4 N²) ≤ ‖v‖²`
obeying the sharp exponential contraction `‖T_k v‖ ≤ e⁻ᵏ ‖v‖` for all `k : ℕ`. -/
theorem bulkTransferOp_exists_nonzero_domain {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hV : InVarPosWindow N β) :
    ∃ v : BulkOSHilbert N β (inGapWindow_of_varPosWindow hN hV),
      v ≠ 0 ∧ 1 / (4 * (N : ℝ) ^ 2) ≤ ‖v‖ ^ 2 ∧
      ∀ k : ℕ, ‖bulkTransferOp N (inGapWindow_of_varPosWindow hN hV) k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖ := by
  obtain ⟨v, hv, hLo⟩ := bulkOSHilbert_nontrivial hN hV
  exact ⟨v, hv, hLo, fun k => bulkTransferOp_norm_apply_le N (inGapWindow_of_varPosWindow hN hV) k v⟩

/-! ### 2. 3D Spatial Translation Unitary Group `bulkSpatialShift` on `BulkOSHilbert` -/

/-- Pure 3D spatial translation vector `(a₀, a₁, a₂, 0) : SiteZ4` leaving Euclidean time fixed. -/
def spatialShiftVec (a : Fin 3 → ℤ) : SiteZ4 :=
  fun μ => if h : μ.1 < 3 then a ⟨μ.1, h⟩ else 0

lemma spatialShiftVec_time (a : Fin 3 → ℤ) : spatialShiftVec a 3 = 0 := by simp [spatialShiftVec]

lemma spatialShiftVec_zero : spatialShiftVec 0 = 0 :=
  funext fun μ => by unfold spatialShiftVec; split_ifs <;> simp

lemma spatialShiftVec_add (a b : Fin 3 → ℤ) :
    (fun μ => spatialShiftVec a μ + spatialShiftVec b μ) = spatialShiftVec (a + b) :=
  funext fun μ => by unfold spatialShiftVec; split_ifs <;> simp

lemma spatialShiftVec_neg (a : Fin 3 → ℤ) :
    (fun μ => -(spatialShiftVec a μ)) = spatialShiftVec (-a) :=
  funext fun μ => by unfold spatialShiftVec; split_ifs <;> simp

/-- Exact commutation between 3D spatial translations and site-plane time reflection. -/
lemma timeReflectPlaq_shiftSpatial (a : Fin 3 → ℤ) (p : PlaqZ4) :
    timeReflectPlaq (shiftPlaqZ4 (spatialShiftVec a) p) =
      shiftPlaqZ4 (spatialShiftVec a) (timeReflectPlaq p) := by
  unfold timeReflectPlaq shiftPlaqZ4; dsimp only
  split_ifs with h
  · refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases h3 : ρ = 3
    · subst h3; simp [shiftSiteZ4, spatialShiftVec_time]
    · simp [Function.update_of_ne h3, shiftSiteZ4]
  · refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases h3 : ρ = 3
    · subst h3; simp [timeReflectSite, shiftSiteZ4, spatialShiftVec_time]
    · simp [timeReflectSite, Function.update_of_ne h3, shiftSiteZ4]

private def spatialShiftPlaqFun (a : Fin 3 → ℤ) (p : PosTimePlaqZ4) : PosTimePlaqZ4 :=
  ⟨shiftPlaqZ4 (spatialShiftVec a) p.1, by
    change 0 ≤ p.1.2 3 + spatialShiftVec a 3
    rw [spatialShiftVec_time, add_zero]; exact p.2⟩

/-- 3D spatial translation equivalence on `PosTimePlaqZ4`. -/
def spatialShiftPlaq (a : Fin 3 → ℤ) : PosTimePlaqZ4 ≃ PosTimePlaqZ4 where
  toFun := spatialShiftPlaqFun a
  invFun := spatialShiftPlaqFun (-a)
  left_inv p := Subtype.ext (by
    change shiftPlaqZ4 (spatialShiftVec (-a)) (shiftPlaqZ4 (spatialShiftVec a) p.1) = p.1
    rw [shiftPlaqZ4_add_vec, spatialShiftVec_add, neg_add_cancel, spatialShiftVec_zero, shiftPlaqZ4_zero_vec])
  right_inv p := Subtype.ext (by
    change shiftPlaqZ4 (spatialShiftVec a) (shiftPlaqZ4 (spatialShiftVec (-a)) p.1) = p.1
    rw [shiftPlaqZ4_add_vec, spatialShiftVec_add, add_neg_cancel, spatialShiftVec_zero, shiftPlaqZ4_zero_vec])

lemma spatialShiftPlaq_zero (p : PosTimePlaqZ4) : spatialShiftPlaq 0 p = p :=
  Subtype.ext (by
    change shiftPlaqZ4 (spatialShiftVec 0) p.1 = p.1
    rw [spatialShiftVec_zero, shiftPlaqZ4_zero_vec])

lemma spatialShiftPlaq_add (a b : Fin 3 → ℤ) (p : PosTimePlaqZ4) :
    spatialShiftPlaq (a + b) p = spatialShiftPlaq a (spatialShiftPlaq b p) :=
  Subtype.ext (by
    change shiftPlaqZ4 (spatialShiftVec (a + b)) p.1 =
      shiftPlaqZ4 (spatialShiftVec a) (shiftPlaqZ4 (spatialShiftVec b) p.1)
    rw [shiftPlaqZ4_add_vec, spatialShiftVec_add])

lemma spatialShiftPlaq_comm_shiftTime (a : Fin 3 → ℤ) (k : ℕ) (p : PosTimePlaqZ4) :
    spatialShiftPlaq a (shiftTimePlaq k p) = shiftTimePlaq k (spatialShiftPlaq a p) :=
  Subtype.ext (by
    change shiftPlaqZ4 (spatialShiftVec a) (shiftPlaqZ4 (timeShiftVec (k : ℤ)) p.1) =
      shiftPlaqZ4 (timeShiftVec (k : ℤ)) (shiftPlaqZ4 (spatialShiftVec a) p.1)
    rw [shiftPlaqZ4_add_vec, shiftPlaqZ4_add_vec]
    exact congrArg (fun w => shiftPlaqZ4 w p.1) (funext fun μ => add_comm _ _))

/-- Linear lift of `spatialShiftPlaq a` to `PosTimePlaqObsZ4`. -/
def spatialShiftObs (a : Fin 3 → ℤ) : PosTimePlaqObsZ4 →ₗ[ℂ] PosTimePlaqObsZ4 :=
  Finsupp.lmapDomain ℂ ℂ (spatialShiftPlaq a)

lemma spatialShiftObs_zero (f : PosTimePlaqObsZ4) : spatialShiftObs 0 f = f := by
  have h : spatialShiftObs 0 = LinearMap.id := by ext p; simp [spatialShiftObs, spatialShiftPlaq_zero]
  rw [h, LinearMap.id_apply]

lemma spatialShiftObs_add (a b : Fin 3 → ℤ) (f : PosTimePlaqObsZ4) :
    spatialShiftObs (a + b) f = spatialShiftObs a (spatialShiftObs b f) := by
  have h : spatialShiftObs (a + b) = (spatialShiftObs a).comp (spatialShiftObs b) := by
    ext p; simp [spatialShiftObs, spatialShiftPlaq_add]
  rw [h, LinearMap.comp_apply]

lemma spatialShiftObs_comm_timeShift (a : Fin 3 → ℤ) (k : ℕ) (f : PosTimePlaqObsZ4) :
    spatialShiftObs a (timeShiftObs k f) = timeShiftObs k (spatialShiftObs a f) := by
  have h : (spatialShiftObs a).comp (timeShiftObs k) = (timeShiftObs k).comp (spatialShiftObs a) := by
    ext p; simp [spatialShiftObs, timeShiftObs, spatialShiftPlaq_comm_shiftTime]
  exact LinearMap.congr_fun h f

/-- **Exact Spatial-Translation Isometry on `osInnerInf`:**
`⟪U_a f, U_a g⟫_OS = ⟪f, g⟫_OS` for all `a : Fin 3 → ℤ` and `f, g : PosTimePlaqObsZ4`. -/
theorem osInnerInf_spatialShift_isometry (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (f g : PosTimePlaqObsZ4) :
    osInnerInf N β (spatialShiftObs a f) (spatialShiftObs a g) = osInnerInf N β f g := by
  unfold osInnerInf
  change (Finsupp.mapDomain (spatialShiftPlaq a) f).sum
      (fun p c => (Finsupp.mapDomain (spatialShiftPlaq a) g).sum _) = _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
  refine Finsupp.sum_congr fun q _ => ?_
  change starRingEnd ℂ (f p) * g q *
      (connPlaqCorrInfSUN N (timeReflectPlaq (shiftPlaqZ4 (spatialShiftVec a) p.1))
        (shiftPlaqZ4 (spatialShiftVec a) q.1) β : ℂ) = _
  rw [timeReflectPlaq_shiftSpatial, connPlaqCorrInfSUN_translate N (spatialShiftVec a) (timeReflectPlaq p.1) q.1 hW]

private def preBulkSpatialShiftLinear (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    BulkOSPreHilbert N β hW →ₗ[ℂ] BulkOSPreHilbert N β hW :=
  (osNullInf N β hW).liftQ ((osPreEmbedInf N β hW).comp (spatialShiftObs a)) fun f hf =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (osNullInf N β hW)).mpr (by
      change osInnerInf N β (spatialShiftObs a f) (spatialShiftObs a f) = 0
      rw [osInnerInf_spatialShift_isometry N hW a f f]; exact hf))

private lemma preBulkSpatialShiftLinear_norm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (u : BulkOSPreHilbert N β hW) :
    ‖preBulkSpatialShiftLinear N hW a u‖ = ‖u‖ := by
  rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
  change ‖preBulkSpatialShiftLinear N hW a (osPreEmbedInf N β hW f)‖ = ‖osPreEmbedInf N β hW f‖
  have hSq : ‖preBulkSpatialShiftLinear N hW a (osPreEmbedInf N β hW f)‖ ^ 2 = ‖osPreEmbedInf N β hW f‖ ^ 2 := by
    have hEq : ∀ g : PosTimePlaqObsZ4, ‖osPreEmbedInf N β hW g‖ ^ 2 = (osInnerInf N β g g).re := fun g => by
      rw [← osEmbedInf_norm_sq N hW g]
      exact congrArg (· ^ 2) ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := BulkOSPreHilbert N β hW)).norm_map _).symm
    change ‖osPreEmbedInf N β hW (spatialShiftObs a f)‖ ^ 2 = ‖osPreEmbedInf N β hW f‖ ^ 2
    rw [hEq, hEq, osInnerInf_spatialShift_isometry N hW a f f]
  nlinarith [norm_nonneg (preBulkSpatialShiftLinear N hW a (osPreEmbedInf N β hW f)),
    norm_nonneg (osPreEmbedInf N β hW f)]

private def bulkSpatialShiftCLM (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    BulkOSHilbert N β hW →L[ℂ] BulkOSHilbert N β hW :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp ((preBulkSpatialShiftLinear N hW a).mkContinuous 1
    (fun u => by rw [one_mul, preBulkSpatialShiftLinear_norm]))).extend
      (UniformSpace.Completion.toComplL (𝕜 := ℂ))

private lemma bulkSpatialShiftCLM_osEmbedInf (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (f : PosTimePlaqObsZ4) :
    bulkSpatialShiftCLM N hW a (osEmbedInf N β hW f) = osEmbedInf N β hW (spatialShiftObs a f) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) (osPreEmbedInf N β hW f)

private lemma bulkSpatialShiftCLM_norm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (u : BulkOSHilbert N β hW) :
    ‖bulkSpatialShiftCLM N hW a u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (bulkSpatialShiftCLM N hW a).continuous.norm continuous_norm) fun x => ?_
  change ‖bulkSpatialShiftCLM N hW a ((UniformSpace.Completion.toComplL (𝕜 := ℂ)) x)‖ = ‖(x : BulkOSHilbert N β hW)‖
  unfold bulkSpatialShiftCLM
  rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) x]
  simp only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL,
    UniformSpace.Completion.norm_coe, LinearMap.mkContinuous_apply]
  exact preBulkSpatialShiftLinear_norm N hW a x

private lemma bulkSpatialShiftCLM_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u : BulkOSHilbert N β hW) : bulkSpatialShiftCLM N hW 0 u = u := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (bulkSpatialShiftCLM N hW 0).continuous continuous_id) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change bulkSpatialShiftCLM N hW 0 (osEmbedInf N β hW f) = osEmbedInf N β hW f
  rw [bulkSpatialShiftCLM_osEmbedInf, spatialShiftObs_zero]

private lemma bulkSpatialShiftCLM_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a b : Fin 3 → ℤ) (u : BulkOSHilbert N β hW) :
    bulkSpatialShiftCLM N hW (a + b) u = bulkSpatialShiftCLM N hW a (bulkSpatialShiftCLM N hW b u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (bulkSpatialShiftCLM N hW (a + b)).continuous
      ((bulkSpatialShiftCLM N hW a).continuous.comp (bulkSpatialShiftCLM N hW b).continuous)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change bulkSpatialShiftCLM N hW (a + b) (osEmbedInf N β hW f) =
    bulkSpatialShiftCLM N hW a (bulkSpatialShiftCLM N hW b (osEmbedInf N β hW f))
  rw [bulkSpatialShiftCLM_osEmbedInf, bulkSpatialShiftCLM_osEmbedInf, bulkSpatialShiftCLM_osEmbedInf,
    spatialShiftObs_add]

/-- **3D Spatial Translation Unitary Group `bulkSpatialShift`:** for every `a : Fin 3 → ℤ`,
a unitary (`LinearIsometryEquiv`) operator on `BulkOSHilbert N β hW`. -/
def bulkSpatialShift (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    BulkOSHilbert N β hW ≃ₗᵢ[ℂ] BulkOSHilbert N β hW where
  toLinearEquiv :=
    { toFun := bulkSpatialShiftCLM N hW a
      invFun := bulkSpatialShiftCLM N hW (-a)
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun u => by rw [← bulkSpatialShiftCLM_add, neg_add_cancel, bulkSpatialShiftCLM_zero]
      right_inv := fun u => by rw [← bulkSpatialShiftCLM_add, add_neg_cancel, bulkSpatialShiftCLM_zero] }
  norm_map' := bulkSpatialShiftCLM_norm N hW a

@[simp] theorem bulkSpatialShift_osEmbedInf (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (f : PosTimePlaqObsZ4) :
    bulkSpatialShift N hW a (osEmbedInf N β hW f) = osEmbedInf N β hW (spatialShiftObs a f) :=
  bulkSpatialShiftCLM_osEmbedInf N hW a f

theorem bulkSpatialShift_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    bulkSpatialShift N hW 0 = LinearIsometryEquiv.refl ℂ (BulkOSHilbert N β hW) :=
  LinearIsometryEquiv.ext (bulkSpatialShiftCLM_zero N hW)

theorem bulkSpatialShift_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a b : Fin 3 → ℤ) (u : BulkOSHilbert N β hW) :
    bulkSpatialShift N hW (a + b) u = bulkSpatialShift N hW a (bulkSpatialShift N hW b u) :=
  bulkSpatialShiftCLM_add N hW a b u

theorem bulkSpatialShift_symm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    (bulkSpatialShift N hW a).symm = bulkSpatialShift N hW (-a) :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem bulkSpatialShift_inner (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (u v : BulkOSHilbert N β hW) :
    ⟪bulkSpatialShift N hW a u, bulkSpatialShift N hW a v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (bulkSpatialShift N hW a).inner_map_map u v

/-- **Exact Commutation of 3D Spatial Translations with the Euclidean Transfer Semigroup:**
`U_a T_k = T_k U_a` on `BulkOSHilbert N β hW`. -/
theorem bulkSpatialShift_comm_transferOp (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (k : ℕ) (u : BulkOSHilbert N β hW) :
    bulkSpatialShift N hW a (bulkTransferOp N hW k u) =
      bulkTransferOp N hW k (bulkSpatialShift N hW a u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((bulkSpatialShift N hW a).continuous.comp (bulkTransferOp N hW k).continuous)
      ((bulkTransferOp N hW k).continuous.comp (bulkSpatialShift N hW a).continuous)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change bulkSpatialShift N hW a (bulkTransferOp N hW k (osEmbedInf N β hW f)) =
    bulkTransferOp N hW k (bulkSpatialShift N hW a (osEmbedInf N β hW f))
  rw [bulkTransferOp_osEmbedInf, bulkSpatialShift_osEmbedInf, bulkSpatialShift_osEmbedInf,
    bulkTransferOp_osEmbedInf, spatialShiftObs_comm_timeShift]

/-! ### 3. Pure `SU(3)` Yang–Mills Benchmark & All-`N` Master Theorem -/

/-- **Pure `SU(3)` Yang–Mills (the QCD Gauge Group) OS Transfer Semigroup & Spectral Mass Gap Benchmark:**
witnesses an explicit coupling `β₀ > 0` where pure `SU(3)` Yang–Mills carries on `BulkOSHilbert 3 β₀ hW`:
- the self-adjoint transfer semigroup `T_k = T_1^k` with `T_{2k} ≥ 0`;
- the sharp prefactor-free operator-norm mass gap `‖T_k‖ ≤ e⁻ᵏ` (`‖T_1‖ ≤ e⁻¹ < 1`);
- real eigenvalues obeying `|λ| ≤ e⁻¹` (excitation energy `E = -log |λ| ≥ 1`);
- the commuting 3D spatial translation unitary group `U_a` (`a : Fin 3 → ℤ`); and
- a nonzero vector `v ≠ 0` with `1 / 36 ≤ ‖v‖²`. -/
theorem su3_ym_os_bulk_transfer_gap_benchmark :
    ∃ (β₀ : ℝ) (hW : SUND4Gap.InGapWindow β₀),
      InVarPosWindow 3 β₀ ∧
      (bulkTransferOp 3 hW 0 = 1 ∧
        (∀ k₁ k₂, bulkTransferOp 3 hW (k₁ + k₂) = (bulkTransferOp 3 hW k₁).comp (bulkTransferOp 3 hW k₂)) ∧
        (∀ k, bulkTransferOp 3 hW k = (bulkTransferOp 3 hW 1) ^ k)) ∧
      (∀ k, ContinuousLinearMap.adjoint (bulkTransferOp 3 hW k) = bulkTransferOp 3 hW k ∧
        ∀ u, 0 ≤ (⟪u, bulkTransferOp 3 hW (2 * k) u⟫_ℂ).re) ∧
      ((∀ k, ‖bulkTransferOp 3 hW k‖ ≤ Real.exp (-(k : ℝ))) ∧
        ‖bulkTransferOp 3 hW 1‖ ≤ Real.exp (-1) ∧ ‖bulkTransferOp 3 hW 1‖ < 1) ∧
      (∀ (v : BulkOSHilbert 3 β₀ hW) (μ : ℂ), v ≠ 0 → bulkTransferOp 3 hW 1 v = μ • v →
        μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1)) ∧
      (bulkSpatialShift 3 hW 0 = LinearIsometryEquiv.refl ℂ _ ∧
        (∀ a b u, bulkSpatialShift 3 hW (a + b) u = bulkSpatialShift 3 hW a (bulkSpatialShift 3 hW b u)) ∧
        (∀ a k u, bulkSpatialShift 3 hW a (bulkTransferOp 3 hW k u) =
          bulkTransferOp 3 hW k (bulkSpatialShift 3 hW a u))) ∧
      (∃ v : BulkOSHilbert 3 β₀ hW, v ≠ 0 ∧ (1 : ℝ) / 36 ≤ ‖v‖ ^ 2 ∧
        ∀ k, ‖bulkTransferOp 3 hW k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖) := by
  obtain ⟨β₀, hV, hW, _⟩ := varPosWindow_nonempty (N := 3) (by omega)
  obtain ⟨v, hv, hLo, hContr⟩ := bulkTransferOp_exists_nonzero_domain (N := 3) (by omega) hV
  refine ⟨β₀, hW, hV,
    ⟨bulkTransferOp_zero 3 hW, bulkTransferOp_add 3 hW, bulkTransferOp_eq_pow 3 hW⟩,
    fun k => ⟨bulkTransferOp_adjoint 3 hW k, fun u => (bulkTransferOp_even_pos 3 hW k u).1⟩,
    ⟨bulkTransferOp_norm_le 3 hW, bulkTransferOp_one_norm_le 3 hW, bulkTransferOp_one_norm_lt_one 3 hW⟩,
    fun _ _ hv' hEig => bulkTransferOp_eigenvalue_bound 3 hW hv' hEig,
    ⟨bulkSpatialShift_zero 3 hW, bulkSpatialShift_add 3 hW, bulkSpatialShift_comm_transferOp 3 hW⟩,
    ⟨v, hv, by simpa [show (4 : ℝ) * (3 : ℝ) ^ 2 = 36 by norm_num] using hLo, hContr⟩⟩

/-- **Master Theorem: Infinite-Volume OS Transfer Semigroup, 3D Spatial Translation Unitaries &
Sharp Operator-Norm Spectral Mass Gap (`‖T_1‖ ≤ e⁻¹`) for Coupled 4D Pure `SU(N)` Yang–Mills (`∀ N ≥ 2`).** -/
theorem coupled_4d_suN_os_bulk_transfer_master {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₀ : ℝ) (hW : SUND4Gap.InGapWindow β₀),
      InVarPosWindow N β₀ ∧ InBulkWindow β₀ ∧
      (bulkTransferOp N hW 0 = 1 ∧
        (∀ k₁ k₂, bulkTransferOp N hW (k₁ + k₂) = (bulkTransferOp N hW k₁).comp (bulkTransferOp N hW k₂)) ∧
        (∀ k, bulkTransferOp N hW k = (bulkTransferOp N hW 1) ^ k)) ∧
      (∀ k, IsSelfAdjoint (bulkTransferOp N hW k) ∧
        ContinuousLinearMap.adjoint (bulkTransferOp N hW k) = bulkTransferOp N hW k ∧
        (∀ u v, ⟪bulkTransferOp N hW k u, v⟫_ℂ = ⟪u, bulkTransferOp N hW k v⟫_ℂ) ∧
        (∀ u, 0 ≤ (⟪u, bulkTransferOp N hW (2 * k) u⟫_ℂ).re)) ∧
      ((∀ k, ‖bulkTransferOp N hW k‖ ≤ Real.exp (-(k : ℝ))) ∧
        ‖bulkTransferOp N hW 1‖ ≤ Real.exp (-1) ∧ ‖bulkTransferOp N hW 1‖ < 1) ∧
      (∀ (v : BulkOSHilbert N β₀ hW) (μ : ℂ), v ≠ 0 → bulkTransferOp N hW 1 v = μ • v →
        μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1) ∧ (μ ≠ 0 → 1 ≤ -Real.log |μ.re|)) ∧
      (bulkSpatialShift N hW 0 = LinearIsometryEquiv.refl ℂ _ ∧
        (∀ a b u, bulkSpatialShift N hW (a + b) u = bulkSpatialShift N hW a (bulkSpatialShift N hW b u)) ∧
        (∀ a u v, ⟪bulkSpatialShift N hW a u, bulkSpatialShift N hW a v⟫_ℂ = ⟪u, v⟫_ℂ) ∧
        (∀ a k u, bulkSpatialShift N hW a (bulkTransferOp N hW k u) =
          bulkTransferOp N hW k (bulkSpatialShift N hW a u))) ∧
      (∃ v : BulkOSHilbert N β₀ hW, v ≠ 0 ∧ 1 / (4 * (N : ℝ) ^ 2) ≤ ‖v‖ ^ 2 ∧
        ∀ k, ‖bulkTransferOp N hW k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖) := by
  obtain ⟨β₀, hV, hW, hB⟩ := varPosWindow_nonempty hN
  exact ⟨β₀, hW, hV, hB,
    ⟨bulkTransferOp_zero N hW, bulkTransferOp_add N hW, bulkTransferOp_eq_pow N hW⟩,
    fun k => ⟨bulkTransferOp_isSelfAdjoint N hW k, bulkTransferOp_adjoint N hW k,
      bulkTransferOp_inner_left N hW k, fun u => (bulkTransferOp_even_pos N hW k u).1⟩,
    ⟨bulkTransferOp_norm_le N hW, bulkTransferOp_one_norm_le N hW, bulkTransferOp_one_norm_lt_one N hW⟩,
    fun _ _ hv hEig =>
      let ⟨hIm, hLe⟩ := bulkTransferOp_eigenvalue_bound N hW hv hEig
      ⟨hIm, hLe, fun hμ => bulkTransferOp_energy_gap N hW hv hμ hEig⟩,
    ⟨bulkSpatialShift_zero N hW, bulkSpatialShift_add N hW,
      bulkSpatialShift_inner N hW, bulkSpatialShift_comm_transferOp N hW⟩,
    bulkTransferOp_exists_nonzero_domain hN hV⟩

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
