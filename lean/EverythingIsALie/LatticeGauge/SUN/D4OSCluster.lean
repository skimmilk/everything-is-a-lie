/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4OSVacuum

/-!
# Vacuum + Single-Plaquette OS Transfer Semigroup, Unique Vacuum, Gap Above `Ω` & Clustering

Lifts the Euclidean time-transfer semigroup and 3D spatial translation unitary group to the
vacuum + single-plaquette infinite-volume OS Hilbert sector `VacPlaqOSHilbert` for coupled 4D pure
`SU(N)` Yang–Mills lattice gauge theory for all `N ≥ 2` (including pure `SU(3)` Yang–Mills, the
QCD gauge group), establishing double uniqueness of the vacuum, the prefactor-free spectral mass
gap above `Ω`, and spatial and temporal cluster decomposition:

1. **Transfer Semigroup & 3D Spatial Unitaries on the Vacuum + Single-Plaquette OS Sector:**
   Defines `fullTransferOp k` (`‖T_k‖ = 1`, self-adjoint, semigroup `T_k = T_1^k`, `T_{2k} ≥ 0`)
   and `fullSpatialShift a` (commuting 3D spatial unitaries) compatible with observable shifts
   `timeShiftObs k` and `spatialShiftObs a`.
2. **Double Vacuum Uniqueness & Prefactor-Free Spectral Gap Above `Ω`:** Proves that `osVacuum` is
   the unique invariant vector (up to scalar multiple) under BOTH `fullTransferOp 1` and
   `fullSpatialShift`, proves the prefactor-free contraction `‖fullTransferOp k v‖ ≤ e⁻ᵏ ‖v‖` for
   all `v ⊥ osVacuum`, and classifies all eigenvalues of `fullTransferOp 1` on `VacPlaqOSHilbert`
   (`μ = 1` simple on `ℂ · Ω` or real `|μ| ≤ e⁻¹` with `-log |μ| ≥ 1`).
3. **Temporal & Spatial Cluster Decomposition, Benchmark & Master Theorem:** Proves prefactor-free
   exponential temporal cluster decomposition `‖⟪u, T_k v⟫ - ⟪u, Ω⟫ ⟪Ω, v⟫‖ ≤ e⁻ᵏ ‖u‖ ‖v‖` and
   spatial cluster decomposition `⟪u, U_a v⟫ → ⟪u, Ω⟫ ⟪Ω, v⟫` on the entire vacuum + single-
   plaquette OS sector `VacPlaqOSHilbert`, packaged in `su3_ym_full_os_cluster_gap_benchmark` and
   `coupled_4d_suN_full_os_cluster_gap_master`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators InnerProductSpace
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.SUND4Bulk Filter Topology
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 PlaqZ4)
noncomputable section

/-! ### 1. Full Transfer Semigroup `fullTransferOp` & 3D Spatial Unitaries `fullSpatialShift` -/

private def fullTransferLinear (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    VacPlaqOSHilbert N β hW →ₗ[ℂ] VacPlaqOSHilbert N β hW where
  toFun v := WithLp.toLp 2 ((WithLp.ofLp v).1, bulkTransferOp N hW k (WithLp.ofLp v).2)
  map_add' u v := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (map_add (bulkTransferOp N hW k) (WithLp.ofLp u).2 (WithLp.ofLp v).2)
  map_smul' c v := by
    apply WithLp.ofLp_injective
    exact Prod.ext rfl (map_smul (bulkTransferOp N hW k) c (WithLp.ofLp v).2)

private lemma fullTransferLinear_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (v : VacPlaqOSHilbert N β hW) :
    ‖fullTransferLinear N hW k v‖ ≤ 1 * ‖v‖ := by
  rw [one_mul]
  have hT : ‖bulkTransferOp N hW k (WithLp.ofLp v).2‖ ≤ ‖(WithLp.ofLp v).2‖ :=
    (bulkTransferOp_norm_apply_le N hW k _).trans
      (mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))
  have hSq : ‖fullTransferLinear N hW k v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp v).1‖ ^ 2 + ‖bulkTransferOp N hW k (WithLp.ofLp v).2‖ ^ 2 ≤
      ‖(WithLp.ofLp v).1‖ ^ 2 + ‖(WithLp.ofLp v).2‖ ^ 2
    nlinarith [norm_nonneg (bulkTransferOp N hW k (WithLp.ofLp v).2), norm_nonneg (WithLp.ofLp v).2]
  nlinarith [norm_nonneg (fullTransferLinear N hW k v), norm_nonneg v]

/-- **Transfer Semigroup `fullTransferOp` on the Vacuum + Single-Plaquette OS Sector:** acts as
the identity on the vacuum ray `ℂ · Ω` and as `bulkTransferOp k` on `Ω^⊥ = BulkOSHilbert`. -/
def fullTransferOp (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    VacPlaqOSHilbert N β hW →L[ℂ] VacPlaqOSHilbert N β hW :=
  (fullTransferLinear N hW k).mkContinuous 1 (fullTransferLinear_norm_le N hW k)

@[simp] lemma fullTransferOp_apply (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (v : VacPlaqOSHilbert N β hW) :
    fullTransferOp N hW k v =
      WithLp.toLp 2 ((WithLp.ofLp v).1, bulkTransferOp N hW k (WithLp.ofLp v).2) :=
  LinearMap.mkContinuous_apply _ _ _ _

/-- **3D Spatial Translation Unitary Group `fullSpatialShift` on the Vacuum + Single-Plaquette OS
Sector:** acts as the identity on `ℂ · Ω` and as `bulkSpatialShift a` on `Ω^⊥ = BulkOSHilbert`. -/
def fullSpatialShift (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    VacPlaqOSHilbert N β hW ≃ₗᵢ[ℂ] VacPlaqOSHilbert N β hW where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 ((WithLp.ofLp v).1, bulkSpatialShift N hW a (WithLp.ofLp v).2)
      invFun := fun v => WithLp.toLp 2 ((WithLp.ofLp v).1, bulkSpatialShift N hW (-a) (WithLp.ofLp v).2)
      map_add' := fun u v => by
        apply WithLp.ofLp_injective
        exact Prod.ext rfl (map_add (bulkSpatialShift N hW a) (WithLp.ofLp u).2 (WithLp.ofLp v).2)
      map_smul' := fun c v => by
        apply WithLp.ofLp_injective
        exact Prod.ext rfl (map_smul (bulkSpatialShift N hW a) c (WithLp.ofLp v).2)
      left_inv := fun v => by
        apply WithLp.ofLp_injective
        refine Prod.ext rfl ?_
        change bulkSpatialShift N hW (-a) (bulkSpatialShift N hW a (WithLp.ofLp v).2) = (WithLp.ofLp v).2
        rw [← bulkSpatialShift_add, neg_add_cancel, bulkSpatialShift_zero]; rfl
      right_inv := fun v => by
        apply WithLp.ofLp_injective
        refine Prod.ext rfl ?_
        change bulkSpatialShift N hW a (bulkSpatialShift N hW (-a) (WithLp.ofLp v).2) = (WithLp.ofLp v).2
        rw [← bulkSpatialShift_add, add_neg_cancel, bulkSpatialShift_zero]; rfl }
  norm_map' v := by
    change ‖WithLp.toLp 2 ((WithLp.ofLp v).1, bulkSpatialShift N hW a (WithLp.ofLp v).2)‖ = ‖v‖
    have hSq : ‖WithLp.toLp 2 ((WithLp.ofLp v).1, bulkSpatialShift N hW a (WithLp.ofLp v).2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp v).1‖ ^ 2 + ‖bulkSpatialShift N hW a (WithLp.ofLp v).2‖ ^ 2 =
        ‖(WithLp.ofLp v).1‖ ^ 2 + ‖(WithLp.ofLp v).2‖ ^ 2
      rw [(bulkSpatialShift N hW a).norm_map]
    nlinarith [norm_nonneg (WithLp.toLp 2 ((WithLp.ofLp v).1, bulkSpatialShift N hW a (WithLp.ofLp v).2)),
      norm_nonneg v]

@[simp] lemma fullSpatialShift_apply (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (v : VacPlaqOSHilbert N β hW) :
    fullSpatialShift N hW a v =
      WithLp.toLp 2 ((WithLp.ofLp v).1, bulkSpatialShift N hW a (WithLp.ofLp v).2) :=
  rfl

private lemma vacCoeff_timeShiftObs (N : ℕ) (β : ℝ) (c : ℂ) (k : ℕ) (f : PosTimePlaqObsZ4) :
    vacCoeff N β (c, timeShiftObs k f) = vacCoeff N β (c, f) := by
  unfold vacCoeff
  change c + (Finsupp.mapDomain (shiftTimePlaq k) f).sum (fun _ a => a * (plaqExpectInfSUN N β : ℂ)) = _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]

private lemma vacCoeff_spatialShiftObs (N : ℕ) (β : ℝ) (c : ℂ) (a : Fin 3 → ℤ) (f : PosTimePlaqObsZ4) :
    vacCoeff N β (c, spatialShiftObs a f) = vacCoeff N β (c, f) := by
  unfold vacCoeff
  change c + (Finsupp.mapDomain (spatialShiftPlaq a) f).sum (fun _ b => b * (plaqExpectInfSUN N β : ℂ)) = _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]

@[simp] theorem fullTransferOp_fullOSEmbed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (c : ℂ) (f : PosTimePlaqObsZ4) :
    fullTransferOp N hW k (fullOSEmbed N β hW (c, f)) =
      fullOSEmbed N β hW (c, timeShiftObs k f) := by
  rw [fullTransferOp_apply]
  apply WithLp.ofLp_injective
  exact Prod.ext (vacCoeff_timeShiftObs N β c k f).symm (bulkTransferOp_osEmbedInf N hW k f)

@[simp] theorem fullSpatialShift_fullOSEmbed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (c : ℂ) (f : PosTimePlaqObsZ4) :
    fullSpatialShift N hW a (fullOSEmbed N β hW (c, f)) =
      fullOSEmbed N β hW (c, spatialShiftObs a f) := by
  rw [fullSpatialShift_apply]
  apply WithLp.ofLp_injective
  exact Prod.ext (vacCoeff_spatialShiftObs N β c a f).symm (bulkSpatialShift_osEmbedInf N hW a f)

theorem fullTransferOp_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    fullTransferOp N hW 0 = 1 := by
  ext v; apply WithLp.ofLp_injective
  rw [fullTransferOp_apply, one_apply_eq_self, WithLp.ofLp_toLp, bulkTransferOp_zero,
    one_apply_eq_self]

theorem fullTransferOp_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k₁ k₂ : ℕ) :
    fullTransferOp N hW (k₁ + k₂) = (fullTransferOp N hW k₁).comp (fullTransferOp N hW k₂) := by
  ext v; apply WithLp.ofLp_injective
  rw [ContinuousLinearMap.comp_apply, fullTransferOp_apply, fullTransferOp_apply,
    fullTransferOp_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    bulkTransferOp_add, ContinuousLinearMap.comp_apply]

theorem fullTransferOp_eq_pow (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    fullTransferOp N hW k = (fullTransferOp N hW 1) ^ k := by
  induction k with
  | zero => simp [fullTransferOp_zero]
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_def, ← ih, ← fullTransferOp_add, add_comm]

theorem fullTransferOp_inner_left (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (u v : VacPlaqOSHilbert N β hW) :
    ⟪fullTransferOp N hW k u, v⟫_ℂ = ⟪u, fullTransferOp N hW k v⟫_ℂ := by
  simp only [fullTransferOp_apply, WithLp.prod_inner_apply]
  rw [bulkTransferOp_inner_left]

theorem fullTransferOp_isSelfAdjoint (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    IsSelfAdjoint (fullTransferOp N hW k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (fullTransferOp_inner_left N hW k)

theorem fullTransferOp_adjoint (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    ContinuousLinearMap.adjoint (fullTransferOp N hW k) = fullTransferOp N hW k :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (fullTransferOp_isSelfAdjoint N hW k)

theorem fullTransferOp_even_pos (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (u : VacPlaqOSHilbert N β hW) :
    0 ≤ (⟪u, fullTransferOp N hW (2 * k) u⟫_ℂ).re ∧ (⟪u, fullTransferOp N hW (2 * k) u⟫_ℂ).im = 0 := by
  have hEq : ⟪u, fullTransferOp N hW (2 * k) u⟫_ℂ =
      ⟪fullTransferOp N hW k u, fullTransferOp N hW k u⟫_ℂ := by
    rw [two_mul, fullTransferOp_add, ContinuousLinearMap.comp_apply, fullTransferOp_inner_left]
  rw [hEq, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact sq_nonneg _

@[simp] theorem fullTransferOp_osVacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    fullTransferOp N hW k (osVacuum N β hW) = osVacuum N β hW := by
  apply WithLp.ofLp_injective
  rw [fullTransferOp_apply, osVacuum_eq_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, map_zero]

@[simp] theorem fullSpatialShift_osVacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) :
    fullSpatialShift N hW a (osVacuum N β hW) = osVacuum N β hW := by
  apply WithLp.ofLp_injective
  rw [fullSpatialShift_apply, osVacuum_eq_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, map_zero]

/-- **Exact Unit Operator Norm:** `‖fullTransferOp k‖ = 1` (attained on `osVacuum`). -/
theorem fullTransferOp_norm_eq_one (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    ‖fullTransferOp N hW k‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
    fullTransferLinear_norm_le N hW k v) ?_
  have h1 := ContinuousLinearMap.le_opNorm (fullTransferOp N hW k) (osVacuum N β hW)
  rwa [fullTransferOp_osVacuum, osVacuum_norm, mul_one] at h1

theorem fullSpatialShift_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    fullSpatialShift N hW 0 = LinearIsometryEquiv.refl ℂ (VacPlaqOSHilbert N β hW) := by
  ext v; apply WithLp.ofLp_injective
  rw [fullSpatialShift_apply, LinearIsometryEquiv.coe_refl, id_eq, WithLp.ofLp_toLp,
    bulkSpatialShift_zero, LinearIsometryEquiv.coe_refl, id_eq]

theorem fullSpatialShift_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a b : Fin 3 → ℤ) (v : VacPlaqOSHilbert N β hW) :
    fullSpatialShift N hW (a + b) v = fullSpatialShift N hW a (fullSpatialShift N hW b v) := by
  apply WithLp.ofLp_injective
  rw [fullSpatialShift_apply, fullSpatialShift_apply, fullSpatialShift_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, bulkSpatialShift_add]

theorem fullSpatialShift_symm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    (fullSpatialShift N hW a).symm = fullSpatialShift N hW (-a) :=
  LinearIsometryEquiv.ext fun _ => rfl

theorem fullSpatialShift_inner (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (u v : VacPlaqOSHilbert N β hW) :
    ⟪fullSpatialShift N hW a u, fullSpatialShift N hW a v⟫_ℂ = ⟪u, v⟫_ℂ :=
  (fullSpatialShift N hW a).inner_map_map u v

theorem fullSpatialShift_comm_transferOp (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (k : ℕ) (v : VacPlaqOSHilbert N β hW) :
    fullSpatialShift N hW a (fullTransferOp N hW k v) =
      fullTransferOp N hW k (fullSpatialShift N hW a v) := by
  apply WithLp.ofLp_injective
  rw [fullSpatialShift_apply, fullTransferOp_apply, fullTransferOp_apply, fullSpatialShift_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    bulkSpatialShift_comm_transferOp]

/-! ### 2. Double Vacuum Uniqueness & Prefactor-Free Spectral Gap Above `Ω` -/

/-- **Time-Transfer Uniqueness of the Vacuum:** `T_1 v = v ↔ v ∈ ℂ · Ω`. -/
theorem fullTransferOp_fixed_iff_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (v : VacPlaqOSHilbert N β hW) :
    fullTransferOp N hW 1 v = v ↔ ∃ c : ℂ, v = c • osVacuum N β hW := by
  constructor
  · intro hFix
    rw [fullTransferOp_apply] at hFix
    have h2 : bulkTransferOp N hW 1 (WithLp.ofLp v).2 = (WithLp.ofLp v).2 :=
      congrArg (fun z => (WithLp.ofLp z).2) hFix
    have hNorm : ‖(WithLp.ofLp v).2‖ ≤ Real.exp (-1) * ‖(WithLp.ofLp v).2‖ := by
      have h := bulkTransferOp_norm_apply_le N hW 1 (WithLp.ofLp v).2
      rw [h2, Nat.cast_one] at h; exact h
    have hExpLt : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    have hZero : (WithLp.ofLp v).2 = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (WithLp.ofLp v).2])
    refine ⟨(WithLp.ofLp v).1, ?_⟩
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · simp [osVacuum_eq_toLp]
    · simp only [osVacuum_eq_toLp, WithLp.ofLp_smul, Prod.smul_snd, smul_zero]
      exact hZero
  · rintro ⟨c, rfl⟩
    rw [map_smul, fullTransferOp_osVacuum]

/-- **Spatial-Translation Uniqueness of the Vacuum:** `(∀ a, U_a v = v) ↔ v ∈ ℂ · Ω`. -/
theorem fullSpatialShift_fixed_iff_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (v : VacPlaqOSHilbert N β hW) :
    (∀ a : Fin 3 → ℤ, fullSpatialShift N hW a v = v) ↔ ∃ c : ℂ, v = c • osVacuum N β hW := by
  constructor
  · intro hInv
    have h2 : ∀ a : Fin 3 → ℤ, bulkSpatialShift N hW a (WithLp.ofLp v).2 = (WithLp.ofLp v).2 := fun a => by
      have ha := hInv a
      rw [fullSpatialShift_apply] at ha
      exact congrArg (fun z => (WithLp.ofLp z).2) ha
    have hZero : (WithLp.ofLp v).2 = 0 := bulkSpatialShift_fixed_eq_zero N hW h2
    refine ⟨(WithLp.ofLp v).1, ?_⟩
    apply WithLp.ofLp_injective
    refine Prod.ext ?_ ?_
    · simp [osVacuum_eq_toLp]
    · simp only [osVacuum_eq_toLp, WithLp.ofLp_smul, Prod.smul_snd, smul_zero]
      exact hZero
  · rintro ⟨c, rfl⟩ a
    rw [map_smul, fullSpatialShift_osVacuum]

/-- **Prefactor-Free Spectral Mass Gap Above the Vacuum:** for EVERY `v : VacPlaqOSHilbert` orthogonal
to `osVacuum` (`⟪Ω, v⟫ = 0`) and EVERY `k : ℕ`, `‖fullTransferOp k v‖ ≤ e⁻ᵏ ‖v‖`. -/
theorem fullTransferOp_gap_on_orth_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : VacPlaqOSHilbert N β hW} (hOrth : ⟪osVacuum N β hW, v⟫_ℂ = 0) (k : ℕ) :
    ‖fullTransferOp N hW k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖ := by
  have hv1 : (WithLp.ofLp v).1 = 0 := by rw [← inner_osVacuum_left N hW v, hOrth]
  have hvNorm : ‖v‖ = ‖(WithLp.ofLp v).2‖ := by
    have hSq : ‖v‖ ^ 2 = ‖(WithLp.ofLp v).2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖(WithLp.ofLp v).1‖ ^ 2 + _ = _; rw [hv1]; simp
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.ofLp v).2]
  have hTvNorm : ‖fullTransferOp N hW k v‖ = ‖bulkTransferOp N hW k (WithLp.ofLp v).2‖ := by
    rw [fullTransferOp_apply]
    have hSq : ‖WithLp.toLp 2 ((WithLp.ofLp v).1, bulkTransferOp N hW k (WithLp.ofLp v).2)‖ ^ 2 =
        ‖bulkTransferOp N hW k (WithLp.ofLp v).2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; change ‖(WithLp.ofLp v).1‖ ^ 2 + _ = _; rw [hv1]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ((WithLp.ofLp v).1, bulkTransferOp N hW k (WithLp.ofLp v).2)),
      norm_nonneg (bulkTransferOp N hW k (WithLp.ofLp v).2)]
  rw [hTvNorm, hvNorm]
  exact bulkTransferOp_norm_apply_le N hW k (WithLp.ofLp v).2

theorem fullTransferOp_one_gap_on_orth_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : VacPlaqOSHilbert N β hW} (hOrth : ⟪osVacuum N β hW, v⟫_ℂ = 0) :
    ‖fullTransferOp N hW 1 v‖ ≤ Real.exp (-1) * ‖v‖ := by
  simpa using fullTransferOp_gap_on_orth_vacuum N hW hOrth 1

/-- **Complete Eigenvalue Dichotomy for `fullTransferOp 1` on `VacPlaqOSHilbert`:** every eigenvalue
`μ : ℂ` is either `μ = 1` (multiplicity 1, spanned by `osVacuum`) or corresponds to an excited
state `v ⊥ osVacuum` with `μ` real, `|μ.re| ≤ e⁻¹`, and excitation energy `-log |μ.re| ≥ 1`
whenever `μ ≠ 0`. -/
theorem fullTransferOp_eigenvalue_gap (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : VacPlaqOSHilbert N β hW} (hv : v ≠ 0) {μ : ℂ} (hEig : fullTransferOp N hW 1 v = μ • v) :
    (μ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • osVacuum N β hW) ∨
    (⟪osVacuum N β hW, v⟫_ℂ = 0 ∧ μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1) ∧
      (μ ≠ 0 → 1 ≤ -Real.log |μ.re|)) := by
  have hEig' : WithLp.toLp 2 ((WithLp.ofLp v).1, bulkTransferOp N hW 1 (WithLp.ofLp v).2) = μ • v := by
    rwa [fullTransferOp_apply] at hEig
  have h1 : (WithLp.ofLp v).1 = μ * (WithLp.ofLp v).1 := congrArg (fun z => (WithLp.ofLp z).1) hEig'
  have h2 : bulkTransferOp N hW 1 (WithLp.ofLp v).2 = μ • (WithLp.ofLp v).2 :=
    congrArg (fun z => (WithLp.ofLp z).2) hEig'
  by_cases hv1 : (WithLp.ofLp v).1 = 0
  · right
    have hv2 : (WithLp.ofLp v).2 ≠ 0 := fun h0 => hv (WithLp.ofLp_injective 2 (Prod.ext hv1 h0))
    obtain ⟨hIm, hLe⟩ := bulkTransferOp_eigenvalue_bound N hW hv2 h2
    exact ⟨by rw [inner_osVacuum_left, hv1], hIm, hLe,
      fun hμ => bulkTransferOp_energy_gap N hW hv2 hμ h2⟩
  · left
    have hμ1 : μ = 1 := mul_right_cancel₀ hv1 (by simpa using h1.symm)
    have hFix : fullTransferOp N hW 1 v = v := by rwa [hμ1, one_smul] at hEig
    obtain ⟨c, rfl⟩ := (fullTransferOp_fixed_iff_vacuum N hW v).mp hFix
    have hc : c ≠ 0 := fun h0 => hv (by simp [h0])
    exact ⟨hμ1, c, hc, rfl⟩

/-! ### 3. Temporal & Spatial Cluster Decomposition on the Vacuum + Single-Plaquette OS Sector -/

/-- **Prefactor-Free Exponential Temporal Cluster Decomposition on `VacPlaqOSHilbert`:**
`‖⟪u, T_k v⟫ - ⟪u, Ω⟫ ⟪Ω, v⟫‖ ≤ e⁻ᵏ ‖u‖ ‖v‖` for all `u, v : VacPlaqOSHilbert` and `k : ℕ`. -/
theorem fullTransferOp_temporal_cluster (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u v : VacPlaqOSHilbert N β hW) (k : ℕ) :
    ‖⟪u, fullTransferOp N hW k v⟫_ℂ - ⟪u, osVacuum N β hW⟫_ℂ * ⟪osVacuum N β hW, v⟫_ℂ‖ ≤
      Real.exp (-(k : ℝ)) * ‖u‖ * ‖v‖ := by
  have hSub : ⟪u, fullTransferOp N hW k v⟫_ℂ - ⟪u, osVacuum N β hW⟫_ℂ * ⟪osVacuum N β hW, v⟫_ℂ =
      ⟪(WithLp.ofLp u).2, bulkTransferOp N hW k (WithLp.ofLp v).2⟫_ℂ := by
    rw [fullTransferOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_osVacuum_right,
      inner_osVacuum_left, RCLike.inner_apply, mul_comm (WithLp.ofLp v).1]; ring
  rw [hSub]
  have hu2 : ‖(WithLp.ofLp u).2‖ ≤ ‖u‖ := by
    have hSq : ‖(WithLp.ofLp u).2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp u).2‖ ^ 2 ≤ ‖(WithLp.ofLp u).1‖ ^ 2 + ‖(WithLp.ofLp u).2‖ ^ 2
      linarith [sq_nonneg ‖(WithLp.ofLp u).1‖]
    nlinarith [norm_nonneg (WithLp.ofLp u).2, norm_nonneg u]
  have hv2 : ‖(WithLp.ofLp v).2‖ ≤ ‖v‖ := by
    have hSq : ‖(WithLp.ofLp v).2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp v).2‖ ^ 2 ≤ ‖(WithLp.ofLp v).1‖ ^ 2 + ‖(WithLp.ofLp v).2‖ ^ 2
      linarith [sq_nonneg ‖(WithLp.ofLp v).1‖]
    nlinarith [norm_nonneg (WithLp.ofLp v).2, norm_nonneg v]
  calc ‖⟪(WithLp.ofLp u).2, bulkTransferOp N hW k (WithLp.ofLp v).2⟫_ℂ‖
      ≤ ‖(WithLp.ofLp u).2‖ * ‖bulkTransferOp N hW k (WithLp.ofLp v).2‖ :=
        norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖(WithLp.ofLp u).2‖ * (Real.exp (-(k : ℝ)) * ‖(WithLp.ofLp v).2‖) :=
        mul_le_mul_of_nonneg_left (bulkTransferOp_norm_apply_le N hW k _) (norm_nonneg _)
    _ = Real.exp (-(k : ℝ)) * (‖(WithLp.ofLp u).2‖ * ‖(WithLp.ofLp v).2‖) := by ring
    _ ≤ Real.exp (-(k : ℝ)) * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu2 hv2 (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    _ = Real.exp (-(k : ℝ)) * ‖u‖ * ‖v‖ := by ring

/-- **Exponential Spatial Cluster Decomposition on Local Observables:** for any
`x, y : FullPosTimeObsZ4`, `‖⟪fullOSEmbed x, U_a (fullOSEmbed y)⟫ - ⟪fullOSEmbed x, Ω⟫ ⟪Ω, fullOSEmbed y⟫‖`
decays exponentially in `spatialNorm a`. -/
theorem fullSpatialShift_fullOSEmbed_exp_cluster (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (x y : FullPosTimeObsZ4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : Fin 3 → ℤ,
      ‖⟪fullOSEmbed N β hW x, fullSpatialShift N hW a (fullOSEmbed N β hW y)⟫_ℂ -
          ⟪fullOSEmbed N β hW x, osVacuum N β hW⟫_ℂ * ⟪osVacuum N β hW, fullOSEmbed N β hW y⟫_ℂ‖ ≤
        K * Real.exp (-(spatialNorm a : ℝ)) := by
  obtain ⟨K, hK, hExp⟩ := bulkSpatialShift_osEmbedInf_exp_decay N hW x.2 y.2
  refine ⟨K, hK, fun a => ?_⟩
  have hSub : ⟪fullOSEmbed N β hW x, fullSpatialShift N hW a (fullOSEmbed N β hW y)⟫_ℂ -
        ⟪fullOSEmbed N β hW x, osVacuum N β hW⟫_ℂ * ⟪osVacuum N β hW, fullOSEmbed N β hW y⟫_ℂ =
      ⟪osEmbedInf N β hW x.2, bulkSpatialShift N hW a (osEmbedInf N β hW y.2)⟫_ℂ := by
    rw [fullSpatialShift_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_osVacuum_right,
      inner_osVacuum_left, RCLike.inner_apply, mul_comm (WithLp.ofLp (fullOSEmbed N β hW y)).1]
    change starRingEnd ℂ (vacCoeff N β x) * vacCoeff N β y +
        ⟪osEmbedInf N β hW x.2, bulkSpatialShift N hW a (osEmbedInf N β hW y.2)⟫_ℂ -
        starRingEnd ℂ (vacCoeff N β x) * vacCoeff N β y = _
    ring
  rw [hSub]; exact hExp a

/-- **Exact Spatial Cluster Decomposition on `VacPlaqOSHilbert`:** for all `u, v : VacPlaqOSHilbert`
and `ε > 0`, `‖⟪u, U_a v⟫ - ⟪u, Ω⟫ ⟪Ω, v⟫‖ < ε` for all sufficiently large `spatialNorm a`. -/
theorem fullSpatialShift_spatial_cluster (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u v : VacPlaqOSHilbert N β hW) :
    ∀ ε : ℝ, 0 < ε → ∃ rad : ℕ, ∀ a : Fin 3 → ℤ, rad ≤ spatialNorm a →
      ‖⟪u, fullSpatialShift N hW a v⟫_ℂ - ⟪u, osVacuum N β hW⟫_ℂ * ⟪osVacuum N β hW, v⟫_ℂ‖ < ε := by
  intro ε hε
  obtain ⟨rad, hrad⟩ := bulkSpatialShift_weak_mixing N hW (WithLp.ofLp u).2 (WithLp.ofLp v).2 ε hε
  refine ⟨rad, fun a ha => ?_⟩
  have hSub : ⟪u, fullSpatialShift N hW a v⟫_ℂ - ⟪u, osVacuum N β hW⟫_ℂ * ⟪osVacuum N β hW, v⟫_ℂ =
      ⟪(WithLp.ofLp u).2, bulkSpatialShift N hW a (WithLp.ofLp v).2⟫_ℂ := by
    rw [fullSpatialShift_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_osVacuum_right,
      inner_osVacuum_left, RCLike.inner_apply, mul_comm (WithLp.ofLp v).1]; ring
  rw [hSub]; exact hrad a ha

/-- **Filter Formulation of Spatial Cluster Decomposition on `VacPlaqOSHilbert`:**
`⟪u, fullSpatialShift a v⟫_ℂ → ⟪u, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ` along `cocompact (Fin 3 → ℤ)`. -/
theorem fullSpatialShift_tendsto_cluster (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u v : VacPlaqOSHilbert N β hW) :
    Tendsto (fun a : Fin 3 → ℤ => ⟪u, fullSpatialShift N hW a v⟫_ℂ) (cocompact (Fin 3 → ℤ))
      (nhds (⟪u, osVacuum N β hW⟫_ℂ * ⟪osVacuum N β hW, v⟫_ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨rad, hrad⟩ := fullSpatialShift_spatial_cluster N hW u v ε hε
  exact (eventually_spatialNorm_ge_cocompact rad).mono fun a ha => by
    simpa [dist_eq_norm] using hrad a ha

/-! ### 4. Pure `SU(3)` Yang–Mills Benchmark & All-`N` Master Theorem -/

/-- **Pure `SU(3)` Yang–Mills (the QCD Gauge Group) Vacuum + Single-Plaquette OS Sector, Unique
Vacuum, Prefactor-Free Spectral Mass Gap & Cluster Decomposition Benchmark.** -/
theorem su3_ym_full_os_cluster_gap_benchmark :
    ∃ (β₀ : ℝ) (hW : SUND4Gap.InGapWindow β₀),
      InVarPosWindow 3 β₀ ∧
      (∀ x y : FullPosTimeObsZ4,
        ⟪fullOSEmbed 3 β₀ hW x, fullOSEmbed 3 β₀ hW y⟫_ℂ = fullOSInnerInf 3 β₀ x y) ∧
      DenseRange (fullOSEmbed 3 β₀ hW) ∧
      (‖osVacuum 3 β₀ hW‖ = 1 ∧
        (∀ p : PosTimePlaqZ4, ⟪osVacuum 3 β₀ hW, fullOSEmbed 3 β₀ hW (0, Finsupp.single p 1)⟫_ℂ =
          (plaqExpectInfSUN 3 β₀ : ℂ)) ∧
        (∀ k, fullTransferOp 3 hW k (osVacuum 3 β₀ hW) = osVacuum 3 β₀ hW) ∧
        (∀ a, fullSpatialShift 3 hW a (osVacuum 3 β₀ hW) = osVacuum 3 β₀ hW)) ∧
      (∀ v : VacPlaqOSHilbert 3 β₀ hW,
        (fullTransferOp 3 hW 1 v = v ↔ ∃ c : ℂ, v = c • osVacuum 3 β₀ hW) ∧
        ((∀ a, fullSpatialShift 3 hW a v = v) ↔ ∃ c : ℂ, v = c • osVacuum 3 β₀ hW)) ∧
      ((∀ k, IsSelfAdjoint (fullTransferOp 3 hW k) ∧ ‖fullTransferOp 3 hW k‖ = 1) ∧
        (∀ v : VacPlaqOSHilbert 3 β₀ hW, ⟪osVacuum 3 β₀ hW, v⟫_ℂ = 0 →
          ∀ k, ‖fullTransferOp 3 hW k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖)) ∧
      (∀ u v : VacPlaqOSHilbert 3 β₀ hW,
        (∀ k, ‖⟪u, fullTransferOp 3 hW k v⟫_ℂ - ⟪u, osVacuum 3 β₀ hW⟫_ℂ * ⟪osVacuum 3 β₀ hW, v⟫_ℂ‖ ≤
          Real.exp (-(k : ℝ)) * ‖u‖ * ‖v‖) ∧
        Tendsto (fun a : Fin 3 → ℤ => ⟪u, fullSpatialShift 3 hW a v⟫_ℂ) (cocompact (Fin 3 → ℤ))
          (nhds (⟪u, osVacuum 3 β₀ hW⟫_ℂ * ⟪osVacuum 3 β₀ hW, v⟫_ℂ))) ∧
      (∃ v : VacPlaqOSHilbert 3 β₀ hW, ⟪osVacuum 3 β₀ hW, v⟫_ℂ = 0 ∧ v ≠ 0 ∧ (1 : ℝ) / 36 ≤ ‖v‖ ^ 2) := by
  obtain ⟨β₀, hV, hW, _⟩ := varPosWindow_nonempty (N := 3) (by omega)
  obtain ⟨v, hOrth, hv, hLo⟩ := fullOSHilbert_nontrivial_orth_vacuum (N := 3) (by omega) hV
  exact ⟨β₀, hW, hV,
    fullOSEmbed_inner 3 hW,
    denseRange_fullOSEmbed 3 hW,
    ⟨osVacuum_norm 3 β₀ hW, inner_osVacuum_single_plaq 3 hW,
      fullTransferOp_osVacuum 3 hW, fullSpatialShift_osVacuum 3 hW⟩,
    fun v => ⟨fullTransferOp_fixed_iff_vacuum 3 hW v, fullSpatialShift_fixed_iff_vacuum 3 hW v⟩,
    ⟨fun k => ⟨fullTransferOp_isSelfAdjoint 3 hW k, fullTransferOp_norm_eq_one 3 hW k⟩,
      fun _ hO => fullTransferOp_gap_on_orth_vacuum 3 hW hO⟩,
    fun u v => ⟨fullTransferOp_temporal_cluster 3 hW u v, fullSpatialShift_tendsto_cluster 3 hW u v⟩,
    ⟨v, hOrth, hv, by simpa [show (4 : ℝ) * (3 : ℝ) ^ 2 = 36 by norm_num] using hLo⟩⟩

/-- **Master Theorem: Vacuum + Single-Plaquette Infinite-Volume OS Sector, Unique Invariant Vacuum,
Prefactor-Free Spectral Mass Gap Above `Ω` & Spatial/Temporal Cluster Decomposition for Coupled 4D
Pure `SU(N)` Yang–Mills (`∀ N ≥ 2`).** -/
theorem coupled_4d_suN_full_os_cluster_gap_master {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₀ : ℝ) (hW : SUND4Gap.InGapWindow β₀),
      InVarPosWindow N β₀ ∧ InBulkWindow β₀ ∧
      (∀ x y : FullPosTimeObsZ4,
        ⟪fullOSEmbed N β₀ hW x, fullOSEmbed N β₀ hW y⟫_ℂ = fullOSInnerInf N β₀ x y) ∧
      DenseRange (fullOSEmbed N β₀ hW) ∧
      (‖osVacuum N β₀ hW‖ = 1 ∧
        (∀ p : PosTimePlaqZ4, ⟪osVacuum N β₀ hW, fullOSEmbed N β₀ hW (0, Finsupp.single p 1)⟫_ℂ =
          (plaqExpectInfSUN N β₀ : ℂ)) ∧
        (∀ k, fullTransferOp N hW k (osVacuum N β₀ hW) = osVacuum N β₀ hW) ∧
        (∀ a, fullSpatialShift N hW a (osVacuum N β₀ hW) = osVacuum N β₀ hW)) ∧
      (∀ v : VacPlaqOSHilbert N β₀ hW,
        (fullTransferOp N hW 1 v = v ↔ ∃ c : ℂ, v = c • osVacuum N β₀ hW) ∧
        ((∀ a, fullSpatialShift N hW a v = v) ↔ ∃ c : ℂ, v = c • osVacuum N β₀ hW)) ∧
      ((fullTransferOp N hW 0 = 1 ∧
          (∀ k₁ k₂, fullTransferOp N hW (k₁ + k₂) = (fullTransferOp N hW k₁).comp (fullTransferOp N hW k₂)) ∧
          (∀ k, IsSelfAdjoint (fullTransferOp N hW k) ∧ ‖fullTransferOp N hW k‖ = 1) ∧
          (∀ a k u, fullSpatialShift N hW a (fullTransferOp N hW k u) =
            fullTransferOp N hW k (fullSpatialShift N hW a u))) ∧
        (∀ v : VacPlaqOSHilbert N β₀ hW, ⟪osVacuum N β₀ hW, v⟫_ℂ = 0 →
          ∀ k, ‖fullTransferOp N hW k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖) ∧
        (∀ (v : VacPlaqOSHilbert N β₀ hW) (μ : ℂ), v ≠ 0 → fullTransferOp N hW 1 v = μ • v →
          (μ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • osVacuum N β₀ hW) ∨
          (⟪osVacuum N β₀ hW, v⟫_ℂ = 0 ∧ μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1) ∧
            (μ ≠ 0 → 1 ≤ -Real.log |μ.re|)))) ∧
      (∀ u v : VacPlaqOSHilbert N β₀ hW,
        (∀ k, ‖⟪u, fullTransferOp N hW k v⟫_ℂ - ⟪u, osVacuum N β₀ hW⟫_ℂ * ⟪osVacuum N β₀ hW, v⟫_ℂ‖ ≤
          Real.exp (-(k : ℝ)) * ‖u‖ * ‖v‖) ∧
        (∀ ε > 0, ∃ rad : ℕ, ∀ a : Fin 3 → ℤ, rad ≤ spatialNorm a →
          ‖⟪u, fullSpatialShift N hW a v⟫_ℂ - ⟪u, osVacuum N β₀ hW⟫_ℂ * ⟪osVacuum N β₀ hW, v⟫_ℂ‖ < ε) ∧
        Tendsto (fun a : Fin 3 → ℤ => ⟪u, fullSpatialShift N hW a v⟫_ℂ) (cocompact (Fin 3 → ℤ))
          (nhds (⟪u, osVacuum N β₀ hW⟫_ℂ * ⟪osVacuum N β₀ hW, v⟫_ℂ))) ∧
      (∃ v : VacPlaqOSHilbert N β₀ hW, ⟪osVacuum N β₀ hW, v⟫_ℂ = 0 ∧ v ≠ 0 ∧
        1 / (4 * (N : ℝ) ^ 2) ≤ ‖v‖ ^ 2) := by
  obtain ⟨β₀, hV, hW, hB⟩ := varPosWindow_nonempty hN
  exact ⟨β₀, hW, hV, hB,
    fullOSEmbed_inner N hW,
    denseRange_fullOSEmbed N hW,
    ⟨osVacuum_norm N β₀ hW, inner_osVacuum_single_plaq N hW,
      fullTransferOp_osVacuum N hW, fullSpatialShift_osVacuum N hW⟩,
    fun v => ⟨fullTransferOp_fixed_iff_vacuum N hW v, fullSpatialShift_fixed_iff_vacuum N hW v⟩,
    ⟨⟨fullTransferOp_zero N hW, fullTransferOp_add N hW,
        fun k => ⟨fullTransferOp_isSelfAdjoint N hW k, fullTransferOp_norm_eq_one N hW k⟩,
        fullSpatialShift_comm_transferOp N hW⟩,
      fun _ hO => fullTransferOp_gap_on_orth_vacuum N hW hO,
      fun _ _ hv hEig => fullTransferOp_eigenvalue_gap N hW hv hEig⟩,
    fun u v => ⟨fullTransferOp_temporal_cluster N hW u v,
      fullSpatialShift_spatial_cluster N hW u v,
      fullSpatialShift_tendsto_cluster N hW u v⟩,
    fullOSHilbert_nontrivial_orth_vacuum hN hV⟩

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
