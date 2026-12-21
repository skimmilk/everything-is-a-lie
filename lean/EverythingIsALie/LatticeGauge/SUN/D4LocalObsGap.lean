/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4LocalObsTransfer

/-!
# Full Local-Observable & Wilson-Loop OS Mass Gap (`‖T_1|_{Ω⊥}‖ ≤ e⁻¹`), Unique Vacuum & Clustering

Establishes the prefactor-free spectral mass gap (`‖T_1|_{Ω⊥}‖ ≤ e⁻¹`), complete eigenvalue
dichotomy, double uniqueness of the vacuum, and temporal & spatial cluster decomposition across
the ENTIRE local-observable OS Hilbert space `LocalObsOSHilbert` (and its closed gauge-invariant
subspace `GaugeInvOSHilbert`, containing ALL positive-time closed Wilson loops of arbitrary
non-planar 3D/4D shape and ALL finite products/polynomials thereof) in coupled 4D pure `SU(N)`
Yang–Mills lattice gauge theory for all `N ≥ 2` (including pure `SU(3)` Yang–Mills, the QCD gauge
group) throughout `SUND4Gap.InGapWindow β` (`0 < β` and `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1`):

1. **Prefactor-Free Mass Gap on ALL of `Ω⊥`:** `localObsTransferOp_gap_on_orth_vacuum`
   (`⟪Ω, v⟫_ℂ = 0 → ‖T_k v‖ ≤ e⁻ᵏ ‖v‖`), `localObsTransferOp_one_gap_on_orth_vacuum`,
   `localObsTransferOp_wilsonLoop_gap`, and `localObsTransferOp_eigenvalue_gap`.
2. **Double Vacuum Uniqueness & Cluster Decomposition:** `localObsTransferOp_fixed_iff_vacuum`
   (`T_1 v = v ↔ v ∈ ℂ · Ω`), `localObsSpatialShift_fixed_iff_vacuum`
   (`(∀ a, U_a v = v) ↔ v ∈ ℂ · Ω`), prefactor-free temporal clustering
   `localObsTransferOp_temporal_cluster`, and exact spatial cluster decomposition
   `localObsSpatialShift_tendsto_cluster` along `cocompact (Fin 3 → ℤ)`.
3. **Benchmarks & Master Theorem:** `su3_ym_local_obs_wilson_gap_benchmark` (pure `SU(3)`
   Yang–Mills with explicit non-planar 3D 6-link `bentLoop6Z4` and 4D 8-link `loop4D8Z4` Wilson
   loops) and `coupled_4d_suN_local_obs_os_gap_master` (`∀ N ≥ 2`).
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators InnerProductSpace
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.SUND4Bulk Filter Topology
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 PlaqZ4)
noncomputable section

/-! ### 1. Prefactor-Free Mass Gap on ALL of `Ω⊥`, Eigenvalue Dichotomy & Temporal Clustering -/

/-- **Prefactor-Free Contraction on `Ω⊥` (Projected Form)** across ALL of `LocalObsOSHilbert`. -/
theorem localObsTransferOp_subVac_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (v : LocalObsOSHilbert N β hW) :
    ‖localObsTransferOp N hW k (v - ⟪localObsVacuum N β hW, v⟫_ℂ • localObsVacuum N β hW)‖ ≤
      Real.exp (-(k : ℝ)) * ‖v - ⟪localObsVacuum N β hW, v⟫_ℂ • localObsVacuum N β hW‖ := by
  have hSubCont : Continuous (fun w : LocalObsOSHilbert N β hW =>
      w - ⟪localObsVacuum N β hW, w⟫_ℂ • localObsVacuum N β hW) :=
    continuous_id.sub ((Continuous.inner (𝕜 := ℂ) continuous_const continuous_id).smul continuous_const)
  refine UniformSpace.Completion.induction_on v
    (isClosed_le ((localObsTransferOp N hW k).continuous.comp hSubCont).norm (continuous_const.mul hSubCont.norm)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩
  change ‖localObsTransferOp N hW k (localObsEmbed N β hW F -
      ⟪localObsVacuum N β hW, localObsEmbed N β hW F⟫_ℂ • localObsVacuum N β hW)‖ ≤
    Real.exp (-(k : ℝ)) * ‖localObsEmbed N β hW F -
      ⟪localObsVacuum N β hW, localObsEmbed N β hW F⟫_ℂ • localObsVacuum N β hW‖
  rw [← localObsEmbed_subVac N hW F, localObsTransferOp_embed]
  exact localObsEmbed_timeShift_subVac_norm_le N hW k F

/-- **Prefactor-Free Spectral Mass Gap Across ALL Local Observables (and ALL Wilson-Loop States):**
for EVERY `v : LocalObsOSHilbert` with `⟪Ω, v⟫_ℂ = 0` and EVERY `k : ℕ`, `‖T_k v‖ ≤ e⁻ᵏ ‖v‖`. -/
theorem localObsTransferOp_gap_on_orth_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : LocalObsOSHilbert N β hW} (hOrth : ⟪localObsVacuum N β hW, v⟫_ℂ = 0) (k : ℕ) :
    ‖localObsTransferOp N hW k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖ := by
  simpa [hOrth] using localObsTransferOp_subVac_norm_le N hW k v

theorem localObsTransferOp_one_gap_on_orth_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : LocalObsOSHilbert N β hW} (hOrth : ⟪localObsVacuum N β hW, v⟫_ℂ = 0) :
    ‖localObsTransferOp N hW 1 v‖ ≤ Real.exp (-1) * ‖v‖ := by
  simpa using localObsTransferOp_gap_on_orth_vacuum N hW hOrth 1

/-- **Arbitrary Closed Wilson-Loop Gap Corollary:** every positive-time closed Wilson loop
`γ : ClosedLoopZ4` (planar or non-planar, arbitrary 3D/4D shape) defines a gauge-invariant state
in `GaugeInvOSHilbert` whose vacuum-subtracted excitation decays at rate `≥ 1` without prefactor. -/
theorem localObsTransferOp_wilsonLoop_gap (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (γ : ClosedLoopZ4) (hγ : IsPosTimeLoopZ4 γ) :
    let v := localObsEmbed N β hW (posWilsonLoopObs N γ hγ)
    let v₀ := v - localLinkExpectInfSUN N β (wilsonLoopObs N γ) • localObsVacuum N β hW
    v ∈ GaugeInvOSHilbert N β hW ∧ v₀ ∈ GaugeInvOSHilbert N β hW ∧
    ⟪localObsVacuum N β hW, v₀⟫_ℂ = 0 ∧
    ∀ k : ℕ, ‖localObsTransferOp N hW k v₀‖ ≤ Real.exp (-(k : ℝ)) * ‖v₀‖ := by
  intro v v₀
  have hvG : v ∈ GaugeInvOSHilbert N β hW := wilsonLoop_mem_gaugeInvOSHilbert N hW γ hγ
  have hv₀G : v₀ ∈ GaugeInvOSHilbert N β hW :=
    Submodule.sub_mem _ hvG (Submodule.smul_mem _ _ (localObsVacuum_mem_gaugeInv N hW))
  have hv₀Eq : v₀ = localObsEmbed N β hW (localObsSubVac N β (posWilsonLoopObs N γ hγ)) := by
    rw [localObsEmbed_subVac, inner_localObsVacuum_embed]; rfl
  have hOrth : ⟪localObsVacuum N β hW, v₀⟫_ℂ = 0 := by
    rw [hv₀Eq]; exact inner_localObsVacuum_subVac N hW (posWilsonLoopObs N γ hγ)
  exact ⟨hvG, hv₀G, hOrth, fun k => localObsTransferOp_gap_on_orth_vacuum N hW hOrth k⟩

/-- **Time-Transfer Uniqueness of the Vacuum on `LocalObsOSHilbert`:** `T_1 v = v ↔ v ∈ ℂ · Ω`. -/
theorem localObsTransferOp_fixed_iff_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (v : LocalObsOSHilbert N β hW) :
    localObsTransferOp N hW 1 v = v ↔ ∃ c : ℂ, v = c • localObsVacuum N β hW := by
  constructor
  · intro hFix
    set Ω := localObsVacuum N β hW; set w := v - ⟪Ω, v⟫_ℂ • Ω
    have hFixW : localObsTransferOp N hW 1 w = w := by
      simp only [w, map_sub, map_smul, hFix, show localObsTransferOp N hW 1 Ω = Ω from localObsTransferOp_vacuum N hW 1]
    have hLe := localObsTransferOp_subVac_norm_le N hW 1 v
    rw [show localObsTransferOp N hW 1 (v - ⟪Ω, v⟫_ℂ • Ω) = w from hFixW, Nat.cast_one] at hLe
    have hExpLt : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    exact ⟨⟪Ω, v⟫_ℂ, sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg w]))⟩
  · rintro ⟨c, rfl⟩; rw [map_smul, localObsTransferOp_vacuum]

/-- **Complete Eigenvalue Dichotomy for `localObsTransferOp 1` on `LocalObsOSHilbert`.** -/
theorem localObsTransferOp_eigenvalue_gap (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : LocalObsOSHilbert N β hW} (hv : v ≠ 0) {μ : ℂ} (hEig : localObsTransferOp N hW 1 v = μ • v) :
    (μ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • localObsVacuum N β hW) ∨
    (⟪localObsVacuum N β hW, v⟫_ℂ = 0 ∧ μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1) ∧ (μ ≠ 0 → 1 ≤ -Real.log |μ.re|)) := by
  set Ω := localObsVacuum N β hW
  have hIm : μ.im = 0 := by
    have h1 := localObsTransferOp_inner_left N hW 1 v v
    rw [hEig, inner_smul_left, inner_smul_right] at h1
    have hImEq := congrArg Complex.im (mul_right_cancel₀ (inner_self_ne_zero.mpr hv) h1)
    simp only [Complex.conj_im] at hImEq; linarith
  have hVacInner : ⟪Ω, v⟫_ℂ = μ * ⟪Ω, v⟫_ℂ := by
    have h1 := localObsTransferOp_inner_left N hW 1 Ω v
    rw [localObsTransferOp_vacuum, hEig, inner_smul_right] at h1; exact h1
  by_cases hOrth : ⟪Ω, v⟫_ℂ = 0
  · right
    have hNorm : ‖μ‖ ≤ Real.exp (-1) := le_of_mul_le_mul_right
      (by rw [← norm_smul, ← hEig]; exact localObsTransferOp_one_gap_on_orth_vacuum N hW hOrth) (norm_pos_iff.mpr hv)
    have hAbs : |μ.re| ≤ Real.exp (-1) := by
      have hμ : μ = (μ.re : ℂ) := Complex.ext rfl hIm
      rwa [show |μ.re| = ‖μ‖ by conv_rhs => rw [hμ]; rw [Complex.norm_real, Real.norm_eq_abs]]
    refine ⟨hOrth, hIm, hAbs, fun hμ => ?_⟩
    have hLog := Real.log_le_log (abs_pos.mpr fun h0 => hμ (Complex.ext h0 hIm)) hAbs
    rw [Real.log_exp] at hLog; linarith
  · left
    have hμ1 : μ = 1 := mul_right_cancel₀ hOrth (by simpa using hVacInner.symm)
    obtain ⟨c, rfl⟩ := (localObsTransferOp_fixed_iff_vacuum N hW v).mp (by rwa [hμ1, one_smul] at hEig)
    exact ⟨hμ1, c, fun h0 => hv (by simp [h0]), rfl⟩

/-- **Prefactor-Free Exponential Temporal Cluster Decomposition on ALL of `LocalObsOSHilbert`.** -/
theorem localObsTransferOp_temporal_cluster (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u v : LocalObsOSHilbert N β hW) (k : ℕ) :
    ‖⟪u, localObsTransferOp N hW k v⟫_ℂ - ⟪u, localObsVacuum N β hW⟫_ℂ * ⟪localObsVacuum N β hW, v⟫_ℂ‖ ≤
      Real.exp (-(k : ℝ)) * ‖u‖ * ‖v‖ := by
  set Ω := localObsVacuum N β hW; set u' := u - ⟪Ω, u⟫_ℂ • Ω; set v' := v - ⟪Ω, v⟫_ℂ • Ω
  have hSub : ⟪u, localObsTransferOp N hW k v⟫_ℂ - ⟪u, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ = ⟪u', localObsTransferOp N hW k v'⟫_ℂ := by
    have hTΩ : ⟪Ω, localObsTransferOp N hW k v⟫_ℂ = ⟪Ω, v⟫_ℂ := by
      rw [← localObsTransferOp_inner_left, show localObsTransferOp N hW k Ω = Ω from localObsTransferOp_vacuum N hW k]
    have hTΩ0 : localObsTransferOp N hW k Ω = Ω := localObsTransferOp_vacuum N hW k
    have hΩnorm : ‖Ω‖ = 1 := localObsVacuum_norm N hW
    simp only [u', v', map_sub, map_smul, hTΩ0, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, hTΩ, inner_self_eq_norm_sq_to_K, hΩnorm]
    rw [← inner_conj_symm u Ω]; simp
  have hu' : ‖u'‖ ≤ ‖u‖ := by have := pythagoras_localObsVacuum N hW u; nlinarith [norm_nonneg u', norm_nonneg u, sq_nonneg ‖⟪Ω, u⟫_ℂ‖]
  have hv' : ‖v'‖ ≤ ‖v‖ := by have := pythagoras_localObsVacuum N hW v; nlinarith [norm_nonneg v', norm_nonneg v, sq_nonneg ‖⟪Ω, v⟫_ℂ‖]
  rw [hSub]
  calc ‖⟪u', localObsTransferOp N hW k v'⟫_ℂ‖ ≤ ‖u'‖ * ‖localObsTransferOp N hW k v'‖ := norm_inner_le_norm _ _
    _ ≤ ‖u'‖ * (Real.exp (-(k : ℝ)) * ‖v'‖) := mul_le_mul_of_nonneg_left (localObsTransferOp_subVac_norm_le N hW k v) (norm_nonneg _)
    _ = Real.exp (-(k : ℝ)) * (‖u'‖ * ‖v'‖) := by ring
    _ ≤ Real.exp (-(k : ℝ)) * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left (mul_le_mul hu' hv' (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    _ = Real.exp (-(k : ℝ)) * ‖u‖ * ‖v‖ := by ring

/-! ### 2. Spatial Cluster Decomposition & Spatial Vacuum Uniqueness on ALL of `LocalObsOSHilbert` -/

private lemma spatialNorm_le_add_linkDistZ4 (a : Fin 3 → ℤ) (e₁ e₂ : LinkZ4) :
    (spatialNorm a : ℝ) ≤ (linkDistZ4 e₁ e₂ : ℝ) + (linkDistZ4 e₁ (shiftLinkZ4 (spatialShiftVec a) e₂) : ℝ) := by
  have hCoord : ∀ i : Fin 3, ((a i).natAbs : ℝ) ≤
      (linkDistZ4 e₁ e₂ : ℝ) + (linkDistZ4 e₁ (shiftLinkZ4 (spatialShiftVec a) e₂) : ℝ) := fun i => by
    let μ : Fin 4 := ⟨i.1, by omega⟩
    have h1 : (e₁.2 μ - e₂.2 μ).natAbs ≤ linkDistZ4 e₁ e₂ :=
      Finset.le_sup (f := fun ρ : Fin 4 => (e₁.2 ρ - e₂.2 ρ).natAbs) (Finset.mem_univ μ)
    have h2 : (e₁.2 μ - (shiftLinkZ4 (spatialShiftVec a) e₂).2 μ).natAbs ≤ linkDistZ4 e₁ (shiftLinkZ4 (spatialShiftVec a) e₂) :=
      Finset.le_sup (f := fun ρ : Fin 4 => (e₁.2 ρ - (shiftLinkZ4 (spatialShiftVec a) e₂).2 ρ).natAbs) (Finset.mem_univ μ)
    have hSh : (shiftLinkZ4 (spatialShiftVec a) e₂).2 μ = e₂.2 μ + a i := by
      change e₂.2 μ + spatialShiftVec a μ = e₂.2 μ + a i; simp [spatialShiftVec, μ]
    have hTri : (a i).natAbs ≤ (e₁.2 μ - e₂.2 μ).natAbs + (e₁.2 μ - (shiftLinkZ4 (spatialShiftVec a) e₂).2 μ).natAbs := by
      rw [hSh]; omega
    exact_mod_cast hTri.trans (Nat.add_le_add h1 h2)
  unfold spatialNorm; push_cast [Nat.cast_max]; exact max_le (hCoord 0) (max_le (hCoord 1) (hCoord 2))

private lemma spatialNorm_le_sup_add_linkSetDist (a : Fin 3 → ℤ) {E₁ E₂ : Finset LinkZ4}
    (h1 : E₁.Nonempty) (h2 : E₂.Nonempty) :
    (spatialNorm a : ℝ) ≤ (((E₁ ×ˢ E₂).sup (fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) : ℕ) : ℝ) +
      (linkSetDistZ4 E₁ (by classical exact E₂.image (shiftLinkZ4 (spatialShiftVec a))) : ℝ) := by
  classical
  have h2' : (E₂.image (shiftLinkZ4 (spatialShiftVec a))).Nonempty := h2.image _
  obtain ⟨⟨e₁, e₂'⟩, hmem, hMin⟩ := Finset.exists_min_image (E₁ ×ˢ E₂.image (shiftLinkZ4 (spatialShiftVec a)))
    (fun x => linkDistZ4 x.1 x.2) (h1.product h2')
  rcases Finset.mem_product.mp hmem with ⟨he₁, he₂'⟩
  rcases Finset.mem_image.mp he₂' with ⟨e₂, he₂, rfl⟩
  have hMinEq : linkDistZ4 e₁ (shiftLinkZ4 (spatialShiftVec a) e₂) = linkSetDistZ4 E₁ (E₂.image (shiftLinkZ4 (spatialShiftVec a))) := by
    unfold linkSetDistZ4; rw [dif_pos ⟨h1, h2'⟩]
    exact le_antisymm (Finset.le_inf' (h1.product h2') _ hMin)
      (Finset.inf'_le (fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) (Finset.mem_product.mpr ⟨he₁, he₂'⟩))
  have hm2 : (e₁, e₂) ∈ E₁ ×ˢ E₂ := Finset.mem_product.mpr ⟨he₁, he₂⟩
  have hSup : (linkDistZ4 e₁ e₂ : ℝ) ≤ (((E₁ ×ˢ E₂).sup (fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) : ℕ) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2) hm2
  have hSp := spatialNorm_le_add_linkDistZ4 a e₁ e₂
  rw [hMinEq] at hSp; linarith

/-- **Exponential Spatial Cluster Decay on ALL Local Positive-Time Observables.** -/
theorem localObsSpatialShift_embed_exp_cluster (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (F G : PosLocalLinkObs N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : Fin 3 → ℤ,
      ‖⟪localObsEmbed N β hW F, localObsSpatialShift N hW a (localObsEmbed N β hW G)⟫_ℂ -
          ⟪localObsEmbed N β hW F, localObsVacuum N β hW⟫_ℂ * ⟪localObsVacuum N β hW, localObsEmbed N β hW G⟫_ℂ‖ ≤
        K * Real.exp (-(spatialNorm a : ℝ)) := by
  classical
  rcases F.isPos with ⟨E₁, _, hE₁⟩; rcases G.isPos with ⟨E₂, _, hE₂⟩
  have hSubEq : ∀ a : Fin 3 → ℤ,
      ⟪localObsEmbed N β hW F, localObsSpatialShift N hW a (localObsEmbed N β hW G)⟫_ℂ -
          ⟪localObsEmbed N β hW F, localObsVacuum N β hW⟫_ℂ * ⟪localObsVacuum N β hW, localObsEmbed N β hW G⟫_ℂ =
        localLinkConnInfSUN N β (osReflectObs F.toObs) (shiftLocalLinkObs (spatialShiftVec a) G.toObs) := fun a => by
    rw [← posSpatialShiftObs_toObs N a G, ← localObsOSInner_subVac N hW F (posSpatialShiftObs N a G), ← localObsEmbed_inner N hW,
      localObsEmbed_subVac, localObsEmbed_subVac, localObsSpatialShift_embed,
      inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, localObsVacuum_norm N hW,
      inner_localObsVacuum_embed, inner_localObsVacuum_embed, posSpatialShiftObs_toObs,
      localLinkExpectInfSUN_translate N _ _ hW,
      ← inner_conj_symm (localObsEmbed N β hW F) (localObsVacuum N β hW), inner_localObsVacuum_embed]; simp; ring
  by_cases h12 : E₁.Nonempty ∧ E₂.Nonempty
  · set R₁ := E₁.image timeReflectLink
    let D : ℕ := (R₁ ×ˢ E₂).sup (fun x : LinkZ4 × LinkZ4 => linkDistZ4 x.1 x.2)
    let K : ℝ := 4 * (osReflectObs F.toObs).bound * G.toObs.bound *
      SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card * Real.exp (D : ℝ)
    have hK : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (osReflectObs F.toObs).bound_pos.le)
      G.toObs.bound_pos.le) (SUND4Gap.multiPlaqGapPrefactor_pos _ _).le) (Real.exp_nonneg _)
    refine ⟨K, hK, fun a => ?_⟩
    rw [hSubEq a]
    have hDec := localLinkConnInfSUN_exp_decay N hW (osReflectObs_supportedOn hE₁) (shiftLocalLinkObs_supportedOn (spatialShiftVec a) hE₂)
    have hBoundLe : (shiftLocalLinkObs (spatialShiftVec a) G.toObs).bound ≤ G.toObs.bound := by
      unfold LocalLinkObs.bound; refine max_le (le_max_left _ _) ?_
      have hNe : (Set.range fun u : { e : LinkZ4 // e ∈ (shiftLocalLinkObs (spatialShiftVec a) G.toObs).supp } → CompactSU N =>
          ‖(shiftLocalLinkObs (spatialShiftVec a) G.toObs).1 (extendByOneSUN u)‖).Nonempty := ⟨_, ⟨fun _ => 1, rfl⟩⟩
      exact csSup_le hNe fun _ ⟨u, hu⟩ => hu ▸ G.toObs.norm_le_bound _
    rw [Finset.card_image_of_injective E₁ timeReflectLink_injective,
      Finset.card_image_of_injective E₂ (shiftLinkZ4_injective _)] at hDec
    have hExp : Real.exp (-(linkSetDistZ4 R₁ (E₂.image (shiftLinkZ4 (spatialShiftVec a))) : ℝ)) ≤
        Real.exp (D : ℝ) * Real.exp (-(spatialNorm a : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [spatialNorm_le_sup_add_linkSetDist a (h12.1.image timeReflectLink) h12.2])
    have hPreNN : 0 ≤ 4 * (osReflectObs F.toObs).bound * G.toObs.bound * SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (osReflectObs F.toObs).bound_pos.le) G.toObs.bound_pos.le)
        (SUND4Gap.multiPlaqGapPrefactor_pos _ _).le
    have hPreLe : 4 * (osReflectObs F.toObs).bound * (shiftLocalLinkObs (spatialShiftVec a) G.toObs).bound *
        SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card ≤
        4 * (osReflectObs F.toObs).bound * G.toObs.bound * SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBoundLe
        (mul_nonneg (by norm_num) (osReflectObs F.toObs).bound_pos.le))
        (SUND4Gap.multiPlaqGapPrefactor_pos _ _).le
    exact (hDec.trans (mul_le_mul hPreLe hExp (Real.exp_nonneg _) hPreNN)).trans_eq (by dsimp only [K]; ring)
  · have hEmpty : E₁ = ∅ ∨ E₂ = ∅ := by
      by_contra h; push Not at h; exact h12 h
    refine ⟨0, le_rfl, fun a => ?_⟩
    rw [hSubEq a, zero_mul]
    rcases hEmpty with rfl | rfl
    · let c : ℂ := (osReflectObs F.toObs).1 (fun _ => 1)
      have hC : osReflectObs F.toObs = c • (1 : LocalLinkObs N) := by
        apply Subtype.ext; funext U; change (osReflectObs F.toObs).1 U = c * 1; rw [mul_one]
        exact (osReflectObs_supportedOn hE₁) U (fun _ => 1) fun _ h => by simp at h
      unfold localLinkConnInfSUN
      rw [hC, smul_mul_assoc, one_mul, localLinkExpectInfSUN_smul N hW, localLinkExpectInfSUN_smul N hW,
        localLinkExpectInfSUN_one N hW, mul_one, sub_self, norm_zero]
    · let c : ℂ := (shiftLocalLinkObs (spatialShiftVec a) G.toObs).1 (fun _ => 1)
      have hC : shiftLocalLinkObs (spatialShiftVec a) G.toObs = c • (1 : LocalLinkObs N) := by
        apply Subtype.ext; funext U; change (shiftLocalLinkObs (spatialShiftVec a) G.toObs).1 U = c * 1; rw [mul_one]
        exact (shiftLocalLinkObs_supportedOn (spatialShiftVec a) hE₂) U (fun _ => 1) fun _ h => by simp at h
      unfold localLinkConnInfSUN
      rw [hC, mul_smul_comm, mul_one, localLinkExpectInfSUN_smul N hW, localLinkExpectInfSUN_smul N hW,
        localLinkExpectInfSUN_one N hW, mul_one, mul_comm _ c, sub_self, norm_zero]

/-- **Exact Spatial Cluster Decomposition on ALL of `LocalObsOSHilbert`.** -/
theorem localObsSpatialShift_spatial_cluster (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u v : LocalObsOSHilbert N β hW) :
    ∀ ε : ℝ, 0 < ε → ∃ rad : ℕ, ∀ a : Fin 3 → ℤ, rad ≤ spatialNorm a →
      ‖⟪u, localObsSpatialShift N hW a v⟫_ℂ - ⟪u, localObsVacuum N β hW⟫_ℂ * ⟪localObsVacuum N β hW, v⟫_ℂ‖ < ε := by
  intro ε hε; set Ω := localObsVacuum N β hW
  have hDense := Metric.denseRange_iff.mp (denseRange_localObsEmbed N hW)
  obtain ⟨F, hF⟩ := hDense u (ε / (6 * (‖v‖ + 1))) (by positivity)
  let u0 := localObsEmbed N β hW F; have hu0 : ‖u - u0‖ < ε / (6 * (‖v‖ + 1)) := by rwa [dist_eq_norm] at hF
  obtain ⟨G, hG⟩ := hDense v (ε / (6 * (‖u0‖ + 1))) (by positivity)
  let v0 := localObsEmbed N β hW G; have hv0 : ‖v - v0‖ < ε / (6 * (‖u0‖ + 1)) := by rwa [dist_eq_norm] at hG
  obtain ⟨K, _, hExp⟩ := localObsSpatialShift_embed_exp_cluster N hW F G
  obtain ⟨rad, hrad⟩ := exists_nat_gt (Real.log (3 * (K + 1) / ε))
  refine ⟨rad, fun a ha => ?_⟩
  have hSplit : (⟪u, localObsSpatialShift N hW a v⟫_ℂ - ⟪u, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ) =
      (⟪u - u0, localObsSpatialShift N hW a v⟫_ℂ - ⟪u - u0, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ) +
      (⟪u0, localObsSpatialShift N hW a (v - v0)⟫_ℂ - ⟪u0, Ω⟫_ℂ * ⟪Ω, v - v0⟫_ℂ) +
      (⟪u0, localObsSpatialShift N hW a v0⟫_ℂ - ⟪u0, Ω⟫_ℂ * ⟪Ω, v0⟫_ℂ) := by
    rw [map_sub, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hB1 : ‖⟪u - u0, localObsSpatialShift N hW a v⟫_ℂ - ⟪u - u0, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ‖ < ε / 3 := by
    have h1 : ‖⟪u - u0, localObsSpatialShift N hW a v⟫_ℂ‖ ≤ ‖u - u0‖ * ‖v‖ := by
      simpa [(localObsSpatialShift N hW a).norm_map] using norm_inner_le_norm (𝕜 := ℂ) (u - u0) (localObsSpatialShift N hW a v)
    have h2 : ‖⟪u - u0, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ‖ ≤ ‖u - u0‖ * ‖v‖ := by
      rw [norm_mul]
      have ha1 := norm_inner_le_norm (𝕜 := ℂ) (u - u0) Ω; rw [localObsVacuum_norm N hW, mul_one] at ha1
      have ha2 := norm_inner_le_norm (𝕜 := ℂ) Ω v; rw [localObsVacuum_norm N hW, one_mul] at ha2
      exact mul_le_mul ha1 ha2 (norm_nonneg _) (norm_nonneg _)
    have hmul : 2 * (‖u - u0‖ * ‖v‖) < 2 * ((ε / (6 * (‖v‖ + 1))) * (‖v‖ + 1)) := by
      have : ‖u - u0‖ * ‖v‖ ≤ ‖u - u0‖ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      have : ‖u - u0‖ * (‖v‖ + 1) < (ε / (6 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hu0 (by positivity)
      linarith
    have hEq : 2 * ((ε / (6 * (‖v‖ + 1))) * (‖v‖ + 1)) = ε / 3 := by
      have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
      field_simp [hv1]; ring
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hB2 : ‖⟪u0, localObsSpatialShift N hW a (v - v0)⟫_ℂ - ⟪u0, Ω⟫_ℂ * ⟪Ω, v - v0⟫_ℂ‖ < ε / 3 := by
    have h1 : ‖⟪u0, localObsSpatialShift N hW a (v - v0)⟫_ℂ‖ ≤ ‖u0‖ * ‖v - v0‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) u0 (localObsSpatialShift N hW a (v - v0))
      rwa [(localObsSpatialShift N hW a).norm_map] at h
    have h2 : ‖⟪u0, Ω⟫_ℂ * ⟪Ω, v - v0⟫_ℂ‖ ≤ ‖u0‖ * ‖v - v0‖ := by
      rw [norm_mul]
      have ha1 := norm_inner_le_norm (𝕜 := ℂ) u0 Ω; rw [localObsVacuum_norm N hW, mul_one] at ha1
      have ha2 := norm_inner_le_norm (𝕜 := ℂ) Ω (v - v0); rw [localObsVacuum_norm N hW, one_mul] at ha2
      exact mul_le_mul ha1 ha2 (norm_nonneg _) (norm_nonneg _)
    have hmul : 2 * (‖u0‖ * ‖v - v0‖) < 2 * ((‖u0‖ + 1) * (ε / (6 * (‖u0‖ + 1)))) := by
      have : ‖u0‖ * ‖v - v0‖ ≤ (‖u0‖ + 1) * ‖v - v0‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have : (‖u0‖ + 1) * ‖v - v0‖ < (‖u0‖ + 1) * (ε / (6 * (‖u0‖ + 1))) := mul_lt_mul_of_pos_left hv0 (by positivity)
      linarith
    have hEq : 2 * ((‖u0‖ + 1) * (ε / (6 * (‖u0‖ + 1)))) = ε / 3 := by
      have hu1 : ‖u0‖ + 1 ≠ 0 := by positivity
      field_simp [hu1]; ring
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hB3 : ‖⟪u0, localObsSpatialShift N hW a v0⟫_ℂ - ⟪u0, Ω⟫_ℂ * ⟪Ω, v0⟫_ℂ‖ < ε / 3 := by
    have hLog : Real.log (3 * (K + 1) / ε) < (spatialNorm a : ℝ) := hrad.trans_le (by exact_mod_cast ha)
    have hExpLt : 3 * (K + 1) / ε < Real.exp (spatialNorm a : ℝ) := by
      rw [← Real.exp_log (by positivity : 0 < 3 * (K + 1) / ε)]; exact Real.exp_lt_exp.mpr hLog
    have hInv : (K + 1) * Real.exp (-(spatialNorm a : ℝ)) < ε / 3 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have hMul := (div_lt_iff₀ hε).mp hExpLt; linarith
    exact (hExp a).trans_lt ((mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)).trans hInv)
  rw [hSplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- **Filter Formulation of Spatial Cluster Decomposition on `LocalObsOSHilbert`.** -/
theorem localObsSpatialShift_tendsto_cluster (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u v : LocalObsOSHilbert N β hW) :
    Tendsto (fun a : Fin 3 → ℤ => ⟪u, localObsSpatialShift N hW a v⟫_ℂ) (cocompact (Fin 3 → ℤ))
      (nhds (⟪u, localObsVacuum N β hW⟫_ℂ * ⟪localObsVacuum N β hW, v⟫_ℂ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨rad, hrad⟩ := localObsSpatialShift_spatial_cluster N hW u v ε hε
  exact (eventually_spatialNorm_ge_cocompact rad).mono fun a ha => by simpa [dist_eq_norm] using hrad a ha

/-- **Spatial-Translation Uniqueness of the Vacuum on `LocalObsOSHilbert`:** `(∀ a, U_a v = v) ↔ v ∈ ℂ · Ω`. -/
theorem localObsSpatialShift_fixed_iff_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (v : LocalObsOSHilbert N β hW) :
    (∀ a : Fin 3 → ℤ, localObsSpatialShift N hW a v = v) ↔ ∃ c : ℂ, v = c • localObsVacuum N β hW := by
  constructor
  · intro hInv
    set Ω := localObsVacuum N β hW; set w := v - ⟪Ω, v⟫_ℂ • Ω
    have hwInv : ∀ a, localObsSpatialShift N hW a w = w := fun a => by
      simp only [w, map_sub, map_smul, hInv, show localObsSpatialShift N hW a Ω = Ω from localObsSpatialShift_vacuum N hW a]
    have hwOrth : ⟪Ω, w⟫_ℂ = 0 := by
      have hΩnorm : ‖Ω‖ = 1 := localObsVacuum_norm N hW
      simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩnorm]; simp
    have hw0 : w = 0 := by
      by_contra hne
      obtain ⟨rad, hrad⟩ := localObsSpatialShift_spatial_cluster N hW w w (‖w‖ ^ 2) (sq_pos_of_pos (norm_pos_iff.mpr hne))
      have h1 := hrad (fun _ => (rad : ℤ)) (by rw [spatialNorm_const])
      rw [hwInv, hwOrth, mul_zero, sub_zero, inner_self_eq_norm_sq_to_K] at h1
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w‖)] at h1
      exact lt_irrefl _ h1
    exact ⟨⟪Ω, v⟫_ℂ, sub_eq_zero.mp hw0⟩
  · rintro ⟨c, rfl⟩ a; rw [map_smul, localObsSpatialShift_vacuum]

/-! ### 3. Pure `SU(3)` Yang–Mills Non-Planar Wilson-Loop Benchmark & All-`N ≥ 2` Master Theorem -/

/-- **Pure `SU(3)` Yang–Mills (QCD Gauge Group) Full Local-Observable & Non-Planar Wilson-Loop
OS Hilbert Space, Unique Vacuum, Cluster Decomposition & Prefactor-Free Mass Gap Benchmark
(`‖T_1|_{Ω⊥}‖ ≤ e⁻¹`), featuring explicit non-planar 3D 6-link (`bentLoop6Z4`) and 4D 8-link
(`loop4D8Z4`) closed Wilson loops inside `GaugeInvOSHilbert`.** -/
theorem su3_ym_local_obs_wilson_gap_benchmark :
    ∃ (β₀ : ℝ) (hW : SUND4Gap.InGapWindow β₀),
      InVarPosWindow 3 β₀ ∧
      (∀ γ : ClosedLoopZ4, IsGaugeInvariantObs (wilsonLoopObs 3 γ)) ∧
      (let v6 := localObsEmbed 3 β₀ hW (posWilsonLoopObs 3 bentLoop6Z4 bentLoop6Z4_isPosTime)
       let v6₀ := v6 - localLinkExpectInfSUN 3 β₀ (wilsonLoopObs 3 bentLoop6Z4) • localObsVacuum 3 β₀ hW
       let v8 := localObsEmbed 3 β₀ hW (posWilsonLoopObs 3 loop4D8Z4 loop4D8Z4_isPosTime)
       let v8₀ := v8 - localLinkExpectInfSUN 3 β₀ (wilsonLoopObs 3 loop4D8Z4) • localObsVacuum 3 β₀ hW
       v6 ∈ GaugeInvOSHilbert 3 β₀ hW ∧ v8 ∈ GaugeInvOSHilbert 3 β₀ hW ∧
       (∀ k, ‖localObsTransferOp 3 hW k v6₀‖ ≤ Real.exp (-(k : ℝ)) * ‖v6₀‖) ∧
       (∀ k, ‖localObsTransferOp 3 hW k v8₀‖ ≤ Real.exp (-(k : ℝ)) * ‖v8₀‖)) ∧
      (‖localObsVacuum 3 β₀ hW‖ = 1 ∧ localObsVacuum 3 β₀ hW ∈ GaugeInvOSHilbert 3 β₀ hW ∧
        (∀ v : LocalObsOSHilbert 3 β₀ hW,
          (localObsTransferOp 3 hW 1 v = v ↔ ∃ c : ℂ, v = c • localObsVacuum 3 β₀ hW) ∧
          ((∀ a, localObsSpatialShift 3 hW a v = v) ↔ ∃ c : ℂ, v = c • localObsVacuum 3 β₀ hW))) ∧
      (∀ v : LocalObsOSHilbert 3 β₀ hW, ⟪localObsVacuum 3 β₀ hW, v⟫_ℂ = 0 →
        ∀ k, ‖localObsTransferOp 3 hW k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖) ∧
      (∃ v : LocalObsOSHilbert 3 β₀ hW, v ∈ GaugeInvOSHilbert 3 β₀ hW ∧
        ⟪localObsVacuum 3 β₀ hW, v⟫_ℂ = 0 ∧ v ≠ 0 ∧ (1 : ℝ) / 36 ≤ ‖v‖ ^ 2) := by
  obtain ⟨β₀, hV, hW, _⟩ := varPosWindow_nonempty (N := 3) (by omega)
  obtain ⟨v, hvG, hOrth, hv, hLo⟩ := localObsOSHilbert_nontrivial_orth_vacuum (N := 3) (by omega) hV
  have h6 := localObsTransferOp_wilsonLoop_gap 3 hW bentLoop6Z4 bentLoop6Z4_isPosTime
  have h8 := localObsTransferOp_wilsonLoop_gap 3 hW loop4D8Z4 loop4D8Z4_isPosTime
  exact ⟨β₀, hW, hV, wilsonLoopObs_gauge_invariant 3,
    ⟨h6.1, h8.1, h6.2.2.2, h8.2.2.2⟩,
    ⟨localObsVacuum_norm 3 hW, localObsVacuum_mem_gaugeInv 3 hW, fun u =>
      ⟨localObsTransferOp_fixed_iff_vacuum 3 hW u, localObsSpatialShift_fixed_iff_vacuum 3 hW u⟩⟩,
    fun _ hO => localObsTransferOp_gap_on_orth_vacuum 3 hW hO,
    ⟨v, hvG, hOrth, hv, by simpa [show (4 : ℝ) * (3 : ℝ) ^ 2 = 36 by norm_num] using hLo⟩⟩

/-- **Master Theorem: Full Local-Observable & Arbitrary Wilson-Loop Algebra OS Hilbert Space,
Gauge-Invariant Sector, Double Vacuum Uniqueness, Cluster Decomposition & Prefactor-Free Spectral
Mass Gap (`‖T_1|_{Ω⊥}‖ ≤ e⁻¹`) for Coupled 4D Pure `SU(N)` Yang–Mills (`∀ N ≥ 2`).** -/
theorem coupled_4d_suN_local_obs_os_gap_master {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₀ : ℝ) (hW : SUND4Gap.InGapWindow β₀),
      InVarPosWindow N β₀ ∧ InBulkWindow β₀ ∧
      (∀ (F₁ F₂ : LocalLinkObs N) (E₁ E₂ : Finset LinkZ4), F₁.SupportedOn E₁ → F₂.SupportedOn E₂ →
        ‖localLinkConnInfSUN N β₀ F₁ F₂‖ ≤
          4 * F₁.bound * F₂.bound * SUND4Gap.multiPlaqGapPrefactor E₁.card E₂.card *
            Real.exp (-(linkSetDistZ4 E₁ E₂ : ℝ))) ∧
      (∀ γ : ClosedLoopZ4, IsGaugeInvariantObs (wilsonLoopObs N γ) ∧ ∀ U, ‖(wilsonLoopObs N γ).1 U‖ ≤ 1) ∧
      (∀ (γ : ClosedLoopZ4) (hγ : IsPosTimeLoopZ4 γ),
        localObsEmbed N β₀ hW (posWilsonLoopObs N γ hγ) ∈ GaugeInvOSHilbert N β₀ hW) ∧
      (∀ F G : PosLocalLinkObs N, ⟪localObsEmbed N β₀ hW F, localObsEmbed N β₀ hW G⟫_ℂ = localObsOSInner N β₀ F G) ∧
      DenseRange (localObsEmbed N β₀ hW) ∧
      (‖localObsVacuum N β₀ hW‖ = 1 ∧ localObsVacuum N β₀ hW ∈ GaugeInvOSHilbert N β₀ hW ∧
        (∀ F : PosLocalLinkObs N, ⟪localObsVacuum N β₀ hW, localObsEmbed N β₀ hW F⟫_ℂ = localLinkExpectInfSUN N β₀ F.toObs) ∧
        (∀ k, localObsTransferOp N hW k (localObsVacuum N β₀ hW) = localObsVacuum N β₀ hW) ∧
        (∀ a, localObsSpatialShift N hW a (localObsVacuum N β₀ hW) = localObsVacuum N β₀ hW)) ∧
      (∀ v : LocalObsOSHilbert N β₀ hW,
        (localObsTransferOp N hW 1 v = v ↔ ∃ c : ℂ, v = c • localObsVacuum N β₀ hW) ∧
        ((∀ a, localObsSpatialShift N hW a v = v) ↔ ∃ c : ℂ, v = c • localObsVacuum N β₀ hW)) ∧
      ((localObsTransferOp N hW 0 = 1 ∧
          (∀ k₁ k₂, localObsTransferOp N hW (k₁ + k₂) = (localObsTransferOp N hW k₁).comp (localObsTransferOp N hW k₂)) ∧
          (∀ k, localObsTransferOp N hW k = (localObsTransferOp N hW 1) ^ k) ∧
          (∀ k, IsSelfAdjoint (localObsTransferOp N hW k) ∧ ‖localObsTransferOp N hW k‖ = 1 ∧
            ∀ u, 0 ≤ (⟪u, localObsTransferOp N hW (2 * k) u⟫_ℂ).re) ∧
          (∀ a k u, localObsSpatialShift N hW a (localObsTransferOp N hW k u) =
            localObsTransferOp N hW k (localObsSpatialShift N hW a u)) ∧
          (∀ k v, v ∈ GaugeInvOSHilbert N β₀ hW → localObsTransferOp N hW k v ∈ GaugeInvOSHilbert N β₀ hW) ∧
          (∀ a v, v ∈ GaugeInvOSHilbert N β₀ hW → localObsSpatialShift N hW a v ∈ GaugeInvOSHilbert N β₀ hW)) ∧
        (∀ v : LocalObsOSHilbert N β₀ hW, ⟪localObsVacuum N β₀ hW, v⟫_ℂ = 0 →
          ∀ k, ‖localObsTransferOp N hW k v‖ ≤ Real.exp (-(k : ℝ)) * ‖v‖) ∧
        (∀ (v : LocalObsOSHilbert N β₀ hW) (μ : ℂ), v ≠ 0 → localObsTransferOp N hW 1 v = μ • v →
          (μ = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ v = c • localObsVacuum N β₀ hW) ∨
          (⟪localObsVacuum N β₀ hW, v⟫_ℂ = 0 ∧ μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1) ∧
            (μ ≠ 0 → 1 ≤ -Real.log |μ.re|)))) ∧
      (∀ u v : LocalObsOSHilbert N β₀ hW,
        (∀ k, ‖⟪u, localObsTransferOp N hW k v⟫_ℂ - ⟪u, localObsVacuum N β₀ hW⟫_ℂ * ⟪localObsVacuum N β₀ hW, v⟫_ℂ‖ ≤
          Real.exp (-(k : ℝ)) * ‖u‖ * ‖v‖) ∧
        Tendsto (fun a : Fin 3 → ℤ => ⟪u, localObsSpatialShift N hW a v⟫_ℂ) (cocompact (Fin 3 → ℤ))
          (nhds (⟪u, localObsVacuum N β₀ hW⟫_ℂ * ⟪localObsVacuum N β₀ hW, v⟫_ℂ))) ∧
      (∃ v : LocalObsOSHilbert N β₀ hW, v ∈ GaugeInvOSHilbert N β₀ hW ∧
        ⟪localObsVacuum N β₀ hW, v⟫_ℂ = 0 ∧ v ≠ 0 ∧ 1 / (4 * (N : ℝ) ^ 2) ≤ ‖v‖ ^ 2) := by
  obtain ⟨β₀, hV, hW, hB⟩ := varPosWindow_nonempty hN
  exact ⟨β₀, hW, hV, hB,
    fun _ _ _ _ h1 h2 => localLinkConnInfSUN_exp_decay N hW h1 h2,
    fun γ => ⟨wilsonLoopObs_gauge_invariant N γ, norm_wilsonLoopObs_le_one N γ⟩,
    wilsonLoop_mem_gaugeInvOSHilbert N hW,
    localObsEmbed_inner N hW, denseRange_localObsEmbed N hW,
    ⟨localObsVacuum_norm N hW, localObsVacuum_mem_gaugeInv N hW, inner_localObsVacuum_embed N hW,
      localObsTransferOp_vacuum N hW, localObsSpatialShift_vacuum N hW⟩,
    fun v => ⟨localObsTransferOp_fixed_iff_vacuum N hW v, localObsSpatialShift_fixed_iff_vacuum N hW v⟩,
    ⟨⟨localObsTransferOp_zero N hW, localObsTransferOp_add N hW, localObsTransferOp_eq_pow N hW,
        fun k => ⟨localObsTransferOp_isSelfAdjoint N hW k, localObsTransferOp_norm_eq_one N hW k,
          fun u => (localObsTransferOp_even_pos N hW k u).1⟩,
        localObsSpatialShift_comm_transferOp N hW,
        fun k _ hv => localObsTransferOp_mem_gaugeInv N hW k hv,
        fun a _ hv => localObsSpatialShift_mem_gaugeInv N hW a hv⟩,
      fun _ hO => localObsTransferOp_gap_on_orth_vacuum N hW hO,
      fun _ _ hv hEig => localObsTransferOp_eigenvalue_gap N hW hv hEig⟩,
    fun u v => ⟨localObsTransferOp_temporal_cluster N hW u v, localObsSpatialShift_tendsto_cluster N hW u v⟩,
    localObsOSHilbert_nontrivial_orth_vacuum hN hV⟩

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
