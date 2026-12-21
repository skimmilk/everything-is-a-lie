/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4OSBulkTransfer
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Spatial Weak Mixing & Vacuum + Single-Plaquette OS Sector `VacPlaqOSHilbert`

Establishes infinite-volume spatial weak mixing on the connected single-plaquette OS sector
`BulkOSHilbert` and constructs the vacuum + single-plaquette infinite-volume Osterwalder–Schrader
(OS) Hilbert space `VacPlaqOSHilbert` for coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory for
all `N ≥ 2` (including pure `SU(3)` Yang–Mills, the QCD gauge group):

1. **Spatial Weak Mixing on `BulkOSHilbert`:** Proves exponential spatial decay on dense local
   single-plaquette observables `osEmbedInf`, extends by density and unitarity to exact
   infinite-volume spatial weak mixing `⟪u, U_a v⟫ → 0` as `‖a‖_∞ → ∞` (`cocompact`), and deduces
   that `BulkOSHilbert` contains no nonzero spatially translation-invariant vector.
2. **Vacuum + Single-Plaquette OS Sector `VacPlaqOSHilbert`:** Defines the unconnected infinite-volume
   OS sesquilinear pairing `fullOSInnerInf` on `FullPosTimeObsZ4 := ℂ × PosTimePlaqObsZ4` (constants
   plus finite linear combinations of positive-time single plaquettes), proves the exact algebraic
   decomposition `fullOSInnerInf = vacCoeff† · vacCoeff + osInnerInf`, deduces unconnected OS
   reflection positivity, constructs `VacPlaqOSHilbert := WithLp 2 (ℂ × BulkOSHilbert)` with isometric
   dense embedding `fullOSEmbed`, canonical unit vacuum `osVacuum`, and strict non-triviality
   orthogonal to `osVacuum` (`1 / (4 N²) ≤ ‖v‖²`).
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

/-! ### 1. Spatial Weak Mixing & Absence of Invariant Vectors on `BulkOSHilbert` -/

/-- 3D spatial `ℓ∞` norm `‖a‖_∞ = max (|a 0|) (max (|a 1|) (|a 2|))`. -/
def spatialNorm (a : Fin 3 → ℤ) : ℕ := max (a 0).natAbs (max (a 1).natAbs (a 2).natAbs)

lemma natAbs_le_spatialNorm (a : Fin 3 → ℤ) (i : Fin 3) : (a i).natAbs ≤ spatialNorm a := by
  unfold spatialNorm
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

lemma spatialNorm_le_iff (a : Fin 3 → ℤ) (m : ℕ) :
    spatialNorm a ≤ m ↔ ∀ i : Fin 3, (a i).natAbs ≤ m := by
  refine ⟨fun h i => (natAbs_le_spatialNorm a i).trans h, fun h => ?_⟩
  unfold spatialNorm
  exact max_le (h 0) (max_le (h 1) (h 2))

lemma spatialNorm_const (r : ℕ) : spatialNorm (fun _ => (r : ℤ)) = r := by
  simp [spatialNorm]

lemma spatialNorm_le_add_plaqDistZ4 (a : Fin 3 → ℤ) (p q : PosTimePlaqZ4) :
    (spatialNorm a : ℝ) ≤
      (plaqDistZ4 (timeReflectPlaq p.1) q.1 : ℝ) +
      (plaqDistZ4 (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 : ℝ) := by
  have hCoord : ∀ i : Fin 3, ((a i).natAbs : ℝ) ≤
      (plaqDistZ4 (timeReflectPlaq p.1) q.1 : ℝ) +
      (plaqDistZ4 (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 : ℝ) := fun i => by
    let μ : Fin 4 := ⟨i.1, by omega⟩
    have h1 : ((timeReflectPlaq p.1).2 μ - q.1.2 μ).natAbs ≤ plaqDistZ4 (timeReflectPlaq p.1) q.1 :=
      Finset.le_sup (f := fun ρ : Fin 4 => ((timeReflectPlaq p.1).2 ρ - q.1.2 ρ).natAbs) (Finset.mem_univ μ)
    have h2 : ((timeReflectPlaq p.1).2 μ - (spatialShiftPlaq a q).1.2 μ).natAbs ≤
        plaqDistZ4 (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 :=
      Finset.le_sup (f := fun ρ : Fin 4 => ((timeReflectPlaq p.1).2 ρ - (spatialShiftPlaq a q).1.2 ρ).natAbs)
        (Finset.mem_univ μ)
    have hSh : (spatialShiftPlaq a q).1.2 μ = q.1.2 μ + a i := by
      change q.1.2 μ + spatialShiftVec a μ = q.1.2 μ + a i
      simp [spatialShiftVec, μ]
    have hTri : (a i).natAbs ≤
        ((timeReflectPlaq p.1).2 μ - q.1.2 μ).natAbs +
        ((timeReflectPlaq p.1).2 μ - (spatialShiftPlaq a q).1.2 μ).natAbs := by
      rw [hSh]; omega
    exact_mod_cast hTri.trans (Nat.add_le_add h1 h2)
  unfold spatialNorm
  push_cast [Nat.cast_max]
  exact max_le (hCoord 0) (max_le (hCoord 1) (hCoord 2))

/-- **Exponential Spatial Decay on Local OS States:** for any `f, g : PosTimePlaqObsZ4`,
`‖⟪osEmbedInf f, bulkSpatialShift a (osEmbedInf g)⟫_ℂ‖` decays exponentially in `spatialNorm a`. -/
theorem bulkSpatialShift_osEmbedInf_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (f g : PosTimePlaqObsZ4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : Fin 3 → ℤ,
      ‖⟪osEmbedInf N β hW f, bulkSpatialShift N hW a (osEmbedInf N β hW g)⟫_ℂ‖ ≤
        K * Real.exp (-(spatialNorm a : ℝ)) := by
  let K : ℝ := ∑ p ∈ f.support, ∑ q ∈ g.support,
    ‖f p‖ * ‖g q‖ * SUND4Gap.suNGapPrefactor β * Real.exp (plaqDistZ4 (timeReflectPlaq p.1) q.1 : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (SUND4Gap.suNGapPrefactor_pos β).le)
      (Real.exp_pos _).le
  refine ⟨K, hK, fun a => ?_⟩
  rw [bulkSpatialShift_osEmbedInf, osEmbedInf_inner]
  have hSum : osInnerInf N β f (spatialShiftObs a g) =
      ∑ p ∈ f.support, ∑ q ∈ g.support,
        starRingEnd ℂ (f p) * g q *
          (connPlaqCorrInfSUN N (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 β : ℂ) := by
    unfold osInnerInf
    change f.sum (fun p c => (Finsupp.mapDomain (spatialShiftPlaq a) g).sum _) = _
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]), Finsupp.sum]
  rw [hSum]
  have hTri : ‖∑ p ∈ f.support, ∑ q ∈ g.support,
      starRingEnd ℂ (f p) * g q *
        (connPlaqCorrInfSUN N (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 β : ℂ)‖ ≤
      ∑ p ∈ f.support, ∑ q ∈ g.support,
        ‖f p‖ * ‖g q‖ * |connPlaqCorrInfSUN N (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 β| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have hDecay : ∀ p q : PosTimePlaqZ4,
      |connPlaqCorrInfSUN N (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 β| ≤
        SUND4Gap.suNGapPrefactor β * Real.exp (plaqDistZ4 (timeReflectPlaq p.1) q.1 : ℝ) *
          Real.exp (-(spatialNorm a : ℝ)) := fun p q => by
    have h1 := connPlaqCorrInfSUN_exp_decay N hW (timeReflectPlaq p.1) (spatialShiftPlaq a q).1
    have hM : SUND4Gap.suNMassGapLowerBound β = 1 := rfl
    rw [hM, neg_one_mul] at h1
    have hExp : Real.exp (-(plaqDistZ4 (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 : ℝ)) ≤
        Real.exp (plaqDistZ4 (timeReflectPlaq p.1) q.1 : ℝ) * Real.exp (-(spatialNorm a : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [spatialNorm_le_add_plaqDistZ4 a p q])
    calc |connPlaqCorrInfSUN N (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 β|
        ≤ SUND4Gap.suNGapPrefactor β *
            Real.exp (-(plaqDistZ4 (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 : ℝ)) := h1
      _ ≤ SUND4Gap.suNGapPrefactor β *
            (Real.exp (plaqDistZ4 (timeReflectPlaq p.1) q.1 : ℝ) * Real.exp (-(spatialNorm a : ℝ))) :=
          mul_le_mul_of_nonneg_left hExp (SUND4Gap.suNGapPrefactor_pos β).le
      _ = _ := by ring
  refine hTri.trans ?_
  calc ∑ p ∈ f.support, ∑ q ∈ g.support,
        ‖f p‖ * ‖g q‖ * |connPlaqCorrInfSUN N (timeReflectPlaq p.1) (spatialShiftPlaq a q).1 β|
      ≤ ∑ p ∈ f.support, ∑ q ∈ g.support,
          ‖f p‖ * ‖g q‖ * (SUND4Gap.suNGapPrefactor β *
            Real.exp (plaqDistZ4 (timeReflectPlaq p.1) q.1 : ℝ) * Real.exp (-(spatialNorm a : ℝ))) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (hDecay p q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = K * Real.exp (-(spatialNorm a : ℝ)) := by
        dsimp only [K]; simp_rw [← mul_assoc, ← Finset.sum_mul]

/-- **Density of Local Observables in `BulkOSHilbert`:** `osEmbedInf` has dense range. -/
theorem denseRange_osEmbedInf (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    DenseRange (osEmbedInf N β hW) := by
  have hEq : Set.range (osEmbedInf N β hW) = Set.range ((↑) : BulkOSPreHilbert N β hW → BulkOSHilbert N β hW) := by
    ext u; constructor
    · rintro ⟨f, rfl⟩; exact ⟨osPreEmbedInf N β hW f, rfl⟩
    · rintro ⟨x, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
      exact ⟨f, rfl⟩
  rw [DenseRange, hEq]
  exact UniformSpace.Completion.denseRange_coe

/-- **Exact Infinite-Volume Spatial Weak Mixing on `BulkOSHilbert`:** for EVERY `u, v : BulkOSHilbert`
and EVERY `ε > 0`, `‖⟪u, bulkSpatialShift a v⟫_ℂ‖ < ε` for all sufficiently large `spatialNorm a`. -/
theorem bulkSpatialShift_weak_mixing (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u v : BulkOSHilbert N β hW) :
    ∀ ε : ℝ, 0 < ε → ∃ rad : ℕ, ∀ a : Fin 3 → ℤ, rad ≤ spatialNorm a →
      ‖⟪u, bulkSpatialShift N hW a v⟫_ℂ‖ < ε := by
  intro ε hε
  have hDense := Metric.denseRange_iff.mp (denseRange_osEmbedInf N hW)
  have hδ1 : 0 < ε / (3 * (‖v‖ + 1)) := by positivity
  obtain ⟨f, hf⟩ := hDense u (ε / (3 * (‖v‖ + 1))) hδ1
  let u0 := osEmbedInf N β hW f
  have hu0 : ‖u - u0‖ < ε / (3 * (‖v‖ + 1)) := by rwa [dist_eq_norm] at hf
  have hδ2 : 0 < ε / (3 * (‖u0‖ + 1)) := by positivity
  obtain ⟨g, hg⟩ := hDense v (ε / (3 * (‖u0‖ + 1))) hδ2
  let v0 := osEmbedInf N β hW g
  have hv0 : ‖v - v0‖ < ε / (3 * (‖u0‖ + 1)) := by rwa [dist_eq_norm] at hg
  obtain ⟨K, hK, hExp⟩ := bulkSpatialShift_osEmbedInf_exp_decay N hW f g
  obtain ⟨rad, hrad⟩ := exists_nat_gt (Real.log (3 * (K + 1) / ε))
  refine ⟨rad, fun a ha => ?_⟩
  have hSplit : ⟪u, bulkSpatialShift N hW a v⟫_ℂ =
      ⟪u - u0, bulkSpatialShift N hW a v⟫_ℂ +
      ⟪u0, bulkSpatialShift N hW a (v - v0)⟫_ℂ +
      ⟪u0, bulkSpatialShift N hW a v0⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have hB1 : ‖⟪u - u0, bulkSpatialShift N hW a v⟫_ℂ‖ < ε / 3 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (u - u0) (bulkSpatialShift N hW a v)
    rw [(bulkSpatialShift N hW a).norm_map] at hcs
    have hmul : ‖u - u0‖ * ‖v‖ < (ε / (3 * (‖v‖ + 1))) * (‖v‖ + 1) := by
      calc ‖u - u0‖ * ‖v‖ ≤ ‖u - u0‖ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ < (ε / (3 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hu0 (by positivity)
    have hEq : (ε / (3 * (‖v‖ + 1))) * (‖v‖ + 1) = ε / 3 := by
      have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
      field_simp [hv1]
    linarith
  have hB2 : ‖⟪u0, bulkSpatialShift N hW a (v - v0)⟫_ℂ‖ < ε / 3 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u0 (bulkSpatialShift N hW a (v - v0))
    rw [(bulkSpatialShift N hW a).norm_map] at hcs
    have hmul : ‖u0‖ * ‖v - v0‖ < (‖u0‖ + 1) * (ε / (3 * (‖u0‖ + 1))) := by
      calc ‖u0‖ * ‖v - v0‖ ≤ (‖u0‖ + 1) * ‖v - v0‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖u0‖ + 1) * (ε / (3 * (‖u0‖ + 1))) := mul_lt_mul_of_pos_left hv0 (by positivity)
    have hEq : (‖u0‖ + 1) * (ε / (3 * (‖u0‖ + 1))) = ε / 3 := by
      have hu1 : ‖u0‖ + 1 ≠ 0 := by positivity
      field_simp [hu1]
    linarith
  have hB3 : ‖⟪u0, bulkSpatialShift N hW a v0⟫_ℂ‖ < ε / 3 := by
    have hLog : Real.log (3 * (K + 1) / ε) < (spatialNorm a : ℝ) :=
      hrad.trans_le (by exact_mod_cast ha)
    have hExpLt : 3 * (K + 1) / ε < Real.exp (spatialNorm a : ℝ) := by
      rw [← Real.exp_log (by positivity : 0 < 3 * (K + 1) / ε)]
      exact Real.exp_lt_exp.mpr hLog
    have hInv : (K + 1) * Real.exp (-(spatialNorm a : ℝ)) < ε / 3 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have hMul := (div_lt_iff₀ hε).mp hExpLt
      linarith
    have hLe : K * Real.exp (-(spatialNorm a : ℝ)) < (K + 1) * Real.exp (-(spatialNorm a : ℝ)) :=
      mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
    exact (hExp a).trans_lt (hLe.trans hInv)
  calc ‖⟪u, bulkSpatialShift N hW a v⟫_ℂ‖
      = ‖(⟪u - u0, bulkSpatialShift N hW a v⟫_ℂ + ⟪u0, bulkSpatialShift N hW a (v - v0)⟫_ℂ) +
          ⟪u0, bulkSpatialShift N hW a v0⟫_ℂ‖ := by rw [hSplit]
    _ ≤ ‖⟪u - u0, bulkSpatialShift N hW a v⟫_ℂ‖ + ‖⟪u0, bulkSpatialShift N hW a (v - v0)⟫_ℂ‖ +
          ‖⟪u0, bulkSpatialShift N hW a v0⟫_ℂ‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

lemma eventually_spatialNorm_ge_cocompact (rad : ℕ) :
    ∀ᶠ a : Fin 3 → ℤ in cocompact (Fin 3 → ℤ), rad ≤ spatialNorm a := by
  rw [cocompact_eq_cofinite, Filter.eventually_cofinite]
  have hSub : {a : Fin 3 → ℤ | ¬ rad ≤ spatialNorm a} ⊆
      Set.univ.pi fun _ : Fin 3 => Set.Icc (-(rad : ℤ)) (rad : ℤ) := fun a ha i _ => by
    have hlt : (a i).natAbs < rad := (natAbs_le_spatialNorm a i).trans_lt (Nat.lt_of_not_ge ha)
    exact ⟨by omega, by omega⟩
  exact (Set.Finite.pi fun _ => Set.finite_Icc (-(rad : ℤ)) (rad : ℤ)).subset hSub

/-- **Filter Formulation of Spatial Weak Mixing on `BulkOSHilbert`:**
`⟪u, bulkSpatialShift a v⟫_ℂ → 0` along `cocompact (Fin 3 → ℤ)`. -/
theorem bulkSpatialShift_tendsto_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (u v : BulkOSHilbert N β hW) :
    Tendsto (fun a : Fin 3 → ℤ => ⟪u, bulkSpatialShift N hW a v⟫_ℂ) (cocompact (Fin 3 → ℤ)) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨rad, hrad⟩ := bulkSpatialShift_weak_mixing N hW u v ε hε
  exact (eventually_spatialNorm_ge_cocompact rad).mono fun a ha => by
    simpa [dist_eq_norm] using hrad a ha

/-- **Absence of Nonzero Spatially Translation-Invariant Vectors in `BulkOSHilbert`:**
any `v : BulkOSHilbert` fixed by all 3D spatial translations is `0`. -/
theorem bulkSpatialShift_fixed_eq_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : BulkOSHilbert N β hW} (hInv : ∀ a : Fin 3 → ℤ, bulkSpatialShift N hW a v = v) :
    v = 0 := by
  by_contra hv
  have hε : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  obtain ⟨rad, hrad⟩ := bulkSpatialShift_weak_mixing N hW v v (‖v‖ ^ 2) hε
  let a : Fin 3 → ℤ := fun _ => (rad : ℤ)
  have h1 := hrad a (by rw [spatialNorm_const])
  rw [hInv a, inner_self_eq_norm_sq_to_K] at h1
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)] at h1
  exact lt_irrefl _ h1

/-! ### 2. Vacuum + Single-Plaquette OS Sector `VacPlaqOSHilbert` & Unconnected Reconstruction -/

/-- Vacuum-included positive-time observable space `ℂ × PosTimePlaqObsZ4`, representing
`c · 1 + ∑_p f(p) O_p`. -/
abbrev FullPosTimeObsZ4 : Type := ℂ × PosTimePlaqObsZ4

/-- Exact infinite-volume vacuum expectation `⟨c · 1 + ∑_p f(p) O_p⟩_∞ = c + ∑_p f(p) ⟨O_p⟩_∞`. -/
def vacCoeff (N : ℕ) (β : ℝ) (x : FullPosTimeObsZ4) : ℂ :=
  x.1 + x.2.sum fun _ a => a * (plaqExpectInfSUN N β : ℂ)

lemma vacCoeff_add (N : ℕ) (β : ℝ) (x y : FullPosTimeObsZ4) :
    vacCoeff N β (x + y) = vacCoeff N β x + vacCoeff N β y := by
  unfold vacCoeff
  change (x.1 + y.1) + (x.2 + y.2).sum (fun _ a => a * (plaqExpectInfSUN N β : ℂ)) = _
  rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)]
  ring

lemma vacCoeff_smul (N : ℕ) (β : ℝ) (c : ℂ) (x : FullPosTimeObsZ4) :
    vacCoeff N β (c • x) = c * vacCoeff N β x := by
  unfold vacCoeff
  change c * x.1 + (c • x.2).sum (fun _ a => a * (plaqExpectInfSUN N β : ℂ)) = _
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  simp only [Finsupp.sum, Finset.mul_sum, mul_add]
  congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Unconnected infinite-volume OS sesquilinear pairing on `FullPosTimeObsZ4`
(conjugate-linear in the first argument, linear in the second). -/
def fullOSInnerInf (N : ℕ) (β : ℝ) (x y : FullPosTimeObsZ4) : ℂ :=
  starRingEnd ℂ x.1 * y.1 +
  starRingEnd ℂ x.1 * (y.2.sum fun _ b => b * (plaqExpectInfSUN N β : ℂ)) +
  (x.2.sum fun _ a => starRingEnd ℂ a * (plaqExpectInfSUN N β : ℂ)) * y.1 +
  x.2.sum fun p a => y.2.sum fun q b =>
    starRingEnd ℂ a * b * (twoPlaqExpectInfSUN N (timeReflectPlaq p.1) q.1 β : ℂ)

/-- **Exact Algebraic Decomposition Identity:** the unconnected infinite-volume OS pairing splits
identically into the rank-1 vacuum channel `conj (vacCoeff x) * vacCoeff y` plus the connected
OS pairing `osInnerInf x.2 y.2`. -/
theorem fullOSInnerInf_eq_vacuum_add_conn (N : ℕ) (β : ℝ) (x y : FullPosTimeObsZ4) :
    fullOSInnerInf N β x y =
      starRingEnd ℂ (vacCoeff N β x) * vacCoeff N β y + osInnerInf N β x.2 y.2 := by
  let m : ℂ := (plaqExpectInfSUN N β : ℂ)
  have hConjSum : starRingEnd ℂ (x.2.sum fun _ a => a * m) =
      x.2.sum fun _ a => starRingEnd ℂ a * m := by
    simp only [Finsupp.sum, map_sum, map_mul, m, Complex.conj_ofReal]
  have hProdSum : (x.2.sum fun _ a => starRingEnd ℂ a * m) * (y.2.sum fun _ b => b * m) =
      x.2.sum fun _ a => y.2.sum fun _ b => starRingEnd ℂ a * b * (m * m) := by
    simp only [Finsupp.sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hSplit : x.2.sum (fun p a => y.2.sum fun q b =>
        starRingEnd ℂ a * b * (twoPlaqExpectInfSUN N (timeReflectPlaq p.1) q.1 β : ℂ)) =
      (x.2.sum fun _ a => y.2.sum fun _ b => starRingEnd ℂ a * b * (m * m)) +
      osInnerInf N β x.2 y.2 := by
    unfold osInnerInf connPlaqCorrInfSUN
    simp only [Finsupp.sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, m]; ring
  unfold fullOSInnerInf vacCoeff
  rw [map_add, hConjSum, add_mul, mul_add, mul_add, hProdSum, hSplit]
  ring

/-- **Unconnected Infinite-Volume OS Reflection Positivity:**
`0 ≤ (fullOSInnerInf N β x x).re` for all `x : FullPosTimeObsZ4` and `β ∈ InGapWindow`. -/
theorem fullOSInnerInf_self_re_nonneg (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (x : FullPosTimeObsZ4) : 0 ≤ (fullOSInnerInf N β x x).re := by
  rw [fullOSInnerInf_eq_vacuum_add_conn, Complex.add_re]
  have hVac : 0 ≤ (starRingEnd ℂ (vacCoeff N β x) * vacCoeff N β x).re := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (vacCoeff N β x).re, sq_nonneg (vacCoeff N β x).im]
  exact add_nonneg hVac (osInnerInf_self_re_nonneg N hW x.2)

/-- **Vacuum + Single-Plaquette Infinite-Volume OS Hilbert Space (`VacPlaqOSHilbert`):**
complete complex Hilbert space `ℂ ⊕_2 BulkOSHilbert N β hW` generated by constants and
positive-time single-plaquette observables. -/
abbrev VacPlaqOSHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : Type :=
  WithLp 2 (ℂ × BulkOSHilbert N β hW)

/-- Canonical linear OS reconstruction map from `FullPosTimeObsZ4` to `VacPlaqOSHilbert`. -/
def fullOSEmbed (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    FullPosTimeObsZ4 →ₗ[ℂ] VacPlaqOSHilbert N β hW where
  toFun x := WithLp.toLp 2 (vacCoeff N β x, osEmbedInf N β hW x.2)
  map_add' x y := by
    apply WithLp.ofLp_injective
    exact Prod.ext (vacCoeff_add N β x y) (map_add (osEmbedInf N β hW) x.2 y.2)
  map_smul' c x := by
    apply WithLp.ofLp_injective
    exact Prod.ext (vacCoeff_smul N β c x) (map_smul (osEmbedInf N β hW) c x.2)

/-- **Exact Unconnected OS Reconstruction Isometry:**
`⟪fullOSEmbed x, fullOSEmbed y⟫_ℂ = fullOSInnerInf N β x y` for all `x, y : FullPosTimeObsZ4`. -/
@[simp] theorem fullOSEmbed_inner (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (x y : FullPosTimeObsZ4) :
    ⟪fullOSEmbed N β hW x, fullOSEmbed N β hW y⟫_ℂ = fullOSInnerInf N β x y := by
  rw [fullOSInnerInf_eq_vacuum_add_conn, fullOSEmbed, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, osEmbedInf_inner,
    RCLike.inner_apply, mul_comm]

/-- **Density of `fullOSEmbed` in `VacPlaqOSHilbert`:** `VacPlaqOSHilbert` is canonically the exact
Hilbert-space completion of the vacuum + single-plaquette OS sector with its unconnected Schwinger
2-point functions. -/
theorem denseRange_fullOSEmbed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    DenseRange (fullOSEmbed N β hW) := by
  rw [Metric.denseRange_iff]
  intro w ε hε
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.mp (denseRange_osEmbedInf N hW) (WithLp.ofLp w).2 ε hε
  let c0 : ℂ := (WithLp.ofLp w).1 - f.sum fun _ a => a * (plaqExpectInfSUN N β : ℂ)
  refine ⟨(c0, f), ?_⟩
  rw [dist_eq_norm]
  have hDiff : WithLp.ofLp (w - fullOSEmbed N β hW (c0, f)) =
      (0, (WithLp.ofLp w).2 - osEmbedInf N β hW f) := by
    refine Prod.ext ?_ rfl
    change (WithLp.ofLp w).1 - vacCoeff N β (c0, f) = 0
    simp [vacCoeff, c0]
  have hNormEq : ‖w - fullOSEmbed N β hW (c0, f)‖ = ‖(WithLp.ofLp w).2 - osEmbedInf N β hW f‖ := by
    have hSq : ‖w - fullOSEmbed N β hW (c0, f)‖ ^ 2 = ‖(WithLp.ofLp w).2 - osEmbedInf N β hW f‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp (w - fullOSEmbed N β hW (c0, f))).1‖ ^ 2 +
          ‖(WithLp.ofLp (w - fullOSEmbed N β hW (c0, f))).2‖ ^ 2 = _
      rw [hDiff]; simp
    nlinarith [norm_nonneg (w - fullOSEmbed N β hW (c0, f)),
      norm_nonneg ((WithLp.ofLp w).2 - osEmbedInf N β hW f)]
  rw [hNormEq]
  rwa [dist_eq_norm] at hf

/-- **Canonical Infinite-Volume Vacuum Vector `Ω`:** `osVacuum = fullOSEmbed (1, 0) = (1, 0)`. -/
def osVacuum (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : VacPlaqOSHilbert N β hW :=
  fullOSEmbed N β hW (1, 0)

lemma osVacuum_eq_toLp (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    osVacuum N β hW = WithLp.toLp 2 ((1 : ℂ), (0 : BulkOSHilbert N β hW)) := by
  apply WithLp.ofLp_injective
  exact Prod.ext (by simp [osVacuum, fullOSEmbed, vacCoeff]) (by simp [osVacuum, fullOSEmbed])

@[simp] lemma osVacuum_norm (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    ‖osVacuum N β hW‖ = 1 := by
  have hSq : ‖osVacuum N β hW‖ ^ 2 = 1 := by
    rw [osVacuum_eq_toLp, WithLp.prod_norm_sq_eq_of_L2]; simp
  nlinarith [norm_nonneg (osVacuum N β hW)]

lemma osVacuum_ne_zero (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    osVacuum N β hW ≠ 0 := by
  intro h; have h1 := osVacuum_norm N β hW; rw [h, norm_zero] at h1; norm_num at h1

@[simp] lemma inner_osVacuum_left (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (v : VacPlaqOSHilbert N β hW) :
    ⟪osVacuum N β hW, v⟫_ℂ = (WithLp.ofLp v).1 := by
  rw [osVacuum_eq_toLp, WithLp.prod_inner_apply, WithLp.ofLp_toLp]; simp

@[simp] lemma inner_osVacuum_right (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (v : VacPlaqOSHilbert N β hW) :
    ⟪v, osVacuum N β hW⟫_ℂ = starRingEnd ℂ (WithLp.ofLp v).1 := by
  rw [osVacuum_eq_toLp, WithLp.prod_inner_apply, WithLp.ofLp_toLp]; simp

@[simp] theorem inner_osVacuum_fullOSEmbed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (x : FullPosTimeObsZ4) :
    ⟪osVacuum N β hW, fullOSEmbed N β hW x⟫_ℂ = vacCoeff N β x := by
  rw [inner_osVacuum_left]; rfl

theorem inner_osVacuum_single_plaq (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (p : PosTimePlaqZ4) :
    ⟪osVacuum N β hW, fullOSEmbed N β hW (0, Finsupp.single p 1)⟫_ℂ = (plaqExpectInfSUN N β : ℂ) := by
  rw [inner_osVacuum_fullOSEmbed]; simp [vacCoeff, Finsupp.sum_single_index]

/-- **Strict Dimension `≥ 2` (Non-Triviality Orthogonal to `Ω`):** for all `N ≥ 2` and
`β ∈ InVarPosWindow N β`, there exists `v ⊥ osVacuum` in `VacPlaqOSHilbert` with
`1 / (4 N²) ≤ ‖v‖²`. -/
theorem fullOSHilbert_nontrivial_orth_vacuum {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hV : InVarPosWindow N β) :
    ∃ v : VacPlaqOSHilbert N β (inGapWindow_of_varPosWindow hN hV),
      ⟪osVacuum N β (inGapWindow_of_varPosWindow hN hV), v⟫_ℂ = 0 ∧
      v ≠ 0 ∧ 1 / (4 * (N : ℝ) ^ 2) ≤ ‖v‖ ^ 2 := by
  let hW := inGapWindow_of_varPosWindow hN hV
  obtain ⟨u, hu, hLo⟩ := bulkOSHilbert_nontrivial hN hV
  let v : VacPlaqOSHilbert N β hW := WithLp.toLp 2 ((0 : ℂ), u)
  have hOrth : ⟪osVacuum N β hW, v⟫_ℂ = 0 := by rw [inner_osVacuum_left]
  have hNormSq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [v]
  have hvNe : v ≠ 0 := fun h0 => hu (by
    have h := congrArg (fun z => (WithLp.ofLp z).2) h0
    simpa [v] using h)
  exact ⟨v, hOrth, hvNe, hNormSq.symm ▸ hLo⟩

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
