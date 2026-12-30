/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNOrder
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaTorusEmbed
import Mathlib.Data.Finsupp.Encodable

/-!
# Sequential-Compactness Extraction of `N` Distinct States on the Algebra of Polyakov Loops

Without assuming correlation-inequality monotonicity (which is unknown for continuous `SU(N)`),
this file constructs `N` pairwise distinct, `ℤ³`-translation-invariant limiting states on the
countable algebra of finite-support Polyakov-loop monomials `PolyakovMonomial := SpatialSite →₀ (ℕ × ℕ)`
in the anisotropic high-temperature regime `β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs` (retaining all
spatial plaquettes):

1. `sunSectorStateFinite Nτ M N βt βs k`: volume-averaged sector-conditioned periodic expectation on
   `S¹_{N_τ} × (ZMod (2 * M))³`. Already at every finite volume `M ≥ 2 * N + 2`, it is normalized,
   bounded in norm by `1`, exact `ℤ³`-translation invariant, exact `ℤ_N`-center covariant on
   single-site Polyakov loops, and aligned with `ω^k` (`Re(conj(ω^k) · ω_{k,M}(P(x))) ≥ 1/2`).
2. `exists_N_distinct_translation_invariant_states`: by sequential compactness on the countable
   product `ZMod N × PolyakovMonomial → Metric.closedBall (0 : ℂ) 1`, extracts a strictly increasing
   subsequence `M_n = φ n + (2 * N + 2) → ∞` along which `sunSectorStateFinite` converges pointwise
   to `N` pairwise distinct, normalized, bounded, `ℤ³`-translation-invariant states `ω_k`
   (`k : ZMod N`) on the algebra of Polyakov loops satisfying `Re(conj(ω^k) · ω_k(P(x))) ≥ 1 / 2`
   for all `x ∈ ℤ³`. Realization of these functionals by a full-link infinite-volume probability
   measure and the infinite-volume Gibbs/DLR condition are not proved here.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory Filter
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Countable Algebra of Polyakov-Loop Monomials -/

/-- Countable type of finite-support Polyakov-loop monomials `∏_x P(x)^{a_x} (P(x)†)^{b_x}`. -/
abbrev PolyakovMonomial := SpatialSite →₀ (ℕ × ℕ)

/-- Single-site fundamental Polyakov-loop monomial `P(x)`. -/
def polyakovSingleMonomial (x : SpatialSite) : PolyakovMonomial :=
  Finsupp.single x (1, 0)

/-- Spatial `ℤ³`-translation of a site `x ∈ ℤ³` by `v ∈ ℤ³`. -/
def shiftSite3 (v x : SpatialSite) : SpatialSite := fun i => x i + v i

/-- Spatial `ℤ³`-translation of a Polyakov-loop monomial by `v : SpatialSite`. -/
def shiftPolyakovMonomial (v : SpatialSite) (m : PolyakovMonomial) : PolyakovMonomial :=
  m.mapDomain (shiftSite3 v)

/-- Evaluate a Polyakov-loop monomial on a periodic torus configuration `U : SUNTorusConfig Nτ L N`. -/
def evalPolyakovMonomial {Nτ L N : ℕ} [NeZero L] (U : SUNTorusConfig Nτ L N)
    (m : PolyakovMonomial) : ℂ :=
  ∏ x ∈ m.support,
    (sunTorusPolyakovLoop N U (projSiteTorus L x)) ^ (m x).1 *
      (starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus L x))) ^ (m x).2

lemma evalPolyakovMonomial_zero {Nτ L N : ℕ} [NeZero L] (U : SUNTorusConfig Nτ L N) :
    evalPolyakovMonomial U 0 = 1 := by
  simp [evalPolyakovMonomial]

lemma evalPolyakovMonomial_single {Nτ L N : ℕ} [NeZero L] (U : SUNTorusConfig Nτ L N)
    (x : SpatialSite) :
    evalPolyakovMonomial U (polyakovSingleMonomial x) =
      sunTorusPolyakovLoop N U (projSiteTorus L x) := by
  unfold evalPolyakovMonomial polyakovSingleMonomial
  rw [Finsupp.support_single, Finset.prod_singleton, Finsupp.single_eq_same]
  · simp
  · decide

lemma norm_evalPolyakovMonomial_le_one {Nτ L N : ℕ} [NeZero L] (hN : 1 ≤ N)
    (U : SUNTorusConfig Nτ L N) (m : PolyakovMonomial) :
    ‖evalPolyakovMonomial U m‖ ≤ 1 := by
  unfold evalPolyakovMonomial
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun x _ => ?_
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj]
  have h1 := norm_sunTorusPolyakovLoop_le_one hN U (projSiteTorus L x)
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h1) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) h1)

lemma continuous_evalPolyakovMonomial {Nτ L N : ℕ} [NeZero L] (m : PolyakovMonomial) :
    Continuous (fun U : SUNTorusConfig Nτ L N => evalPolyakovMonomial U m) :=
  continuous_finsetProd _ fun _x _ =>
    ((continuous_sunTorusPolyakovLoop N _).pow _).mul
      ((Complex.continuous_conj.comp (continuous_sunTorusPolyakovLoop N _)).pow _)

lemma projSiteTorus_shiftSite3 {L : ℕ} (v x : SpatialSite) :
    projSiteTorus L (shiftSite3 v x) = projSiteTorus L x + projSiteTorus L v := by
  funext a; simp [projSiteTorus, shiftSite3]

lemma evalPolyakovMonomial_shift {Nτ L N : ℕ} [NeZero L] (v : SpatialSite)
    (U : SUNTorusConfig Nτ L N) (m : PolyakovMonomial) :
    evalPolyakovMonomial (shiftTorusConfig3 (projSiteTorus L v) U) m =
      evalPolyakovMonomial U (shiftPolyakovMonomial v m) := by
  have hInj : Function.Injective (shiftSite3 v) := fun a b hab => funext fun i => by
    have := congrFun hab i; simp only [shiftSite3] at this; omega
  have hSupp : (shiftPolyakovMonomial v m).support = m.support.image (shiftSite3 v) := by
    ext y; simp only [shiftPolyakovMonomial, Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hy
      by_cases hyR : y ∈ Set.range (shiftSite3 v)
      · rcases hyR with ⟨x, rfl⟩
        rw [Finsupp.mapDomain_apply hInj] at hy
        exact ⟨x, hy, rfl⟩
      · exact (hy (Finsupp.mapDomain_of_notMem_range m y hyR)).elim
    · rintro ⟨x, hx, rfl⟩
      rwa [Finsupp.mapDomain_apply hInj]
  unfold evalPolyakovMonomial
  rw [hSupp, Finset.prod_image (fun _ _ _ _ h => hInj h)]
  refine Finset.prod_congr rfl fun x _ => ?_
  have hLoop : sunTorusPolyakovLoop N (shiftTorusConfig3 (projSiteTorus L v) U) (projSiteTorus L x) =
      sunTorusPolyakovLoop N U (projSiteTorus L (shiftSite3 v x)) := by
    unfold sunTorusPolyakovLoop
    rw [shiftTorusConfig3_polyakovHol, projSiteTorus_shiftSite3]
  rw [hLoop, shiftPolyakovMonomial, Finsupp.mapDomain_apply hInj]

/-! ### 2. Volume-Averaged Sector-Conditioned Finite-Volume States -/

/-- Exact `ℤ³`-translation-invariant volume-averaged sector-conditioned state on
`S¹_{N_τ} × (ZMod (2 * M))³`. -/
def sunSectorStateFinite (Nτ M N : ℕ) [NeZero Nτ] [NeZero M] [NeZero N]
    (βt βs : ℝ) (k : ZMod N) (m : PolyakovMonomial) : ℂ :=
  ((1 : ℂ) / (((2 * M) ^ 3 : ℕ) : ℂ)) *
    ∑ z : TorusSite (2 * M),
      sunPerExpect Nτ (2 * M) N βt βs (fun U =>
        evalPolyakovMonomial U m *
          (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) /
        (sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) : ℂ)

private lemma sunPerExpect_shift3_complex {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (v : TorusSite L) (βt βs : ℝ) (F : SUNTorusConfig Nτ L N → ℂ) :
    sunPerExpect Nτ L N βt βs (fun U => F (shiftTorusConfig3 v U)) = sunPerExpect Nτ L N βt βs F := by
  have hmp : MeasurePreserving (shiftTorusConfig3 (Nτ := Nτ) (L := L) (N := N) v)
      (μSUNTorus Nτ L N) (μSUNTorus Nτ L N) :=
    ((mp_shiftTorusConfig 2 (v 2)).comp ((mp_shiftTorusConfig 1 (v 1)).comp (mp_shiftTorusConfig 0 (v 0))))
  have hWt : ∀ U : SUNTorusConfig Nτ L N,
      sunTorusAnisoWeight N βt βs (shiftTorusConfig3 v U) = sunTorusAnisoWeight N βt βs U := fun U => by
    unfold shiftTorusConfig3
    rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply,
      sunTorusAnisoWeight_shift, sunTorusAnisoWeight_shift, sunTorusAnisoWeight_shift]
  unfold sunPerExpect; congr 1
  rw [← hmp.integral_comp' (g := fun U => (sunTorusAnisoWeight N βt βs U : ℂ) * F U)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hWt])

private lemma sunPerExpect_centerShift_complex {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (k : ZMod N) (βt βs : ℝ) (F : SUNTorusConfig Nτ L N → ℂ) :
    sunPerExpect Nτ L N βt βs (fun U => F (sunTorusCenterShiftME k U)) =
      sunPerExpect Nτ L N βt βs F := by
  unfold sunPerExpect; congr 1
  rw [← (mp_sunTorusCenterShiftME (Nτ := Nτ) (L := L) k).integral_comp'
    (g := fun U => (sunTorusAnisoWeight N βt βs U : ℂ) * F U)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    dsimp only; rw [sunTorusAnisoWeight_centerShift])

lemma sunSectorStateFinite_zero {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (k : ZMod N) :
    sunSectorStateFinite Nτ M N βt βs k 0 = 1 := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold sunSectorStateFinite
  have hTerm : ∀ z : TorusSite (2 * M),
      sunPerExpect Nτ (2 * M) N βt βs (fun U =>
        evalPolyakovMonomial U 0 *
          (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) /
        (sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) : ℂ) = 1 := fun z => by
    have hPpos : 0 < sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) :=
      lt_of_lt_of_le (by positivity) (sunPer_sectorEvent_prob_ge hN hM hβs hβt k z)
    have hEq : sunPerExpect Nτ (2 * M) N βt βs (fun U =>
        evalPolyakovMonomial U 0 *
          (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) =
        (sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) : ℂ) := by
      simp_rw [evalPolyakovMonomial_zero, one_mul]
      unfold sunPerExpect sunPerExpectR
      rw [Complex.ofReal_div]
      congr 1
      have hC := Complex.ofRealCLM.integral_comp_comm
        (sunPerExpectR_integrable_of_bounded (Nτ := Nτ) (L := 2 * M) (N := N) βt βs
          (f := (sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ))
          (aestronglyMeasurable_const.indicator (measurableSet_sectorEvent Nτ M N k z))
          ⟨1, fun U => by by_cases h : U ∈ sectorEvent Nτ M N k z <;> simp [h]⟩)
      simpa [Complex.ofRealCLM_apply] using hC
    rw [hEq, div_self (Complex.ofReal_ne_zero.mpr hPpos.ne')]
  simp_rw [hTerm, Finset.sum_const, Finset.card_univ]
  have hCard : Fintype.card (TorusSite (2 * M)) = (2 * M) ^ 3 := by
    simp [TorusSite, ZMod.card]
  rw [hCard, nsmul_eq_mul, mul_one]
  have hVne : ((((2 * M) ^ 3 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  exact one_div_mul_cancel hVne

lemma norm_sunSectorStateFinite_le_one {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (k : ZMod N) (m : PolyakovMonomial) :
    ‖sunSectorStateFinite Nτ M N βt βs k m‖ ≤ 1 := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold sunSectorStateFinite
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hTerm : ∀ z : TorusSite (2 * M),
      ‖sunPerExpect Nτ (2 * M) N βt βs (fun U =>
        evalPolyakovMonomial U m *
          (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) /
        (sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) : ℂ)‖ ≤ 1 := fun z => by
    have hPpos : 0 < sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) :=
      lt_of_lt_of_le (by positivity) (sunPer_sectorEvent_prob_ge hN hM hβs hβt k z)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPpos, div_le_one hPpos]
    unfold sunPerExpect sunPerExpectR
    have hZpos := sunPerZ_pos Nτ (2 * M) N βt βs
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZpos]
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    have hIntNorm : Integrable (fun U : SUNTorusConfig Nτ (2 * M) N =>
        ‖(sunTorusAnisoWeight N βt βs U : ℂ) * (evalPolyakovMonomial U m *
          (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ))‖)
        (μSUNTorus Nτ (2 * M) N) := by
      obtain ⟨Cw, hCw⟩ := isCompact_univ.exists_bound_of_continuousOn
        (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt βs).continuousOn
      refine Integrable.mono' (integrable_const (max Cw 0)) ?_ (Filter.Eventually.of_forall fun U => ?_)
      · exact (((Complex.continuous_ofReal.comp
          (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt βs)).aestronglyMeasurable).mul
          (((continuous_evalPolyakovMonomial m).aestronglyMeasurable).mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              (aestronglyMeasurable_const.indicator (measurableSet_sectorEvent Nτ M N k z))))).norm
      · rw [norm_norm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (sunTorusAnisoWeight_pos N βt βs U)]
        have hI : ‖(sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U‖ ≤ 1 := by
          by_cases h : U ∈ sectorEvent Nτ M N k z <;> simp [h]
        have hm1 : ‖evalPolyakovMonomial U m‖ *
            ‖(sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U‖ ≤ 1 :=
          mul_le_one₀ (norm_evalPolyakovMonomial_le_one (by omega) U m) (norm_nonneg _) hI
        exact (mul_le_of_le_one_right (sunTorusAnisoWeight_pos N βt βs U).le hm1).trans
          ((le_abs_self _).trans ((hCw U (Set.mem_univ _)).trans (le_max_left _ _)))
    have hIntRHS : Integrable (fun U : SUNTorusConfig Nτ (2 * M) N =>
        sunTorusAnisoWeight N βt βs U *
          (sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U)
        (μSUNTorus Nτ (2 * M) N) :=
      sunPerExpectR_integrable_of_bounded βt βs
        (f := (sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ))
        (aestronglyMeasurable_const.indicator (measurableSet_sectorEvent Nτ M N k z))
        ⟨1, fun U => by by_cases h : U ∈ sectorEvent Nτ M N k z <;> simp [h]⟩
    refine (norm_integral_le_integral_norm _).trans (integral_mono hIntNorm hIntRHS fun U => ?_)
    have hIndNN : 0 ≤ (sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) U
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sunTorusAnisoWeight_pos N βt βs U), Real.norm_eq_abs, abs_of_nonneg hIndNN]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hIndNN (norm_evalPolyakovMonomial_le_one (by omega) U m))
      (sunTorusAnisoWeight_pos N βt βs U).le
  have hSum : ‖∑ z : TorusSite (2 * M),
      sunPerExpect Nτ (2 * M) N βt βs (fun U =>
        evalPolyakovMonomial U m *
          (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) /
        (sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) : ℂ)‖ ≤
      (((2 * M) ^ 3 : ℕ) : ℝ) := by
    have hCard : Fintype.card (TorusSite (2 * M)) = (2 * M) ^ 3 := by
      simp [TorusSite, ZMod.card]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => hTerm z).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, mul_one]
  have hVpos : (0 : ℝ) < (((2 * M) ^ 3 : ℕ) : ℝ) := by positivity
  calc (1 / (((2 * M) ^ 3 : ℕ) : ℝ)) * _ ≤ (1 / (((2 * M) ^ 3 : ℕ) : ℝ)) * (((2 * M) ^ 3 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = 1 := one_div_mul_cancel hVpos.ne'

/-- Exact `ℤ³`-translation invariance of `sunSectorStateFinite` already at every finite volume `2 * M`. -/
lemma sunSectorStateFinite_shift {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (βt βs : ℝ) (k : ZMod N) (v : SpatialSite) (m : PolyakovMonomial) :
    sunSectorStateFinite Nτ M N βt βs k (shiftPolyakovMonomial v m) =
      sunSectorStateFinite Nτ M N βt βs k m := by
  unfold sunSectorStateFinite; congr 1
  set w : TorusSite (2 * M) := projSiteTorus (2 * M) v
  let eShift : TorusSite (2 * M) ≃ TorusSite (2 * M) :=
    { toFun := fun z => z + w
      invFun := fun z => z - w
      left_inv := fun z => add_sub_cancel_right z w
      right_inv := fun z => sub_add_cancel z w }
  refine (Fintype.sum_equiv eShift _ _ fun z => ?_).symm
  dsimp only [eShift, Equiv.coe_fn_mk]
  have hInd : ∀ U : SUNTorusConfig Nτ (2 * M) N,
      (sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) (shiftTorusConfig3 w U) =
        (sectorEvent Nτ M N k (z + w)).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U := fun U => by
    have hIff : shiftTorusConfig3 w U ∈ sectorEvent Nτ M N k z ↔ U ∈ sectorEvent Nτ M N k (z + w) := by
      simp [sectorEvent, shiftTorusConfig3_polyakovHol]
    by_cases hU : U ∈ sectorEvent Nτ M N k (z + w)
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hIff.mpr hU)]; rfl
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h => hU (hIff.mp h))]
  have hNum : sunPerExpect Nτ (2 * M) N βt βs (fun U =>
      evalPolyakovMonomial U m *
        (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) =
      sunPerExpect Nτ (2 * M) N βt βs (fun U =>
        evalPolyakovMonomial U (shiftPolyakovMonomial v m) *
          (((sectorEvent Nτ M N k (z + w)).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) := by
    rw [← sunPerExpect_shift3_complex w βt βs]
    refine congrArg (sunPerExpect Nτ (2 * M) N βt βs) (funext fun U => ?_)
    rw [evalPolyakovMonomial_shift, hInd]
  have hDen : sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) =
      sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k (z + w)).indicator 1) := by
    rw [← sunPerExpectR_shift3 w βt βs]
    exact congrArg (sunPerExpectR Nτ (2 * M) N βt βs) (funext hInd)
  rw [hNum, hDen]

/-- Exact `ℤ_N`-center covariance of `sunSectorStateFinite` on single-site Polyakov loops. -/
lemma sunSectorStateFinite_center_cov {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (βt βs : ℝ) (k : ZMod N) (x : SpatialSite) :
    sunSectorStateFinite Nτ M N βt βs k (polyakovSingleMonomial x) =
      znChar N k * sunSectorStateFinite Nτ M N βt βs 0 (polyakovSingleMonomial x) := by
  unfold sunSectorStateFinite
  rw [mul_left_comm]
  refine congrArg (((1 : ℂ) / (((2 * M) ^ 3 : ℕ) : ℂ)) * ·) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [sunPer_sectorEvent_prob_eq βt βs k z, ← mul_div_assoc]
  refine congrArg (· / _) ?_
  rw [← sunPerExpect_centerShift_complex k βt βs]
  unfold sunPerExpect; rw [← mul_div_assoc, ← integral_const_mul]
  refine congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
  have hInd : (sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ)
        (sunTorusCenterShiftME k U) =
      (sectorEvent Nτ M N 0 z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U := by
    have hIff : sunTorusCenterShiftME k U ∈ sectorEvent Nτ M N k z ↔ U ∈ sectorEvent Nτ M N 0 z := by
      simp only [sectorEvent, Set.mem_ofPred_eq, sunTorusPolyakovHol_centerShift]
      simpa [add_zero] using sectorBall_center_mul N (sectorRadius2 N) k 0 (sunTorusPolyakovHol U z)
    by_cases hU : U ∈ sectorEvent Nτ M N 0 z
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hIff.mpr hU)]; rfl
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h => hU (hIff.mp h))]
  simp only [evalPolyakovMonomial_single, sunTorusPolyakovLoop_centerShift, hInd]
  ring

/-- Uniform alignment `1 / 2 ≤ Re(conj(ω^k) · ω_{k, M}(P(x)))` for all `M ≥ 2 * N + 2`, `k`, `x`. -/
lemma sunSectorStateFinite_single_re_ge_half {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (k : ZMod N) (x : SpatialSite) :
    (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar N k) *
      sunSectorStateFinite Nτ M N βt βs k (polyakovSingleMonomial x)).re := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold sunSectorStateFinite
  rw [mul_left_comm, Finset.mul_sum, show ((1 : ℂ) / (((2 * M) ^ 3 : ℕ) : ℂ)) =
      (((1 / (((2 * M) ^ 3 : ℕ) : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  have hTerm : ∀ z : TorusSite (2 * M),
      (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar N k) *
        (sunPerExpect Nτ (2 * M) N βt βs (fun U =>
          evalPolyakovMonomial U (polyakovSingleMonomial x) *
            (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) /
          (sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) : ℂ))).re := fun z => by
    have hPpos : 0 < sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) :=
      lt_of_lt_of_le (by positivity) (sunPer_sectorEvent_prob_ge hN hM hβs hβt k z)
    rw [← mul_div_assoc, Complex.div_ofReal_re, le_div_iff₀ hPpos]
    simp_rw [evalPolyakovMonomial_single]
    exact sunPer_sectorCond_re_ge_half hN hM hβs hβt k (projSiteTorus (2 * M) x) z
  have hSum : (((2 * M) ^ 3 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤
      ∑ z : TorusSite (2 * M), (starRingEnd ℂ (znChar N k) *
        (sunPerExpect Nτ (2 * M) N βt βs (fun U =>
          evalPolyakovMonomial U (polyakovSingleMonomial x) *
            (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) /
          (sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) : ℂ))).re := by
    have hCard : Fintype.card (TorusSite (2 * M)) = (2 * M) ^ 3 := by
      simp [TorusSite, ZMod.card]
    refine le_trans ?_ (Finset.sum_le_sum fun z _ => hTerm z)
    rw [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul]
  have hVpos : (0 : ℝ) < (((2 * M) ^ 3 : ℕ) : ℝ) := by positivity
  calc (1 / 2 : ℝ) = (1 / (((2 * M) ^ 3 : ℕ) : ℝ)) * ((((2 * M) ^ 3 : ℕ) : ℝ) * (1 / 2 : ℝ)) := by
        field_simp [hVpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (by positivity)

/-! ### 3. Sequential-Compactness Extraction of `N` Pairwise Distinct States on the Algebra of Polyakov Loops -/

/-- **Spontaneous `ℤ_N` Center-Symmetry Breaking (`N` Distinct States on the Algebra of Polyakov Loops):**
for all `N ≥ 2`, `N_τ ≥ 1`, `β_s ≥ 0`, and `β_t ≥ sunBetaDeconf Nτ N βs` (anisotropic
high-temperature regime with all spatial plaquettes retained), sequential compactness extracts a
strictly increasing volume subsequence `M_n = φ n + (2 * N + 2) → ∞` and `N` limiting states
`ω : ZMod N → PolyakovMonomial → ℂ` on the algebra of Polyakov loops satisfying:
1. Pointwise convergence `sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs k m → ω k m`;
2. Normalization `ω k 0 = 1` and boundedness `‖ω k m‖ ≤ 1`;
3. Exact `ℤ³`-translation invariance `ω k (shiftPolyakovMonomial v m) = ω k m`;
4. Exact `ℤ_N`-center covariance `ω k (polyakovSingleMonomial x) = znChar N k * ω 0 (polyakovSingleMonomial x)`;
5. Uniform order parameter `1 / 2 ≤ Re(conj(ω^k) · ω k (polyakovSingleMonomial x))` for all `x ∈ ℤ³`;
6. Pairwise distinctness: `ω j ≠ ω k` for all `j ≠ k : ZMod N`.

Note: these are limiting expectation functionals on the countable algebra of finite-support
Polyakov-loop monomials; realization by a probability measure on all infinite-volume link variables
and the infinite-volume Gibbs/DLR condition are not proved here. -/
theorem exists_N_distinct_translation_invariant_states {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    (hN : 2 ≤ N) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt) :
    ∃ (φ : ℕ → ℕ) (ω : ZMod N → PolyakovMonomial → ℂ),
      StrictMono φ ∧
      (∀ k m, Tendsto (fun n =>
        haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
        sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs k m) atTop (nhds (ω k m))) ∧
      (∀ k, ω k 0 = 1) ∧
      (∀ k m, ‖ω k m‖ ≤ 1) ∧
      (∀ k v m, ω k (shiftPolyakovMonomial v m) = ω k m) ∧
      (∀ k x, ω k (polyakovSingleMonomial x) = znChar N k * ω 0 (polyakovSingleMonomial x)) ∧
      (∀ k x, (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar N k) * ω k (polyakovSingleMonomial x)).re) ∧
      (∀ j k : ZMod N, j ≠ k → ω j ≠ ω k) := by
  let B := Metric.closedBall (0 : ℂ) 1
  have : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have : Countable (ZMod N × PolyakovMonomial) := inferInstance
  let seq : ℕ → (ZMod N × PolyakovMonomial → B) := fun n p =>
    haveI : NeZero (n + (2 * N + 2)) := ⟨by omega⟩
    ⟨sunSectorStateFinite Nτ (n + (2 * N + 2)) N βt βs p.1 p.2, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_sunSectorStateFinite_le_one hN (by omega) hβs hβt p.1 p.2⟩
  obtain ⟨ωB, -, φ, hφMono, hφLim⟩ := isSeqCompact_univ (x := seq) (fun _ => Set.mem_univ _)
  let ω : ZMod N → PolyakovMonomial → ℂ := fun k m => (ωB (k, m)).1
  have hConv : ∀ k m, Tendsto (fun n =>
      haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
      sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs k m) atTop (nhds (ω k m)) := fun k m => by
    have hPi := (tendsto_pi_nhds.mp hφLim) (k, m)
    exact continuous_subtype_val.continuousAt.tendsto.comp hPi
  have hZero : ∀ k, ω k 0 = 1 := fun k => by
    have h1 := hConv k 0
    have hConst : (fun n =>
        haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
        sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs k 0) = fun _ => (1 : ℂ) :=
      funext fun n => sunSectorStateFinite_zero hN (by omega) hβs hβt k
    rw [hConst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hNorm : ∀ k m, ‖ω k m‖ ≤ 1 := fun k m => by
    have hMem := (ωB (k, m)).2
    rw [Metric.mem_closedBall, dist_zero_right] at hMem
    exact hMem
  have hShift : ∀ k v m, ω k (shiftPolyakovMonomial v m) = ω k m := fun k v m => by
    have h1 := hConv k (shiftPolyakovMonomial v m)
    have hEq : (fun n =>
        haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
        sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs k (shiftPolyakovMonomial v m)) =
        fun n =>
        haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
        sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs k m :=
      funext fun n => sunSectorStateFinite_shift βt βs k v m
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 (hConv k m)
  have hCov : ∀ k x, ω k (polyakovSingleMonomial x) = znChar N k * ω 0 (polyakovSingleMonomial x) := fun k x => by
    have h1 := hConv k (polyakovSingleMonomial x)
    have hEq : (fun n =>
        haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
        sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs k (polyakovSingleMonomial x)) =
        fun n => znChar N k *
          (haveI : NeZero (φ n + (2 * N + 2)) := ⟨by omega⟩
           sunSectorStateFinite Nτ (φ n + (2 * N + 2)) N βt βs 0 (polyakovSingleMonomial x)) :=
      funext fun n => sunSectorStateFinite_center_cov βt βs k x
    rw [hEq] at h1
    exact tendsto_nhds_unique h1 ((hConv 0 (polyakovSingleMonomial x)).const_mul (znChar N k))
  have hAlign : ∀ k x, (1 / 2 : ℝ) ≤ (starRingEnd ℂ (znChar N k) * ω k (polyakovSingleMonomial x)).re := fun k x => by
    have hT := Complex.continuous_re.continuousAt.tendsto.comp
      ((hConv k (polyakovSingleMonomial x)).const_mul (starRingEnd ℂ (znChar N k)))
    exact ge_of_tendsto hT (eventually_atTop.mpr ⟨0, fun n _ =>
      sunSectorStateFinite_single_re_ge_half hN (by omega) hβs hβt k x⟩)
  have hDist : ∀ j k : ZMod N, j ≠ k → ω j ≠ ω k := fun j k hne hEq => by
    have h0 : (1 / 2 : ℝ) ≤ (ω 0 (polyakovSingleMonomial 0)).re := by
      simpa [znChar_zero] using hAlign 0 0
    have hω0_ne : ω 0 (polyakovSingleMonomial 0) ≠ 0 := fun h0z => by rw [h0z, Complex.zero_re] at h0; linarith
    have hVal : znChar N j * ω 0 (polyakovSingleMonomial 0) = znChar N k * ω 0 (polyakovSingleMonomial 0) := by
      rw [← hCov j 0, ← hCov k 0, hEq]
    have hCharEq : znChar N j = znChar N k := mul_right_cancel₀ hω0_ne hVal
    have hElemEq : suNCenterElem N j = suNCenterElem N k :=
      Subtype.ext (by simp [suNCenterElem_val, hCharEq])
    have hSep := centerDist_le_hsDist_centerElem hN hne
    rw [hElemEq, hsDist_self] at hSep
    linarith [centerDist_pos hN]
  exact ⟨φ, ω, hφMono, hConv, hZero, hNorm, hShift, hCov, hAlign, hDist⟩

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
