/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4OSBulk

/-!
# Positive-Time Shifts, OS Symmetry & Prefactor-Free Contraction on `PosTimePlaqObsZ4`

Establishes the algebraic and pre-Hilbert analytic foundations for the infinite-volume
Osterwalder–Schrader (OS) Euclidean time-transfer semigroup in coupled 4D pure `SU(N)` Yang–Mills
lattice gauge theory for all `N : ℕ` and all `β` in `SUND4Gap.InGapWindow β`:

1. **Positive-Time Shift & Exact OS Symmetry:** Defines the Euclidean time shift `shiftTimePlaq k`
   on `PosTimePlaqZ4` and its linear lift `timeShiftObs k` on `PosTimePlaqObsZ4`, proves exact
   equivariance `timeReflectPlaq (shiftTime k p) = shiftTime (-k) (timeReflectPlaq p)` for both
   spatial and temporal plaquettes, and deduces exact symmetry
   `osInnerInf N β (timeShiftObs k f) g = osInnerInf N β f (timeShiftObs k g)` from infinite-volume
   `ℤ⁴` translation invariance `connPlaqCorrInfSUN_translate`.
2. **Iterated Cauchy–Schwarz & Sharp Prefactor-Free Contraction:** Combines quadratic
   Cauchy–Schwarz iteration (`‖T_k f‖^(2^j) ≤ ‖f‖^(2^j - 1) ‖T_{k · 2^j} f‖`) with the
   infinite-volume exponential decay bound (`suNMassGapLowerBound β = 1`) and lets `j → ∞` to
   eliminate `suNGapPrefactor β ≈ 1.2 × 10²⁰` completely, proving
   `‖osEmbedInf N β hW (timeShiftObs k f)‖ ≤ Real.exp (-k) * ‖osEmbedInf N β hW f‖` and radical
   invariance `timeShiftObs_mem_osNullInf`.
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

/-! ### 1. Positive-Time Shift & Exact Symmetry on `osInnerInf` -/

/-- Pure Euclidean-time translation vector `(0, 0, 0, k) : SiteZ4`. -/
def timeShiftVec (k : ℤ) : SiteZ4 := fun μ => if μ = 3 then k else 0

lemma shiftPlaqZ4_add_vec (w₁ w₂ : SiteZ4) (p : PlaqZ4) :
    shiftPlaqZ4 w₁ (shiftPlaqZ4 w₂ p) = shiftPlaqZ4 (fun μ => w₁ μ + w₂ μ) p :=
  Prod.ext rfl (funext fun μ => by simp only [shiftPlaqZ4, shiftSiteZ4]; ring)

lemma shiftPlaqZ4_zero_vec (p : PlaqZ4) : shiftPlaqZ4 0 p = p :=
  Prod.ext rfl (funext fun μ => by simp [shiftPlaqZ4, shiftSiteZ4])

lemma timeShiftVec_zero : timeShiftVec 0 = 0 := funext fun μ => by simp [timeShiftVec]

lemma timeShiftVec_add (k₁ k₂ : ℤ) :
    (fun μ => timeShiftVec k₁ μ + timeShiftVec k₂ μ) = timeShiftVec (k₁ + k₂) :=
  funext fun μ => by by_cases h : μ = 3 <;> simp [timeShiftVec, h]

/-- Exact equivariance between Euclidean time translation and site-plane time reflection:
`θ(T_k p) = T_{-k}(θ p)` for both spatial and temporal plaquettes. -/
lemma timeReflectPlaq_shiftTime (k : ℤ) (p : PlaqZ4) :
    timeReflectPlaq (shiftPlaqZ4 (timeShiftVec k) p) =
      shiftPlaqZ4 (timeShiftVec (-k)) (timeReflectPlaq p) := by
  unfold timeReflectPlaq shiftPlaqZ4; dsimp only
  split_ifs with h
  · refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases h3 : ρ = 3
    · subst h3; simp only [Function.update_self, shiftSiteZ4, timeShiftVec, ↓reduceIte]; ring
    · simp only [Function.update_of_ne h3, shiftSiteZ4, timeShiftVec, h3, ↓reduceIte]
  · refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases h3 : ρ = 3
    · subst h3; simp only [timeReflectSite, Function.update_self, shiftSiteZ4, timeShiftVec, ↓reduceIte]; ring
    · simp only [timeReflectSite, Function.update_of_ne h3, shiftSiteZ4, timeShiftVec, h3, ↓reduceIte]

/-- Forward Euclidean time shift `t ↦ t + k` on positive-time plaquettes `PosTimePlaqZ4`. -/
def shiftTimePlaq (k : ℕ) (p : PosTimePlaqZ4) : PosTimePlaqZ4 :=
  ⟨shiftPlaqZ4 (timeShiftVec (k : ℤ)) p.1, by
    change 0 ≤ p.1.2 3 + (if (3 : Fin 4) = 3 then (k : ℤ) else 0)
    have hp : 0 ≤ p.1.2 3 := p.2
    simp only [↓reduceIte]; omega⟩

lemma shiftTimePlaq_zero (p : PosTimePlaqZ4) : shiftTimePlaq 0 p = p :=
  Subtype.ext (by simp [shiftTimePlaq, timeShiftVec_zero, shiftPlaqZ4_zero_vec])

lemma shiftTimePlaq_add (k₁ k₂ : ℕ) (p : PosTimePlaqZ4) :
    shiftTimePlaq (k₁ + k₂) p = shiftTimePlaq k₁ (shiftTimePlaq k₂ p) := by
  apply Subtype.ext
  change shiftPlaqZ4 (timeShiftVec ((k₁ + k₂ : ℕ) : ℤ)) p.1 =
    shiftPlaqZ4 (timeShiftVec (k₁ : ℤ)) (shiftPlaqZ4 (timeShiftVec (k₂ : ℤ)) p.1)
  rw [shiftPlaqZ4_add_vec, timeShiftVec_add, Nat.cast_add]

/-- Linear lift of `shiftTimePlaq k` to finitely supported positive-time plaquette observables. -/
def timeShiftObs (k : ℕ) : PosTimePlaqObsZ4 →ₗ[ℂ] PosTimePlaqObsZ4 :=
  Finsupp.lmapDomain ℂ ℂ (shiftTimePlaq k)

@[simp] lemma timeShiftObs_single (k : ℕ) (p : PosTimePlaqZ4) (a : ℂ) :
    timeShiftObs k (Finsupp.single p a) = Finsupp.single (shiftTimePlaq k p) a :=
  Finsupp.mapDomain_single

lemma timeShiftObs_zero : timeShiftObs 0 = LinearMap.id := by
  ext p; simp [timeShiftObs, shiftTimePlaq_zero]

lemma timeShiftObs_add (k₁ k₂ : ℕ) :
    timeShiftObs (k₁ + k₂) = (timeShiftObs k₁).comp (timeShiftObs k₂) := by
  ext p; simp [timeShiftObs, shiftTimePlaq_add]

lemma timeShiftObs_apply_zero (f : PosTimePlaqObsZ4) : timeShiftObs 0 f = f := by
  rw [timeShiftObs_zero, LinearMap.id_apply]

lemma timeShiftObs_apply_add (k₁ k₂ : ℕ) (f : PosTimePlaqObsZ4) :
    timeShiftObs (k₁ + k₂) f = timeShiftObs k₁ (timeShiftObs k₂ f) := by
  rw [timeShiftObs_add, LinearMap.comp_apply]

private lemma connPlaqCorrInfSUN_reflect_shiftTime (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (p q : PosTimePlaqZ4) :
    connPlaqCorrInfSUN N (timeReflectPlaq (shiftTimePlaq k p).1) q.1 β =
      connPlaqCorrInfSUN N (timeReflectPlaq p.1) (shiftTimePlaq k q).1 β := by
  rw [← connPlaqCorrInfSUN_translate N (timeShiftVec (k : ℤ)) (timeReflectPlaq (shiftTimePlaq k p).1) q.1 hW]
  have hL : shiftPlaqZ4 (timeShiftVec (k : ℤ)) (timeReflectPlaq (shiftTimePlaq k p).1) = timeReflectPlaq p.1 := by
    change shiftPlaqZ4 (timeShiftVec (k : ℤ)) (timeReflectPlaq (shiftPlaqZ4 (timeShiftVec (k : ℤ)) p.1)) = _
    rw [timeReflectPlaq_shiftTime, shiftPlaqZ4_add_vec, timeShiftVec_add, add_neg_cancel,
      timeShiftVec_zero, shiftPlaqZ4_zero_vec]
  rw [hL]; rfl

/-- **Exact Time-Shift Symmetry on `osInnerInf`:** for all `N`, `β ∈ InGapWindow`, `k : ℕ`, and
`f, g : PosTimePlaqObsZ4`, `⟪T_k f, g⟫_OS = ⟪f, T_k g⟫_OS`. -/
theorem osInnerInf_timeShift_left_eq_right (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (f g : PosTimePlaqObsZ4) :
    osInnerInf N β (timeShiftObs k f) g = osInnerInf N β f (timeShiftObs k g) := by
  unfold osInnerInf
  change (Finsupp.mapDomain (shiftTimePlaq k) f).sum _ = f.sum fun p a => (Finsupp.mapDomain (shiftTimePlaq k) g).sum _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finsupp.sum_congr fun p _ => ?_
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [connPlaqCorrInfSUN_reflect_shiftTime N hW k p q]

/-! ### 2. Iterated Cauchy–Schwarz & Sharp Prefactor-Free Contraction (`‖T_k f‖ ≤ e⁻ᵏ ‖f‖`) -/

/-- **Quadratic Cauchy–Schwarz Step on `osInnerInf`:** for every `m : ℕ` and `f`,
`⟪T_m f, T_m f⟫_OS² ≤ ⟪f, f⟫_OS · ⟪T_{2m} f, T_{2m} f⟫_OS`. -/
theorem osInnerInf_timeShift_sq_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (m : ℕ) (f : PosTimePlaqObsZ4) :
    (osInnerInf N β (timeShiftObs m f) (timeShiftObs m f)).re ^ 2 ≤
      (osInnerInf N β f f).re * (osInnerInf N β (timeShiftObs (2 * m) f) (timeShiftObs (2 * m) f)).re := by
  have hSym : osInnerInf N β (timeShiftObs m f) (timeShiftObs m f) =
      osInnerInf N β f (timeShiftObs (2 * m) f) := by
    rw [osInnerInf_timeShift_left_eq_right N hW m f (timeShiftObs m f), ← timeShiftObs_apply_add, two_mul]
  have hCS : ‖osInnerInf N β f (timeShiftObs (2 * m) f)‖ ≤
      ‖osEmbedInf N β hW f‖ * ‖osEmbedInf N β hW (timeShiftObs (2 * m) f)‖ := by
    rw [← osEmbedInf_inner N hW]; exact norm_inner_le_norm _ _
  have hRe : (osInnerInf N β (timeShiftObs m f) (timeShiftObs m f)).re ≤
      ‖osEmbedInf N β hW f‖ * ‖osEmbedInf N β hW (timeShiftObs (2 * m) f)‖ := by
    rw [hSym]; exact (Complex.re_le_norm _).trans hCS
  have h0 : 0 ≤ (osInnerInf N β (timeShiftObs m f) (timeShiftObs m f)).re :=
    osInnerInf_self_re_nonneg N hW _
  calc (osInnerInf N β (timeShiftObs m f) (timeShiftObs m f)).re ^ 2
      ≤ (‖osEmbedInf N β hW f‖ * ‖osEmbedInf N β hW (timeShiftObs (2 * m) f)‖) ^ 2 :=
        pow_le_pow_left₀ h0 hRe 2
    _ = ‖osEmbedInf N β hW f‖ ^ 2 * ‖osEmbedInf N β hW (timeShiftObs (2 * m) f)‖ ^ 2 := by ring
    _ = (osInnerInf N β f f).re * (osInnerInf N β (timeShiftObs (2 * m) f) (timeShiftObs (2 * m) f)).re := by
        rw [osEmbedInf_norm_sq, osEmbedInf_norm_sq]

lemma osEmbedInf_timeShift_sq_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (m : ℕ) (f : PosTimePlaqObsZ4) :
    ‖osEmbedInf N β hW (timeShiftObs m f)‖ ^ 2 ≤
      ‖osEmbedInf N β hW f‖ * ‖osEmbedInf N β hW (timeShiftObs (2 * m) f)‖ := by
  have hSym : osInnerInf N β (timeShiftObs m f) (timeShiftObs m f) =
      osInnerInf N β f (timeShiftObs (2 * m) f) := by
    rw [osInnerInf_timeShift_left_eq_right N hW m f (timeShiftObs m f), ← timeShiftObs_apply_add, two_mul]
  rw [osEmbedInf_norm_sq, hSym]
  exact (Complex.re_le_norm _).trans (by rw [← osEmbedInf_inner N hW]; exact norm_inner_le_norm _ _)

/-- **Iterated Cauchy–Schwarz Bound:** for every `k, j : ℕ` and `f : PosTimePlaqObsZ4`,
`‖T_k f‖^(2^j) ≤ ‖f‖^(2^j - 1) · ‖T_{k · 2^j} f‖`. -/
theorem osEmbedInf_timeShift_pow_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k j : ℕ) (f : PosTimePlaqObsZ4) :
    ‖osEmbedInf N β hW (timeShiftObs k f)‖ ^ (2 ^ j) ≤
      ‖osEmbedInf N β hW f‖ ^ (2 ^ j - 1) * ‖osEmbedInf N β hW (timeShiftObs (k * 2 ^ j) f)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    have hExp : 2 * (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := by omega
    have hSq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    have hStep := osEmbedInf_timeShift_sq_le N hW (k * 2 ^ j) f
    have hK : 2 * (k * 2 ^ j) = k * 2 ^ (j + 1) := by ring
    rw [hK] at hStep
    calc ‖osEmbedInf N β hW (timeShiftObs k f)‖ ^ (2 ^ (j + 1))
        = (‖osEmbedInf N β hW (timeShiftObs k f)‖ ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (‖osEmbedInf N β hW f‖ ^ (2 ^ j - 1) * ‖osEmbedInf N β hW (timeShiftObs (k * 2 ^ j) f)‖) ^ 2 := hSq
      _ = ‖osEmbedInf N β hW f‖ ^ (2 * (2 ^ j - 1)) * ‖osEmbedInf N β hW (timeShiftObs (k * 2 ^ j) f)‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ j - 1) 2]
      _ ≤ ‖osEmbedInf N β hW f‖ ^ (2 * (2 ^ j - 1)) *
            (‖osEmbedInf N β hW f‖ * ‖osEmbedInf N β hW (timeShiftObs (k * 2 ^ (j + 1)) f)‖) :=
          mul_le_mul_of_nonneg_left hStep (pow_nonneg (norm_nonneg _) _)
      _ = ‖osEmbedInf N β hW f‖ ^ (2 ^ (j + 1) - 1) * ‖osEmbedInf N β hW (timeShiftObs (k * 2 ^ (j + 1)) f)‖ := by
          rw [← mul_assoc, ← pow_succ, hExp]

/-- Lower bound on Euclidean time separation between a time-reflected positive-time plaquette
and a `2t`-shifted positive-time plaquette: `2t ≤ timeDistZ4 (θ p) (T_{2t} q)`. -/
lemma timeDistZ4_reflect_shiftTime_ge (t : ℕ) (p q : PosTimePlaqZ4) :
    2 * t ≤ timeDistZ4 (timeReflectPlaq p.1) (shiftTimePlaq (2 * t) q).1 := by
  have hp : 0 ≤ p.1.2 3 := p.2
  have hq : 0 ≤ q.1.2 3 := q.2
  have hRef : (timeReflectPlaq p.1).2 3 ≤ 0 := by
    unfold timeReflectPlaq timeReflectSite; split_ifs <;> simp only [Function.update_self] <;> omega
  have hSh : (2 * t : ℤ) ≤ (shiftTimePlaq (2 * t) q).1.2 3 := by
    change (2 * t : ℤ) ≤ q.1.2 3 + (if (3 : Fin 4) = 3 then ((2 * t : ℕ) : ℤ) else 0)
    simp only [↓reduceIte]; omega
  unfold timeDistZ4; omega

/-- Infinite-volume exponential decay bound for `‖T_t f‖²` with rate `2 · suNMassGapLowerBound β`
and a finite `f`-dependent constant independent of `t`. -/
theorem osEmbedInf_timeShift_exp_bound (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (f : PosTimePlaqObsZ4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ,
      ‖osEmbedInf N β hW (timeShiftObs t f)‖ ^ 2 ≤
        K * Real.exp (-2 * SUND4Gap.suNMassGapLowerBound β * (t : ℝ)) := by
  let K : ℝ := (∑ p ∈ f.support, ‖f p‖) ^ 2 * SUND4Gap.suNGapPrefactor β
  have hK : 0 ≤ K := mul_nonneg (sq_nonneg _) (SUND4Gap.suNGapPrefactor_pos β).le
  refine ⟨K, hK, fun t => ?_⟩
  have hSym : osInnerInf N β (timeShiftObs t f) (timeShiftObs t f) =
      osInnerInf N β f (timeShiftObs (2 * t) f) := by
    rw [osInnerInf_timeShift_left_eq_right N hW t f (timeShiftObs t f), ← timeShiftObs_apply_add, two_mul]
  rw [osEmbedInf_norm_sq, hSym]
  have hSum : osInnerInf N β f (timeShiftObs (2 * t) f) =
      ∑ p ∈ f.support, ∑ q ∈ f.support,
        starRingEnd ℂ (f p) * f q * (connPlaqCorrInfSUN N (timeReflectPlaq p.1) (shiftTimePlaq (2 * t) q).1 β : ℂ) := by
    unfold osInnerInf
    change f.sum (fun p a => (Finsupp.mapDomain (shiftTimePlaq (2 * t)) f).sum _) = _
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]), Finsupp.sum]
  have hStep1 : (osInnerInf N β f (timeShiftObs (2 * t) f)).re ≤
      ∑ p ∈ f.support, ∑ q ∈ f.support,
        ‖f p‖ * ‖f q‖ * |connPlaqCorrInfSUN N (timeReflectPlaq p.1) (shiftTimePlaq (2 * t) q).1 β| := by
    refine (Complex.re_le_norm _).trans ?_
    rw [hSum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_))
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  have hDecay : ∀ p q : PosTimePlaqZ4,
      |connPlaqCorrInfSUN N (timeReflectPlaq p.1) (shiftTimePlaq (2 * t) q).1 β| ≤
        SUND4Gap.suNGapPrefactor β * Real.exp (-2 * SUND4Gap.suNMassGapLowerBound β * (t : ℝ)) := fun p q =>
    (connPlaqCorrInfSUN_time_exp_decay N hW (timeReflectPlaq p.1) (shiftTimePlaq (2 * t) q).1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        have hd : (2 * t : ℝ) ≤ (timeDistZ4 (timeReflectPlaq p.1) (shiftTimePlaq (2 * t) q).1 : ℝ) := by
          exact_mod_cast timeDistZ4_reflect_shiftTime_ge t p q
        have hm := SUND4Gap.suNMassGapLowerBound_pos β
        nlinarith)) (SUND4Gap.suNGapPrefactor_pos β).le)
  refine hStep1.trans ?_
  calc ∑ p ∈ f.support, ∑ q ∈ f.support,
        ‖f p‖ * ‖f q‖ * |connPlaqCorrInfSUN N (timeReflectPlaq p.1) (shiftTimePlaq (2 * t) q).1 β|
      ≤ ∑ p ∈ f.support, ∑ q ∈ f.support,
          ‖f p‖ * ‖f q‖ * (SUND4Gap.suNGapPrefactor β * Real.exp (-2 * SUND4Gap.suNMassGapLowerBound β * (t : ℝ))) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          mul_le_mul_of_nonneg_left (hDecay p q) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = K * Real.exp (-2 * SUND4Gap.suNMassGapLowerBound β * (t : ℝ)) := by
        simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]; dsimp only [K]; ring

/-- **Sharp Prefactor-Free Contraction on `PosTimePlaqObsZ4`:** letting `j → ∞` in iterated
Cauchy–Schwarz erases `suNGapPrefactor β` completely, yielding
`‖T_k f‖_OS ≤ e⁻ᵏ ‖f‖_OS` for every `N`, `β ∈ InGapWindow`, `k : ℕ`, and `f : PosTimePlaqObsZ4`. -/
theorem osEmbedInf_timeShift_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (f : PosTimePlaqObsZ4) :
    ‖osEmbedInf N β hW (timeShiftObs k f)‖ ≤ Real.exp (-(k : ℝ)) * ‖osEmbedInf N β hW f‖ := by
  set a0 := ‖osEmbedInf N β hW f‖
  set ak := ‖osEmbedInf N β hW (timeShiftObs k f)‖
  have ha0 : 0 ≤ a0 := norm_nonneg _
  have hak : 0 ≤ ak := norm_nonneg _
  by_cases h0 : a0 = 0
  · have hSq := osEmbedInf_timeShift_sq_le N hW k f
    have hle : ak ^ 2 ≤ 0 := by simpa [a0, ak, h0] using hSq
    have hak0 : ak = 0 := by nlinarith [sq_nonneg ak]
    simp [hak0, h0]
  have ha0Pos : 0 < a0 := lt_of_le_of_ne ha0 (Ne.symm h0)
  by_contra hlt; push Not at hlt
  have hakPos : 0 < ak := lt_trans (mul_pos (Real.exp_pos _) ha0Pos) hlt
  obtain ⟨K, hK, hExpB⟩ := osEmbedInf_timeShift_exp_bound N hW f
  let C : ℝ := Real.sqrt K + 1
  have hCPos : 0 < C := by positivity
  have hAt : ∀ t : ℕ, ‖osEmbedInf N β hW (timeShiftObs t f)‖ ≤ C * Real.exp (-(t : ℝ)) := fun t => by
    have h1 := hExpB t
    have hM : SUND4Gap.suNMassGapLowerBound β = 1 := rfl
    rw [hM] at h1
    have hSq : ‖osEmbedInf N β hW (timeShiftObs t f)‖ ^ 2 ≤ (Real.sqrt K * Real.exp (-(t : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK, ← Real.exp_nat_mul]
      simpa [show (2 : ℝ) * -(t : ℝ) = -2 * 1 * (t : ℝ) by ring] using h1
    have hLe : ‖osEmbedInf N β hW (timeShiftObs t f)‖ ≤ Real.sqrt K * Real.exp (-(t : ℝ)) := by
      nlinarith [norm_nonneg (osEmbedInf N β hW (timeShiftObs t f)),
        mul_nonneg (Real.sqrt_nonneg K) (Real.exp_pos (-(t : ℝ))).le]
    exact hLe.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le)
  have hLogLt : Real.log a0 - (k : ℝ) < Real.log ak := by
    have h1 := Real.log_lt_log (mul_pos (Real.exp_pos _) ha0Pos) hlt
    rw [Real.log_mul (Real.exp_pos _).ne' ha0Pos.ne', Real.log_exp] at h1
    linarith
  set ε : ℝ := Real.log ak - (Real.log a0 - (k : ℝ))
  have hεPos : 0 < ε := sub_pos.mpr hLogLt
  obtain ⟨j, hj⟩ := exists_nat_gt ((Real.log C - Real.log a0) / ε)
  have hIter := (osEmbedInf_timeShift_pow_le N hW k j f).trans
    (mul_le_mul_of_nonneg_left (hAt (k * 2 ^ j)) (pow_nonneg ha0 _))
  have hLhsPos : 0 < ak ^ (2 ^ j) := pow_pos hakPos _
  have hLogIter := Real.log_le_log hLhsPos hIter
  rw [Real.log_pow, Real.log_mul (pow_pos ha0Pos _).ne' (mul_pos hCPos (Real.exp_pos _)).ne',
    Real.log_pow, Real.log_mul hCPos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLogIter
  have hCastSub : ((2 ^ j - 1 : ℕ) : ℝ) = (2 : ℝ) ^ j - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow j 2 (by omega))]; norm_num
  have hCastMul : ((k * 2 ^ j : ℕ) : ℝ) = (k : ℝ) * (2 : ℝ) ^ j := by push_cast; rfl
  have hPow2Cast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_cast
  rw [hPow2Cast, hCastSub, hCastMul] at hLogIter
  have hBound : (2 : ℝ) ^ j * ε ≤ Real.log C - Real.log a0 := by dsimp [ε]; linarith
  have hJlt : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  have hContra : Real.log C - Real.log a0 < (2 : ℝ) ^ j * ε := by
    have h1 := (div_lt_iff₀ hεPos).mp (hj.trans hJlt)
    linarith
  linarith

lemma timeShiftObs_mem_osNullInf (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) {f : PosTimePlaqObsZ4} (hf : f ∈ osNullInf N β hW) :
    timeShiftObs k f ∈ osNullInf N β hW := by
  change osInnerInf N β (timeShiftObs k f) (timeShiftObs k f) = 0
  have hNorm0 : ‖osEmbedInf N β hW f‖ = 0 := by
    have hSq : ‖osEmbedInf N β hW f‖ ^ 2 = 0 := by rw [osEmbedInf_norm_sq, hf]; simp
    exact sq_eq_zero_iff.mp hSq
  have hShiftNorm0 : ‖osEmbedInf N β hW (timeShiftObs k f)‖ = 0 :=
    le_antisymm ((osEmbedInf_timeShift_norm_le N hW k f).trans (by rw [hNorm0, mul_zero])) (norm_nonneg _)
  have hRe0 : (osInnerInf N β (timeShiftObs k f) (timeShiftObs k f)).re = 0 := by
    rw [← osEmbedInf_norm_sq N hW, hShiftNorm0]; simp
  exact Complex.ext hRe0 (osInnerInf_self_im N hW _)

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
