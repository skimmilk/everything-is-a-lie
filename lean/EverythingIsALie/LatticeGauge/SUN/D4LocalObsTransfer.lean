/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4LocalObsOS
import EverythingIsALie.LatticeGauge.SUN.D4OSVacuum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Full Local-Observable OS Transfer Semigroup, 3D Spatial Unitaries & Gauge-Invariant Invariance

Constructs the infinite-volume Osterwalder–Schrader (OS) Euclidean time-transfer semigroup
`localObsTransferOp k` and commuting 3D spatial translation unitary group `localObsSpatialShift a`
on the ENTIRE local-observable OS Hilbert space `LocalObsOSHilbert` (and proves both preserve the
closed gauge-invariant subspace `GaugeInvOSHilbert`) in coupled 4D pure `SU(N)` Yang–Mills lattice
gauge theory for all `N : ℕ` throughout `SUND4Gap.InGapWindow β`:

1. **Positive-Time Shifts & Iterated OS Cauchy–Schwarz:** Defines `posTimeShiftObs k` and
   `posSpatialShiftObs a` on `PosLocalLinkObs N` (preserving `PosGaugeInvLocalObs N`), proves
   exact OS symmetry (`localObsOSInner_timeShift_left_eq_right`) and spatial isometry
   (`localObsOSInner_spatialShift_isometry`), and eliminates the support-dependent cluster
   prefactor via iterated OS Cauchy–Schwarz to prove
   `‖localObsEmbed (T_k (subVac F))‖ ≤ e⁻ᵏ ‖localObsEmbed (subVac F)‖` and `‖T_k F‖ ≤ ‖F‖`.
2. **Bounded Self-Adjoint Transfer Semigroup & 3D Spatial Unitaries:** Extends `T_k` and `U_a`
   to `LocalObsOSHilbert`, proving `T_0 = 1`, `T_{k₁+k₂} = T_{k₁} ∘L T_{k₂}`, `T_k = T_1^k`,
   `T_k† = T_k`, `T_{2k} ≥ 0`, `‖T_k‖ = 1`, `T_k Ω = U_a Ω = Ω`, `U_a T_k = T_k U_a`, and
   exact preservation of `GaugeInvOSHilbert`.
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
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 PlaqZ4)
noncomputable section

/-! ### 1. Positive-Time Shifts, Reflection Equivariance & OS Symmetry / Isometry -/

private lemma timeReflectLink_shiftTime (k : ℤ) (e : LinkZ4) :
    timeReflectLink (shiftLinkZ4 (timeShiftVec k) e) =
      shiftLinkZ4 (timeShiftVec (-k)) (timeReflectLink e) := by
  rcases e with ⟨μ, v⟩; by_cases h : μ = 3
  · subst h; simp only [shiftLinkZ4, timeReflectLink, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases h3 : ρ = 3
    · subst h3; simp only [Function.update_self, shiftSiteZ4, timeShiftVec, ↓reduceIte]; ring
    · simp only [Function.update_of_ne h3, shiftSiteZ4, timeShiftVec, h3, ↓reduceIte]
  · simp only [shiftLinkZ4, timeReflectLink, h, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases h3 : ρ = 3
    · subst h3; simp only [timeReflectSite, Function.update_self, shiftSiteZ4, timeShiftVec, ↓reduceIte]; ring
    · simp only [timeReflectSite, Function.update_of_ne h3, shiftSiteZ4, timeShiftVec, h3, ↓reduceIte]

private lemma timeReflectLink_shiftSpatial (a : Fin 3 → ℤ) (e : LinkZ4) :
    timeReflectLink (shiftLinkZ4 (spatialShiftVec a) e) =
      shiftLinkZ4 (spatialShiftVec a) (timeReflectLink e) := by
  rcases e with ⟨μ, v⟩; by_cases h : μ = 3
  · subst h; simp only [shiftLinkZ4, timeReflectLink, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases h3 : ρ = 3
    · subst h3; simp [Function.update_self, shiftSiteZ4, spatialShiftVec]
    · simp only [Function.update_of_ne h3, shiftSiteZ4]
  · simp only [shiftLinkZ4, timeReflectLink, h, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases h3 : ρ = 3
    · subst h3; simp [timeReflectSite, Function.update_self, shiftSiteZ4, spatialShiftVec]
    · simp only [timeReflectSite, Function.update_of_ne h3, shiftSiteZ4]

private lemma osReflectObs_shiftTime {N : ℕ} (k : ℤ) (F : LocalLinkObs N) :
    osReflectObs (shiftLocalLinkObs (timeShiftVec k) F) =
      shiftLocalLinkObs (timeShiftVec (-k)) (osReflectObs F) := by
  apply Subtype.ext; funext U
  simp only [osReflectObs_apply, shiftLocalLinkObs_apply]
  exact congrArg (starRingEnd ℂ) (congrArg F.1 (funext fun e => by
    simp only [timeReflectConfig]; rw [timeReflectLink_shiftTime]; rfl))

private lemma osReflectObs_shiftSpatial {N : ℕ} (a : Fin 3 → ℤ) (F : LocalLinkObs N) :
    osReflectObs (shiftLocalLinkObs (spatialShiftVec a) F) =
      shiftLocalLinkObs (spatialShiftVec a) (osReflectObs F) := by
  apply Subtype.ext; funext U
  simp only [osReflectObs_apply, shiftLocalLinkObs_apply]
  exact congrArg (starRingEnd ℂ) (congrArg F.1 (funext fun e => by
    simp only [timeReflectConfig]; rw [timeReflectLink_shiftSpatial]; rfl))

/-- Forward Euclidean time shift `t ↦ t + k` on `PosLocalLinkObs N`. -/
def posTimeShiftObs (N : ℕ) (k : ℕ) : PosLocalLinkObs N →ₗ[ℂ] PosLocalLinkObs N where
  toFun F := ⟨shiftLocalLinkObs (timeShiftVec (k : ℤ)) F.toObs, by
    classical
    rcases F.isPos with ⟨E, hPos, hS⟩
    refine ⟨E.image (shiftLinkZ4 (timeShiftVec (k : ℤ))), fun e he => ?_, shiftLocalLinkObs_supportedOn _ hS⟩
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    have h0 : 0 ≤ e₀.2 3 := hPos e₀ he₀
    change 0 ≤ e₀.2 3 + (if (3 : Fin 4) = 3 then (k : ℤ) else 0)
    simp only [↓reduceIte]; omega⟩
  map_add' _ _ := PosLocalLinkObs.ext (shiftLocalLinkObs_add _ _ _)
  map_smul' _ _ := PosLocalLinkObs.ext (shiftLocalLinkObs_smul _ _ _)

/-- 3D spatial translation `x ↦ x + a` on `PosLocalLinkObs N`. -/
def posSpatialShiftObs (N : ℕ) (a : Fin 3 → ℤ) : PosLocalLinkObs N →ₗ[ℂ] PosLocalLinkObs N where
  toFun F := ⟨shiftLocalLinkObs (spatialShiftVec a) F.toObs, by
    classical
    rcases F.isPos with ⟨E, hPos, hS⟩
    refine ⟨E.image (shiftLinkZ4 (spatialShiftVec a)), fun e he => ?_, shiftLocalLinkObs_supportedOn _ hS⟩
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    have h0 : 0 ≤ e₀.2 3 := hPos e₀ he₀
    change 0 ≤ e₀.2 3 + spatialShiftVec a 3
    simpa [spatialShiftVec] using h0⟩
  map_add' _ _ := PosLocalLinkObs.ext (shiftLocalLinkObs_add _ _ _)
  map_smul' _ _ := PosLocalLinkObs.ext (shiftLocalLinkObs_smul _ _ _)

@[simp] lemma posTimeShiftObs_toObs (N k : ℕ) (F : PosLocalLinkObs N) :
    (posTimeShiftObs N k F).toObs = shiftLocalLinkObs (timeShiftVec (k : ℤ)) F.toObs := rfl
@[simp] lemma posSpatialShiftObs_toObs (N : ℕ) (a : Fin 3 → ℤ) (F : PosLocalLinkObs N) :
    (posSpatialShiftObs N a F).toObs = shiftLocalLinkObs (spatialShiftVec a) F.toObs := rfl
@[simp] lemma posTimeShiftObs_one (N k : ℕ) : posTimeShiftObs N k 1 = 1 :=
  PosLocalLinkObs.ext (shiftLocalLinkObs_one _)
@[simp] lemma posSpatialShiftObs_one (N : ℕ) (a : Fin 3 → ℤ) : posSpatialShiftObs N a 1 = 1 :=
  PosLocalLinkObs.ext (shiftLocalLinkObs_one _)

lemma posTimeShiftObs_zero (N : ℕ) (F : PosLocalLinkObs N) : posTimeShiftObs N 0 F = F :=
  PosLocalLinkObs.ext (by simp [posTimeShiftObs_toObs, timeShiftVec_zero])

lemma posTimeShiftObs_add (N k₁ k₂ : ℕ) (F : PosLocalLinkObs N) :
    posTimeShiftObs N (k₁ + k₂) F = posTimeShiftObs N k₁ (posTimeShiftObs N k₂ F) :=
  PosLocalLinkObs.ext (by
    simp only [posTimeShiftObs_toObs, shiftLocalLinkObs_add_vec, timeShiftVec_add, Nat.cast_add])

lemma posSpatialShiftObs_zero (N : ℕ) (F : PosLocalLinkObs N) : posSpatialShiftObs N 0 F = F :=
  PosLocalLinkObs.ext (by
    have h0 : spatialShiftVec 0 = 0 := funext fun μ => by unfold spatialShiftVec; split_ifs <;> rfl
    simp [posSpatialShiftObs_toObs, h0])

lemma posSpatialShiftObs_add (N : ℕ) (a b : Fin 3 → ℤ) (F : PosLocalLinkObs N) :
    posSpatialShiftObs N (a + b) F = posSpatialShiftObs N a (posSpatialShiftObs N b F) :=
  PosLocalLinkObs.ext (by
    simp only [posSpatialShiftObs_toObs, shiftLocalLinkObs_add_vec]
    congr 1; funext μ; unfold spatialShiftVec; split_ifs <;> simp)

lemma posSpatialShiftObs_comm_time (N : ℕ) (a : Fin 3 → ℤ) (k : ℕ) (F : PosLocalLinkObs N) :
    posSpatialShiftObs N a (posTimeShiftObs N k F) = posTimeShiftObs N k (posSpatialShiftObs N a F) :=
  PosLocalLinkObs.ext (by
    simp only [posSpatialShiftObs_toObs, posTimeShiftObs_toObs, shiftLocalLinkObs_add_vec]
    congr 1; funext μ; ring)

lemma posTimeShiftObs_mem_gaugeInv (N k : ℕ) {F : PosLocalLinkObs N} (hG : F ∈ PosGaugeInvLocalObs N) :
    posTimeShiftObs N k F ∈ PosGaugeInvLocalObs N := shiftLocalLinkObs_gauge_invariant _ hG

lemma posSpatialShiftObs_mem_gaugeInv (N : ℕ) (a : Fin 3 → ℤ) {F : PosLocalLinkObs N} (hG : F ∈ PosGaugeInvLocalObs N) :
    posSpatialShiftObs N a F ∈ PosGaugeInvLocalObs N := shiftLocalLinkObs_gauge_invariant _ hG

/-- **Exact Time-Shift Symmetry on `localObsOSInner`.** -/
theorem localObsOSInner_timeShift_left_eq_right (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (F G : PosLocalLinkObs N) :
    localObsOSInner N β (posTimeShiftObs N k F) G = localObsOSInner N β F (posTimeShiftObs N k G) := by
  unfold localObsOSInner
  rw [← localLinkExpectInfSUN_translate N (timeShiftVec (k : ℤ)) _ hW, shiftLocalLinkObs_mul]
  simp only [posTimeShiftObs_toObs, osReflectObs_shiftTime, shiftLocalLinkObs_add_vec,
    timeShiftVec_add, add_neg_cancel, timeShiftVec_zero, shiftLocalLinkObs_zero_vec]

/-- **Exact 3D Spatial-Translation Isometry on `localObsOSInner`.** -/
theorem localObsOSInner_spatialShift_isometry (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (F G : PosLocalLinkObs N) :
    localObsOSInner N β (posSpatialShiftObs N a F) (posSpatialShiftObs N a G) = localObsOSInner N β F G := by
  unfold localObsOSInner
  simp only [posSpatialShiftObs_toObs, osReflectObs_shiftSpatial, ← shiftLocalLinkObs_mul]
  exact localLinkExpectInfSUN_translate N (spatialShiftVec a) _ hW

lemma posTimeShiftObs_subVac (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) (F : PosLocalLinkObs N) :
    posTimeShiftObs N k (localObsSubVac N β F) = localObsSubVac N β (posTimeShiftObs N k F) := by
  unfold localObsSubVac
  rw [map_sub, map_smul, posTimeShiftObs_one, posTimeShiftObs_toObs, localLinkExpectInfSUN_translate N _ _ hW]

lemma posSpatialShiftObs_subVac (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) (F : PosLocalLinkObs N) :
    posSpatialShiftObs N a (localObsSubVac N β F) = localObsSubVac N β (posSpatialShiftObs N a F) := by
  unfold localObsSubVac
  rw [map_sub, map_smul, posSpatialShiftObs_one, posSpatialShiftObs_toObs, localLinkExpectInfSUN_translate N _ _ hW]

/-! ### 2. Iterated OS Cauchy–Schwarz & Prefactor Elimination on `PosLocalLinkObs N` -/

private lemma localObsEmbed_timeShift_sq_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (m : ℕ) (G : PosLocalLinkObs N) :
    ‖localObsEmbed N β hW (posTimeShiftObs N m G)‖ ^ 2 ≤
      ‖localObsEmbed N β hW G‖ * ‖localObsEmbed N β hW (posTimeShiftObs N (2 * m) G)‖ := by
  have hSym : localObsOSInner N β (posTimeShiftObs N m G) (posTimeShiftObs N m G) =
      localObsOSInner N β G (posTimeShiftObs N (2 * m) G) := by
    rw [localObsOSInner_timeShift_left_eq_right N hW m G (posTimeShiftObs N m G), ← posTimeShiftObs_add, two_mul]
  rw [localObsEmbed_norm_sq, hSym]
  exact (Complex.re_le_norm _).trans (by rw [← localObsEmbed_inner N hW]; exact norm_inner_le_norm _ _)

private lemma localObsEmbed_timeShift_pow_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k j : ℕ) (G : PosLocalLinkObs N) :
    ‖localObsEmbed N β hW (posTimeShiftObs N k G)‖ ^ (2 ^ j) ≤
      ‖localObsEmbed N β hW G‖ ^ (2 ^ j - 1) * ‖localObsEmbed N β hW (posTimeShiftObs N (k * 2 ^ j) G)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    have hExp : 2 * (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := by omega
    have hSq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    have hStep := localObsEmbed_timeShift_sq_le N hW (k * 2 ^ j) G
    rw [show 2 * (k * 2 ^ j) = k * 2 ^ (j + 1) by ring] at hStep
    calc ‖localObsEmbed N β hW (posTimeShiftObs N k G)‖ ^ (2 ^ (j + 1))
        = (‖localObsEmbed N β hW (posTimeShiftObs N k G)‖ ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (‖localObsEmbed N β hW G‖ ^ (2 ^ j - 1) * ‖localObsEmbed N β hW (posTimeShiftObs N (k * 2 ^ j) G)‖) ^ 2 := hSq
      _ = ‖localObsEmbed N β hW G‖ ^ (2 * (2 ^ j - 1)) * ‖localObsEmbed N β hW (posTimeShiftObs N (k * 2 ^ j) G)‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ j - 1) 2]
      _ ≤ ‖localObsEmbed N β hW G‖ ^ (2 * (2 ^ j - 1)) *
            (‖localObsEmbed N β hW G‖ * ‖localObsEmbed N β hW (posTimeShiftObs N (k * 2 ^ (j + 1)) G)‖) :=
          mul_le_mul_of_nonneg_left hStep (pow_nonneg (norm_nonneg _) _)
      _ = ‖localObsEmbed N β hW G‖ ^ (2 ^ (j + 1) - 1) * ‖localObsEmbed N β hW (posTimeShiftObs N (k * 2 ^ (j + 1)) G)‖ := by
          rw [← mul_assoc, ← pow_succ, hExp]

private lemma linkSetTimeDistZ4_reflect_shiftTime_ge (t : ℕ) {E : Finset LinkZ4} (hNe : E.Nonempty)
    (hPos : ∀ e ∈ E, isPosTimeLinkZ4 e) :
    2 * t ≤ linkSetTimeDistZ4 (by classical exact E.image timeReflectLink)
      (by classical exact E.image (shiftLinkZ4 (timeShiftVec ((2 * t : ℕ) : ℤ)))) := by
  classical
  have h1 : (E.image timeReflectLink).Nonempty := hNe.image _
  have h2 : (E.image (shiftLinkZ4 (timeShiftVec ((2 * t : ℕ) : ℤ)))).Nonempty := hNe.image _
  unfold linkSetTimeDistZ4; rw [dif_pos ⟨h1, h2⟩, Finset.le_inf'_iff]
  rintro ⟨e₁, e₂⟩ hmem; rcases Finset.mem_product.mp hmem with ⟨he₁, he₂⟩
  rcases Finset.mem_image.mp he₁ with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp he₂ with ⟨b, hb, rfl⟩
  have ha0 : 0 ≤ a.2 3 := hPos a ha; have hb0 : 0 ≤ b.2 3 := hPos b hb
  have hRefLe : (timeReflectLink a).2 3 ≤ 0 := by
    unfold timeReflectLink; split_ifs <;> simp [timeReflectSite] <;> omega
  have hShGe : (2 * t : ℤ) ≤ (shiftLinkZ4 (timeShiftVec ((2 * t : ℕ) : ℤ)) b).2 3 := by
    change (2 * t : ℤ) ≤ b.2 3 + (if (3 : Fin 4) = 3 then ((2 * t : ℕ) : ℤ) else 0)
    simp only [↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]; omega
  unfold linkTimeDistZ4; dsimp only; omega

private lemma localObsEmbed_timeShift_subVac_exp_bound (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (F : PosLocalLinkObs N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ,
      ‖localObsEmbed N β hW (posTimeShiftObs N t (localObsSubVac N β F))‖ ^ 2 ≤ K * Real.exp (-2 * (t : ℝ)) := by
  classical
  rcases F.isPos with ⟨E, hPos, hE⟩
  by_cases hNe : E.Nonempty
  · let K : ℝ := 4 * (osReflectObs F.toObs).bound * F.toObs.bound * SUND4Gap.multiPlaqGapPrefactor E.card E.card
    have hK : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (osReflectObs F.toObs).bound_pos.le)
      F.toObs.bound_pos.le) (SUND4Gap.multiPlaqGapPrefactor_pos _ _).le
    refine ⟨K, hK, fun t => ?_⟩
    have hSym : localObsOSInner N β (posTimeShiftObs N t (localObsSubVac N β F)) (posTimeShiftObs N t (localObsSubVac N β F)) =
        localObsOSInner N β (localObsSubVac N β F) (localObsSubVac N β (posTimeShiftObs N (2 * t) F)) := by
      rw [localObsOSInner_timeShift_left_eq_right N hW t _ _, ← posTimeShiftObs_add, two_mul, posTimeShiftObs_subVac N hW]
    rw [localObsEmbed_norm_sq, hSym, localObsOSInner_subVac N hW]
    refine (Complex.re_le_norm _).trans ?_
    have hDec := localLinkConnInfSUN_time_exp_decay N hW (osReflectObs_supportedOn hE)
      (shiftLocalLinkObs_supportedOn (timeShiftVec ((2 * t : ℕ) : ℤ)) hE)
    have hBoundEq : (shiftLocalLinkObs (timeShiftVec ((2 * t : ℕ) : ℤ)) F.toObs).bound ≤ F.toObs.bound := by
      unfold LocalLinkObs.bound; refine max_le (le_max_left _ _) ?_
      have hNonempty : (Set.range fun u : { e : LinkZ4 // e ∈ (shiftLocalLinkObs (timeShiftVec ((2 * t : ℕ) : ℤ)) F.toObs).supp } → CompactSU N =>
          ‖(shiftLocalLinkObs (timeShiftVec ((2 * t : ℕ) : ℤ)) F.toObs).1 (extendByOneSUN u)‖).Nonempty := ⟨_, ⟨fun _ => 1, rfl⟩⟩
      exact (csSup_le hNonempty fun _ ⟨u, hu⟩ => hu ▸ F.toObs.norm_le_bound _).trans le_rfl
    have hCard1 : (E.image timeReflectLink).card = E.card := Finset.card_image_of_injective E timeReflectLink_injective
    have hCard2 : (E.image (shiftLinkZ4 (timeShiftVec ((2 * t : ℕ) : ℤ)))).card = E.card :=
      Finset.card_image_of_injective E (shiftLinkZ4_injective _)
    have hDist : (2 * t : ℝ) ≤ (linkSetTimeDistZ4 (E.image timeReflectLink)
        (E.image (shiftLinkZ4 (timeShiftVec ((2 * t : ℕ) : ℤ)))) : ℝ) := by
      exact_mod_cast linkSetTimeDistZ4_reflect_shiftTime_ge t hNe hPos
    rw [hCard1, hCard2] at hDec
    have hStep1 : 4 * (osReflectObs F.toObs).bound * (shiftLocalLinkObs (timeShiftVec ((2 * t : ℕ) : ℤ)) F.toObs).bound *
        SUND4Gap.multiPlaqGapPrefactor E.card E.card ≤ K := by
      dsimp only [K]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBoundEq
        (mul_nonneg (by norm_num) (osReflectObs F.toObs).bound_pos.le))
        (SUND4Gap.multiPlaqGapPrefactor_pos _ _).le
    exact hDec.trans (mul_le_mul hStep1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) hK)
  · rw [Finset.not_nonempty_iff_eq_empty] at hNe; subst hNe
    let c : ℂ := F.toObs.1 (fun _ => 1)
    have hConst : F.toObs = c • (1 : LocalLinkObs N) := by
      apply Subtype.ext; funext U; change F.toObs.1 U = c * 1; rw [mul_one]
      exact hE U (fun _ => 1) fun _ h => absurd h (Finset.notMem_empty _)
    have hSub0 : localObsSubVac N β F = 0 := PosLocalLinkObs.ext (by
      unfold localObsSubVac; rw [PosLocalLinkObs.sub_toObs, PosLocalLinkObs.smul_toObs, PosLocalLinkObs.one_toObs,
        hConst, localLinkExpectInfSUN_smul N hW, localLinkExpectInfSUN_one N hW, mul_one, sub_self]; rfl)
    refine ⟨0, le_rfl, fun t => by rw [hSub0, map_zero, map_zero, norm_zero]; simp⟩

/-- **Sharp Prefactor-Free Contraction on ALL Vacuum-Subtracted Local Observables:**
iterated OS Cauchy–Schwarz eliminates the support-dependent prefactor completely, proving
`‖localObsEmbed (T_k (subVac F))‖ ≤ e⁻ᵏ ‖localObsEmbed (subVac F)‖` for EVERY `F : PosLocalLinkObs N`. -/
theorem localObsEmbed_timeShift_subVac_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (F : PosLocalLinkObs N) :
    ‖localObsEmbed N β hW (posTimeShiftObs N k (localObsSubVac N β F))‖ ≤
      Real.exp (-(k : ℝ)) * ‖localObsEmbed N β hW (localObsSubVac N β F)‖ := by
  set G := localObsSubVac N β F
  set a0 := ‖localObsEmbed N β hW G‖; set ak := ‖localObsEmbed N β hW (posTimeShiftObs N k G)‖
  have ha0 : 0 ≤ a0 := norm_nonneg _; have hak : 0 ≤ ak := norm_nonneg _
  by_cases h0 : a0 = 0
  · have hle : ak ^ 2 ≤ 0 := by simpa [a0, ak, h0] using localObsEmbed_timeShift_sq_le N hW k G
    have hak0 : ak = 0 := by nlinarith [sq_nonneg ak]
    simp [hak0, h0]
  have ha0Pos : 0 < a0 := lt_of_le_of_ne ha0 (Ne.symm h0)
  by_contra hlt; push Not at hlt
  have hakPos : 0 < ak := lt_trans (mul_pos (Real.exp_pos _) ha0Pos) hlt
  obtain ⟨K, hK, hExpB⟩ := localObsEmbed_timeShift_subVac_exp_bound N hW F
  let C : ℝ := Real.sqrt K + 1; have hCPos : 0 < C := by positivity
  have hAt : ∀ t : ℕ, ‖localObsEmbed N β hW (posTimeShiftObs N t G)‖ ≤ C * Real.exp (-(t : ℝ)) := fun t => by
    have hSq : ‖localObsEmbed N β hW (posTimeShiftObs N t G)‖ ^ 2 ≤ (Real.sqrt K * Real.exp (-(t : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK, ← Real.exp_nat_mul]
      simpa [show (2 : ℝ) * -(t : ℝ) = -2 * (t : ℝ) by ring] using hExpB t
    have hLe : ‖localObsEmbed N β hW (posTimeShiftObs N t G)‖ ≤ Real.sqrt K * Real.exp (-(t : ℝ)) := by
      nlinarith [norm_nonneg (localObsEmbed N β hW (posTimeShiftObs N t G)),
        mul_nonneg (Real.sqrt_nonneg K) (Real.exp_pos (-(t : ℝ))).le]
    exact hLe.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le)
  have hLogLt : Real.log a0 - (k : ℝ) < Real.log ak := by
    have h1 := Real.log_lt_log (mul_pos (Real.exp_pos _) ha0Pos) hlt
    rw [Real.log_mul (Real.exp_pos _).ne' ha0Pos.ne', Real.log_exp] at h1; linarith
  set ε : ℝ := Real.log ak - (Real.log a0 - (k : ℝ)); have hεPos : 0 < ε := sub_pos.mpr hLogLt
  obtain ⟨j, hj⟩ := exists_nat_gt ((Real.log C - Real.log a0) / ε)
  have hIter := (localObsEmbed_timeShift_pow_le N hW k j G).trans
    (mul_le_mul_of_nonneg_left (hAt (k * 2 ^ j)) (pow_nonneg ha0 _))
  have hLogIter := Real.log_le_log (pow_pos hakPos _) hIter
  rw [Real.log_pow, Real.log_mul (pow_pos ha0Pos _).ne' (mul_pos hCPos (Real.exp_pos _)).ne',
    Real.log_pow, Real.log_mul hCPos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLogIter
  have hCastSub : ((2 ^ j - 1 : ℕ) : ℝ) = (2 : ℝ) ^ j - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow j 2 (by omega))]; norm_num
  have hCastMul : ((k * 2 ^ j : ℕ) : ℝ) = (k : ℝ) * (2 : ℝ) ^ j := by push_cast; rfl
  have hPow2Cast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_cast
  rw [hPow2Cast, hCastSub, hCastMul] at hLogIter
  have hJlt : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  have hContra : Real.log C - Real.log a0 < (2 : ℝ) ^ j * ε := by
    have h1 := (div_lt_iff₀ hεPos).mp (hj.trans hJlt); linarith
  linarith

lemma pythagoras_localObsVacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (v : LocalObsOSHilbert N β hW) :
    ‖v‖ ^ 2 = ‖⟪localObsVacuum N β hW, v⟫_ℂ‖ ^ 2 + ‖v - ⟪localObsVacuum N β hW, v⟫_ℂ • localObsVacuum N β hW‖ ^ 2 := by
  set Ω := localObsVacuum N β hW; set c := ⟪Ω, v⟫_ℂ
  have hOrth : ⟪c • Ω, v - c • Ω⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, localObsVacuum_norm N hW]; simp [c]
  have hPyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • Ω) (v - c • Ω) hOrth
  rw [add_sub_cancel, norm_smul, localObsVacuum_norm N hW, mul_one] at hPyth; simpa [sq] using hPyth

/-- **Uniform Contraction on ALL of `PosLocalLinkObs N`:** `‖T_k F‖ ≤ ‖F‖`. -/
theorem localObsEmbed_timeShift_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) (F : PosLocalLinkObs N) :
    ‖localObsEmbed N β hW (posTimeShiftObs N k F)‖ ≤ ‖localObsEmbed N β hW F‖ := by
  have hExp : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hSub := (localObsEmbed_timeShift_subVac_norm_le N hW k F).trans (mul_le_of_le_one_left (norm_nonneg _) hExp)
  rw [posTimeShiftObs_subVac N hW, localObsEmbed_subVac, localObsEmbed_subVac] at hSub
  have hVacEq : ⟪localObsVacuum N β hW, localObsEmbed N β hW (posTimeShiftObs N k F)⟫_ℂ =
      ⟪localObsVacuum N β hW, localObsEmbed N β hW F⟫_ℂ := by
    rw [inner_localObsVacuum_embed, inner_localObsVacuum_embed, posTimeShiftObs_toObs, localLinkExpectInfSUN_translate N _ _ hW]
  have hSq : ‖localObsEmbed N β hW (posTimeShiftObs N k F)‖ ^ 2 ≤ ‖localObsEmbed N β hW F‖ ^ 2 := by
    rw [pythagoras_localObsVacuum N hW (localObsEmbed N β hW (posTimeShiftObs N k F)),
      pythagoras_localObsVacuum N hW (localObsEmbed N β hW F), hVacEq]; rw [hVacEq] at hSub
    nlinarith [norm_nonneg (localObsEmbed N β hW (posTimeShiftObs N k F) - ⟪localObsVacuum N β hW, localObsEmbed N β hW F⟫_ℂ • localObsVacuum N β hW),
      norm_nonneg (localObsEmbed N β hW F - ⟪localObsVacuum N β hW, localObsEmbed N β hW F⟫_ℂ • localObsVacuum N β hW)]
  nlinarith [norm_nonneg (localObsEmbed N β hW (posTimeShiftObs N k F)), norm_nonneg (localObsEmbed N β hW F)]

private lemma posTimeShiftObs_mem_null (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ)
    {F : PosLocalLinkObs N} (hF : F ∈ localObsNullInf N β hW) : posTimeShiftObs N k F ∈ localObsNullInf N β hW := by
  change localObsOSInner N β (posTimeShiftObs N k F) (posTimeShiftObs N k F) = 0
  have h0 : ‖localObsEmbed N β hW F‖ = 0 := sq_eq_zero_iff.mp (by rw [localObsEmbed_norm_sq, hF]; simp)
  have h1 : ‖localObsEmbed N β hW (posTimeShiftObs N k F)‖ = 0 :=
    le_antisymm ((localObsEmbed_timeShift_norm_le N hW k F).trans h0.le) (norm_nonneg _)
  exact Complex.ext (by rw [← localObsEmbed_norm_sq N hW, h1]; simp) (os_reflection_positivity_localObs_inf N hW _).2

/-! ### 3. Bounded Self-Adjoint Transfer Semigroup `localObsTransferOp` & 3D Unitaries `localObsSpatialShift` -/

private def preLocalObsTransferLinear (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    LocalObsOSPreHilbert N β hW →ₗ[ℂ] LocalObsOSPreHilbert N β hW :=
  (localObsNullInf N β hW).liftQ ((localObsPreEmbed N β hW).comp (posTimeShiftObs N k)) fun _ hF =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (localObsNullInf N β hW)).mpr (posTimeShiftObs_mem_null N hW k hF))

private lemma preLocalObsTransferLinear_norm_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (k : ℕ) (u : LocalObsOSPreHilbert N β hW) : ‖preLocalObsTransferLinear N hW k u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]; rcases Submodule.Quotient.mk_surjective _ u with ⟨F, rfl⟩
  have hEq : ∀ G : PosLocalLinkObs N, ‖localObsPreEmbed N β hW G‖ = ‖localObsEmbed N β hW G‖ := fun G =>
    ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := LocalObsOSPreHilbert N β hW)).norm_map _).symm
  change ‖localObsPreEmbed N β hW (posTimeShiftObs N k F)‖ ≤ ‖localObsPreEmbed N β hW F‖
  rw [hEq, hEq]; exact localObsEmbed_timeShift_norm_le N hW k F

/-- **Infinite-Volume OS Transfer Semigroup `localObsTransferOp`** on `LocalObsOSHilbert`. -/
def localObsTransferOp (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    LocalObsOSHilbert N β hW →L[ℂ] LocalObsOSHilbert N β hW :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp
    ((preLocalObsTransferLinear N hW k).mkContinuous 1 (preLocalObsTransferLinear_norm_le N hW k))).extend
      (UniformSpace.Completion.toComplL (𝕜 := ℂ))

@[simp] theorem localObsTransferOp_embed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) (F : PosLocalLinkObs N) :
    localObsTransferOp N hW k (localObsEmbed N β hW F) = localObsEmbed N β hW (posTimeShiftObs N k F) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) (localObsPreEmbed N β hW F)

@[simp] theorem localObsTransferOp_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    localObsTransferOp N hW k (localObsVacuum N β hW) = localObsVacuum N β hW := by
  unfold localObsVacuum; rw [localObsTransferOp_embed, posTimeShiftObs_one]

theorem localObsTransferOp_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) : localObsTransferOp N hW 0 = 1 := by
  ext u; refine UniformSpace.Completion.induction_on u (isClosed_eq (localObsTransferOp N hW 0).continuous continuous_id) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩
  change localObsTransferOp N hW 0 (localObsEmbed N β hW F) = localObsEmbed N β hW F
  rw [localObsTransferOp_embed, posTimeShiftObs_zero]

theorem localObsTransferOp_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k₁ k₂ : ℕ) :
    localObsTransferOp N hW (k₁ + k₂) = (localObsTransferOp N hW k₁).comp (localObsTransferOp N hW k₂) := by
  ext u; refine UniformSpace.Completion.induction_on u
    (isClosed_eq (localObsTransferOp N hW (k₁ + k₂)).continuous ((localObsTransferOp N hW k₁).comp (localObsTransferOp N hW k₂)).continuous) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩
  change localObsTransferOp N hW (k₁ + k₂) (localObsEmbed N β hW F) =
    localObsTransferOp N hW k₁ (localObsTransferOp N hW k₂ (localObsEmbed N β hW F))
  rw [localObsTransferOp_embed, localObsTransferOp_embed, localObsTransferOp_embed, posTimeShiftObs_add]

theorem localObsTransferOp_eq_pow (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    localObsTransferOp N hW k = (localObsTransferOp N hW 1) ^ k := by
  induction k with
  | zero => simp [localObsTransferOp_zero]
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_def, ← ih, ← localObsTransferOp_add, add_comm]

theorem localObsTransferOp_inner_left (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ)
    (u v : LocalObsOSHilbert N β hW) : ⟪localObsTransferOp N hW k u, v⟫_ℂ = ⟪u, localObsTransferOp N hW k v⟫_ℂ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq (((localObsTransferOp N hW k).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((localObsTransferOp N hW k).continuous.comp continuous_snd))) fun x y => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩; rcases Submodule.Quotient.mk_surjective _ y with ⟨G, rfl⟩
  change ⟪localObsTransferOp N hW k (localObsEmbed N β hW F), localObsEmbed N β hW G⟫_ℂ =
    ⟪localObsEmbed N β hW F, localObsTransferOp N hW k (localObsEmbed N β hW G)⟫_ℂ
  rw [localObsTransferOp_embed, localObsTransferOp_embed, localObsEmbed_inner, localObsEmbed_inner]
  exact localObsOSInner_timeShift_left_eq_right N hW k F G

theorem localObsTransferOp_isSelfAdjoint (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    IsSelfAdjoint (localObsTransferOp N hW k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (localObsTransferOp_inner_left N hW k)

theorem localObsTransferOp_adjoint (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    ContinuousLinearMap.adjoint (localObsTransferOp N hW k) = localObsTransferOp N hW k :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (localObsTransferOp_isSelfAdjoint N hW k)

theorem localObsTransferOp_even_pos (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ)
    (u : LocalObsOSHilbert N β hW) :
    0 ≤ (⟪u, localObsTransferOp N hW (2 * k) u⟫_ℂ).re ∧ (⟪u, localObsTransferOp N hW (2 * k) u⟫_ℂ).im = 0 := by
  have hEq : ⟪u, localObsTransferOp N hW (2 * k) u⟫_ℂ = ⟪localObsTransferOp N hW k u, localObsTransferOp N hW k u⟫_ℂ := by
    rw [two_mul, localObsTransferOp_add, ContinuousLinearMap.comp_apply, localObsTransferOp_inner_left]
  rw [hEq, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact sq_nonneg _

theorem localObsTransferOp_norm_apply_le (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ)
    (u : LocalObsOSHilbert N β hW) : ‖localObsTransferOp N hW k u‖ ≤ ‖u‖ := by
  refine UniformSpace.Completion.induction_on u (isClosed_le (localObsTransferOp N hW k).continuous.norm continuous_norm) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩
  change ‖localObsTransferOp N hW k (localObsEmbed N β hW F)‖ ≤ ‖localObsEmbed N β hW F‖
  rw [localObsTransferOp_embed]; exact localObsEmbed_timeShift_norm_le N hW k F

theorem localObsTransferOp_norm_eq_one (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ) :
    ‖localObsTransferOp N hW k‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact localObsTransferOp_norm_apply_le N hW k v) ?_
  have h1 := ContinuousLinearMap.le_opNorm (localObsTransferOp N hW k) (localObsVacuum N β hW)
  rwa [localObsTransferOp_vacuum, localObsVacuum_norm, mul_one] at h1

private def preLocalObsSpatialLinear (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    LocalObsOSPreHilbert N β hW →ₗ[ℂ] LocalObsOSPreHilbert N β hW :=
  (localObsNullInf N β hW).liftQ ((localObsPreEmbed N β hW).comp (posSpatialShiftObs N a)) fun F hF =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (localObsNullInf N β hW)).mpr (by
      change localObsOSInner N β (posSpatialShiftObs N a F) (posSpatialShiftObs N a F) = 0
      rw [localObsOSInner_spatialShift_isometry N hW a F F]; exact hF))

private lemma preLocalObsSpatialLinear_norm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (u : LocalObsOSPreHilbert N β hW) : ‖preLocalObsSpatialLinear N hW a u‖ = ‖u‖ := by
  rcases Submodule.Quotient.mk_surjective _ u with ⟨F, rfl⟩
  have hEq : ∀ G : PosLocalLinkObs N, ‖localObsPreEmbed N β hW G‖ ^ 2 = (localObsOSInner N β G G).re := fun G => by
    rw [← localObsEmbed_norm_sq N hW G]
    exact congrArg (· ^ 2) ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := LocalObsOSPreHilbert N β hW)).norm_map _).symm
  have hSq : ‖preLocalObsSpatialLinear N hW a (localObsPreEmbed N β hW F)‖ ^ 2 = ‖localObsPreEmbed N β hW F‖ ^ 2 := by
    change ‖localObsPreEmbed N β hW (posSpatialShiftObs N a F)‖ ^ 2 = ‖localObsPreEmbed N β hW F‖ ^ 2
    rw [hEq, hEq, localObsOSInner_spatialShift_isometry N hW a F F]
  change ‖preLocalObsSpatialLinear N hW a (localObsPreEmbed N β hW F)‖ = ‖localObsPreEmbed N β hW F‖
  nlinarith [norm_nonneg (preLocalObsSpatialLinear N hW a (localObsPreEmbed N β hW F)), norm_nonneg (localObsPreEmbed N β hW F)]

private def localObsSpatialShiftCLM (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    LocalObsOSHilbert N β hW →L[ℂ] LocalObsOSHilbert N β hW :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp ((preLocalObsSpatialLinear N hW a).mkContinuous 1
    (fun u => by rw [one_mul, preLocalObsSpatialLinear_norm]))).extend (UniformSpace.Completion.toComplL (𝕜 := ℂ))

private lemma localObsSpatialShiftCLM_embed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) (F : PosLocalLinkObs N) :
    localObsSpatialShiftCLM N hW a (localObsEmbed N β hW F) = localObsEmbed N β hW (posSpatialShiftObs N a F) :=
  ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) (localObsPreEmbed N β hW F)

private lemma localObsSpatialShiftCLM_norm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) (u : LocalObsOSHilbert N β hW) :
    ‖localObsSpatialShiftCLM N hW a u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on u (isClosed_eq (localObsSpatialShiftCLM N hW a).continuous.norm continuous_norm) fun x => ?_
  change ‖localObsSpatialShiftCLM N hW a ((UniformSpace.Completion.toComplL (𝕜 := ℂ)) x)‖ = ‖(x : LocalObsOSHilbert N β hW)‖
  unfold localObsSpatialShiftCLM
  rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe (UniformSpace.Completion.isUniformInducing_coe _) x]
  simp only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL, UniformSpace.Completion.norm_coe, LinearMap.mkContinuous_apply]
  exact preLocalObsSpatialLinear_norm N hW a x

private lemma localObsSpatialShiftCLM_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (u : LocalObsOSHilbert N β hW) :
    localObsSpatialShiftCLM N hW 0 u = u := by
  refine UniformSpace.Completion.induction_on u (isClosed_eq (localObsSpatialShiftCLM N hW 0).continuous continuous_id) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩
  change localObsSpatialShiftCLM N hW 0 (localObsEmbed N β hW F) = localObsEmbed N β hW F
  rw [localObsSpatialShiftCLM_embed, posSpatialShiftObs_zero]

private lemma localObsSpatialShiftCLM_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a b : Fin 3 → ℤ) (u : LocalObsOSHilbert N β hW) :
    localObsSpatialShiftCLM N hW (a + b) u = localObsSpatialShiftCLM N hW a (localObsSpatialShiftCLM N hW b u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (localObsSpatialShiftCLM N hW (a + b)).continuous ((localObsSpatialShiftCLM N hW a).continuous.comp (localObsSpatialShiftCLM N hW b).continuous)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩
  change localObsSpatialShiftCLM N hW (a + b) (localObsEmbed N β hW F) =
    localObsSpatialShiftCLM N hW a (localObsSpatialShiftCLM N hW b (localObsEmbed N β hW F))
  rw [localObsSpatialShiftCLM_embed, localObsSpatialShiftCLM_embed, localObsSpatialShiftCLM_embed, posSpatialShiftObs_add]

/-- **3D Spatial Translation Unitary Group `localObsSpatialShift`** on `LocalObsOSHilbert`. -/
def localObsSpatialShift (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    LocalObsOSHilbert N β hW ≃ₗᵢ[ℂ] LocalObsOSHilbert N β hW where
  toLinearEquiv :=
    { toFun := localObsSpatialShiftCLM N hW a, invFun := localObsSpatialShiftCLM N hW (-a)
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun u => by rw [← localObsSpatialShiftCLM_add, neg_add_cancel, localObsSpatialShiftCLM_zero]
      right_inv := fun u => by rw [← localObsSpatialShiftCLM_add, add_neg_cancel, localObsSpatialShiftCLM_zero] }
  norm_map' := localObsSpatialShiftCLM_norm N hW a

@[simp] theorem localObsSpatialShift_embed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) (F : PosLocalLinkObs N) :
    localObsSpatialShift N hW a (localObsEmbed N β hW F) = localObsEmbed N β hW (posSpatialShiftObs N a F) :=
  localObsSpatialShiftCLM_embed N hW a F

@[simp] theorem localObsSpatialShift_vacuum (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ) :
    localObsSpatialShift N hW a (localObsVacuum N β hW) = localObsVacuum N β hW := by
  unfold localObsVacuum; rw [localObsSpatialShift_embed, posSpatialShiftObs_one]

theorem localObsSpatialShift_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    localObsSpatialShift N hW 0 = LinearIsometryEquiv.refl ℂ (LocalObsOSHilbert N β hW) :=
  LinearIsometryEquiv.ext (localObsSpatialShiftCLM_zero N hW)

theorem localObsSpatialShift_add (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a b : Fin 3 → ℤ) (u : LocalObsOSHilbert N β hW) :
    localObsSpatialShift N hW (a + b) u = localObsSpatialShift N hW a (localObsSpatialShift N hW b u) :=
  localObsSpatialShiftCLM_add N hW a b u

theorem localObsSpatialShift_comm_transferOp (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (a : Fin 3 → ℤ) (k : ℕ) (u : LocalObsOSHilbert N β hW) :
    localObsSpatialShift N hW a (localObsTransferOp N hW k u) =
      localObsTransferOp N hW k (localObsSpatialShift N hW a u) := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq ((localObsSpatialShift N hW a).continuous.comp (localObsTransferOp N hW k).continuous)
      ((localObsTransferOp N hW k).continuous.comp (localObsSpatialShift N hW a).continuous)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩
  change localObsSpatialShift N hW a (localObsTransferOp N hW k (localObsEmbed N β hW F)) =
    localObsTransferOp N hW k (localObsSpatialShift N hW a (localObsEmbed N β hW F))
  rw [localObsTransferOp_embed, localObsSpatialShift_embed, localObsSpatialShift_embed,
    localObsTransferOp_embed, posSpatialShiftObs_comm_time]

/-- **Gauge-Invariant Subspace Invariance under `localObsTransferOp k`.** -/
theorem localObsTransferOp_mem_gaugeInv (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (k : ℕ)
    {v : LocalObsOSHilbert N β hW} (hv : v ∈ GaugeInvOSHilbert N β hW) :
    localObsTransferOp N hW k v ∈ GaugeInvOSHilbert N β hW := by
  have hPre : ((PosGaugeInvLocalObs N).toSubmodule.map (localObsEmbed N β hW) : Set _) ⊆
      (localObsTransferOp N hW k) ⁻¹' (GaugeInvOSHilbert N β hW : Set _) := by
    rintro _ ⟨F, hF, rfl⟩
    change localObsTransferOp N hW k (localObsEmbed N β hW F) ∈ GaugeInvOSHilbert N β hW
    rw [localObsTransferOp_embed]
    exact embed_mem_gaugeInvOSHilbert N hW (posTimeShiftObs_mem_gaugeInv N k hF)
  exact closure_minimal hPre ((isClosed_gaugeInvOSHilbert N hW).preimage (localObsTransferOp N hW k).continuous) hv

/-- **Gauge-Invariant Subspace Invariance under `localObsSpatialShift a`.** -/
theorem localObsSpatialShift_mem_gaugeInv (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (a : Fin 3 → ℤ)
    {v : LocalObsOSHilbert N β hW} (hv : v ∈ GaugeInvOSHilbert N β hW) :
    localObsSpatialShift N hW a v ∈ GaugeInvOSHilbert N β hW := by
  have hPre : ((PosGaugeInvLocalObs N).toSubmodule.map (localObsEmbed N β hW) : Set _) ⊆
      (localObsSpatialShift N hW a) ⁻¹' (GaugeInvOSHilbert N β hW : Set _) := by
    rintro _ ⟨F, hF, rfl⟩
    change localObsSpatialShift N hW a (localObsEmbed N β hW F) ∈ GaugeInvOSHilbert N β hW
    rw [localObsSpatialShift_embed]
    exact embed_mem_gaugeInvOSHilbert N hW (posSpatialShiftObs_mem_gaugeInv N a hF)
  exact closure_minimal hPre ((isClosed_gaugeInvOSHilbert N hW).preimage (localObsSpatialShift N hW a).continuous) hv

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
