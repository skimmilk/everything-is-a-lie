/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4LocalLinkBulk
import EverythingIsALie.LatticeGauge.SUN.D4WilsonLoopAlg

/-!
# Full Local-Observable & Gauge-Invariant OS Hilbert Spaces (`LocalObsOSHilbert`, `GaugeInvOSHilbert`)

Establishes exact finite- and infinite-volume Osterwalder–Schrader (OS) reflection positivity for
the ENTIRE commutative `ℂ`-`∗`-algebra `PosLocalLinkObs N` of positive-time finite-link-support
continuous local observables and its gauge-invariant subalgebra `PosGaugeInvLocalObs N` (containing
ALL positive-time closed Wilson loops of arbitrary shape, ALL products/polynomials of Wilson loops,
and ALL `PlaqPolyObs`) in coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory for all `N ≥ 2`
throughout `SUND4Gap.InGapWindow β`:

1. **Positive-Time Local & Gauge-Invariant Subalgebras (`PosLocalLinkObs`, `PosGaugeInvLocalObs`):**
   Observables supported on `{t ≥ 0}`, containing all positive-time closed Wilson loops
   (`posWilsonLoopObs`, including `bentLoop6Z4` and `loop4D8Z4`) and all `PlaqPolyObs`.
2. **Exact Reflection Invariance & Finite- and Infinite-Volume OS Reflection Positivity:** Proves
   centered-cube and infinite-volume reflection invariance (`localLinkExpectInfSUN_reflect`),
   finite-volume (`os_reflection_positivity_localObs_cube`), and infinite-volume
   (`os_reflection_positivity_localObs_inf`) complex OS reflection positivity.
3. **Complete Complex Hilbert Space `LocalObsOSHilbert` & Closed Subspace `GaugeInvOSHilbert`:**
   Constructs `LocalObsOSHilbert` with dense isometric embedding `localObsEmbed`, closed
   gauge-invariant subspace `GaugeInvOSHilbert`, canonical unit vacuum `localObsVacuum` (`‖Ω‖ = 1`),
   exact vacuum subtraction, and strict non-triviality (`1 / (4 N²) ≤ ‖v‖²`) inside `GaugeInvOSHilbert`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators InnerProductSpace
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.SUND4Bulk Filter Topology MeasureTheory
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox embedSiteZ4 embedLinkZ4 embedLinkZ4_eq embedPlaqZ4 embedPlaqZ4_edges boxPlaqsZ4)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 PlaqZ4 stepZ4 plaqEdgesZ4)
noncomputable section

/-! ### 1. Positive-Time Local & Gauge-Invariant Subalgebras (`PosLocalLinkObs`, `PosGaugeInvLocalObs`) -/

/-- Positive-time ambient link predicate (`0 ≤ e.2 3`), matching `¬ isNegLinkCube` on `centeredBox n`. -/
def isPosTimeLinkZ4 (e : LinkZ4) : Prop := 0 ≤ e.2 3

/-- Predicate that a local observable admits a finite positive-time link support. -/
def IsPosTimeLocalObs {N : ℕ} (F : LocalLinkObs N) : Prop :=
  ∃ E : Finset LinkZ4, (∀ e ∈ E, isPosTimeLinkZ4 e) ∧ F.SupportedOn E

/-- Positive-time (`t ≥ 0`) finite-link-support continuous observables on `ℤ⁴`. -/
structure PosLocalLinkObs (N : ℕ) where
  toObs : LocalLinkObs N
  isPos : IsPosTimeLocalObs toObs

namespace PosLocalLinkObs

@[ext] lemma ext {N : ℕ} {F G : PosLocalLinkObs N} (h : F.toObs = G.toObs) : F = G := by
  cases F; cases G; simp only [mk.injEq]; exact h

instance instZero (N : ℕ) : Zero (PosLocalLinkObs N) :=
  ⟨⟨0, ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), LocalLinkObs.supportedOn_zero ∅⟩⟩⟩
instance instOne (N : ℕ) : One (PosLocalLinkObs N) :=
  ⟨⟨1, ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), LocalLinkObs.supportedOn_one ∅⟩⟩⟩
instance instAdd (N : ℕ) : Add (PosLocalLinkObs N) :=
  ⟨fun F G => ⟨F.toObs + G.toObs, by
    classical rcases F.isPos with ⟨E₁, hP1, hS1⟩; rcases G.isPos with ⟨E₂, hP2, hS2⟩
    exact ⟨E₁ ∪ E₂, fun e he => (Finset.mem_union.mp he).elim (hP1 e) (hP2 e), LocalLinkObs.supportedOn_add hS1 hS2⟩⟩⟩
instance instNeg (N : ℕ) : Neg (PosLocalLinkObs N) :=
  ⟨fun F => ⟨-F.toObs, let ⟨E, hP, hS⟩ := F.isPos; ⟨E, hP, fun U V hUV => congrArg Neg.neg (hS U V hUV)⟩⟩⟩
instance instSub (N : ℕ) : Sub (PosLocalLinkObs N) :=
  ⟨fun F G => ⟨F.toObs - G.toObs, by
    classical rcases F.isPos with ⟨E₁, hP1, hS1⟩; rcases G.isPos with ⟨E₂, hP2, hS2⟩
    exact ⟨E₁ ∪ E₂, fun e he => (Finset.mem_union.mp he).elim (hP1 e) (hP2 e), LocalLinkObs.supportedOn_sub hS1 hS2⟩⟩⟩
instance instMul (N : ℕ) : Mul (PosLocalLinkObs N) :=
  ⟨fun F G => ⟨F.toObs * G.toObs, by
    classical rcases F.isPos with ⟨E₁, hP1, hS1⟩; rcases G.isPos with ⟨E₂, hP2, hS2⟩
    exact ⟨E₁ ∪ E₂, fun e he => (Finset.mem_union.mp he).elim (hP1 e) (hP2 e), LocalLinkObs.supportedOn_mul hS1 hS2⟩⟩⟩
instance instSMul (N : ℕ) : SMul ℂ (PosLocalLinkObs N) :=
  ⟨fun c F => ⟨c • F.toObs, let ⟨E, hP, hS⟩ := F.isPos; ⟨E, hP, LocalLinkObs.supportedOn_smul c hS⟩⟩⟩
instance instStar (N : ℕ) : Star (PosLocalLinkObs N) :=
  ⟨fun F => ⟨star F.toObs, let ⟨E, hP, hS⟩ := F.isPos; ⟨E, hP, LocalLinkObs.supportedOn_star hS⟩⟩⟩

@[simp] lemma zero_toObs {N : ℕ} : (0 : PosLocalLinkObs N).toObs = 0 := rfl
@[simp] lemma one_toObs {N : ℕ} : (1 : PosLocalLinkObs N).toObs = 1 := rfl
@[simp] lemma add_toObs {N : ℕ} (F G : PosLocalLinkObs N) : (F + G).toObs = F.toObs + G.toObs := rfl
@[simp] lemma neg_toObs {N : ℕ} (F : PosLocalLinkObs N) : (-F).toObs = -F.toObs := rfl
@[simp] lemma sub_toObs {N : ℕ} (F G : PosLocalLinkObs N) : (F - G).toObs = F.toObs - G.toObs := rfl
@[simp] lemma mul_toObs {N : ℕ} (F G : PosLocalLinkObs N) : (F * G).toObs = F.toObs * G.toObs := rfl
@[simp] lemma smul_toObs {N : ℕ} (c : ℂ) (F : PosLocalLinkObs N) : (c • F).toObs = c • F.toObs := rfl
@[simp] lemma star_toObs {N : ℕ} (F : PosLocalLinkObs N) : (star F).toObs = star F.toObs := rfl

instance instCommRing (N : ℕ) : CommRing (PosLocalLinkObs N) where
  add_assoc _ _ _ := ext (add_assoc _ _ _); zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  nsmul := nsmulRec; zsmul := zsmulRec; neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _); add_comm _ _ := ext (add_comm _ _)
  mul_assoc _ _ _ := ext (mul_assoc _ _ _); one_mul _ := ext (one_mul _); mul_one _ := ext (mul_one _)
  zero_mul _ := ext (zero_mul _); mul_zero _ := ext (mul_zero _)
  left_distrib _ _ _ := ext (left_distrib _ _ _); right_distrib _ _ _ := ext (right_distrib _ _ _)
  mul_comm _ _ := ext (mul_comm _ _)

instance instModule (N : ℕ) : Module ℂ (PosLocalLinkObs N) where
  one_smul _ := ext (one_smul ℂ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _); zero_smul _ := ext (zero_smul ℂ _)

instance instAlgebra (N : ℕ) : Algebra ℂ (PosLocalLinkObs N) :=
  Algebra.ofModule (fun _ _ _ => ext (smul_mul_assoc _ _ _)) (fun _ _ _ => ext (mul_smul_comm _ _ _))

instance instStarRing (N : ℕ) : StarRing (PosLocalLinkObs N) where
  star_involutive _ := ext (star_star _); star_mul _ _ := ext (by simp [star_mul, mul_comm]); star_add _ _ := ext (star_add _ _)

instance instStarModule (N : ℕ) : StarModule ℂ (PosLocalLinkObs N) where
  star_smul _ _ := ext (star_smul _ _)

end PosLocalLinkObs

/-- Gauge-invariant `∗`-subalgebra of `PosLocalLinkObs N` (containing all positive-time closed
Wilson loops of arbitrary shape, all polynomials/products thereof, and all `PlaqPolyObs`). -/
def PosGaugeInvLocalObs (N : ℕ) : StarSubalgebra ℂ (PosLocalLinkObs N) where
  carrier := { F | IsGaugeInvariantObs F.toObs }
  mul_mem' hF hG g U := congrArg₂ (· * ·) (hF g U) (hG g U)
  one_mem' _ _ := rfl
  add_mem' hF hG g U := congrArg₂ (· + ·) (hF g U) (hG g U)
  zero_mem' _ _ := rfl
  algebraMap_mem' _ _ _ := rfl
  star_mem' hF g U := congrArg (starRingEnd ℂ) (hF g U)

/-- Positive-time closed Wilson loop predicate (`∀ e ∈ γ.links, 0 ≤ e.2 3`). -/
def IsPosTimeLoopZ4 (γ : ClosedLoopZ4) : Prop := ∀ e ∈ γ.links, isPosTimeLinkZ4 e

/-- Every positive-time closed Wilson loop embeds into `PosLocalLinkObs N` and `PosGaugeInvLocalObs N`. -/
def posWilsonLoopObs (N : ℕ) (γ : ClosedLoopZ4) (hγ : IsPosTimeLoopZ4 γ) : PosLocalLinkObs N :=
  ⟨wilsonLoopObs N γ, ⟨γ.links, hγ, wilsonLoopObs_supportedOn N γ⟩⟩

theorem posWilsonLoopObs_mem_gaugeInv (N : ℕ) (γ : ClosedLoopZ4) (hγ : IsPosTimeLoopZ4 γ) :
    posWilsonLoopObs N γ hγ ∈ PosGaugeInvLocalObs N := wilsonLoopObs_gauge_invariant N γ

theorem bentLoop6Z4_isPosTime : IsPosTimeLoopZ4 bentLoop6Z4 := (bentLoop6Z4_props 2).2.1
theorem loop4D8Z4_isPosTime : IsPosTimeLoopZ4 loop4D8Z4 := (loop4D8Z4_props 2).2.1

lemma isPosTimeLinkZ4_of_mem_plaqEdges {p : PosTimePlaqZ4} {e : LinkZ4} (he : e ∈ plaqEdgesZ4 p.1) :
    isPosTimeLinkZ4 e := by
  have hp : 0 ≤ p.1.2 3 := p.2
  simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact hp
  · unfold isPosTimeLinkZ4; by_cases h : (3 : Fin 4) = p.1.1.1.1
    · rw [← h]; simp [stepZ4]; omega
    · simp [stepZ4, h]; exact hp
  · unfold isPosTimeLinkZ4; by_cases h : (3 : Fin 4) = p.1.1.1.2
    · rw [← h]; simp [stepZ4]; omega
    · simp [stepZ4, h]; exact hp
  · exact hp

/-- Positive-time single-plaquette observable inside `PosLocalLinkObs N` and `PosGaugeInvLocalObs N`. -/
def posPlaqLocalObs (N : ℕ) (p : PosTimePlaqZ4) : PosLocalLinkObs N :=
  ⟨plaqLocalObs N p.1, ⟨plaqEdgesZ4 p.1, fun _ he => isPosTimeLinkZ4_of_mem_plaqEdges he, plaqLocalObs_supportedOn N p.1⟩⟩

theorem posPlaqLocalObs_mem_gaugeInv (N : ℕ) (p : PosTimePlaqZ4) :
    posPlaqLocalObs N p ∈ PosGaugeInvLocalObs N := plaqLocalObs_mem_gaugeInv N p.1

/-- Embedding of `PlaqPolyObs` into `PosLocalLinkObs N` (landing inside `PosGaugeInvLocalObs N`). -/
def posPlaqPolyToLocalObs (N : ℕ) : PlaqPolyObs →ₗ[ℂ] PosLocalLinkObs N :=
  Finsupp.linearCombination ℂ (fun M : Multiset PosTimePlaqZ4 => (M.map (posPlaqLocalObs N)).prod)

theorem posPlaqPolyToLocalObs_mem_gaugeInv (N : ℕ) (f : PlaqPolyObs) :
    posPlaqPolyToLocalObs N f ∈ PosGaugeInvLocalObs N := by
  have hMon : ∀ M : Multiset PosTimePlaqZ4, (M.map (posPlaqLocalObs N)).prod ∈ PosGaugeInvLocalObs N := fun M => by
    induction M using Multiset.induction_on with
    | empty => exact one_mem _
    | cons p M ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact mul_mem (posPlaqLocalObs_mem_gaugeInv N p) ih
  change (f.sum fun M c => c • (M.map (posPlaqLocalObs N)).prod) ∈ PosGaugeInvLocalObs N
  exact sum_mem fun M _ => (PosGaugeInvLocalObs N).smul_mem (hMon M) _

/-! ### 2. Centered-Cube Reflection Bridge & Exact Finite- and Infinite-Volume OS Reflection Positivity -/

private lemma embedLinkZ4_refLinkCube {n : ℕ} (e : Link4D (centeredBox n).L) :
    embedLinkZ4 (centeredBox n).lo (refLinkCube e) = timeReflectLink (embedLinkZ4 (centeredBox n).lo e) := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [refLinkCube_3, embedLinkZ4_eq, embedLinkZ4_eq]; simp only [timeReflectLink, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp only [Function.update_self, embedSiteZ4, centeredBox, refTimeBaseCube_3]; have : (v 3).1 < 2 * n := hμ; omega
    · simp only [Function.update_of_ne hρ, embedSiteZ4, refTimeBaseCube_ne v hμ hρ]
  · rw [refLinkCube_sp h3, embedLinkZ4_eq, embedLinkZ4_eq]; simp only [timeReflectLink, h3, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp only [timeReflectSite, Function.update_self, embedSiteZ4, centeredBox, refSiteCube_3]
      have hv := (v 3).2; simp [centeredBox] at hv; omega
    · simp only [timeReflectSite, Function.update_of_ne hρ, embedSiteZ4, refSiteCube_ne v hρ]

private lemma extendBoxSUN_reflectConfigCube {N n : ℕ} (U : Config4D N (centeredBox n).L) {e : LinkZ4}
    (he : ∃ e4 : Link4D (centeredBox n).L, embedLinkZ4 (centeredBox n).lo e4 = e) :
    extendBoxSUN (centeredBox n).lo (reflectConfigCube U) e =
      timeReflectConfig (extendBoxSUN (centeredBox n).lo U) e := by
  rcases he with ⟨e4, rfl⟩
  rw [extendBoxSUN_embedLinkZ4, reflectConfigCube, timeReflectConfig, ← embedLinkZ4_refLinkCube, extendBoxSUN_embedLinkZ4]; rfl

private lemma link_in_box_of_coverPlaq {B : BoxZ4} {E : Finset LinkZ4}
    (hIn : coverPlaqsOfLinks E ⊆ boxPlaqsZ4 B.lo B.L) {e : LinkZ4} (he : e ∈ E) :
    ∃ e4 : Link4D B.L, embedLinkZ4 B.lo e4 = e := by
  classical
  have hp : coverPlaqOfLink e ∈ boxPlaqsZ4 B.lo B.L := hIn (Finset.mem_image_of_mem _ he)
  rcases Finset.mem_map.mp hp with ⟨p4, _, hp4⟩
  have hMem := mem_plaqEdgesZ4_coverPlaqOfLink e
  rw [← hp4, embedPlaqZ4_edges, Finset.mem_map] at hMem
  rcases hMem with ⟨e4, _, he4⟩; exact ⟨e4, he4⟩

private lemma localLinkObs_reflectCube {N n : ℕ} (U : Config4D N (centeredBox n).L)
    {F : LocalLinkObs N} {E : Finset LinkZ4} (hE : F.SupportedOn E)
    (hIn : coverPlaqsOfLinks E ⊆ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) :
    F.1 (extendBoxSUN (centeredBox n).lo (reflectConfigCube U)) =
      (reflectConfigObs F).1 (extendBoxSUN (centeredBox n).lo U) :=
  hE _ _ fun _ he => extendBoxSUN_reflectConfigCube U (link_in_box_of_coverPlaq hIn he)

/-- **Exact Centered-Cube Reflection Invariance** for arbitrary `F : LocalLinkObs N`. -/
theorem localLinkExpectBulkSUN_reflectCube (N n : ℕ) {F : LocalLinkObs N} {E : Finset LinkZ4}
    (hE : F.SupportedOn E) (hIn : coverPlaqsOfLinks E ⊆ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) (β : ℝ) :
    localLinkExpectBulkSUN N (centeredBox n) (reflectConfigObs F) β =
      localLinkExpectBulkSUN N (centeredBox n) F β := by
  unfold localLinkExpectBulkSUN; refine congrArg (· / _) ?_; symm
  rw [← (measurePreserving_reflectConfigCube (N := N) (n := n)).integral_comp'
    (g := fun U => F.1 (extendBoxSUN (centeredBox n).lo U) * (boltzmann4D N β U : ℂ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change F.1 (extendBoxSUN (centeredBox n).lo (reflectConfigCube U)) * (boltzmann4D N β (reflectConfigCube U) : ℂ) = _
  rw [localLinkObs_reflectCube U hE hIn, boltzmann4D_reflectCube]

/-- **Exact Infinite-Volume Time-Reflection Invariance** for EVERY `F : LocalLinkObs N`. -/
theorem localLinkExpectInfSUN_reflect (N : ℕ) (F : LocalLinkObs N) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    localLinkExpectInfSUN N β (reflectConfigObs F) = localLinkExpectInfSUN N β F := by
  obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin (coverPlaqsOfLinks F.supp) 0
  have h1 := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (reflectConfigObs F) hW
  have h2 := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion F hW
  refine tendsto_nhds_unique (h1.congr' (Filter.eventually_atTop.mpr ⟨K, fun n hn => ?_⟩)) h2
  exact localLinkExpectBulkSUN_reflectCube N n F.supportedOn_supp (plaqSet_subset_boxPlaqs_of_margin (hK n hn)) β

theorem localLinkExpectInfSUN_osReflect (N : ℕ) (F : LocalLinkObs N) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    localLinkExpectInfSUN N β (osReflectObs F) = starRingEnd ℂ (localLinkExpectInfSUN N β F) := by
  unfold osReflectObs; rw [localLinkExpectInfSUN_star N hW, localLinkExpectInfSUN_reflect N F hW]

/-- **Exact Finite-Volume Complex OS Reflection Positivity on `centeredBox n`** for EVERY
`F : PosLocalLinkObs N` whose positive-time support lies inside `centeredBox n`. -/
theorem os_reflection_positivity_localObs_cube (N n : ℕ) (F : PosLocalLinkObs N) {E : Finset LinkZ4}
    (hPos : ∀ e ∈ E, isPosTimeLinkZ4 e) (hE : F.toObs.SupportedOn E)
    (hIn : coverPlaqsOfLinks E ⊆ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) (β : ℝ) :
    0 ≤ (localLinkExpectBulkSUN N (centeredBox n) (osReflectObs F.toObs * F.toObs) β).re ∧
    (localLinkExpectBulkSUN N (centeredBox n) (osReflectObs F.toObs * F.toObs) β).im = 0 := by
  have hZpos : 0 < SUND4Coupled.partitionFn4D N (centeredBox n).L β := SUND4Coupled.partitionFn4D_pos N (centeredBox n).L β
  have hRefCont : Continuous (reflectConfigCube (N := N) (n := n)) :=
    continuous_pi fun e => by unfold reflectConfigCube; split_ifs; exact (continuous_apply _).inv; exact continuous_apply _
  have hMergeEq : ∀ u0 uP uM1 uM2,
      F.toObs.1 (extendBoxSUN (centeredBox n).lo (mergeSiteCube u0 uP uM1)) =
        F.toObs.1 (extendBoxSUN (centeredBox n).lo (mergeSiteCube u0 uP uM2)) := fun u0 uP uM1 uM2 =>
    hE _ _ fun e he => by
      obtain ⟨e4, rfl⟩ := link_in_box_of_coverPlaq hIn he
      rw [extendBoxSUN_embedLinkZ4, extendBoxSUN_embedLinkZ4]
      have hge : n ≤ (e4.2.1 3).1 := by
        have h0 : 0 ≤ (embedLinkZ4 (centeredBox n).lo e4).2 3 := hPos _ he
        rcases e4 with ⟨μ, ⟨v, hμ⟩⟩; rw [embedLinkZ4_eq] at h0; simp only [embedSiteZ4, centeredBox] at h0; dsimp only; omega
      unfold mergeSiteCube; by_cases h0 : isZeroLinkCube e4
      · rw [dif_pos h0, dif_pos h0]
      · have hP : isPosLinkCube e4 := by unfold isZeroLinkCube at h0; unfold isPosLinkCube; by_cases h3 : e4.1 = 3 <;> omega
        rw [dif_neg h0, dif_neg h0, dif_pos hP, dif_pos hP]
  let fR : Config4D N (centeredBox n).L → ℝ := fun U => (F.toObs.1 (extendBoxSUN (centeredBox n).lo U)).re
  let fI : Config4D N (centeredBox n).L → ℝ := fun U => (F.toObs.1 (extendBoxSUN (centeredBox n).lo U)).im
  have hfRCont : Continuous fR := Complex.continuous_re.comp (F.toObs.cont_box _ _)
  have hfICont : Continuous fI := Complex.continuous_im.comp (F.toObs.cont_box _ _)
  have hBcont := continuous_boltzmann4D_cube (N := N) (n := n) β
  have hInt : ∀ (g₁ g₂ : Config4D N (centeredBox n).L → ℝ), Continuous g₁ → Continuous g₂ →
      Integrable (fun U => g₁ (reflectConfigCube U) * g₂ U * boltzmann4D N β U) (μConfig4D N (centeredBox n).L) :=
    fun g₁ g₂ hc1 hc2 => (((hc1.comp hRefCont).mul hc2).mul hBcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPosR := site_os_reflection_positivity_cube (N := N) (n := n) (F := fR) β hfRCont
    (fun u0 uP uM1 uM2 => congrArg Complex.re (hMergeEq u0 uP uM1 uM2))
  have hPosI := site_os_reflection_positivity_cube (N := N) (n := n) (F := fI) β hfICont
    (fun u0 uP uM1 uM2 => congrArg Complex.im (hMergeEq u0 uP uM1 uM2))
  obtain ⟨hRe, hIm⟩ := localLinkExpectBulkSUN_re_im (centeredBox n) (osReflectObs F.toObs * F.toObs) β
  have hPtRe : ∀ U : Config4D N (centeredBox n).L,
      ((osReflectObs F.toObs * F.toObs).1 (extendBoxSUN (centeredBox n).lo U)).re * boltzmann4D N β U =
        fR (reflectConfigCube U) * fR U * boltzmann4D N β U + fI (reflectConfigCube U) * fI U * boltzmann4D N β U := fun U => by
    change (starRingEnd ℂ ((reflectConfigObs F.toObs).1 (extendBoxSUN (centeredBox n).lo U)) *
      F.toObs.1 (extendBoxSUN (centeredBox n).lo U)).re * _ = _
    rw [← localLinkObs_reflectCube U hE hIn]; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, fR, fI]; ring
  have hPtIm : ∀ U : Config4D N (centeredBox n).L,
      ((osReflectObs F.toObs * F.toObs).1 (extendBoxSUN (centeredBox n).lo U)).im * boltzmann4D N β U =
        fR (reflectConfigCube U) * fI U * boltzmann4D N β U - fI (reflectConfigCube U) * fR U * boltzmann4D N β U := fun U => by
    change (starRingEnd ℂ ((reflectConfigObs F.toObs).1 (extendBoxSUN (centeredBox n).lo U)) *
      F.toObs.1 (extendBoxSUN (centeredBox n).lo U)).im * _ = _
    rw [← localLinkObs_reflectCube U hE hIn]; simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, fR, fI]; ring
  refine ⟨?_, ?_⟩
  · rw [hRe]; simp_rw [hPtRe]
    rw [integral_add (hInt fR fR hfRCont hfRCont) (hInt fI fI hfICont hfICont)]
    exact div_nonneg (add_nonneg hPosR hPosI) hZpos.le
  · rw [hIm]; simp_rw [hPtIm]
    rw [integral_sub (hInt fR fI hfRCont hfICont) (hInt fI fR hfICont hfRCont)]
    have hSym : ∫ U, fR (reflectConfigCube U) * fI U * boltzmann4D N β U ∂(μConfig4D N (centeredBox n).L) =
        ∫ U, fI (reflectConfigCube U) * fR U * boltzmann4D N β U ∂(μConfig4D N (centeredBox n).L) := by
      rw [← (measurePreserving_reflectConfigCube (N := N) (n := n)).integral_comp'
        (g := fun U => fR (reflectConfigCube U) * fI U * boltzmann4D N β U)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      change fR (reflectConfigCube (reflectConfigCube U)) * fI (reflectConfigCube U) * boltzmann4D N β (reflectConfigCube U) = _
      rw [reflectConfigCube_invol, boltzmann4D_reflectCube, mul_comm (fR U)]
    rw [hSym, sub_self, zero_div]

/-! ### 3. Complete Complex OS Hilbert Space `LocalObsOSHilbert` & Closed Subspace `GaugeInvOSHilbert` -/

/-- Infinite-volume OS sesquilinear pairing `⟪F, G⟫_OS = ⟨(Θ F) · G⟩_∞` on ALL of `PosLocalLinkObs N`. -/
def localObsOSInner (N : ℕ) (β : ℝ) (F G : PosLocalLinkObs N) : ℂ :=
  localLinkExpectInfSUN N β (osReflectObs F.toObs * G.toObs)

lemma localObsOSInner_add_left (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F₁ F₂ G : PosLocalLinkObs N) :
    localObsOSInner N β (F₁ + F₂) G = localObsOSInner N β F₁ G + localObsOSInner N β F₂ G := by
  unfold localObsOSInner; rw [PosLocalLinkObs.add_toObs, osReflectObs_add, add_mul, localLinkExpectInfSUN_add N hW]

lemma localObsOSInner_smul_left (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (c : ℂ) (F G : PosLocalLinkObs N) :
    localObsOSInner N β (c • F) G = starRingEnd ℂ c * localObsOSInner N β F G := by
  unfold localObsOSInner; rw [PosLocalLinkObs.smul_toObs, osReflectObs_smul, smul_mul_assoc, localLinkExpectInfSUN_smul N hW]

lemma localObsOSInner_conj_symm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F G : PosLocalLinkObs N) :
    starRingEnd ℂ (localObsOSInner N β G F) = localObsOSInner N β F G := by
  unfold localObsOSInner
  rw [← localLinkExpectInfSUN_star N hW, star_mul, mul_comm, ← localLinkExpectInfSUN_reflect N _ hW]
  congr 1; unfold osReflectObs
  rw [reflectConfigObs_mul, star_star, reflectConfigObs_invol, reflectConfigObs_star, mul_comm]

lemma localObsOSInner_add_right (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F G₁ G₂ : PosLocalLinkObs N) :
    localObsOSInner N β F (G₁ + G₂) = localObsOSInner N β F G₁ + localObsOSInner N β F G₂ := by
  unfold localObsOSInner; rw [PosLocalLinkObs.add_toObs, mul_add, localLinkExpectInfSUN_add N hW]

lemma localObsOSInner_smul_right (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (c : ℂ) (F G : PosLocalLinkObs N) :
    localObsOSInner N β F (c • G) = c * localObsOSInner N β F G := by
  unfold localObsOSInner; rw [PosLocalLinkObs.smul_toObs, mul_smul_comm, localLinkExpectInfSUN_smul N hW]

/-- **Infinite-Volume OS Reflection Positivity on ALL of `PosLocalLinkObs N`.** -/
theorem os_reflection_positivity_localObs_inf (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (F : PosLocalLinkObs N) :
    0 ≤ (localObsOSInner N β F F).re ∧ (localObsOSInner N β F F).im = 0 := by
  rcases F.isPos with ⟨E, hPos, hE⟩
  obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin (coverPlaqsOfLinks E) 0
  have hLim := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (osReflectObs F.toObs * F.toObs) hW
  refine ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hLim) (Filter.eventually_atTop.mpr ⟨K, fun n hn =>
    (os_reflection_positivity_localObs_cube N n F hPos hE (plaqSet_subset_boxPlaqs_of_margin (hK n hn)) β).1⟩), ?_⟩
  exact tendsto_nhds_unique ((Complex.continuous_im.continuousAt.tendsto.comp hLim).congr'
    (Filter.eventually_atTop.mpr ⟨K, fun n hn =>
      (os_reflection_positivity_localObs_cube N n F hPos hE (plaqSet_subset_boxPlaqs_of_margin (hK n hn)) β).2⟩)) tendsto_const_nhds

theorem localObsOSInner_self_eq_zero_iff_forall (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (F : PosLocalLinkObs N) : localObsOSInner N β F F = 0 ↔ ∀ G : PosLocalLinkObs N, localObsOSInner N β F G = 0 := by
  refine ⟨fun hF G => ?_, fun h => h F⟩; by_contra hne
  set z := localObsOSInner N β F G
  have hz : 0 < z.re ^ 2 + z.im ^ 2 := by
    have : z.re ≠ 0 ∨ z.im ≠ 0 := by by_contra h; push Not at h; exact hne (Complex.ext h.1 h.2)
    rcases this with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg z.re, sq_nonneg z.im]
  let t : ℝ := ((localObsOSInner N β G G).re + 1) / (2 * (z.re ^ 2 + z.im ^ 2))
  have hNonneg := (os_reflection_positivity_localObs_inf N hW (((-t : ℝ) : ℂ) • z • F + G)).1
  have hExp : localObsOSInner N β (((-t : ℝ) : ℂ) • z • F + G) (((-t : ℝ) : ℂ) • z • F + G) =
      (-2 * (t : ℂ)) * (starRingEnd ℂ z * z) + localObsOSInner N β G G := by
    rw [localObsOSInner_add_left N hW, localObsOSInner_add_right N hW, localObsOSInner_add_right N hW,
      localObsOSInner_smul_left N hW, localObsOSInner_smul_left N hW, localObsOSInner_smul_right N hW,
      localObsOSInner_smul_right N hW, hF, localObsOSInner_smul_left N hW, localObsOSInner_smul_left N hW,
      localObsOSInner_smul_right N hW, localObsOSInner_smul_right N hW,
      ← localObsOSInner_conj_symm N hW G F, Complex.conj_ofReal, Complex.ofReal_neg,
      show localObsOSInner N β F G = z from rfl]; ring
  rw [hExp] at hNonneg
  have hRe : ((-2 * (t : ℂ)) * (starRingEnd ℂ z * z) + localObsOSInner N β G G).re =
      -2 * t * (z.re ^ 2 + z.im ^ 2) + (localObsOSInner N β G G).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  rw [hRe] at hNonneg
  have hCancel : 2 * t * (z.re ^ 2 + z.im ^ 2) = (localObsOSInner N β G G).re + 1 := by dsimp [t]; field_simp [hz.ne']
  linarith

/-- Radical / null subspace `{F : PosLocalLinkObs N | localObsOSInner N β F F = 0}`. -/
def localObsNullInf (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : Submodule ℂ (PosLocalLinkObs N) where
  carrier := { F | localObsOSInner N β F F = 0 }
  zero_mem' := by change localLinkExpectInfSUN N β (osReflectObs 0 * 0) = 0; rw [mul_zero, localLinkExpectInfSUN_zero N hW]
  add_mem' := fun {F G} hF hG => by
    change localObsOSInner N β (F + G) (F + G) = 0
    have hFG := (localObsOSInner_self_eq_zero_iff_forall N hW F).mp hF G
    have hGF : localObsOSInner N β G F = 0 := by rw [← localObsOSInner_conj_symm N hW G F, hFG, map_zero]
    rw [localObsOSInner_add_left N hW, localObsOSInner_add_right N hW, localObsOSInner_add_right N hW, hF, hG, hFG, hGF]; ring
  smul_mem' := fun c {F} hF => by
    change localObsOSInner N β (c • F) (c • F) = 0
    rw [localObsOSInner_smul_left N hW, localObsOSInner_smul_right N hW, hF, mul_zero, mul_zero]

@[simp] lemma mem_localObsNullInf_iff (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F : PosLocalLinkObs N) :
    F ∈ localObsNullInf N β hW ↔ localObsOSInner N β F F = 0 := Iff.rfl

/-- Pre-Hilbert space `PosLocalLinkObs N ⧸ localObsNullInf N β hW` with native `InnerProductSpace ℂ`. -/
def LocalObsOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : Type :=
  PosLocalLinkObs N ⧸ localObsNullInf N β hW

instance instAddCommGroupLocalObsOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    AddCommGroup (LocalObsOSPreHilbert N β hW) := inferInstanceAs (AddCommGroup (PosLocalLinkObs N ⧸ localObsNullInf N β hW))
instance instModuleLocalObsOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    Module ℂ (LocalObsOSPreHilbert N β hW) := inferInstanceAs (Module ℂ (PosLocalLinkObs N ⧸ localObsNullInf N β hW))

def localObsPreEmbed (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    PosLocalLinkObs N →ₗ[ℂ] LocalObsOSPreHilbert N β hW := (localObsNullInf N β hW).mkQ

private def localObsOSPreInner (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    LocalObsOSPreHilbert N β hW → LocalObsOSPreHilbert N β hW → ℂ :=
  @Quotient.lift₂ (PosLocalLinkObs N) (PosLocalLinkObs N) ℂ
    (Submodule.quotientRel (localObsNullInf N β hW)) (Submodule.quotientRel (localObsNullInf N β hW))
    (localObsOSInner N β) (by
      intro F₁ G₁ F₂ G₂ hF hG
      have hF' := (localObsOSInner_self_eq_zero_iff_forall N hW (F₁ - F₂)).mp ((Submodule.quotientRel_def _).mp hF) G₁
      have hG' := (localObsOSInner_self_eq_zero_iff_forall N hW (G₁ - G₂)).mp ((Submodule.quotientRel_def _).mp hG) F₂
      have hSubL : ∀ a b c, localObsOSInner N β (a - b) c = localObsOSInner N β a c - localObsOSInner N β b c := fun a b c => by
        rw [show a - b = a + (-1 : ℂ) • b by simp [sub_eq_add_neg],
          localObsOSInner_add_left N hW, localObsOSInner_smul_left N hW]; simp [sub_eq_add_neg]
      rw [hSubL] at hF' hG'
      have hG'' : localObsOSInner N β F₂ G₁ = localObsOSInner N β F₂ G₂ := by
        have h := congrArg (starRingEnd ℂ) (sub_eq_zero.mp hG')
        rwa [localObsOSInner_conj_symm N hW F₂ G₁, localObsOSInner_conj_symm N hW F₂ G₂] at h
      exact (sub_eq_zero.mp hF').trans hG'')

instance instInnerProductSpaceCoreLocalObsOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    InnerProductSpace.Core ℂ (LocalObsOSPreHilbert N β hW) where
  inner := localObsOSPreInner N β hW
  conj_inner_symm u v := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨F, rfl⟩; rcases Submodule.Quotient.mk_surjective _ v with ⟨G, rfl⟩
    exact localObsOSInner_conj_symm N hW F G
  re_inner_nonneg u := by rcases Submodule.Quotient.mk_surjective _ u with ⟨F, rfl⟩; exact (os_reflection_positivity_localObs_inf N hW F).1
  definite u hu := by rcases Submodule.Quotient.mk_surjective _ u with ⟨F, rfl⟩; exact (Submodule.Quotient.mk_eq_zero (localObsNullInf N β hW)).mpr hu
  add_left u v w := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨F, rfl⟩; rcases Submodule.Quotient.mk_surjective _ v with ⟨G, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ w with ⟨H, rfl⟩; exact localObsOSInner_add_left N hW F G H
  smul_left u v r := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨F, rfl⟩; rcases Submodule.Quotient.mk_surjective _ v with ⟨G, rfl⟩
    exact localObsOSInner_smul_left N hW r F G

instance instNormedAddCommGroupLocalObsOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    NormedAddCommGroup (LocalObsOSPreHilbert N β hW) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
instance instInnerProductSpaceLocalObsOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    InnerProductSpace ℂ (LocalObsOSPreHilbert N β hW) := InnerProductSpace.ofCore _

/-- **Complete Full Local-Observable OS Hilbert Space (`LocalObsOSHilbert`):** metric completion
of `LocalObsOSPreHilbert N β hW`, carrying native Mathlib `InnerProductSpace ℂ` and `CompleteSpace`. -/
abbrev LocalObsOSHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : Type :=
  UniformSpace.Completion (LocalObsOSPreHilbert N β hW)

def localObsEmbed (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    PosLocalLinkObs N →ₗ[ℂ] LocalObsOSHilbert N β hW :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := LocalObsOSPreHilbert N β hW)).toLinearMap.comp (localObsPreEmbed N β hW)

@[simp] theorem localObsEmbed_inner (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F G : PosLocalLinkObs N) :
    ⟪localObsEmbed N β hW F, localObsEmbed N β hW G⟫_ℂ = localObsOSInner N β F G := by
  change ⟪UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (localObsPreEmbed N β hW F),
    UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (localObsPreEmbed N β hW G)⟫_ℂ = localObsOSInner N β F G
  rw [LinearIsometry.inner_map_map]; rfl

theorem localObsEmbed_norm_sq (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F : PosLocalLinkObs N) :
    ‖localObsEmbed N β hW F‖ ^ 2 = (localObsOSInner N β F F).re := by
  have h : (⟪localObsEmbed N β hW F, localObsEmbed N β hW F⟫_ℂ).re = ‖localObsEmbed N β hW F‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [← h, localObsEmbed_inner]

theorem denseRange_localObsEmbed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    DenseRange (localObsEmbed N β hW) := by
  have hEq : Set.range (localObsEmbed N β hW) = Set.range ((↑) : LocalObsOSPreHilbert N β hW → LocalObsOSHilbert N β hW) := by
    ext u; constructor
    · rintro ⟨F, rfl⟩; exact ⟨localObsPreEmbed N β hW F, rfl⟩
    · rintro ⟨x, rfl⟩; rcases Submodule.Quotient.mk_surjective _ x with ⟨F, rfl⟩; exact ⟨F, rfl⟩
  rw [DenseRange, hEq]; exact UniformSpace.Completion.denseRange_coe

/-- **Closed Gauge-Invariant OS Hilbert Subspace (`GaugeInvOSHilbert`):** topological closure of
the image of `PosGaugeInvLocalObs N`, containing all positive-time closed Wilson loops and products thereof. -/
def GaugeInvOSHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    Submodule ℂ (LocalObsOSHilbert N β hW) :=
  ((PosGaugeInvLocalObs N).toSubmodule.map (localObsEmbed N β hW)).topologicalClosure

theorem isClosed_gaugeInvOSHilbert (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    IsClosed (GaugeInvOSHilbert N β hW : Set (LocalObsOSHilbert N β hW)) := Submodule.isClosed_topologicalClosure _

instance instCompleteSpaceGaugeInvOSHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    CompleteSpace (GaugeInvOSHilbert N β hW) := (isClosed_gaugeInvOSHilbert N hW).completeSpace_coe

lemma embed_mem_gaugeInvOSHilbert (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {F : PosLocalLinkObs N} (hG : F ∈ PosGaugeInvLocalObs N) :
    localObsEmbed N β hW F ∈ GaugeInvOSHilbert N β hW := Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hG)

theorem wilsonLoop_mem_gaugeInvOSHilbert (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    (γ : ClosedLoopZ4) (hγ : IsPosTimeLoopZ4 γ) :
    localObsEmbed N β hW (posWilsonLoopObs N γ hγ) ∈ GaugeInvOSHilbert N β hW :=
  embed_mem_gaugeInvOSHilbert N hW (posWilsonLoopObs_mem_gaugeInv N γ hγ)

theorem plaqPoly_mem_gaugeInvOSHilbert (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f : PlaqPolyObs) :
    localObsEmbed N β hW (posPlaqPolyToLocalObs N f) ∈ GaugeInvOSHilbert N β hW :=
  embed_mem_gaugeInvOSHilbert N hW (posPlaqPolyToLocalObs_mem_gaugeInv N f)

/-! ### 4. Canonical Unit Vacuum `Ω`, Vacuum Subtraction & Non-Triviality Inside `GaugeInvOSHilbert` -/

/-- Canonical infinite-volume vacuum vector `Ω := localObsEmbed 1` in `LocalObsOSHilbert`. -/
def localObsVacuum (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : LocalObsOSHilbert N β hW := localObsEmbed N β hW 1

/-- Vacuum-subtracted observable `F - ⟨F⟩_∞ · 1` in `PosLocalLinkObs N`. -/
def localObsSubVac (N : ℕ) (β : ℝ) (F : PosLocalLinkObs N) : PosLocalLinkObs N :=
  F - (localLinkExpectInfSUN N β F.toObs) • (1 : PosLocalLinkObs N)

theorem localObsVacuum_mem_gaugeInv (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    localObsVacuum N β hW ∈ GaugeInvOSHilbert N β hW := embed_mem_gaugeInvOSHilbert N hW (one_mem (PosGaugeInvLocalObs N))

@[simp] theorem localObsVacuum_norm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) : ‖localObsVacuum N β hW‖ = 1 := by
  have hSq : ‖localObsVacuum N β hW‖ ^ 2 = 1 := by
    unfold localObsVacuum; rw [localObsEmbed_norm_sq]
    change (localLinkExpectInfSUN N β (osReflectObs 1 * 1)).re = 1
    rw [osReflectObs_one, mul_one, localLinkExpectInfSUN_one N hW, Complex.one_re]
  nlinarith [norm_nonneg (localObsVacuum N β hW)]

theorem localObsVacuum_ne_zero (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) : localObsVacuum N β hW ≠ 0 := fun h => by
  have h1 := localObsVacuum_norm N hW; rw [h, norm_zero] at h1; norm_num at h1

@[simp] theorem inner_localObsVacuum_embed (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F : PosLocalLinkObs N) :
    ⟪localObsVacuum N β hW, localObsEmbed N β hW F⟫_ℂ = localLinkExpectInfSUN N β F.toObs := by
  unfold localObsVacuum; rw [localObsEmbed_inner]; unfold localObsOSInner
  rw [PosLocalLinkObs.one_toObs, osReflectObs_one, one_mul]

theorem localObsEmbed_subVac (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F : PosLocalLinkObs N) :
    localObsEmbed N β hW (localObsSubVac N β F) =
      localObsEmbed N β hW F - ⟪localObsVacuum N β hW, localObsEmbed N β hW F⟫_ℂ • localObsVacuum N β hW := by
  rw [inner_localObsVacuum_embed]; unfold localObsSubVac localObsVacuum; rw [map_sub, map_smul]

theorem inner_localObsVacuum_subVac (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F : PosLocalLinkObs N) :
    ⟪localObsVacuum N β hW, localObsEmbed N β hW (localObsSubVac N β F)⟫_ℂ = 0 := by
  rw [localObsEmbed_subVac, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, localObsVacuum_norm N hW]; simp

/-- **Exact Connected-Correlator Identity on Vacuum-Subtracted Observables.** -/
theorem localObsOSInner_subVac (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F G : PosLocalLinkObs N) :
    localObsOSInner N β (localObsSubVac N β F) (localObsSubVac N β G) =
      localLinkConnInfSUN N β (osReflectObs F.toObs) G.toObs := by
  rw [← localObsEmbed_inner N hW, localObsEmbed_subVac, localObsEmbed_subVac,
    inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, localObsVacuum_norm N hW,
    localObsEmbed_inner, inner_localObsVacuum_embed, inner_localObsVacuum_embed,
    ← inner_conj_symm (localObsEmbed N β hW F) (localObsVacuum N β hW), inner_localObsVacuum_embed]
  unfold localObsOSInner localLinkConnInfSUN
  rw [localLinkExpectInfSUN_osReflect N F.toObs hW]; simp; ring

/-- **Strict Non-Triviality Orthogonal to `Ω` Witnessed INSIDE `GaugeInvOSHilbert` (`dim ≥ 2`).** -/
theorem localObsOSHilbert_nontrivial_orth_vacuum {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hV : InVarPosWindow N β) :
    ∃ v : LocalObsOSHilbert N β (inGapWindow_of_varPosWindow hN hV),
      v ∈ GaugeInvOSHilbert N β (inGapWindow_of_varPosWindow hN hV) ∧
      ⟪localObsVacuum N β (inGapWindow_of_varPosWindow hN hV), v⟫_ℂ = 0 ∧
      v ≠ 0 ∧ 1 / (4 * (N : ℝ) ^ 2) ≤ ‖v‖ ^ 2 := by
  let hW := inGapWindow_of_varPosWindow hN hV; let F0 : PosLocalLinkObs N := posPlaqLocalObs N refPosPlaq01
  let v := localObsEmbed N β hW (localObsSubVac N β F0)
  have hvGauge : v ∈ GaugeInvOSHilbert N β hW :=
    embed_mem_gaugeInvOSHilbert N hW (Submodule.sub_mem (PosGaugeInvLocalObs N).toSubmodule
      (posPlaqLocalObs_mem_gaugeInv N refPosPlaq01) ((PosGaugeInvLocalObs N).smul_mem (one_mem _) _))
  have hRef0 : osReflectObs F0.toObs = F0.toObs := by
    apply Subtype.ext; funext U
    simp only [osReflectObs_apply, F0, posPlaqLocalObs, plaqLocalObs_apply, Complex.conj_ofReal]
    congr 1; refine plaqObsZ4_eq_of_eq_on_edges N refPosPlaq01.1 fun e he => ?_
    simp only [refPosPlaq01, plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      · simp only [timeReflectConfig, timeReflectLink, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte]
        congr 1; exact Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> rfl)
  have hRealBulk : ∀ (n : ℕ) (H : LocalLinkObs N) (g : (LinkZ4 → CompactSU N) → ℝ) (P : Finset PlaqZ4),
      P ⊆ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L → (∀ U, H.1 U = (g U : ℂ)) →
      localLinkExpectBulkSUN N (centeredBox n) H β = (obsExpectBulkSUN N (centeredBox n) P g β : ℂ) := by
    intro n H g P hP hEq; obtain ⟨hRe, hIm⟩ := localLinkExpectBulkSUN_re_im (centeredBox n) H β
    apply Complex.ext
    · rw [hRe, Complex.ofReal_re, obsExpectBulkSUN, if_pos hP]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hEq, Complex.ofReal_re])
    · rw [hIm, Complex.ofReal_im]
      simp_rw [show ∀ U : Config4D N (centeredBox n).L, (H.1 (extendBoxSUN (centeredBox n).lo U)).im * boltzmann4D N β U = 0 from
        fun U => by rw [hEq, Complex.ofReal_im, zero_mul]]; simp
  have hBulkEq : ∀ n ≥ 1,
      localLinkConnBulkSUN N (centeredBox n) F0.toObs F0.toObs β = (connPlaqCorrBulkSUN N (centeredBox n) refPosPlaq01.1 refPosPlaq01.1 β : ℂ) := by
    intro n hn
    have hIn : refPosPlaq01.1 ∈ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L := by
      rw [SU2D4Bulk.mem_boxPlaqsZ4_iff]; simp only [refPosPlaq01, centeredBox, Pi.zero_apply]
      refine ⟨fun _ => by omega, fun _ => by omega, by omega, by omega⟩
    have h1 := hRealBulk n F0.toObs (plaqObsZ4 N refPosPlaq01.1) {refPosPlaq01.1} (Finset.singleton_subset_iff.mpr hIn)
      (fun U => plaqLocalObs_apply N refPosPlaq01.1 U)
    have h2 := hRealBulk n (F0.toObs * F0.toObs) (fun U => plaqObsZ4 N refPosPlaq01.1 U * plaqObsZ4 N refPosPlaq01.1 U)
      {refPosPlaq01.1, refPosPlaq01.1} (Finset.insert_subset_iff.mpr ⟨hIn, Finset.singleton_subset_iff.mpr hIn⟩)
      (fun U => by change F0.toObs.1 U * F0.toObs.1 U = _; simp [F0, posPlaqLocalObs, plaqLocalObs_apply])
    unfold localLinkConnBulkSUN connPlaqCorrBulkSUN twoPlaqExpectBulkSUN plaqExpectBulkSUN
    rw [h1, h2]; push_cast; rfl
  have hConnEq : localLinkConnInfSUN N β F0.toObs F0.toObs = (connPlaqCorrInfSUN N refPosPlaq01.1 refPosPlaq01.1 β : ℂ) :=
    tendsto_nhds_unique (tendsto_localLinkConnBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion F0.toObs F0.toObs hW)
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_connPlaqCorrBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion refPosPlaq01.1 refPosPlaq01.1 hW)).congr'
        (Filter.eventually_atTop.mpr ⟨1, fun n hn => (hBulkEq n hn).symm⟩))
  have hNorm : ‖v‖ ^ 2 = connPlaqCorrInfSUN N refPosPlaq01.1 refPosPlaq01.1 β := by
    rw [localObsEmbed_norm_sq, localObsOSInner_subVac N hW, hRef0, hConnEq, Complex.ofReal_re]
  obtain ⟨hLo, hPos⟩ := connPlaqCorrInfSUN_diag_pos hN refPosPlaq01.1 hV
  exact ⟨v, hvGauge, inner_localObsVacuum_subVac N hW F0,
    fun h0 => by rw [h0, norm_zero, zero_pow two_ne_zero] at hNorm; linarith, hNorm ▸ hLo⟩

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
