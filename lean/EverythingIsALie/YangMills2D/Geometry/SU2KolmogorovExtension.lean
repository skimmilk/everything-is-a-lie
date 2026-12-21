/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.DriverBrownianMotion
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Compact-Space Kolmogorov Extension and Driver's Infinite-Dimensional `SU(2)` Path-Space Measure

Constructs the genuine infinite-dimensional path-space probability measure for Driver's continuum
Brownian motion on `SU(2)`:

1. **Compact-space Kolmogorov extension theorem (`kolmogorovExtensionCompact`):**
   for any projective family `P : ∀ I : Finset ι, Measure (∀ _ : I, X)` of Borel probability
   measures on a compact second-countable pseudometrizable Hausdorff space `X`, proves continuity
   from above at `∅` of `projectiveFamilyContent hP` via inner regularity and Tychonoff
   compactness, deduces σ-subadditivity, and constructs the unique projective limit probability
   measure on `ι → X`.
2. **Driver's finite-dimensional Brownian probability measures (`su2BrownianGridMeasure` and
   `su2BrownianProjFamily`):**
   promotes Driver's `m`-time Brownian density `su2BrownianDensity Δt` to genuine Borel probability
   measures on `Fin m → CompactSU 2` and on `∀ _ : I, CompactSU 2` for every finite time set
   `I : Finset (Set.Ici (0 : ℝ))` (with deterministic initial condition `B_0 = 1`), and proves
   `IsProjectiveMeasureFamily su2BrownianProjFamily` from `su2BrownianFDD_kolmogorov_marginal`
   and `su2BrownianFDD_kolmogorov_marginal_last`.
3. **Driver's infinite-dimensional `SU(2)` path-space measure (`su2PathMeasure`):**
   applies `kolmogorovExtensionCompact` to obtain `su2PathMeasure : Measure (Set.Ici (0 : ℝ) → CompactSU 2)`,
   proving `IsProbabilityMeasure`, `IsProjectiveLimit`, exact finite-dimensional integral recovery
   (`integral_su2PathMeasure_restrict`), and a.s. starting point `ω 0 = 1`.
-/

namespace EverythingIsALie.YangMills2D.DriverBrownian
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators BoundedContinuousFunction
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 MeasureTheory Filter _root_.Topology Set
noncomputable section

instance instMetrizableSpaceCompactSU2 : TopologicalSpace.MetrizableSpace (CompactSU 2) :=
  su2EquivS3.isEmbedding.metrizableSpace

/-! ### 1. Compact-Space Kolmogorov Extension Theorem -/

section CompactKolmogorovExtension

variable {ι X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private lemma projectiveFamilyContent_tendsto_zero_of_compact
    {P : ∀ I : Finset ι, Measure (∀ _ : I, X)} [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => X) P) {A : ℕ → Set (ι → X)}
    (hA_mem : ∀ n, A n ∈ measurableCylinders (fun _ : ι => X))
    (hA_anti : Antitone A) (hA_inter : ⋂ n, A n = ∅) :
    Tendsto (fun n => projectiveFamilyContent hP (A n)) atTop (nhds 0) := by
  have hanti_val : Antitone (fun n => projectiveFamilyContent hP (A n)) :=
    fun m n hmn => projectiveFamilyContent_mono hP (hA_mem n) (hA_mem m) (hA_anti hmn)
  have htend : Tendsto (fun n => projectiveFamilyContent hP (A n)) atTop
      (nhds (⨅ n, projectiveFamilyContent hP (A n))) :=
    tendsto_atTop_iInf hanti_val
  suffices hzero : (⨅ n, projectiveFamilyContent hP (A n)) = 0 by simpa [hzero] using htend
  by_contra hne
  set r : ℝ≥0∞ := ⨅ n, projectiveFamilyContent hP (A n)
  have hexK : ∀ n, ∃ (I : Finset ι) (S K : Set (∀ _ : I, X)),
      MeasurableSet S ∧ A n = cylinder I S ∧ K ⊆ S ∧ IsCompact K ∧
        P I (S \ K) < r / (2 : ℝ≥0∞) ^ (n + 2) := fun n => by
    obtain ⟨I, S, hS, hAeq⟩ := (mem_measurableCylinders _).mp (hA_mem n)
    have hε : r / (2 : ℝ≥0∞) ^ (n + 2) ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨hne, ENNReal.pow_ne_top ENNReal.ofNat_ne_top⟩
    obtain ⟨K, hKS, hKc, hdiff⟩ := hS.exists_isCompact_sdiff_lt (measure_ne_top (P I) S) hε
    exact ⟨I, S, K, hS, hAeq, hKS, hKc, hdiff⟩
  choose I S K hS hAeq hKS hKc hdiff using hexK
  let B : ℕ → Set (ι → X) := fun n => cylinder (α := fun _ : ι => X) (I n) (K n)
  have hB_closed : ∀ n, IsClosed (B n) := fun n =>
    (hKc n).isClosed.preimage (continuous_pi fun i => continuous_apply i.1)
  have hB_mem : ∀ n, B n ∈ measurableCylinders (fun _ : ι => X) := fun n =>
    cylinder_mem_measurableCylinders (α := fun _ : ι => X) (I n) (K n) (hKc n).isClosed.measurableSet
  have hBA : ∀ n, B n ⊆ A n := fun n => by rw [hAeq n]; exact Set.preimage_mono (hKS n)
  have hAB_diff : ∀ n, projectiveFamilyContent hP (A n \ B n) < r / (2 : ℝ≥0∞) ^ (n + 2) := fun n => by
    have heq : A n \ B n = cylinder (α := fun _ : ι => X) (I n) (S n \ K n) := by rw [hAeq n]; rfl
    rw [projectiveFamilyContent_congr hP _ heq ((hS n).diff (hKc n).isClosed.measurableSet)]
    exact hdiff n
  let C : ℕ → Set (ι → X) := fun n => ⋂ k ∈ Finset.range (n + 1), B k
  have hC_closed : ∀ n, IsClosed (C n) := fun n => isClosed_biInter fun k _ => hB_closed k
  have hC_compact : ∀ n, IsCompact (C n) := fun n => (hC_closed n).isCompact
  have hC_anti : Antitone C := fun m n hmn =>
    Set.biInter_subset_biInter_left (Finset.range_mono (Nat.succ_le_succ hmn))
  have hC_sub_A : ∀ n, C n ⊆ A n := fun n x hx =>
    hBA n (Set.mem_iInter₂.mp hx n (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  have hC_nonempty : ∀ n, (C n).Nonempty := fun n => by
    by_contra hneC
    rw [Set.not_nonempty_iff_eq_empty] at hneC
    have hsub : A n ⊆ ⋃ k ∈ Finset.range (n + 1), (A k \ B k) := fun x hx => by
      have hxC : x ∉ C n := by rw [hneC]; exact Set.notMem_empty x
      simp only [C, Set.mem_iInter, not_forall] at hxC
      obtain ⟨k, hk, hxk⟩ := hxC
      exact Set.mem_iUnion₂.mpr ⟨k, hk, hA_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hx, hxk⟩
    have hU_mem : (⋃ k ∈ Finset.range (n + 1), (A k \ B k)) ∈ measurableCylinders (fun _ : ι => X) :=
      isSetRing_measurableCylinders.biUnion_mem _ fun k _ =>
        isSetRing_measurableCylinders.sdiff_mem (hA_mem k) (hB_mem k)
    have hle1 : projectiveFamilyContent hP (A n) ≤
        ∑ k ∈ Finset.range (n + 1), projectiveFamilyContent hP (A k \ B k) :=
      (projectiveFamilyContent_mono hP (hA_mem n) hU_mem hsub).trans
        (addContent_biUnion_le isSetRing_measurableCylinders
          (fun k _ => isSetRing_measurableCylinders.sdiff_mem (hA_mem k) (hB_mem k)))
    have hle2 : (∑ k ∈ Finset.range (n + 1), projectiveFamilyContent hP (A k \ B k)) ≤
        ∑ k ∈ Finset.range (n + 1), r / (2 : ℝ≥0∞) ^ (k + 2) :=
      Finset.sum_le_sum fun k _ => (hAB_diff k).le
    have hgeom : (∑ k ∈ Finset.range (n + 1), r / (2 : ℝ≥0∞) ^ (k + 2)) ≤ r / 2 := by
      have hrew : ∀ k : ℕ, r / (2 : ℝ≥0∞) ^ (k + 2) = (r / 4) * ((2 : ℝ≥0∞)⁻¹) ^ k := fun k => by
        rw [div_eq_mul_inv, div_eq_mul_inv, pow_add, mul_assoc,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ENNReal.inv_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num]; ring
      simp_rw [hrew, ← Finset.mul_sum]
      have hsum_le : (∑ k ∈ Finset.range (n + 1), ((2 : ℝ≥0∞)⁻¹) ^ k) ≤ 2 := by
        calc (∑ k ∈ Finset.range (n + 1), ((2 : ℝ≥0∞)⁻¹) ^ k)
            ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := ENNReal.sum_le_tsum _
          _ = (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := ENNReal.tsum_geometric _
          _ = 2 := by
            have h12 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
              rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
              have : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 2 * 2⁻¹ := by ring
              rw [this, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
            rw [h12, inv_inv]
      calc (r / 4) * (∑ k ∈ Finset.range (n + 1), ((2 : ℝ≥0∞)⁻¹) ^ k)
          ≤ (r / 4) * 2 := by gcongr
        _ = r / 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]; congr 1
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    have hr_le : r ≤ r / 2 := (iInf_le (fun m => projectiveFamilyContent hP (A m)) n).trans
      (hle1.trans (hle2.trans hgeom))
    have hr_ne_top : r ≠ ∞ := ne_top_of_le_ne_top (projectiveFamilyContent_ne_top hP)
      (iInf_le (fun m => projectiveFamilyContent hP (A m)) 0)
    exact not_lt_of_ge hr_le (ENNReal.half_lt_self hne hr_ne_top)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n => hC_anti (Nat.le_succ n)) hC_nonempty (hC_compact 0) hC_closed
  have hxA : x ∈ ⋂ n, A n := Set.mem_iInter.mpr fun n => hC_sub_A n (Set.mem_iInter.mp hx n)
  rw [hA_inter] at hxA
  exact Set.notMem_empty x hxA

private theorem isSigmaSubadditive_projectiveFamilyContent_of_compact
    {P : ∀ I : Finset ι, Measure (∀ _ : I, X)} [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => X) P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by
  refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum isSetRing_measurableCylinders
    (fun f hf hf_Union hf' => ?_)
  exact addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
    (projectiveFamilyContent hP) (fun _ _ => projectiveFamilyContent_ne_top hP)
    (fun _ hmem hanti hinter => projectiveFamilyContent_tendsto_zero_of_compact hP hmem hanti hinter)
    hf hf_Union hf'

/-- **Compact-Space Kolmogorov Extension Theorem:**
unique projective-limit probability measure on `ι → X` extending any projective family of Borel
probability measures on a compact second-countable pseudometrizable Hausdorff space `X`. -/
def kolmogorovExtensionCompact
    {P : ∀ I : Finset ι, Measure (∀ _ : I, X)} [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => X) P) : Measure (ι → X) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.ge (isSigmaSubadditive_projectiveFamilyContent_of_compact hP)

theorem isProjectiveLimit_kolmogorovExtensionCompact
    {P : ∀ I : Finset ι, Measure (∀ _ : I, X)} [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => X) P) :
    IsProjectiveLimit (α := fun _ : ι => X) (kolmogorovExtensionCompact hP) P := by
  intro I
  ext s hs
  rw [Measure.map_apply (Finset.measurable_restrict I) hs, ← cylinder, kolmogorovExtensionCompact,
    AddContent.measure_eq _ _ generateFrom_measurableCylinders.symm
      (isSigmaSubadditive_projectiveFamilyContent_of_compact hP)
      (cylinder_mem_measurableCylinders (α := fun _ : ι => X) I s hs)]
  exact projectiveFamilyContent_cylinder hP hs

theorem isProbabilityMeasure_kolmogorovExtensionCompact
    {P : ∀ I : Finset ι, Measure (∀ _ : I, X)} [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => X) P) :
    IsProbabilityMeasure (kolmogorovExtensionCompact hP) :=
  (isProjectiveLimit_kolmogorovExtensionCompact hP).isProbabilityMeasure

end CompactKolmogorovExtension

/-! ### 2. Driver's Finite-Dimensional Brownian Probability Measures on `SU(2)` -/

/-- Driver's `m`-time Brownian probability measure on `Fin m → CompactSU 2` with density
`su2BrownianDensity Δt` against product Haar measure. -/
def su2BrownianGridMeasure {m : ℕ} (Δt : Fin m → ℝ) : Measure (Fin m → CompactSU 2) :=
  (Measure.pi fun _ : Fin m => su2HaarMeasure).withDensity
    (fun U => ENNReal.ofReal (su2BrownianDensity Δt U))

lemma su2BrownianDensity_pos {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i)
    (U : Fin m → CompactSU 2) : 0 < su2BrownianDensity Δt U :=
  Finset.prod_pos fun i _ => heatKernel_pos (hΔt i) (su2PathIncrement U i)

private lemma continuous_su2BrownianDensity_aux {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i) :
    Continuous (su2BrownianDensity Δt) := by
  refine continuous_finsetProd _ fun i _ => (continuous_heatKernel (hΔt i)).comp ?_
  have hprev : Continuous (fun U : Fin m → CompactSU 2 => su2PathPrev U i) := by
    unfold su2PathPrev; split_ifs; exact continuous_const; exact continuous_apply _
  exact hprev.inv.mul (continuous_apply i)

theorem integral_su2BrownianGridMeasure {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i)
    (Φ : (Fin m → CompactSU 2) → ℝ) :
    ∫ U, Φ U ∂(su2BrownianGridMeasure Δt) = su2BrownianFDD Δt Φ := by
  unfold su2BrownianGridMeasure su2BrownianFDD
  have hdens_cont : Continuous (su2BrownianDensity Δt) := continuous_su2BrownianDensity_aux hΔt
  rw [integral_withDensity_eq_integral_toReal_smul hdens_cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp [ENNReal.toReal_ofReal (su2BrownianDensity_pos hΔt U).le, smul_eq_mul]

theorem isProbabilityMeasure_su2BrownianGridMeasure {m : ℕ} {Δt : Fin m → ℝ}
    (hΔt : ∀ i, 0 < Δt i) : IsProbabilityMeasure (su2BrownianGridMeasure Δt) := by
  constructor
  unfold su2BrownianGridMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hdens_int : Integrable (su2BrownianDensity Δt) (Measure.pi fun _ : Fin m => su2HaarMeasure) :=
    (continuous_su2BrownianDensity_aux hΔt).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hdens_int
    (Filter.Eventually.of_forall fun U => (su2BrownianDensity_pos hΔt U).le)]
  have h1 : ∫ U : Fin m → CompactSU 2, su2BrownianDensity Δt U ∂(Measure.pi fun _ => su2HaarMeasure) = 1 := by
    simpa [su2BrownianFDD] using su2BrownianFDD_one hΔt
  rw [h1, ENNReal.ofReal_one]

lemma su2BrownianFDD_finCongr {m n : ℕ} (h : m = n) (Δt₁ : Fin m → ℝ) (Δt₂ : Fin n → ℝ)
    (hΔ : ∀ i, Δt₁ i = Δt₂ (finCongr h i)) (Φ₁ : (Fin m → CompactSU 2) → ℝ)
    (Φ₂ : (Fin n → CompactSU 2) → ℝ)
    (hΦ : ∀ U : Fin m → CompactSU 2, Φ₁ U = Φ₂ (fun j => U ((finCongr h).symm j))) :
    su2BrownianFDD Δt₁ Φ₁ = su2BrownianFDD Δt₂ Φ₂ := by
  subst h
  have hΔ' : Δt₁ = Δt₂ := funext fun i => hΔ i
  have hΦ' : Φ₁ = Φ₂ := funext fun U => hΦ U
  rw [hΔ', hΦ']

/-- The strictly positive times present in a finite subset `I : Finset (Set.Ici (0 : ℝ))`. -/
def posTimeSet (I : Finset (Set.Ici (0 : ℝ))) : Finset ℝ :=
  (I.image Subtype.val).erase 0

lemma pos_of_mem_posTimeSet {I : Finset (Set.Ici (0 : ℝ))} {t : ℝ} (ht : t ∈ posTimeSet I) :
    0 < t := by
  rw [posTimeSet, Finset.mem_erase, Finset.mem_image] at ht
  obtain ⟨hne, ⟨s, _, rfl⟩⟩ := ht
  exact lt_of_le_of_ne s.2 (Ne.symm hne)

/-- Sorted strictly positive time grid of `I` indexed by `Fin (posTimeSet I).card`. -/
def sortedPosTime (I : Finset (Set.Ici (0 : ℝ))) : Fin (posTimeSet I).card ↪o ℝ :=
  (posTimeSet I).orderEmbOfFin rfl

/-- Positive time increments `Δt_0 = t_0`, `Δt_{i+1} = t_{i+1} - t_i` for the sorted positive
times of `I`. -/
def gridIncrements (I : Finset (Set.Ici (0 : ℝ))) (i : Fin (posTimeSet I).card) : ℝ :=
  if h : i.1 = 0 then sortedPosTime I i else sortedPosTime I i - sortedPosTime I ⟨i.1 - 1, by omega⟩

lemma gridIncrements_pos (I : Finset (Set.Ici (0 : ℝ))) (i : Fin (posTimeSet I).card) :
    0 < gridIncrements I i := by
  unfold gridIncrements; split_ifs with h0
  · exact pos_of_mem_posTimeSet ((posTimeSet I).orderEmbOfFin_mem rfl i)
  · exact sub_pos.mpr ((sortedPosTime I).strictMono (show i.1 - 1 < i.1 by omega))

/-- Deterministic map lifting a configuration on the sorted positive times of `I` to `∀ _ : I, CompactSU 2`,
assigning the group identity `1` at `t = 0`. -/
def gridToFinset (I : Finset (Set.Ici (0 : ℝ))) (U : Fin (posTimeSet I).card → CompactSU 2)
    (t : I) : CompactSU 2 :=
  if h0 : t.1.1 = 0 then 1
  else U (((posTimeSet I).orderIsoOfFin rfl).symm ⟨t.1.1,
    Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩⟩)

lemma continuous_gridToFinset (I : Finset (Set.Ici (0 : ℝ))) : Continuous (gridToFinset I) :=
  continuous_pi fun _ => by
    unfold gridToFinset; split_ifs
    · exact continuous_const
    · exact continuous_apply _

/-- Driver's projective family of finite-dimensional Brownian probability measures on `SU(2)`,
indexed by arbitrary finite subsets `I : Finset (Set.Ici (0 : ℝ))`. -/
def su2BrownianProjFamily (I : Finset (Set.Ici (0 : ℝ))) : Measure (∀ _ : I, CompactSU 2) :=
  (su2BrownianGridMeasure (gridIncrements I)).map (gridToFinset I)

instance isProbabilityMeasure_su2BrownianProjFamily (I : Finset (Set.Ici (0 : ℝ))) :
    IsProbabilityMeasure (su2BrownianProjFamily I) := by
  have := isProbabilityMeasure_su2BrownianGridMeasure (gridIncrements_pos I)
  exact Measure.isProbabilityMeasure_map (continuous_gridToFinset I).measurable.aemeasurable

private lemma orderEmbOfFin_insert_succAbove {s : Finset ℝ} {x : ℝ} (hx : x ∉ s) :
    ∃ p : Fin (s.card + 1),
      (insert x s).orderEmbOfFin (Finset.card_insert_of_notMem hx) p = x ∧
      ∀ i : Fin s.card,
        (insert x s).orderEmbOfFin (Finset.card_insert_of_notMem hx) (p.succAbove i) =
          s.orderEmbOfFin rfl i := by
  set hcard : (insert x s).card = s.card + 1 := Finset.card_insert_of_notMem hx
  set e₁ := (insert x s).orderIsoOfFin hcard
  set p : Fin (s.card + 1) := e₁.symm ⟨x, Finset.mem_insert_self x s⟩
  refine ⟨p, by change (e₁ p).1 = x; simp [p], ?_⟩
  let f : Fin s.card ↪o ℝ :=
    { toFun := fun i => (insert x s).orderEmbOfFin hcard (p.succAbove i)
      inj' := ((insert x s).orderEmbOfFin hcard).injective.comp Fin.succAbove_right_injective
      map_rel_iff' := by intro a b; simp [OrderEmbedding.le_iff_le, Fin.succAbove_le_succAbove_iff] }
  have hrange : Set.range f = (s : Set ℝ) := by
    ext y; constructor
    · rintro ⟨i, rfl⟩
      rcases Finset.mem_insert.mp ((insert x s).orderEmbOfFin_mem hcard (p.succAbove i)) with heq | hs
      · exfalso
        exact Fin.succAbove_ne p i (((insert x s).orderEmbOfFin hcard).injective
          (heq.trans (by symm; change (e₁ p).1 = x; simp [p])))
      · exact hs
    · intro hy
      set q : Fin (s.card + 1) := e₁.symm ⟨y, Finset.mem_insert_of_mem hy⟩
      have hqp : q ≠ p := fun h => by
        have h1 : (e₁ q).1 = (e₁ p).1 := congrArg (fun j => (e₁ j).1) h
        simp only [q, p, OrderIso.apply_symm_apply] at h1
        rw [h1] at hy; exact hx hy
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hqp
      exact ⟨i, by change (e₁ (p.succAbove i)).1 = y; rw [hi]; simp [q]⟩
  have hf_eq : f = s.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique' rfl fun i => by
      rw [← Finset.mem_coe, ← hrange]; exact ⟨i, rfl⟩
  intro i; exact congrArg (fun g : Fin s.card ↪o ℝ => g i) hf_eq

private lemma orderEmbOfFin_congr {s₁ s₂ : Finset ℝ} (h : s₁ = s₂) (j : Fin s₁.card) :
    s₁.orderEmbOfFin rfl j = s₂.orderEmbOfFin rfl (finCongr (congrArg Finset.card h) j) := by
  subst h; rfl

private lemma su2BrownianProjFamily_insert (J : Finset (Set.Ici (0 : ℝ)))
    (a : Set.Ici (0 : ℝ)) (ha : a ∉ J) :
    su2BrownianProjFamily J =
      (su2BrownianProjFamily (insert a J)).map
        (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _ (Finset.subset_insert a J)) := by
  have hres_cont : Continuous
      (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _ (Finset.subset_insert a J)) :=
    continuous_pi fun t => continuous_apply (⟨t.1, Finset.subset_insert a J t.2⟩ : ↥(insert a J))
  have : IsFiniteMeasure ((su2BrownianProjFamily (insert a J)).map
      (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _ (Finset.subset_insert a J))) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hres_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  unfold su2BrownianProjFamily
  have hcomp_cont : Continuous (fun x : ∀ _ : ↥(insert a J), CompactSU 2 =>
      f (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _ (Finset.subset_insert a J) x)) :=
    f.continuous.comp hres_cont
  rw [integral_map (continuous_gridToFinset J).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (continuous_gridToFinset (insert a J)).measurable.aemeasurable
      hcomp_cont.aestronglyMeasurable,
    integral_su2BrownianGridMeasure (gridIncrements_pos J),
    integral_su2BrownianGridMeasure (gridIncrements_pos (insert a J))]
  by_cases ha0 : a.1 = 0
  · have hpos_eq : posTimeSet (insert a J) = posTimeSet J := by
      unfold posTimeSet; rw [Finset.image_insert, ha0, Finset.erase_insert_eq_erase]
    have hcard : (posTimeSet (insert a J)).card = (posTimeSet J).card := congrArg Finset.card hpos_eq
    symm
    refine su2BrownianFDD_finCongr hcard _ _ (fun i => ?_) _ _ (fun U => ?_)
    · unfold gridIncrements sortedPosTime
      by_cases h0 : i.1 = 0
      · simp [h0, orderEmbOfFin_congr hpos_eq]
      · have h0' : (finCongr hcard i).1 ≠ 0 := by simpa using h0
        simp only [h0, h0', ↓reduceDIte, orderEmbOfFin_congr hpos_eq i]
        congr 1; exact orderEmbOfFin_congr hpos_eq ⟨i.1 - 1, by omega⟩
    · congr 1; funext t; unfold Finset.restrict₂ gridToFinset; split_ifs with ht0
      · rfl
      · congr 1
        apply ((posTimeSet (insert a J)).orderEmbOfFin rfl).injective
        rw [orderEmbOfFin_congr hpos_eq, orderEmbOfFin_congr hpos_eq, Equiv.apply_symm_apply]
        have hmem1 : t.1.1 ∈ posTimeSet (insert a J) :=
          Finset.mem_erase.mpr ⟨ht0, Finset.mem_image.mpr ⟨t.1, Finset.subset_insert a J t.2, rfl⟩⟩
        have hmem2 : t.1.1 ∈ posTimeSet J :=
          Finset.mem_erase.mpr ⟨ht0, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩
        have hL : (posTimeSet J).orderEmbOfFin rfl (finCongr hcard
            (((posTimeSet (insert a J)).orderIsoOfFin rfl).symm ⟨t.1.1, hmem1⟩)) = t.1.1 := by
          rw [← orderEmbOfFin_congr hpos_eq]
          change (((posTimeSet (insert a J)).orderIsoOfFin rfl)
            (((posTimeSet (insert a J)).orderIsoOfFin rfl).symm ⟨t.1.1, hmem1⟩)).1 = t.1.1
          simp
        have hR : (posTimeSet J).orderEmbOfFin rfl
            (((posTimeSet J).orderIsoOfFin rfl).symm ⟨t.1.1, hmem2⟩) = t.1.1 := by
          change (((posTimeSet J).orderIsoOfFin rfl)
            (((posTimeSet J).orderIsoOfFin rfl).symm ⟨t.1.1, hmem2⟩)).1 = t.1.1
          simp
        exact hL.trans hR.symm
  · have ha_notmem : a.1 ∉ posTimeSet J := fun hmem => by
      rw [posTimeSet, Finset.mem_erase, Finset.mem_image] at hmem
      obtain ⟨_, ⟨b, hbJ, hba⟩⟩ := hmem
      exact ha (Subtype.ext hba ▸ hbJ)
    have hpos_ins : posTimeSet (insert a J) = insert a.1 (posTimeSet J) := by
      unfold posTimeSet; rw [Finset.image_insert, Finset.erase_insert_of_ne ha0]
    have hcard_ins : (posTimeSet (insert a J)).card = (posTimeSet J).card + 1 := by
      rw [hpos_ins, Finset.card_insert_of_notMem ha_notmem]
    set m : ℕ := (posTimeSet J).card
    obtain ⟨p, _, hp_succ⟩ := orderEmbOfFin_insert_succAbove ha_notmem
    let eCast : Fin (posTimeSet (insert a J)).card ≃ Fin (m + 1) := finCongr hcard_ins
    let Δt' : Fin (m + 1) → ℝ := fun i => gridIncrements (insert a J) (eCast.symm i)
    have hΔt'_pos : ∀ i, 0 < Δt' i := fun i => gridIncrements_pos (insert a J) (eCast.symm i)
    have hord_eq : ∀ j : Fin (m + 1),
        sortedPosTime (insert a J) (eCast.symm j) =
          (insert a.1 (posTimeSet J)).orderEmbOfFin (Finset.card_insert_of_notMem ha_notmem) j := fun j => by
      unfold sortedPosTime
      have : ∀ (s₁ s₂ : Finset ℝ) (hs : s₁ = s₂) (h₁ : s₁.card = m + 1) (h₂ : s₂.card = m + 1),
          s₁.orderEmbOfFin rfl ((finCongr h₁).symm j) = s₂.orderEmbOfFin h₂ j := by
        intro s₁ s₂ hs h₁ h₂; subst hs; rfl
      exact this _ _ hpos_ins hcard_ins _
    have hΔt'_formula : ∀ j : Fin (m + 1),
        Δt' j = if h : j.1 = 0 then
            (insert a.1 (posTimeSet J)).orderEmbOfFin (Finset.card_insert_of_notMem ha_notmem) j
          else (insert a.1 (posTimeSet J)).orderEmbOfFin (Finset.card_insert_of_notMem ha_notmem) j -
            (insert a.1 (posTimeSet J)).orderEmbOfFin (Finset.card_insert_of_notMem ha_notmem) ⟨j.1 - 1, by omega⟩ := fun j => by
      dsimp only [Δt']; unfold gridIncrements
      by_cases h0 : j.1 = 0
      · have h0' : (eCast.symm j).1 = 0 := by simpa [eCast] using h0
        simp only [h0, h0', ↓reduceDIte, hord_eq]
      · have h0' : (eCast.symm j).1 ≠ 0 := by simpa [eCast] using h0
        simp only [h0, h0', ↓reduceDIte, hord_eq]; congr 1
        have hprev : (⟨(eCast.symm j).1 - 1, by omega⟩ : Fin (posTimeSet (insert a J)).card) =
            eCast.symm ⟨j.1 - 1, by omega⟩ := by ext; simp [eCast]
        rw [hprev, hord_eq]
    have hLHS_rew : su2BrownianFDD (gridIncrements (insert a J))
          (fun U => f (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _
            (Finset.subset_insert a J) (gridToFinset (insert a J) U))) =
        su2BrownianFDD Δt' (fun U => f (gridToFinset J (fun i => U (p.succAbove i)))) := by
      refine su2BrownianFDD_finCongr hcard_ins _ _ (fun i => by simp [Δt', eCast]) _ _ (fun U => ?_)
      congr 1; funext t; unfold Finset.restrict₂ gridToFinset; split_ifs with ht0
      · rfl
      · congr 1
        apply (sortedPosTime (insert a J)).injective
        rw [hord_eq, hp_succ]
        change (((posTimeSet (insert a J)).orderIsoOfFin rfl)
            (((posTimeSet (insert a J)).orderIsoOfFin rfl).symm _)).1 =
          (((posTimeSet J).orderIsoOfFin rfl) (((posTimeSet J).orderIsoOfFin rfl).symm _)).1
        simp
    rw [hLHS_rew]
    revert hp_succ
    refine Fin.lastCases ?_ (fun k₀ => ?_) p
    · intro hp_succ
      have hcast_eq : (fun U : Fin (m + 1) → CompactSU 2 => f (gridToFinset J (fun i => U ((Fin.last m).succAbove i)))) =
          fun U => f (gridToFinset J (fun i => U i.castSucc)) := by
        funext U; simp [Fin.succAbove_last]
      rw [hcast_eq, su2BrownianFDD_kolmogorov_marginal_last hΔt'_pos
        (Φ := fun U => f (gridToFinset J U)) (f.continuous.comp (continuous_gridToFinset J))]
      congr 1; funext i
      rw [hΔt'_formula i.castSucc]; unfold gridIncrements sortedPosTime
      have hsi : ∀ j : Fin m, (insert a.1 (posTimeSet J)).orderEmbOfFin (Finset.card_insert_of_notMem ha_notmem) j.castSucc =
          (posTimeSet J).orderEmbOfFin rfl j := fun j => by simpa [Fin.succAbove_last] using hp_succ j
      by_cases h0 : i.1 = 0
      · simp [h0, hsi i]
      · simp only [Fin.val_castSucc, h0, ↓reduceDIte, hsi i]; congr 1
        exact (hsi ⟨i.1 - 1, by omega⟩).symm
    · intro hp_succ
      rw [su2BrownianFDD_kolmogorov_marginal hΔt'_pos k₀
        (Φ := fun U => f (gridToFinset J U)) (f.continuous.comp (continuous_gridToFinset J))]
      congr 1; funext i
      unfold mergeIncrement gridIncrements sortedPosTime
      by_cases hik : i = k₀
      · rw [hik, if_pos rfl, hΔt'_formula k₀.castSucc, hΔt'_formula k₀.succ]
        have hk_ord : (insert a.1 (posTimeSet J)).orderEmbOfFin (Finset.card_insert_of_notMem ha_notmem) k₀.succ =
            (posTimeSet J).orderEmbOfFin rfl k₀ := by
          rw [← Fin.succAbove_of_le_castSucc k₀.castSucc k₀ le_rfl]; exact hp_succ k₀
        have hk_prev : (⟨k₀.succ.1 - 1, by omega⟩ : Fin (m + 1)) = k₀.castSucc := by ext; simp
        rw [hk_prev]
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, hk_ord]
        split_ifs with h0
        · ring
        · have hlt : (⟨k₀.1 - 1, by omega⟩ : Fin m).castSucc < k₀.castSucc := by show k₀.1 - 1 < k₀.1; omega
          have heq_prev : (⟨k₀.1 - 1, by omega⟩ : Fin (m + 1)) = k₀.castSucc.succAbove ⟨k₀.1 - 1, by omega⟩ := by
            ext; simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
          rw [heq_prev, hp_succ]; ring
      · rw [if_neg hik, hΔt'_formula (k₀.castSucc.succAbove i), hp_succ i]
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp only [Fin.val_castSucc]
          split_ifs with h0
          · rfl
          · have hlt2 : (⟨i.1 - 1, by omega⟩ : Fin m).castSucc < k₀.castSucc := by
              show i.1 - 1 < k₀.1; have : i.1 < k₀.1 := hlt; omega
            have heq_prev : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = k₀.castSucc.succAbove ⟨i.1 - 1, by omega⟩ := by
              ext; simp [Fin.succAbove_of_castSucc_lt _ _ hlt2]
            rw [heq_prev, hp_succ]
        · have hi0 : i.1 ≠ 0 := by have : k₀.1 < i.1 := hgt; omega
          rw [Fin.succAbove_of_le_castSucc _ _ (le_of_lt hgt)]
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, hi0]
          have hle2 : k₀.castSucc ≤ (⟨i.1 - 1, by omega⟩ : Fin m).castSucc := by
            show k₀.1 ≤ i.1 - 1; have : k₀.1 < i.1 := hgt; omega
          have heq_prev : (⟨i.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = k₀.castSucc.succAbove ⟨i.1 - 1, by omega⟩ := by
            ext; simp [Fin.succAbove_of_le_castSucc _ _ hle2]; omega
          rw [heq_prev, hp_succ]

/-- **Exact Kolmogorov Projective Consistency of Driver's `SU(2)` Brownian FDD Family.** -/
theorem isProjectiveMeasureFamily_su2Brownian :
    IsProjectiveMeasureFamily (α := fun _ : Set.Ici (0 : ℝ) => CompactSU 2) su2BrownianProjFamily := by
  intro I J hJI
  have haux : ∀ (n : ℕ) (I J : Finset (Set.Ici (0 : ℝ))) (hJI : J ⊆ I),
      (I \ J).card = n →
      su2BrownianProjFamily J = (su2BrownianProjFamily I).map
        (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _ hJI) := by
    intro n; induction n with
    | zero =>
      intro I J hJI hcard
      have hIJ : I = J := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp hcard)) hJI
      subst hIJ
      have hid : (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _ hJI) = id :=
        funext fun _ => rfl
      rw [hid, Measure.map_id]
    | succ n ih =>
      intro I J hJI hcard
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (I \ J).card)
      rw [Finset.mem_sdiff] at ha
      have hsub1 : insert a J ⊆ I := Finset.insert_subset ha.1 hJI
      have hcard1 : (I \ insert a J).card = n := by
        have hsd : I \ insert a J = (I \ J).erase a := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsd, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha), hcard]; omega
      have hm1 : Measurable (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _ (Finset.subset_insert a J)) :=
        Finset.measurable_restrict₂ _
      have hm2 : Measurable (@Finset.restrict₂ _ (fun _ => CompactSU 2) _ _ hsub1) :=
        Finset.measurable_restrict₂ _
      rw [su2BrownianProjFamily_insert J a ha.2, ih I (insert a J) hsub1 hcard1,
        Measure.map_map hm1 hm2]
      rfl
  exact haux (I \ J).card I J hJI rfl

/-! ### 3. Driver's Infinite-Dimensional `SU(2)` Path-Space Probability Measure -/

/-- **Driver's Infinite-Dimensional `SU(2)` Brownian Path-Space Probability Measure:**
the unique projective limit of `su2BrownianProjFamily` on `Set.Ici (0 : ℝ) → CompactSU 2`. -/
def su2PathMeasure : Measure (Set.Ici (0 : ℝ) → CompactSU 2) :=
  kolmogorovExtensionCompact isProjectiveMeasureFamily_su2Brownian

instance isProbabilityMeasure_su2PathMeasure : IsProbabilityMeasure su2PathMeasure :=
  isProbabilityMeasure_kolmogorovExtensionCompact isProjectiveMeasureFamily_su2Brownian

theorem isProjectiveLimit_su2PathMeasure :
    IsProjectiveLimit (α := fun _ : Set.Ici (0 : ℝ) => CompactSU 2) su2PathMeasure su2BrownianProjFamily :=
  isProjectiveLimit_kolmogorovExtensionCompact isProjectiveMeasureFamily_su2Brownian

/-- Exact finite-dimensional expectation identity on `su2PathMeasure` for any finite set of times `I`. -/
theorem integral_su2PathMeasure_restrict (I : Finset (Set.Ici (0 : ℝ)))
    {Φ : (∀ _ : I, CompactSU 2) → ℝ} (hΦ : Continuous Φ) :
    ∫ ω, Φ (I.restrict ω) ∂su2PathMeasure =
      su2BrownianFDD (gridIncrements I) (fun U => Φ (gridToFinset I U)) := by
  have hres : Measurable (I.restrict : (Set.Ici (0 : ℝ) → CompactSU 2) → ∀ _ : I, CompactSU 2) :=
    Finset.measurable_restrict I
  rw [← integral_map hres.aemeasurable hΦ.aestronglyMeasurable,
    isProjectiveLimit_su2PathMeasure I, su2BrownianProjFamily,
    integral_map (continuous_gridToFinset I).measurable.aemeasurable hΦ.aestronglyMeasurable]
  exact integral_su2BrownianGridMeasure (gridIncrements_pos I) _

/-- Under `su2PathMeasure`, paths start at the group identity `1 ∈ SU(2)` almost surely. -/
theorem su2PathMeasure_eval_zero_ae :
    ∀ᵐ ω ∂su2PathMeasure, ω ⟨0, Set.mem_Ici.mpr le_rfl⟩ = 1 := by
  let t0 : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩
  let I : Finset (Set.Ici (0 : ℝ)) := {t0}
  have hcont : Continuous (fun x : ∀ _ : I, CompactSU 2 =>
      su2ChordalDistSq (x ⟨t0, Finset.mem_singleton_self t0⟩)) :=
    (continuous_const.sub (continuous_su2CharOnGroup 1)).comp (continuous_apply _)
  have hint0 : ∫ ω, su2ChordalDistSq (ω t0) ∂su2PathMeasure = 0 := by
    have h := integral_su2PathMeasure_restrict I hcont
    have hzero : (fun U => su2ChordalDistSq (gridToFinset I U ⟨t0, Finset.mem_singleton_self t0⟩)) = fun _ => 0 :=
      funext fun _ => by simp [gridToFinset, t0, su2ChordalDistSq, su2CharOnGroup_one_unit]; norm_num
    rw [hzero] at h
    simpa [su2BrownianFDD, I, Finset.restrict] using h
  have hmeas : Measurable (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDistSq (ω t0)) :=
    (continuous_const.sub (continuous_su2CharOnGroup 1)).measurable.comp (measurable_pi_apply t0)
  have hint_ib : Integrable (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDistSq (ω t0)) su2PathMeasure :=
    Integrable.of_bound hmeas.aestronglyMeasurable 4 (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (su2ChordalDistSq_nonneg _)]; exact su2ChordalDistSq_le_four _)
  have hae : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDistSq (ω t0)) =ᵐ[su2PathMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => su2ChordalDistSq_nonneg _) hint_ib).mp hint0
  filter_upwards [hae] with ω hω
  exact (su2ChordalDistSq_eq_zero_iff (ω t0)).mp hω

end
end EverythingIsALie.YangMills2D.DriverBrownian
