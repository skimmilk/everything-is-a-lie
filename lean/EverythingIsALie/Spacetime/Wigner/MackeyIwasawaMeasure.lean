/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyConverse
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Cartan–Polar Measure on `SL(2, ℂ)`, `SU(2)` A.E.-Homomorphisms, and Joint Measurability

1. **Compact `SU(2)` Haar Measure (`su2Haar`):** Proves compactness of `SU2` and equips it with
   its left-invariant probability Haar measure `su2Haar`.
2. **Cartan–Polar Homeomorphism & Left-Invariant `SL(2, ℂ)` Measure (`polarEquiv`, `sl2Measure`):**
   Constructs the homeomorphism `(Fin 3 → ℝ) × SU2 ≃ₜ SL2C` sending
   `(q, u) ↦ massiveBoost hm (massShellChart hm q) * u.1` and proves that pushing forward
   `(lorentzInvMeasure m).prod su2Haar` yields a nonzero σ-finite exact left-`SL(2, ℂ)`-invariant
   measure `sl2Measure hm`.
3. **Almost-Everywhere `SU(2)` Homomorphism Triviality (`su2_ae_hom_circle_trivial`):** Any map
   `χ : SU2 → Circle` satisfying `χ (u * v) = χ u * χ v` almost everywhere agrees almost everywhere
   with a genuine group homomorphism `SU2 →* Circle`, hence equals `1` almost everywhere by
   `su2_hom_circle_trivial`.
4. **Jointly Measurable Representative for Continuous `Lp` Families (`continuous_lp_joint_measurable`):**
   For any continuous map `Φ : X → Lp ℂ 2 μ` from a separable Borel space `X`, constructs a jointly
   measurable `F : X × Y → ℂ` with `F (x, ·) =ᵐ[μ] Φ x` for every `x : X`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Scoped Borel/Compact Instances & `SU(2)` Haar Probability Measure -/

namespace MackeyPolar

scoped instance instMeasurableSpaceSL2C : MeasurableSpace SL2C := borel SL2C
scoped instance instBorelSpaceSL2C : BorelSpace SL2C := ⟨rfl⟩
scoped instance instBorelSpaceSU2 : BorelSpace SU2 := Subtype.borelSpace _

scoped instance instSecondCountableSL2C : SecondCountableTopology SL2C := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

scoped instance instSecondCountableSU2 : SecondCountableTopology SU2 :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

private def su2ToFn (g : SU2) : Fin 2 → Fin 2 → ℂ := fun i j => g.1.1 i j

private lemma isCompact_su2_range : IsCompact (Set.range su2ToFn) := by
  have hS_eq : Set.range su2ToFn =
      {M : Fin 2 → Fin 2 → ℂ | (Matrix.of M).det = 1} ∩
      {M : Fin 2 → Fin 2 → ℂ | Matrix.of M * (Matrix.of M)ᴴ = 1} := by
    ext M; constructor
    · rintro ⟨g, rfl⟩; exact ⟨g.1.2, g.2⟩
    · rintro ⟨hdet, hu⟩; exact ⟨⟨⟨Matrix.of M, hdet⟩, hu⟩, rfl⟩
  have hclosed : IsClosed (Set.range su2ToFn) := by
    rw [hS_eq]
    have he (r c : Fin 2) : Continuous fun M : Fin 2 → Fin 2 → ℂ => M r c :=
      (continuous_apply c).comp (continuous_apply r)
    have hdet_c : Continuous fun M : Fin 2 → Fin 2 → ℂ => (Matrix.of M).det := by
      simp_rw [Matrix.det_fin_two]; exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
    have hH_c : Continuous fun M : Fin 2 → Fin 2 → ℂ => Matrix.of M * (Matrix.of M)ᴴ :=
      continuous_pi fun i => continuous_pi fun j => by
        simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact continuous_finsetSum _ fun k _ => (he i k).mul (Complex.continuous_conj.comp (he j k))
    exact (isClosed_eq hdet_c continuous_const).inter (isClosed_eq hH_c continuous_const)
  have hbdd : Bornology.IsBounded (Set.range su2ToFn) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → Fin 2 → ℂ)).mpr ⟨1, ?_⟩
    rintro _ ⟨g, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    have hii : g.1.1 i 0 * star (g.1.1 i 0) + g.1.1 i 1 * star (g.1.1 i 1) = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using congr_fun (congr_fun g.2 i) i
    have hsq : ‖g.1.1 i 0‖ ^ 2 + ‖g.1.1 i 1‖ ^ 2 = 1 := by
      have hms (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
      rw [hms, hms, ← Complex.ofReal_add] at hii
      exact Complex.ofReal_injective (by simpa using hii)
    change ‖g.1.1 i j‖ ≤ 1
    fin_cases j
    · change ‖g.1.1 i 0‖ ≤ 1; nlinarith [norm_nonneg (g.1.1 i 0), sq_nonneg ‖g.1.1 i 1‖]
    · change ‖g.1.1 i 1‖ ≤ 1; nlinarith [norm_nonneg (g.1.1 i 1), sq_nonneg ‖g.1.1 i 0‖]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

scoped instance instCompactSpaceSU2 : CompactSpace SU2 := by
  refine ⟨?_⟩
  have h1 : Topology.IsEmbedding (Subtype.val : SL2C → Matrix (Fin 2) (Fin 2) ℂ) := Topology.IsEmbedding.subtypeVal
  have h2 : Topology.IsEmbedding (Subtype.val : SU2 → SL2C) := Topology.IsEmbedding.subtypeVal
  have hemb : Topology.IsEmbedding su2ToFn := h1.comp h2
  rw [hemb.isCompact_iff, Set.image_univ]
  exact isCompact_su2_range

/-- Left-invariant Haar probability measure on `SU(2)`. -/
def su2Haar : Measure SU2 :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

scoped instance instIsHaarMeasureSU2 : Measure.IsHaarMeasure su2Haar :=
  Measure.isHaarMeasure_haarMeasure _

scoped instance instIsProbabilityMeasureSU2 : IsProbabilityMeasure su2Haar :=
  ⟨Measure.haarMeasure_self⟩

/-! ### Section 2: Cartan–Polar Homeomorphism `(Fin 3 → ℝ) × SU2 ≃ₜ SL2C` & Left-Invariant Measure -/

lemma massShellChart_zero_eq_restPoint {m : ℝ} (hm : 0 < m) :
    massShellChart hm 0 = restPoint hm := by
  apply Subtype.ext; ext μ; fin_cases μ
  · change (massShellChart hm 0).1 0 = (restPoint hm).1 0
    rw [massShellChart_zero, massShellEnergy, Fin.sum_univ_three]
    simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq hm.le]
    rfl
  · exact massShellChart_succ hm 0 0
  · exact massShellChart_succ hm 0 1
  · exact massShellChart_succ hm 0 2

private lemma continuous_massiveBoost_chart {m : ℝ} (hm : 0 < m) :
    Continuous fun q : Fin 3 → ℝ => massiveBoost hm (massShellChart hm q) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  have hE : Continuous (massShellEnergy m) := continuous_massShellEnergy m
  have hden : Continuous fun q : Fin 3 → ℝ => (Real.sqrt (2 * m * (massShellEnergy m q + m)) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul (hE.add continuous_const)))).inv₀
      fun q => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massShellEnergy_pos hm q) hm))).ne'
  have hp : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 := continuous_massShellChart_val hm
  have h0 : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 0 := (continuous_apply 0).comp hp
  have h1 : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 1 := (continuous_apply 1).comp hp
  have h2 : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 2 := (continuous_apply 2).comp hp
  have h3 : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 3 := (continuous_apply 3).comp hp
  have hfun : (fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 i j) =
      fun q => (Real.sqrt (2 * m * (massShellEnergy m q + m)) : ℂ)⁻¹ *
        (pauliMat (massShellChart hm q).1 i j + (m : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) :=
    funext fun q => by simp only [massiveBoost, massShellChart_zero hm q, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  change Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 i j
  rw [hfun]; fin_cases i <;> fin_cases j <;> simp only [pauliMat, Matrix.of_apply, Matrix.cons_val'] <;> fun_prop

lemma sl2ActMassShell_massiveBoost {m : ℝ} (hm : 0 < m) (p : MassShell m) :
    sl2ActMassShell (massiveBoost hm p) (restPoint hm) = p :=
  Subtype.ext (sl2Act_massiveBoost hm p)

lemma sl2ActMassShell_su2_rest {m : ℝ} (hm : 0 < m) (u : SU2) :
    sl2ActMassShell u.1 (restPoint hm) = restPoint hm :=
  Subtype.ext ((stabilizer_massive_eq_SU2 hm.ne' u.1).mpr u.2)

/-- Cartan–polar homeomorphism `(q, u) ↦ massiveBoost hm (massShellChart hm q) * u.1` between
`(Fin 3 → ℝ) × SU2` and `SL2C`. -/
def polarEquiv {m : ℝ} (hm : 0 < m) : (Fin 3 → ℝ) × SU2 ≃ₜ SL2C where
  toFun p := massiveBoost hm (massShellChart hm p.1) * p.2.1
  invFun A := (boostSpatial hm A 0, wignerRotSU2 hm A (restPoint hm))
  left_inv p := by
    rcases p with ⟨q, u⟩
    have hact : sl2ActMassShell (massiveBoost hm (massShellChart hm q) * u.1) (restPoint hm) = massShellChart hm q := by
      rw [sl2ActMassShell_mul, sl2ActMassShell_su2_rest hm u, sl2ActMassShell_massiveBoost hm]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change boostSpatial hm (massiveBoost hm (massShellChart hm q) * u.1) 0 = q
      rw [boostSpatial, massShellChart_zero_eq_restPoint hm, hact, spatialOfMassShell_massShellChart hm]
    · change (wignerRotSU2 hm (massiveBoost hm (massShellChart hm q) * u.1) (restPoint hm)).1 = u.1
      change (massiveBoost hm (sl2ActMassShell (massiveBoost hm (massShellChart hm q) * u.1) (restPoint hm)))⁻¹ *
        (massiveBoost hm (massShellChart hm q) * u.1) * massiveBoost hm (restPoint hm) = u.1
      rw [hact, massiveBoost_restPoint hm, mul_one, ← mul_assoc, inv_mul_cancel, one_mul]
  right_inv A := by
    have hch : massShellChart hm (boostSpatial hm A 0) = sl2ActMassShell A (restPoint hm) := by
      rw [boostSpatial, massShellChart_spatialOfMassShell hm, massShellChart_zero_eq_restPoint hm]
    change massiveBoost hm (massShellChart hm (boostSpatial hm A 0)) * (wignerRotSU2 hm A (restPoint hm)).1 = A
    change massiveBoost hm (massShellChart hm (boostSpatial hm A 0)) *
      ((massiveBoost hm (sl2ActMassShell A (restPoint hm)))⁻¹ * A * massiveBoost hm (restPoint hm)) = A
    rw [hch, massiveBoost_restPoint hm, mul_one, ← mul_assoc, mul_inv_cancel, one_mul]
  continuous_toFun := ((continuous_massiveBoost_chart hm).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    ((continuous_boostSpatial_joint hm).comp (continuous_id.prodMk (continuous_const (y := (0 : Fin 3 → ℝ))))).prodMk
      (((continuous_wignerRotSU2_joint hm).comp (continuous_id.prodMk (continuous_const (y := (0 : Fin 3 → ℝ))))).congr
        fun A => by simp only [Function.comp_apply, id_eq, massShellChart_zero_eq_restPoint hm])

lemma polarEquiv_apply {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (u : SU2) :
    polarEquiv hm (q, u) = massiveBoost hm (massShellChart hm q) * u.1 := rfl

lemma polarEquiv_symm_fst {m : ℝ} (hm : 0 < m) (A : SL2C) :
    ((polarEquiv hm).symm A).1 = boostSpatial hm A 0 := rfl

lemma polarEquiv_mul_left {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) (u : SU2) :
    A * polarEquiv hm (q, u) = polarEquiv hm (boostSpatial hm A q, wignerRotSU2 hm A (massShellChart hm q) * u) := by
  have hch : massShellChart hm (boostSpatial hm A q) = sl2ActMassShell A (massShellChart hm q) := by
    rw [boostSpatial, massShellChart_spatialOfMassShell hm]
  rw [polarEquiv_apply, polarEquiv_apply]
  change A * (massiveBoost hm (massShellChart hm q) * u.1) =
    massiveBoost hm (massShellChart hm (boostSpatial hm A q)) *
      (((massiveBoost hm (sl2ActMassShell A (massShellChart hm q)))⁻¹ * A * massiveBoost hm (massShellChart hm q)) * u.1)
  rw [hch]; group

lemma polarEquiv_mul_right_su2 {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (u v : SU2) :
    polarEquiv hm (q, u) * v.1 = polarEquiv hm (q, u * v) := by
  rw [polarEquiv_apply, polarEquiv_apply]
  exact mul_assoc _ _ _

lemma boostSpatial_polarEquiv_zero {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (u : SU2) :
    boostSpatial hm (polarEquiv hm (q, u)) 0 = q := by
  rw [← polarEquiv_symm_fst hm, Homeomorph.symm_apply_apply]

lemma boostSpatial_su2_zero {m : ℝ} (hm : 0 < m) (u : SU2) : boostSpatial hm u.1 0 = 0 := by
  rw [boostSpatial, massShellChart_zero_eq_restPoint hm, sl2ActMassShell_su2_rest hm u,
    ← massShellChart_zero_eq_restPoint hm, spatialOfMassShell_massShellChart hm]

/-- Exact left-`SL(2, ℂ)`-invariant σ-finite measure on `SL(2, ℂ)` built from
`lorentzInvMeasure m × su2Haar` via `polarEquiv hm`. -/
def sl2Measure {m : ℝ} (hm : 0 < m) : Measure SL2C :=
  Measure.map (polarEquiv hm) ((lorentzInvMeasure m).prod su2Haar)

lemma measurePreserving_polarEquiv {m : ℝ} (hm : 0 < m) :
    MeasurePreserving (polarEquiv hm) ((lorentzInvMeasure m).prod su2Haar) (sl2Measure hm) :=
  ⟨(polarEquiv hm).continuous.measurable, rfl⟩

lemma measurePreserving_polarEquiv_symm {m : ℝ} (hm : 0 < m) :
    MeasurePreserving (polarEquiv hm).symm (sl2Measure hm) ((lorentzInvMeasure m).prod su2Haar) :=
  ⟨(polarEquiv hm).symm.continuous.measurable, by
    rw [sl2Measure, Measure.map_map (polarEquiv hm).symm.continuous.measurable (polarEquiv hm).continuous.measurable]
    simp [Homeomorph.symm_comp_self]⟩

lemma lorentzInvMeasure_ne_zero {m : ℝ} (hm : 0 < m) : lorentzInvMeasure m ≠ 0 := by
  intro h0
  have h1 : lorentzInvMeasure m (Metric.ball 0 1) = 0 := by rw [h0]; rfl
  have hpos : (0 : ℝ≥0∞) < lorentzInvMeasure m (Metric.ball 0 1) := by
    rw [lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
    refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
    rw [show Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ from
      Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne', Set.univ_inter]
    exact Metric.measure_ball_pos volume 0 one_pos
  exact hpos.ne' h1

lemma sigmaFinite_sl2Measure {m : ℝ} (hm : 0 < m) : SigmaFinite (sl2Measure hm) := by
  refine ⟨⟨{
    set := fun n => polarEquiv hm '' (Metric.ball (0 : Fin 3 → ℝ) (n + 1 : ℝ) ×ˢ Set.univ)
    set_mem := fun _ => trivial
    finite := fun n => by
      have hpre : polarEquiv hm ⁻¹' (polarEquiv hm '' (Metric.ball (0 : Fin 3 → ℝ) (n + 1 : ℝ) ×ˢ Set.univ)) =
          Metric.ball (0 : Fin 3 → ℝ) (n + 1 : ℝ) ×ˢ Set.univ := Set.preimage_image_eq _ (polarEquiv hm).injective
      have hm_set : MeasurableSet (polarEquiv hm '' (Metric.ball (0 : Fin 3 → ℝ) (n + 1 : ℝ) ×ˢ Set.univ)) :=
        (polarEquiv hm).toMeasurableEquiv.measurableSet_image.mpr (measurableSet_ball.prod MeasurableSet.univ)
      rw [sl2Measure, Measure.map_apply (polarEquiv hm).continuous.measurable hm_set, hpre, Measure.prod_prod,
        show su2Haar Set.univ = 1 from measure_univ, mul_one]
      exact (lorentzInvMeasure_le_volume hm _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
    spanning := Set.eq_univ_of_forall fun A => Set.mem_iUnion.mpr (by
      obtain ⟨n, hn⟩ := exists_nat_gt (dist ((polarEquiv hm).symm A).1 (0 : Fin 3 → ℝ))
      exact ⟨n, (polarEquiv hm).symm A, ⟨Metric.mem_ball.mpr (hn.trans (lt_add_one _)), trivial⟩, (polarEquiv hm).apply_symm_apply A⟩) }⟩⟩

lemma neZero_sl2Measure {m : ℝ} (hm : 0 < m) : NeZero (sl2Measure hm) := ⟨by
  intro h0
  have huniv : sl2Measure hm Set.univ = 0 := by rw [h0]; rfl
  rw [sl2Measure, Measure.map_apply (polarEquiv hm).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, show (Set.univ : Set ((Fin 3 → ℝ) × SU2)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
    Measure.prod_prod, show su2Haar Set.univ = 1 from measure_univ, mul_one] at huniv
  exact lorentzInvMeasure_ne_zero hm (Measure.measure_univ_eq_zero.mp huniv)⟩

lemma isMulLeftInvariant_sl2Measure {m : ℝ} (hm : 0 < m) : Measure.IsMulLeftInvariant (sl2Measure hm) := by
  refine ⟨fun A => ?_⟩
  let T : (Fin 3 → ℝ) × SU2 → (Fin 3 → ℝ) × SU2 :=
    fun p => (boostSpatial hm A p.1, wignerRotSU2 hm A (massShellChart hm p.1) * p.2)
  have hT_cont : Continuous T :=
    ((continuous_boostSpatial hm A).comp continuous_fst).prodMk
      (((continuous_wignerRotSU2_joint hm).comp (continuous_const.prodMk continuous_fst)).mul continuous_snd)
  have hcomp : (fun B : SL2C => A * B) ∘ polarEquiv hm = polarEquiv hm ∘ T :=
    funext fun p => polarEquiv_mul_left hm A p.1 p.2
  have hT_mp : Measure.map T ((lorentzInvMeasure m).prod su2Haar) = (lorentzInvMeasure m).prod su2Haar := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hT_cont.measurable hS, Measure.prod_apply (hT_cont.measurable hS), Measure.prod_apply hS]
    have hinner (q : Fin 3 → ℝ) :
        su2Haar (Prod.mk q ⁻¹' (T ⁻¹' S)) = su2Haar (Prod.mk (boostSpatial hm A q) ⁻¹' S) := by
      have hset : Prod.mk q ⁻¹' (T ⁻¹' S) =
          (fun u : SU2 => wignerRotSU2 hm A (massShellChart hm q) * u) ⁻¹' (Prod.mk (boostSpatial hm A q) ⁻¹' S) := rfl
      rw [hset, measure_preimage_mul]
    simp_rw [hinner]
    exact (measurePreserving_boostSpatial hm A).lintegral_comp (measurable_measure_prodMk_left hS)
  rw [sl2Measure, Measure.map_map (continuous_const_mul A).measurable (polarEquiv hm).continuous.measurable,
    hcomp, ← Measure.map_map (polarEquiv hm).continuous.measurable hT_cont.measurable, hT_mp]

end MackeyPolar

/-! ### Section 3: Almost-Everywhere `SU(2)` Homomorphism Triviality -/

/-- **Almost-Everywhere `SU(2)` Character Triviality:** Any function `χ : SU2 → Circle` satisfying
`χ (u * v) = χ u * χ v` for `(μ × μ)`-almost every `(u, v)` with respect to a left-invariant
probability measure `μ` on `SU2` agrees almost everywhere with a genuine group homomorphism
`SU2 →* Circle`, hence equals `1` almost everywhere by `su2_hom_circle_trivial`. -/
theorem su2_ae_hom_circle_trivial [MeasurableSpace SU2] [MeasurableMul₂ SU2]
    (μ : Measure SU2) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {χ : SU2 → Circle} (hχ : ∀ᵐ p ∂(μ.prod μ), χ (p.1 * p.2) = χ p.1 * χ p.2) :
    ∀ᵐ g ∂μ, χ g = 1 := by
  have hE : ∀ᵐ u ∂μ, ∀ᵐ v ∂μ, χ (u * v) = χ u * χ v := Measure.ae_ae_of_ae_prod hχ
  let E : Set SU2 := {u : SU2 | ∀ᵐ v ∂μ, χ (u * v) = χ u * χ v}
  have hE_ae : ∀ᵐ u ∂μ, u ∈ E := hE
  have hshift (g : SU2) : ∀ᵐ x ∂μ, g * x ∈ E :=
    (measurePreserving_mul_left μ g).quasiMeasurePreserving.ae hE_ae
  have hex (g : SU2) : ∃ x : SU2, x ∈ E ∧ g * x ∈ E := (hE_ae.and (hshift g)).exists
  have hwd (g x₁ x₂ : SU2) (hx₁ : x₁ ∈ E) (hgx₁ : g * x₁ ∈ E) (hx₂ : x₂ ∈ E) (hgx₂ : g * x₂ ∈ E) :
      χ (g * x₁) * (χ x₁)⁻¹ = χ (g * x₂) * (χ x₂)⁻¹ := by
    have hx₁' : ∀ᵐ v ∂μ, χ (x₁ * v) = χ x₁ * χ v := hx₁
    have hgx₁' : ∀ᵐ v ∂μ, χ (g * x₁ * v) = χ (g * x₁) * χ v := hgx₁
    have h2 := (measurePreserving_mul_left μ (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hx₂
    have hg2 := (measurePreserving_mul_left μ (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hgx₂
    obtain ⟨y, hy1, hgy1, hy2, hgy2⟩ := (hx₁'.and (hgx₁'.and (h2.and hg2))).exists
    have hmul1 : x₂ * (x₂⁻¹ * x₁ * y) = x₁ * y := by group
    have hmul2 : g * x₂ * (x₂⁻¹ * x₁ * y) = g * x₁ * y := by group
    rw [hmul1] at hy2; rw [hmul2] at hgy2
    calc χ (g * x₁) * (χ x₁)⁻¹
        = (χ (g * x₁) * χ y) * (χ x₁ * χ y)⁻¹ := by group
      _ = χ (g * x₁ * y) * (χ (x₁ * y))⁻¹ := by rw [← hgy1, ← hy1]
      _ = (χ (g * x₂) * χ (x₂⁻¹ * x₁ * y)) * (χ x₂ * χ (x₂⁻¹ * x₁ * y))⁻¹ := by rw [hgy2, hy2]
      _ = χ (g * x₂) * (χ x₂)⁻¹ := by group
  let χ₀Fun (g : SU2) : Circle := χ (g * (hex g).choose) * (χ (hex g).choose)⁻¹
  have hχ₀_eq (g x : SU2) (hx : x ∈ E) (hgx : g * x ∈ E) : χ₀Fun g = χ (g * x) * (χ x)⁻¹ :=
    hwd g (hex g).choose x (hex g).choose_spec.1 (hex g).choose_spec.2 hx hgx
  let χ₀ : SU2 →* Circle :=
    { toFun := χ₀Fun
      map_one' := by
        obtain ⟨x, hx⟩ := hE_ae.exists
        rw [hχ₀_eq 1 x hx (by simpa using hx), one_mul, mul_inv_cancel]
      map_mul' := fun g₁ g₂ => by
        obtain ⟨x, hx, hg₂x, hg₁₂x⟩ := (hE_ae.and ((hshift g₂).and (hshift (g₁ * g₂)))).exists
        have hg₁_g₂x : g₁ * (g₂ * x) ∈ E := by simpa [mul_assoc] using hg₁₂x
        rw [hχ₀_eq (g₁ * g₂) x hx hg₁₂x, hχ₀_eq g₁ (g₂ * x) hg₂x hg₁_g₂x, hχ₀_eq g₂ x hx hg₂x, mul_assoc]
        group }
  refine hE_ae.mono fun g hg => ?_
  obtain ⟨x, hx, hgx, hmul⟩ := (hE_ae.and ((hshift g).and hg)).exists
  have h1 : χ₀ g = χ g := by
    change χ₀Fun g = χ g
    rw [hχ₀_eq g x hx hgx, hmul, mul_inv_cancel_right]
  rw [← h1, su2_hom_circle_trivial χ₀ g]

/-! ### Section 4: Jointly Measurable Representative for Continuous `Lp` Families -/

/-- For any continuous map `Φ : X → Lp ℂ 2 μ` from a separable Borel space `X`, there exists a
jointly measurable function `F : X × Y → ℂ` representing `Φ x` almost everywhere for every `x : X`. -/
theorem continuous_lp_joint_measurable
    {X Y : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {Φ : X → Lp ℂ 2 μ} (hΦ : Continuous Φ) :
    ∃ F : X × Y → ℂ, Measurable F ∧ ∀ x : X, (fun y => F (x, y)) =ᵐ[μ] Φ x := by
  classical
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq X
  let rad (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k + 1)
  have hrad_pos (k : ℕ) : 0 < rad k := by positivity
  let U : ℕ → ℕ → Set X := fun k n => (fun x => ‖Φ x - Φ (seq n)‖) ⁻¹' Set.Iio (rad k)
  have hU_open (k n : ℕ) : IsOpen (U k n) :=
    isOpen_Iio.preimage ((hΦ.sub continuous_const).norm)
  have hex (k : ℕ) (x : X) : ∃ n : ℕ, x ∈ U k n := by
    let V : Set X := (fun z => ‖Φ z - Φ x‖) ⁻¹' Set.Iio (rad k)
    have hV_open : IsOpen V := isOpen_Iio.preimage ((hΦ.sub continuous_const).norm)
    have hxV : x ∈ V := by simp [V, hrad_pos k]
    obtain ⟨n, hn⟩ := hseq.exists_mem_open hV_open ⟨x, hxV⟩
    exact ⟨n, by simpa [U, V, norm_sub_rev] using hn⟩
  let idx : ℕ → X → ℕ := fun k x => Nat.find (hex k x)
  have hidx_spec (k : ℕ) (x : X) : ‖Φ x - Φ (seq (idx k x))‖ < rad k := Nat.find_spec (hex k x)
  have hidx_m (k : ℕ) : Measurable (idx k) := by
    refine measurable_to_countable' fun n => ?_
    have hpre : idx k ⁻¹' {n} = U k n ∩ ⋂ j : ℕ, ⋂ (_ : j < n), (U k j)ᶜ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      exact Nat.find_eq_iff (hex k x)
    rw [hpre]
    exact (hU_open k n).measurableSet.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hU_open k j).measurableSet.compl)
  let fn : ℕ → Y → ℂ := fun n => (Lp.aestronglyMeasurable (Φ (seq n))).mk (Φ (seq n))
  have hfn_m (n : ℕ) : Measurable (fn n) := (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable
  have hfn_ae (n : ℕ) : Φ (seq n) =ᵐ[μ] fn n := (Lp.aestronglyMeasurable _).ae_eq_mk
  let Fseq : ℕ → X × Y → ℂ := fun k p => fn (idx k p.1) p.2
  have hFseq_m (k : ℕ) : Measurable (Fseq k) := by
    intro s hs
    have hpre : Fseq k ⁻¹' s = ⋃ n : ℕ, (idx k ⁻¹' {n}) ×ˢ (fn n ⁻¹' s) := by
      ext ⟨x, y⟩; simp [Fseq]
    rw [hpre]
    exact MeasurableSet.iUnion fun n => ((hidx_m k) (measurableSet_singleton n)).prod ((hfn_m n) hs)
  let F : X × Y → ℂ := fun p => limUnder atTop (fun k => Fseq k p)
  have hF_m : Measurable F :=
    (StronglyMeasurable.limUnder fun k => (hFseq_m k).stronglyMeasurable).measurable
  refine ⟨F, hF_m, fun x => ?_⟩
  have hterm (k : ℕ) : ∫⁻ y, ‖Fseq k (x, y) - Φ x y‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (k + 1)) := by
    let n := idx k x
    have hae : (fun y => ‖Fseq k (x, y) - Φ x y‖ₑ ^ 2) =ᵐ[μ] fun y => ‖(Φ (seq n) - Φ x) y‖ₑ ^ 2 := by
      filter_upwards [hfn_ae n, Lp.coeFn_sub (Φ (seq n)) (Φ x)] with y hy1 hy2
      change ‖fn n y - Φ x y‖ₑ ^ 2 = ‖(Φ (seq n) - Φ x) y‖ₑ ^ 2
      rw [← hy1, hy2, Pi.sub_apply]
    rw [lintegral_congr_ae hae]
    have hnorm_sq : ∫⁻ y, ‖(Φ (seq n) - Φ x) y‖ₑ ^ 2 ∂μ = (eLpNorm (Φ (seq n) - Φ x) 2 μ) ^ 2 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
      simp_rw [ENNReal.rpow_two]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [hnorm_sq, show eLpNorm (Φ (seq n) - Φ x) 2 μ = ENNReal.ofReal ‖Φ (seq n) - Φ x‖ by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]]
    rw [← ENNReal.ofReal_pow (norm_nonneg _), norm_sub_rev]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖Φ x - Φ (seq n)‖ ^ 2 ≤ (rad k) ^ 2 := by nlinarith [hidx_spec k x, norm_nonneg (Φ x - Φ (seq n))]
      _ = (1 / 4 : ℝ) ^ (k + 1) := by
        dsimp [rad]; rw [one_div, inv_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, one_div, inv_pow]; norm_num
  have hterm_m (k : ℕ) : AEMeasurable (fun y => ‖Fseq k (x, y) - Φ x y‖ₑ ^ 2) μ :=
    (((hFseq_m k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.sub
      (Lp.aestronglyMeasurable (Φ x))).enorm.pow_const 2
  have hsum_lt : ∫⁻ y, ∑' k : ℕ, ‖Fseq k (x, y) - Φ x y‖ₑ ^ 2 ∂μ < ∞ := by
    rw [lintegral_tsum hterm_m]
    refine (ENNReal.tsum_le_tsum hterm).trans_lt ?_
    have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom]
    exact ENNReal.ofReal_lt_top
  refine (ae_lt_top' (AEMeasurable.tsum hterm_m) hsum_lt.ne).mono fun y hy => ?_
  have hsum_nn : Summable (fun k : ℕ => ‖Fseq k (x, y) - Φ x y‖₊ ^ 2) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [enorm_eq_nnnorm, ENNReal.coe_pow] using hy.ne)
  have hsum_real : Summable (fun k : ℕ => ‖Fseq k (x, y) - Φ x y‖ ^ 2) := by
    simpa [NNReal.coe_pow] using NNReal.summable_coe.mpr hsum_nn
  have hsq0 : Tendsto (fun k => ‖Fseq k (x, y) - Φ x y‖ ^ 2) atTop (nhds 0) := hsum_real.tendsto_atTop_zero
  have hnorm0 : Tendsto (fun k => ‖Fseq k (x, y) - Φ x y‖) atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  have hlim : Tendsto (fun k => Fseq k (x, y)) atTop (nhds (Φ x y)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0
  exact hlim.limUnder_eq

end
end EverythingIsALie.Spacetime.Wigner