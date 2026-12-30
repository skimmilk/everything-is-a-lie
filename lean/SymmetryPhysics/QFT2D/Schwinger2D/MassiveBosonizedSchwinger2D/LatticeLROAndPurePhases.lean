/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeUniformLRO

/-!
# Pure-Phase Conditioned Measures `μ_+`, `μ_-` and Uniform Spontaneous Magnetization at `θ = π`

Constructs the CP-conjugate pure-phase conditioned measures `latCosinePlusMeasure` and
`latCosineMinusMeasure` on `{± ∑ x, φ x > 0}`, verifies their exact probability normalization,
CP conjugacy (`φ ↦ -φ` maps `μ_+` to `μ_-`), automorphism invariance, convex mixture
`P = (1 / 2) μ_+ + (1 / 2) μ_-`, and proves volume-uniform spontaneous magnetization
`∫ φ p ∂μ_+ ≥ ssbMagConst m_γ β > 0 > -ssbMagConst m_γ β ≥ ∫ φ p ∂μ_-` from
`latCosine_uniform_lro` (`LatticeUniformLRO`).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Total magnetization sum `∑ x, φ x` on `Lat2D N`. -/
def latSumField {N : ℕ} (φ : LatField N) : ℝ := ∑ x : Lat2D N, φ x

lemma measurable_latSumField (N : ℕ) : Measurable (latSumField (N := N)) :=
  Finset.measurable_sum Finset.univ fun x _ => measurable_pi_apply x

/-- The hyperplane `{φ | ∑ x, φ x = 0}` has measure zero under `latCosineMeasure N` (`N ≥ 1`). -/
lemma latCosineMeasure_sum_eq_zero {N : ℕ} (hN : 1 ≤ N) (κ m_γ μ β θ : ℝ) :
    latCosineMeasure N κ m_γ μ β θ {φ : LatField N | latSumField φ = 0} = 0 := by
  let z0 : Lat2D N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let sp : LatField N ≃ᵐ ℝ × ({w : Lat2D N // ¬ w = z0} → ℝ) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Lat2D N => ℝ) (fun w => w = z0)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.funUnique {w : Lat2D N // w = z0} ℝ) (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving sp (volume : Measure (LatField N)) (volume.prod volume) := by
    have h1 : MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Lat2D N => ℝ) (fun w => w = z0))
        (volume : Measure (LatField N))
        ((volume : Measure ({w : Lat2D N // w = z0} → ℝ)).prod (volume : Measure ({w : Lat2D N // ¬ w = z0} → ℝ))) := by
      convert MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Lat2D N => ℝ) (fun w => w = z0)
      · rfl
      · convert (Measure.volume_eq_prod ({w : Lat2D N // w = z0} → ℝ) ({w : Lat2D N // ¬ w = z0} → ℝ)).symm
    exact ((MeasureTheory.volume_preserving_funUnique {w : Lat2D N // w = z0} ℝ).prod (MeasurePreserving.id _)).comp h1
  have hvol0 : (volume : Measure (LatField N)) {φ : LatField N | latSumField φ = 0} = 0 := by
    let S : Set (LatField N) := {φ | latSumField φ = 0}
    have hSm : MeasurableSet S := measurableSet_eq_fun (measurable_latSumField N) measurable_const
    have h1 : (volume : Measure (LatField N)) S = (volume.prod volume) (sp.symm ⁻¹' S) := by
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable (sp.symm.measurable hSm)]
      congr 1; ext φ; simp
    rw [h1, Measure.prod_apply_symm (sp.symm.measurable hSm)]
    have hzero : ∀ ψ : {w : Lat2D N // ¬ w = z0} → ℝ,
        (volume : Measure ℝ) ((fun t : ℝ => (t, ψ)) ⁻¹' (sp.symm ⁻¹' S)) = 0 := fun ψ => by
      have hslice : (fun t : ℝ => (t, ψ)) ⁻¹' (sp.symm ⁻¹' S) = {-(∑ w : {w : Lat2D N // ¬ w = z0}, ψ w)} := by
        ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, S, Set.mem_ofPred_eq, latSumField]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
        have h0 : sp.symm (t, ψ) z0 = t := congrArg Prod.fst (sp.apply_symm_apply (t, ψ))
        have hrest : ∑ x ∈ Finset.univ.erase z0, sp.symm (t, ψ) x = ∑ w : {w : Lat2D N // ¬ w = z0}, ψ w :=
          Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_erase.mp hx).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun w _ => ⟨w.1, Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
            (fun x hx => congrArg (fun r : ℝ × ({w : Lat2D N // ¬ w = z0} → ℝ) => r.2 ⟨x, (Finset.mem_erase.mp hx).1⟩)
              (sp.apply_symm_apply (t, ψ)))
        rw [h0, hrest]; constructor <;> intro h <;> linarith
      rw [hslice, Real.volume_singleton]
    exact (lintegral_congr hzero).trans lintegral_zero
  have hSm : MeasurableSet {φ : LatField N | latSumField φ = 0} :=
    measurableSet_eq_fun (measurable_latSumField N) measurable_const
  unfold latCosineMeasure
  rw [withDensity_apply _ hSm, setLIntegral_measure_zero _ _ hvol0]

/-- Exact probability `1 / 2` of the positive and negative magnetization half-spaces at `θ = π`. -/
lemma latCosineMeasure_sum_pos_eq_half {N : ℕ} (hN : 1 ≤ N) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β : ℝ) :
    latCosineMeasure N κ m_γ μ β Real.pi {φ : LatField N | 0 < latSumField φ} = 1 / 2 ∧
    latCosineMeasure N κ m_γ μ β Real.pi {φ : LatField N | latSumField φ < 0} = 1 / 2 := by
  let P := latCosineMeasure N κ m_γ μ β Real.pi
  have _ := isProbabilityMeasure_latCosineMeasure N hκ hm μ β Real.pi
  let Spos : Set (LatField N) := {φ | 0 < latSumField φ}
  let Sneg : Set (LatField N) := {φ | latSumField φ < 0}
  let Szero : Set (LatField N) := {φ | latSumField φ = 0}
  have hmPos : MeasurableSet Spos := measurableSet_lt measurable_const (measurable_latSumField N)
  have hmNeg : MeasurableSet Sneg := measurableSet_lt (measurable_latSumField N) measurable_const
  have hmZero : MeasurableSet Szero := measurableSet_eq_fun (measurable_latSumField N) measurable_const
  have hsym : P Sneg = P Spos := by
    have hpre : Sneg = (fun φ : LatField N => -φ) ⁻¹' Spos := by
      ext φ; simp only [Sneg, Spos, Set.mem_ofPred_eq, Set.mem_preimage, latSumField, Pi.neg_apply,
        Finset.sum_neg_distrib, Left.neg_pos_iff]
    have hm_neg : Measurable (fun φ : LatField N => -φ) :=
      measurable_pi_lambda _ fun x => (measurable_pi_apply x).neg
    rw [hpre, ← Measure.map_apply hm_neg hmPos, latCosineMeasure_cp_pi]
  have huniv : Spos ∪ Sneg ∪ Szero = Set.univ := by
    ext φ; simp only [Spos, Sneg, Szero, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy 0 (latSumField φ) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr h)
  have hsum1 : P Spos + P Sneg = 1 := by
    have h1 : P (Spos ∪ Sneg ∪ Szero) = 1 := by rw [huniv, measure_univ]
    rw [measure_union (Set.disjoint_left.mpr fun φ h1 h2 => by
          rcases h1 with h1 | h1 <;> simp only [Spos, Sneg, Szero, Set.mem_ofPred_eq] at h1 h2 <;> linarith) hmZero,
      latCosineMeasure_sum_eq_zero hN κ m_γ μ β Real.pi, add_zero,
      measure_union (Set.disjoint_left.mpr fun φ h1 h2 => by
          simp only [Spos, Sneg, Set.mem_ofPred_eq] at h1 h2; linarith) hmNeg] at h1
    exact h1
  rw [hsym] at hsum1
  have hpos_half : P Spos = 1 / 2 := by
    have h2 : (2 : ℝ≥0∞) * P Spos = 1 := by rw [two_mul]; exact hsum1
    have hmul := congrArg (fun x => (2 : ℝ≥0∞)⁻¹ * x) h2
    simp only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num),
      one_mul, mul_one] at hmul
    rw [one_div]; exact hmul
  exact ⟨hpos_half, hsym.trans hpos_half⟩

/-- Pure-phase `+` measure at `θ = π`, obtained by conditioning on `{∑ x, φ x > 0}`. -/
def latCosinePlusMeasure (N : ℕ) (κ m_γ μ β : ℝ) : Measure (LatField N) :=
  (latCosineMeasure N κ m_γ μ β Real.pi)[|{φ : LatField N | 0 < latSumField φ}]

/-- Pure-phase `-` measure at `θ = π`, obtained by conditioning on `{∑ x, φ x < 0}`. -/
def latCosineMinusMeasure (N : ℕ) (κ m_γ μ β : ℝ) : Measure (LatField N) :=
  (latCosineMeasure N κ m_γ μ β Real.pi)[|{φ : LatField N | latSumField φ < 0}]

lemma isProbabilityMeasure_latCosinePlusMeasure {N : ℕ} (hN : 1 ≤ N) {κ m_γ : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m_γ) (μ β : ℝ) :
    IsProbabilityMeasure (latCosinePlusMeasure N κ m_γ μ β) := by
  have _ := isProbabilityMeasure_latCosineMeasure N hκ hm μ β Real.pi
  have hhalf := (latCosineMeasure_sum_pos_eq_half hN hκ hm μ β).1
  exact cond_isProbabilityMeasure (by rw [hhalf]; norm_num)

lemma isProbabilityMeasure_latCosineMinusMeasure {N : ℕ} (hN : 1 ≤ N) {κ m_γ : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m_γ) (μ β : ℝ) :
    IsProbabilityMeasure (latCosineMinusMeasure N κ m_γ μ β) := by
  have _ := isProbabilityMeasure_latCosineMeasure N hκ hm μ β Real.pi
  have hhalf := (latCosineMeasure_sum_pos_eq_half hN hκ hm μ β).2
  exact cond_isProbabilityMeasure (by rw [hhalf]; norm_num)

/-- Exact CP conjugacy between the two pure-phase measures: `φ ↦ -φ` sends `μ_+` to `μ_-`. -/
theorem latCosinePlusMeasure_map_neg {N : ℕ} (hN : 1 ≤ N) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β : ℝ) :
    (latCosinePlusMeasure N κ m_γ μ β).map (fun φ : LatField N => -φ) =
      latCosineMinusMeasure N κ m_γ μ β := by
  let P := latCosineMeasure N κ m_γ μ β Real.pi
  have hhalf := latCosineMeasure_sum_pos_eq_half hN hκ hm μ β
  have hm_neg : Measurable (fun φ : LatField N => -φ) :=
    measurable_pi_lambda _ fun x => (measurable_pi_apply x).neg
  ext s hs
  rw [Measure.map_apply hm_neg hs]
  unfold latCosinePlusMeasure latCosineMinusMeasure ProbabilityTheory.cond
  simp only [Measure.smul_apply, Measure.restrict_apply (hm_neg hs), Measure.restrict_apply hs,
    smul_eq_mul, hhalf.1, hhalf.2]
  congr 1
  have hpre : (fun φ : LatField N => -φ) ⁻¹' s ∩ {φ | 0 < latSumField φ} =
      (fun φ : LatField N => -φ) ⁻¹' (s ∩ {φ | latSumField φ < 0}) := by
    ext φ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, latSumField, Pi.neg_apply,
      Finset.sum_neg_distrib, neg_lt_zero]
  rw [hpre, ← Measure.map_apply hm_neg (hs.inter (measurableSet_lt (measurable_latSumField N) measurable_const)),
    latCosineMeasure_cp_pi]

/-- Automorphism invariance of `latCosinePlusMeasure` under any bond-preserving lattice bijection. -/
theorem latCosinePlusMeasure_map_equiv {N : ℕ} (_hN : 1 ≤ N) (e : Lat2D N ≃ Lat2D N)
    {κ m_γ : ℝ} (_hκ : 0 ≤ κ) (_hm : 0 < m_γ) (μ β : ℝ)
    (hkin : ∀ φ : LatField N, latKinAction κ (fun x => φ (e x)) = latKinAction κ φ) :
    (latCosinePlusMeasure N κ m_γ μ β).map (fun φ : LatField N => fun x => φ (e x)) =
      latCosinePlusMeasure N κ m_γ μ β := by
  have hm_e : Measurable (fun φ : LatField N => fun x => φ (e x)) :=
    measurable_pi_lambda _ fun x => measurable_pi_apply (e x)
  have hsum_inv : ∀ φ : LatField N, latSumField (fun x => φ (e x)) = latSumField φ := fun φ =>
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  ext s hs
  rw [Measure.map_apply hm_e hs]
  unfold latCosinePlusMeasure ProbabilityTheory.cond
  simp only [Measure.smul_apply, Measure.restrict_apply (hm_e hs), Measure.restrict_apply hs, smul_eq_mul]
  congr 1
  have hpre : (fun φ : LatField N => fun x => φ (e x)) ⁻¹' s ∩ {φ | 0 < latSumField φ} =
      (fun φ : LatField N => fun x => φ (e x)) ⁻¹' (s ∩ {φ | 0 < latSumField φ}) := by
    ext φ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hsum_inv]
  rw [hpre, ← Measure.map_apply hm_e (hs.inter (measurableSet_lt measurable_const (measurable_latSumField N))),
    latCosineMeasure_map_equiv e κ m_γ μ β Real.pi hkin]

/-- Exact convex decomposition `∫ f ∂P = (1 / 2) ∫ f ∂μ_+ + (1 / 2) ∫ f ∂μ_-` and `L¹` transfer. -/
lemma integral_latCosinePlus_eq {N : ℕ} (hN : 1 ≤ N) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β : ℝ) (f : LatField N → ℝ) :
    ∫ φ, f φ ∂latCosinePlusMeasure N κ m_γ μ β =
      2 * ∫ φ in {φ : LatField N | 0 < latSumField φ}, f φ ∂latCosineMeasure N κ m_γ μ β Real.pi := by
  have hhalf := (latCosineMeasure_sum_pos_eq_half hN hκ hm μ β).1
  unfold latCosinePlusMeasure ProbabilityTheory.cond
  rw [hhalf, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, inv_div, div_one, smul_eq_mul]

lemma integral_latCosineMinus_eq {N : ℕ} (hN : 1 ≤ N) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β : ℝ) (f : LatField N → ℝ) :
    ∫ φ, f φ ∂latCosineMinusMeasure N κ m_γ μ β =
      2 * ∫ φ in {φ : LatField N | latSumField φ < 0}, f φ ∂latCosineMeasure N κ m_γ μ β Real.pi := by
  have hhalf := (latCosineMeasure_sum_pos_eq_half hN hκ hm μ β).2
  unfold latCosineMinusMeasure ProbabilityTheory.cond
  rw [hhalf, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_ofNat, inv_div, div_one, smul_eq_mul]

lemma integral_latCosine_eq_avg_plus_minus {N : ℕ} (hN : 1 ≤ N) {κ m_γ : ℝ} (hκ : 0 ≤ κ)
    (hm : 0 < m_γ) (μ β : ℝ) {f : LatField N → ℝ}
    (hf : Integrable f (latCosineMeasure N κ m_γ μ β Real.pi)) :
    (1 / 2 : ℝ) * (∫ φ, f φ ∂latCosinePlusMeasure N κ m_γ μ β) +
      (1 / 2 : ℝ) * (∫ φ, f φ ∂latCosineMinusMeasure N κ m_γ μ β) =
      ∫ φ, f φ ∂latCosineMeasure N κ m_γ μ β Real.pi := by
  rw [integral_latCosinePlus_eq hN hκ hm μ β f, integral_latCosineMinus_eq hN hκ hm μ β f]
  have hmNeg : MeasurableSet {φ : LatField N | latSumField φ < 0} :=
    measurableSet_lt (measurable_latSumField N) measurable_const
  have hdisj : Disjoint {φ : LatField N | 0 < latSumField φ} {φ | latSumField φ < 0} :=
    Set.disjoint_left.mpr fun φ h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  have hadd := setIntegral_union hdisj hmNeg hf.integrableOn hf.integrableOn
  have hae : ({φ : LatField N | 0 < latSumField φ} ∪ {φ | latSumField φ < 0} : Set (LatField N)) =ᵐ[latCosineMeasure N κ m_γ μ β Real.pi] Set.univ := by
    rw [ae_eq_univ]
    have hcompl : ({φ : LatField N | 0 < latSumField φ} ∪ {φ | latSumField φ < 0})ᶜ =
        {φ : LatField N | latSumField φ = 0} := by
      ext φ; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt]
      constructor <;> intro h <;> [linarith; exact ⟨h.le, h.ge⟩]
    rw [hcompl]; exact latCosineMeasure_sum_eq_zero hN κ m_γ μ β Real.pi
  have huniv : ∫ φ in ({φ : LatField N | 0 < latSumField φ} ∪ {φ | latSumField φ < 0}), f φ
        ∂latCosineMeasure N κ m_γ μ β Real.pi =
      ∫ φ, f φ ∂latCosineMeasure N κ m_γ μ β Real.pi := by
    rw [setIntegral_congr_set hae, setIntegral_univ]
  linarith

/-- Uniform spontaneous magnetization constant `c₁(m_γ, β) = (5 / 16) (π / (2 β))³ / √C₄ > 0`. -/
def ssbMagConst (m_γ β : ℝ) : ℝ :=
  (5 / 16) * (Real.pi / (2 * β)) ^ 3 / Real.sqrt (ssbEvenMomentBound m_γ β 2)

lemma ssbMagConst_pos {m_γ β : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) : 0 < ssbMagConst m_γ β := by
  unfold ssbMagConst
  have hC₄ := ssbEvenMomentBound_pos hm hβ 2
  positivity

/-- **Volume-Uniform Pure-Phase Spontaneous Magnetization at `θ = π` (`latCosinePlus_mag_ge`):**
whenever `∫ φ p * φ q ∂P ≥ (π / (2 β))² / 2` for all `p, q : Lat2D (4 * k)`, the pure-phase
conditioned measures `μ_+`, `μ_-` satisfy
`∫ φ p ∂μ_+ ≥ ssbMagConst m_γ β > 0 > -ssbMagConst m_γ β ≥ ∫ φ p ∂μ_-` for EVERY site `p`. -/
theorem latCosinePlus_mag_ge {k : ℕ} (hk : 1 ≤ k) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (hlro : ∀ p q : Lat2D (4 * k),
      (Real.pi / (2 * β)) ^ 2 / 2 ≤
        ∫ φ : LatField (4 * k), φ p * φ q ∂latCosineMeasure (4 * k) κ m_γ μ β Real.pi)
    (p : Lat2D (4 * k)) :
    ssbMagConst m_γ β ≤ ∫ φ : LatField (4 * k), φ p ∂latCosinePlusMeasure (4 * k) κ m_γ μ β ∧
    ∫ φ : LatField (4 * k), φ p ∂latCosineMinusMeasure (4 * k) κ m_γ μ β ≤ -ssbMagConst m_γ β := by
  let P := latCosineMeasure (4 * k) κ m_γ μ β Real.pi
  let μp := latCosinePlusMeasure (4 * k) κ m_γ μ β
  let μm := latCosineMinusMeasure (4 * k) κ m_γ μ β
  have h4k : 1 ≤ 4 * k := by omega
  set a : ℝ := Real.pi / (2 * β)
  have ha : 0 < a := by positivity
  set C₄ : ℝ := ssbEvenMomentBound m_γ β 2
  have hC₄ : 0 < C₄ := ssbEvenMomentBound_pos hm hβ 2
  set V : ℝ := (Fintype.card (Lat2D (4 * k)) : ℝ)
  have hV_pos : 0 < V := Nat.cast_pos.mpr (by simp [Lat2D]; positivity)
  let M : LatField (4 * k) → ℝ := fun φ => V⁻¹ * latSumField φ
  -- Step 1: `∫ M² ∂P ≥ a² / 2`
  have hM2_eq : (fun φ : LatField (4 * k) => (M φ) ^ 2) =
      fun φ => V⁻¹ ^ 2 * ∑ x : Lat2D (4 * k), ∑ y : Lat2D (4 * k), φ x * φ y :=
    funext fun φ => by
      dsimp only [M, latSumField]; rw [mul_pow, sq (∑ x : Lat2D (4 * k), φ x), Finset.sum_mul_sum]
  have hM2_int : Integrable (fun φ => (M φ) ^ 2) P := by
    rw [hM2_eq]; refine (integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_).const_mul _
    exact (integrable_prod_latCosineMeasure hκ hm μ β Real.pi 2 ![x, y]).congr
      (Eventually.of_forall fun φ => by simp [Fin.prod_univ_two])
  have hEM2 : a ^ 2 / 2 ≤ ∫ φ, (M φ) ^ 2 ∂P := by
    rw [hM2_eq, integral_const_mul, integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      (integrable_prod_latCosineMeasure hκ hm μ β Real.pi 2 ![x, y]).congr
        (Eventually.of_forall fun φ => by simp [Fin.prod_univ_two])]
    have hsum_ge : V ^ 2 * (a ^ 2 / 2) ≤ ∑ x : Lat2D (4 * k), ∫ φ, (∑ y : Lat2D (4 * k), φ x * φ y) ∂P := by
      calc V ^ 2 * (a ^ 2 / 2)
          = ∑ _x : Lat2D (4 * k), ∑ _y : Lat2D (4 * k), (a ^ 2 / 2) := by
              simp [V, sq, Finset.sum_const]; ring
        _ ≤ ∑ x : Lat2D (4 * k), ∑ y : Lat2D (4 * k), ∫ φ, φ x * φ y ∂P :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hlro x y
        _ = ∑ x : Lat2D (4 * k), ∫ φ, (∑ y : Lat2D (4 * k), φ x * φ y) ∂P :=
            Finset.sum_congr rfl fun x _ => (integral_finsetSum _ fun y _ =>
              (integrable_prod_latCosineMeasure hκ hm μ β Real.pi 2 ![x, y]).congr
                (Eventually.of_forall fun φ => by simp [Fin.prod_univ_two])).symm
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : 0 ≤ V⁻¹ ^ 2)
    refine le_trans (le_of_eq ?_) hmul
    field_simp [hV_pos.ne']
  -- Step 2: `∫ M⁴ ∂P ≤ C₄` via two applications of finite Cauchy-Schwarz `(∑ u)² ≤ V ∑ u²`
  have hcs_gen : ∀ g : Lat2D (4 * k) → ℝ, (∑ x : Lat2D (4 * k), g x) ^ 2 ≤ V * ∑ x : Lat2D (4 * k), (g x) ^ 2 := fun g => by
    have hnn : 0 ≤ ∑ x : Lat2D (4 * k), ∑ y : Lat2D (4 * k), (g x - g y) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x : Lat2D (4 * k), ∑ y : Lat2D (4 * k), (g x - g y) ^ 2 =
        2 * V * ∑ x : Lat2D (4 * k), (g x) ^ 2 - 2 * (∑ x : Lat2D (4 * k), g x) ^ 2 := by
      have h1 : ∀ x : Lat2D (4 * k), ∑ y : Lat2D (4 * k), (g x - g y) ^ 2 =
          V * (g x) ^ 2 - 2 * g x * (∑ y : Lat2D (4 * k), g y) + ∑ y : Lat2D (4 * k), (g y) ^ 2 := fun x => by
        calc ∑ y : Lat2D (4 * k), (g x - g y) ^ 2
            = ∑ y : Lat2D (4 * k), ((g x) ^ 2 - 2 * g x * g y + (g y) ^ 2) :=
                Finset.sum_congr rfl fun y _ => by ring
          _ = (∑ _y : Lat2D (4 * k), (g x) ^ 2) - (∑ y : Lat2D (4 * k), 2 * g x * g y) +
                ∑ y : Lat2D (4 * k), (g y) ^ 2 := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = V * (g x) ^ 2 - 2 * g x * (∑ y : Lat2D (4 * k), g y) + ∑ y : Lat2D (4 * k), (g y) ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      calc ∑ x : Lat2D (4 * k), ∑ y : Lat2D (4 * k), (g x - g y) ^ 2
          = ∑ x : Lat2D (4 * k), (V * (g x) ^ 2 - 2 * g x * (∑ y : Lat2D (4 * k), g y) +
              ∑ y : Lat2D (4 * k), (g y) ^ 2) := Finset.sum_congr rfl fun x _ => h1 x
        _ = (∑ x : Lat2D (4 * k), V * (g x) ^ 2) - (∑ x : Lat2D (4 * k), 2 * g x * (∑ y : Lat2D (4 * k), g y)) +
              (∑ _x : Lat2D (4 * k), ∑ y : Lat2D (4 * k), (g y) ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = V * (∑ x : Lat2D (4 * k), (g x) ^ 2) - 2 * (∑ x : Lat2D (4 * k), g x) * (∑ y : Lat2D (4 * k), g y) +
              V * (∑ y : Lat2D (4 * k), (g y) ^ 2) := by
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 2 * V * ∑ x : Lat2D (4 * k), (g x) ^ 2 - 2 * (∑ x : Lat2D (4 * k), g x) ^ 2 := by ring
    linarith
  have hM4_pt : ∀ φ : LatField (4 * k), (M φ) ^ 4 ≤ V⁻¹ * ∑ x : Lat2D (4 * k), (φ x) ^ 4 := fun φ => by
    have hcs1 := hcs_gen φ
    have hcs2 : (∑ x : Lat2D (4 * k), (φ x) ^ 2) ^ 2 ≤ V * ∑ x : Lat2D (4 * k), (φ x) ^ 4 := by
      have h := hcs_gen fun x => (φ x) ^ 2
      have h4 : ∀ x : Lat2D (4 * k), ((φ x) ^ 2) ^ 2 = (φ x) ^ 4 := fun _ => by ring
      simpa only [h4] using h
    have hsq : (∑ x : Lat2D (4 * k), φ x) ^ 4 ≤ V ^ 3 * ∑ x : Lat2D (4 * k), (φ x) ^ 4 := by
      have h1 : ((∑ x : Lat2D (4 * k), φ x) ^ 2) ^ 2 ≤ (V * ∑ x : Lat2D (4 * k), (φ x) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      have h2 : (V * ∑ x : Lat2D (4 * k), (φ x) ^ 2) ^ 2 ≤ V ^ 2 * (V * ∑ x : Lat2D (4 * k), (φ x) ^ 4) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hcs2 (sq_nonneg V)
      linarith [show ((∑ x : Lat2D (4 * k), φ x) ^ 2) ^ 2 = (∑ x : Lat2D (4 * k), φ x) ^ 4 by ring,
        show V ^ 2 * (V * ∑ x : Lat2D (4 * k), (φ x) ^ 4) = V ^ 3 * ∑ x : Lat2D (4 * k), (φ x) ^ 4 by ring]
    dsimp only [M, latSumField]; rw [mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ V⁻¹ ^ 4)
    refine hmul.trans_eq ?_; field_simp [hV_pos.ne']
  have hx4_int : ∀ x : Lat2D (4 * k), Integrable (fun φ : LatField (4 * k) => (φ x) ^ 4) P := fun x =>
    (integrable_abs_pow_latCosineMeasure hκ hm μ β Real.pi x 4).congr
      (Eventually.of_forall fun φ => by dsimp only; rw [show |φ x| ^ 4 = (|φ x| ^ 2) ^ 2 by ring, sq_abs]; ring)
  have hsum4_int : Integrable (fun φ : LatField (4 * k) => V⁻¹ * ∑ x : Lat2D (4 * k), (φ x) ^ 4) P :=
    (integrable_finsetSum Finset.univ fun x _ => hx4_int x).const_mul _
  have hM4_int : Integrable (fun φ => (M φ) ^ 4) P :=
    hsum4_int.mono' ((continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_apply x)).pow 4).aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hM4_pt φ)
  have hEM4 : ∫ φ, (M φ) ^ 4 ∂P ≤ C₄ := by
    calc ∫ φ, (M φ) ^ 4 ∂P
        ≤ ∫ φ, V⁻¹ * ∑ x : Lat2D (4 * k), (φ x) ^ 4 ∂P := integral_mono hM4_int hsum4_int hM4_pt
      _ = V⁻¹ * ∑ x : Lat2D (4 * k), ∫ φ, (φ x) ^ 4 ∂P := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun x _ => hx4_int x]
      _ ≤ V⁻¹ * ∑ _x : Lat2D (4 * k), C₄ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
            latCosine_site_even_moment_le_4k hk hκ hm hβ hμ1 hμκ x 2) (by positivity)
      _ = C₄ := by simp [V]; field_simp [hV_pos.ne']
  -- Step 3: Algebraic cubic-quartic interpolation `3 t² x² ≤ x⁴ + 2 t³ |x|` gives `∫ |M| ∂P ≥ ssbMagConst`
  have hx1_int : ∀ x : Lat2D (4 * k), Integrable (fun φ : LatField (4 * k) => |φ x|) P := fun x =>
    (integrable_abs_pow_latCosineMeasure hκ hm μ β Real.pi x 1).congr
      (Eventually.of_forall fun φ => pow_one _)
  have hM1_int : Integrable (fun φ => |M φ|) P :=
    ((integrable_finsetSum Finset.univ fun x _ => hx1_int x).const_mul V⁻¹).mono'
      (continuous_abs.comp (continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_apply x))).aestronglyMeasurable
      (Eventually.of_forall fun φ => by
        rw [Real.norm_eq_abs, abs_abs]; dsimp only [M, latSumField]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
  set t : ℝ := Real.sqrt (4 * C₄ / a ^ 2)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht_sq : t ^ 2 = 4 * C₄ / a ^ 2 := Real.sq_sqrt (by positivity)
  have hinterp : ∫ φ, (3 * t ^ 2) * (M φ) ^ 2 ∂P ≤ ∫ φ, ((M φ) ^ 4 + (2 * t ^ 3) * |M φ|) ∂P :=
    integral_mono (hM2_int.const_mul _) (hM4_int.add (hM1_int.const_mul _)) fun φ => by
      have hid : (M φ) ^ 4 + (2 * t ^ 3) * |M φ| - (3 * t ^ 2) * (M φ) ^ 2 =
          |M φ| * (|M φ| - t) ^ 2 * (|M φ| + 2 * t) := by
        have h2 : |M φ| ^ 2 = (M φ) ^ 2 := sq_abs _
        have h4 : |M φ| ^ 4 = (M φ) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2, ← pow_mul]
        rw [← h2, ← h4]; ring
      have hnn : 0 ≤ |M φ| * (|M φ| - t) ^ 2 * (|M φ| + 2 * t) := by positivity
      linarith
  rw [integral_const_mul, integral_add hM4_int (hM1_int.const_mul _), integral_const_mul] at hinterp
  have hEM1 : ssbMagConst m_γ β ≤ ∫ φ, |M φ| ∂P := by
    have hnum : 5 * C₄ ≤ 2 * t ^ 3 * ∫ φ, |M φ| ∂P := by
      have h32 : 3 * t ^ 2 * (a ^ 2 / 2) = 6 * C₄ := by rw [ht_sq]; field_simp [ha.ne']; ring
      have h3le : 3 * t ^ 2 * (a ^ 2 / 2) ≤ 3 * t ^ 2 * ∫ φ, (M φ) ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left hEM2 (by positivity)
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * t ^ 3)
    rw [mul_div_cancel_left₀ _ (by positivity)] at hdiv
    refine le_trans (le_of_eq ?_) hdiv
    unfold ssbMagConst
    have ht_eq : t = 2 * Real.sqrt C₄ / a := by
      dsimp only [t]; rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
        Real.sqrt_sq ha.le]
    have ht3 : 2 * t ^ 3 = 16 * C₄ * Real.sqrt C₄ / a ^ 3 := by
      rw [ht_eq, div_pow, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num,
        show Real.sqrt C₄ ^ 3 = C₄ * Real.sqrt C₄ by rw [pow_succ', Real.sq_sqrt hC₄.le, mul_comm]]; ring
    rw [ht3]; change (5 / 16) * a ^ 3 / Real.sqrt C₄ = 5 * C₄ / (16 * C₄ * Real.sqrt C₄ / a ^ 3)
    field_simp [ha.ne', hC₄.ne', (Real.sqrt_pos.mpr hC₄).ne']
  -- Step 4: Identify `∫ |M| ∂P = ∫ M ∂μ_+ = ∫ φ p ∂μ_+` and `∫ φ p ∂μ_- = -∫ φ p ∂μ_+`
  have hM_eq_p : ∫ φ, |M φ| ∂P = ∫ φ, M φ ∂μp := by
    rw [← integral_latCosine_eq_avg_plus_minus h4k hκ hm μ β hM1_int]
    have h1 : ∫ φ, |M φ| ∂μp = ∫ φ, M φ ∂μp := by
      rw [integral_latCosinePlus_eq h4k hκ hm μ β, integral_latCosinePlus_eq h4k hκ hm μ β]
      congr 1; refine setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_latSumField _)) fun φ hφ => ?_
      dsimp only [M]; rw [abs_of_pos (mul_pos (inv_pos.mpr hV_pos) hφ)]
    have h2 : ∫ φ, |M φ| ∂μm = ∫ φ, M φ ∂μp := by
      have hmp : MeasurePreserving (fun φ : LatField (4 * k) => -φ) μp μm :=
        ⟨measurable_pi_lambda _ fun x => (measurable_pi_apply x).neg, latCosinePlusMeasure_map_neg h4k hκ hm μ β⟩
      rw [← hmp.integral_comp' (f := MeasurableEquiv.neg (LatField (4 * k))) (g := fun φ => |M φ|)]
      have heq : (fun φ : LatField (4 * k) => |M (-φ)|) = fun φ => |M φ| := funext fun φ => by
        dsimp only [M, latSumField]; simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, abs_neg]
      simp only [MeasurableEquiv.neg_apply]; rw [heq, h1]
    linarith
  have htrans : ∀ x : Lat2D (4 * k), ∫ φ, φ x ∂μp = ∫ φ, φ p ∂μp := fun x => by
    let a_sh : Lat2D (4 * k) :=
      (⟨(x.1.1 + (4 * k - p.1.1)) % (4 * k), Nat.mod_lt _ (by omega)⟩,
       ⟨(x.2.1 + (4 * k - p.2.1)) % (4 * k), Nat.mod_lt _ (by omega)⟩)
    let b_sh : Lat2D (4 * k) :=
      (⟨(p.1.1 + (4 * k - x.1.1)) % (4 * k), Nat.mod_lt _ (by omega)⟩,
       ⟨(p.2.1 + (4 * k - x.2.1)) % (4 * k), Nat.mod_lt _ (by omega)⟩)
    let σ : Lat2D (4 * k) ≃ Lat2D (4 * k) :=
      { toFun := latShiftSite a_sh, invFun := latShiftSite b_sh
        left_inv := fun ⟨i, j⟩ => by
          apply Prod.ext <;> [apply Fin.ext; apply Fin.ext] <;> dsimp [latShiftSite, a_sh, b_sh]
          · simp only [Nat.mod_add_mod, Nat.add_mod_mod]
            have hi := i.2; have hx := x.1.2; have hp := p.1.2
            rw [show i.1 + (x.1.1 + (4 * k - p.1.1)) + (p.1.1 + (4 * k - x.1.1)) = i.1 + (4 * k) * 2 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
          · simp only [Nat.mod_add_mod, Nat.add_mod_mod]
            have hj := j.2; have hx := x.2.2; have hp := p.2.2
            rw [show j.1 + (x.2.1 + (4 * k - p.2.1)) + (p.2.1 + (4 * k - x.2.1)) = j.1 + (4 * k) * 2 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
        right_inv := fun ⟨i, j⟩ => by
          apply Prod.ext <;> [apply Fin.ext; apply Fin.ext] <;> dsimp [latShiftSite, a_sh, b_sh]
          · simp only [Nat.mod_add_mod, Nat.add_mod_mod]
            have hi := i.2; have hx := x.1.2; have hp := p.1.2
            rw [show i.1 + (p.1.1 + (4 * k - x.1.1)) + (x.1.1 + (4 * k - p.1.1)) = i.1 + (4 * k) * 2 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
          · simp only [Nat.mod_add_mod, Nat.add_mod_mod]
            have hj := j.2; have hx := x.2.2; have hp := p.2.2
            rw [show j.1 + (p.2.1 + (4 * k - x.2.1)) + (x.2.1 + (4 * k - p.2.1)) = j.1 + (4 * k) * 2 by omega,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj] }
    have hσp : σ p = x := by
      apply Prod.ext <;> [apply Fin.ext; apply Fin.ext] <;> dsimp [σ, latShiftSite, a_sh]
      · simp only [Nat.add_mod_mod]
        have hx := x.1.2; have hp := p.1.2
        rw [show p.1.1 + (x.1.1 + (4 * k - p.1.1)) = x.1.1 + 4 * k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
      · simp only [Nat.add_mod_mod]
        have hx := x.2.2; have hp := p.2.2
        rw [show p.2.1 + (x.2.1 + (4 * k - p.2.1)) = x.2.1 + 4 * k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    have hkin : ∀ φ : LatField (4 * k), latKinAction κ (fun y => φ (σ y)) = latKinAction κ φ := fun φ => by
      unfold latKinAction; congr 1
      refine Fintype.sum_equiv σ _ _ fun ⟨i, j⟩ => ?_
      have hs1 : σ (finSuccMod i, j) = (finSuccMod (σ (i, j)).1, (σ (i, j)).2) := by
        apply Prod.ext <;> [apply Fin.ext; rfl]; dsimp [σ, latShiftSite, finSuccMod]
        simp only [Nat.mod_add_mod]; congr 1; ring
      have hs2 : σ (i, finSuccMod j) = ((σ (i, j)).1, finSuccMod (σ (i, j)).2) := by
        apply Prod.ext <;> [rfl; apply Fin.ext]; dsimp [σ, latShiftSite, finSuccMod]
        simp only [Nat.mod_add_mod]; congr 1; ring
      dsimp only; rw [hs1, hs2]
    let E : LatField (4 * k) ≃ᵐ LatField (4 * k) := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ).symm
    have hmp : MeasurePreserving E μp μp :=
      ⟨E.measurable, latCosinePlusMeasure_map_equiv h4k σ hκ hm μ β hkin⟩
    have hcomp := hmp.integral_comp' (f := E) (g := fun φ : LatField (4 * k) => φ p)
    have hE : ∀ φ : LatField (4 * k), E φ p = φ x := fun φ => by
      simp [E, MeasurableEquiv.piCongrLeft, hσp]
    exact (integral_congr_ae (Eventually.of_forall fun φ => (hE φ).symm)).trans hcomp
  have hM_avg : ∫ φ, M φ ∂μp = ∫ φ, φ p ∂μp := by
    have h1 : ∀ x : Lat2D (4 * k), Integrable (fun φ : LatField (4 * k) => φ x) μp := fun x => by
      have hint : Integrable (fun φ : LatField (4 * k) => φ x) P :=
        (integrable_prod_latCosineMeasure hκ hm μ β Real.pi 1 ![x]).congr
          (Eventually.of_forall fun φ => by dsimp only; simp)
      unfold μp latCosinePlusMeasure ProbabilityTheory.cond
      exact hint.integrableOn.smul_measure (by rw [(latCosineMeasure_sum_pos_eq_half h4k hκ hm μ β).1]; norm_num)
    dsimp only [M, latSumField]
    rw [integral_const_mul, integral_finsetSum _ fun x _ => h1 x]
    simp_rw [htrans]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change V⁻¹ * (V * ∫ φ, φ p ∂μp) = _; field_simp [hV_pos.ne']
  have hplus_ge : ssbMagConst m_γ β ≤ ∫ φ, φ p ∂μp := by linarith
  have hminus_eq : ∫ φ, φ p ∂μm = -(∫ φ, φ p ∂μp) := by
    have hmp : MeasurePreserving (fun φ : LatField (4 * k) => -φ) μp μm :=
      ⟨measurable_pi_lambda _ fun x => (measurable_pi_apply x).neg, latCosinePlusMeasure_map_neg h4k hκ hm μ β⟩
    rw [← hmp.integral_comp' (f := MeasurableEquiv.neg (LatField (4 * k))) (g := fun φ : LatField (4 * k) => φ p)]
    simp [MeasurableEquiv.neg, integral_neg]
  exact ⟨hplus_ge, by linarith⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
