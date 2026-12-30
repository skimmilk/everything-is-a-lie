/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeBoxBC
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Existence and Boundary-Condition Independence of the Unique Infinite-Volume `ℤ²` Gibbs State

Resolves existence and boundary-condition independence of the infinite-volume `ℤ²` DLR Gibbs
state in the uniformly convex regime `|μ| β² < m_γ²` for EVERY `κ ≥ 0`, `m_γ > 0`, `β ∈ ℝ`
(explicitly including `κ = 1, β = 2√π`), and `θ ∈ ℝ`:

1. **Existence (`exists_z2_cosine_dlr_gibbs_state`):** proves tightness of the finite-box
   boundary-condition Gibbs measures `latBoxBCMeasureExt (squareBox L) κ m_γ μ β θ 0` on
   `ℤ² → ℝ` from the box-independent uniform second-moment bound `latBoxBCMeasureExt_site_sq_le`,
   extracts a weak cluster point `ν` via Prokhorov's theorem (`isCompact_closure_of_isTightMeasureSet`),
   and verifies that `ν` is a tempered infinite-volume `ℤ²` DLR Gibbs state (`IsZ2CosineDLR`).
   Boundary-condition independence of arbitrary exhausting boxes `V n ↑ ℤ²` is proved in
   `LatticeBCIndependence.lean`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Centered square box `[-L, L]² ⊆ ℤ²`. -/
def squareBox (L : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(L : ℤ)) (L : ℤ)) ×ˢ (Finset.Icc (-(L : ℤ)) (L : ℤ))

lemma mem_squareBox_of_le {L : ℕ} {z : ℤ × ℤ} (h1 : z.1.natAbs ≤ L) (h2 : z.2.natAbs ≤ L) :
    z ∈ squareBox L := by
  unfold squareBox
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Every finitely-supported Lipschitz observable on `ℤ² → ℝ` is continuous. -/
lemma continuous_of_isFinLipZ2 {S : Finset (ℤ × ℤ)} {L : ℤ × ℤ → ℝ} {f : (ℤ × ℤ → ℝ) → ℝ}
    (hf : IsFinLipZ2 S L f) : Continuous f := by
  let proj : (ℤ × ℤ → ℝ) → (S → ℝ) := fun φ w => φ w.1
  let g : (S → ℝ) → ℝ := fun u => f (fun w => if h : w ∈ S then u ⟨w, h⟩ else 0)
  have heq : f = g ∘ proj := funext fun φ => by
    have hdiff : |f φ - g (proj φ)| ≤ 0 :=
      (hf.2.2 φ (fun w => if h : w ∈ S then φ w else 0)).trans_eq
        (Finset.sum_eq_zero fun w hw => by simp [hw])
    change f φ = g (proj φ); linarith [abs_nonpos_iff.mp hdiff]
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let K : ℝ := ∑ w ∈ S, L w
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun w _ => hf.1 w
    refine ⟨ε / (K + 1), by positivity, fun v huv => ?_⟩
    rw [Real.dist_eq]
    have h1 := hf.2.2 (fun w => if h : w ∈ S then v ⟨w, h⟩ else 0)
      (fun w => if h : w ∈ S then u ⟨w, h⟩ else 0)
    have h2 : ∑ w ∈ S, L w * |(if h : w ∈ S then v ⟨w, h⟩ else 0) -
        (if h : w ∈ S then u ⟨w, h⟩ else 0)| ≤ K * dist v u := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w hw => ?_
      simp only [dif_pos hw]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist v u ⟨w, hw⟩) (hf.1 w)
    calc |g v - g u| ≤ K * dist v u := h1.trans h2
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left huv.le hK_nn
      _ < (K + 1) * (ε / (K + 1)) := by nlinarith [show 0 < ε / (K + 1) by positivity]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [heq]
  exact hg_cont.comp (continuous_pi fun w => continuous_apply w.1)

/-- Clamping `t ↦ max (-R) (min R t)` is 1-Lipschitz and bounded by `R` (`0 ≤ R`). -/
private lemma abs_clamp_sub_clamp_le (R a b : ℝ) :
    |max (-R) (min R a) - max (-R) (min R b)| ≤ |a - b| := by
  have h1 : |min R a - min R b| ≤ |a - b| := by
    rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha, min_eq_right hb, abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    · rw [min_eq_right ha, min_eq_left hb, abs_le]; constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    · rw [min_eq_right ha, min_eq_right hb]
  have h2 : |max (-R) (min R a) - max (-R) (min R b)| ≤ |min R a - min R b| := by
    rcases le_total (-R) (min R a) with ha | ha <;> rcases le_total (-R) (min R b) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_le]; constructor <;>
        linarith [le_abs_self (min R a - min R b), neg_le_abs (min R a - min R b)]
    · rw [max_eq_left ha, max_eq_right hb, abs_le]; constructor <;>
        linarith [le_abs_self (min R a - min R b), neg_le_abs (min R a - min R b)]
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact h2.trans h1

private lemma abs_clamp_le {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |max (-R) (min R a)| ≤ R := by
  rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_clamp_le_abs {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |max (-R) (min R a)| ≤ |a| := by
  have h0 : max (-R) (min R (0 : ℝ)) = 0 := by rw [min_eq_right hR, max_eq_right (by linarith)]
  simpa [h0] using abs_clamp_sub_clamp_le R a 0

/-- **Existence of an Infinite-Volume `ℤ²` DLR Gibbs State (`|μ| β² < m_γ²`):**
for every `κ ≥ 0`, `m_γ > 0`, `|μ| β² < m_γ²`, and `θ ∈ ℝ`, there exists a tempered infinite-volume
DLR Gibbs measure `ν : Measure (ℤ × ℤ → ℝ)` satisfying `IsZ2CosineDLR κ m_γ μ β θ ν` (constructed as
a Prokhorov weak cluster point of `latBoxBCMeasureExt (squareBox L) κ m_γ μ β θ 0`). -/
theorem exists_z2_cosine_dlr_gibbs_state {κ m_γ μ β θ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) :
    ∃ ν : Measure (ℤ × ℤ → ℝ), IsZ2CosineDLR κ m_γ μ β θ ν := by
  let P_L : ℕ → ProbabilityMeasure (ℤ × ℤ → ℝ) := fun L =>
    ⟨latBoxBCMeasureExt (squareBox L) κ m_γ μ β θ 0,
     isProbabilityMeasure_latBoxBCMeasureExt (squareBox L) hκ hm μ β θ 0⟩
  set M₂ : ℝ := boxSqBound κ m_γ μ β θ 0
  have hM₂_nn : 0 ≤ M₂ := boxSqBound_nonneg
  have hsq_bd : ∀ L : ℕ, ∀ z : ℤ × ℤ,
      ∫ φ : ℤ × ℤ → ℝ, (φ z) ^ 2 ∂(P_L L : Measure (ℤ × ℤ → ℝ)) ≤ M₂ := fun L z =>
    latBoxBCMeasureExt_site_sq_le hκ hm hsub le_rfl (fun _ => by simp) (squareBox L) z
  -- Step 1: Prove tightness of `{P_L L | L : ℕ}` on `ℤ × ℤ → ℝ`
  have htight : IsTightMeasureSet {x : Measure (ℤ × ℤ → ℝ) | ∃ μ ∈ Set.range P_L, (μ : Measure (ℤ × ℤ → ℝ)) = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    obtain ⟨ι, hι⟩ := Countable.exists_injective_nat (ℤ × ℤ)
    let R : ℤ × ℤ → ℝ := fun z => Real.sqrt ((M₂ + 1) * (2 : ℝ) ^ (ι z + 1) / ε.toReal)
    have hR_pos : ∀ z, 0 < R z := fun z => Real.sqrt_pos.mpr (by positivity)
    let K : Set (ℤ × ℤ → ℝ) := Set.univ.pi fun z => Set.Icc (-R z) (R z)
    refine ⟨K, isCompact_univ_pi fun _ => isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨L, rfl⟩, rfl⟩
    let μL : Measure (ℤ × ℤ → ℝ) := (P_L L : Measure (ℤ × ℤ → ℝ))
    have hKc_sub : Kᶜ ⊆ ⋃ z : ℤ × ℤ, {φ : ℤ × ℤ → ℝ | R z < |φ z|} := fun φ hφ => by
      simp only [K, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Icc, not_forall] at hφ
      obtain ⟨z, hz⟩ := hφ
      refine Set.mem_iUnion.mpr ⟨z, ?_⟩
      by_contra hle; simp only [Set.mem_ofPred_eq, not_lt] at hle; exact hz (abs_le.mp hle)
    have hmarkov : ∀ z : ℤ × ℤ, μL {φ : ℤ × ℤ → ℝ | R z < |φ z|} ≤
        ENNReal.ofReal (ε.toReal * (1 / 2 : ℝ) ^ (ι z + 1)) := fun z => by
      have hsq_int : Integrable (fun φ : ℤ × ℤ → ℝ => (φ z) ^ 2) μL :=
        (integrable_abs_pow_latBoxBCMeasureExt (squareBox L) hκ hm μ β θ 0 z 2).congr
          (Eventually.of_forall fun φ => sq_abs (φ z))
      have hsub_sq : {φ : ℤ × ℤ → ℝ | R z < |φ z|} ⊆ {φ : ℤ × ℤ → ℝ | (R z) ^ 2 ≤ (φ z) ^ 2} :=
        fun φ hφ => by
          have h1 := mul_self_le_mul_self (hR_pos z).le (le_of_lt hφ)
          rwa [← sq, ← sq, sq_abs] at h1
      have hmk := mul_meas_ge_le_lintegral₀ (μ := μL)
        (((measurable_pi_apply z).pow_const 2).ennreal_ofReal.aemeasurable) (ENNReal.ofReal ((R z) ^ 2))
      have hset_eq : {φ : ℤ × ℤ → ℝ | ENNReal.ofReal ((R z) ^ 2) ≤ ENNReal.ofReal ((φ z) ^ 2)} =
          {φ : ℤ × ℤ → ℝ | (R z) ^ 2 ≤ (φ z) ^ 2} := by
        ext φ; simp only [Set.mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (sq_nonneg (φ z))]
      rw [hset_eq, ← ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun _ => sq_nonneg _)] at hmk
      have hle_M : ENNReal.ofReal ((R z) ^ 2) * μL {φ | R z < |φ z|} ≤ ENNReal.ofReal M₂ :=
        (mul_le_mul_of_nonneg_left (measure_mono hsub_sq) zero_le).trans
          (hmk.trans (ENNReal.ofReal_le_ofReal (hsq_bd L z)))
      have hR2_pos : 0 < ENNReal.ofReal ((R z) ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hR_pos z))
      have hdiv : μL {φ | R z < |φ z|} ≤ ENNReal.ofReal M₂ / ENNReal.ofReal ((R z) ^ 2) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hR2_pos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hle_M
      refine hdiv.trans ?_
      rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos (hR_pos z))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hRsq : (R z) ^ 2 = (M₂ + 1) * (2 : ℝ) ^ (ι z + 1) / ε.toReal := Real.sq_sqrt (by positivity)
      rw [hRsq]
      have h1 : M₂ / ((M₂ + 1) * (2 : ℝ) ^ (ι z + 1) / ε.toReal) ≤
          (M₂ + 1) / ((M₂ + 1) * (2 : ℝ) ^ (ι z + 1) / ε.toReal) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      refine h1.trans_eq ?_
      rw [one_div, inv_pow]; field_simp [(by linarith : M₂ + 1 ≠ 0), hε_pos.ne']
    calc μL Kᶜ
        ≤ μL (⋃ z : ℤ × ℤ, {φ | R z < |φ z|}) := measure_mono hKc_sub
      _ ≤ ∑' z : ℤ × ℤ, μL {φ | R z < |φ z|} := measure_iUnion_le _
      _ ≤ ∑' z : ℤ × ℤ, ENNReal.ofReal (ε.toReal * (1 / 2 : ℝ) ^ (ι z + 1)) := ENNReal.tsum_le_tsum hmarkov
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (ε.toReal * (1 / 2 : ℝ) ^ (n + 1)) :=
          ENNReal.tsum_comp_le_tsum_of_injective hι (fun n => ENNReal.ofReal (ε.toReal * (1 / 2 : ℝ) ^ (n + 1)))
      _ = ENNReal.ofReal ε.toReal := by
          have hgeom : HasSum (fun n : ℕ => ε.toReal * (1 / 2 : ℝ) ^ (n + 1)) ε.toReal := by
            have h1 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (ε.toReal * (1 / 2))
            have hval : ε.toReal * (1 / 2) * (1 - 1 / 2 : ℝ)⁻¹ = ε.toReal := by ring
            rw [hval] at h1
            exact h1.congr_fun fun n => by rw [pow_succ']; ring
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom.summable, hgeom.tsum_eq]
      _ = ε := ENNReal.ofReal_toReal htop
  -- Step 2: Extract a Prokhorov cluster point `ν : ProbabilityMeasure (ℤ × ℤ → ℝ)`
  have hcomp : IsCompact (closure (Set.range P_L)) := isCompact_closure_of_isTightMeasureSet htight
  have hmap_le : Filter.map P_L atTop ≤ 𝓟 (closure (Set.range P_L)) := by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr (Eventually.of_forall fun L => subset_closure ⟨L, rfl⟩)
  obtain ⟨ν, _, hcl⟩ := hcomp.exists_mapClusterPt hmap_le
  let F : Filter ℕ := atTop ⊓ Filter.comap P_L (nhds ν)
  have hF_ne : F.NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    rw [Filter.inf_eq_bot_iff] at hbot
    obtain ⟨u, hu, v, hv, huv⟩ := hbot
    rw [Filter.mem_comap] at hv
    obtain ⟨t, ht, htv⟩ := hv
    have hdisj : (P_L '' u) ∩ t = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨L, hLu, rfl⟩ hPt
      have hLv : L ∈ v := htv hPt
      have : L ∈ u ∩ v := ⟨hLu, hLv⟩
      rw [huv] at this; exact this
    have hmem : (P_L '' u) ∩ t ∈ nhds ν ⊓ Filter.map P_L atTop :=
      Filter.inter_mem (Filter.mem_inf_of_right (Filter.image_mem_map hu)) (Filter.mem_inf_of_left ht)
    rw [hdisj] at hmem
    exact hcl.ne (Filter.empty_mem_iff_bot.mp hmem)
  have hF_tend : Tendsto P_L F (nhds ν) :=
    (Filter.map_mono inf_le_right).trans Filter.map_comap_le
  have hF_le : F ≤ atTop := inf_le_left
  have hweak : ∀ g : BoundedContinuousFunction (ℤ × ℤ → ℝ) ℝ,
      Tendsto (fun L => ∫ φ, g φ ∂(P_L L : Measure (ℤ × ℤ → ℝ))) F
        (nhds (∫ φ, g φ ∂(ν : Measure (ℤ × ℤ → ℝ)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hF_tend)
  -- Step 3: Verify temperedness of `ν` (in fact `∫ (φ z)² ∂ν ≤ M₂`)
  have hν_sq : ∀ z : ℤ × ℤ, Integrable (fun φ : ℤ × ℤ → ℝ => (φ z) ^ 2) (ν : Measure (ℤ × ℤ → ℝ)) ∧
      ∫ φ : ℤ × ℤ → ℝ, (φ z) ^ 2 ∂(ν : Measure (ℤ × ℤ → ℝ)) ≤ M₂ := fun z => by
    have htrunc : ∀ R : ℕ, ∫ φ : ℤ × ℤ → ℝ, min ((φ z) ^ 2) (R : ℝ) ∂(ν : Measure (ℤ × ℤ → ℝ)) ≤ M₂ := fun R => by
      let gR : BoundedContinuousFunction (ℤ × ℤ → ℝ) ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨fun φ => min ((φ z) ^ 2) (R : ℝ), ((continuous_apply z).pow 2).min continuous_const⟩
          (R : ℝ) fun φ ψ => by
            rw [Real.dist_eq, abs_le]; dsimp only [ContinuousMap.coe_mk]
            have h1 : 0 ≤ min ((φ z) ^ 2) (R : ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg R)
            have h2 : min ((φ z) ^ 2) (R : ℝ) ≤ R := min_le_right _ _
            have h3 : 0 ≤ min ((ψ z) ^ 2) (R : ℝ) := le_min (sq_nonneg _) (Nat.cast_nonneg R)
            have h4 : min ((ψ z) ^ 2) (R : ℝ) ≤ R := min_le_right _ _
            constructor <;> linarith
      refine le_of_tendsto (hweak gR) (Eventually.of_forall fun L => ?_)
      have hsq_int : Integrable (fun φ : ℤ × ℤ → ℝ => (φ z) ^ 2) (P_L L : Measure (ℤ × ℤ → ℝ)) :=
        (integrable_abs_pow_latBoxBCMeasureExt (squareBox L) hκ hm μ β θ 0 z 2).congr
          (Eventually.of_forall fun φ => sq_abs (φ z))
      have hg_int : Integrable (fun φ : ℤ × ℤ → ℝ => gR φ) (P_L L : Measure (ℤ × ℤ → ℝ)) :=
        gR.integrable _
      exact (integral_mono hg_int hsq_int fun φ => min_le_left _ _).trans (hsq_bd L z)
    have hsup : ∀ φ : ℤ × ℤ → ℝ, ENNReal.ofReal ((φ z) ^ 2) =
        ⨆ R : ℕ, ENNReal.ofReal (min ((φ z) ^ 2) (R : ℝ)) := fun φ => by
      apply le_antisymm
      · obtain ⟨N, hN⟩ := exists_nat_ge ((φ z) ^ 2)
        refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_); rw [min_eq_left hN]
      · exact iSup_le fun R => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    have hlint : ∫⁻ φ, ENNReal.ofReal ((φ z) ^ 2) ∂(ν : Measure (ℤ × ℤ → ℝ)) ≤ ENNReal.ofReal M₂ := by
      simp_rw [hsup]
      rw [lintegral_iSup (f := fun (R : ℕ) (φ : ℤ × ℤ → ℝ) => ENNReal.ofReal (min ((φ z) ^ 2) (R : ℝ)))
        (fun R => (((measurable_pi_apply z).pow_const 2).min measurable_const).ennreal_ofReal)
        (fun m n hmn φ => ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn)))]
      refine iSup_le fun R => ?_
      have hintR : Integrable (fun φ : ℤ × ℤ → ℝ => min ((φ z) ^ 2) (R : ℝ)) (ν : Measure (ℤ × ℤ → ℝ)) :=
        (integrable_const (R : ℝ)).mono' (((continuous_apply z).pow 2).min continuous_const).aestronglyMeasurable
          (Eventually.of_forall fun φ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg R))]
            exact min_le_right _ _)
      rw [← ofReal_integral_eq_lintegral_ofReal hintR (Eventually.of_forall fun _ => le_min (sq_nonneg _) (Nat.cast_nonneg R))]
      exact ENNReal.ofReal_le_ofReal (htrunc R)
    have hint : Integrable (fun φ : ℤ × ℤ → ℝ => (φ z) ^ 2) (ν : Measure (ℤ × ℤ → ℝ)) := by
      refine ⟨((continuous_apply z).pow 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt (le_of_eq ?_) (hlint.trans_lt ENNReal.ofReal_lt_top)
      exact lintegral_congr fun φ => by simp [Real.enorm_eq_ofReal (sq_nonneg (φ z))]
    refine ⟨hint, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hM₂_nn,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hlint
  have hν_abs : ∀ z : ℤ × ℤ, Integrable (fun φ : ℤ × ℤ → ℝ => |φ z|) (ν : Measure (ℤ × ℤ → ℝ)) ∧
      ∫ φ : ℤ × ℤ → ℝ, |φ z| ∂(ν : Measure (ℤ × ℤ → ℝ)) ≤ 1 + M₂ := fun z => by
    have hdom : Integrable (fun φ : ℤ × ℤ → ℝ => 1 + (φ z) ^ 2) (ν : Measure (ℤ × ℤ → ℝ)) :=
      (integrable_const 1).add (hν_sq z).1
    have hint : Integrable (fun φ : ℤ × ℤ → ℝ => |φ z|) (ν : Measure (ℤ × ℤ → ℝ)) :=
      hdom.mono' (continuous_abs.comp (continuous_apply z)).aestronglyMeasurable (Eventually.of_forall fun φ => by
        rw [Real.norm_eq_abs, abs_abs]; nlinarith [sq_nonneg (|φ z| - 1), sq_abs (φ z)])
    refine ⟨hint, (integral_mono hint hdom fun φ => by nlinarith [sq_nonneg (|φ z| - 1), sq_abs (φ z)]).trans ?_⟩
    rw [integral_add (integrable_const 1) (hν_sq z).1, integral_const, probReal_univ, one_smul]
    linarith [(hν_sq z).2]
  -- Step 4: Verify exact single-site DLR equation for `ν` via clamped `BoundedContinuousFunction`s + DCT
  refine ⟨(ν : Measure (ℤ × ℤ → ℝ)), ν.prop, ⟨1 + M₂, by positivity, hν_abs⟩, ?_⟩
  intro z S L f hf
  let α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  let L' : ℤ × ℤ → ℝ := fun w => if w = z then 0 else L w + (if w ∈ z2Nbrs z then (κ / α) * L z else 0)
  let fR : ℕ → (ℤ × ℤ → ℝ) → ℝ := fun R φ => max (-(R : ℝ)) (min (R : ℝ) (f φ))
  have hfR_lip : ∀ R : ℕ, IsFinLipZ2 S L (fR R) := fun R =>
    ⟨hf.1, hf.2.1, fun φ ψ => (abs_clamp_sub_clamp_le (R : ℝ) (f φ) (f ψ)).trans (hf.2.2 φ ψ)⟩
  have hfR_bd : ∀ R : ℕ, ∀ φ, |fR R φ| ≤ (R : ℝ) := fun R φ => abs_clamp_le (Nat.cast_nonneg R) (f φ)
  have hhb_bd : ∀ R : ℕ, ∀ φ, |z2HeatBathOp κ m_γ μ β θ z (fR R) φ| ≤ (R : ℝ) := fun R φ => by
    unfold z2HeatBathOp siteTiltExpect
    let h := κ * (φ (z.1 + 1, z.2) + φ (z.1 - 1, z.2) + φ (z.1, z.2 + 1) + φ (z.1, z.2 - 1))
    let p := siteTiltDensity κ m_γ μ β θ h
    have hp_int : Integrable p volume := (integrable_siteTiltWeight hκ hm μ β θ h).div_const _
    have hp_nn : ∀ t, 0 ≤ p t := fun t => div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ h).le
    have hint : Integrable (fun t => fR R (Function.update φ z t) * p t) volume :=
      (hp_int.const_mul (R : ℝ)).mono' (((continuous_of_isFinLipZ2 (hfR_lip R)).comp
        (continuous_pi fun w => by
          by_cases hw : w = z
          · subst hw; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hw]; exact continuous_const)).mul
        (by unfold p siteTiltDensity siteTiltWeight siteQuadCosW cosineSitePot; fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t)]
          exact mul_le_mul_of_nonneg_right (hfR_bd R _) (hp_nn t))
    calc |∫ t, fR R (Function.update φ z t) * p t|
        ≤ ∫ t, |fR R (Function.update φ z t) * p t| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun t => fR R (Function.update φ z t) * p t)
      _ ≤ ∫ t, (R : ℝ) * p t := integral_mono hint.abs (hp_int.const_mul _) fun t => by
          rw [abs_mul, abs_of_nonneg (hp_nn t)]; exact mul_le_mul_of_nonneg_right (hfR_bd R _) (hp_nn t)
      _ = (R : ℝ) := by rw [integral_const_mul, integral_siteTiltDensity hκ hm μ β θ h, mul_one]
  -- For every `R : ℕ`, `∫ z2HeatBathOp z (fR R) ∂ν = ∫ fR R ∂ν`
  have hdlr_R : ∀ R : ℕ,
      ∫ φ, z2HeatBathOp κ m_γ μ β θ z (fR R) φ ∂(ν : Measure (ℤ × ℤ → ℝ)) =
        ∫ φ, fR R φ ∂(ν : Measure (ℤ × ℤ → ℝ)) := fun R => by
    let g1 : BoundedContinuousFunction (ℤ × ℤ → ℝ) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fR R, continuous_of_isFinLipZ2 (hfR_lip R)⟩ (2 * (R : ℝ)) fun φ ψ => by
        rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
        linarith [abs_sub (fR R φ) (fR R ψ), hfR_bd R φ, hfR_bd R ψ]
    let g2 : BoundedContinuousFunction (ℤ × ℤ → ℝ) ℝ :=
      BoundedContinuousFunction.mkOfBound
        ⟨z2HeatBathOp κ m_γ μ β θ z (fR R), continuous_of_isFinLipZ2 (isFinLipZ2_z2HeatBathOp hκ hm hsub z (hfR_lip R))⟩
        (2 * (R : ℝ)) fun φ ψ => by
          rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]
          linarith [abs_sub (z2HeatBathOp κ m_γ μ β θ z (fR R) φ) (z2HeatBathOp κ m_γ μ β θ z (fR R) ψ),
            hhb_bd R φ, hhb_bd R ψ]
    have hev : ∀ᶠ L_box in F,
        ∫ φ, g2 φ ∂(P_L L_box : Measure (ℤ × ℤ → ℝ)) = ∫ φ, g1 φ ∂(P_L L_box : Measure (ℤ × ℤ → ℝ)) := by
      refine hF_le ((eventually_ge_atTop (max z.1.natAbs z.2.natAbs)).mono fun L_box hL => ?_)
      have _ := isProbabilityMeasure_latBoxBCMeasureExt (squareBox L_box) hκ hm μ β θ 0
      have hz_mem : z ∈ squareBox L_box :=
        mem_squareBox_of_le ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL)
      exact integral_z2HeatBathOp_latBoxBCMeasureExt hκ hm μ β θ 0 hz_mem (g1.integrable _)
    exact tendsto_nhds_unique (hweak g2) ((hweak g1).congr' (hev.mono fun _ h => h.symm))
  -- Pass `R → ∞` on both sides via dominated convergence
  have hdom_f : Integrable (fun φ : ℤ × ℤ → ℝ => |f 0| + ∑ w ∈ S, L w * |φ w|) (ν : Measure (ℤ × ℤ → ℝ)) :=
    (integrable_const _).add (integrable_finsetSum S fun w _ => (hν_abs w).1.const_mul (L w))
  have hlim_rhs : Tendsto (fun R : ℕ => ∫ φ, fR R φ ∂(ν : Measure (ℤ × ℤ → ℝ))) atTop
      (nhds (∫ φ, f φ ∂(ν : Measure (ℤ × ℤ → ℝ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun φ => |f 0| + ∑ w ∈ S, L w * |φ w|)
      (fun R => (continuous_of_isFinLipZ2 (hfR_lip R)).aestronglyMeasurable) hdom_f (fun R => Eventually.of_forall fun φ => ?_)
      (Eventually.of_forall fun φ => ?_)
    · rw [Real.norm_eq_abs]
      have h1 := abs_clamp_le_abs (Nat.cast_nonneg R) (f φ)
      have h2 := hf.2.2 φ 0
      simp only [Pi.zero_apply, sub_zero] at h2
      linarith [abs_sub_abs_le_abs_sub (f φ) (f 0)]
    · obtain ⟨N, hN⟩ := exists_nat_ge |f φ|
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun R hR => ?_)
      have hle : |f φ| ≤ (R : ℝ) := hN.trans (Nat.cast_le.mpr hR)
      dsimp only [fR]
      rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
  -- Dominator for `z2HeatBathOp ... (fR R)`: `|f 0| + L z * ∫ |t| p_0(t) + ∑ w ∈ S ∪ z2Nbrs z, L' w * |φ w|`
  set C0 : ℝ := |f 0| + L z * (∫ t : ℝ, |t| * siteTiltDensity κ m_γ μ β θ 0 t)
  have hhb_dom_pt : ∀ (R : ℕ) (φ : ℤ × ℤ → ℝ),
      |z2HeatBathOp κ m_γ μ β θ z (fR R) φ| ≤ C0 + ∑ w ∈ S ∪ z2Nbrs z, L' w * |φ w| := fun R φ => by
    have hlipR := isFinLipZ2_z2HeatBathOp (θ := θ) hκ hm hsub z (hfR_lip R)
    have hdiff : |z2HeatBathOp κ m_γ μ β θ z (fR R) φ - z2HeatBathOp κ m_γ μ β θ z (fR R) 0| ≤
        ∑ w ∈ S ∪ z2Nbrs z, L' w * |φ w| := by
      simpa only [Pi.zero_apply, sub_zero] using hlipR.2.2 φ 0
    have h0_le : |z2HeatBathOp κ m_γ μ β θ z (fR R) 0| ≤ C0 := by
      unfold z2HeatBathOp siteTiltExpect
      simp only [Pi.zero_apply, add_zero, mul_zero]
      let p0 := siteTiltDensity κ m_γ μ β θ 0
      have hp0_nn : ∀ t, 0 ≤ p0 t := fun t => div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ 0).le
      have hp0_int : Integrable p0 volume := (integrable_siteTiltWeight hκ hm μ β θ 0).div_const _
      have ht0_int : Integrable (fun t => |t| * p0 t) volume := by
        have h1 := (integrable_abs_pow_siteTiltWeight hκ hm μ β θ 0 1).div_const (siteTiltZ κ m_γ μ β θ 0)
        refine h1.congr (Eventually.of_forall fun t => ?_)
        dsimp only; unfold p0 siteTiltDensity; rw [pow_one, mul_div_assoc]
      have hdom0 : Integrable (fun t => (|f 0| + L z * |t|) * p0 t) volume :=
        ((hp0_int.const_mul |f 0|).add (ht0_int.const_mul (L z))).congr
          (Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; ring)
      have hint0 : Integrable (fun t => fR R (Function.update 0 z t) * p0 t) volume :=
        (hp0_int.const_mul (R : ℝ)).mono' (((continuous_of_isFinLipZ2 (hfR_lip R)).comp
          (continuous_pi fun w => by
            by_cases hw : w = z
            · subst hw; simp only [Function.update_self]; exact continuous_id
            · simp only [Function.update_of_ne hw]; exact continuous_const)).mul
          (by unfold p0 siteTiltDensity siteTiltWeight siteQuadCosW cosineSitePot; fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun t => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0_nn t)]
            exact mul_le_mul_of_nonneg_right (hfR_bd R _) (hp0_nn t))
      calc |∫ t, fR R (Function.update 0 z t) * p0 t|
          ≤ ∫ t, |fR R (Function.update 0 z t) * p0 t| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun t => fR R (Function.update 0 z t) * p0 t)
        _ ≤ ∫ t, (|f 0| + L z * |t|) * p0 t := integral_mono hint0.abs hdom0 fun t => by
            rw [abs_mul, abs_of_nonneg (hp0_nn t)]
            refine mul_le_mul_of_nonneg_right ?_ (hp0_nn t)
            have h1 := abs_clamp_le_abs (Nat.cast_nonneg R) (f (Function.update 0 z t))
            have h2 := hf.2.2 (Function.update 0 z t) 0
            simp only [Pi.zero_apply] at h2
            have hsum : ∑ w ∈ S, L w * |Function.update (0 : ℤ × ℤ → ℝ) z t w - 0| ≤ L z * |t| := by
              by_cases hzS : z ∈ S
              · rw [← Finset.add_sum_erase S _ hzS, Function.update_self, sub_zero]
                have h0 : ∑ w ∈ S.erase z, L w * |Function.update (0 : ℤ × ℤ → ℝ) z t w - 0| = 0 :=
                  Finset.sum_eq_zero fun w hw => by rw [Function.update_of_ne (Finset.mem_erase.mp hw).1]; simp
                rw [h0, add_zero]
              · rw [Finset.sum_eq_zero fun w hw => by
                  rw [Function.update_of_ne (show w ≠ z from fun heq => hzS (heq ▸ hw))]; simp]
                exact mul_nonneg (hf.1 z) (abs_nonneg t)
            dsimp only [fR]
            linarith [abs_sub_abs_le_abs_sub (f (Function.update 0 z t)) (f 0)]
        _ = C0 := by
            have heq : (fun t => (|f 0| + L z * |t|) * p0 t) = fun t => |f 0| * p0 t + L z * (|t| * p0 t) :=
              funext fun _ => by ring
            rw [heq, integral_add (hp0_int.const_mul _) (ht0_int.const_mul _), integral_const_mul, integral_const_mul,
              integral_siteTiltDensity hκ hm μ β θ 0, mul_one]
    linarith [abs_sub_abs_le_abs_sub (z2HeatBathOp κ m_γ μ β θ z (fR R) φ) (z2HeatBathOp κ m_γ μ β θ z (fR R) 0)]
  have hdom_hb : Integrable (fun φ : ℤ × ℤ → ℝ => C0 + ∑ w ∈ S ∪ z2Nbrs z, L' w * |φ w|)
      (ν : Measure (ℤ × ℤ → ℝ)) :=
    (integrable_const _).add (integrable_finsetSum _ fun w _ => (hν_abs w).1.const_mul (L' w))
  have hlim_lhs : Tendsto (fun R : ℕ => ∫ φ, z2HeatBathOp κ m_γ μ β θ z (fR R) φ ∂(ν : Measure (ℤ × ℤ → ℝ))) atTop
      (nhds (∫ φ, z2HeatBathOp κ m_γ μ β θ z f φ ∂(ν : Measure (ℤ × ℤ → ℝ)))) := by
    refine tendsto_integral_of_dominated_convergence (fun φ => C0 + ∑ w ∈ S ∪ z2Nbrs z, L' w * |φ w|)
      (fun R => (continuous_of_isFinLipZ2 (isFinLipZ2_z2HeatBathOp hκ hm hsub z (hfR_lip R))).aestronglyMeasurable)
      hdom_hb (fun R => Eventually.of_forall fun φ => by rw [Real.norm_eq_abs]; exact hhb_dom_pt R φ)
      (Eventually.of_forall fun φ => ?_)
    -- Pointwise DCT on `siteTiltDensity`
    unfold z2HeatBathOp siteTiltExpect
    let h := κ * (φ (z.1 + 1, z.2) + φ (z.1 - 1, z.2) + φ (z.1, z.2 + 1) + φ (z.1, z.2 - 1))
    let p := siteTiltDensity κ m_γ μ β θ h
    have hp_nn : ∀ t, 0 ≤ p t := fun t => div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ h).le
    have hp_int : Integrable p volume := (integrable_siteTiltWeight hκ hm μ β θ h).div_const _
    have ht_int : Integrable (fun t => |t| * p t) volume := by
      have h1 := (integrable_abs_pow_siteTiltWeight hκ hm μ β θ h 1).div_const (siteTiltZ κ m_γ μ β θ h)
      refine h1.congr (Eventually.of_forall fun t => ?_); dsimp only; unfold p siteTiltDensity; rw [pow_one, mul_div_assoc]
    have hdom_t : Integrable (fun t => (|f (Function.update φ z 0)| + L z * |t|) * p t) volume :=
      ((hp_int.const_mul |f (Function.update φ z 0)|).add (ht_int.const_mul (L z))).congr
        (Eventually.of_forall fun t => by dsimp only [Pi.add_apply]; ring)
    refine tendsto_integral_of_dominated_convergence (fun t => (|f (Function.update φ z 0)| + L z * |t|) * p t)
      (fun R => (((continuous_of_isFinLipZ2 (hfR_lip R)).comp
        (continuous_pi fun w => by
          by_cases hw : w = z
          · subst hw; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hw]; exact continuous_const)).mul
        (by unfold siteTiltDensity siteTiltWeight siteQuadCosW cosineSitePot; fun_prop)).aestronglyMeasurable)
      hdom_t (fun R => Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn t)]
      refine mul_le_mul_of_nonneg_right ?_ (hp_nn t)
      have h1 := abs_clamp_le_abs (Nat.cast_nonneg R) (f (Function.update φ z t))
      have h2 := hf.2.2 (Function.update φ z t) (Function.update φ z 0)
      have hsum : ∑ w ∈ S, L w * |Function.update φ z t w - Function.update φ z 0 w| ≤ L z * |t| := by
        by_cases hzS : z ∈ S
        · rw [← Finset.add_sum_erase S _ hzS, Function.update_self, Function.update_self, sub_zero]
          have h0 : ∑ w ∈ S.erase z, L w * |Function.update φ z t w - Function.update φ z 0 w| = 0 :=
            Finset.sum_eq_zero fun w hw => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hw).1, Function.update_of_ne (Finset.mem_erase.mp hw).1, sub_self, abs_zero, mul_zero]
          rw [h0, add_zero]
        · rw [Finset.sum_eq_zero fun w hw => by
            have hne : w ≠ z := fun heq => hzS (heq ▸ hw)
            rw [Function.update_of_ne hne, Function.update_of_ne hne, sub_self, abs_zero, mul_zero]]
          exact mul_nonneg (hf.1 z) (abs_nonneg t)
      dsimp only [fR]
      linarith [abs_sub_abs_le_abs_sub (f (Function.update φ z t)) (f (Function.update φ z 0))]
    · obtain ⟨N, hN⟩ := exists_nat_ge |f (Function.update φ z t)|
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun R hR => ?_)
      have hle : |f (Function.update φ z t)| ≤ (R : ℝ) := hN.trans (Nat.cast_le.mpr hR)
      dsimp only [fR]
      rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
  exact tendsto_nhds_unique (hlim_lhs.congr fun R => hdlr_R R) hlim_rhs

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
