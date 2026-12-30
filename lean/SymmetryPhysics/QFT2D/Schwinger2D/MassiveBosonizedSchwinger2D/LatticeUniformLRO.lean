/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticePeierls

/-!
# Volume-Uniform Long-Range Order and Uniform `n`-Point Moment Bounds at `θ = π`

Derives from the volume-uniform Peierls opposite-sign bound (`LatticePeierls`) and the
parameter-independent even moment and barrier bounds (`LatticeSingleSiteBounds`):

1. **Uniform `n`-point moment bounds (`abs_integral_prod_latCosineMeasure_le`):** for every `n : ℕ`
   and `x : Fin n → Lat2D (4 * k)`, `|∫ ∏ i, φ (x i) ∂P| ≤ ssbCorrBound m_γ β n`, independent of
   volume `k ≥ 1`, hopping `κ`, and well depth `μ`.
2. **Volume-uniform long-range order (`latCosine_uniform_lro`):** for `m_γ > 0, β > 0`, there
   exist `κ₀ ≥ 0` and (for `κ ≥ κ₀`) `μ₀ ≥ max 1 (4 * κ / β²)` such that for all `μ ≥ μ₀`,
   `k ≥ 1`, and `p, q : Lat2D (4 * k)`, `∫ φ p * φ q ∂P ≥ (π / (2 * β))² / 2`.
   Note: because `latCosineAction` has kinetic factor `κ / 2`, `κ ≥ κ₀(m_γ, β)` corresponds to
   small effective sine-Gordon coupling `β² / κ` on the fixed-cutoff 2D lattice.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Volume-, `κ`-, and `μ`-independent `2n`-th even moment upper bound at `θ = π`. -/
def ssbEvenMomentBound (m_γ β : ℝ) (n : ℕ) : ℝ :=
  (4 / m_γ ^ 2) ^ n * (n.factorial : ℝ) *
    (laplaceConst (m_γ / Real.sqrt 2) β / wellLowerConst m_γ β)

lemma ssbEvenMomentBound_pos {m_γ β : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) (n : ℕ) :
    0 < ssbEvenMomentBound m_γ β n := by
  unfold ssbEvenMomentBound
  have h1 := laplaceConst_pos (div_pos hm (Real.sqrt_pos.mpr zero_lt_two)) hβ
  have h2 := wellLowerConst_pos m_γ β
  have h3 : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- Uniform `n`-point correlation bound on `LatField (4 * k)` at `θ = π`. -/
def ssbCorrBound (m_γ β : ℝ) (n : ℕ) : ℝ :=
  max 1 ((n : ℝ) * (1 + ssbEvenMomentBound m_γ β n))

lemma ssbCorrBound_pos {m_γ β : ℝ} (_hm : 0 < m_γ) (_hβ : 0 < β) (n : ℕ) :
    0 < ssbCorrBound m_γ β n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma latCosine_site_even_moment_le_4k {k : ℕ} (hk : 1 ≤ k) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (p : Lat2D (4 * k)) (n : ℕ) :
    ∫ φ : LatField (4 * k), (φ p) ^ (2 * n) ∂latCosineMeasure (4 * k) κ m_γ μ β Real.pi ≤
      ssbEvenMomentBound m_γ β n := by
  have h : ∀ (M : ℕ) (_hM : M = 2 * (2 * k)) (p : Lat2D M),
      ∫ φ : LatField M, (φ p) ^ (2 * n) ∂latCosineMeasure M κ m_γ μ β Real.pi ≤
        ssbEvenMomentBound m_γ β n := by
    rintro _ rfl p; exact latCosine_site_even_moment_le (h := 2 * k) (by omega) hκ hm hβ hμ1 hμκ p n
  exact h (4 * k) (by omega) p

private lemma latCosine_barrier_prob_le_4k {k : ℕ} (hk : 1 ≤ k) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (p : Lat2D (4 * k)) :
    (latCosineMeasure (4 * k) κ m_γ μ β Real.pi).real {φ : LatField (4 * k) | |φ p| ≤ Real.pi / (2 * β)} ≤
      (Real.pi / wellLowerConst m_γ β) * Real.sqrt μ * Real.exp (-μ) := by
  have h : ∀ (M : ℕ) (_hM : M = 2 * (2 * k)) (p : Lat2D M),
      (latCosineMeasure M κ m_γ μ β Real.pi).real {φ : LatField M | |φ p| ≤ Real.pi / (2 * β)} ≤
        (Real.pi / wellLowerConst m_γ β) * Real.sqrt μ * Real.exp (-μ) := by
    rintro _ rfl p; exact latCosine_barrier_prob_le (h := 2 * k) (by omega) hκ hm hβ hμ1 hμκ p
  exact h (4 * k) (by omega) p

/-- Elementary pointwise bound `|∏_{i<n} a_i| ≤ ∑_{i<n} (1 + a_i^{2n})` (`n ≥ 1`). -/
lemma abs_prod_le_sum_one_add_pow_two_mul {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    |∏ i : Fin n, a i| ≤ ∑ i : Fin n, (1 + (a i) ^ (2 * n)) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => |a i|) hne
  have hprod : |∏ i : Fin n, a i| ≤ |a i₀| ^ n := by
    rw [Finset.abs_prod]
    calc ∏ i : Fin n, |a i|
        ≤ ∏ _i : Fin n, |a i₀| := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hi₀ i (Finset.mem_univ i)
      _ = |a i₀| ^ n := by simp
  have hpow : |a i₀| ^ n ≤ 1 + (a i₀) ^ (2 * n) := by
    by_cases h1 : |a i₀| ≤ 1
    · have : |a i₀| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
      have hnn : 0 ≤ (a i₀) ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      linarith
    · push Not at h1
      have hsq : |a i₀| ^ n ≤ |a i₀| ^ (2 * n) := pow_le_pow_right₀ h1.le (by omega)
      have heq : |a i₀| ^ (2 * n) = (a i₀) ^ (2 * n) := by rw [pow_mul, sq_abs, ← pow_mul]
      linarith
  have hsum : 1 + (a i₀) ^ (2 * n) ≤ ∑ i : Fin n, (1 + (a i) ^ (2 * n)) :=
    Finset.single_le_sum (f := fun i : Fin n => 1 + (a i) ^ (2 * n))
      (fun i _ => by rw [pow_mul]; positivity) (Finset.mem_univ i₀)
  linarith

/-- Every finite product of field coordinates is integrable under `latCosineMeasure`. -/
lemma integrable_prod_latCosineMeasure {N : ℕ} {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (n : ℕ) (x : Fin n → Lat2D N) :
    Integrable (fun φ : LatField N => ∏ i : Fin n, φ (x i))
      (latCosineMeasure N κ m_γ μ β θ) := by
  have _ := isProbabilityMeasure_latCosineMeasure N hκ hm μ β θ
  by_cases hn : n = 0
  · subst hn; simp
  · have hdom : Integrable (fun φ : LatField N => ∑ i : Fin n, (1 + (φ (x i)) ^ (2 * n)))
        (latCosineMeasure N κ m_γ μ β θ) :=
      integrable_finsetSum Finset.univ fun i _ =>
        (integrable_const 1).add ((integrable_abs_pow_latCosineMeasure hκ hm μ β θ (x i) (2 * n)).congr
          (Eventually.of_forall fun φ => by dsimp only; rw [pow_mul, sq_abs, ← pow_mul]))
    refine hdom.mono' (continuous_finsetProd _ fun i _ => continuous_apply (x i)).aestronglyMeasurable
      (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs]; exact abs_prod_le_sum_one_add_pow_two_mul (by omega) fun i => φ (x i)

/-- Uniform `n`-point correlation bound on `LatField (4 * k)` at `θ = π`. -/
theorem abs_integral_prod_latCosineMeasure_le {k : ℕ} (hk : 1 ≤ k) {κ m_γ β μ : ℝ}
    (hκ : 0 ≤ κ) (hm : 0 < m_γ) (hβ : 0 < β) (hμ1 : 1 ≤ μ) (hμκ : 4 * κ / β ^ 2 ≤ μ)
    (n : ℕ) (x : Fin n → Lat2D (4 * k)) :
    |∫ φ : LatField (4 * k), (∏ i : Fin n, φ (x i)) ∂latCosineMeasure (4 * k) κ m_γ μ β Real.pi| ≤
      ssbCorrBound m_γ β n := by
  let P := latCosineMeasure (4 * k) κ m_γ μ β Real.pi
  have _ := isProbabilityMeasure_latCosineMeasure (4 * k) hκ hm μ β Real.pi
  by_cases hn : n = 0
  · subst hn; simp [ssbCorrBound]
  · have hpow_int : ∀ i : Fin n, Integrable (fun φ : LatField (4 * k) => (φ (x i)) ^ (2 * n)) P := fun i =>
      (integrable_abs_pow_latCosineMeasure hκ hm μ β Real.pi (x i) (2 * n)).congr
        (Eventually.of_forall fun φ => by dsimp only; rw [pow_mul, sq_abs, ← pow_mul])
    have hterm_int : ∀ i : Fin n, Integrable (fun φ : LatField (4 * k) => 1 + (φ (x i)) ^ (2 * n)) P := fun i =>
      (integrable_const 1).add (hpow_int i)
    have hdom : Integrable (fun φ : LatField (4 * k) => ∑ i : Fin n, (1 + (φ (x i)) ^ (2 * n))) P :=
      integrable_finsetSum Finset.univ fun i _ => hterm_int i
    have h1 : |∫ φ, (∏ i : Fin n, φ (x i)) ∂P| ≤ ∫ φ, |∏ i : Fin n, φ (x i)| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (fun φ => ∏ i : Fin n, φ (x i))
    have h2 : ∫ φ, |∏ i : Fin n, φ (x i)| ∂P ≤ ∫ φ, (∑ i : Fin n, (1 + (φ (x i)) ^ (2 * n))) ∂P :=
      integral_mono (integrable_prod_latCosineMeasure hκ hm μ β Real.pi n x).abs hdom fun φ =>
        abs_prod_le_sum_one_add_pow_two_mul (by omega) fun i => φ (x i)
    have h3 : ∫ φ, (∑ i : Fin n, (1 + (φ (x i)) ^ (2 * n))) ∂P =
        ∑ i : Fin n, (1 + ∫ φ, (φ (x i)) ^ (2 * n) ∂P) := by
      rw [integral_finsetSum Finset.univ fun i _ => hterm_int i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_add (integrable_const 1) (hpow_int i), integral_const, probReal_univ, one_smul]
    have h4 : ∑ i : Fin n, (1 + ∫ φ, (φ (x i)) ^ (2 * n) ∂P) ≤
        (n : ℝ) * (1 + ssbEvenMomentBound m_γ β n) := by
      calc ∑ i : Fin n, (1 + ∫ φ, (φ (x i)) ^ (2 * n) ∂P)
          ≤ ∑ _i : Fin n, (1 + ssbEvenMomentBound m_γ β n) := Finset.sum_le_sum fun i _ => by
            have hmom' := latCosine_site_even_moment_le_4k hk hκ hm hβ hμ1 hμκ (x i) n
            linarith
        _ = (n : ℝ) * (1 + ssbEvenMomentBound m_γ β n) := by simp; ring
    exact (h1.trans (h2.trans (h3.le.trans h4))).trans (le_max_right _ _)

/-- **Volume-Uniform Long-Range Order at `θ = π` (`latCosine_uniform_lro`):**
for any `m_γ > 0, β > 0`, there exist `κ₀ ≥ 0` and (for every `κ ≥ κ₀`) `μ₀ ≥ max 1 (4 * κ / β²)`
such that for all `μ ≥ μ₀`, every `k ≥ 1`, and ALL pairs of sites `p, q : Lat2D (4 * k)`:
`∫ φ p * φ q ∂latCosineMeasure (4 * k) κ m_γ μ β π ≥ (π / (2 * β))² / 2`. -/
theorem latCosine_uniform_lro {m_γ β : ℝ} (hm : 0 < m_γ) (hβ : 0 < β) :
    ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ κ : ℝ, κ₀ ≤ κ →
      ∃ μ₀ : ℝ, 1 ≤ μ₀ ∧ 4 * κ / β ^ 2 ≤ μ₀ ∧ ∀ μ : ℝ, μ₀ ≤ μ →
        ∀ (k : ℕ), 1 ≤ k → ∀ p q : Lat2D (4 * k),
          (Real.pi / (2 * β)) ^ 2 / 2 ≤
            ∫ φ : LatField (4 * k), φ p * φ q ∂latCosineMeasure (4 * k) κ m_γ μ β Real.pi := by
  set a : ℝ := Real.pi / (2 * β)
  have ha : 0 < a := by positivity
  set C₄ : ℝ := ssbEvenMomentBound m_γ β 2
  have hC₄ : 0 < C₄ := ssbEvenMomentBound_pos hm hβ 2
  set s : ℝ := Real.sqrt (min (1 / 32) (a ^ 4 / (64 * C₄)))
  have hs : 0 < s := Real.sqrt_pos.mpr (lt_min (by norm_num) (by positivity))
  set c : ℝ := max 6 (Real.log (128 / s) + 1)
  have hc6 : 6 ≤ c := le_max_left _ _
  obtain ⟨κ₀, hκ₀, hthr⟩ := exists_ssb_thresholds hm hβ hc6 (show (0 : ℝ) < 1 / 16 by norm_num)
  refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
  obtain ⟨μ₀, hμ₀1, hμ₀κ, hμ_all⟩ := hthr κ hκ
  refine ⟨μ₀, hμ₀1, hμ₀κ, fun μ hμ k hk p q => ?_⟩
  have hκ_nn : 0 ≤ κ := hκ₀.trans hκ
  have hμ1 : 1 ≤ μ := hμ₀1.trans hμ
  have hμκ : 4 * κ / β ^ 2 ≤ μ := hμ₀κ.trans hμ
  obtain ⟨hdom, hbar⟩ := hμ_all μ hμ
  let P := latCosineMeasure (4 * k) κ m_γ μ β Real.pi
  have _ := isProbabilityMeasure_latCosineMeasure (4 * k) hκ_nn hm μ β Real.pi
  set r : ℝ := 128 * Real.exp (-c)
  have hr_le_s : r ≤ s := by
    have hlog : Real.log (128 / s) < c := by have := le_max_right (6 : ℝ) (Real.log (128 / s) + 1); linarith
    have hexp : 128 / s ≤ Real.exp c := by
      rw [← Real.exp_log (by positivity : 0 < 128 / s)]; exact Real.exp_le_exp.mpr hlog.le
    dsimp only [r]; rw [Real.exp_neg]
    have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp) (by norm_num : (0 : ℝ) ≤ 128)
    refine hmul.trans_eq ?_; field_simp [hs.ne']
  have hr2_le : r ^ 2 ≤ min (1 / 32) (a ^ 4 / (64 * C₄)) := by
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ r) hr_le_s
    rwa [← sq, ← sq, Real.sq_sqrt (le_min (by norm_num) (by positivity))] at hsq
  let A_bad : Set (LatField (4 * k)) := {φ | |φ p| ≤ a} ∪ {φ | |φ q| ≤ a}
  let B_opp : Set (LatField (4 * k)) := {φ | φ p * φ q < 0}
  let G_good : Set (LatField (4 * k)) := (A_bad ∪ B_opp)ᶜ
  have hA_meas : MeasurableSet A_bad :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply p)) measurable_const).union
      (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply q)) measurable_const)
  have hB_meas : MeasurableSet B_opp :=
    measurableSet_lt ((measurable_pi_apply p).mul (measurable_pi_apply q)) measurable_const
  have hG_meas : MeasurableSet G_good := (hA_meas.union hB_meas).compl
  have hPA : P.real A_bad ≤ 1 / 8 := by
    have hu := MeasureTheory.measureReal_union_le (μ := P) {φ : LatField (4 * k) | |φ p| ≤ a} {φ | |φ q| ≤ a}
    have hbp : P.real {φ : LatField (4 * k) | |φ p| ≤ a} ≤ 1 / 16 :=
      (latCosine_barrier_prob_le_4k hk hκ_nn hm hβ hμ1 hμκ p).trans hbar
    have hbq : P.real {φ : LatField (4 * k) | |φ q| ≤ a} ≤ 1 / 16 :=
      (latCosine_barrier_prob_le_4k hk hκ_nn hm hβ hμ1 hμκ q).trans hbar
    linarith
  have hPB : P.real B_opp ≤ 4 * r ^ 2 := by
    have hB_eq : B_opp = {φ : LatField (4 * k) | 0 < φ p ∧ φ q < 0} ∪ {φ | φ p < 0 ∧ 0 < φ q} := by
      ext φ; simp [B_opp, mul_neg_iff]
    have h1 : P.real {φ : LatField (4 * k) | 0 < φ p ∧ φ q < 0} ≤ 2 * r ^ 2 :=
      (MeasureTheory.measureReal_mono (show {φ : LatField (4 * k) | 0 < φ p ∧ φ q < 0} ⊆
        {φ | 0 < φ p ∧ φ q ≤ 0} from fun _ ⟨h1, h2⟩ => ⟨h1, h2.le⟩)).trans
        (latCosine_opposite_sign_prob_le hk hκ_nn hm hβ hμ1 hμκ hc6 hdom p q)
    have h2 : P.real {φ : LatField (4 * k) | φ p < 0 ∧ 0 < φ q} =
        P.real {φ : LatField (4 * k) | 0 < φ p ∧ φ q < 0} := by
      have hpre : {φ : LatField (4 * k) | φ p < 0 ∧ 0 < φ q} =
          (fun φ : LatField (4 * k) => -φ) ⁻¹' {φ | 0 < φ p ∧ φ q < 0} := by
        ext φ; simp
      have hm_s : MeasurableSet {φ : LatField (4 * k) | 0 < φ p ∧ φ q < 0} :=
        (measurableSet_lt measurable_const (measurable_pi_apply p)).inter
          (measurableSet_lt (measurable_pi_apply q) measurable_const)
      have hneg_m : Measurable (fun φ : LatField (4 * k) => -φ) :=
        measurable_pi_lambda _ fun x => (measurable_pi_apply x).neg
      rw [hpre, Measure.real_def, Measure.real_def, ← Measure.map_apply hneg_m hm_s, latCosineMeasure_cp_pi]
    rw [hB_eq]
    exact (MeasureTheory.measureReal_union_le _ _).trans (by linarith)
  have hPG : (3 / 4 : ℝ) ≤ P.real G_good := by
    have hcompl : P.real G_good = 1 - P.real (A_bad ∪ B_opp) := by
      dsimp only [G_good]
      rw [MeasureTheory.probReal_compl_eq_one_sub (hA_meas.union hB_meas)]
    have hu := MeasureTheory.measureReal_union_le (μ := P) A_bad B_opp
    have hr_18 : 4 * r ^ 2 ≤ 1 / 8 := by linarith [hr2_le.trans (min_le_left _ _)]
    linarith
  set δ : ℝ := a ^ 2 / (4 * C₄)
  have hδ : 0 < δ := by positivity
  have hpt : ∀ φ : LatField (4 * k),
      a ^ 2 * G_good.indicator (fun _ => (1 : ℝ)) φ -
        ((δ / 4) * ((φ p) ^ 4 + (φ q) ^ 4) + (1 / (2 * δ)) * B_opp.indicator (fun _ => (1 : ℝ)) φ) ≤
      φ p * φ q := fun φ => by
    by_cases hG : φ ∈ G_good
    · have hnotB : φ ∉ B_opp := fun h => hG (Or.inr h)
      have hnotA : φ ∉ A_bad := fun h => hG (Or.inl h)
      have hp_gt : a < |φ p| := not_le.mp fun h => hnotA (Or.inl h)
      have hq_gt : a < |φ q| := not_le.mp fun h => hnotA (Or.inr h)
      have hprod_nn : 0 ≤ φ p * φ q := not_lt.mp hnotB
      have hprod_ge : a ^ 2 ≤ φ p * φ q := by
        rw [← abs_of_nonneg hprod_nn, abs_mul, sq]
        exact mul_le_mul hp_gt.le hq_gt.le ha.le (abs_nonneg _)
      rw [Set.indicator_of_mem hG, Set.indicator_of_notMem hnotB, mul_one, mul_zero, add_zero]
      have hnn : 0 ≤ (δ / 4) * ((φ p) ^ 4 + (φ q) ^ 4) := by positivity
      linarith
    · rw [Set.indicator_of_notMem hG, mul_zero, zero_sub]
      by_cases hB : φ ∈ B_opp
      · rw [Set.indicator_of_mem hB, mul_one]
        have h1 : |φ p * φ q| ≤ (δ / 2) * (φ p * φ q) ^ 2 + 1 / (2 * δ) := by
          have hsq : 0 ≤ (δ * |φ p * φ q| - 1) ^ 2 := sq_nonneg _
          have h2 : 2 * δ * |φ p * φ q| ≤ δ ^ 2 * (φ p * φ q) ^ 2 + 1 := by
            have : (δ * |φ p * φ q| - 1) ^ 2 = δ ^ 2 * (φ p * φ q) ^ 2 - 2 * δ * |φ p * φ q| + 1 := by
              rw [sub_sq, mul_pow, sq_abs]; ring
            linarith
          have hdiv := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * δ)
          refine (by field_simp [hδ.ne'] : |φ p * φ q| = 2 * δ * |φ p * φ q| / (2 * δ)).trans_le (hdiv.trans_eq ?_)
          field_simp [hδ.ne']
        have h2 : (φ p * φ q) ^ 2 ≤ ((φ p) ^ 4 + (φ q) ^ 4) / 2 := by
          have : 0 ≤ ((φ p) ^ 2 - (φ q) ^ 2) ^ 2 := sq_nonneg _
          linarith [show ((φ p) ^ 2 - (φ q) ^ 2) ^ 2 = (φ p) ^ 4 - 2 * (φ p * φ q) ^ 2 + (φ q) ^ 4 by ring]
        have h3 : -(φ p * φ q) ≤ |φ p * φ q| := neg_le_abs _
        nlinarith
      · rw [Set.indicator_of_notMem hB, mul_zero, add_zero]
        have hnn1 : 0 ≤ φ p * φ q := not_lt.mp hB
        have hnn2 : 0 ≤ (δ / 4) * ((φ p) ^ 4 + (φ q) ^ 4) := by positivity
        linarith
  have hp4_int : Integrable (fun φ : LatField (4 * k) => (φ p) ^ 4) P :=
    (integrable_abs_pow_latCosineMeasure hκ_nn hm μ β Real.pi p 4).congr
      (Eventually.of_forall fun φ => by dsimp only; rw [show |φ p| ^ 4 = (|φ p| ^ 2) ^ 2 by ring, sq_abs]; ring)
  have hq4_int : Integrable (fun φ : LatField (4 * k) => (φ q) ^ 4) P :=
    (integrable_abs_pow_latCosineMeasure hκ_nn hm μ β Real.pi q 4).congr
      (Eventually.of_forall fun φ => by dsimp only; rw [show |φ q| ^ 4 = (|φ q| ^ 2) ^ 2 by ring, sq_abs]; ring)
  have hG_int : Integrable (G_good.indicator (fun _ => (1 : ℝ))) P := (integrable_const 1).indicator hG_meas
  have hB_int : Integrable (B_opp.indicator (fun _ => (1 : ℝ))) P := (integrable_const 1).indicator hB_meas
  have hpq_int : Integrable (fun φ : LatField (4 * k) => φ p * φ q) P := by
    have h := integrable_prod_latCosineMeasure hκ_nn hm μ β Real.pi 2 ![p, q]
    exact h.congr (Eventually.of_forall fun φ => by simp [Fin.prod_univ_two])
  have hpq4_int : Integrable (fun φ : LatField (4 * k) => (φ p) ^ 4 + (φ q) ^ 4) P := hp4_int.add hq4_int
  have hsub2_int : Integrable (fun φ : LatField (4 * k) =>
      (δ / 4) * ((φ p) ^ 4 + (φ q) ^ 4) + (1 / (2 * δ)) * B_opp.indicator (fun _ => (1 : ℝ)) φ) P :=
    (hpq4_int.const_mul (δ / 4)).add (hB_int.const_mul (1 / (2 * δ)))
  have hlhs_int : Integrable (fun φ : LatField (4 * k) =>
      a ^ 2 * G_good.indicator (fun _ => (1 : ℝ)) φ -
        ((δ / 4) * ((φ p) ^ 4 + (φ q) ^ 4) + (1 / (2 * δ)) * B_opp.indicator (fun _ => (1 : ℝ)) φ)) P :=
    (hG_int.const_mul (a ^ 2)).sub hsub2_int
  have hint_mono := integral_mono hlhs_int hpq_int hpt
  rw [integral_sub (hG_int.const_mul (a ^ 2)) hsub2_int,
    integral_add (hpq4_int.const_mul (δ / 4)) (hB_int.const_mul (1 / (2 * δ))),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add hp4_int hq4_int,
    integral_indicator_const _ hG_meas, integral_indicator_const _ hB_meas,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one] at hint_mono
  have hmp4 : ∫ φ : LatField (4 * k), (φ p) ^ 4 ∂P ≤ C₄ :=
    latCosine_site_even_moment_le_4k hk hκ_nn hm hβ hμ1 hμκ p 2
  have hmq4 : ∫ φ : LatField (4 * k), (φ q) ^ 4 ∂P ≤ C₄ :=
    latCosine_site_even_moment_le_4k hk hκ_nn hm hβ hμ1 hμκ q 2
  have hterm1 : (δ / 4) * ((∫ φ, (φ p) ^ 4 ∂P) + (∫ φ, (φ q) ^ 4 ∂P)) ≤ a ^ 2 / 8 := by
    have hsum : (∫ φ, (φ p) ^ 4 ∂P) + (∫ φ, (φ q) ^ 4 ∂P) ≤ 2 * C₄ := by linarith
    calc (δ / 4) * ((∫ φ, (φ p) ^ 4 ∂P) + (∫ φ, (φ q) ^ 4 ∂P))
        ≤ (δ / 4) * (2 * C₄) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = a ^ 2 / 8 := by dsimp only [δ]; field_simp [hC₄.ne']; ring
  have hterm2 : (1 / (2 * δ)) * P.real B_opp ≤ a ^ 2 / 8 := by
    have hr2_a : r ^ 2 ≤ a ^ 4 / (64 * C₄) := hr2_le.trans (min_le_right _ _)
    calc (1 / (2 * δ)) * P.real B_opp
        ≤ (1 / (2 * δ)) * (4 * r ^ 2) := mul_le_mul_of_nonneg_left hPB (by positivity)
      _ ≤ (1 / (2 * δ)) * (4 * (a ^ 4 / (64 * C₄))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2_a zero_le_four) (by positivity)
      _ = a ^ 2 / 8 := by dsimp only [δ]; field_simp [ha.ne', hC₄.ne']; ring
  nlinarith [sq_nonneg a]

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
