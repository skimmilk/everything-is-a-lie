/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelson

/-!
# GKS Shift Monotonicity and Test-Function Monotonicity for Lattice Half-Dirichlet `φ⁴₂`

Extends `LatticeTorusNelsonFerro` with two lattice GKS monotonicity inequalities:

1. **Shift Monotonicity (`latHDSchwinger_mono_shift`):** for `Δc₁ ≤ Δc₂`, `lam > 0`, `N ≥ 2`, and
   nonnegative test functions `f_k ≥ 0` supported in `Ω`,
   `latHDSchwinger ... Δc₁ Ω f ≤ latHDSchwinger ... Δc₂ Ω f`
   (by `gks_monotone_in_J` with nonnegative diagonal coupling `6 λ δ² (Δc₂ - Δc₁)`).
2. **Test-Function Monotonicity (`latHDSchwinger_mono_test`, `latHDSchwinger_mono_volume_and_test`):**
   for `Ω₁ ⊆ Ω₂` and `0 ≤ f₁ k x ≤ f₂ k x` with `f₁` supported in `Ω₁` and `f₂` supported in `Ω₂`,
   `latHDSchwinger ... Ω₁ f₁ ≤ latHDSchwinger ... Ω₂ f₂`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma latHDSchwinger_eq_sum_moments {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ)
    (Ω : Finset (Fin N × Fin N)) {n : ℕ} (f : Fin n → (Fin N × Fin N) → ℝ)
    (hf_supp : ∀ k, ∀ x ∉ Ω, f k x = 0) :
    let hN : 1 ≤ N := by omega
    let mult : (Fin n → Fin N × Fin N) → (Fin N × Fin N) → ℕ := fun s x =>
      (Finset.univ.filter fun k : Fin n => s k = x).card
    latHDSchwinger L hL m hm N hN lam Δc Ω f =
      ((latSpacing L N) ^ 2) ^ n * ∑ s : Fin n → Fin N × Fin N,
        (∏ k : Fin n, f k (s k)) * latHDMoment L hL m hm N hN lam Δc Ω (mult s) := by
  classical
  intro hN mult
  have hlam_s := latHDSiteQuartic_pos hL hN hlam
  set a := latHDSiteQuad L m N lam Δc
  set lam_s := latHDSiteQuartic L N lam
  have : IsProbabilityMeasure (phi4SiteMeasure a lam_s) := isProbabilityMeasure_phi4SiteMeasure a hlam_s
  have hpt : ∀ φ : ↥Ω → ℝ, ∏ k : Fin n, ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i) =
      ((latSpacing L N) ^ 2) ^ n * ∑ s : Fin n → Fin N × Fin N,
        (∏ k : Fin n, f k (s k)) * monomial (fun i : ↥Ω => mult s i.1) φ := fun φ => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; congr 1
    have hs : ∀ k : Fin n, ∑ i : ↥Ω, f k i.1 * φ i = ∑ x : Fin N × Fin N, if hx : x ∈ Ω then f k x * φ ⟨x, hx⟩ else 0 := fun k => by
      rw [(Finset.sum_subset (Finset.subset_univ Ω) fun x _ hx => by simp [hx]).symm, ← Finset.sum_coe_sort Ω]
      exact Finset.sum_congr rfl fun i _ => by simp [i.2]
    simp_rw [hs, Fintype.prod_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hmem : ∀ k : Fin n, s k ∈ Ω
    · simp only [hmem, ↓reduceDIte, Finset.prod_mul_distrib]; congr 1
      unfold monomial
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun k : Fin n => (⟨s k, hmem k⟩ : ↥Ω)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]), Finset.prod_const]
      congr 1; exact congrArg Finset.card (Finset.filter_congr fun k _ => by simp [Subtype.ext_iff])
    · push Not at hmem; obtain ⟨k₀, hk₀⟩ := hmem
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀]),
        Finset.prod_eq_zero (Finset.mem_univ k₀) (hf_supp k₀ (s k₀) hk₀), zero_mul]
  have hint_mon : ∀ α : (Fin N × Fin N) → ℕ,
      Integrable (fun φ : ↥Ω → ℝ => monomial (fun i : ↥Ω => α i.1) φ) (latHDMeasure L hL m hm N hN lam Δc Ω) := fun α => by
    let JΩ : ↥Ω → ↥Ω → ℝ := fun i j => latTorusCoupling N hN i.1 j.1
    rw [latHDMeasure_eq_ferroMeasure hL hm hN2 hlam Δc Ω]
    change Integrable (fun φ : ↥Ω → ℝ => monomial (fun i : ↥Ω => α i.1) φ)
      (ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure a lam_s) JΩ)
    rw [ferroMeasure]
    have hfi := ferroIntegrable_phi4 (fun _ : ↥Ω => a) (fun _ => lam_s) (fun _ => hlam_s) JΩ
    have hne0 : ENNReal.ofReal (ferroPartition (fun _ : ↥Ω => phi4SiteMeasure a lam_s) JΩ)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ferroPartition_pos hfi))).ne'
    have hm_fw : Measurable (fun x : ↥Ω → ℝ => ENNReal.ofReal (ferroWeight JΩ x)) :=
      ENNReal.measurable_ofReal.comp (measurable_ferroWeight JΩ)
    rw [integrable_smul_measure hne0 ENNReal.ofReal_ne_top,
      integrable_withDensity_iff hm_fw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact (integrable_monomial_mul_ferroWeight hfi (fun i : ↥Ω => α i.1)).congr (Eventually.of_forall fun φ => by
      dsimp only; rw [ENNReal.toReal_ofReal (ferroWeight_pos JΩ φ).le, mul_comm])
  unfold latHDSchwinger latHDMoment; simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun s _ => (hint_mon (mult s)).const_mul _]
  congr 1; exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

private lemma ferroMeasure_phi4_density {ι : Type*} [Fintype ι] (a : ℝ) {lam_s : ℝ} (hlam_s : 0 < lam_s)
    (J : ι → ι → ℝ) :
    have : IsProbabilityMeasure (phi4SiteMeasure a lam_s) := isProbabilityMeasure_phi4SiteMeasure a hlam_s
    ∃ C : ℝ≥0∞, ferroMeasure (fun _ : ι => phi4SiteMeasure a lam_s) J =
      C • (volume : Measure (ι → ℝ)).withDensity (fun φ =>
        ENNReal.ofReal (Real.exp ((∑ i : ι, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)) + pairEnergy J φ))) := by
  have : IsProbabilityMeasure (phi4SiteMeasure a lam_s) := isProbabilityMeasure_phi4SiteMeasure a hlam_s
  let Z := phi4SitePartition a lam_s
  have hZ : 0 < Z := phi4SitePartition_pos a hlam_s
  let g : ℝ → ℝ := fun t => Z⁻¹ * phi4SiteDensity a lam_s t
  have hg_nn : ∀ t, 0 ≤ g t := fun t => mul_nonneg (inv_nonneg.mpr hZ.le) (phi4SiteDensity_pos a lam_s t).le
  have hg_int : Integrable g volume := (integrable_phi4SiteDensity a hlam_s).const_mul _
  have hm_site : Measurable (fun t : ℝ => ENNReal.ofReal (phi4SiteDensity a lam_s t)) :=
    ENNReal.measurable_ofReal.comp (by unfold phi4SiteDensity; fun_prop : Continuous _).measurable
  have hm_sum4 : Measurable (fun φ : ι → ℝ => ENNReal.ofReal (Real.exp (∑ i : ι, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop : Continuous _).measurable
  have hm_fw : Measurable (fun φ : ι → ℝ => ENNReal.ofReal (ferroWeight J φ)) :=
    ENNReal.measurable_ofReal.comp (measurable_ferroWeight J)
  have hsite : (fun _ : ι => phi4SiteMeasure a lam_s) = fun _ : ι =>
      (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g t)) :=
    funext fun _ => by
      rw [phi4SiteMeasure, ← withDensity_smul _ hm_site]
      congr 1; funext t; simp only [Pi.smul_apply, smul_eq_mul, g]
      exact (ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)).symm
  have hpi_wd : Measure.pi (fun _ : ι => (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g t))) =
      (volume : Measure (ι → ℝ)).withDensity (fun φ => ENNReal.ofReal (∏ i : ι, g (φ i))) := by
    have : ∀ _ : ι, SigmaFinite ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g t))) :=
      fun i => by rw [← congrFun hsite i]; exact IsFiniteMeasure.toSigmaFinite _
    refine Measure.pi_eq fun s hs => ?_
    have hind : (Set.univ.pi s).indicator (fun φ : ι → ℝ => ∏ i : ι, g (φ i)) =
        fun φ => ∏ i : ι, (s i).indicator g (φ i) := funext fun φ => by
      by_cases hφ : φ ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hφ]; exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hφ i trivial) g).symm
      · rw [Set.indicator_of_notMem hφ]; simp only [Set.mem_univ_pi, not_forall] at hφ; obtain ⟨i₀, hi₀⟩ := hφ
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ g)).symm
    have hpi_int : Integrable (fun φ : ι → ℝ => ∏ i : ι, (s i).indicator g (φ i)) volume :=
      Integrable.fintype_prod fun i => hg_int.indicator (hs i)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
      show (Set.univ.pi s).indicator (fun φ => ENNReal.ofReal (∏ i, g (φ i))) =
        fun φ => ENNReal.ofReal (∏ i, (s i).indicator g (φ i)) from funext fun φ => by
          rw [← congrFun hind φ]; by_cases hφ : φ ∈ Set.univ.pi s <;> simp [hφ],
      ← ofReal_integral_eq_lintegral_ofReal hpi_int (Eventually.of_forall fun _ =>
        Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => hg_nn _) _),
      integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
        integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => hg_nn _) _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
      show (s i).indicator (fun t => ENNReal.ofReal (g t)) =
        fun t => ENNReal.ofReal ((s i).indicator g t) from funext fun t => by by_cases ht : t ∈ s i <;> simp [ht],
      ← ofReal_integral_eq_lintegral_ofReal (hg_int.indicator (hs i))
        (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => hg_nn _) _)]
  have hpi : Measure.pi (fun _ : ι => phi4SiteMeasure a lam_s) =
      (ENNReal.ofReal (Z⁻¹ ^ Fintype.card ι)) •
        (volume : Measure (ι → ℝ)).withDensity (fun φ => ENNReal.ofReal (Real.exp (∑ i : ι, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)))) := by
    rw [hsite, hpi_wd]
    have hprod : (fun φ : ι → ℝ => ENNReal.ofReal (∏ i : ι, g (φ i))) =
        (ENNReal.ofReal (Z⁻¹ ^ Fintype.card ι)) •
          (fun φ => ENNReal.ofReal (Real.exp (∑ i : ι, (-lam_s * (φ i) ^ 4 - a * (φ i) ^ 2)))) := funext fun φ => by
      simp only [g, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, phi4SiteDensity,
        ← Real.exp_sum, Pi.smul_apply, smul_eq_mul]
      exact ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hZ.le) _)
    rw [hprod, withDensity_smul _ hm_sum4]
  refine ⟨ENNReal.ofReal (ferroPartition (fun _ : ι => phi4SiteMeasure a lam_s) J)⁻¹ * ENNReal.ofReal (Z⁻¹ ^ Fintype.card ι), ?_⟩
  rw [ferroMeasure, hpi, withDensity_smul_measure, smul_smul, ← withDensity_mul _ hm_sum4 hm_fw]
  congr 1; congr 1; funext φ; simp only [Pi.mul_apply, ferroWeight]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

/-- **GKS-II Monotonicity in the Wick-Ordering Shift `Δc`:**
for `Δc₁ ≤ Δc₂`, `lam > 0`, `N ≥ 2`, and nonnegative `f_k ≥ 0` supported in `Ω`,
`latHDSchwinger ... Δc₁ Ω f ≤ latHDSchwinger ... Δc₂ Ω f`. -/
theorem latHDSchwinger_mono_shift {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) {Δc₁ Δc₂ : ℝ} (hΔ : Δc₁ ≤ Δc₂)
    (Ω : Finset (Fin N × Fin N)) {n : ℕ} {f : Fin n → (Fin N × Fin N) → ℝ}
    (hf_nn : ∀ k x, 0 ≤ f k x) (hf_supp : ∀ k, ∀ x ∉ Ω, f k x = 0) :
    let hN : 1 ≤ N := by omega
    latHDSchwinger L hL m hm N hN lam Δc₁ Ω f ≤ latHDSchwinger L hL m hm N hN lam Δc₂ Ω f := by
  classical
  intro hN
  have hlam_s := latHDSiteQuartic_pos hL hN hlam
  set a₁ := latHDSiteQuad L m N lam Δc₁
  set a₂ := latHDSiteQuad L m N lam Δc₂
  set lam_s := latHDSiteQuartic L N lam
  have : IsProbabilityMeasure (phi4SiteMeasure a₁ lam_s) := isProbabilityMeasure_phi4SiteMeasure a₁ hlam_s
  have : IsProbabilityMeasure (phi4SiteMeasure a₂ lam_s) := isProbabilityMeasure_phi4SiteMeasure a₂ hlam_s
  let c : ℝ := 6 * lam * (latSpacing L N) ^ 2 * (Δc₂ - Δc₁)
  have hc_nn : 0 ≤ c := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam.le) (sq_nonneg _)) (sub_nonneg.mpr hΔ)
  let J₀ : ↥Ω → ↥Ω → ℝ := fun i j => latTorusCoupling N hN i.1 j.1
  let J₁ : ↥Ω → ↥Ω → ℝ := fun i j => latTorusCoupling N hN i.1 j.1 + if i = j then c else 0
  have hJ₀_nn : ∀ i j, 0 ≤ J₀ i j := fun i j => latTorusCoupling_nonneg N hN i.1 j.1
  have hJ_le : ∀ i j, J₀ i j ≤ J₁ i j := fun i j => by dsimp [J₀, J₁]; split_ifs <;> linarith
  have hfi₁ : FerroIntegrable (fun _ : ↥Ω => phi4SiteMeasure a₁ lam_s) J₁ :=
    ferroIntegrable_phi4 (fun _ => a₁) (fun _ => lam_s) (fun _ => hlam_s) J₁
  have hfi₂ : FerroIntegrable (fun _ : ↥Ω => phi4SiteMeasure a₂ lam_s) J₀ :=
    ferroIntegrable_phi4 (fun _ => a₂) (fun _ => lam_s) (fun _ => hlam_s) J₀
  have hmeas_eq : latHDMeasure L hL m hm N hN lam Δc₂ Ω =
      ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure a₁ lam_s) J₁ := by
    rw [latHDMeasure_eq_ferroMeasure hL hm hN2 hlam Δc₂ Ω]
    have : IsProbabilityMeasure (ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure a₂ lam_s) J₀) :=
      isProbabilityMeasure_ferroMeasure hfi₂
    have : IsProbabilityMeasure (ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure a₁ lam_s) J₁) :=
      isProbabilityMeasure_ferroMeasure hfi₁
    have ha_diff : a₁ - c = a₂ := by dsimp [a₁, a₂, c, latHDSiteQuad]; ring
    obtain ⟨C₂, hC₂⟩ := ferroMeasure_phi4_density (ι := ↥Ω) a₂ hlam_s J₀
    obtain ⟨C₁, hC₁⟩ := ferroMeasure_phi4_density (ι := ↥Ω) a₁ hlam_s J₁
    have hE_eq : ∀ φ : ↥Ω → ℝ,
        (∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a₁ * (φ i) ^ 2)) + pairEnergy J₁ φ =
        (∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a₂ * (φ i) ^ 2)) + pairEnergy J₀ φ := fun φ => by
      have hPE : pairEnergy J₁ φ = pairEnergy J₀ φ + c * ∑ i : ↥Ω, (φ i) ^ 2 := by
        unfold pairEnergy; dsimp only [J₁, J₀]
        have h1 : ∀ i : ↥Ω, ∑ j : ↥Ω, (latTorusCoupling N hN i.1 j.1 + if i = j then c else 0) * φ i * φ j =
            (∑ j : ↥Ω, latTorusCoupling N hN i.1 j.1 * φ i * φ j) + c * (φ i) ^ 2 := fun i => by
          simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]; simp [sq]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hPE, ← add_assoc, add_right_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; rw [← ha_diff]; ring
    simp_rw [hE_eq] at hC₁
    let ν := (volume : Measure (↥Ω → ℝ)).withDensity (fun φ =>
      ENNReal.ofReal (Real.exp ((∑ i : ↥Ω, (-lam_s * (φ i) ^ 4 - a₂ * (φ i) ^ 2)) + pairEnergy J₀ φ)))
    have hu1 : C₂ * ν Set.univ = 1 := by simpa [Measure.smul_apply, smul_eq_mul, ν] using (congrArg (fun μ => μ Set.univ) hC₂).symm
    have hu2 : C₁ * ν Set.univ = 1 := by simpa [Measure.smul_apply, smul_eq_mul, ν] using (congrArg (fun μ => μ Set.univ) hC₁).symm
    have hI0 : ν Set.univ ≠ 0 := fun h0 => by simp [h0] at hu1
    have hIt : ν Set.univ ≠ ⊤ := fun ht => by
      by_cases hc : C₂ = 0
      · simp [hc] at hu1
      · rw [ht, ENNReal.mul_top hc] at hu1; exact ENNReal.top_ne_one hu1
    have hCeq : C₂ = C₁ := by
      calc C₂ = C₂ * ν Set.univ * (ν Set.univ)⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hI0 hIt, mul_one]
        _ = C₁ * ν Set.univ * (ν Set.univ)⁻¹ := by rw [hu1, hu2]
        _ = C₁ := by rw [mul_assoc, ENNReal.mul_inv_cancel hI0 hIt, mul_one]
    change ferroMeasure (fun _ : ↥Ω => phi4SiteMeasure a₂ lam_s) J₀ = _
    rw [hC₂, hC₁, hCeq]
  rw [latHDSchwinger_eq_sum_moments hL hm hN2 hlam Δc₁ Ω f hf_supp,
    latHDSchwinger_eq_sum_moments hL hm hN2 hlam Δc₂ Ω f hf_supp]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => hf_nn k (s k))) (by positivity)
  unfold latHDMoment
  rw [latHDMeasure_eq_ferroMeasure hL hm hN2 hlam Δc₁ Ω, hmeas_eq]
  exact gks_monotone_in_J (fun _ => phi4SiteMeasure_even a₁ hlam_s) hJ₀_nn hJ_le hfi₁ _

/-- **GKS-I Monotonicity in Nonnegative Test Functions:**
for `0 ≤ f₁ k x ≤ f₂ k x` supported in `Ω`, `lam > 0`, `N ≥ 2`,
`latHDSchwinger ... Ω f₁ ≤ latHDSchwinger ... Ω f₂`. -/
theorem latHDSchwinger_mono_test {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ)
    (Ω : Finset (Fin N × Fin N)) {n : ℕ} {f₁ f₂ : Fin n → (Fin N × Fin N) → ℝ}
    (hf₁_nn : ∀ k x, 0 ≤ f₁ k x) (hf_le : ∀ k x, f₁ k x ≤ f₂ k x)
    (hf₁_supp : ∀ k, ∀ x ∉ Ω, f₁ k x = 0) (hf₂_supp : ∀ k, ∀ x ∉ Ω, f₂ k x = 0) :
    let hN : 1 ≤ N := by omega
    latHDSchwinger L hL m hm N hN lam Δc Ω f₁ ≤ latHDSchwinger L hL m hm N hN lam Δc Ω f₂ := by
  classical
  intro hN
  rw [latHDSchwinger_eq_sum_moments hL hm hN2 hlam Δc Ω f₁ hf₁_supp,
    latHDSchwinger_eq_sum_moments hL hm hN2 hlam Δc Ω f₂ hf₂_supp]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by positivity)
  by_cases hs : ∀ k : Fin n, s k ∈ Ω
  · refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun k _ => hf₁_nn k (s k)) fun k _ => hf_le k (s k)) ?_
    exact (latHDMoment_monotone_volume hL hm hN2 hlam Δc (Finset.Subset.refl Ω) fun x hx => by
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun k _ h => hx (h ▸ hs k)).1
  · push Not at hs; obtain ⟨k₀, hk₀⟩ := hs
    rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (hf₁_supp k₀ (s k₀) hk₀),
      Finset.prod_eq_zero (Finset.mem_univ k₀) (hf₂_supp k₀ (s k₀) hk₀), zero_mul]

/-- **Combined Volume and Test-Function GKS Monotonicity:**
for `Ω₁ ⊆ Ω₂` and `0 ≤ f₁ k x ≤ f₂ k x` with `f₁` supported in `Ω₁` and `f₂` supported in `Ω₂`,
`latHDSchwinger ... Ω₁ f₁ ≤ latHDSchwinger ... Ω₂ f₂`. -/
theorem latHDSchwinger_mono_volume_and_test {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ} (hlam : 0 < lam) (Δc : ℝ)
    {Ω₁ Ω₂ : Finset (Fin N × Fin N)} (hsub : Ω₁ ⊆ Ω₂)
    {n : ℕ} {f₁ f₂ : Fin n → (Fin N × Fin N) → ℝ}
    (hf₁_nn : ∀ k x, 0 ≤ f₁ k x) (hf_le : ∀ k x, f₁ k x ≤ f₂ k x)
    (hf₁_supp : ∀ k, ∀ x ∉ Ω₁, f₁ k x = 0) (hf₂_supp : ∀ k, ∀ x ∉ Ω₂, f₂ k x = 0) :
    let hN : 1 ≤ N := by omega
    latHDSchwinger L hL m hm N hN lam Δc Ω₁ f₁ ≤ latHDSchwinger L hL m hm N hN lam Δc Ω₂ f₂ :=
  (latHDSchwinger_monotone_volume hL hm hN2 hlam Δc hsub hf₁_nn hf₁_supp).2.trans
    (latHDSchwinger_mono_test hL hm hN2 hlam Δc Ω₂ hf₁_nn hf_le
      (fun k x hx => hf₁_supp k x fun h => hx (hsub h)) hf₂_supp)

end

end SymmetryPhysics.QFT2D.Phi42D
