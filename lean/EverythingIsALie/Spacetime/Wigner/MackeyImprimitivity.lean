/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyMassive
import EverythingIsALie.Spacetime.Wigner.MackeyMassless

/-!
# Induced Poincaré System Commutant Master Theorem & Finite-Fiber Massless Classification

1. **Concrete `wignerMasslessL2Rep` Bridge:** Instantiating `inducedMasslessRep` with the 1D
   helicity character `iso2CharRep k` recovers `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)`.
2. **Finite-Fiber Induced Massless Helicity Classification:** Combining `ISO(2)` translation
   triviality, abelian Schur's lemma, `U(1)` character classification, and the massless commutant
   theorem proves that every irreducible induced massless system on a finite-dimensional strongly
   continuous unitary `ISO(2)` fiber is unitarily equivalent to `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)`
   for a unique `k : ℤ`.
3. **Scope Boundary:** These modules prove Mackey's commutant and intertwiner classification for
   induced Poincaré systems `(inducedMassivePVM, inducedMasslessPVM)`. The converse half of
   Mackey's imprimitivity theorem (showing every orbit-concentrated covariant system `(U, P)` is
   equivalent to an induced system) and SNAG existence of `P` are not proved here.
4. **Master Theorem & Sanity Checks:** Bundles massive and massless induced-system commutant
   theorems together with concrete spin-0 massive scalar and helicity-`1/2` Weyl fermion examples.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Massless Mackey Intertwiner Classification & Irreducibility / Equivalence -/

private lemma lorentzNullMeasure_open_pos_base {W : Set (Fin 3 → ℝ)} (hWo : IsOpen W)
    (hqW : (![0, 0, 1] : Fin 3 → ℝ) ∈ W) : 0 < lorentzNullMeasure W := by
  let q₀ : Fin 3 → ℝ := ![0, 0, 1]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hWo q₀ hqW
  refine lt_of_lt_of_le ?_ (measure_mono hball); rw [lorentzNullMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet]
  refine (lintegral_pos_iff_support (measurable_invNullEnergyDensity.ennreal_ofReal.mono le_rfl le_rfl)).mpr ?_
  have hsup : Metric.ball q₀ (min r (1 / 2)) ⊆ Function.support (fun q => ENNReal.ofReal (invNullEnergyDensity q)) ∩ Metric.ball q₀ r := fun q hq => by
    have hlt := Metric.mem_ball.mp hq
    have h2 : |q 2 - 1| < 1 / 2 := by
      have := (dist_pi_lt_iff (lt_min hr (by norm_num))).mp hlt 2; simp [Real.dist_eq, q₀] at this; linarith [this.2]
    exact ⟨(ENNReal.ofReal_pos.mpr (invNullEnergyDensity_pos fun h => by subst h; norm_num at h2)).ne', Metric.mem_ball.mpr (lt_of_lt_of_le hlt (min_le_left _ _))⟩
  rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume q₀ (lt_min hr (by norm_num))) (measure_mono hsup)

private lemma eq_of_ae_eq_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (Fin 3 → ℝ)} {f g : (Fin 3 → ℝ) → E} {q₀ : Fin 3 → ℝ}
    (hf : ContinuousAt f q₀) (hg : ContinuousAt g q₀) (hae : ∀ᵐ q ∂μ, f q = g q)
    (hopen : ∀ W : Set (Fin 3 → ℝ), IsOpen W → q₀ ∈ W → 0 < μ W) : f q₀ = g q₀ :=
  sub_eq_zero.mp (eq_const_of_ae_eq_of_continuousAt (hf.sub hg) (hae.mono fun _ h => sub_eq_zero.mpr h) hopen)

private lemma massless_intertwinesRep_of_ae_cov
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [FiniteDimensional ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [FiniteDimensional ℂ K₂]
    {σ₁ : ISO2 →* (K₁ →ₗᵢ[ℂ] K₁)} (hrot₁ : ∀ v : K₁, Continuous fun u : Circle => σ₁ (iso2Rot u) v)
    (htrans₁ : ∀ v : K₁, Continuous fun w : ℂ => σ₁ (iso2Trans w) v)
    {σ₂ : ISO2 →* (K₂ →ₗᵢ[ℂ] K₂)} (hrot₂ : ∀ v : K₂, Continuous fun u : Circle => σ₂ (iso2Rot u) v)
    (htrans₂ : ∀ v : K₂, Continuous fun w : ℂ => σ₂ (iso2Trans w) v)
    {M : (Fin 3 → ℝ) → (K₁ →L[ℂ] K₂)} {T₀ : K₁ →L[ℂ] K₂} (hNm : MeasurableSet {q | M q ≠ T₀})
    (hM_null : lorentzNullMeasure {q | M q ≠ T₀} = 0)
    (hcov : ∀ A : SL2C, ∀ᵐ q ∂lorentzNullMeasure,
      M q ∘L (inducedMasslessFiber σ₁ (poincareRot A) q).toContinuousLinearMap =
      (inducedMasslessFiber σ₂ (poincareRot A) q).toContinuousLinearMap ∘L M (boostSpatialNull A⁻¹ q)) :
    IntertwinesRep σ₁ σ₂ T₀ := fun g => ContinuousLinearMap.ext fun v => by
  let A := iso2ToSL2C g; let q₀ : Fin 3 → ℝ := ![0, 0, 1]
  have hE₀ : lightConeEnergy q₀ = 1 := by simp [lightConeEnergy, q₀, Fin.sum_univ_three]
  have hq₀_open : q₀ ∈ nullOpen := by change 0 < lightConeEnergy q₀ + q₀ 2; rw [hE₀]; simp [q₀]
  have hq₀_ne : q₀ ≠ 0 := nullOpen_ne_zero hq₀_open
  have hq₀_chart : lightConeChart q₀ hq₀_ne = masslessBase := Subtype.ext (by
    ext μ; fin_cases μ <;> simp [lightConeChart, lightConeVec, masslessBase, masslessRep, q₀, hE₀])
  have hA_fix : sl2ActLightCone A⁻¹ masslessBase = masslessBase := Subtype.ext (by
    have hmem : A⁻¹ ∈ Set.range iso2ToSL2C := ⟨g⁻¹, map_inv iso2ToSL2C g⟩; rw [iso2ToSL2C_range] at hmem; exact hmem)
  have hboost_q₀ : boostSpatialNull A⁻¹ q₀ = q₀ := by
    simp only [boostSpatialNull, hq₀_ne, ↓reduceDIte]; rw [hq₀_chart, hA_fix, ← hq₀_chart, spatialOfLightCone_lightConeChart]
  let U := nullOpen ∩ boostSpatialNull A⁻¹ ⁻¹' nullOpen
  have hU_open : IsOpen U := isOpen_nullOpen.inter (isOpen_nullOpen.preimage (continuous_boostSpatialNull A⁻¹))
  have hq₀_U : q₀ ∈ U := ⟨hq₀_open, by rw [Set.mem_preimage, hboost_q₀]; exact hq₀_open⟩
  have hf1 : ContinuousAt (fun q : Fin 3 → ℝ => T₀ (inducedMasslessFiber σ₁ (poincareRot A) q v)) q₀ :=
    T₀.continuous.continuousAt.comp ((continuousOn_inducedMasslessFiber_apply σ₁ hrot₁ htrans₁ (poincareRot A) v).continuousAt (hU_open.mem_nhds hq₀_U))
  have hf2 : ContinuousAt (fun q : Fin 3 → ℝ => inducedMasslessFiber σ₂ (poincareRot A) q (T₀ v)) q₀ :=
    (continuousOn_inducedMasslessFiber_apply σ₂ hrot₂ htrans₂ (poincareRot A) (T₀ v)).continuousAt (hU_open.mem_nhds hq₀_U)
  have hM_const : ∀ᵐ q ∂lorentzNullMeasure, M q = T₀ := ae_iff.mpr hM_null
  have hM_comp : ∀ᵐ q ∂lorentzNullMeasure, M (boostSpatialNull A⁻¹ q) = T₀ := ae_iff.mpr (by
    change lorentzNullMeasure (boostSpatialNull A⁻¹ ⁻¹' {q | M q ≠ T₀}) = 0
    rw [← Measure.map_apply (continuous_boostSpatialNull A⁻¹).measurable hNm, lorentzNullMeasure_map_boostSpatialNull A⁻¹, hM_null])
  have hae : ∀ᵐ q ∂lorentzNullMeasure, T₀ (inducedMasslessFiber σ₁ (poincareRot A) q v) = inducedMasslessFiber σ₂ (poincareRot A) q (T₀ v) := by
    filter_upwards [hcov A, hM_const, hM_comp] with q hc hm1 hm2
    rw [hm1, hm2] at hc; exact congr_arg (fun L : K₁ →L[ℂ] K₂ => L v) hc
  have h0 := eq_of_ae_eq_of_continuousAt hf1 hf2 hae fun _ hWo hqW => lorentzNullMeasure_open_pos_base hWo hqW
  have hwig : masslessWignerISO2 A (lightConeChart (boostSpatialNull A⁻¹ q₀) (boostSpatialNull_ne_zero A⁻¹ hq₀_ne)) = g := by
    have hc : lightConeChart (boostSpatialNull A⁻¹ q₀) (boostSpatialNull_ne_zero A⁻¹ hq₀_ne) = masslessBase := by
      rw [← hq₀_chart]; exact Subtype.ext (by simp [lightConeChart, hboost_q₀])
    rw [hc]; apply iso2ToSL2C_injective; rw [iso2ToSL2C_masslessWignerISO2]; unfold masslessWigner
    have hact : sl2ActLightCone A masslessBase = masslessBase := Subtype.ext (by
      have hmem : A ∈ Set.range iso2ToSL2C := ⟨g, rfl⟩; rw [iso2ToSL2C_range] at hmem; exact hmem)
    rw [hact, masslessBoost_base]; simp [A]
  have h1 : inducedMasslessFiber σ₁ (poincareRot A) q₀ v = σ₁ g v := by
    simp only [inducedMasslessFiber, hq₀_ne, ↓reduceDIte]
    change Complex.exp (I * (minkDot 0 (lightConeChart q₀ hq₀_ne).1 : ℂ)) •
      σ₁ (masslessWignerISO2 A (lightConeChart (boostSpatialNull A⁻¹ q₀) (boostSpatialNull_ne_zero A⁻¹ hq₀_ne))) v = σ₁ g v
    rw [minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hwig]
  have h2 : inducedMasslessFiber σ₂ (poincareRot A) q₀ (T₀ v) = σ₂ g (T₀ v) := by
    simp only [inducedMasslessFiber, hq₀_ne, ↓reduceDIte]
    change Complex.exp (I * (minkDot 0 (lightConeChart q₀ hq₀_ne).1 : ℂ)) •
      σ₂ (masslessWignerISO2 A (lightConeChart (boostSpatialNull A⁻¹ q₀) (boostSpatialNull_ne_zero A⁻¹ hq₀_ne))) (T₀ v) = σ₂ g (T₀ v)
    rw [minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hwig]
  rw [h1, h2] at h0; exact h0

/-- **Massless Mackey Intertwiner Classification:** Every bounded operator intertwining both
`inducedMasslessRep` and `inducedMasslessPVM` equals `induceMasslessIntertwiner T₀` for a unique
`ISO(2)`-intertwiner `T₀ : K₁ →L[ℂ] K₂`. -/
theorem massless_mackey_intertwiner_classification
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [FiniteDimensional ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
    (σ₁ : ISO2 →* (K₁ →ₗᵢ[ℂ] K₁)) (hrot₁ : ∀ v : K₁, Continuous fun u : Circle => σ₁ (iso2Rot u) v)
    (htrans₁ : ∀ v : K₁, Continuous fun w : ℂ => σ₁ (iso2Trans w) v)
    (σ₂ : ISO2 →* (K₂ →ₗᵢ[ℂ] K₂)) (hrot₂ : ∀ v : K₂, Continuous fun u : Circle => σ₂ (iso2Rot u) v)
    (htrans₂ : ∀ v : K₂, Continuous fun w : ℂ => σ₂ (iso2Trans w) v) :
    (∀ T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ →
      IntertwinesSystem (inducedMasslessPVM σ₁ hrot₁ htrans₁) (inducedMasslessPVM σ₂ hrot₂ htrans₂) (induceMasslessIntertwiner T₀)) ∧
    (∀ T : Lp K₁ 2 lorentzNullMeasure →L[ℂ] Lp K₂ 2 lorentzNullMeasure,
      IntertwinesSystem (inducedMasslessPVM σ₁ hrot₁ htrans₁) (inducedMasslessPVM σ₂ hrot₂ htrans₂) T →
        ∃! T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ ∧ T = induceMasslessIntertwiner T₀) := by
  let μ := lorentzNullMeasure
  have hfwd : ∀ T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ →
      IntertwinesSystem (inducedMasslessPVM σ₁ hrot₁ htrans₁) (inducedMasslessPVM σ₂ hrot₂ htrans₂) (induceMasslessIntertwiner T₀) :=
    fun T₀ hT₀ => ⟨fun g => ContinuousLinearMap.ext fun ψ => Lp.ext (by
      filter_upwards [constMulCLM_coeFn μ T₀ (inducedMasslessOp σ₁ hrot₁ htrans₁ g ψ), inducedMasslessOp_coeFn σ₁ hrot₁ htrans₁ g ψ,
        inducedMasslessOp_coeFn σ₂ hrot₂ htrans₂ g (constMulCLM μ T₀ ψ),
        (measurePreserving_boostSpatialNull g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (constMulCLM_coeFn μ T₀ ψ), ae_ne_zero_null] with q h1 h2 h3 h4 hq0
      simp only [Function.comp_apply] at h4
      change (constMulCLM μ T₀ (inducedMasslessOp σ₁ hrot₁ htrans₁ g ψ)) q = (inducedMasslessOp σ₂ hrot₂ htrans₂ g (constMulCLM μ T₀ ψ)) q
      rw [h1, h2, h3, h4]; simp only [inducedMasslessFiber, hq0, ↓reduceDIte]
      change T₀ (Complex.exp _ • σ₁ _ _) = Complex.exp _ • σ₂ _ (T₀ _); rw [map_smul]; congr 1; exact congr_arg (fun L : K₁ →L[ℂ] K₂ => L _) (hT₀ _)),
      fun s hs => constMulCLM_comm_indMul μ T₀ (continuous_lightConeVec.measurable hs)⟩
  refine ⟨hfwd, fun T hT => ?_⟩
  let D' : ℕ → Set (Fin 3 → ℝ) := fun n => nullShell n \ ⋃ k < n, nullShell k
  have hD'm (n : ℕ) : MeasurableSet (D' n) := (measurableSet_nullShell n).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => measurableSet_nullShell k)
  have hD'd : Pairwise (Disjoint on D') := fun i j hij => Set.disjoint_left.mpr fun q hi hj => by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hj.2 (Set.mem_biUnion hlt hi.1)
    · exact hi.2 (Set.mem_biUnion hgt hj.1)
  have hD'u : ∀ᵐ q ∂μ, ∃ n, q ∈ D' n := ae_ne_zero_null.mono fun q hq0 => by
    obtain ⟨n, hn1⟩ := exists_nat_gt (max (lightConeEnergy q) (lightConeEnergy q)⁻¹)
    have hmem : ∃ m, q ∈ nullShell m := ⟨n, (div_le_iff₀ (by positivity)).mpr (by
      have := (inv_lt_iff_one_lt_mul₀ (lightConeEnergy_pos hq0)).mp (lt_of_le_of_lt (le_max_right _ _) hn1); nlinarith),
      by linarith [lt_of_le_of_lt (le_max_left _ _) hn1]⟩
    classical exact ⟨Nat.find hmem, Nat.find_spec hmem, fun h => by obtain ⟨k, hk, hqk⟩ := Set.mem_iUnion₂.mp h; exact Nat.find_min hmem hk hqk⟩
  have hcomm_ind : ∀ (t : Set (Fin 3 → ℝ)), MeasurableSet t → T ∘L indMulOp (E := K₁) μ t = indMulOp (E := K₂) μ t ∘L T := fun t ht => by
    let s : Set Momentum := (fun p : Momentum => fun i : Fin 3 => p i.succ) ⁻¹' t
    have hpre : lightConeVec ⁻¹' s = t := Set.ext fun q => by simp [s, lightConeVec_succ_coord]
    simpa only [inducedMasslessPVM, chartPVM, hpre] using hT.2 s ((continuous_pi fun i : Fin 3 => continuous_apply i.succ).measurable ht)
  obtain ⟨M, hM_sm, hT_M⟩ := intertwiner_eq_pointwise_of_comm_indMul hD'm hD'd (fun n => lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lorentzNullMeasure_nullShell_lt_top n)) hD'u T hcomm_ind
  have hcov (A : SL2C) : ∀ᵐ q ∂μ,
      M q ∘L (inducedMasslessFiber σ₁ (poincareRot A) q).toContinuousLinearMap =
      (inducedMasslessFiber σ₂ (poincareRot A) q).toContinuousLinearMap ∘L M (boostSpatialNull A⁻¹ q) := by
    let e := Module.finBasis ℂ K₁
    have hbase (i : Fin (Module.finrank ℂ K₁)) (n : ℕ) : ∀ᵐ q ∂μ, q ∈ D' n →
        M q (inducedMasslessFiber σ₁ (poincareRot A) q (e i)) = inducedMasslessFiber σ₂ (poincareRot A) q (M (boostSpatialNull A⁻¹ q) (e i)) := by
      let B := boostSpatialNull A⁻¹ '' D' n
      have hB_eq : B = boostSpatialNull A ⁻¹' D' n := Set.ext fun q =>
        ⟨by rintro ⟨r, hr, rfl⟩; change boostSpatialNull A (boostSpatialNull A⁻¹ r) ∈ D' n; rw [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; exact hr,
         fun hq => ⟨boostSpatialNull A q, hq, by rw [← Function.comp_apply (f := boostSpatialNull A⁻¹), ← boostSpatialNull_mul, inv_mul_cancel, boostSpatialNull_one]; rfl⟩⟩
      have hBm : MeasurableSet B := hB_eq ▸ (continuous_boostSpatialNull A).measurable (hD'm n)
      have hBfin : μ B < ∞ := by
        rw [hB_eq, ← Measure.map_apply (continuous_boostSpatialNull A).measurable (hD'm n), lorentzNullMeasure_map_boostSpatialNull A]
        exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) (lorentzNullMeasure_nullShell_lt_top n)
      let ψ := indicatorConstLp 2 hBm hBfin.ne (e i)
      have hEq := congr_arg (fun L : Lp K₁ 2 μ →L[ℂ] Lp K₂ 2 μ => L ψ) (hT.1 (poincareRot A))
      filter_upwards [hT_M (inducedMasslessOp σ₁ hrot₁ htrans₁ (poincareRot A) ψ), inducedMasslessOp_coeFn σ₁ hrot₁ htrans₁ (poincareRot A) ψ,
        inducedMasslessOp_coeFn σ₂ hrot₂ htrans₂ (poincareRot A) (T ψ),
        (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (hT_M ψ),
        (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := e i))] with q h1 h2 h3 h4 h5 hqD
      simp only [Function.comp_apply] at h4 h5
      have hEq_q := congr_arg (fun χ : Lp K₂ 2 μ => χ q) hEq
      change (T (inducedMasslessOp σ₁ hrot₁ htrans₁ (poincareRot A) ψ)) q = (inducedMasslessOp σ₂ hrot₂ htrans₂ (poincareRot A) (T ψ)) q at hEq_q
      rw [h1, h2, h3] at hEq_q
      change M q (inducedMasslessFiber σ₁ (poincareRot A) q (ψ (boostSpatialNull A⁻¹ q))) = inducedMasslessFiber σ₂ (poincareRot A) q ((T ψ) (boostSpatialNull A⁻¹ q)) at hEq_q
      have hqB : boostSpatialNull A⁻¹ q ∈ B := ⟨q, hqD, rfl⟩
      rw [h4, h5, Set.indicator_of_mem hqB] at hEq_q; exact hEq_q
    filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => hbase i n, hD'u] with q hall ⟨n, hqn⟩
    exact ContinuousLinearMap.ext fun v => by
      rw [← e.sum_repr v, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ContinuousLinearMap.comp_apply, map_smul]; exact congr_arg ((e.repr v i) • ·) (hall i n hqn)
  have hMb_inv (x : Fin 3 → ℝ) : ∀ᵐ y ∂volume, M (nullBChart (bMul x y)) = M (nullBChart y) := by
    let S : Set (Fin 3 → ℝ) := {q | M q ≠ M (boostSpatialNull (bMat (-x))⁻¹ q)}
    have hSm : MeasurableSet S := by
      have hsm : StronglyMeasurable fun q : Fin 3 → ℝ => ‖M q - M (boostSpatialNull (bMat (-x))⁻¹ q)‖ :=
        (hM_sm.sub (hM_sm.comp_measurable (continuous_boostSpatialNull (bMat (-x))⁻¹).measurable)).norm
      rw [show S = (fun q => ‖M q - M (boostSpatialNull (bMat (-x))⁻¹ q)‖) ⁻¹' {(0 : ℝ)}ᶜ from Set.ext fun q => by simp [S, sub_eq_zero]]
      exact (measurableSet_singleton (0 : ℝ)).compl.preimage hsm.measurable
    have hS0 : μ S = 0 := ae_iff.mp (((hcov (bMat (-x))).and ae_mem_nullOpen).mono fun q ⟨h1, h2⟩ => by
      rw [inducedMasslessFiber_bMat σ₁ (-x) q h2, inducedMasslessFiber_bMat σ₂ (-x) q h2] at h1; simpa using h1)
    exact (ae_iff.mpr ((nullBChart_null_iff hSm).mp hS0)).mono fun y hy => by
      have hnb : boostSpatialNull (bMat (-x))⁻¹ (nullBChart y) = nullBChart (bMul x y) := by rw [bMat_inv, neg_neg, boostSpatialNull_bMat_nullBChart]
      rw [hnb] at hy; exact hy.symm
  obtain ⟨T₀, hT₀_ae_vol⟩ := ae_const_of_bMul_invariant (hM_sm.comp_measurable continuous_nullBChart.measurable) hMb_inv
  let N : Set (Fin 3 → ℝ) := {q | M q ≠ T₀}
  have hNm : MeasurableSet N := by
    have hsm : StronglyMeasurable fun q : Fin 3 → ℝ => ‖M q - T₀‖ := (hM_sm.sub stronglyMeasurable_const).norm
    rw [show N = (fun q => ‖M q - T₀‖) ⁻¹' {(0 : ℝ)}ᶜ from Set.ext fun q => by simp [N, sub_eq_zero]]
    exact (measurableSet_singleton (0 : ℝ)).compl.preimage hsm.measurable
  have hM_null : lorentzNullMeasure N = 0 := (nullBChart_null_iff hNm).mpr (by simpa [N, ae_iff] using hT₀_ae_vol)
  have hT_eq : T = induceMasslessIntertwiner T₀ := ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [hT_M ψ, constMulCLM_coeFn μ T₀ ψ, ae_iff.mpr hM_null] with q h1 h2 h3
    change (T ψ) q = (constMulCLM μ T₀ ψ) q; rw [h1, h2, h3])
  exact ⟨T₀, ⟨massless_intertwinesRep_of_ae_cov hrot₁ htrans₁ hrot₂ htrans₂ hNm hM_null hcov, hT_eq⟩,
    fun S₀ ⟨_, hS⟩ => constMulCLM_injective (measurableSet_nullShell 1)
      lorentzNullMeasure_nullShell1_pos (lorentzNullMeasure_nullShell_lt_top 1) (hS.symm.trans hT_eq)⟩

/-- Exact irreducibility equivalence for induced massless systems of imprimitivity. -/
theorem inducedMassless_irreducible_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) :
    IsSystemIrreducible (inducedMasslessPVM σ hrot htrans) ↔ IsUnitaryIrreducible σ :=
  let hclass := massless_mackey_intertwiner_classification σ hrot htrans σ hrot htrans
  irreducible_iff_of_intertwiner_class (measurableSet_nullShell 1) lorentzNullMeasure_nullShell1_pos
    (lorentzNullMeasure_nullShell_lt_top 1) (inducedMasslessPVM σ hrot htrans) fun T =>
    ⟨fun h => let ⟨T₀, hT₀, _⟩ := hclass.2 T h; ⟨T₀, hT₀⟩, fun ⟨T₀, h1, h2⟩ => h2 ▸ hclass.1 T₀ h1⟩

/-- Exact unitary equivalence criterion for induced massless systems of imprimitivity. -/
theorem inducedMassless_equiv_iff
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [FiniteDimensional ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
    (σ₁ : ISO2 →* (K₁ →ₗᵢ[ℂ] K₁)) (hrot₁ : ∀ v : K₁, Continuous fun u : Circle => σ₁ (iso2Rot u) v)
    (htrans₁ : ∀ v : K₁, Continuous fun w : ℂ => σ₁ (iso2Trans w) v)
    (σ₂ : ISO2 →* (K₂ →ₗᵢ[ℂ] K₂)) (hrot₂ : ∀ v : K₂, Continuous fun u : Circle => σ₂ (iso2Rot u) v)
    (htrans₂ : ∀ v : K₂, Continuous fun w : ℂ => σ₂ (iso2Trans w) v) :
    (∃ W : Lp K₁ 2 lorentzNullMeasure ≃ₗᵢ[ℂ] Lp K₂ 2 lorentzNullMeasure,
      IsSystemEquiv (inducedMasslessPVM σ₁ hrot₁ htrans₁) (inducedMasslessPVM σ₂ hrot₂ htrans₂) W) ↔
    (∃ W₀ : K₁ ≃ₗᵢ[ℂ] K₂, IsUnitaryEquiv σ₁ σ₂ W₀) :=
  let hclass := massless_mackey_intertwiner_classification σ₁ hrot₁ htrans₁ σ₂ hrot₂ htrans₂
  equiv_iff_of_intertwiner_class (measurableSet_nullShell 1) lorentzNullMeasure_nullShell1_pos
    (lorentzNullMeasure_nullShell_lt_top 1) (inducedMasslessPVM σ₁ hrot₁ htrans₁) (inducedMasslessPVM σ₂ hrot₂ htrans₂) fun T =>
    ⟨fun h => let ⟨T₀, hT₀, _⟩ := hclass.2 T h; ⟨T₀, hT₀⟩, fun ⟨T₀, h1, h2⟩ => h2 ▸ hclass.1 T₀ h1⟩

/-! ### Section 2: Concrete Massive & Massless Bridges and Finite-Fiber Exhaustiveness -/

private lemma continuous_matEndo_coeff' (P : MvPolynomial (Fin 2) ℂ) :
    ∀ d : Fin 2 →₀ ℕ, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ =>
      MvPolynomial.coeff d (MvPolynomial.aeval ![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1,
        MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1] P) := by
  refine MvPolynomial.induction_on (motive := fun P => ∀ d : Fin 2 →₀ ℕ, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ =>
      MvPolynomial.coeff d (MvPolynomial.aeval ![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1,
        MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1] P)) P ?_ ?_ ?_
  · intro _ _; simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact continuous_const
  · intro _ _ ihp ihq d; simp only [map_add, MvPolynomial.coeff_add]; exact (ihp d).add (ihq d)
  · intro _ i ihp d
    have hent (r c : Fin 2) : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M r c := (continuous_apply c).comp (continuous_apply r)
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]; refine continuous_finsetSum _ fun x _ => (ihp x.1).mul ?_
    fin_cases i
    · change Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => MvPolynomial.coeff x.2 (MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1)
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]; exact ((hent 0 0).mul continuous_const).add ((hent 1 0).mul continuous_const)
    · change Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => MvPolynomial.coeff x.2 (MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1)
      simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]; exact ((hent 0 1).mul continuous_const).add ((hent 1 1).mul continuous_const)

/-- Strong continuity of `su2SpinHilbRep n : SU2 →* (SpinHilb n →ₗᵢ[ℂ] SpinHilb n)`. -/
theorem continuous_su2SpinHilbRep (n : ℕ) (v : SpinHilb n) : Continuous fun R : SU2 => su2SpinHilbRep n R v :=
  ((spinEquiv n).toLinearMap.continuous_of_finiteDimensional).comp
    ((continuous_pi fun _ => continuous_matEndo_coeff' (spinPoly n ((spinEquiv n).symm v)) _).comp
      (continuous_subtype_val.comp continuous_subtype_val))

/-- **Concrete Massive Bridge:** Instantiating the general induced massive system with `su2SpinHilbRep n`
recovers `(wignerMassiveL2Rep hm n, wignerMassiveL2PVM hm n)` via the identity unitary equivalence. -/
theorem inducedMassive_spinRep_equiv_wignerMassiveL2 {m : ℝ} (hm : 0 < m) (n : ℕ) :
    inducedMassiveRep hm (su2SpinHilbRep n) (continuous_su2SpinHilbRep n) = wignerMassiveL2Rep hm n ∧
    IsSystemEquiv (inducedMassivePVM hm (su2SpinHilbRep n) (continuous_su2SpinHilbRep n))
      (wignerMassiveL2PVM hm n) (LinearIsometryEquiv.refl ℂ (WignerMassiveL2 m n)) := by
  have hrep : inducedMassiveRep hm (su2SpinHilbRep n) (continuous_su2SpinHilbRep n) = wignerMassiveL2Rep hm n :=
    MonoidHom.ext fun g => LinearIsometry.ext fun ψ => Lp.ext (by
      filter_upwards [inducedMassiveOp_coeFn hm (su2SpinHilbRep n) (continuous_su2SpinHilbRep n) g ψ,
        wignerMassiveL2Op_coeFn hm n g ψ] with q h1 h2; exact h1.trans h2.symm)
  refine ⟨hrep, fun g => ContinuousLinearMap.ext fun ψ => ?_, fun s _ => ?_⟩
  · change inducedMassiveRep hm (su2SpinHilbRep n) (continuous_su2SpinHilbRep n) g ψ = wignerMassiveL2Rep hm n g ψ; rw [hrep]
  · change (inducedMassivePVM hm (su2SpinHilbRep n) (continuous_su2SpinHilbRep n)).E s = (wignerMassiveL2PVM hm n).E s; rfl

/-- The 1D unitary `ISO(2)` helicity character `g ↦ (g.angle ^ k : ℂ) • id` on `ℂ`. -/
def iso2CharRep (k : ℤ) : ISO2 →* (ℂ →ₗᵢ[ℂ] ℂ) where
  toFun g :=
    { toLinearMap := LinearMap.mulLeft ℂ ((g.angle ^ k : Circle) : ℂ)
      norm_map' := fun z => by change ‖((g.angle ^ k : Circle) : ℂ) * z‖ = ‖z‖; rw [norm_mul, Circle.norm_coe, one_mul] }
  map_one' := LinearIsometry.ext fun z => by change (((1 : ISO2).angle ^ k : Circle) : ℂ) * z = z; simp [show (1 : ISO2).angle = 1 from rfl]
  map_mul' g₁ g₂ := LinearIsometry.ext fun z => by
    change (((g₁ * g₂).angle ^ k : Circle) : ℂ) * z = ((g₁.angle ^ k : Circle) : ℂ) * (((g₂.angle ^ k : Circle) : ℂ) * z)
    rw [show (g₁ * g₂).angle = g₁.angle * g₂.angle from rfl, mul_zpow, Circle.coe_mul, mul_assoc]
lemma continuous_iso2CharRep_rot (k : ℤ) (v : ℂ) : Continuous fun u : Circle => iso2CharRep k (iso2Rot u) v := by
  have hcoe : Continuous fun u : Circle => (u : ℂ) := continuous_subtype_val
  have hpow : Continuous fun u : Circle => ((u ^ k : Circle) : ℂ) := by
    simp_rw [Circle.coe_zpow]; cases k with
    | ofNat n => exact hcoe.pow n
    | negSucc n =>
      have h : Continuous fun u : Circle => ((u : ℂ) ^ (n + 1))⁻¹ := (hcoe.pow (n + 1)).inv₀ fun u => pow_ne_zero _ (Circle.coe_ne_zero u)
      simpa only [zpow_negSucc] using h
  exact hpow.mul continuous_const
lemma continuous_iso2CharRep_trans (k : ℤ) (v : ℂ) : Continuous fun w : ℂ => iso2CharRep k (iso2Trans w) v := by
  have heq : (fun w : ℂ => iso2CharRep k (iso2Trans w) v) = fun _ => v := funext fun w => by
    change (((iso2Trans w).angle ^ k : Circle) : ℂ) * v = v; simp [iso2Trans]
  rw [heq]; exact continuous_const

/-- Instantiating `inducedMasslessRep` with `iso2CharRep k` recovers `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)`. -/
theorem inducedMassless_charRep_equiv_wignerMasslessL2 (k : ℤ) :
    inducedMasslessRep (iso2CharRep k) (continuous_iso2CharRep_rot k) (continuous_iso2CharRep_trans k) = wignerMasslessL2Rep k ∧
    IsSystemEquiv (inducedMasslessPVM (iso2CharRep k) (continuous_iso2CharRep_rot k) (continuous_iso2CharRep_trans k))
      (wignerMasslessL2PVM k) (LinearIsometryEquiv.refl ℂ WignerMasslessL2) := by
  have hrep : inducedMasslessRep (iso2CharRep k) (continuous_iso2CharRep_rot k) (continuous_iso2CharRep_trans k) = wignerMasslessL2Rep k :=
    MonoidHom.ext fun g => LinearIsometry.ext fun ψ => Lp.ext (by
      have hae0 : ∀ᵐ q : Fin 3 → ℝ ∂lorentzNullMeasure, q ≠ 0 := ae_iff.mpr (by simp)
      filter_upwards [inducedMasslessOp_coeFn (iso2CharRep k) (continuous_iso2CharRep_rot k) (continuous_iso2CharRep_trans k) g ψ,
        wignerMasslessL2Op_coeFn k g ψ, hae0] with q h1 h2 hq0
      change (inducedMasslessOp (iso2CharRep k) (continuous_iso2CharRep_rot k) (continuous_iso2CharRep_trans k) g ψ) q = (wignerMasslessL2Op k g ψ) q
      rw [h1, h2]; simp only [inducedMasslessFiber, wignerMasslessMultiplier, hq0, ↓reduceDIte]
      change Complex.exp _ * ((((masslessWignerISO2 _ _).angle ^ k : Circle) : ℂ) * ψ _) = _
      rw [← mul_assoc]; rfl)
  exact ⟨hrep, ⟨fun g => ContinuousLinearMap.ext fun ψ => by change _ = (wignerMasslessL2Rep k g) ψ; rw [← hrep]; rfl,
    fun s _ => ContinuousLinearMap.ext fun ψ => rfl⟩⟩

/-- Every irreducible finite-dimensional strongly continuous unitary `ISO(2)` representation is
unitarily equivalent to `iso2CharRep k` for a unique `k : ℤ`. -/
theorem iso2_finite_dim_irred_equiv_char {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v) (hirr : IsUnitaryIrreducible σ) :
    ∃! k : ℤ, ∃ W₀ : K ≃ₗᵢ[ℂ] ℂ, IsUnitaryEquiv σ (iso2CharRep k) W₀ := by
  have : Nontrivial K := hirr.1
  have hfac := iso2_unitary_factors_through_circle σ htrans
  have hscalar (u : Circle) : ∃ c : ℂ, ∀ v : K, σ (iso2Rot u) v = c • v := by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (σ (iso2Rot u)).toLinearMap
    let S := Module.End.eigenspace (σ (iso2Rot u)).toLinearMap c
    have hS_inv : ∀ g : ISO2, ∀ v ∈ S, σ g v ∈ S := fun g v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hcomm : σ (iso2Rot u) (σ g v) = σ g (σ (iso2Rot u) v) := by
        rw [hfac g]; change (σ (iso2Rot u) * σ (iso2Rot g.angle)) v = (σ (iso2Rot g.angle) * σ (iso2Rot u)) v
        rw [← map_mul, ← map_mul, ← iso2Rot_mul, ← iso2Rot_mul, mul_comm]
      change σ (iso2Rot u) (σ g v) = c • σ g v; rw [hcomm, show σ (iso2Rot u) v = c • v from hv, map_smul]
    rcases hirr.2 S (Submodule.closed_of_finiteDimensional S) hS_inv with hbot | htop
    · exact absurd hbot hc
    · exact ⟨c, fun v => Module.End.mem_eigenspace_iff.mp (show v ∈ S by rw [htop]; trivial)⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : K)
  let v₀ : K := ((‖x‖⁻¹ : ℝ) : ℂ) • x
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hv₀_ne : v₀ ≠ 0 := fun h => by rw [h, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hv₀_inner : ⟪v₀, v₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₀_norm]; norm_num
  have hφ_eq (u : Circle) (v : K) : σ (iso2Rot u) v = ⟪v₀, σ (iso2Rot u) v₀⟫_ℂ • v := by
    obtain ⟨c, hc⟩ := hscalar u
    have hc_eq : ⟪v₀, σ (iso2Rot u) v₀⟫_ℂ = c := by rw [hc v₀, inner_smul_right, hv₀_inner, mul_one]
    rw [hc_eq]; exact hc v
  have hφ_norm (u : Circle) : ‖⟪v₀, σ (iso2Rot u) v₀⟫_ℂ‖ = 1 := by
    have h1 := (σ (iso2Rot u)).norm_map v₀; rw [hφ_eq u v₀, norm_smul, hv₀_norm, mul_one] at h1; exact h1
  let φ : Circle →* Circle :=
    { toFun := fun u => ⟨⟪v₀, σ (iso2Rot u) v₀⟫_ℂ, mem_sphere_zero_iff_norm.mpr (hφ_norm u)⟩
      map_one' := Subtype.ext (by
        have h1 : σ (iso2Rot 1) v₀ = v₀ := by change σ 1 v₀ = v₀; simp
        change ⟪v₀, σ (iso2Rot 1) v₀⟫_ℂ = 1; rw [h1, hv₀_inner])
      map_mul' := fun u₁ u₂ => Subtype.ext (by
        change ⟪v₀, σ (iso2Rot (u₁ * u₂)) v₀⟫_ℂ = ⟪v₀, σ (iso2Rot u₁) v₀⟫_ℂ * ⟪v₀, σ (iso2Rot u₂) v₀⟫_ℂ
        rw [iso2Rot_mul, map_mul]; change ⟪v₀, σ (iso2Rot u₁) (σ (iso2Rot u₂) v₀)⟫_ℂ = _
        conv_lhs => rw [hφ_eq u₂ v₀, map_smul, inner_smul_right, mul_comm]) }
  have hφ_cont : Continuous φ := Continuous.subtype_mk (Continuous.inner continuous_const (hrot v₀)) _
  obtain ⟨k, hk, hk_uniq⟩ := circle_continuous_char_classification φ hφ_cont
  let L := Submodule.span ℂ ({v₀} : Set K)
  have hL_top : L = ⊤ := by
    have hL_inv : ∀ g : ISO2, ∀ v ∈ L, σ g v ∈ L := fun g v hv => by
      obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [hfac g, hφ_eq g.angle, smul_smul]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    rcases hirr.2 L (Submodule.closed_of_finiteDimensional L) hL_inv with hbot | htop
    · exact absurd ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton v₀))) hv₀_ne
    · exact htop
  have hv_decomp (v : K) : ⟪v₀, v⟫_ℂ • v₀ = v := by
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp (by rw [hL_top]; trivial : v ∈ L)
    rw [inner_smul_right, hv₀_inner, mul_one]
  let W₀ : K ≃ₗᵢ[ℂ] ℂ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (innerSL ℂ v₀).toLinearMap (LinearMap.toSpanSingleton ℂ K v₀)
        (LinearMap.ext fun z => by simp [inner_smul_right, hv₀_norm])
        (LinearMap.ext fun v => hv_decomp v)
      norm_map' := fun v => by
        change ‖⟪v₀, v⟫_ℂ‖ = ‖v‖; conv_rhs => rw [← hv_decomp v, norm_smul, hv₀_norm, mul_one] }
  refine ⟨k, ⟨W₀, fun g => ContinuousLinearMap.ext fun v => ?_⟩, fun k' ⟨W', hW'⟩ => hk_uniq k' fun u => Subtype.ext ?_⟩
  · change ⟪v₀, σ g v⟫_ℂ = ((g.angle ^ k : Circle) : ℂ) * ⟪v₀, v⟫_ℂ
    rw [hfac g, hφ_eq g.angle, inner_smul_right]; congr 1
    exact congr_arg Subtype.val (hk g.angle)
  · have hEq := congr_arg (fun L : K →L[ℂ] ℂ => L v₀) (hW' (iso2Rot u))
    change W' (σ (iso2Rot u) v₀) = iso2CharRep k' (iso2Rot u) (W' v₀) at hEq
    rw [hφ_eq u v₀, map_smul] at hEq
    have hne : W' v₀ ≠ 0 := fun h0 => hv₀_ne (W'.injective (by simpa using h0))
    change ⟪v₀, σ (iso2Rot u) v₀⟫_ℂ = ((u ^ k' : Circle) : ℂ)
    exact mul_right_cancel₀ hne (by simpa [iso2CharRep, iso2Rot, smul_eq_mul] using hEq)

/-- **Induced Massless Finite-Fiber Helicity Classification:** Every irreducible induced massless
system on a finite-dimensional strongly continuous unitary `ISO(2)` fiber is unitarily equivalent
to `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)` for a unique `k : ℤ`. -/
theorem induced_massless_finite_fiber_classification {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K] (σ : ISO2 →* (K →ₗᵢ[ℂ] K))
    (hrot : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
    (htrans : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v)
    (hirr : IsSystemIrreducible (inducedMasslessPVM σ hrot htrans)) :
    ∃! k : ℤ, ∃ W : Lp K 2 lorentzNullMeasure ≃ₗᵢ[ℂ] WignerMasslessL2,
      IsSystemEquiv (inducedMasslessPVM σ hrot htrans) (wignerMasslessL2PVM k) W := by
  have hirr_σ : IsUnitaryIrreducible σ := (inducedMassless_irreducible_iff σ hrot htrans).mp hirr
  obtain ⟨k, ⟨W₀, hW₀⟩, hk_uniq⟩ := iso2_finite_dim_irred_equiv_char σ hrot htrans hirr_σ
  have hbridge (j : ℤ) (W : Lp K 2 lorentzNullMeasure ≃ₗᵢ[ℂ] WignerMasslessL2) :
      IsSystemEquiv (inducedMasslessPVM σ hrot htrans) (wignerMasslessL2PVM j) W ↔
      IsSystemEquiv (inducedMasslessPVM σ hrot htrans)
        (inducedMasslessPVM (iso2CharRep j) (continuous_iso2CharRep_rot j) (continuous_iso2CharRep_trans j)) W := by
    have ⟨hrep, _⟩ := inducedMassless_charRep_equiv_wignerMasslessL2 j
    constructor <;> intro h
    · exact ⟨fun g => ContinuousLinearMap.ext fun ψ => by have h1 := congr_arg (fun L => L ψ) (h.1 g); simpa [hrep] using h1,
        fun s hs => h.2 s hs⟩
    · exact ⟨fun g => ContinuousLinearMap.ext fun ψ => by have h1 := congr_arg (fun L => L ψ) (h.1 g); simpa [hrep] using h1,
        fun s hs => h.2 s hs⟩
  obtain ⟨W, hW⟩ := (inducedMassless_equiv_iff σ hrot htrans (iso2CharRep k) (continuous_iso2CharRep_rot k) (continuous_iso2CharRep_trans k)).mpr ⟨W₀, hW₀⟩
  refine ⟨k, ⟨W, (hbridge k W).mpr hW⟩, fun k' ⟨W', hW'⟩ => hk_uniq k' ?_⟩
  exact (inducedMassless_equiv_iff σ hrot htrans (iso2CharRep k') (continuous_iso2CharRep_rot k') (continuous_iso2CharRep_trans k')).mp ⟨W', (hbridge k' W').mp hW'⟩

/-! ### Section 3: Master Theorem & Sanity Checks -/

/-- **Master Theorem for Massive & Massless Induced-System Commutants:** Bundles intertwiner
classification, unitary-equivalence iff, concrete `wignerMassiveL2Rep` / `wignerMasslessL2Rep`
recovery, and finite-fiber induced massless helicity classification. -/
theorem wigner_induced_system_commutant_master {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ) :
    (∀ {K₁ K₂ : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [FiniteDimensional ℂ K₁]
      [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
      (σ₁ : SU2 →* (K₁ →ₗᵢ[ℂ] K₁)) (hσ₁ : ∀ v : K₁, Continuous fun R : SU2 => σ₁ R v)
      (σ₂ : SU2 →* (K₂ →ₗᵢ[ℂ] K₂)) (hσ₂ : ∀ v : K₂, Continuous fun R : SU2 => σ₂ R v),
      (∀ T, IntertwinesSystem (inducedMassivePVM hm σ₁ hσ₁) (inducedMassivePVM hm σ₂ hσ₂) T →
        ∃! T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ ∧ T = induceMassiveIntertwiner m T₀) ∧
      ((∃ W, IsSystemEquiv (inducedMassivePVM hm σ₁ hσ₁) (inducedMassivePVM hm σ₂ hσ₂) W) ↔
        (∃ W₀ : K₁ ≃ₗᵢ[ℂ] K₂, IsUnitaryEquiv σ₁ σ₂ W₀))) ∧
    (inducedMassiveRep hm (su2SpinHilbRep n) (continuous_su2SpinHilbRep n) = wignerMassiveL2Rep hm n ∧
      IsSystemEquiv (inducedMassivePVM hm (su2SpinHilbRep n) (continuous_su2SpinHilbRep n)) (wignerMassiveL2PVM hm n)
        (LinearIsometryEquiv.refl ℂ (WignerMassiveL2 m n))) ∧
    (∀ {K₁ K₂ : Type} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [FiniteDimensional ℂ K₁]
      [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
      (σ₁ : ISO2 →* (K₁ →ₗᵢ[ℂ] K₁)) (hr₁ : ∀ v : K₁, Continuous fun u : Circle => σ₁ (iso2Rot u) v)
      (ht₁ : ∀ v : K₁, Continuous fun w : ℂ => σ₁ (iso2Trans w) v)
      (σ₂ : ISO2 →* (K₂ →ₗᵢ[ℂ] K₂)) (hr₂ : ∀ v : K₂, Continuous fun u : Circle => σ₂ (iso2Rot u) v)
      (ht₂ : ∀ v : K₂, Continuous fun w : ℂ => σ₂ (iso2Trans w) v),
      (∀ T, IntertwinesSystem (inducedMasslessPVM σ₁ hr₁ ht₁) (inducedMasslessPVM σ₂ hr₂ ht₂) T →
        ∃! T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ ∧ T = induceMasslessIntertwiner T₀) ∧
      ((∃ W, IsSystemEquiv (inducedMasslessPVM σ₁ hr₁ ht₁) (inducedMasslessPVM σ₂ hr₂ ht₂) W) ↔
        (∃ W₀ : K₁ ≃ₗᵢ[ℂ] K₂, IsUnitaryEquiv σ₁ σ₂ W₀))) ∧
    (inducedMasslessRep (iso2CharRep k) (continuous_iso2CharRep_rot k) (continuous_iso2CharRep_trans k) = wignerMasslessL2Rep k ∧
      IsSystemEquiv (inducedMasslessPVM (iso2CharRep k) (continuous_iso2CharRep_rot k) (continuous_iso2CharRep_trans k))
        (wignerMasslessL2PVM k) (LinearIsometryEquiv.refl ℂ WignerMasslessL2)) ∧
    (∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
      (σ : ISO2 →* (K →ₗᵢ[ℂ] K)) (hr : ∀ v : K, Continuous fun u : Circle => σ (iso2Rot u) v)
      (ht : ∀ v : K, Continuous fun w : ℂ => σ (iso2Trans w) v),
      IsSystemIrreducible (inducedMasslessPVM σ hr ht) →
        ∃! j : ℤ, ∃ W : Lp K 2 lorentzNullMeasure ≃ₗᵢ[ℂ] WignerMasslessL2,
          IsSystemEquiv (inducedMasslessPVM σ hr ht) (wignerMasslessL2PVM j) W) :=
  ⟨fun σ₁ hσ₁ σ₂ hσ₂ => ⟨(massive_mackey_intertwiner_classification hm σ₁ hσ₁ σ₂ hσ₂).2.2, inducedMassive_equiv_iff hm σ₁ hσ₁ σ₂ hσ₂⟩,
   inducedMassive_spinRep_equiv_wignerMassiveL2 hm n,
   fun σ₁ hr₁ ht₁ σ₂ hr₂ ht₂ => ⟨(massless_mackey_intertwiner_classification σ₁ hr₁ ht₁ σ₂ hr₂ ht₂).2, inducedMassless_equiv_iff σ₁ hr₁ ht₁ σ₂ hr₂ ht₂⟩,
   inducedMassless_charRep_equiv_wignerMasslessL2 k,
   fun σ hr ht hirr => induced_massless_finite_fiber_classification σ hr ht hirr⟩

/-- Sanity check: spin-0 massive scalar (`m = 1, n = 0`) and helicity-`1/2` massless Weyl fermion (`k = 1`). -/
example :
    (inducedMassivePVM (m := 1) one_pos (su2SpinHilbRep 0) (continuous_su2SpinHilbRep 0)).E (momentumOrbit (massiveRep 1)) = 1 ∧
    inducedMassiveRep (m := 1) one_pos (su2SpinHilbRep 0) (continuous_su2SpinHilbRep 0) = wignerMassiveL2Rep one_pos 0 ∧
    (inducedMasslessPVM (iso2CharRep 1) (continuous_iso2CharRep_rot 1) (continuous_iso2CharRep_trans 1)).E (momentumOrbit masslessRep) = 1 ∧
    inducedMasslessRep (iso2CharRep 1) (continuous_iso2CharRep_rot 1) (continuous_iso2CharRep_trans 1) = wignerMasslessL2Rep 1 :=
  ⟨inducedMassivePVM_orbit one_pos (su2SpinHilbRep 0) (continuous_su2SpinHilbRep 0),
   (inducedMassive_spinRep_equiv_wignerMassiveL2 one_pos 0).1,
   inducedMasslessPVM_orbit (iso2CharRep 1) (continuous_iso2CharRep_rot 1) (continuous_iso2CharRep_trans 1),
   (inducedMassless_charRep_equiv_wignerMasslessL2 1).1⟩

end
end EverythingIsALie.Spacetime.Wigner