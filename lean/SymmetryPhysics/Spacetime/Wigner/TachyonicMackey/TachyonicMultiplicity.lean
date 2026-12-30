/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicR3Chart

/-!
# Lorentz-Invariance of Tachyonic Spectral Multiplicity & Constant-Rank `ℓ²`-Embedding

Proves that the measurable multiplicity function `multFn S` of the variable-rank embedding on
`(Fin 3 → ℝ, tachyonR3Measure μ)` is `SL(2, ℂ)`-invariant almost everywhere via Bessel's
inequality, and deduces a single nonzero constant multiplicity `d : ℕ∞` by `sl2_ergodic_tachyonic`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

/-- **Constant-Multiplicity `ℓ²`-Embedding on the Tachyonic Hyperboloid (`T_μ`):** Any nontrivial
separable strongly continuous covariant system concentrated on `momentumOrbit (tachyonicRep μ)`
embeds isometrically into `Lp L2Seq 2 (tachyonR3Measure μ)` with constant nonzero multiplicity
`d : ℕ∞`. -/
theorem exists_tachyon_const_mult_embedding
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {μ : ℝ} (hμ : 0 < μ) (horb : P.E (momentumOrbit (tachyonicRep μ)) = 1) :
    ∃ (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) (d : ℕ∞) (_ : d ≠ 0)
      (W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 (tachyonR3Measure μ)) (W₀_inv : Lp L2Seq 2 (tachyonR3Measure μ) →L[ℂ] H),
      (∀ᵐ r ∂(tachyonR3Measure μ), multFn S r = (d : ℝ≥0∞)) ∧
      (∀ φ, W₀ (W₀_inv φ) = projSupportOp S hSm φ) ∧ (∀ ψ, W₀_inv (W₀ ψ) = ψ) ∧
      (∀ s, MeasurableSet s → W₀.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := L2Seq) (tachyonR3Measure μ) (tachyonChartR3 μ ⁻¹' s) ∘L W₀.toContinuousLinearMap) := by
  classical
  let νR := tachyonR3Measure μ; let ch := tachyonChartR3 μ; have hch := measurable_tachyonChartR3 μ
  let boost := boostTachyonR3 μ; have hboost_mp := measurePreserving_boostTachyonR3 μ
  let D := tachyonShellPartR3 μ; have hDm := measurableSet_tachyonShellPartR3 μ
  have hDd := pairwise_disjoint_tachyonShellPartR3 μ; have hDfin := tachyonR3Measure_shellPart_lt_top μ
  have hDae := ae_exists_mem_tachyonShellPartR3 μ
  obtain ⟨S, hSm, W₀, W₀_inv, hWW, hW_inv, hW_P⟩ := exists_tachyon_variable_rank_embedding P hU_cont hμ horb
  let e : ℕ → L2Seq := fun n => lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)
  have he_inner (i j : ℕ) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := by
    rw [lp.inner_single_left, lp.single_apply]; by_cases h : i = j <;> simp [h]
  have hle : ∀ A : SL2C, ∀ᵐ r ∂νR, multFn S (boost A⁻¹ r) ≤ multFn S r := fun A => by
    let C_A : Lp L2Seq 2 νR →ₗᵢ[ℂ] Lp L2Seq 2 νR := Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A)
    let M_A : Lp L2Seq 2 νR →L[ℂ] Lp L2Seq 2 νR :=
      W₀.toContinuousLinearMap ∘L (U (poincareRot A)).toContinuousLinearMap ∘L W₀_inv ∘L C_A.toContinuousLinearMap
    have hM_comm (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) :
        M_A ∘L indMulOp (E := L2Seq) νR t = indMulOp (E := L2Seq) νR t ∘L M_A := by
      let s := tachyonUnchartR3 ⁻¹' t; have hs : MeasurableSet s := measurable_tachyonUnchartR3 ht
      have hpre_eq : indMulOp (E := L2Seq) νR (ch ⁻¹' s) = indMulOp (E := L2Seq) νR t :=
        indMulOp_congr_ae_tm (hch hs) ht ((tachyonUnchartR3_chartR3_ae μ).mono fun r hr => by
          change tachyonUnchartR3 (tachyonChartR3 μ r) ∈ t ↔ r ∈ t; rw [hr])
      have hC_comm : C_A.toContinuousLinearMap ∘L indMulOp (E := L2Seq) νR t =
          indMulOp (E := L2Seq) νR (ch ⁻¹' (sl2Act A⁻¹ '' s)) ∘L C_A.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun φ => Lp.ext (by
          filter_upwards [Lp.coeFn_compMeasurePreserving (indMulOp (E := L2Seq) νR t φ) (hboost_mp A),
            (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (indMulOp_coeFn ht φ),
            indMulOp_coeFn (hch (measurableSet_sl2Act_image A⁻¹ hs)) (C_A φ), Lp.coeFn_compMeasurePreserving φ (hboost_mp A),
            boostTachyonR3_good_ae μ A⁻¹, (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (tachyonUnchartR3_chartR3_ae μ)] with r h1 h2 h3 h4 hgood hinv
          simp only [Function.comp_apply, inv_inv] at h2 hgood hinv
          change (Lp.compMeasurePreserving (boost A) (hboost_mp A) (indMulOp (E := L2Seq) νR t φ)) r =
            (indMulOp (E := L2Seq) νR _ (C_A φ)) r
          rw [h1, Function.comp_apply, h2, h3]; have h4' : (C_A φ) r = φ (boost A r) := h4
          have hmem : boost A r ∈ t ↔ r ∈ ch ⁻¹' (sl2Act A⁻¹ '' s) := by
            rw [Set.mem_preimage, sl2Act_image_eq_preimage, inv_inv, Set.mem_preimage]
            change boostTachyonR3 μ A r ∈ t ↔ tachyonUnchartR3 (sl2Act A (tachyonChartR3 μ r)) ∈ t
            rw [← hgood.1, hinv]
          by_cases hr : r ∈ ch ⁻¹' (sl2Act A⁻¹ '' s)
          · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hmem.mpr hr), h4']
          · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (mt hmem.mp hr)])
      have hW_inv_ind (u : Set Momentum) (hu : MeasurableSet u) (φ : Lp L2Seq 2 νR) :
          W₀_inv (indMulOp (E := L2Seq) νR (ch ⁻¹' u) φ) = P.E u (W₀_inv φ) := W₀.injective (by
        have h1 := congr_arg (fun L : H →L[ℂ] Lp L2Seq 2 νR => L (W₀_inv φ)) (hW_P u hu)
        have h2 := congr_arg (fun L => L φ) (projSupportOp_comm_indMul S hSm (hch hu))
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2
        rw [hWW, h1, hWW, h2])
      have hss : sl2Act A '' (sl2Act A⁻¹ '' s) = s := by rw [← Set.image_comp]; ext p; simp [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
      refine ContinuousLinearMap.ext fun φ => ?_
      change W₀ (U (poincareRot A) (W₀_inv (C_A (indMulOp (E := L2Seq) νR t φ)))) =
        indMulOp (E := L2Seq) νR t (W₀ (U (poincareRot A) (W₀_inv (C_A φ))))
      have hC := congr_arg (fun L => L φ) hC_comm; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hC
      rw [hC, hW_inv_ind _ (measurableSet_sl2Act_image A⁻¹ hs)]
      have hPcov := congr_arg (fun L : H →L[ℂ] H => L (U (poincareRot A) (W₀_inv (C_A φ)))) (P.covariant A (measurableSet_sl2Act_image A⁻¹ hs))
      have hU_inv : U (poincareRot A⁻¹) (U (poincareRot A) (W₀_inv (C_A φ))) = W₀_inv (C_A φ) := by
        have h1 : poincareRot A⁻¹ * poincareRot A = 1 := PoincareCover.ext (inv_mul_cancel A) (by change 0 + sl2Act A⁻¹ 0 = 0; rw [sl2Act_zero, add_zero])
        simpa using congr_arg (fun L : H →ₗᵢ[ℂ] H => L (W₀_inv (C_A φ))) (by rw [← map_mul, h1, map_one] : U (poincareRot A⁻¹) * U (poincareRot A) = 1)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hU_inv, hss] at hPcov
      rw [hPcov, ← hpre_eq]; exact congr_arg (fun L : H →L[ℂ] Lp L2Seq 2 νR => L (U (poincareRot A) (W₀_inv (C_A φ)))) (hW_P s hs)
    let g_k (j k : ℕ) : (Fin 3 → ℝ) → L2Seq := (Lp.aestronglyMeasurable (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)))).mk _
    let g (j : ℕ) (r : Fin 3 → ℝ) : L2Seq := if h : ∃ k, r ∈ D k then g_k j (Nat.find h) r else 0
    have hg_eq (j k : ℕ) {r : Fin 3 → ℝ} (hr : r ∈ D k) : g j r = g_k j k r := by
      have hex : ∃ m, r ∈ D m := ⟨k, hr⟩; simp [g, hex, show Nat.find hex = k by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hr]
    have hM_ind (j k : ℕ) {E : Set (Fin 3 → ℝ)} (hEm : MeasurableSet E) (hED : E ⊆ D k) :
        M_A (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne (e j)) =ᵐ[νR] E.indicator (g j) := by
      have hEfin : νR E < ∞ := (measure_mono hED).trans_lt (hDfin k)
      have h1 : indicatorConstLp 2 hEm hEfin.ne (e j) = indMulOp (E := L2Seq) νR E (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)) := Lp.ext (by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := e j), indMulOp_coeFn hEm (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)),
          indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := e j)] with r ha hb hc
        rw [ha, hb]; by_cases hr : r ∈ E <;> [rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, hc, Set.indicator_of_mem (hED hr)]; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr]])
      have h2 := congr_arg (fun L => L (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j))) (hM_comm E hEm); simp only [ContinuousLinearMap.comp_apply] at h2; rw [h1, h2]
      filter_upwards [indMulOp_coeFn hEm (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j))), (Lp.aestronglyMeasurable (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)))).ae_eq_mk] with r ha hb
      rw [ha]; by_cases hr : r ∈ E <;> [rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, hb, hg_eq j k (hED hr)]; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr]]
    have hq_basis {E : Set (Fin 3 → ℝ)} (hEm : MeasurableSet E) (hEfin : νR E < ∞) (j : ℕ) :
        ∀ᵐ r ∂νR, projSupportOp S hSm (C_A (indicatorConstLp 2 hEm hEfin.ne (e j))) r = if boost A r ∈ E ∧ r ∈ S j then e j else 0 := by
      filter_upwards [projSupportOp_coeFn S hSm (C_A (indicatorConstLp 2 hEm hEfin.ne (e j))), Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hEm hEfin.ne (e j)) (hboost_mp A),
        (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := e j))] with r hp hc hi
      simp only [Function.comp_apply] at hi; refine lp.ext (funext fun n => ?_)
      have hc' : (C_A (indicatorConstLp 2 hEm hEfin.ne (e j))) r = (indicatorConstLp 2 hEm hEfin.ne (e j)) (boost A r) := hc; rw [hp n, hc', hi]
      by_cases hrE : boost A r ∈ E
      · have hrE' : boostTachyonR3 μ A r ∈ E := hrE
        by_cases hnj : n = j
        · subst hnj; by_cases hrS : r ∈ S n <;> simp [hrE, hrE', hrS]
        · by_cases hrS : r ∈ S n <;> by_cases hrSj : r ∈ S j <;> simp [hrE, hrE', hrS, hrSj, e, hnj]
      · have hrE' : boostTachyonR3 μ A r ∉ E := hrE; simp [hrE, hrE']
    have hinner_ae (j j' : ℕ) : ∀ᵐ r ∂νR, ⟪g j r, g j' r⟫_ℂ = if j = j' ∧ boost A⁻¹ r ∈ S j then 1 else 0 := by
      have hpiece (k : ℕ) : ∀ᵐ r ∂νR, r ∈ D k → ⟪g j r, g j' r⟫_ℂ = if j = j' ∧ boost A⁻¹ r ∈ S j then 1 else 0 := by
        let φ1 := M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)); let φ2 := M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j'))
        have hint1 : Integrable (fun r => (D k).indicator (fun r => ⟪g j r, g j' r⟫_ℂ) r) νR :=
          (L2.integrable_inner (𝕜 := ℂ) φ1 φ2).congr (by filter_upwards [hM_ind j k (hDm k) Set.Subset.rfl, hM_ind j' k (hDm k) Set.Subset.rfl] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ D k <;> simp [D, Set.indicator, hr])
        let tgt : (Fin 3 → ℝ) → ℂ := fun r => if j = j' ∧ boost A⁻¹ r ∈ S j then 1 else 0
        have htgt_m : Measurable tgt := Measurable.ite ((MeasurableSet.const (j = j')).inter ((hboost_mp A⁻¹).measurable (hSm j))) measurable_const measurable_const
        have hint2 : Integrable ((D k).indicator tgt) νR :=
          ((integrableOn_const (C := (1 : ℝ)) (hDfin k).ne).integrable_indicator (hDm k)).mono' (htgt_m.aestronglyMeasurable.indicator (hDm k))
            (ae_of_all _ fun r => by by_cases hr : r ∈ D k <;> [simp [D, Set.indicator, hr, tgt]; simp [D, Set.indicator, hr]]; split_ifs <;> norm_num)
        have hzero (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : ∫ r in t, ((D k).indicator (fun r => ⟪g j r, g j' r⟫_ℂ) r - (D k).indicator tgt r) ∂νR = 0 := by
          let E := t ∩ D k; have hEm : MeasurableSet E := ht.inter (hDm k); have hEfin : νR E < ∞ := (measure_mono Set.inter_subset_right).trans_lt (hDfin k)
          let ψ1 := indicatorConstLp 2 hEm hEfin.ne (e j); let ψ2 := indicatorConstLp 2 hEm hEfin.ne (e j')
          have hL : ∫ r in E, ⟪g j r, g j' r⟫_ℂ ∂νR = ⟪M_A ψ1, M_A ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [hM_ind j k hEm Set.inter_subset_right, hM_ind j' k hEm Set.inter_subset_right] with r h1 h2; rw [h1, h2]; by_cases hr : r ∈ E <;> simp [Set.indicator, hr]
          have hiso : ⟪M_A ψ1, M_A ψ2⟫_ℂ = ⟪projSupportOp S hSm (C_A ψ1), projSupportOp S hSm (C_A ψ2)⟫_ℂ := by
            change ⟪W₀ (U (poincareRot A) (W₀_inv (C_A ψ1))), W₀ (U (poincareRot A) (W₀_inv (C_A ψ2)))⟫_ℂ = _
            rw [W₀.inner_map_map, (U (poincareRot A)).inner_map_map, ← W₀.inner_map_map, hWW, hWW]
          have hR : ⟪projSupportOp S hSm (C_A ψ1), projSupportOp S hSm (C_A ψ2)⟫_ℂ = ∫ r in E, tgt r ∂νR := by
            rw [L2.inner_def, ← integral_indicator hEm, show ∫ r, E.indicator tgt r ∂νR = ∫ r, E.indicator tgt (boost A r) ∂νR by
              change ∫ r, E.indicator tgt r ∂(tachyonR3Measure μ) = ∫ r, E.indicator tgt (boost A r) ∂(tachyonR3Measure μ)
              conv_lhs => rw [← (hboost_mp A).map_eq]
              exact integral_map (hboost_mp A).measurable.aemeasurable (htgt_m.indicator hEm).aestronglyMeasurable]
            refine integral_congr_ae ?_; filter_upwards [hq_basis hEm hEfin j, hq_basis hEm hEfin j', boostTachyonR3_good_ae μ A⁻¹] with r hr1 hr2 hgood
            rw [inv_inv] at hgood; rw [hr1, hr2]; by_cases hrE : boost A r ∈ E
            · rw [Set.indicator_of_mem hrE]; dsimp only [tgt, boost]; simp only [hgood.2]
              have hrE' : boostTachyonR3 μ A r ∈ E := hrE
              by_cases hjj : j = j'
              · subst hjj; by_cases hrS : r ∈ S j <;> [simp only [hrE', hrS, and_self, ↓reduceIte, he_inner]; simp [hrE', hrS]]
              · by_cases h1 : r ∈ S j <;> by_cases h2 : r ∈ S j' <;> simp [hrE', h1, h2, hjj, he_inner]
            · simp [hrE]
          have hte : t.indicator (fun r => (D k).indicator (fun r => ⟪g j r, g j' r⟫_ℂ) r - (D k).indicator tgt r) = E.indicator (fun r => ⟪g j r, g j' r⟫_ℂ - tgt r) :=
            funext fun r => by by_cases h1 : r ∈ t <;> by_cases h2 : r ∈ D k <;> simp [E, Set.indicator, h1, h2]
          rw [← integral_indicator ht, hte, integral_indicator hEm, integral_sub (((integrable_indicator_iff (hDm k)).mp hint1).mono_set Set.inter_subset_right) (((integrable_indicator_iff (hDm k)).mp hint2).mono_set Set.inter_subset_right), hL, hiso, hR, sub_self]
        filter_upwards [ae_eq_zero_of_forall_setIntegral_zero_complex (hint1.sub hint2) hzero] with r hr hrk
        simpa [Set.indicator_of_mem hrk, sub_eq_zero] using hr
      filter_upwards [hDae, ae_all_iff.mpr hpiece] with r ⟨k, hrk⟩ hall; exact hall k hrk
    have hsupp_ae (j : ℕ) : ∀ᵐ r ∂νR, ∀ i : ℕ, r ∉ S i → (g j r) i = 0 := by
      have hpiece (k : ℕ) : ∀ᵐ r ∂νR, r ∈ D k → ∀ i : ℕ, r ∉ S i → (g j r) i = 0 := by
        have hQ : projSupportOp S hSm (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j))) = M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)) := by
          change projSupportOp S hSm (W₀ _) = W₀ _; rw [← hWW (W₀ _), hW_inv]
        filter_upwards [projSupportOp_coeFn S hSm (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j))), hM_ind j k (hDm k) Set.Subset.rfl] with r h1 h2 hrk i hri
        have h1' := h1 i; rw [hQ, h2, Set.indicator_of_mem hrk, if_neg hri] at h1'; exact h1'
      filter_upwards [hDae, ae_all_iff.mpr hpiece] with r ⟨k, hrk⟩ hall; exact hall k hrk
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun j' => hinner_ae j j', ae_all_iff.mpr hsupp_ae] with r horth hsupp
    have hrow (i : ℕ) : ∑' j : ℕ, (S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ r) * ENNReal.ofReal (‖(g j r) i‖ ^ 2) ≤ 1 := by
      refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
      let F := (Finset.range N).filter (fun j => boost A⁻¹ r ∈ S j)
      have hbes := bessel_finset F (fun j hj j' _ => by rw [horth j j']; simp [(Finset.mem_filter.mp hj).2]) (e i)
      rw [show ‖e i‖ ^ 2 = 1 by have h := congr_arg Complex.re (he_inner i i); simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h; exact h] at hbes
      have hsum_eq : ∑ j ∈ Finset.range N, (S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ r) * ENNReal.ofReal (‖(g j r) i‖ ^ 2) = ENNReal.ofReal (∑ j ∈ F, ‖⟪g j r, e i⟫_ℂ‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_; by_cases hj : boost A⁻¹ r ∈ S j
        · rw [Set.indicator_of_mem hj, if_pos hj, one_mul, ← inner_conj_symm, norm_conj, lp.inner_single_left]; simp
        · rw [Set.indicator_of_notMem hj, if_neg hj, zero_mul]
      rw [hsum_eq]; exact ENNReal.ofReal_le_one.mpr hbes
    have hcol (j : ℕ) : (S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ r) =
        ∑' i : ℕ, (S i).indicator (fun _ => (1 : ℝ≥0∞)) r * ((S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ r) * ENNReal.ofReal (‖(g j r) i‖ ^ 2)) := by
      by_cases hj : boost A⁻¹ r ∈ S j
      · rw [Set.indicator_of_mem hj]; simp_rw [one_mul]
        have hgj : ‖g j r‖ ^ 2 = 1 := by have h := congr_arg Complex.re (horth j j); simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, true_and, hj, ↓reduceIte] at h; exact h
        conv_lhs => rw [← ENNReal.ofReal_one, ← hgj, l2Seq_norm_sq_eq_tsum (g j r)]
        exact tsum_congr fun i => by by_cases hi : r ∈ S i <;> [simp [Set.indicator_of_mem hi]; simp [Set.indicator_of_notMem hi, hsupp j i hi]]
      · rw [Set.indicator_of_notMem hj]; simp
    calc multFn S (boost A⁻¹ r) = ∑' j, ∑' i, (S i).indicator (fun _ => (1 : ℝ≥0∞)) r * ((S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ r) * ENNReal.ofReal (‖(g j r) i‖ ^ 2)) := tsum_congr hcol
      _ = ∑' i, ∑' j, (S i).indicator (fun _ => (1 : ℝ≥0∞)) r * ((S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ r) * ENNReal.ofReal (‖(g j r) i‖ ^ 2)) := ENNReal.tsum_comm
      _ = ∑' i, (S i).indicator (fun _ => (1 : ℝ≥0∞)) r * ∑' j, (S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ r) * ENNReal.ofReal (‖(g j r) i‖ ^ 2) := tsum_congr fun i => ENNReal.tsum_mul_left
      _ ≤ ∑' i, (S i).indicator (fun _ => (1 : ℝ≥0∞)) r * 1 := ENNReal.tsum_le_tsum fun i => by gcongr; exact hrow i
      _ = multFn S r := tsum_congr fun i => mul_one _
  have hmult_inv (A : SL2C) : ∀ᵐ r ∂νR, multFn S (boost A⁻¹ r) = multFn S r := by
    filter_upwards [hle A, (hboost_mp A⁻¹).quasiMeasurePreserving.ae (hle A⁻¹), boostTachyonR3_good_ae μ A] with r h1 h2 hgood
    have h2' : multFn S (boostTachyonR3 μ A (boostTachyonR3 μ A⁻¹ r)) ≤ multFn S (boostTachyonR3 μ A⁻¹ r) := by
      simpa only [inv_inv] using h2
    rw [hgood.2] at h2'; exact le_antisymm h1 h2'
  have hlevel (n : ℕ) : νR {r | multFn S r ≤ (n : ℝ≥0∞)} = 0 ∨ νR {r | multFn S r ≤ (n : ℝ≥0∞)}ᶜ = 0 := by
    let E : Set (Fin 3 → ℝ) := {r | multFn S r ≤ (n : ℝ≥0∞)}
    have hEm : MeasurableSet E := measurableSet_le (measurable_multFn hSm) measurable_const
    let E' : Set TachyonChart := tachyonToR3 ⁻¹' E; have hE'm : MeasurableSet E' := tachyonToR3.measurable hEm
    have hE'_inv (A : SL2C) : lorentzTachyonicMeasure μ (symmDiff E' (boostTachyon μ A ⁻¹' E')) = 0 := by
      have hsym_eq : tachyonToR3 ⁻¹' (symmDiff E (boost A ⁻¹' E)) = symmDiff E' (boostTachyon μ A ⁻¹' E') := by
        ext x; simp [E', boost, boostTachyonR3, Set.symmDiff_def]
      rw [← hsym_eq, ← Measure.map_apply tachyonToR3.measurable (hEm.symmDiff ((hboost_mp A).measurable hEm))]
      change νR (symmDiff E (boost A ⁻¹' E)) = 0
      have hae : ∀ᵐ r ∂νR, r ∈ E ↔ boost A r ∈ E := (hmult_inv A⁻¹).mono fun r hr => by
        rw [inv_inv] at hr; change multFn S r ≤ _ ↔ multFn S (boost A r) ≤ _; rw [hr]
      refine measure_mono_null (fun r hr => ?_) (ae_iff.mp hae)
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact fun hiff => h2 (hiff.mp h1); exact fun hiff => h2 (hiff.mpr h1)]
    rcases sl2_ergodic_tachyonic hμ E' hE'm hE'_inv with h0 | hc0
    · left; change Measure.map tachyonToR3 (lorentzTachyonicMeasure μ) E = 0; rwa [Measure.map_apply tachyonToR3.measurable hEm]
    · right; change Measure.map tachyonToR3 (lorentzTachyonicMeasure μ) Eᶜ = 0; rwa [Measure.map_apply tachyonToR3.measurable hEm.compl]
  have hnot0 : νR {r | multFn S r ≤ (0 : ℝ≥0∞)}ᶜ ≠ 0 := fun h0 => by
    have hae0 : ∀ᵐ r ∂νR, ∀ n, r ∉ S n := (ae_iff.mpr (show νR {r | ¬multFn S r ≤ 0} = 0 from h0)).mono fun r hr n hrn =>
      absurd (((Set.indicator_of_mem hrn (fun _ => (1 : ℝ≥0∞))).symm.trans_le (ENNReal.le_tsum n)).trans hr) (by norm_num)
    obtain ⟨ψ, hψ⟩ := exists_ne (0 : H)
    have hW0 : W₀ ψ = 0 := by
      rw [show W₀ ψ = projSupportOp S hSm (W₀ ψ) by rw [← hWW, hW_inv]]
      refine Lp.ext ?_; filter_upwards [projSupportOp_coeFn S hSm (W₀ ψ), hae0, Lp.coeFn_zero L2Seq 2 νR] with r h1 h2 h3
      rw [h3, Pi.zero_apply]; exact lp.ext (funext fun n => by rw [h1 n, if_neg (h2 n)]; rfl)
    exact hψ (W₀.injective (hW0.trans (map_zero W₀).symm))
  have hd_ex : ∃ d : ℕ∞, d ≠ 0 ∧ ∀ᵐ r ∂νR, multFn S r = (d : ℝ≥0∞) := by
    by_cases hfin : ∃ n : ℕ, νR {r | multFn S r ≤ (n : ℝ≥0∞)}ᶜ = 0
    · let n₀ := Nat.find hfin; have hn₀_c : νR {r | multFn S r ≤ (n₀ : ℝ≥0∞)}ᶜ = 0 := Nat.find_spec hfin
      have hn₀_pos : n₀ ≠ 0 := fun h0 => hnot0 (by simpa [h0] using hn₀_c)
      have hprev : νR {r | multFn S r ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞)} = 0 := (hlevel (n₀ - 1)).resolve_right (Nat.find_min hfin (Nat.sub_lt (Nat.pos_of_ne_zero hn₀_pos) one_pos))
      refine ⟨(n₀ : ℕ∞), by exact_mod_cast hn₀_pos, ?_⟩
      filter_upwards [ae_iff.mpr (show νR {r | ¬multFn S r ≤ (n₀ : ℝ≥0∞)} = 0 from hn₀_c),
        ae_iff.mpr (by convert hprev using 2; ext r; simp : νR {r | ¬¬multFn S r ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞)} = 0)] with r hle' hgt
      have hfinr : ({n | r ∈ S n}).Finite := by by_contra hinf; rw [(multFn_eq_top_iff S r).mpr hinf] at hle'; exact absurd hle' (by simp)
      have hcard := (multFn_eq_fin_iff S r hfinr.toFinset.card).mpr ⟨hfinr, rfl⟩; rw [hcard] at hle' hgt ⊢; norm_cast at hle' hgt ⊢; omega
    · push Not at hfin; refine ⟨⊤, by simp, ?_⟩
      have hall : ∀ n : ℕ, ∀ᵐ r ∂νR, (n : ℝ≥0∞) < multFn S r := fun n => ae_iff.mpr (by simpa only [not_lt] using (hlevel n).resolve_right (hfin n))
      filter_upwards [ae_all_iff.mpr hall] with r hr
      refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc => ?_); obtain ⟨k, hk⟩ := exists_nat_gt c.toReal
      exact (by rw [← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hk.le : c ≤ (k : ℝ≥0∞)).trans (hr k).le
  obtain ⟨d, hd, hmult⟩ := hd_ex; exact ⟨S, hSm, d, hd, W₀, W₀_inv, hmult, hWW, hW_inv, hW_P⟩

end TachyonicMackey

end
end SymmetryPhysics.Spacetime.Wigner
