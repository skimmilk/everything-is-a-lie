/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction.BorchersPoincare
import SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction.SmoothBump4D

/-!
# SNAG Forward-Cone Spectral Condition from Distributional Support

Proves `reconstructed_spectral_condition`: for every `S : WightmanDistSystem ρ`, the translation
subgroup `a ↦ reconstructedU S (poincareTrans a)` satisfies the exact SNAG forward-cone spectral
condition
`(snagCovariantMomentumPVM (reconstructedU S) (reconstructedU_trans_cont S)).E ClosedForwardCone = 1`:

1. **Word-Pair Spectral Vanishing (`integral_mul_gnsWordVec_trans_eq_zero`):**
   Combines `S.diffDist_prodSchwartz`, `nPointMinkFourierPosCLE_diffConvSchwartz_trans`,
   `integral_schwartz_mul_apply_modulateSchwartz`, `S.spectral_support`, and the product bump
   approximate-identity limit (`integral_prod_bump4D_tendsto`) to prove
   `∫ a, h a * ⟪gnsWordVec S w₁, reconstructedU S (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ = 0`
   whenever `Disjoint (tsupport (minkFourierPos h)) ClosedForwardCone`.
2. **SNAG PVM Support (`reconstructed_spectral_condition`):**
   Testing the Bochner measure `snagDiagMeasure` on `ClosedForwardConeᶜ` against `bump4D` bumps
   and taking a countable subcover yields `μ_x ClosedForwardConeᶜ = 0` for every `x ∈ D_W`, which
   extends by density of `D_W` to `(snagCovariantMomentumPVM _ _).E ClosedForwardCone = 1` on all
   of `ReconstructedHilbert S`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

section SpectralProof

variable {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ)

/-- **Word-Pair Spectral Vanishing:**
For every pair of Borchers words `w₁, w₂` and every `h : TestFn4D` whose Minkowski Fourier
transform has topological support disjoint from `ClosedForwardCone`,
`∫ a, h a * ⟪gnsWordVec S w₁, reconstructedU S (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ = 0`. -/
theorem integral_mul_gnsWordVec_trans_eq_zero (w₁ w₂ : ReconWord d) {h : TestFn4D}
    (hsupp : Disjoint (tsupport (minkFourierPos h)) Spacetime.WightmanTube.ClosedForwardCone) :
    ∫ a : Momentum, h a *
      ⟪gnsWordVec S w₁, reconstructedU S (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ = 0 := by
  have h0_zero : ∫ a : Momentum, h a = 0 := by
    have h0_mem : (0 : Momentum) ∈ Spacetime.WightmanTube.ClosedForwardCone :=
      ⟨le_rfl, by simp [minkowskiQuad]⟩
    have h0_not : (0 : Momentum) ∉ tsupport (minkFourierPos h) :=
      Set.disjoint_right.mp hsupp h0_mem
    have hm0 : minkFourierPos h 0 = 0 := by by_contra hne; exact h0_not (subset_closure hne)
    simpa [minkFourierPos, minkDot] using hm0
  cases hw₁ : w₁.length with
  | zero =>
    have hnil : w₁ = [] := List.eq_nil_of_length_eq_zero hw₁; subst hnil
    have hconst (a : Momentum) :
        ⟪gnsWordVec S [], reconstructedU S (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ =
          ⟪gnsWordVec S [], gnsWordVec S w₂⟫_ℂ := by
      rw [unitary_inner_inv_left, show gnsWordVec S [] = reconstructedΩ S from rfl, reconstructedU_Ω]
    simp_rw [hconst]; rw [integral_mul_const, h0_zero, zero_mul]
  | succ p =>
    cases hw₂ : w₂.length with
    | zero =>
      have hnil : w₂ = [] := List.eq_nil_of_length_eq_zero hw₂; subst hnil
      have hconst (a : Momentum) :
          ⟪gnsWordVec S w₁, reconstructedU S (poincareTrans a) (gnsWordVec S [])⟫_ℂ =
            ⟪gnsWordVec S w₁, gnsWordVec S []⟫_ℂ := by
        rw [show gnsWordVec S [] = reconstructedΩ S from rfl, reconstructedU_Ω]
      simp_rw [hconst]; rw [integral_mul_const, h0_zero, zero_mul]
    | succ q =>
      let m : ℕ := p + q + 1
      let j₀ : Fin m := ⟨p, by omega⟩
      let w_tot : ReconWord d := wordAdj w₁ ++ w₂
      have hwlen : w_tot.length = m + 1 := by simp [w_tot, wordAdj_length, hw₁, hw₂, m]; omega
      let bu : Fin (m + 1) → Bool := fun k => (w_tot[k.1]'(by rw [hwlen]; exact k.2)).1
      let αu : Fin (m + 1) → Fin d := fun k => (w_tot[k.1]'(by rw [hwlen]; exact k.2)).2.1
      let fu : Fin (m + 1) → TestFn4D := fun k => (w_tot[k.1]'(by rw [hwlen]; exact k.2)).2.2
      let T_hat : SchwartzConfig m →L[ℂ] ℂ :=
        (S.diffDist bu αu).comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap
      let A_f : SchwartzConfig m := nPointMinkFourierPosCLE m (diffConvSchwartz fu)
      have hmat (a : Momentum) :
          ⟪gnsWordVec S w₁, reconstructedU S (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ =
            T_hat (modulateSchwartz A_f (Pi.single j₀ a)) := by
        let shiftA : Fin (m + 1) → Momentum := fun k => if k.1 ≤ p then 0 else a
        have hdiff : (fun j : Fin m => shiftA j.succ - shiftA j.castSucc) = Pi.single j₀ a := by
          funext j
          by_cases hj : j = j₀
          · subst hj; simp [shiftA, j₀]
          · rw [Pi.single_eq_of_ne hj]
            have hne : j.1 ≠ p := fun h => hj (Fin.ext h)
            by_cases hlt : j.1 < p
            · simp only [shiftA, Fin.val_succ, Fin.val_castSucc, if_pos (by omega : j.1 + 1 ≤ p),
                if_pos (by omega : j.1 ≤ p), sub_self]
            · simp only [shiftA, Fin.val_succ, Fin.val_castSucc, if_neg (by omega : ¬ j.1 + 1 ≤ p),
                if_neg (by omega : ¬ j.1 ≤ p), sub_self]
        have hwa : wordAdj w₁ ++ w₂.map (fun r => (r.1, r.2.1, poincareTestAct (poincareTrans a) r.2.2)) =
            List.ofFn fun k : Fin (m + 1) => (bu k, αu k, poincareTestAct (poincareTrans (shiftA k)) (fu k)) := by
          refine List.ext_getElem (by simp [wordAdj_length, hw₁, hw₂, m]; omega) fun i h1 h2 => ?_
          have hi : i < m + 1 := by simpa using h2
          rw [List.getElem_ofFn]
          by_cases hle : i ≤ p
          · have hlt' : i < (wordAdj w₁).length := by rw [wordAdj_length, hw₁]; omega
            rw [List.getElem_append_left hlt']
            have hw_eq : w_tot[i]'(by rw [hwlen]; exact hi) = (wordAdj w₁)[i]'hlt' :=
              List.getElem_append_left hlt'
            simp only [bu, αu, fu, shiftA, if_pos hle, hw_eq, poincareTrans_zero, poincareTestAct_one]
          · have hge' : (wordAdj w₁).length ≤ i := by rw [wordAdj_length, hw₁]; omega
            rw [List.getElem_append_right hge', List.getElem_map]
            have hw_eq : w_tot[i]'(by rw [hwlen]; exact hi) = w₂[i - (wordAdj w₁).length]'(by
                rw [wordAdj_length, hw₁, hw₂]; omega) := List.getElem_append_right hge'
            simp only [bu, αu, fu, shiftA, if_neg hle, hw_eq]
        rw [reconstructedU_trans_wordVec, gnsWordVec_inner, hwa, evalWordDist_ofFn, S.diffDist_prodSchwartz]
        have htr := nPointMinkFourierPosCLE_diffConvSchwartz_trans fu shiftA
        rw [hdiff] at htr
        change S.diffDist bu αu _ = S.diffDist bu αu ((nPointMinkFourierPosCLE m).symm _)
        rw [← htr, ContinuousLinearEquiv.symm_apply_apply]
      simp_rw [hmat]
      obtain ⟨s, C_T, -, hT_bd⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
        ((normSeminorm ℂ ℂ).comp T_hat.toLinearMap) (continuous_norm.comp T_hat.continuous)
      have hT_sum (χ : SchwartzConfig m) :
          ‖T_hat χ‖ ≤ (C_T : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 χ := by
        refine (hT_bd χ).trans (mul_le_mul_of_nonneg_left ?_ C_T.coe_nonneg)
        clear hT_bd; induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
          exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
            (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
      let N_max : ℕ := s.sup Prod.snd
      obtain ⟨B, hB_nn, hB_bd⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ ξ : Fin m → Momentum,
          ‖T_hat (modulateSchwartz A_f ξ)‖ ≤ B * (1 + ‖ξ‖) ^ N_max := by
        choose Bkn hBkn_nn hBkn using fun kn : ℕ × ℕ => seminorm_modulateSchwartz_le A_f kn.1 kn.2
        refine ⟨(C_T : ℝ) * ∑ kn ∈ s, Bkn kn,
          mul_nonneg C_T.coe_nonneg (Finset.sum_nonneg fun kn _ => hBkn_nn kn),
          fun ξ => (hT_sum _).trans ?_⟩
        rw [mul_assoc, Finset.sum_mul]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kn hkn => (hBkn kn ξ).trans ?_) C_T.coe_nonneg
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg ξ])
          (Finset.le_sup (f := Prod.snd) hkn)) (hBkn_nn kn)
      let e : (Fin m → Momentum) ≃ᵐ Momentum × (Fin (p + q) → Momentum) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin m => Momentum) j₀
      have hmp : MeasurePreserving e.symm
          ((volume : Measure Momentum).prod (volume : Measure (Fin (p + q) → Momentum)))
          (volume : Measure (Fin m → Momentum)) := by
        rw [volume_pi, volume_pi]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin m => (volume : Measure Momentum)) j₀).symm
      have he_zero (a : Momentum) : e.symm (a, 0) = Pi.single j₀ a := by
        funext i
        by_cases hi : i = j₀
        · subst hi; simp [e]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; simp [e]
      let seqInt (n : ℕ) : ℂ :=
        let hr : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
        ∫ a : Momentum, h a * ∫ v : Fin (p + q) → Momentum,
          (∏ i : Fin (p + q), bump4D 0 hr (v i)) * T_hat (modulateSchwartz A_f (e.symm (a, v)))
      have hseq_zero (n : ℕ) : seqInt n = 0 := by
        have hr : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
        let φ : SchwartzConfig m := prodSchwartz (Function.update (fun _ : Fin m => bump4D 0 hr) j₀ h)
        have hpair := integral_schwartz_mul_apply_modulateSchwartz T_hat A_f φ
        have hrhs : T_hat (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A_f) = 0 := by
          refine S.spectral_support bu αu _ ?_
          refine Set.disjoint_left.mpr fun q hq_tsupp hq_cone => ?_
          let Uset : Set (Fin m → Momentum) := { q' | q' j₀ ∈ (tsupport (minkFourierPos h))ᶜ }
          have hopen : IsOpen Uset := isClosed_closure.isOpen_compl.preimage (continuous_apply j₀)
          have hmem : q ∈ Uset := Set.disjoint_right.mp hsupp (hq_cone j₀)
          have hvan_nbhd : ∀ q' ∈ Uset,
              (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A_f) q' = 0 := fun q' hq' => by
            rw [SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE m φ).hasTemperateGrowth,
              smul_eq_mul, nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz]
            have h0 : minkFourierPos h (q' j₀) = 0 := by by_contra hne; exact hq' (subset_closure hne)
            have hprod0 : (∏ j : Fin m, minkFourierPos (Function.update (fun _ => bump4D 0 hr) j₀ h j) (q' j)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ j₀) (by simpa using h0)
            rw [hprod0, zero_mul]
          have hts : tsupport (⇑(SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE m φ) A_f)) ⊆ Usetᶜ :=
            closure_minimal (fun q' hq' hU => hq' (hvan_nbhd q' hU)) hopen.isClosed_compl
          exact hts hq_tsupp hmem
        have hF_int : Integrable (fun ξ : Fin m → Momentum => φ ξ * T_hat (modulateSchwartz A_f ξ)) volume := by
          have h1 : Integrable (fun ξ : Fin m → Momentum =>
              (B * (2 : ℝ) ^ N_max) * (‖φ ξ‖ + ‖ξ‖ ^ N_max * ‖φ ξ‖)) volume :=
            ((schwartz_config_integrable φ).norm.add (schwartz_config_integrable_pow_mul φ N_max)).const_mul _
          refine h1.mono' (φ.continuous.mul (continuous_apply_modulateSchwartz T_hat A_f)).aestronglyMeasurable
            (ae_of_all _ fun ξ => ?_)
          rw [norm_mul]
          calc ‖φ ξ‖ * ‖T_hat (modulateSchwartz A_f ξ)‖
              ≤ ‖φ ξ‖ * (B * (1 + ‖ξ‖) ^ N_max) := mul_le_mul_of_nonneg_left (hB_bd ξ) (norm_nonneg _)
            _ ≤ ‖φ ξ‖ * (B * ((2 : ℝ) ^ N_max * (1 + ‖ξ‖ ^ N_max))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (one_add_pow_le_two_pow ‖ξ‖ (norm_nonneg ξ) N_max) hB_nn) (norm_nonneg _)
            _ = (B * (2 : ℝ) ^ N_max) * (‖φ ξ‖ + ‖ξ‖ ^ N_max * ‖φ ξ‖) := by ring
        have hprod_int : Integrable (fun z : Momentum × (Fin (p + q) → Momentum) =>
            φ (e.symm z) * T_hat (modulateSchwartz A_f (e.symm z))) (volume.prod volume) :=
          (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
        have hsplit (a : Momentum) (v : Fin (p + q) → Momentum) :
            φ (e.symm (a, v)) = h a * ∏ i : Fin (p + q), bump4D 0 hr (v i) := by
          change ∏ k : Fin m, Function.update (fun _ => bump4D 0 hr) j₀ h k (e.symm (a, v) k) = _
          rw [Fin.prod_univ_succAbove _ j₀]
          simp only [Function.update_self, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
          exact congrArg (h a * ·) (Finset.prod_congr rfl fun i _ => by
            rw [Function.update_of_ne (Fin.succAbove_ne j₀ i), Fin.insertNth_apply_succAbove])
        rw [hrhs] at hpair
        rw [← hpair, ← hmp.integral_comp' (g := fun ξ => φ ξ * T_hat (modulateSchwartz A_f ξ)),
          MeasureTheory.integral_prod _ hprod_int]
        dsimp only [seqInt]
        refine integral_congr_ae (ae_of_all _ fun a => ?_)
        simp_rw [hsplit, mul_assoc, integral_const_mul]
      have hseq_tend : Tendsto seqInt atTop
          (𝓝 (∫ a : Momentum, h a * T_hat (modulateSchwartz A_f (Pi.single j₀ a)))) := by
        let bnd : Momentum → ℝ := fun a => (B * (4 : ℝ) ^ N_max) * (‖h a‖ + ‖a‖ ^ N_max * ‖h a‖)
        have hbnd_int : Integrable bnd volume :=
          (h.integrable.norm.add (h.integrable_pow_mul volume N_max)).const_mul _
        have he_cont : Continuous fun z : Momentum × (Fin (p + q) → Momentum) => e.symm z :=
          continuous_piFinSuccAbove_symm j₀
        refine MeasureTheory.tendsto_integral_of_dominated_convergence bnd
          (fun n => ?_) hbnd_int (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
        · have hr : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
          have hF_meas : AEStronglyMeasurable (fun z : Momentum × (Fin (p + q) → Momentum) =>
              h z.1 * ((∏ i : Fin (p + q), bump4D 0 hr (z.2 i)) *
                T_hat (modulateSchwartz A_f (e.symm z)))) (volume.prod volume) :=
            ((h.continuous.comp continuous_fst).mul
              ((continuous_finsetProd Finset.univ fun i _ =>
                (bump4D 0 hr).continuous.comp ((continuous_apply i).comp continuous_snd)).mul
                ((continuous_apply_modulateSchwartz T_hat A_f).comp he_cont))).aestronglyMeasurable
          have h_eq (a : Momentum) : h a * ∫ v : Fin (p + q) → Momentum,
                (∏ i : Fin (p + q), bump4D 0 hr (v i)) * T_hat (modulateSchwartz A_f (e.symm (a, v))) =
              ∫ v : Fin (p + q) → Momentum,
                h a * ((∏ i : Fin (p + q), bump4D 0 hr (v i)) *
                  T_hat (modulateSchwartz A_f (e.symm (a, v)))) := (integral_const_mul _ _).symm
          simp_rw [h_eq]; exact hF_meas.integral_prod_right'
        · have hr : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
          have hr_le1 : (n + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)
          rw [norm_mul]
          have hnorm_in : ‖∫ v : Fin (p + q) → Momentum,
              (∏ i : Fin (p + q), bump4D 0 hr (v i)) * T_hat (modulateSchwartz A_f (e.symm (a, v)))‖ ≤
              B * (2 + ‖a‖) ^ N_max := by
            calc ‖∫ v : Fin (p + q) → Momentum,
                  (∏ i : Fin (p + q), bump4D 0 hr (v i)) * T_hat (modulateSchwartz A_f (e.symm (a, v)))‖
                ≤ ∫ v : Fin (p + q) → Momentum,
                  ‖(∏ i : Fin (p + q), bump4D 0 hr (v i)) * T_hat (modulateSchwartz A_f (e.symm (a, v)))‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ v : Fin (p + q) → Momentum,
                  ‖∏ i : Fin (p + q), bump4D 0 hr (v i)‖ * (B * (2 + ‖a‖) ^ N_max) := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                    ((integrable_prod_bump4D hr).norm.mul_const _) (ae_of_all _ fun v => ?_)
                  dsimp only
                  by_cases hv : ‖v‖ < (n + 1 : ℝ)⁻¹
                  · rw [norm_mul]
                    refine mul_le_mul_of_nonneg_left ((hB_bd _).trans ?_) (norm_nonneg _)
                    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ N_max) hB_nn
                    have hnorm_e : ‖e.symm (a, v)‖ ≤ 1 + ‖a‖ := by
                      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
                      by_cases hk : k = j₀
                      · subst hk; simp [e]
                      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
                        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
                          Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
                        exact (norm_le_pi_norm v i).trans (by linarith [norm_nonneg a])
                    linarith
                  · push Not at hv
                    rw [prod_bump4D_eq_zero_of_norm_ge hr hv, zero_mul, norm_zero, zero_mul]
              _ = B * (2 + ‖a‖) ^ N_max := by rw [integral_mul_const, integral_norm_prod_bump4D hr, one_mul]
          have hpow2 : (2 + ‖a‖) ^ N_max ≤ (4 : ℝ) ^ N_max * (1 + ‖a‖ ^ N_max) := by
            have h1 : 2 + ‖a‖ ≤ 2 * (1 + ‖a‖) := by linarith [norm_nonneg a]
            calc (2 + ‖a‖) ^ N_max ≤ (2 * (1 + ‖a‖)) ^ N_max :=
                  pow_le_pow_left₀ (by positivity) h1 N_max
              _ = (2 : ℝ) ^ N_max * (1 + ‖a‖) ^ N_max := mul_pow _ _ _
              _ ≤ (2 : ℝ) ^ N_max * ((2 : ℝ) ^ N_max * (1 + ‖a‖ ^ N_max)) :=
                  mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow ‖a‖ (norm_nonneg a) N_max) (by positivity)
              _ = (4 : ℝ) ^ N_max * (1 + ‖a‖ ^ N_max) := by rw [← mul_assoc, ← mul_pow]; norm_num
          calc ‖h a‖ * ‖∫ v, (∏ i, bump4D 0 hr (v i)) * T_hat (modulateSchwartz A_f (e.symm (a, v)))‖
              ≤ ‖h a‖ * (B * (2 + ‖a‖) ^ N_max) := mul_le_mul_of_nonneg_left hnorm_in (norm_nonneg _)
            _ ≤ ‖h a‖ * (B * ((4 : ℝ) ^ N_max * (1 + ‖a‖ ^ N_max))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 hB_nn) (norm_nonneg _)
            _ = bnd a := by dsimp only [bnd]; ring
        · rw [← he_zero a]
          refine tendsto_const_nhds.mul (integral_prod_bump4D_tendsto ?_)
          exact (continuous_apply_modulateSchwartz T_hat A_f).comp
            (he_cont.comp (continuous_const.prodMk continuous_id))
      exact tendsto_nhds_unique hseq_tend (tendsto_const_nhds.congr fun n => (hseq_zero n).symm)

/-! ### Section 2: SNAG Forward-Cone Spectral Condition on `ReconstructedHilbert S` -/

private lemma snagDiagMeasure_compl_eq_zero_of_borchers (x : BorchersAlg d) :
    snagDiagMeasure (reconstructedU S) (reconstructedU_trans_cont S) (gnsEmbed S x)
      Spacetime.Wightman.ClosedForwardConeᶜ = 0 := by
  let U := reconstructedU S
  let hcont := reconstructedU_trans_cont S
  let μ := snagDiagMeasure U hcont (gnsEmbed S x)
  have hcone_eq : Spacetime.Wightman.ClosedForwardCone = Spacetime.WightmanTube.ClosedForwardCone := by
    ext p; simp [Spacetime.Wightman.ClosedForwardCone, Spacetime.WightmanTube.ClosedForwardCone,
      minkNormSq_eq, minkowskiQuad]
  have htest_zero (h : TestFn4D)
      (hsupp : Disjoint (tsupport (minkFourierPos h)) Spacetime.WightmanTube.ClosedForwardCone) :
      ∫ p : Momentum, minkFourierPos h p ∂μ = 0 := by
    have hG_int : Integrable (fun z : Momentum × Momentum =>
        h z.1 * Complex.exp (I * (minkDot z.2 z.1 : ℂ))) (volume.prod μ) := by
      have hcont_exp : Continuous fun z : Momentum × Momentum => Complex.exp (I * (minkDot z.2 z.1 : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by unfold minkDot; fun_prop)))
      exact (h.integrable.norm.mul_prod (integrable_const (1 : ℝ))).mono'
        ((h.continuous.comp continuous_fst).aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable)
        (ae_of_all _ fun z => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hfub : ∫ p : Momentum, minkFourierPos h p ∂μ =
        ∫ a : Momentum, h a * ⟪gnsEmbed S x, U (poincareTrans a) (gnsEmbed S x)⟫_ℂ := by
      calc ∫ p : Momentum, minkFourierPos h p ∂μ
          = ∫ p : Momentum, (∫ a : Momentum, h a * Complex.exp (I * (minkDot p a : ℂ))) ∂μ := rfl
        _ = ∫ a : Momentum, ∫ p : Momentum, h a * Complex.exp (I * (minkDot p a : ℂ)) ∂μ :=
            (MeasureTheory.integral_integral_swap hG_int).symm
        _ = ∫ a : Momentum, h a * ⟪gnsEmbed S x, U (poincareTrans a) (gnsEmbed S x)⟫_ℂ := by
            refine integral_congr_ae (ae_of_all _ fun a => ?_)
            dsimp only; rw [snagDiagMeasure_fourier U hcont (gnsEmbed S x) a, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; congr 3; simp [minkDot]; ring)
    rw [hfub]
    have hx_sum : gnsEmbed S x = ∑ w ∈ x.support, x w • gnsWordVec S w := by
      have h1 : x = ∑ w ∈ x.support, x w • wordSingle w := by
        conv_lhs => rw [← Finsupp.sum_single x]
        simp [Finsupp.sum, wordSingle, Finsupp.smul_single]
      conv_lhs => rw [h1, map_sum]
      exact Finset.sum_congr rfl fun w _ => map_smul (gnsEmbed S) (x w) (wordSingle w)
    have hinner_exp (a : Momentum) :
        h a * ⟪gnsEmbed S x, U (poincareTrans a) (gnsEmbed S x)⟫_ℂ =
          ∑ w₁ ∈ x.support, ∑ w₂ ∈ x.support,
            (star (x w₁) * x w₂) * (h a * ⟪gnsWordVec S w₁, U (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ) := by
      rw [hx_sum, map_sum, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.star_def]; ring
    have hint_pair (w₁ w₂ : ReconWord d) :
        Integrable (fun a : Momentum =>
          (star (x w₁) * x w₂) * (h a * ⟪gnsWordVec S w₁, U (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ)) volume := by
      refine (h.integrable.norm.const_mul (‖star (x w₁) * x w₂‖ * (‖gnsWordVec S w₁‖ * ‖gnsWordVec S w₂‖))).mono'
        ((continuous_const.mul (h.continuous.mul (continuous_const.inner (hcont _)))).aestronglyMeasurable)
        (ae_of_all _ fun a => ?_)
      rw [norm_mul (star (x w₁) * x w₂), norm_mul (h a)]
      have hin : ‖⟪gnsWordVec S w₁, U (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ‖ ≤
          ‖gnsWordVec S w₁‖ * ‖gnsWordVec S w₂‖ :=
        (norm_inner_le_norm _ _).trans_eq (by rw [(U _).norm_map])
      calc ‖star (x w₁) * x w₂‖ * (‖h a‖ * ‖⟪gnsWordVec S w₁, U (poincareTrans a) (gnsWordVec S w₂)⟫_ℂ‖)
          ≤ ‖star (x w₁) * x w₂‖ * (‖h a‖ * (‖gnsWordVec S w₁‖ * ‖gnsWordVec S w₂‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin (norm_nonneg _)) (norm_nonneg _)
        _ = ‖star (x w₁) * x w₂‖ * (‖gnsWordVec S w₁‖ * ‖gnsWordVec S w₂‖) * ‖h a‖ := by ring
    simp_rw [hinner_exp]
    rw [MeasureTheory.integral_finsetSum x.support fun w₁ _ =>
      integrable_finsetSum x.support fun w₂ _ => hint_pair w₁ w₂]
    refine Finset.sum_eq_zero fun w₁ _ => ?_
    rw [MeasureTheory.integral_finsetSum x.support fun w₂ _ => hint_pair w₁ w₂]
    refine Finset.sum_eq_zero fun w₂ _ => ?_
    rw [integral_const_mul, integral_mul_gnsWordVec_trans_eq_zero S w₁ w₂ hsupp, mul_zero]
  have hopen_compl : IsOpen (Spacetime.WightmanTube.ClosedForwardConeᶜ : Set Momentum) := by
    have hclosed : IsClosed Spacetime.WightmanTube.ClosedForwardCone := by
      have hcont : Continuous minkowskiQuad := by unfold minkowskiQuad; fun_prop
      exact (isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_le continuous_const hcont)
    exact hclosed.isOpen_compl
  have hball_null : ∀ q ∈ (Spacetime.WightmanTube.ClosedForwardConeᶜ : Set Momentum),
      ∃ r : ℝ, 0 < r ∧ Metric.ball q r ⊆ Spacetime.WightmanTube.ClosedForwardConeᶜ ∧
        μ (Metric.ball q r) = 0 := by
    intro q hq
    obtain ⟨R, hR, hballR⟩ := Metric.isOpen_iff.mp hopen_compl q hq
    have hr : 0 < R / 2 := half_pos hR
    let ψ : TestFn4D := bump4D q hr
    obtain ⟨h, hh⟩ := minkFourierPos_inv1 ψ
    have hsupp_h : Disjoint (tsupport (minkFourierPos h)) Spacetime.WightmanTube.ClosedForwardCone := by
      rw [show minkFourierPos h = ⇑ψ from funext hh]
      have htsupp : tsupport (⇑ψ) ⊆ Metric.closedBall q (R / 2) :=
        closure_minimal (fun u hu => by
          rw [Metric.mem_closedBall, dist_eq_norm]
          by_contra hlt; push Not at hlt; exact hu (bump4D_eq_zero_of_norm_ge q hr hlt.le))
          isClosed_closedBall
      refine Set.disjoint_left.mpr fun p hp_tsupp hp_cone => ?_
      exact hballR (Metric.closedBall_subset_ball (half_lt_self hR) (htsupp hp_tsupp)) hp_cone
    have hψ_comp : HasCompactSupport (⇑ψ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q (R / 2)) fun u hu => by
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hlt; push Not at hlt; exact hu (bump4D_eq_zero_of_norm_ge q hr hlt.le)
    have hre_int : Integrable (fun p : Momentum => (ψ p).re) μ :=
      (Complex.continuous_re.comp ψ.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall q (R / 2)) fun u hu => by
          rw [Metric.mem_closedBall, dist_eq_norm]
          by_contra hlt; push Not at hlt
          exact hu (by change (ψ u).re = 0; rw [bump4D_eq_zero_of_norm_ge q hr hlt.le, Complex.zero_re]))
    have hint0 : ∫ p : Momentum, (ψ p).re ∂μ = 0 := by
      have h1 := congrArg Complex.re (htest_zero h hsupp_h)
      simp_rw [hh] at h1
      have hre_eq : (∫ p : Momentum, ψ p ∂μ).re = ∫ p : Momentum, (ψ p).re ∂μ :=
        (ContinuousLinearMap.integral_comp_comm Complex.reCLM
          (ψ.continuous.integrable_of_hasCompactSupport hψ_comp)).symm
      rw [hre_eq, Complex.zero_re] at h1; exact h1
    obtain ⟨δ₀, hδ₀, hlow⟩ := bump4D_re_lower q hr
    have hball_sub : Metric.ball q (R / 2 / 4) ⊆ Spacetime.WightmanTube.ClosedForwardConeᶜ :=
      (Metric.ball_subset_ball (by linarith)).trans hballR
    have hμ_ball : μ (Metric.ball q (R / 2 / 4)) = 0 := by
      have hset_le : ∫ p in Metric.ball q (R / 2 / 4), (ψ p).re ∂μ ≤ ∫ p : Momentum, (ψ p).re ∂μ :=
        MeasureTheory.setIntegral_le_integral hre_int (ae_of_all _ fun p => bump4D_re_nonneg q hr p)
      have hconst_le : δ₀ * μ.real (Metric.ball q (R / 2 / 4)) ≤
          ∫ p in Metric.ball q (R / 2 / 4), (ψ p).re ∂μ := by
        have h1 := MeasureTheory.setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
          hre_int.integrableOn Metric.isOpen_ball.measurableSet hlow
        simpa [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm] using h1
      have hreal0 : μ.real (Metric.ball q (R / 2 / 4)) = 0 := by
        nlinarith [MeasureTheory.measureReal_nonneg (μ := μ) (s := Metric.ball q (R / 2 / 4))]
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hreal0
      exact hreal0.resolve_right (measure_ne_top μ _)
    exact ⟨R / 2 / 4, by positivity, hball_sub, hμ_ball⟩
  rw [hcone_eq]
  choose r hr_pos hr_sub hr_null using hball_null
  let S_compl : Set Momentum := Spacetime.WightmanTube.ClosedForwardConeᶜ
  have hcov : S_compl = ⋃ q : S_compl, Metric.ball q.1 (r q.1 q.2) := by
    ext p; simp only [Set.mem_iUnion, Subtype.exists]
    exact ⟨fun hp => ⟨p, hp, Metric.mem_ball_self (hr_pos p hp)⟩, fun ⟨q, hq, hmem⟩ => hr_sub q hq hmem⟩
  obtain ⟨s, hs_cnt, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun q : S_compl => Metric.ball q.1 (r q.1 q.2)) (fun _ => Metric.isOpen_ball)
  change μ S_compl = 0
  rw [hcov, ← hs_eq]
  exact (measure_biUnion_null_iff hs_cnt).mpr fun q _ => hr_null q.1 q.2

/-- **Unconditional SNAG Forward-Cone Spectral Condition for the Reconstructed Field Theory:**
Directly from `S.spectral_support`, the SNAG momentum PVM of `reconstructedU S` is supported
entirely in `ClosedForwardCone` on all of `ReconstructedHilbert S`. -/
theorem reconstructed_spectral_condition :
    (snagCovariantMomentumPVM (reconstructedU S) (reconstructedU_trans_cont S)).E
      Spacetime.Wightman.ClosedForwardCone = 1 := by
  let U := reconstructedU S
  let hcont := reconstructedU_trans_cont S
  let P := snagCovariantMomentumPVM U hcont
  let E := P.E Spacetime.Wightman.ClosedForwardCone
  have hE_dom (v : ReconstructedHilbert S) (hv : v ∈ reconstructedDomain S) : E v = v := by
    rcases hv with ⟨x, rfl⟩
    have hμ0 := snagDiagMeasure_compl_eq_zero_of_borchers S x
    have hmeas_eq : (snagDiagMeasure U hcont (gnsEmbed S x)).real Spacetime.Wightman.ClosedForwardCone =
        ‖gnsEmbed S x‖ ^ 2 := by
      have htot := snagDiagMeasure_univ_real U hcont (gnsEmbed S x)
      have hunion : Spacetime.Wightman.ClosedForwardCone ∪ Spacetime.Wightman.ClosedForwardConeᶜ = Set.univ :=
        Set.union_compl_self _
      have hadd := measure_union disjoint_compl_right closedForwardCone_measurable.compl
        (μ := snagDiagMeasure U hcont (gnsEmbed S x))
      rw [hunion, hμ0, add_zero] at hadd
      rw [Measure.real, ← hadd]; exact htot
    have hinner : ⟪gnsEmbed S x, E (gnsEmbed S x)⟫_ℂ = ((‖gnsEmbed S x‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪gnsEmbed S x, snagProj U hcont Spacetime.Wightman.ClosedForwardCone (gnsEmbed S x)⟫_ℂ = _
      rw [inner_snagProj_self, hmeas_eq]
    have hnormE : ⟪E (gnsEmbed S x), E (gnsEmbed S x)⟫_ℂ = ⟪gnsEmbed S x, E (gnsEmbed S x)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, P.selfAdj closedForwardCone_measurable]
      have hid := congrArg (fun L : ReconstructedHilbert S →L[ℂ] ReconstructedHilbert S => L (gnsEmbed S x))
        (P.idem closedForwardCone_measurable)
      exact congrArg (fun w => ⟪gnsEmbed S x, w⟫_ℂ) hid
    have hsub0 : ⟪E (gnsEmbed S x) - gnsEmbed S x, E (gnsEmbed S x) - gnsEmbed S x⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hnormE,
        ← inner_conj_symm (E (gnsEmbed S x)) (gnsEmbed S x), hinner]
      have hself : ⟪gnsEmbed S x, gnsEmbed S x⟫_ℂ = ((‖gnsEmbed S x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hself, Complex.conj_ofReal]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub0)
  refine ContinuousLinearMap.ext fun ψ => ?_
  exact congrFun (Continuous.ext_on (reconstructedDomain_dense S) E.continuous continuous_id hE_dom) ψ

end SpectralProof

end
end SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
