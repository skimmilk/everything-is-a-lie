/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.JostSchroerTwoFieldDist

/-!
# 4D Jost–Schroer Stage 2: Vacuum Projection of `φ⁻(f) φ(g) Ω`

Proves that for a local Hermitian scalar `StandardWightmanField4D scalarSpinorRep H` with
translation-invariant vacuum uniqueness and 2-point distribution equal to the 4D free massive
Klein–Gordon 2-point distribution (`m > 0`), the negative-frequency field maps every 1-particle
state `φ(g) Ω` into the vacuum ray:

  `(F.field 0 (negFreqProj hm f) (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H) =`
  `  freeScalarW2 hm (conjTestFn f) g • F.Ω`

for all `f, g : TestFn4D` (`jost_schroer_negFreq_on_oneParticle`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

private lemma eq_zero_of_integral_unitBump_eq_zero {G : Momentum → ℂ}
    (hG_cont : Continuous G)
    (hG_zero : ∀ (r : ℝ) (hr : 0 < r), ∫ b : Momentum, unitBumpSchwartz 1 r hr ![b] * G b = 0) :
    G 0 = 0 := by
  by_contra hne
  set ε : ℝ := ‖G 0‖ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt ε hε
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hint_b : Integrable (fun b : Momentum => unitBumpSchwartz 1 r hr ![b]) volume :=
    (schwartzCompCLE fin1MomEquiv (unitBumpSchwartz 1 r hr)).integrable.congr
      (ae_of_all _ fun b => by
        change unitBumpSchwartz 1 r hr (fin1MomEquiv b) = _; congr 1; funext i; rw [Fin.eq_zero i]; rfl)
  have hint_one : ∫ b : Momentum, unitBumpSchwartz 1 r hr ![b] = 1 := by
    rw [← (MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).integral_comp'
      (g := fun b => unitBumpSchwartz 1 r hr ![b])]
    have hpt : (fun y : Fin 1 → Momentum =>
        unitBumpSchwartz 1 r hr ![(MeasurableEquiv.funUnique (Fin 1) Momentum) y]) =
        ⇑(unitBumpSchwartz 1 r hr) := by
      funext y; congr 1; funext i; rw [Fin.eq_zero i]; rfl
    rw [hpt]; exact integral_unitBumpSchwartz hr
  have hnorm_vec (b : Momentum) : ‖(![b] : Fin 1 → Momentum)‖ = ‖b‖ := by rw [Pi.norm_def]; simp
  have hint_bG : Integrable (fun b : Momentum => unitBumpSchwartz 1 r hr ![b] * G b) volume := by
    refine (hint_b.norm.const_mul (‖G 0‖ + ε)).mono'
      (hint_b.aestronglyMeasurable.mul hG_cont.aestronglyMeasurable) (ae_of_all _ fun b => ?_)
    by_cases hb : r ≤ ‖b‖
    · rw [unitBumpSchwartz_eq_zero_of_norm_ge hr (by rwa [hnorm_vec]), zero_mul, norm_zero]; positivity
    · push Not at hb
      rw [norm_mul, mul_comm]
      have hlt : ‖G b - G 0‖ < ε := by
        simpa [dist_eq_norm] using hnear (by rw [dist_zero_right]; exact hb.trans (half_lt_self hδ))
      have hGb : ‖G b‖ ≤ ‖G 0‖ + ε := by have := norm_sub_norm_le (G b) (G 0); linarith
      exact mul_le_mul_of_nonneg_right hGb (norm_nonneg _)
  have hdiff_eq : -G 0 = ∫ b : Momentum, unitBumpSchwartz 1 r hr ![b] * (G b - G 0) := by
    rw [show (fun b => unitBumpSchwartz 1 r hr ![b] * (G b - G 0)) =
        fun b => unitBumpSchwartz 1 r hr ![b] * G b - unitBumpSchwartz 1 r hr ![b] * G 0 from
          funext fun _ => mul_sub _ _ _,
      integral_sub hint_bG (hint_b.mul_const _), hG_zero r hr, integral_mul_const, hint_one,
      one_mul, zero_sub]
  have hnorm_le : ‖G 0‖ ≤ ε := by
    rw [← norm_neg, hdiff_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((Complex.reCLM.integrable_comp hint_b).mul_const ε) (ae_of_all _ fun b => ?_)).trans_eq ?_
    · dsimp only; rw [norm_mul, unitBumpSchwartz_norm_eq_re hr]
      by_cases hb : r ≤ ‖b‖
      · rw [unitBumpSchwartz_eq_zero_of_norm_ge hr (by rwa [hnorm_vec])]; simp
      · push Not at hb
        have hlt : ‖G b - G 0‖ < ε := by
          simpa [dist_eq_norm] using hnear (by rw [dist_zero_right]; exact hb.trans (half_lt_self hδ))
        exact mul_le_mul_of_nonneg_left hlt.le (unitBumpSchwartz_re_nonneg hr _)
    · rw [integral_mul_const]
      have hre : ∫ b : Momentum, (unitBumpSchwartz 1 r hr ![b]).re = 1 := by
        have := congrArg Complex.re hint_one
        rwa [Complex.one_re, ← Complex.reCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_b] at this
      simp only [Complex.reCLM_apply]; rw [hre, one_mul]
  dsimp only [ε] at hnorm_le; linarith [norm_pos_iff.mpr hne]

private lemma translation_invariant_of_snag_vanish_away_from_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ) (v : H)
    (hvan : ∀ h : TestFn4D, HasCompactSupport (⇑(minkF1 h)) → (0 : Momentum) ∉ tsupport (⇑(minkF1 h)) →
      ∫ a : Momentum, h a * ⟪v, U (poincareTrans a) v⟫_ℂ = 0) :
    ∀ a : Momentum, U (poincareTrans a) v = v := by
  let μ := snagDiagMeasure U hcont v
  have hμ_int_zero (ψ : TestFn4D) (hψ_c : HasCompactSupport (⇑ψ)) (h0_not : (0 : Momentum) ∉ tsupport (⇑ψ)) :
      ∫ p : Momentum, ψ p ∂μ = 0 := by
    let h : TestFn4D := minkF1.symm ψ
    have hh_eq : minkF1 h = ψ := ContinuousLinearEquiv.apply_symm_apply minkF1 ψ
    have hG_int : Integrable (fun z : Momentum × Momentum =>
        h z.1 * Complex.exp (I * (minkDot z.2 z.1 : ℂ))) (volume.prod μ) := by
      have hcont_exp : Continuous fun z : Momentum × Momentum => Complex.exp (I * (minkDot z.2 z.1 : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by unfold minkDot; fun_prop)))
      exact (h.integrable.norm.mul_prod (integrable_const (1 : ℝ))).mono'
        ((h.continuous.comp continuous_fst).aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable)
        (ae_of_all _ fun z => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hswap : ∫ p : Momentum, ψ p ∂μ = ∫ a : Momentum, h a * ⟪v, U (poincareTrans a) v⟫_ℂ := by
      calc ∫ p : Momentum, ψ p ∂μ
          = ∫ p : Momentum, (∫ a : Momentum, h a * Complex.exp (I * (minkDot p a : ℂ))) ∂μ := by
              refine integral_congr_ae (ae_of_all _ fun p => ?_)
              rw [← hh_eq, minkF1_apply]; unfold fourier4D
              exact integral_congr_ae (ae_of_all _ fun a => mul_comm _ _)
        _ = ∫ a : Momentum, (∫ p : Momentum, h a * Complex.exp (I * (minkDot p a : ℂ)) ∂μ) :=
              (MeasureTheory.integral_integral_swap hG_int).symm
        _ = ∫ a : Momentum, h a * ⟪v, U (poincareTrans a) v⟫_ℂ := by
              refine integral_congr_ae (ae_of_all _ fun a => ?_)
              dsimp only; rw [snagDiagMeasure_fourier U hcont v a, ← integral_const_mul]
              exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; congr 3; simp [minkDot]; ring)
    rw [hswap]; exact hvan h (hh_eq.symm ▸ hψ_c) (hh_eq.symm ▸ h0_not)
  have hμ_ne_zero : μ { p : Momentum | p ≠ 0 } = 0 := by
    let S (n : ℕ) : Set Momentum :=
      { p : Momentum | (((n : ℝ) + 1) ^ 2)⁻¹ ≤ p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ∧
        p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ ((n : ℝ) + 1) ^ 2 }
    have hcov : { p : Momentum | p ≠ 0 } ⊆ ⋃ n : ℕ, S n := by
      intro p hp
      have hs_pos : 0 < p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
        by_contra hle; push Not at hle
        have hsum : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 0 := le_antisymm hle (by positivity)
        have h0 : p 0 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]) (sq_nonneg _))
        have h1 : p 1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 0), sq_nonneg (p 2), sq_nonneg (p 3)]) (sq_nonneg _))
        have h2 : p 2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 3)]) (sq_nonneg _))
        have h3 : p 3 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]) (sq_nonneg _))
        exact hp (funext fun μ => by fin_cases μ <;> simp [h0, h1, h2, h3])
      obtain ⟨n, hn⟩ := exists_nat_gt (max (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)
        (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)⁻¹)
      refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
      · have hgt : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)⁻¹ < ((n : ℝ) + 1) ^ 2 := by
          have h1 : (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)⁻¹ < (n : ℝ) := (le_max_right _ _).trans_lt hn
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact (inv_le_comm₀ hs_pos (show (0 : ℝ) < ((n : ℝ) + 1) ^ 2 by positivity)).mp hgt.le
      · have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 < (n : ℝ) := (le_max_left _ _).trans_lt hn
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine measure_mono_null hcov (measure_iUnion_null fun n => ?_)
    have hψ := hμ_int_zero (annulusBumpSchwartz n) (hasCompactSupport_annulusBumpSchwartz n)
      (zero_notMem_tsupport_annulusBumpSchwartz n)
    have hint_c : Integrable (fun p : Momentum => annulusBumpSchwartz n p) μ :=
      Integrable.of_bound (annulusBumpSchwartz n).continuous.aestronglyMeasurable
        (SchwartzMap.seminorm ℂ 0 0 (annulusBumpSchwartz n))
        (ae_of_all _ fun p => SchwartzMap.norm_le_seminorm ℂ (annulusBumpSchwartz n) p)
    have hre0 : ∫ p : Momentum, (annulusBumpSchwartz n p).re ∂μ = 0 := by
      have := congrArg Complex.re hψ
      rwa [Complex.zero_re, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c] at this
    have hae0 := (integral_eq_zero_iff_of_nonneg (annulusBump_re_nonneg n)
      (Complex.reCLM.integrable_comp hint_c)).mp hre0
    exact measure_mono_null (fun p hp => by
      change (annulusBumpSchwartz n p).re ≠ 0
      rw [annulusBump_eq_one_on_shell n hp.1 hp.2, Complex.one_re]; exact one_ne_zero) hae0
  intro a
  have hinner : ⟪v, U (poincareTrans a) v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [snagDiagMeasure_fourier U hcont v a]
    have h0 : ⟪v, v⟫_ℂ = ∫ p : Momentum, (1 : ℂ) ∂μ := by
      simpa [poincareTrans_zero, map_one, minkDot] using snagDiagMeasure_fourier U hcont v 0
    rw [h0]; refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr hμ_ne_zero] with p hp
    have hp0 : p = 0 := by simpa using hp
    rw [hp0]; simp [minkDot]
  have hsq : ‖U (poincareTrans a) v - v‖ ^ 2 = 0 := by
    have h1 : (⟪U (poincareTrans a) v - v, U (poincareTrans a) v - v⟫_ℂ).re = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, ← inner_conj_symm (U (poincareTrans a) v) v,
        hinner, (U (poincareTrans a)).inner_map_map]
      simp [inner_self_eq_norm_sq_to_K]
    simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

private lemma jost_schroer_negFreq_on_oneParticle_compact {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F)
    {f g : TestFn4D} (hf_c : HasCompactSupport (⇑(minkF1 f)))
    (hg_c : HasCompactSupport (⇑(minkF1 g))) :
    (F.field 0 (negFreqProj hm f) (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H) =
      freeScalarW2 hm (conjTestFn f) g • F.Ω := by
  let fNeg : TestFn4D := negFreqProj hm f
  let gPos : TestFn4D := posFreqProj hm g
  have hg_split : F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩ = F.field 0 gPos ⟨F.Ω, F.Ω_mem_domain⟩ := by
    rw [jost_schroer_freq_split hm hHerm hloc hW2 g, jost_schroer_negFreq_vac hm hHerm hW2 g, add_zero]
  let v : F.domain := F.field 0 fNeg (F.field 0 gPos ⟨F.Ω, F.Ω_mem_domain⟩)
  suffices hv_eq : (v : H) = freeScalarW2 hm (conjTestFn f) g • F.Ω by
    rw [hg_split]; exact hv_eq
  let S_hat : SchwartzConfig 2 →L[ℂ] ℂ :=
    (twoFieldDistHat F v).comp (schwartzCompCLE totalMomEquiv).toContinuousLinearMap
  let A : SchwartzConfig 2 := nPointMinkFourierPosCLE 2 (prodSchwartz ![fNeg, gPos])
  let B : SchwartzConfig 2 := schwartzCompCLE totalMomEquiv.symm A
  have hA_apply (pq : Fin 2 → Momentum) : A pq = minkF1 fNeg (pq 0) * minkF1 gPos (pq 1) := by
    change nPointMinkFourierPosCLE 2 (prodSchwartz ![fNeg, gPos]) pq = _
    rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz, Fin.prod_univ_two]
    simp [minkFourierPos_eq_fourier4D, minkF1_apply]
  have hA_comp : HasCompactSupport (⇑A) := by
    have hK : IsCompact { pq : Fin 2 → Momentum | pq 0 ∈ tsupport (⇑(minkF1 f)) ∧ pq 1 ∈ tsupport (⇑(minkF1 g)) } := by
      have heq : { pq : Fin 2 → Momentum | pq 0 ∈ tsupport (⇑(minkF1 f)) ∧ pq 1 ∈ tsupport (⇑(minkF1 g)) } =
          Set.univ.pi (fun i : Fin 2 => if i = 0 then tsupport (⇑(minkF1 f)) else tsupport (⇑(minkF1 g))) := by
        ext pq; simp [Fin.forall_fin_two]
      rw [heq]; exact isCompact_univ_pi fun i => by fin_cases i <;> [exact hf_c.isCompact; exact hg_c.isCompact]
    refine HasCompactSupport.of_support_subset_isCompact hK fun pq hpq => ?_
    rw [Function.mem_support, hA_apply, minkF1_negFreqProj, minkF1_posFreqProj] at hpq
    exact ⟨subset_closure fun h0 => hpq (by simp [h0]), subset_closure fun h0 => hpq (by simp [h0])⟩
  have hvan_h : ∀ h : TestFn4D, HasCompactSupport (⇑(minkF1 h)) → (0 : Momentum) ∉ tsupport (⇑(minkF1 h)) →
      ∫ a : Momentum, h a * ⟪(v : H), F.U (poincareTrans a) (v : H)⟫_ℂ = 0 := by
    intro h hh_c h0_not
    let D : (Fin 2 → Momentum) → ℝ := fun pq => (m ^ 2 - minkNormSq (pq 0)) ^ 2 + (m ^ 2 - minkNormSq (pq 1)) ^ 2
    have hD_cd : ContDiff ℝ (⊤ : ℕ∞) D :=
      ((contDiff_const.sub (contDiff_minkNormSq.comp (contDiff_apply ℝ Momentum (0 : Fin 2)))).pow 2).add
        ((contDiff_const.sub (contDiff_minkNormSq.comp (contDiff_apply ℝ Momentum (1 : Fin 2)))).pow 2)
    let K : Set (Fin 2 → Momentum) :=
      tsupport (⇑A) ∩ { pq | pq 0 + pq 1 ∈ tsupport (⇑(minkF1 h)) } ∩
        { pq | pq 0 + pq 1 ∈ Spacetime.WightmanTube.ClosedForwardCone }
    have hK_comp : IsCompact K := by
      have hc1 : IsClosed { pq : Fin 2 → Momentum | pq 0 + pq 1 ∈ tsupport (⇑(minkF1 h)) } :=
        isClosed_closure.preimage ((continuous_apply 0).add (continuous_apply 1))
      have hc2 : IsClosed { pq : Fin 2 → Momentum | pq 0 + pq 1 ∈ Spacetime.WightmanTube.ClosedForwardCone } := by
        have hcone_cl : IsClosed Spacetime.WightmanTube.ClosedForwardCone := by
          have : Spacetime.WightmanTube.ClosedForwardCone =
              { p : Momentum | 0 ≤ p 0 } ∩ { p : Momentum | 0 ≤ minkNormSq p } := by
            ext p; simp [Spacetime.WightmanTube.ClosedForwardCone, minkowskiQuad, minkNormSq_eq]
          rw [this]
          exact (isClosed_le continuous_const (continuous_apply 0)).inter
            (isClosed_le continuous_const contDiff_minkNormSq.continuous)
        exact hcone_cl.preimage ((continuous_apply 0).add (continuous_apply 1))
      exact (hA_comp.isCompact.inter_right hc1).inter_right hc2
    have hD_pos_on_K : ∀ pq ∈ K, 0 < D pq := by
      rintro pq ⟨⟨hpqA, hpqh⟩, hpqc⟩
      have hp0_neg : pq 0 0 ≤ -(m / 4) := by
        by_contra hgt; push Not at hgt
        have hev : ∀ xy ∈ { xy : Fin 2 → Momentum | -(m / 4) < xy 0 0 }, A xy = 0 := fun xy (hxy : -(m / 4) < xy 0 0) => by
          rw [hA_apply, minkF1_negFreqProj, etaNeg_eq_zero hm hxy.le]; simp
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.eventually_of_mem ((isOpen_lt continuous_const ((continuous_apply 0).comp (continuous_apply 0))).mem_nhds hgt) hev)) hpqA
      have hq0_pos : m / 4 ≤ pq 1 0 := by
        by_contra hlt; push Not at hlt
        have hev : ∀ xy ∈ { xy : Fin 2 → Momentum | xy 1 0 < m / 4 }, A xy = 0 := fun xy (hxy : xy 1 0 < m / 4) => by
          rw [hA_apply, minkF1_posFreqProj, etaPos_eq_zero hm hxy.le]; simp
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.eventually_of_mem ((isOpen_lt ((continuous_apply 0).comp (continuous_apply 1)) continuous_const).mem_nhds hlt) hev)) hpqA
      have hne0 : pq 0 + pq 1 ≠ 0 := fun h0 => h0_not (h0 ▸ hpqh)
      by_contra hle; push Not at hle
      have hD0 : D pq = 0 := le_antisymm hle (by dsimp only [D]; positivity)
      have hp_sq : minkNormSq (pq 0) = m ^ 2 := by
        have hsq0 : (m ^ 2 - minkNormSq (pq 0)) ^ 2 = 0 :=
          le_antisymm (by dsimp only [D] at hD0; linarith [sq_nonneg (m ^ 2 - minkNormSq (pq 1))]) (sq_nonneg _)
        linarith [sq_eq_zero_iff.mp hsq0]
      have hq_sq : minkNormSq (pq 1) = m ^ 2 := by
        have hsq1 : (m ^ 2 - minkNormSq (pq 1)) ^ 2 = 0 :=
          le_antisymm (by dsimp only [D] at hD0; linarith [sq_nonneg (m ^ 2 - minkNormSq (pq 0))]) (sq_nonneg _)
        linarith [sq_eq_zero_iff.mp hsq1]
      exact hne0 (eq_zero_of_neg_pos_shell_add_mem_cone hm hp_sq (by linarith) hq_sq (by linarith) hpqc)
    obtain ⟨δ, hδ_pos, hD_ge⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ pq ∈ K, 2 * δ ^ 2 ≤ D pq := by
      rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
      · exact ⟨1, one_pos, fun _ hpq => (hK_emp ▸ hpq).elim⟩
      · obtain ⟨pq₀, hpq₀_mem, hpq₀_min⟩ := hK_comp.exists_isMinOn hK_ne hD_cd.continuous.continuousOn
        have hpos : 0 < D pq₀ := hD_pos_on_K pq₀ hpq₀_mem
        refine ⟨Real.sqrt (D pq₀ / 2), Real.sqrt_pos.mpr (by positivity), fun pq hpq => ?_⟩
        have hmin : D pq₀ ≤ D pq := hpq₀_min hpq
        rw [Real.sq_sqrt (by positivity)]; linarith
    have hD_temp : Function.HasTemperateGrowth D := by
      have h0 : Function.HasTemperateGrowth (fun pq : Fin 2 → Momentum => m ^ 2 - minkNormSq (pq 0)) :=
        Complex.reCLM.hasTemperateGrowth.comp (hasTemperateGrowth_kgMult m 0)
      have h1 : Function.HasTemperateGrowth (fun pq : Fin 2 → Momentum => m ^ 2 - minkNormSq (pq 1)) :=
        Complex.reCLM.hasTemperateGrowth.comp (hasTemperateGrowth_kgMult m 1)
      exact (h0.pow 2).add (h1.pow 2)
    have hD_div : Function.HasTemperateGrowth (fun pq : Fin 2 → Momentum => D pq / δ ^ 2) := by
      rw [show (fun pq : Fin 2 → Momentum => D pq / δ ^ 2) = fun pq => D pq * (δ ^ 2)⁻¹ from
        funext fun _ => div_eq_mul_inv _ _]
      exact hD_temp.mul (Function.HasTemperateGrowth.const (δ ^ 2)⁻¹)
    let χ : (Fin 2 → Momentum) → ℂ := fun pq => ((Real.smoothTransition (2 - D pq / δ ^ 2) : ℝ) : ℂ)
    have hχ_temp : Function.HasTemperateGrowth χ :=
      Function.Complex.hasTemperateGrowth_ofReal.comp
        (hasTemperateGrowth_smoothTransition.comp ((Function.HasTemperateGrowth.const 2).sub hD_div))
    have hS_zero_r : ∀ (r : ℝ) (hr : 0 < r),
        ∫ ab : Fin 2 → Momentum, prodSchwartz ![h, schwartzCompCLE fin1MomEquiv (unitBumpSchwartz 1 r hr)] ab *
          S_hat (modulateSchwartz B ab) = 0 := by
      intro r hr
      let br : TestFn4D := schwartzCompCLE fin1MomEquiv (unitBumpSchwartz 1 r hr)
      rw [integral_schwartz_mul_apply_modulateSchwartz S_hat B (prodSchwartz ![h, br])]
      let Φ_r : SchwartzConfig 2 := schwartzCompCLE totalMomEquiv
        (SchwartzMap.smulLeftCLM ℂ (⇑(nPointMinkFourierPosCLE 2 (prodSchwartz ![h, br]))) B)
      change twoFieldDistHat F v Φ_r = 0
      have hΦr_eq (pq : Fin 2 → Momentum) : Φ_r pq = minkF1 h (pq 0 + pq 1) * minkF1 br (pq 1) * A pq := by
        dsimp only [Φ_r, B]
        rw [schwartzCompCLE_apply,
          SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE 2 (prodSchwartz ![h, br])).hasTemperateGrowth,
          smul_eq_mul, schwartzCompCLE_apply, ContinuousLinearEquiv.symm_apply_apply, totalMomEquiv_apply,
          nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz, Fin.prod_univ_two]
        simp [minkFourierPos_eq_fourier4D, minkF1_apply]
      have hΦr_comp : HasCompactSupport (⇑Φ_r) :=
        HasCompactSupport.of_support_subset_isCompact hA_comp.isCompact fun pq hpq =>
          subset_closure fun h0 => hpq (by rw [hΦr_eq pq, h0, mul_zero])
      let Φ₁ : SchwartzConfig 2 := SchwartzMap.smulLeftCLM ℂ χ Φ_r
      let Φ₂ : SchwartzConfig 2 := Φ_r - Φ₁
      have hΦ₁_comp : HasCompactSupport (⇑Φ₁) :=
        HasCompactSupport.of_support_subset_isCompact hΦr_comp.isCompact fun pq hpq =>
          subset_closure fun h0 => hpq (by
            rw [SchwartzMap.smulLeftCLM_apply_apply hχ_temp, h0, smul_zero])
      have hΦ₁_van : ∀ pq : Fin 2 → Momentum, pq 0 + pq 1 ∈ Spacetime.WightmanTube.ClosedForwardCone → Φ₁ pq = 0 := by
        intro pq hpqc
        rw [SchwartzMap.smulLeftCLM_apply_apply hχ_temp, smul_eq_mul]
        by_cases hpqA : pq ∈ tsupport (⇑A)
        · by_cases hpqh : pq 0 + pq 1 ∈ tsupport (⇑(minkF1 h))
          · have hdiv : 2 ≤ D pq / δ ^ 2 := (le_div_iff₀ (pow_pos hδ_pos 2)).mpr (hD_ge pq ⟨⟨hpqA, hpqh⟩, hpqc⟩)
            have hχ0 : χ pq = 0 := by dsimp only [χ]; rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; rfl
            rw [hχ0, zero_mul]
          · have hh0 : minkF1 h (pq 0 + pq 1) = 0 := by_contra fun hne => hpqh (subset_closure hne)
            rw [hΦr_eq pq, hh0, zero_mul, zero_mul, mul_zero]
        · have hA0 : A pq = 0 := by_contra fun hne => hpqA (subset_closure hne)
          rw [hΦr_eq pq, hA0, mul_zero, mul_zero]
      have h1 : twoFieldDistHat F v Φ₁ = 0 := twoFieldDistHat_eq_zero_of_totalMom_vanish F v hΦ₁_comp hΦ₁_van
      have hΦ₂_comp : HasCompactSupport (⇑Φ₂) :=
        HasCompactSupport.of_support_subset_isCompact hΦr_comp.isCompact fun pq hpq =>
          subset_closure fun h0 => hpq (by
            dsimp only [Φ₂, Φ₁]; rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply hχ_temp, smul_eq_mul, h0, mul_zero, sub_zero])
      have hD_ne_on_Φ₂ : ∀ pq ∈ tsupport (⇑Φ₂), ((D pq : ℝ) : ℂ) ≠ 0 := by
        intro pq hpq
        have hD_ge_δ : δ ^ 2 ≤ D pq := by
          by_contra hlt; push Not at hlt
          have hev : ∀ xy ∈ { xy : Fin 2 → Momentum | D xy < δ ^ 2 }, Φ₂ xy = 0 := fun xy (hxy : D xy < δ ^ 2) => by
            have hdiv : D xy / δ ^ 2 < 1 := (div_lt_one (pow_pos hδ_pos 2)).mpr hxy
            have hχ1 : χ xy = 1 := by dsimp only [χ]; rw [Real.smoothTransition.one_of_one_le (by linarith)]; rfl
            dsimp only [Φ₂, Φ₁]; rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply hχ_temp, smul_eq_mul, hχ1, one_mul, sub_self]
          exact (notMem_tsupport_iff_eventuallyEq.mpr
            (Filter.eventually_of_mem ((isOpen_lt hD_cd.continuous continuous_const).mem_nhds hlt) hev)) hpq
        exact Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (pow_pos hδ_pos 2) hD_ge_δ).ne'
      let Q : SchwartzConfig 2 := divCompactSchwartzOnSupport Φ₂ hΦ₂_comp (fun pq => (D pq : ℂ))
        (Complex.ofRealCLM.contDiff.comp hD_cd) hD_ne_on_Φ₂
      let M₀ : SchwartzConfig 2 := SchwartzMap.smulLeftCLM ℂ
        (fun pq : Fin 2 → Momentum => ((m ^ 2 - minkNormSq (pq 0) : ℝ) : ℂ)) Q
      let M₁ : SchwartzConfig 2 := SchwartzMap.smulLeftCLM ℂ
        (fun pq : Fin 2 → Momentum => ((m ^ 2 - minkNormSq (pq 1) : ℝ) : ℂ)) Q
      have hΦ₂_split : Φ₂ =
          SchwartzMap.smulLeftCLM ℂ (fun pq : Fin 2 → Momentum => ((m ^ 2 - minkNormSq (pq 0) : ℝ) : ℂ)) M₀ +
          SchwartzMap.smulLeftCLM ℂ (fun pq : Fin 2 → Momentum => ((m ^ 2 - minkNormSq (pq 1) : ℝ) : ℂ)) M₁ := by
        ext pq
        simp only [add_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_kgMult m 0),
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_kgMult m 1), M₀, M₁, smul_eq_mul]
        have hmul := mul_divCompactSchwartzOnSupport Φ₂ hΦ₂_comp (fun pq => (D pq : ℂ))
          (Complex.ofRealCLM.contDiff.comp hD_cd) hD_ne_on_Φ₂ pq
        rw [← hmul]; dsimp only [D, Q]; push_cast; ring
      have h2 : twoFieldDistHat F v Φ₂ = 0 := by
        rw [hΦ₂_split, map_add, twoFieldDistHat_mul_kg F hm hHerm hloc hW2 v 0 M₀,
          twoFieldDistHat_mul_kg F hm hHerm hloc hW2 v 1 M₁, add_zero]
      rw [show Φ_r = Φ₁ + Φ₂ from (add_sub_cancel Φ₁ Φ_r).symm, map_add, h1, h2, add_zero]
    let G : Momentum → ℂ := fun b => ∫ a : Momentum, h a * S_hat (modulateSchwartz B ![a, b])
    obtain ⟨C_S, N_S, hCS_nn, hCS_bd⟩ := apply_modulate_poly_bound S_hat B
    have hh_pow_int : Integrable (fun a : Momentum => (1 + ‖a‖) ^ N_S * ‖h a‖) volume := by
      have hpow_i : Integrable (fun a : Momentum => ‖a‖ ^ N_S * ‖h a‖) volume := by
        have h1 := schwartz_config_integrable_pow_mul (schwartzCompCLE fin1MomEquiv.symm h) N_S
        have h2 := (measurePreserving_fin1MomEquiv.integrable_comp_emb
          fin1MomEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr h1
        refine h2.congr (ae_of_all _ fun a => ?_)
        change ‖fin1MomEquiv a‖ ^ N_S * ‖h a‖ = ‖a‖ ^ N_S * ‖h a‖
        rw [show ‖fin1MomEquiv a‖ = ‖a‖ by rw [Pi.norm_def]; simp [fin1MomEquiv]]
      refine ((h.integrable.norm.add hpow_i).const_mul ((2 : ℝ) ^ N_S)).mono'
        (((continuous_const.add continuous_norm).pow N_S).mul h.continuous.norm).aestronglyMeasurable
        (ae_of_all _ fun a => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h2 : (1 + ‖a‖) ^ N_S ≤ (2 : ℝ) ^ N_S * (1 + ‖a‖ ^ N_S) := by
        rcases le_total 1 ‖a‖ with hle | hle
        · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖a‖ ≤ 2 * ‖a‖) N_S).trans_eq (mul_pow 2 _ N_S)
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N_S]
        · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖a‖ ≤ 2) N_S
          nlinarith [pow_nonneg (norm_nonneg a) N_S, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N_S]
      dsimp only [Pi.add_apply]; nlinarith [norm_nonneg (h a)]
    have hG_cont : Continuous G := by
      have hS_pair : Continuous fun p : Momentum × Momentum => S_hat (modulateSchwartz B ![p.1, p.2]) :=
        (continuous_apply_modulateSchwartz S_hat B).comp
          (continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd])
      rw [continuous_iff_continuousAt]; intro b₀
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun a => (C_S * (2 + ‖b₀‖) ^ N_S) * ((1 + ‖a‖) ^ N_S * ‖h a‖))
        (Eventually.of_forall fun b =>
          (h.continuous.mul (hS_pair.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds b₀ one_pos) fun b (hb : dist b b₀ < 1) =>
          ae_of_all _ fun a => by
            rw [norm_mul]
            have hnorm : ‖(![a, b] : Fin 2 → Momentum)‖ ≤ ‖a‖ + ‖b‖ :=
              (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))).mpr fun i => by
                fin_cases i <;> simp [norm_nonneg]
            have hb_le : ‖b‖ ≤ 1 + ‖b₀‖ := by
              have := norm_sub_norm_le b b₀; rw [dist_eq_norm] at hb; linarith
            have h1 : 1 + ‖(![a, b] : Fin 2 → Momentum)‖ ≤ (1 + ‖a‖) * (2 + ‖b₀‖) := by
              nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg b₀]
            have hpow : (1 + ‖(![a, b] : Fin 2 → Momentum)‖) ^ N_S ≤ (1 + ‖a‖) ^ N_S * (2 + ‖b₀‖) ^ N_S :=
              (pow_le_pow_left₀ (by positivity) h1 N_S).trans_eq (mul_pow _ _ N_S)
            calc ‖h a‖ * ‖S_hat (modulateSchwartz B ![a, b])‖
                ≤ ‖h a‖ * (C_S * (1 + ‖(![a, b] : Fin 2 → Momentum)‖) ^ N_S) :=
                  mul_le_mul_of_nonneg_left (hCS_bd ![a, b]) (norm_nonneg _)
              _ ≤ ‖h a‖ * (C_S * ((1 + ‖a‖) ^ N_S * (2 + ‖b₀‖) ^ N_S)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hCS_nn) (norm_nonneg _)
              _ = _ := by ring)
        (hh_pow_int.const_mul _)
        (ae_of_all _ fun a =>
          (continuous_const.mul (hS_pair.comp (continuous_const.prodMk continuous_id))).continuousAt)
    have hG_bump_zero (r : ℝ) (hr : 0 < r) : ∫ b : Momentum, unitBumpSchwartz 1 r hr ![b] * G b = 0 := by
      let br : TestFn4D := schwartzCompCLE fin1MomEquiv (unitBumpSchwartz 1 r hr)
      have hprod_eq (a b : Momentum) : prodSchwartz ![h, br] ![a, b] = h a * br b := by
        change ∏ i : Fin 2, (![h, br] : Fin 2 → TestFn4D) i ((![a, b] : Fin 2 → Momentum) i) = _
        rw [Fin.prod_univ_two]; rfl
      let e : (Fin 2 → Momentum) ≃ᵐ Momentum × (Fin 1 → Momentum) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Momentum) 0
      have hmp : MeasurePreserving e.symm
          ((volume : Measure Momentum).prod (volume : Measure (Fin 1 → Momentum)))
          (volume : Measure (Fin 2 → Momentum)) := by
        rw [volume_pi, volume_pi]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => (volume : Measure Momentum)) 0).symm
      have hF_int : Integrable (fun ab : Fin 2 → Momentum =>
          prodSchwartz ![h, br] ab * S_hat (modulateSchwartz B ab)) volume := by
        have h1 : Integrable (fun ab : Fin 2 → Momentum =>
            (C_S * (2 : ℝ) ^ N_S) * (‖prodSchwartz ![h, br] ab‖ + ‖ab‖ ^ N_S * ‖prodSchwartz ![h, br] ab‖)) volume :=
          ((schwartz_config_integrable _).norm.add (schwartz_config_integrable_pow_mul _ N_S)).const_mul _
        refine h1.mono' ((prodSchwartz ![h, br]).continuous.mul (continuous_apply_modulateSchwartz S_hat B)).aestronglyMeasurable
          (ae_of_all _ fun ab => ?_)
        rw [norm_mul]
        have h2 : (1 + ‖ab‖) ^ N_S ≤ (2 : ℝ) ^ N_S * (1 + ‖ab‖ ^ N_S) := by
          rcases le_total 1 ‖ab‖ with hle | hle
          · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ab‖ ≤ 2 * ‖ab‖) N_S).trans_eq (mul_pow 2 _ N_S)
            nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N_S]
          · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ab‖ ≤ 2) N_S
            nlinarith [pow_nonneg (norm_nonneg ab) N_S, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N_S]
        calc ‖prodSchwartz ![h, br] ab‖ * ‖S_hat (modulateSchwartz B ab)‖
            ≤ ‖prodSchwartz ![h, br] ab‖ * (C_S * (1 + ‖ab‖) ^ N_S) :=
              mul_le_mul_of_nonneg_left (hCS_bd ab) (norm_nonneg _)
          _ ≤ ‖prodSchwartz ![h, br] ab‖ * (C_S * ((2 : ℝ) ^ N_S * (1 + ‖ab‖ ^ N_S))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hCS_nn) (norm_nonneg _)
          _ = _ := by ring
      have h0 := hS_zero_r r hr
      rw [← hmp.integral_comp' (g := fun ab => prodSchwartz ![h, br] ab * S_hat (modulateSchwartz B ab))] at h0
      rw [MeasureTheory.integral_prod_symm (fun z => prodSchwartz ![h, br] (e.symm z) * S_hat (modulateSchwartz B (e.symm z)))
        ((hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int)] at h0
      rw [← (MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).integral_comp'
        (g := fun b => unitBumpSchwartz 1 r hr ![b] * G b), ← h0]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hbr_y : unitBumpSchwartz 1 r hr ![(MeasurableEquiv.funUnique (Fin 1) Momentum) y] = br (y 0) := by
        change unitBumpSchwartz 1 r hr ![y 0] = unitBumpSchwartz 1 r hr (fin1MomEquiv (y 0))
        congr 1; funext i; rw [Fin.eq_zero i]; rfl
      dsimp only; rw [hbr_y]; dsimp only [G]; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      have he_eq : e.symm (a, y) = ![a, y 0] := by funext i; fin_cases i <;> simp [e]
      dsimp only; rw [he_eq, hprod_eq, show (MeasurableEquiv.funUnique (Fin 1) Momentum) y = y 0 from rfl]; ring
    have hG0 : G 0 = 0 := eq_zero_of_integral_unitBump_eq_zero hG_cont hG_bump_zero
    rw [← hG0]; refine integral_congr_ae (ae_of_all _ fun a => ?_)
    dsimp only [S_hat, B, A]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      twoFieldDistHat_modulate_prod F v fNeg gPos a 0]
    have h0 : poincareTestAct (poincareTrans 0) gPos = gPos := by
      ext x; simp [poincareTestAct_apply, poincareTrans, sl2Act_one]
    rw [h0]
  have hv_inv : ∀ a : Momentum, F.U (poincareTrans a) (v : H) = (v : H) :=
    translation_invariant_of_snag_vanish_away_from_zero F.U F.U_trans_cont (v : H) hvan_h
  obtain ⟨c, hc⟩ := huniq (v : H) hv_inv
  have hc_eq : c = freeScalarW2 hm (conjTestFn f) g := by
    have h1 : ⟪F.Ω, (v : H)⟫_ℂ = c := by
      rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, F.Ω_norm]; simp
    have h2 : ⟪F.Ω, (v : H)⟫_ℂ = freeScalarW2 hm (conjTestFn f) g := by
      dsimp only [v]; rw [← hg_split, jost_schroer_twoPoint_eq hm hW2, freeScalarW2_negFreqProj_left]
    exact h1.symm.trans h2
  rw [hc, hc_eq]

/-- **Jost–Schroer Vacuum Projection of `φ⁻(f) φ(g) Ω` (All `f, g : TestFn4D`):**
For a local Hermitian scalar `StandardWightmanField4D` with unique translation-invariant vacuum
and 2-point distribution equal to the 4D free massive Klein–Gordon 2-point distribution (`m > 0`),
`φ(negFreqProj hm f) (φ(g) Ω) = freeScalarW2 hm (conjTestFn f) g • F.Ω` for all `f, g : TestFn4D`. -/
theorem jost_schroer_negFreq_on_oneParticle {m : ℝ} (hm : 0 < m) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H}
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (huniq : HasUniqueTranslationVacuum F) (f g : TestFn4D) :
    (F.field 0 (negFreqProj hm f) (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H) =
      freeScalarW2 hm (conjTestFn f) g • F.Ω := by
  have hstep1 : ∀ f₁ g₁ : TestFn4D, HasCompactSupport (⇑(minkF1 g₁)) →
      (F.field 0 (negFreqProj hm f₁) (F.field 0 g₁ ⟨F.Ω, F.Ω_mem_domain⟩) : H) =
        freeScalarW2 hm (conjTestFn f₁) g₁ • F.Ω := by
    intro f₁ g₁ hg₁
    refine sub_eq_zero.mp (eq_zero_of_inner_domain_eq_zero F fun χ => ?_)
    rw [inner_sub_right, sub_eq_zero]
    have hc1 : Continuous fun u : TestFn4D =>
        ⟪(χ : H), (F.field 0 (negFreqProj hm (minkF1.symm u)) (F.field 0 g₁ ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ :=
      (F.field_weak_continuous 0 χ _).comp ((negFreqProj hm).continuous.comp minkF1.symm.continuous)
    have hc2 : Continuous fun u : TestFn4D =>
        ⟪(χ : H), freeScalarW2 hm (conjTestFn (minkF1.symm u)) g₁ • F.Ω⟫_ℂ := by
      have heq : (fun u : TestFn4D => ⟪(χ : H), freeScalarW2 hm (conjTestFn (minkF1.symm u)) g₁ • F.Ω⟫_ℂ) =
          fun u => ⟪F.Ω, (F.field 0 (minkF1.symm u) (F.field 0 g₁ ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ *
            ⟪(χ : H), F.Ω⟫_ℂ := funext fun u => by
        rw [inner_smul_right, ← jost_schroer_twoPoint_eq hm hW2]
      rw [heq]
      exact ((F.field_weak_continuous 0 ⟨F.Ω, F.Ω_mem_domain⟩ _).comp minkF1.symm.continuous).mul continuous_const
    have hval := congr_fun (Continuous.ext_on dense_hasCompactSupport_testFn4D hc1 hc2 fun u hu => by
      rw [jost_schroer_negFreq_on_oneParticle_compact hm hHerm hloc hW2 huniq
        (by rwa [ContinuousLinearEquiv.apply_symm_apply]) hg₁]) (minkF1 f₁)
    simpa [ContinuousLinearEquiv.symm_apply_apply] using hval
  refine sub_eq_zero.mp (eq_zero_of_inner_domain_eq_zero F fun χ => ?_)
  rw [inner_sub_right, sub_eq_zero]
  have hc1 : Continuous fun u : TestFn4D =>
      ⟪(χ : H), (F.field 0 (negFreqProj hm f) (F.field 0 (minkF1.symm u) ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ := by
    have heq : (fun u : TestFn4D =>
        ⟪(χ : H), (F.field 0 (negFreqProj hm f) (F.field 0 (minkF1.symm u) ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ) =
        fun u => ⟪(F.fieldAdj 0 (conjTestFn (negFreqProj hm f)) χ : H),
          (F.field 0 (minkF1.symm u) ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := funext fun u => by
      rw [← inner_conj_symm, F.field_adj_inner 0 (negFreqProj hm f), inner_conj_symm]
    rw [heq]; exact (F.field_weak_continuous 0 _ ⟨F.Ω, F.Ω_mem_domain⟩).comp minkF1.symm.continuous
  have hc2 : Continuous fun u : TestFn4D =>
      ⟪(χ : H), freeScalarW2 hm (conjTestFn f) (minkF1.symm u) • F.Ω⟫_ℂ := by
    have heq : (fun u : TestFn4D => ⟪(χ : H), freeScalarW2 hm (conjTestFn f) (minkF1.symm u) • F.Ω⟫_ℂ) =
        fun u => ⟪(F.fieldAdj 0 (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ : H),
          (F.field 0 (minkF1.symm u) ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ * ⟪(χ : H), F.Ω⟫_ℂ := funext fun u => by
      rw [inner_smul_right, ← jost_schroer_twoPoint_eq hm hW2, ← inner_conj_symm]
      have hadj := F.field_adj_inner 0 f (F.field 0 (minkF1.symm u) ⟨F.Ω, F.Ω_mem_domain⟩) ⟨F.Ω, F.Ω_mem_domain⟩
      rw [hadj, inner_conj_symm]
    rw [heq]
    exact ((F.field_weak_continuous 0 _ ⟨F.Ω, F.Ω_mem_domain⟩).comp minkF1.symm.continuous).mul continuous_const
  have hval := congr_fun (Continuous.ext_on dense_hasCompactSupport_testFn4D hc1 hc2 fun u hu => by
    rw [hstep1 f (minkF1.symm u) (by rwa [ContinuousLinearEquiv.apply_symm_apply])]) (minkF1 g)
  simpa [ContinuousLinearEquiv.symm_apply_apply] using hval

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
