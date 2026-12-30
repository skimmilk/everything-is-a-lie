/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1BoxReflection

/-!
# Finite-Box & Infinite-Volume Site-Plane OS Reflection Positivity for 4D `U(1)` Villain (`∀ β > 0`)

Establishes exact finite-box (`u1_villain_box_sitePlane_reflection_positivity`) and infinite-volume
(`u1BulkState_sitePlane_reflection_positive`) **site-plane Osterwalder–Schrader reflection
positivity across `t = 0`** as well as exact site-plane reflection invariance
(`u1BulkWilson_sitePlane_reflect`) for 4D compact `U(1)` Villain lattice gauge theory for
**EVERY `β > 0`**.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo

noncomputable section

section FiniteBoxRP

variable {L : Fin 4 → ℕ} {T : ℕ} (hL3 : L 3 = 2 * T + 1)


private def boxLinkSplitEquiv :
    BoxCell L 1 ≃ MidBoxLink L T ⊕ (PosBoxLink L T ⊕ PosBoxLink L T) where
  toFun e :=
    if h0 : isMidBoxCell T e then Sum.inl ⟨e, h0⟩
    else if hp : isPosBoxCell T e then Sum.inr (Sum.inl ⟨e, hp⟩)
    else
      have hn : isNegBoxCell T e := by
        simp only [isMidBoxCell, isPosBoxCell, isNegBoxCell] at h0 hp ⊢
        by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> [simp_all; (simp_all; omega)]
      Sum.inr (Sum.inr ⟨reflectBoxCell hL3 e, (isPosBoxCell_reflect_iff hL3 e).mpr hn⟩)
  invFun x := match x with
    | Sum.inl e => e.1
    | Sum.inr (Sum.inl e) => e.1
    | Sum.inr (Sum.inr e) => reflectBoxCell hL3 e.1
  left_inv e := by
    dsimp only
    by_cases h0 : isMidBoxCell T e
    · simp only [dif_pos h0]
    · by_cases hp : isPosBoxCell T e
      · simp only [dif_neg h0, dif_pos hp]
      · simp only [dif_neg h0, dif_neg hp]
        exact reflectBoxCell_invol hL3 e
  right_inv x := by
    rcases x with e | (e | e)
    · dsimp only; rw [dif_pos e.2]
    · dsimp only
      have hm : ¬ isMidBoxCell T e.1 := fun h => by
        rcases e.2 with ⟨_, _⟩ | ⟨h3, _⟩; (unfold isMidBoxCell at h; omega); exact h.1 h3
      rw [dif_neg hm, dif_pos e.2]
    · dsimp only
      have hn : isNegBoxCell T (reflectBoxCell hL3 e.1) := (isNegBoxCell_reflect_iff hL3 e.1).mpr e.2
      have hm : ¬ isMidBoxCell T (reflectBoxCell hL3 e.1) := fun h => by
        simp only [isMidBoxCell] at h; simp only [isNegBoxCell] at hn; omega
      have hp : ¬ isPosBoxCell T (reflectBoxCell hL3 e.1) := fun h => by
        simp only [isPosBoxCell] at h; simp only [isNegBoxCell] at hn; rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      rw [dif_neg hm, dif_neg hp]
      congr 2; exact Subtype.ext (reflectBoxCell_invol hL3 e.1)

private lemma continuous_mergeBoxConfig :
    Continuous (fun p : (MidBoxLink L T → U1) × (PosBoxLink L T → U1) × (PosBoxLink L T → U1) =>
      mergeBoxConfig hL3 p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun e => ?_
  unfold mergeBoxConfig
  split_ifs with h0 hp h3
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  · exact ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).neg
  · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)

private lemma integral_mergeBoxConfig (G : BoxConfig4D L → ℂ) (hG : Continuous G) :
    ∫ A : BoxConfig4D L, G A ∂(μBox4D L) =
      ∫ u0 : MidBoxLink L T → U1,
        (∫ uPlus : PosBoxLink L T → U1,
          (∫ uMinus : PosBoxLink L T → U1,
            G (mergeBoxConfig hL3 u0 uPlus uMinus) ∂(μU1Torus (PosBoxLink L T)))
          ∂(μU1Torus (PosBoxLink L T)))
        ∂(μU1Torus (MidBoxLink L T)) := by
  let flipNegTemp : BoxConfig4D L ≃ᵐ BoxConfig4D L :=
    MeasurableEquiv.piCongrRight fun e =>
      if isNegBoxCell T e ∧ (3 : Fin 4) ∈ e.1.1.1 then MeasurableEquiv.neg U1 else MeasurableEquiv.refl U1
  have hMPFlip : MeasurePreserving flipNegTemp (μBox4D L) (μBox4D L) := by
    unfold μBox4D
    have : ∀ _ : BoxCell L 1, SigmaFinite u1HaarMeasure := fun _ => inferInstance
    refine MeasureTheory.measurePreserving_pi (fun _ : BoxCell L 1 => u1HaarMeasure)
      (fun _ : BoxCell L 1 => u1HaarMeasure) fun e => ?_
    dsimp only [flipNegTemp, MeasurableEquiv.piCongrRight]
    by_cases h : isNegBoxCell T e ∧ (3 : Fin 4) ∈ e.1.1.1
    · simp only [h]; exact measurePreserving_neg_u1
    · simp only [h]; exact MeasurePreserving.id u1HaarMeasure
  let eqv1 : BoxConfig4D L ≃ᵐ U1Torus (MidBoxLink L T ⊕ (PosBoxLink L T ⊕ PosBoxLink L T)) :=
    MeasurableEquiv.piCongrLeft (fun _ => U1) (boxLinkSplitEquiv hL3)
  let eqv2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : MidBoxLink L T ⊕ (PosBoxLink L T ⊕ PosBoxLink L T) => U1)
  let eqv3 := MeasurableEquiv.sumPiEquivProdPi (fun _ : PosBoxLink L T ⊕ PosBoxLink L T => U1)
  let eqvProd : BoxConfig4D L ≃ᵐ (MidBoxLink L T → U1) × (PosBoxLink L T → U1) × (PosBoxLink L T → U1) :=
    (eqv1.trans eqv2).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) eqv3)
  have hMP1 : MeasurePreserving eqv1 (μBox4D L) (μU1Torus (MidBoxLink L T ⊕ (PosBoxLink L T ⊕ PosBoxLink L T))) :=
    measurePreserving_piCongrLeft (fun _ => u1HaarMeasure) (boxLinkSplitEquiv hL3)
  have hMP2 : MeasurePreserving eqv2 (μU1Torus (MidBoxLink L T ⊕ (PosBoxLink L T ⊕ PosBoxLink L T)))
      ((μU1Torus (MidBoxLink L T)).prod (μU1Torus (PosBoxLink L T ⊕ PosBoxLink L T))) :=
    measurePreserving_sumPiEquivProdPi (fun _ => u1HaarMeasure)
  have hMP3 : MeasurePreserving eqv3 (μU1Torus (PosBoxLink L T ⊕ PosBoxLink L T))
      ((μU1Torus (PosBoxLink L T)).prod (μU1Torus (PosBoxLink L T))) :=
    measurePreserving_sumPiEquivProdPi (fun _ => u1HaarMeasure)
  have hMPProd : MeasurePreserving eqvProd (μBox4D L)
      ((μU1Torus (MidBoxLink L T)).prod ((μU1Torus (PosBoxLink L T)).prod (μU1Torus (PosBoxLink L T)))) :=
    (hMP2.comp hMP1).trans (MeasurePreserving.prod (MeasurePreserving.id _) hMP3)
  have hEqMerge : ∀ p : (MidBoxLink L T → U1) × (PosBoxLink L T → U1) × (PosBoxLink L T → U1),
      flipNegTemp (eqvProd.symm p) = mergeBoxConfig hL3 p.1 p.2.1 p.2.2 := fun ⟨u0, uPlus, uMinus⟩ => by
    funext e
    have hFl : flipNegTemp (eqvProd.symm (u0, uPlus, uMinus)) e =
        if isNegBoxCell T e ∧ (3 : Fin 4) ∈ e.1.1.1 then -(eqvProd.symm (u0, uPlus, uMinus) e)
        else eqvProd.symm (u0, uPlus, uMinus) e := by
      dsimp only [flipNegTemp, MeasurableEquiv.piCongrRight]
      by_cases h : isNegBoxCell T e ∧ (3 : Fin 4) ∈ e.1.1.1 <;> simp [h]
    have hEqvSymm : ∀ (f : MidBoxLink L T → U1) (g h : PosBoxLink L T → U1) (c : BoxCell L 1),
        eqvProd.symm (f, g, h) c =
          match boxLinkSplitEquiv hL3 c with
          | Sum.inl x => f x
          | Sum.inr (Sum.inl x) => g x
          | Sum.inr (Sum.inr x) => h x := fun f g h c => by
      change (eqv2.symm (f, eqv3.symm (g, h))) (boxLinkSplitEquiv hL3 c) = _
      cases boxLinkSplitEquiv hL3 c with
      | inl x => rfl
      | inr y => cases y with | inl x => rfl | inr x => rfl
    rw [hFl]
    unfold mergeBoxConfig
    by_cases h0 : isMidBoxCell T e
    · have hNotN : ¬ isNegBoxCell T e := fun hn => by simp only [isMidBoxCell] at h0; simp only [isNegBoxCell] at hn; omega
      rw [dif_pos h0]
      simp only [hNotN, false_and, ↓reduceIte]
      rw [hEqvSymm]; simp only [boxLinkSplitEquiv, Equiv.coe_fn_mk, dif_pos h0]
    · by_cases hp : isPosBoxCell T e
      · have hNotN : ¬ isNegBoxCell T e := fun hn => by
          simp only [isPosBoxCell] at hp; simp only [isNegBoxCell] at hn; rcases hp with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
        simp only [hNotN, false_and, ↓reduceIte, dif_neg h0, dif_pos hp]
        rw [hEqvSymm]; simp only [boxLinkSplitEquiv, Equiv.coe_fn_mk, dif_neg h0, dif_pos hp]
      · have hn : isNegBoxCell T e := by
          simp only [isMidBoxCell, isPosBoxCell, isNegBoxCell] at h0 hp ⊢
          by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> [simp_all; (simp_all; omega)]
        simp only [hn, true_and, dif_neg h0, dif_neg hp]
        have hVal : eqvProd.symm (u0, uPlus, uMinus) e =
            uMinus ⟨reflectBoxCell hL3 e, (isPosBoxCell_reflect_iff hL3 e).mpr hn⟩ := by
          rw [hEqvSymm]; simp only [boxLinkSplitEquiv, Equiv.coe_fn_mk, dif_neg h0, dif_neg hp]
        rw [hVal]
  have h1 := (hMPFlip.integral_comp' (g := G)).symm
  have h2 := (hMPProd.symm.integral_comp' (g := fun A => G (flipNegTemp A))).symm
  rw [h1, h2]
  have hEqFun : (fun p : (MidBoxLink L T → U1) × (PosBoxLink L T → U1) × (PosBoxLink L T → U1) =>
      G (flipNegTemp (eqvProd.symm p))) = fun p => G (mergeBoxConfig hL3 p.1 p.2.1 p.2.2) :=
    funext fun p => congrArg G (hEqMerge p)
  rw [hEqFun]
  have hIntG : Integrable G (μBox4D L) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntFlip : Integrable (fun A => G (flipNegTemp A)) (μBox4D L) :=
    (hMPFlip.integrable_comp_emb flipNegTemp.measurableEmbedding).mpr hIntG
  have hIntAll : Integrable (fun p : (MidBoxLink L T → U1) × (PosBoxLink L T → U1) × (PosBoxLink L T → U1) =>
      G (mergeBoxConfig hL3 p.1 p.2.1 p.2.2))
      ((μU1Torus (MidBoxLink L T)).prod ((μU1Torus (PosBoxLink L T)).prod (μU1Torus (PosBoxLink L T)))) := by
    rw [← hEqFun]
    exact (hMPProd.symm.integrable_comp_emb eqvProd.symm.measurableEmbedding).mpr hIntFlip
  rw [integral_prod _ hIntAll]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u0 => ?_)
  have hIntSum : Integrable (fun z : PosBoxLink L T ⊕ PosBoxLink L T → U1 =>
      G (mergeBoxConfig hL3 u0 (eqv3 z).1 (eqv3 z).2)) (μU1Torus (PosBoxLink L T ⊕ PosBoxLink L T)) := by
    have hContEqv3 : Continuous eqv3 :=
      (continuous_pi fun x => continuous_apply (Sum.inl x)).prodMk
        (continuous_pi fun x => continuous_apply (Sum.inr x))
    exact ((hG.comp (continuous_mergeBoxConfig hL3)).comp
      (continuous_const.prodMk hContEqv3)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntU0 : Integrable (fun q : (PosBoxLink L T → U1) × (PosBoxLink L T → U1) =>
      G (mergeBoxConfig hL3 u0 q.1 q.2))
      ((μU1Torus (PosBoxLink L T)).prod (μU1Torus (PosBoxLink L T))) := by
    have h := (hMP3.symm.integrable_comp_emb eqv3.symm.measurableEmbedding).mpr hIntSum
    simpa [Function.comp_def, eqv3.apply_symm_apply] using h
  exact integral_prod _ hIntU0

/-- **Exact Finite-Box Site-Plane OS Reflection Positivity for 4D Compact `U(1)` Villain (`∀ β > 0`):**
On any time-symmetric free-boundary box `Λ_L` (`L 3 = 2 * T + 1`), for every continuous complex
positive-time observable `F` independent of negative-time links `uMinus`,
`0 ≤ (∫ star(F(θ A)) · F(A) · boxVillainWeight L β A).re` and `im = 0`. -/
theorem u1_villain_box_sitePlane_reflection_positivity {β : ℝ} (hβ : 0 < β)
    (F : BoxConfig4D L → ℂ) (hContF : Continuous F)
    (hPosF : ∀ u0 uPlus uMinus₁ uMinus₂,
      F (mergeBoxConfig hL3 u0 uPlus uMinus₁) = F (mergeBoxConfig hL3 u0 uPlus uMinus₂)) :
    0 ≤ (∫ A : BoxConfig4D L, starRingEnd ℂ (F (reflectBoxConfig hL3 A)) * F A *
        (boxVillainWeight L β A : ℂ) ∂(μBox4D L)).re ∧
    (∫ A : BoxConfig4D L, starRingEnd ℂ (F (reflectBoxConfig hL3 A)) * F A *
        (boxVillainWeight L β A : ℂ) ∂(μBox4D L)).im = 0 := by
  have hContRefl : Continuous (reflectBoxConfig hL3) := continuous_pi fun e => by
    unfold reflectBoxConfig; split_ifs <;> fun_prop
  have hContG : Continuous (fun A : BoxConfig4D L =>
      starRingEnd ℂ (F (reflectBoxConfig hL3 A)) * F A * (boxVillainWeight L β A : ℂ)) :=
    (((Complex.continuous_conj.comp (hContF.comp hContRefl)).mul hContF).mul
      (Complex.continuous_ofReal.comp (continuous_boxVillainSubsetWeight L Finset.univ hβ)))
  rw [integral_mergeBoxConfig hL3 _ hContG]
  let I : (MidBoxLink L T → U1) → ℂ := fun u0 =>
    ∫ uPlus : PosBoxLink L T → U1,
      F (mergeBoxConfig hL3 u0 uPlus 0) * (posVillainWt hL3 β u0 uPlus : ℂ) ∂(μU1Torus (PosBoxLink L T))
  have hInner : ∀ u0 : MidBoxLink L T → U1,
      (∫ uPlus : PosBoxLink L T → U1,
        (∫ uMinus : PosBoxLink L T → U1,
          starRingEnd ℂ (F (reflectBoxConfig hL3 (mergeBoxConfig hL3 u0 uPlus uMinus))) *
            F (mergeBoxConfig hL3 u0 uPlus uMinus) *
            (boxVillainWeight L β (mergeBoxConfig hL3 u0 uPlus uMinus) : ℂ)
          ∂(μU1Torus (PosBoxLink L T)))
        ∂(μU1Torus (PosBoxLink L T))) =
      (midVillainWt hL3 β u0 : ℂ) * (starRingEnd ℂ (I u0) * I u0) := fun u0 => by
    have hTerm : ∀ uPlus uMinus : PosBoxLink L T → U1,
        starRingEnd ℂ (F (reflectBoxConfig hL3 (mergeBoxConfig hL3 u0 uPlus uMinus))) *
          F (mergeBoxConfig hL3 u0 uPlus uMinus) *
          (boxVillainWeight L β (mergeBoxConfig hL3 u0 uPlus uMinus) : ℂ) =
        ((midVillainWt hL3 β u0 : ℂ) * (F (mergeBoxConfig hL3 u0 uPlus 0) * (posVillainWt hL3 β u0 uPlus : ℂ))) *
          (starRingEnd ℂ (F (mergeBoxConfig hL3 u0 uMinus 0) * (posVillainWt hL3 β u0 uMinus : ℂ))) := fun uPlus uMinus => by
      rw [reflectBoxConfig_mergeBoxConfig hL3, boxVillainWeight_split hL3,
        hPosF u0 uMinus uPlus 0, hPosF u0 uPlus uMinus 0]
      simp only [Complex.ofReal_mul, map_mul, Complex.conj_ofReal]; ring
    simp_rw [hTerm, integral_const_mul, integral_conj, integral_mul_const, integral_const_mul]
    ring
  have hEq : (∫ u0 : MidBoxLink L T → U1,
      (∫ uPlus : PosBoxLink L T → U1,
        (∫ uMinus : PosBoxLink L T → U1,
          starRingEnd ℂ (F (reflectBoxConfig hL3 (mergeBoxConfig hL3 u0 uPlus uMinus))) *
            F (mergeBoxConfig hL3 u0 uPlus uMinus) *
            (boxVillainWeight L β (mergeBoxConfig hL3 u0 uPlus uMinus) : ℂ)
          ∂(μU1Torus (PosBoxLink L T)))
        ∂(μU1Torus (PosBoxLink L T)))
      ∂(μU1Torus (MidBoxLink L T))) =
      ∫ u0 : MidBoxLink L T → U1, (midVillainWt hL3 β u0 : ℂ) * (starRingEnd ℂ (I u0) * I u0)
        ∂(μU1Torus (MidBoxLink L T)) :=
    integral_congr_ae (Filter.Eventually.of_forall hInner)
  rw [hEq]
  have hContMid : Continuous (midVillainWt hL3 β) :=
    continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ).comp
      ((continuous_boxPlaqAngle L p).comp ((continuous_mergeBoxConfig hL3).comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const))))
  have hContPos : Continuous (Function.uncurry (posVillainWt hL3 β)) :=
    continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ).comp
      ((continuous_boxPlaqAngle L p).comp ((continuous_mergeBoxConfig hL3).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))
  have hContI : Continuous I := by
    have hRe : Continuous (fun u0 => (I u0).re) := by
      have hEqRe : (fun u0 => (I u0).re) = fun u0 => ∫ uPlus : PosBoxLink L T → U1,
          (F (mergeBoxConfig hL3 u0 uPlus 0) * (posVillainWt hL3 β u0 uPlus : ℂ)).re ∂(μU1Torus (PosBoxLink L T)) :=
        funext fun u0 => (Complex.reCLM.integral_comp_comm
          (((hContF.comp ((continuous_mergeBoxConfig hL3).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).mul
            (Complex.continuous_ofReal.comp (hContPos.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm
      rw [hEqRe]
      exact continuous_integral_compact _ _ (Complex.continuous_re.comp
        (((hContF.comp ((continuous_mergeBoxConfig hL3).comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).mul
          (Complex.continuous_ofReal.comp hContPos))))
    have hIm : Continuous (fun u0 => (I u0).im) := by
      have hEqIm : (fun u0 => (I u0).im) = fun u0 => ∫ uPlus : PosBoxLink L T → U1,
          (F (mergeBoxConfig hL3 u0 uPlus 0) * (posVillainWt hL3 β u0 uPlus : ℂ)).im ∂(μU1Torus (PosBoxLink L T)) :=
        funext fun u0 => (Complex.imCLM.integral_comp_comm
          (((hContF.comp ((continuous_mergeBoxConfig hL3).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).mul
            (Complex.continuous_ofReal.comp (hContPos.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm
      rw [hEqIm]
      exact continuous_integral_compact _ _ (Complex.continuous_im.comp
        (((hContF.comp ((continuous_mergeBoxConfig hL3).comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).mul
          (Complex.continuous_ofReal.comp hContPos))))
    exact ((Complex.continuous_ofReal.comp hRe).add
      ((Complex.continuous_ofReal.comp hIm).mul continuous_const)).congr fun u0 => Complex.re_add_im (I u0)
  have hIntFin : Integrable (fun u0 : MidBoxLink L T → U1 =>
      (midVillainWt hL3 β u0 : ℂ) * (starRingEnd ℂ (I u0) * I u0)) (μU1Torus (MidBoxLink L T)) :=
    ((Complex.continuous_ofReal.comp hContMid).mul
      ((Complex.continuous_conj.comp hContI).mul hContI)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨?_, ?_⟩
  · change 0 ≤ Complex.reCLM (∫ u0 : MidBoxLink L T → U1,
      (midVillainWt hL3 β u0 : ℂ) * (starRingEnd ℂ (I u0) * I u0) ∂(μU1Torus (MidBoxLink L T)))
    rw [← Complex.reCLM.integral_comp_comm hIntFin]
    refine integral_nonneg fun u0 => ?_
    change 0 ≤ ((midVillainWt hL3 β u0 : ℂ) * (starRingEnd ℂ (I u0) * I u0)).re
    rw [Complex.re_ofReal_mul]
    have hSq : (starRingEnd ℂ (I u0) * I u0).re = (I u0).re ^ 2 + (I u0).im ^ 2 := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hSq]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => (villainWeightU1_pos hβ _).le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · change Complex.imCLM (∫ u0 : MidBoxLink L T → U1,
      (midVillainWt hL3 β u0 : ℂ) * (starRingEnd ℂ (I u0) * I u0) ∂(μU1Torus (MidBoxLink L T))) = 0
    rw [← Complex.imCLM.integral_comp_comm hIntFin]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u0 => ?_)
    change ((midVillainWt hL3 β u0 : ℂ) * (starRingEnd ℂ (I u0) * I u0)).im = 0
    rw [Complex.im_ofReal_mul]
    have h0 : (starRingEnd ℂ (I u0) * I u0).im = 0 := by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [h0, mul_zero]

end FiniteBoxRP

/-! ### 2. Infinite-Volume Site-Plane Reflection Positivity & Reflection Invariance (`∀ β > 0`) -/

private lemma centeredBoxL_three (n : ℕ) : centeredBoxL n 3 = 2 * n + 1 := rfl

private lemma embedBoxCell1_reflectBoxCell (n : ℕ) (c : BoxCell (centeredBoxL n) 1) :
    embedBoxCell1 (centeredBoxLo n) (reflectBoxCell (centeredBoxL_three n) c) =
      sitePlaneReflectLinkZ4 (embedBoxCell1 (centeredBoxLo n) c) := by
  have hDirIff : (3 : Fin 4) ∈ c.1.1.1 ↔ dir1Equiv.symm c.1.1 = 3 := by
    have hEq : ({dir1Equiv.symm c.1.1} : Finset (Fin 4)) = c.1.1.1 :=
      congrArg Subtype.val (dir1Equiv.apply_symm_apply c.1.1)
    rw [← hEq, Finset.mem_singleton, eq_comm]
  unfold embedBoxCell1 sitePlaneReflectLinkZ4
  by_cases h3 : (3 : Fin 4) ∈ c.1.1.1
  · have h3' : dir1Equiv.symm c.1.1 = 3 := hDirIff.mp h3
    rw [reflectBoxCell_dir, h3', if_pos rfl]
    refine Prod.ext rfl (funext fun ρ => ?_)
    unfold reflectBoxCell; simp only [dif_pos h3]
    by_cases hρ : ρ = 3
    · subst hρ; have hL3 := centeredBoxL_three n; have hlt1 := c.2 3 h3
      simp only [reflectBoxTimeVertex_three, Function.update_self, centeredBoxLo]; omega
    · simp [hρ]
  · have h3' : dir1Equiv.symm c.1.1 ≠ 3 := mt hDirIff.mpr h3
    rw [reflectBoxCell_dir, if_neg h3']
    refine Prod.ext rfl (funext fun ρ => ?_)
    unfold reflectBoxCell; simp only [dif_neg h3]
    by_cases hρ : ρ = 3
    · subst hρ; have hL3 := centeredBoxL_three n; have hlt := (c.1.2 3).isLt
      simp only [reflectBoxVertex_three, sitePlaneReflectSiteZ4_three, centeredBoxLo]; omega
    · simp [hρ]

private lemma evalU1ObsBox_sitePlaneReflect (n : ℕ) (F : U1LocalObs) (A : BoxConfig4D (centeredBoxL n)) :
    evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1ObsSitePlaneReflect F) A =
      starRingEnd ℂ (evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) F
        (reflectBoxConfig (centeredBoxL_three n) A)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalU1ObsBox_zero]
  | add a b iha ihb => rw [map_add, evalU1ObsBox_add, evalU1ObsBox_add, map_add, iha, ihb]
  | single J c =>
    rw [u1ObsSitePlaneReflect, groupAlgAntiInvol_single, evalU1ObsBox_single, evalU1ObsBox_single, map_mul]
    congr 1
    unfold boxWilsonLoop; rw [map_prod]
    let eqv : BoxCell (centeredBoxL n) 1 ≃ BoxCell (centeredBoxL n) 1 :=
      ⟨reflectBoxCell (centeredBoxL_three n), reflectBoxCell (centeredBoxL_three n),
        reflectBoxCell_invol (centeredBoxL_three n), reflectBoxCell_invol (centeredBoxL_three n)⟩
    rw [← Equiv.prod_comp eqv (fun e => starRingEnd ℂ (u1Char (1 * restrictCurrentToBox (centeredBoxLo n) (centeredBoxL n) J.1 e)
      (reflectBoxConfig (centeredBoxL_three n) A e)))]
    refine Finset.prod_congr rfl fun e _ => ?_
    change u1Char (1 * sitePlaneReflectCurrentRaw J.1 (embedBoxCell1 (centeredBoxLo n) e)) (A e) =
      starRingEnd ℂ (u1Char (1 * J.1 (embedBoxCell1 (centeredBoxLo n) (reflectBoxCell (centeredBoxL_three n) e)))
        (reflectBoxConfig (centeredBoxL_three n) A (reflectBoxCell (centeredBoxL_three n) e)))
    rw [sitePlaneReflectCurrentRaw_apply, embedBoxCell1_reflectBoxCell, one_mul, one_mul]
    have hDirIff : (3 : Fin 4) ∈ e.1.1.1 ↔ (embedBoxCell1 (centeredBoxLo n) e).1 = 3 := by
      have hEq : ({dir1Equiv.symm e.1.1} : Finset (Fin 4)) = e.1.1.1 :=
        congrArg Subtype.val (dir1Equiv.apply_symm_apply e.1.1)
      change (3 : Fin 4) ∈ e.1.1.1 ↔ dir1Equiv.symm e.1.1 = 3
      rw [← hEq, Finset.mem_singleton, eq_comm]
    unfold reflectBoxConfig sitePlaneReflectSign
    rw [reflectBoxCell_dir, reflectBoxCell_invol]
    by_cases h3 : (3 : Fin 4) ∈ e.1.1.1
    · rw [if_pos h3, if_pos (hDirIff.mp h3), one_mul, u1Char_neg, ← star_u1Char, Complex.star_def,
        Complex.conj_conj]
    · rw [if_neg h3, if_neg (mt hDirIff.mpr h3), neg_one_mul, ← star_u1Char, Complex.star_def]

/-- Exact site-plane reflection invariance of `u1BulkWilson β` (`∀ β > 0`). -/
theorem u1BulkWilson_sitePlane_reflect {β : ℝ} (hβ : 0 < β) (J : ClosedCurrentZ4) :
    u1BulkWilson β (sitePlaneReflectCurrent J) = u1BulkWilson β J := by
  have h1 := tendsto_u1BoxState_centeredBox hβ (u1WilsonObs (sitePlaneReflectCurrent J))
  have h2 := tendsto_u1BoxState_centeredBox hβ (u1WilsonObs J)
  have hEq : ∀ n, u1BoxState (centeredBoxLo n) (centeredBoxL n) β (u1WilsonObs (sitePlaneReflectCurrent J)) =
      starRingEnd ℂ (u1BoxState (centeredBoxLo n) (centeredBoxL n) β (u1WilsonObs J)) := fun n => by
    unfold u1BoxState
    rw [map_div₀, Complex.conj_ofReal, ← integral_conj]
    congr 1
    let reflCellEquiv : BoxCell (centeredBoxL n) 1 ≃ BoxCell (centeredBoxL n) 1 :=
      ⟨reflectBoxCell (centeredBoxL_three n), reflectBoxCell (centeredBoxL_three n),
        reflectBoxCell_invol (centeredBoxL_three n), reflectBoxCell_invol (centeredBoxL_three n)⟩
    let reflEquiv : BoxConfig4D (centeredBoxL n) ≃ᵐ BoxConfig4D (centeredBoxL n) :=
      (MeasurableEquiv.piCongrLeft (fun _ => U1) reflCellEquiv).trans
        (MeasurableEquiv.piCongrRight fun e =>
          if (3 : Fin 4) ∈ e.1.1.1 then MeasurableEquiv.neg U1 else MeasurableEquiv.refl U1)
    have hMPRefl : MeasurePreserving reflEquiv (μBox4D (centeredBoxL n)) (μBox4D (centeredBoxL n)) := by
      unfold μBox4D
      have h1' := measurePreserving_piCongrLeft (fun _ : BoxCell (centeredBoxL n) 1 => u1HaarMeasure) reflCellEquiv
      have : ∀ _ : BoxCell (centeredBoxL n) 1, SigmaFinite u1HaarMeasure := fun _ => inferInstance
      have h2' : MeasurePreserving (MeasurableEquiv.piCongrRight fun e : BoxCell (centeredBoxL n) 1 =>
          if (3 : Fin 4) ∈ e.1.1.1 then MeasurableEquiv.neg U1 else MeasurableEquiv.refl U1)
          (Measure.pi fun _ => u1HaarMeasure) (Measure.pi fun _ => u1HaarMeasure) := by
        refine MeasureTheory.measurePreserving_pi (fun _ => u1HaarMeasure) (fun _ => u1HaarMeasure) fun e => ?_
        dsimp only [MeasurableEquiv.piCongrRight]
        by_cases h3 : (3 : Fin 4) ∈ e.1.1.1
        · simp only [h3, ↓reduceIte]; exact measurePreserving_neg_u1
        · simp only [h3, ↓reduceIte]; exact MeasurePreserving.id u1HaarMeasure
      exact h2'.comp h1'
    have hEqRefl : ∀ A : BoxConfig4D (centeredBoxL n), reflEquiv A = reflectBoxConfig (centeredBoxL_three n) A := fun A => by
      funext e; dsimp only [reflEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrRight,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, reflectBoxConfig, reflCellEquiv]
      by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> simp [h3]
    rw [← hMPRefl.integral_comp' (g := fun A => starRingEnd ℂ (evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1WilsonObs J) A *
      (boxVillainWeight (centeredBoxL n) β A : ℂ)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    dsimp only
    rw [hEqRefl, map_mul, Complex.conj_ofReal, boxVillainWeight_reflectBoxConfig,
      ← evalU1ObsBox_sitePlaneReflect, u1ObsSitePlaneReflect_wilson]
  have hLim1 : Tendsto (fun n => u1BoxState (centeredBoxLo n) (centeredBoxL n) β (u1WilsonObs (sitePlaneReflectCurrent J)))
      atTop (nhds (starRingEnd ℂ (u1BulkState β (u1WilsonObs J)))) := by
    simp_rw [hEq]; exact Complex.continuous_conj.continuousAt.tendsto.comp h2
  have hC := tendsto_nhds_unique h1 hLim1
  rw [u1BulkState_wilson, u1BulkState_wilson, Complex.conj_ofReal] at hC
  exact Complex.ofReal_injective hC

/-- **Infinite-Volume Site-Plane OS Reflection Positivity for 4D Compact `U(1)` Villain (`∀ β > 0`):**
For EVERY positive-time local gauge-invariant observable `F ∈ U1PosTimeObs` (supported on `t ≥ 0`)
and EVERY `β > 0`, `0 ≤ (u1BulkState β (Θ F * F)).re` and `(u1BulkState β (Θ F * F)).im = 0`. -/
theorem u1BulkState_sitePlane_reflection_positive {β : ℝ} (hβ : 0 < β) (F : U1PosTimeObs) :
    0 ≤ (u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)).re ∧
    (u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)).im = 0 := by
  have hSuppAll : ∀ n u0 uPlus uMinus₁ uMinus₂,
      evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1PosToLocal F)
        (mergeBoxConfig (centeredBoxL_three n) u0 uPlus uMinus₁) =
      evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1PosToLocal F)
        (mergeBoxConfig (centeredBoxL_three n) u0 uPlus uMinus₂) := by
    intro n u0 uPlus uMinus₁ uMinus₂
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp [evalU1ObsBox_zero]
    | add a b iha ihb => rw [map_add, evalU1ObsBox_add, evalU1ObsBox_add, iha, ihb]
    | single J c =>
      have hMap : u1PosToLocal (AddMonoidAlgebra.single J c) = AddMonoidAlgebra.single J.1 c := by
        simp [u1PosToLocal]
      rw [hMap, evalU1ObsBox_single, evalU1ObsBox_single]; congr 1
      unfold boxWilsonLoop; refine Finset.prod_congr rfl fun e _ => ?_
      by_cases hJ0 : restrictCurrentToBox (centeredBoxLo n) (centeredBoxL n) J.1.1 e = 0
      · simp [hJ0]
      · have hPosT : 0 ≤ (embedBoxCell1 (centeredBoxLo n) e).2 3 :=
          J.2 _ (Finsupp.mem_support_iff.mpr hJ0)
        simp only [embedBoxCell1, centeredBoxLo] at hPosT
        have hGe : n ≤ (e.1.2 3).val := by omega
        by_cases hm : isMidBoxCell n e
        · simp only [mergeBoxConfig, dif_pos hm]
        · have hp : isPosBoxCell n e := by
            simp only [isMidBoxCell] at hm; simp only [isPosBoxCell]
            by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> [exact Or.inr ⟨h3, hGe⟩; (simp_all; omega)]
          simp only [mergeBoxConfig, dif_neg hm, dif_pos hp]
  have hLim := tendsto_u1BoxState_centeredBox hβ (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)
  have hPosBox : ∀ n : ℕ,
      0 ≤ (u1BoxState (centeredBoxLo n) (centeredBoxL n) β
        (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)).re ∧
      (u1BoxState (centeredBoxLo n) (centeredBoxL n) β
        (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)).im = 0 := fun n => by
    have hRP := u1_villain_box_sitePlane_reflection_positivity (centeredBoxL_three n) hβ
      (evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1PosToLocal F))
      (continuous_evalU1ObsBox _ _ _) (hSuppAll n)
    have hEqInt : (∫ A : BoxConfig4D (centeredBoxL n),
        evalU1ObsBox (centeredBoxLo n) (centeredBoxL n)
          (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F) A *
          (boxVillainWeight (centeredBoxL n) β A : ℂ) ∂(μBox4D (centeredBoxL n))) =
        ∫ A : BoxConfig4D (centeredBoxL n),
        starRingEnd ℂ (evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1PosToLocal F)
          (reflectBoxConfig (centeredBoxL_three n) A)) *
          evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1PosToLocal F) A *
          (boxVillainWeight (centeredBoxL n) β A : ℂ) ∂(μBox4D (centeredBoxL n)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun A => by
        dsimp only; rw [evalU1ObsBox_mul, evalU1ObsBox_sitePlaneReflect])
    unfold u1BoxState
    rw [hEqInt, Complex.div_ofReal_re, Complex.div_ofReal_im]
    exact ⟨div_nonneg hRP.1 (boxVillainSubsetZ_pos (centeredBoxL n) Finset.univ hβ).le,
      by rw [hRP.2, zero_div]⟩
  exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hLim)
      (Eventually.of_forall fun n => (hPosBox n).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hLim)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hPosBox n).2.symm)⟩

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
