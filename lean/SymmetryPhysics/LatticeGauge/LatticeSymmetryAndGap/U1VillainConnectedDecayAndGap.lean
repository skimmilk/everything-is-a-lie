/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.U1VillainBoxBridge
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.OSGapAndClusterEngine
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.SpatialUnitariesZ2U1

/-!
# Small-`β` Arbitrary-Loop Exponential Decay, Spectral Mass Gap & Double Vacuum Uniqueness for 4D Compact `U(1)` Villain

Establishes the complete strong-coupling spectral mass gap (`m = 1 > 0`), double vacuum uniqueness,
and temporal/spatial cluster decomposition on the **entire** closed-loop OS Hilbert spaces
`U1BulkOSHilbert β hβ` (site-plane `t = 0`) and `U1LinkMidOSHilbert β hβ` (link-midpoint `t = 1/2`)
throughout the explicit small-`β` coupling window `U1VillainGapWindow β`:

1. **Arbitrary-Closed-Loop Connected Exponential Decay (`u1BulkWilson_conn_exp_decay`):**
   For every `β` in `U1VillainGapWindow` and ANY two finite closed integer 1-currents
   `J₁, J₂ : ClosedCurrentZ4` (arbitrary non-planar 3D/4D shape),
   `|u1BulkWilson β (J₁ + J₂) - u1BulkWilson β J₁ * u1BulkWilson β J₂| ≤
     2 * multiPlaqGapPrefactor |supp J₁| |supp J₂| * exp (-linkSetDistZ4 (supp J₁) (supp J₂))`.
2. **Prefactor-Free Spectral Mass Gap on ALL of `Ω⊥` (`u1BulkOSTransfer_gap_on_orth_vacuum`,
   `u1BulkOSStepEnergy_ge_one`, `u1LinkMidOSTransfer_gap_on_orth_vacuum`):**
   Every `v ⊥ Ω` obeys `‖T_t v‖ ≤ exp (-t) * ‖v‖` (`∀ t : ℕ`) and every `v ∈ osHamiltonianDomain`
   with `v ⊥ Ω` obeys `1 ≤ osStepEnergy v`.
3. **Double Vacuum Uniqueness & Cluster Decomposition:**
   `T_1 v = v ↔ v ∈ ℂ · Ω` and `(∀ a : Fin 3 → ℤ, U_a v = v) ↔ v ∈ ℂ · Ω` on both OS spaces
   (uniqueness of invariant vectors inside the free-BC OS Hilbert space, not uniqueness of the
   infinite-volume Gibbs state), plus prefactor-free exponential temporal clustering and cocompact
   3D spatial clustering.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real ENNReal BigOperators InnerProductSpace
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.WegnerDuality4D SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

noncomputable section

/-! ### 1. Arbitrary-Closed-Loop Connected Exponential Decay (`U1VillainGapWindow β`) -/

private lemma current_interior_of_centeredBox (J : CurrentZ4) :
    ∀ᶠ n : ℕ in atTop,
      let lo := centeredBoxLo n
      let L : Fin 4 → ℕ := fun _ => 2 * n
      let L' : Fin 4 → ℕ := fun μ => L μ + 1
      CurrentInBoxU1 lo L' J ∧
      ∃ B : Finset (Link4D L),
        (∀ e ∈ B, LinkInterior4D e) ∧
        B.image (shiftedEmbedLink4D lo) = J.support ∧
        B.card = J.support.card ∧
        (∀ c : BoxCell L' 1, boxCell1EquivLink4D L c ∉ B → restrictCurrentToBox lo L' J c = 0) := by
  let M : ℕ := J.support.sup fun e => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-e.2 ρ).toNat (e.2 ρ + 2).toNat
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with n hn
  set lo := centeredBoxLo n; set L : Fin 4 → ℕ := fun _ => 2 * n; set L' : Fin 4 → ℕ := fun μ => L μ + 1
  have hBound : ∀ e ∈ J.support, ∀ ρ : Fin 4, -(n : ℤ) ≤ e.2 ρ ∧ e.2 ρ + 1 < (n : ℤ) := fun e he ρ => by
    have h1 : max (-e.2 ρ).toNat (e.2 ρ + 2).toNat ≤ M :=
      (Finset.le_sup (f := fun σ : Fin 4 => max (-e.2 σ).toNat (e.2 σ + 2).toNat) (Finset.mem_univ ρ)).trans
        (Finset.le_sup (f := fun f : LinkZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
          max (-f.2 σ).toNat (f.2 σ + 2).toNat) he)
    omega
  have hIn : CurrentInBoxU1 lo L' J := fun e he ρ => by
    have := hBound e he ρ; simp only [lo, L', L, centeredBoxLo]; split_ifs <;> omega
  let B : Finset (Link4D L) := Finset.univ.filter fun e => shiftedEmbedLink4D lo e ∈ J.support
  have hImg : B.image (shiftedEmbedLink4D lo) = J.support := by
    ext x; simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro hx
      let v : Site4D L := fun ρ =>
        ⟨(x.2 ρ + (n : ℤ)).toNat, by have := hBound x hx ρ; simp only [L]; omega⟩
      let e : Link4D L := ⟨x.1, ⟨v, by have := hBound x hx x.1; simp only [v, L]; omega⟩⟩
      have hEmb : shiftedEmbedLink4D lo e = x := by
        refine Prod.ext rfl (funext fun ρ => ?_)
        have := hBound x hx ρ
        rw [shiftedEmbedLink4D_apply]
        simp only [shiftSiteZ4, embedSite4D, lo, centeredBoxLo, e, v]; omega
      exact ⟨e, by rwa [hEmb], hEmb⟩
  have hInt : ∀ e ∈ B, LinkInterior4D e := fun e he ρ => by
    have hx : shiftedEmbedLink4D lo e ∈ J.support := (Finset.mem_filter.mp he).2
    have hb := hBound _ hx ρ
    rw [shiftedEmbedLink4D_apply] at hb
    simp only [shiftSiteZ4, embedSite4D, lo, centeredBoxLo, L] at hb ⊢; omega
  have hCard : B.card = J.support.card := by
    rw [← hImg, Finset.card_image_of_injective _ (shiftedEmbedLink4D lo).injective]
  have hOut : ∀ c : BoxCell L' 1, boxCell1EquivLink4D L c ∉ B → restrictCurrentToBox lo L' J c = 0 := by
    intro c hc
    have hNotSup : embedBoxCell1 lo c ∉ J.support := by
      rw [embedBoxCell1_eq_shiftedEmbedLink4D lo L c]
      intro hMem; exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMem⟩)
    exact Finsupp.notMem_support_iff.mp hNotSup
  exact ⟨hIn, B, hInt, hImg, hCard, hOut⟩

/-- **Arbitrary-Closed-Loop Connected Exponential Decay for 4D Compact `U(1)` Villain
(`U1VillainGapWindow β`):** For ANY two finite closed integer 1-currents `J₁, J₂ : ClosedCurrentZ4`
(arbitrary non-planar 3D/4D shape), the infinite-volume connected Wilson-loop correlation decays
exponentially in `linkSetDistZ4` at uniform rate `m = 1`. -/
theorem u1BulkWilson_conn_exp_decay {β : ℝ} (hW : U1VillainGapWindow β) (J₁ J₂ : ClosedCurrentZ4) :
    |u1BulkWilson β (J₁ + J₂) - u1BulkWilson β J₁ * u1BulkWilson β J₂| ≤
      2 * multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
        Real.exp (-(linkSetDistZ4 J₁.1.support J₂.1.support : ℝ)) := by
  have hβ : 0 < β := hW.1
  have hLim : Tendsto (fun n =>
      |u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) (J₁ + J₂).1 β -
        u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J₁.1 β *
          u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J₂.1 β|) atTop
      (nhds |u1BulkWilson β (J₁ + J₂) - u1BulkWilson β J₁ * u1BulkWilson β J₂|) :=
    ((tendsto_u1CurrentBoxExpect_centeredBox (J₁ + J₂) hβ).sub
      ((tendsto_u1CurrentBoxExpect_centeredBox J₁ hβ).mul
        (tendsto_u1CurrentBoxExpect_centeredBox J₂ hβ))).abs
  refine le_of_tendsto hLim ?_
  filter_upwards [current_interior_of_centeredBox J₁.1, current_interior_of_centeredBox J₂.1] with n
    ⟨hIn1, B₁, hInt1, hImg1, hCard1, hOut1⟩ ⟨hIn2, B₂, hInt2, hImg2, hCard2, hOut2⟩
  let lo := centeredBoxLo n; let L : Fin 4 → ℕ := fun _ => 2 * n; let L' : Fin 4 → ℕ := fun μ => L μ + 1
  have hL'Eq : centeredBoxL n = L' := rfl
  rw [hL'Eq]
  have hIn12 : CurrentInBoxU1 lo L' (J₁ + J₂).1 := fun e he => by
    have hMem : e ∈ J₁.1.support ∪ J₂.1.support := Finset.mem_union.mpr (by
      by_contra hNot; push Not at hNot
      have h1 : J₁.1 e = 0 := Finsupp.notMem_support_iff.mp hNot.1
      have h2 : J₂.1 e = 0 := Finsupp.notMem_support_iff.mp hNot.2
      exact Finsupp.mem_support_iff.mp he (by show J₁.1 e + J₂.1 e = 0; rw [h1, h2, add_zero]))
    rcases Finset.mem_union.mp hMem with h1 | h2
    · exact hIn1 e h1
    · exact hIn2 e h2
  let W₁ : LinkCfg U1 L → ℂ := fun U => boxWilsonLoop L' 1 (restrictCurrentToBox lo L' J₁.1) (U ∘ boxCell1EquivLink4D L)
  let W₂ : LinkCfg U1 L → ℂ := fun U => boxWilsonLoop L' 1 (restrictCurrentToBox lo L' J₂.1) (U ∘ boxCell1EquivLink4D L)
  have hW12 : ∀ U : LinkCfg U1 L,
      boxWilsonLoop L' 1 (restrictCurrentToBox lo L' (J₁ + J₂).1) (U ∘ boxCell1EquivLink4D L) =
        W₁ U * W₂ U := fun U => by
    unfold W₁ W₂ boxWilsonLoop; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [one_mul, restrictCurrentToBox]
    change u1Char (J₁.1 (embedBoxCell1 lo c) + J₂.1 (embedBoxCell1 lo c)) _ = _
    exact u1Char_add_charge _ _ _
  have hRe12 : ∀ U : LinkCfg U1 L,
      (boxWilsonLoop L' 1 (restrictCurrentToBox lo L' (J₁ + J₂).1) (U ∘ boxCell1EquivLink4D L)).re =
        (W₁ U).re * (W₂ U).re - (W₁ U).im * (W₂ U).im := fun U => by
    rw [hW12 U, Complex.mul_re]
  obtain ⟨hE1Re, hE1Im⟩ := boxVillainWilsonExpect_re_im_eq_ppExpect (L := L) hβ (restrictCurrentToBox lo L' J₁.1)
  obtain ⟨hE2Re, hE2Im⟩ := boxVillainWilsonExpect_re_im_eq_ppExpect (L := L) hβ (restrictCurrentToBox lo L' J₂.1)
  obtain ⟨hE12Re, _⟩ := boxVillainWilsonExpect_re_im_eq_ppExpect (L := L) hβ (restrictCurrentToBox lo L' (J₁ + J₂).1)
  have hContW : ∀ J : BCochain ℤ L' 1, Continuous (fun U : LinkCfg U1 L =>
      boxWilsonLoop L' 1 J (U ∘ boxCell1EquivLink4D L)) := fun J =>
    (continuous_boxWilsonLoop L' 1 J).comp (continuous_pi fun c => continuous_apply (boxCell1EquivLink4D L c))
  have hContW1 : Continuous W₁ := hContW _
  have hContW2 : Continuous W₂ := hContW _
  have hConnSplit : u1CurrentBoxExpect lo L' (J₁ + J₂).1 β -
      u1CurrentBoxExpect lo L' J₁.1 β * u1CurrentBoxExpect lo L' J₂.1 β =
      ppConnCorr u1HaarMeasure (u1PlaqPerturb4D β) (fun U => (W₁ U).re) (fun U => (W₂ U).re) -
      ppConnCorr u1HaarMeasure (u1PlaqPerturb4D β) (fun U => (W₁ U).im) (fun U => (W₂ U).im) := by
    unfold u1CurrentBoxExpect
    rw [if_pos hIn12, if_pos hIn1, if_pos hIn2, hE12Re, hE1Re, hE2Re]
    unfold ppConnCorr
    rw [hE1Im, hE2Im, mul_zero, sub_zero]
    have hSub : ppExpect u1HaarMeasure (u1PlaqPerturb4D β) (fun U => (W₁ U).re * (W₂ U).re - (W₁ U).im * (W₂ U).im) =
        ppExpect u1HaarMeasure (u1PlaqPerturb4D β) (fun U => (W₁ U).re * (W₂ U).re) -
        ppExpect u1HaarMeasure (u1PlaqPerturb4D β) (fun U => (W₁ U).im * (W₂ U).im) := by
      unfold ppExpect; rw [← sub_div]; congr 1
      simp_rw [sub_mul]
      exact integral_sub
        (integrable_of_continuous_linkCfg u1HaarMeasure
          (((Complex.continuous_re.comp hContW1).mul (Complex.continuous_re.comp hContW2)).mul
            (continuous_ppWeight _ (continuous_u1PlaqPerturb4D hβ))))
        (integrable_of_continuous_linkCfg u1HaarMeasure
          (((Complex.continuous_im.comp hContW1).mul (Complex.continuous_im.comp hContW2)).mul
            (continuous_ppWeight _ (continuous_u1PlaqPerturb4D hβ))))
    have hE12Eq : ppExpect u1HaarMeasure (u1PlaqPerturb4D β)
        (fun U => (boxWilsonLoop L' 1 (restrictCurrentToBox lo L' (J₁ + J₂).1) (U ∘ boxCell1EquivLink4D L)).re) =
        ppExpect u1HaarMeasure (u1PlaqPerturb4D β) (fun U => (W₁ U).re * (W₂ U).re - (W₁ U).im * (W₂ U).im) := by
      unfold ppExpect; congr 1; exact integral_congr_ae (Eventually.of_forall fun U => by dsimp only; rw [hRe12 U])
    rw [hE12Eq, hSub]; ring
  set P₁ := coverPlaqs4D B₁ hInt1; set P₂ := coverPlaqs4D B₂ hInt2
  have hDepW : ∀ (B : Finset (Link4D L)) (hInt : ∀ e ∈ B, LinkInterior4D e) (J : CurrentZ4),
      (∀ c : BoxCell L' 1, boxCell1EquivLink4D L c ∉ B → restrictCurrentToBox lo L' J c = 0) →
      ∀ U V : LinkCfg U1 L, (∀ e ∈ SU2D4Coupled.plaqSetEdges (coverPlaqs4D B hInt), U e = V e) →
        boxWilsonLoop L' 1 (restrictCurrentToBox lo L' J) (U ∘ boxCell1EquivLink4D L) =
        boxWilsonLoop L' 1 (restrictCurrentToBox lo L' J) (V ∘ boxCell1EquivLink4D L) := by
    intro B hInt J hOut U V hUV
    unfold boxWilsonLoop; refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hc : boxCell1EquivLink4D L c ∈ B
    · simp only [Function.comp_apply]
      rw [hUV _ (subset_plaqSetEdges_coverPlaqs4D B hInt hc)]
    · rw [hOut c hc, mul_zero, u1Char_zero_charge, u1Char_zero_charge]
  have hReDec := ppConnCorr_uniform_exp_decay u1HaarMeasure (u1PlaqPerturb4D β)
    (continuous_u1PlaqPerturb4D hβ) (u1PlaqPerturb4D_dep β)
    (by positivity : 0 ≤ 4 * Real.exp (-(1 / (2 * β))))
    (fun p U => abs_villainPlaqPerturb_le hβ hW.2.1 _) hW.2.2 P₁ P₂
    (fun U => (W₁ U).re) (fun U => (W₂ U).re)
    (Complex.continuous_re.comp hContW1) (Complex.continuous_re.comp hContW2)
    (fun U => (Complex.abs_re_le_norm (W₁ U)).trans_eq (norm_boxWilsonLoop _ _ _ _))
    (fun U => (Complex.abs_re_le_norm (W₂ U)).trans_eq (norm_boxWilsonLoop _ _ _ _))
    (fun U V hUV => congrArg Complex.re (hDepW B₁ hInt1 J₁.1 hOut1 U V hUV))
    (fun U V hUV => congrArg Complex.re (hDepW B₂ hInt2 J₂.1 hOut2 U V hUV))
  have hImDec := ppConnCorr_uniform_exp_decay u1HaarMeasure (u1PlaqPerturb4D β)
    (continuous_u1PlaqPerturb4D hβ) (u1PlaqPerturb4D_dep β)
    (by positivity : 0 ≤ 4 * Real.exp (-(1 / (2 * β))))
    (fun p U => abs_villainPlaqPerturb_le hβ hW.2.1 _) hW.2.2 P₁ P₂
    (fun U => (W₁ U).im) (fun U => (W₂ U).im)
    (Complex.continuous_im.comp hContW1) (Complex.continuous_im.comp hContW2)
    (fun U => (Complex.abs_im_le_norm (W₁ U)).trans_eq (norm_boxWilsonLoop _ _ _ _))
    (fun U => (Complex.abs_im_le_norm (W₂ U)).trans_eq (norm_boxWilsonLoop _ _ _ _))
    (fun U V hUV => congrArg Complex.im (hDepW B₁ hInt1 J₁.1 hOut1 U V hUV))
    (fun U V hUV => congrArg Complex.im (hDepW B₂ hInt2 J₂.1 hOut2 U V hUV))
  have hDist : plaqSetDist4D P₁ P₂ = linkSetDistZ4 J₁.1.support J₂.1.support := by
    rw [plaqSetDist4D_coverPlaqs4D_eq_linkSetDistZ4 lo B₁ B₂ hInt1 hInt2, hImg1, hImg2]
  rw [hDist] at hReDec hImDec
  have hPref : multiPlaqGapPrefactor P₁.card P₂.card ≤
      multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card :=
    multiPlaqGapPrefactor_mono ((card_coverPlaqs4D_le B₁ hInt1).trans_eq hCard1)
      ((card_coverPlaqs4D_le B₂ hInt2).trans_eq hCard2)
  rw [hConnSplit]
  calc _ ≤ |ppConnCorr u1HaarMeasure (u1PlaqPerturb4D β) (fun U => (W₁ U).re) (fun U => (W₂ U).re)| +
          |ppConnCorr u1HaarMeasure (u1PlaqPerturb4D β) (fun U => (W₁ U).im) (fun U => (W₂ U).im)| :=
        abs_sub _ _
    _ ≤ 2 * (multiPlaqGapPrefactor P₁.card P₂.card * Real.exp (-(linkSetDistZ4 J₁.1.support J₂.1.support : ℝ))) := by
        linarith
    _ ≤ 2 * multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
          Real.exp (-(linkSetDistZ4 J₁.1.support J₂.1.support : ℝ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hPref (Real.exp_nonneg _)) (by norm_num)

/-! ### 2. Shift-Decay Bridge & Full OS Spectral Mass Gap / Double Vacuum Uniqueness -/

private lemma support_translateCurrent (w : SiteZ4) (J : ClosedCurrentZ4) :
    (translateCurrent w J).1.support = J.1.support.image (transLinkZ4Equiv w) := by
  ext e; simp only [Finset.mem_image, Finsupp.mem_support_iff]
  change transCurrentRaw w J.1 e ≠ 0 ↔ _
  rw [transCurrentRaw_apply]
  constructor
  · intro h; exact ⟨(transLinkZ4Equiv w).symm e, h, Equiv.apply_symm_apply _ e⟩
  · rintro ⟨e', he', rfl⟩; rwa [Equiv.symm_apply_apply]

/-- Unified temporal & spatial shift connected decay for ANY two closed integer 1-currents. -/
theorem u1BulkWilson_shift_conn_exp_decay {β : ℝ} (hW : U1VillainGapWindow β)
    (J₁ J₂ : ClosedCurrentZ4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : SiteZ4) (ρ : Fin 4),
      |u1BulkWilson β (J₁ + translateCurrent w J₂) - u1BulkWilson β J₁ * u1BulkWilson β J₂| ≤
        C * Real.exp (-((w ρ).natAbs : ℝ)) := by
  have hβ : 0 < β := hW.1
  by_cases h1 : J₁.1.support.Nonempty
  · by_cases h2 : J₂.1.support.Nonempty
    · refine ⟨2 * multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
          Real.exp (linkSetDiameterZ4 J₁.1.support J₂.1.support : ℝ),
        mul_nonneg (mul_nonneg (by norm_num) (multiPlaqGapPrefactor_pos _ _).le) (Real.exp_nonneg _),
        fun w ρ => ?_⟩
      have hDec := u1BulkWilson_conn_exp_decay hW J₁ (translateCurrent w J₂)
      rw [u1BulkWilson_translate w J₂ hβ, support_translateCurrent w J₂,
        Finset.card_image_of_injective _ (transLinkZ4Equiv w).injective] at hDec
      calc |u1BulkWilson β (J₁ + translateCurrent w J₂) - u1BulkWilson β J₁ * u1BulkWilson β J₂|
          ≤ 2 * multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
              Real.exp (-(linkSetDistZ4 J₁.1.support (J₂.1.support.image (transLinkZ4Equiv w)) : ℝ)) := hDec
        _ ≤ 2 * multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
              (Real.exp (linkSetDiameterZ4 J₁.1.support J₂.1.support : ℝ) *
                Real.exp (-((w ρ).natAbs : ℝ))) :=
            mul_le_mul_of_nonneg_left (exp_neg_linkSetDistZ4_shift_le h1 h2 w ρ)
              (mul_nonneg (by norm_num) (multiPlaqGapPrefactor_pos _ _).le)
        _ = 2 * multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
              Real.exp (linkSetDiameterZ4 J₁.1.support J₂.1.support : ℝ) *
              Real.exp (-((w ρ).natAbs : ℝ)) := by ring
    · have hJ₂ : J₂ = 0 := Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h2))
      refine ⟨0, le_rfl, fun w ρ => ?_⟩
      simp [hJ₂, u1BulkWilson_zero hβ]
  · have hJ₁ : J₁ = 0 := Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h1))
    refine ⟨0, le_rfl, fun w ρ => ?_⟩
    simp [hJ₁, u1BulkWilson_zero hβ, u1BulkWilson_translate w J₂ hβ]

private lemma exists_coord_eq_spatialNorm3 (s : Fin 3 → ℤ) :
    ∃ i : Fin 3, (s i).natAbs = spatialNorm3 s := by
  unfold spatialNorm3
  by_cases h0 : max (s 1).natAbs (s 2).natAbs ≤ (s 0).natAbs
  · exact ⟨0, by omega⟩
  · by_cases h1 : (s 2).natAbs ≤ (s 1).natAbs
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩

private lemma u1_sitePlane_time_basis_decay {β : ℝ} (hW : U1VillainGapWindow β)
    (a b : PosTimeClosedCurrentZ4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      |(u1OSKernelData β hW.1).K a ((u1OSKernelData β hW.1).shift t b) -
        (u1OSKernelData β hW.1).K (u1OSKernelData β hW.1).zero a *
          (u1OSKernelData β hW.1).K (u1OSKernelData β hW.1).zero b| ≤
        C * Real.exp (-1 * (t : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := u1BulkWilson_shift_conn_exp_decay hW (sitePlaneReflectCurrent a.1) b.1
  refine ⟨C, hC0, fun t => ?_⟩
  have hK0a : (u1OSKernelData β hW.1).K (u1OSKernelData β hW.1).zero a =
      u1BulkWilson β (sitePlaneReflectCurrent a.1) := by
    change u1BulkWilson β (sitePlaneReflectCurrent 0 + a.1) = _
    rw [map_zero, zero_add, u1BulkWilson_sitePlane_reflect hW.1]
  have hK0b : (u1OSKernelData β hW.1).K (u1OSKernelData β hW.1).zero b = u1BulkWilson β b.1 := by
    change u1BulkWilson β (sitePlaneReflectCurrent 0 + b.1) = _; rw [map_zero, zero_add]
  rw [hK0a, hK0b]
  simpa [u1OSKernelData, posTimeShiftCurrent, timeShiftVecZ4] using hC (timeShiftVecZ4 (t : ℤ)) 3

private lemma u1_sitePlane_spatial_basis_decay {β : ℝ} (hW : U1VillainGapWindow β)
    (a b : PosTimeClosedCurrentZ4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin 3 → ℤ,
      |(u1OSKernelData β hW.1).K a ((u1BulkOSSpatialSymmetry β hW.1).spatialShift s b) -
        (u1OSKernelData β hW.1).K (u1OSKernelData β hW.1).zero a *
          (u1OSKernelData β hW.1).K (u1OSKernelData β hW.1).zero b| ≤
        C * Real.exp (-1 * (spatialNorm3 s : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := u1BulkWilson_shift_conn_exp_decay hW (sitePlaneReflectCurrent a.1) b.1
  refine ⟨C, hC0, fun s => ?_⟩
  obtain ⟨i, hi⟩ := exists_coord_eq_spatialNorm3 s
  have hNorm : (spatialShiftVecZ4 s ⟨i.1, by omega⟩).natAbs = spatialNorm3 s := by
    simp only [spatialShiftVecZ4, i.isLt, ↓reduceDIte, Fin.eta]; exact hi
  have hK0a : (u1OSKernelData β hW.1).K (u1OSKernelData β hW.1).zero a =
      u1BulkWilson β (sitePlaneReflectCurrent a.1) := by
    change u1BulkWilson β (sitePlaneReflectCurrent 0 + a.1) = _
    rw [map_zero, zero_add, u1BulkWilson_sitePlane_reflect hW.1]
  have hK0b : (u1OSKernelData β hW.1).K (u1OSKernelData β hW.1).zero b = u1BulkWilson β b.1 := by
    change u1BulkWilson β (sitePlaneReflectCurrent 0 + b.1) = _; rw [map_zero, zero_add]
  rw [hK0a, hK0b]
  simpa [u1OSKernelData, u1BulkOSSpatialSymmetry, posSpatialShiftCurrent, hNorm] using
    hC (spatialShiftVecZ4 s) ⟨i.1, by omega⟩

private lemma u1_linkMid_time_basis_decay {β : ℝ} (hW : U1VillainGapWindow β)
    (a b : StrictPosTimeClosedCurrentZ4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      |(u1LinkMidOSKernelData β hW.1).K a ((u1LinkMidOSKernelData β hW.1).shift t b) -
        (u1LinkMidOSKernelData β hW.1).K (u1LinkMidOSKernelData β hW.1).zero a *
          (u1LinkMidOSKernelData β hW.1).K (u1LinkMidOSKernelData β hW.1).zero b| ≤
        C * Real.exp (-1 * (t : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := u1BulkWilson_shift_conn_exp_decay hW (linkMidReflectCurrent a.1) b.1
  refine ⟨C, hC0, fun t => ?_⟩
  have hK0a : (u1LinkMidOSKernelData β hW.1).K (u1LinkMidOSKernelData β hW.1).zero a =
      u1BulkWilson β (linkMidReflectCurrent a.1) := by
    change u1BulkWilson β (linkMidReflectCurrent 0 + a.1) = _
    rw [map_zero, zero_add, u1BulkWilson_linkMid_reflect hW.1]
  have hK0b : (u1LinkMidOSKernelData β hW.1).K (u1LinkMidOSKernelData β hW.1).zero b =
      u1BulkWilson β b.1 := by
    change u1BulkWilson β (linkMidReflectCurrent 0 + b.1) = _; rw [map_zero, zero_add]
  rw [hK0a, hK0b]
  simpa [u1LinkMidOSKernelData, strictPosTimeShiftCurrent, timeShiftVecZ4] using
    hC (timeShiftVecZ4 (t : ℤ)) 3

private lemma u1_linkMid_spatial_basis_decay {β : ℝ} (hW : U1VillainGapWindow β)
    (a b : StrictPosTimeClosedCurrentZ4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin 3 → ℤ,
      |(u1LinkMidOSKernelData β hW.1).K a ((u1LinkMidOSSpatialSymmetry β hW.1).spatialShift s b) -
        (u1LinkMidOSKernelData β hW.1).K (u1LinkMidOSKernelData β hW.1).zero a *
          (u1LinkMidOSKernelData β hW.1).K (u1LinkMidOSKernelData β hW.1).zero b| ≤
        C * Real.exp (-1 * (spatialNorm3 s : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := u1BulkWilson_shift_conn_exp_decay hW (linkMidReflectCurrent a.1) b.1
  refine ⟨C, hC0, fun s => ?_⟩
  obtain ⟨i, hi⟩ := exists_coord_eq_spatialNorm3 s
  have hNorm : (spatialShiftVecZ4 s ⟨i.1, by omega⟩).natAbs = spatialNorm3 s := by
    simp only [spatialShiftVecZ4, i.isLt, ↓reduceDIte, Fin.eta]; exact hi
  have hK0a : (u1LinkMidOSKernelData β hW.1).K (u1LinkMidOSKernelData β hW.1).zero a =
      u1BulkWilson β (linkMidReflectCurrent a.1) := by
    change u1BulkWilson β (linkMidReflectCurrent 0 + a.1) = _
    rw [map_zero, zero_add, u1BulkWilson_linkMid_reflect hW.1]
  have hK0b : (u1LinkMidOSKernelData β hW.1).K (u1LinkMidOSKernelData β hW.1).zero b =
      u1BulkWilson β b.1 := by
    change u1BulkWilson β (linkMidReflectCurrent 0 + b.1) = _; rw [map_zero, zero_add]
  rw [hK0a, hK0b]
  simpa [u1LinkMidOSKernelData, u1LinkMidOSSpatialSymmetry, strictPosSpatialShiftCurrent, hNorm] using
    hC (spatialShiftVecZ4 s) ⟨i.1, by omega⟩

/-! ### 3. Headline Spectral Mass Gap, Vacuum Uniqueness & Clustering for 4D Compact `U(1)` Villain -/

/-- **Prefactor-Free Spectral Mass Gap (`m = 1`) on ALL of `Ω⊥` in `U1BulkOSHilbert β hW.1`**
for every `β` in `U1VillainGapWindow`. -/
theorem u1BulkOSTransfer_gap_on_orth_vacuum {β : ℝ} (hW : U1VillainGapWindow β)
    {v : U1BulkOSHilbert β hW.1} (hOrth : ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ = 0) (t : ℕ) :
    ‖u1BulkOSTransfer β hW.1 t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖ := by
  unfold u1BulkOSTransfer
  simpa [neg_one_mul] using osTransferOp_gap_on_orth_vacuum_of_decay
    (u1OSKernelData β hW.1) (u1_sitePlane_time_basis_decay hW) hOrth t

/-- **Euclidean Hamiltonian Step-Energy Spectral Gap (`1 ≤ osStepEnergy v`)** for every
non-kernel state `v ∈ osHamiltonianDomain` orthogonal to `Ω` in `U1BulkOSHilbert β hW.1`
(`U1VillainGapWindow β`). -/
theorem u1BulkOSStepEnergy_ge_one {β : ℝ} (hW : U1VillainGapWindow β)
    {v : U1BulkOSHilbert β hW.1} (hOrth : ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ = 0)
    (hvDom : v ∈ osHamiltonianDomain (D₀ := u1OSKernelData β hW.1)) :
    1 ≤ osStepEnergy (D₀ := u1OSKernelData β hW.1) v :=
  osStepEnergy_ge_of_gap (u1OSKernelData β hW.1) (u1LinkMidBridge β hW.1)
    (by
      have h1 := u1BulkOSTransfer_gap_on_orth_vacuum hW hOrth 1
      unfold u1BulkOSTransfer at h1; simpa using h1) hvDom

/-- **Temporal Vacuum Uniqueness in `U1BulkOSHilbert β hW.1` (`U1VillainGapWindow β`):**
`T_1 v = v ↔ v ∈ Submodule.span ℂ {Ω}` (uniqueness of the `T_1`-invariant vector in the free-BC
OS Hilbert space, not uniqueness of the infinite-volume Gibbs state). -/
theorem u1BulkOSTransfer_fixed_iff_span_vacuum {β : ℝ} (hW : U1VillainGapWindow β)
    (v : U1BulkOSHilbert β hW.1) :
    u1BulkOSTransfer β hW.1 1 v = v ↔ v ∈ Submodule.span ℂ {u1BulkOSVacuum β hW.1} :=
  osTransferOp_fixed_iff_span_vacuum (u1OSKernelData β hW.1) one_pos
    (fun w => by
      simpa using osTransferOp_subVac_norm_le_of_basis_decay
        (u1OSKernelData β hW.1) (u1_sitePlane_time_basis_decay hW) 1 w) v

/-- **Complete Eigenvalue Dichotomy for `u1BulkOSTransfer β hW.1 1`** (`U1VillainGapWindow β`). -/
theorem u1BulkOSTransfer_eigenvalue_gap {β : ℝ} (hW : U1VillainGapWindow β)
    {v : U1BulkOSHilbert β hW.1} (hv : v ≠ 0) {μ : ℂ}
    (hEig : u1BulkOSTransfer β hW.1 1 v = μ • v) :
    (μ = 1 ∧ v ∈ Submodule.span ℂ {u1BulkOSVacuum β hW.1}) ∨
    (⟪u1BulkOSVacuum β hW.1, v⟫_ℂ = 0 ∧ μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1) ∧
      (μ ≠ 0 → 1 ≤ -Real.log |μ.re|)) :=
  osTransferOp_eigenvalue_gap (u1OSKernelData β hW.1) one_pos
    (fun w => by
      simpa using osTransferOp_subVac_norm_le_of_basis_decay
        (u1OSKernelData β hW.1) (u1_sitePlane_time_basis_decay hW) 1 w) hv hEig

/-- **Prefactor-Free Exponential Temporal Cluster Decomposition on ALL of `U1BulkOSHilbert`**
(`U1VillainGapWindow β`). -/
theorem u1BulkOSTransfer_temporal_cluster {β : ℝ} (hW : U1VillainGapWindow β)
    (u v : U1BulkOSHilbert β hW.1) (t : ℕ) :
    ‖⟪u, u1BulkOSTransfer β hW.1 t v⟫_ℂ -
        ⟪u, u1BulkOSVacuum β hW.1⟫_ℂ * ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ‖ ≤
      Real.exp (-(t : ℝ)) * ‖u‖ * ‖v‖ := by
  unfold u1BulkOSTransfer u1BulkOSVacuum
  simpa [neg_one_mul] using osTransferOp_temporal_cluster (u1OSKernelData β hW.1)
    (osTransferOp_subVac_norm_le_of_basis_decay (u1OSKernelData β hW.1)
      (u1_sitePlane_time_basis_decay hW)) u v t

/-- **3D Spatial Cluster Decomposition on ALL of `U1BulkOSHilbert`** along `cocompact (Fin 3 → ℤ)`
(`U1VillainGapWindow β`). -/
theorem u1BulkOSSpatialShift_tendsto_cluster {β : ℝ} (hW : U1VillainGapWindow β)
    (u v : U1BulkOSHilbert β hW.1) :
    Tendsto (fun a : Fin 3 → ℤ => ⟪u, u1BulkOSSpatialShift β hW.1 a v⟫_ℂ)
      (cocompact (Fin 3 → ℤ))
      (nhds (⟪u, u1BulkOSVacuum β hW.1⟫_ℂ * ⟪u1BulkOSVacuum β hW.1, v⟫_ℂ)) :=
  osSpatialShift_tendsto_cluster_of_basis_decay (u1OSKernelData β hW.1)
    (u1BulkOSSpatialSymmetry β hW.1) one_pos (u1_sitePlane_spatial_basis_decay hW) u v

/-- **Spatial Vacuum Uniqueness in `U1BulkOSHilbert β hW.1` (`U1VillainGapWindow β`):**
`(∀ a : Fin 3 → ℤ, U_a v = v) ↔ v ∈ Submodule.span ℂ {Ω}`. -/
theorem u1BulkOSSpatialShift_fixed_iff_span_vacuum {β : ℝ} (hW : U1VillainGapWindow β)
    (v : U1BulkOSHilbert β hW.1) :
    (∀ a : Fin 3 → ℤ, u1BulkOSSpatialShift β hW.1 a v = v) ↔
      v ∈ Submodule.span ℂ {u1BulkOSVacuum β hW.1} :=
  osSpatialShift_fixed_iff_span_vacuum (u1OSKernelData β hW.1)
    (u1BulkOSSpatialSymmetry β hW.1) one_pos (u1_sitePlane_spatial_basis_decay hW) v

/-- **Prefactor-Free Spectral Mass Gap (`m = 1`) on ALL of `Ω_{1/2}⊥` in `U1LinkMidOSHilbert`**
(`U1VillainGapWindow β`). -/
theorem u1LinkMidOSTransfer_gap_on_orth_vacuum {β : ℝ} (hW : U1VillainGapWindow β)
    {v : U1LinkMidOSHilbert β hW.1} (hOrth : ⟪u1LinkMidOSVacuum β hW.1, v⟫_ℂ = 0) (t : ℕ) :
    ‖u1LinkMidOSTransfer β hW.1 t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖ := by
  unfold u1LinkMidOSTransfer
  simpa [neg_one_mul] using osTransferOp_gap_on_orth_vacuum_of_decay
    (u1LinkMidOSKernelData β hW.1) (u1_linkMid_time_basis_decay hW) hOrth t

/-- **Temporal Vacuum Uniqueness in `U1LinkMidOSHilbert`** (`U1VillainGapWindow β`). -/
theorem u1LinkMidOSTransfer_fixed_iff_span_vacuum {β : ℝ} (hW : U1VillainGapWindow β)
    (v : U1LinkMidOSHilbert β hW.1) :
    u1LinkMidOSTransfer β hW.1 1 v = v ↔ v ∈ Submodule.span ℂ {u1LinkMidOSVacuum β hW.1} :=
  osTransferOp_fixed_iff_span_vacuum (u1LinkMidOSKernelData β hW.1) one_pos
    (fun w => by
      simpa using osTransferOp_subVac_norm_le_of_basis_decay
        (u1LinkMidOSKernelData β hW.1) (u1_linkMid_time_basis_decay hW) 1 w) v

/-- **Prefactor-Free Exponential Temporal Clustering on `U1LinkMidOSHilbert`** (`U1VillainGapWindow β`). -/
theorem u1LinkMidOSTransfer_temporal_cluster {β : ℝ} (hW : U1VillainGapWindow β)
    (u v : U1LinkMidOSHilbert β hW.1) (t : ℕ) :
    ‖⟪u, u1LinkMidOSTransfer β hW.1 t v⟫_ℂ -
        ⟪u, u1LinkMidOSVacuum β hW.1⟫_ℂ * ⟪u1LinkMidOSVacuum β hW.1, v⟫_ℂ‖ ≤
      Real.exp (-(t : ℝ)) * ‖u‖ * ‖v‖ := by
  unfold u1LinkMidOSTransfer u1LinkMidOSVacuum
  simpa [neg_one_mul] using osTransferOp_temporal_cluster (u1LinkMidOSKernelData β hW.1)
    (osTransferOp_subVac_norm_le_of_basis_decay (u1LinkMidOSKernelData β hW.1)
      (u1_linkMid_time_basis_decay hW)) u v t

/-- **3D Spatial Clustering on `U1LinkMidOSHilbert`** (`U1VillainGapWindow β`). -/
theorem u1LinkMidOSSpatialShift_tendsto_cluster {β : ℝ} (hW : U1VillainGapWindow β)
    (u v : U1LinkMidOSHilbert β hW.1) :
    Tendsto (fun a : Fin 3 → ℤ => ⟪u, u1LinkMidOSSpatialShift β hW.1 a v⟫_ℂ)
      (cocompact (Fin 3 → ℤ))
      (nhds (⟪u, u1LinkMidOSVacuum β hW.1⟫_ℂ * ⟪u1LinkMidOSVacuum β hW.1, v⟫_ℂ)) :=
  osSpatialShift_tendsto_cluster_of_basis_decay (u1LinkMidOSKernelData β hW.1)
    (u1LinkMidOSSpatialSymmetry β hW.1) one_pos (u1_linkMid_spatial_basis_decay hW) u v

/-- **Spatial Vacuum Uniqueness on `U1LinkMidOSHilbert`** (`U1VillainGapWindow β`). -/
theorem u1LinkMidOSSpatialShift_fixed_iff_span_vacuum {β : ℝ} (hW : U1VillainGapWindow β)
    (v : U1LinkMidOSHilbert β hW.1) :
    (∀ a : Fin 3 → ℤ, u1LinkMidOSSpatialShift β hW.1 a v = v) ↔
      v ∈ Submodule.span ℂ {u1LinkMidOSVacuum β hW.1} :=
  osSpatialShift_fixed_iff_span_vacuum (u1LinkMidOSKernelData β hW.1)
    (u1LinkMidOSSpatialSymmetry β hW.1) one_pos (u1_linkMid_spatial_basis_decay hW) v

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
