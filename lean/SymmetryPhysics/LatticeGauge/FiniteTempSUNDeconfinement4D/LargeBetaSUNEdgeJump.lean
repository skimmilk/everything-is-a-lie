/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNThreshold
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.LargeBetaPeierls3D

/-!
# Deterministic Sector-Jump Bounds and Single Labeled-Contour Chessboard Estimate

Provides the deterministic edge-excitation and single-contour probability bounds feeding into
`LargeBetaSUNPeierls.lean`:

1. `box3ToTorus`, `torusToBox3`: canonical embedding `[0, 2M)³ ≃ (ZMod (2 * M))³`.
2. `hsDist_polyakovHol_stepTorus_le` and `exists_tempPlaq_bad_of_sector_jump`: adjacent Polyakov
   holonomies in distinct `sectorRadius2` center balls force at least one spanning temporal
   plaquette to exceed `sunPlaqJumpThreshold Nτ N = centerDist N / (2 * N_τ)`.
3. `sunPer_contourLabelEvent_prob_le`: for `β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`, and
   `M ≥ 2 * N + 2`, every labeled contour `(Γ, ℓ)` has probability `≤ (sunPeierlsTarget Nτ N) ^ |Γ|`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Embedding `[0, 2M)³` into `(ZMod (2 * M))³` and Deterministic Sector-Jump Lemma -/

/-- Canonical bijection `Box3Site (2 * M) → TorusSite (2 * M)`. -/
def box3ToTorus {M : ℕ} (s : Box3Site (2 * M)) : TorusSite (2 * M) :=
  fun a => ((s a).val : ZMod (2 * M))

/-- Inverse bijection `TorusSite (2 * M) → Box3Site (2 * M)`. -/
def torusToBox3 {M : ℕ} [NeZero M] (x : TorusSite (2 * M)) : Box3Site (2 * M) :=
  fun a => ⟨(x a).val, ZMod.val_lt (x a)⟩

lemma box3ToTorus_torusToBox3 {M : ℕ} [NeZero M] (x : TorusSite (2 * M)) :
    box3ToTorus (torusToBox3 x) = x :=
  funext fun a => ZMod.natCast_zmod_val (x a)

lemma box3ToTorus_inj {M : ℕ} [NeZero M] : Function.Injective (box3ToTorus (M := M)) := fun s₁ s₂ h =>
  funext fun a => by
    have ha := congrArg ZMod.val (congrFun h a)
    simp only [box3ToTorus, ZMod.val_natCast_of_lt (s₁ a).isLt, ZMod.val_natCast_of_lt (s₂ a).isLt] at ha
    exact Fin.ext ha

lemma box3ToTorus_dst_eq_stepTorus {M : ℕ} (e : Box3Edge (2 * M)) :
    box3ToTorus e.dst = stepTorus (box3ToTorus e.src) e.1.2 := by
  funext a
  simp only [box3ToTorus, Box3Edge.dst, Box3Edge.src, stepTorus]
  by_cases ha : a = e.1.2
  · subst ha; simp
  · simp [ha, box3ToTorus]

/-- If adjacent Polyakov holonomies lie in distinct `sectorRadius2` center balls, at least one
temporal plaquette spanning the bond exceeds `sunPlaqJumpThreshold Nτ N = centerDist N / (2 N_τ)`. -/
lemma exists_tempPlaq_bad_of_sector_jump {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    (U : SUNTorusConfig Nτ L N) (x : TorusSite L) (i : Fin 3) {j k : ZMod N} (hne : j ≠ k)
    (hj : sunTorusPolyakovHol U x ∈ sectorBall N (sectorRadius2 N) j)
    (hk : sunTorusPolyakovHol U (stepTorus x i) ∈ sectorBall N (sectorRadius2 N) k) :
    ∃ t : ZMod Nτ, sunPlaqJumpThreshold Nτ N ≤ hsDist N (sunTorusPlaqHol U (.temp t x i)) 1 := by
  have hNτ : (0 : ℝ) < (Nτ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Nτ))
  set S0 := U (.space 0 x i)
  have hkConj : S0 * sunTorusPolyakovHol U (stepTorus x i) * S0⁻¹ ∈ sectorBall N (sectorRadius2 N) k :=
    (sectorBall_conj_invariant N (sectorRadius2 N) k S0 _).mpr hk
  have hSep := centerDist_le_hsDist_centerElem hN hne
  have hTri1 := hsDist_triangle N (suNCenterElem N j) (sunTorusPolyakovHol U x)
    (S0 * sunTorusPolyakovHol U (stepTorus x i) * S0⁻¹)
  have hTri2 := hsDist_triangle N (suNCenterElem N j)
    (S0 * sunTorusPolyakovHol U (stepTorus x i) * S0⁻¹) (suNCenterElem N k)
  rw [hsDist_symm N (suNCenterElem N j) (sunTorusPolyakovHol U x)] at hTri1
  have hDistGe : (15 / 16 : ℝ) * centerDist N ≤
      hsDist N (sunTorusPolyakovHol U x) (S0 * sunTorusPolyakovHol U (stepTorus x i) * S0⁻¹) := by
    have hj' : hsDist N (sunTorusPolyakovHol U x) (suNCenterElem N j) < centerDist N / 32 := hj
    have hk' : hsDist N (S0 * sunTorusPolyakovHol U (stepTorus x i) * S0⁻¹) (suNCenterElem N k) <
        centerDist N / 32 := hkConj
    linarith
  have hSumGe : (15 / 16 : ℝ) * centerDist N ≤
      ∑ t : ZMod Nτ, hsDist N (sunTorusPlaqHol U (.temp t x i)) 1 :=
    hDistGe.trans (hsDist_polyakovHol_stepTorus_le U x i)
  by_contra hAll; push Not at hAll
  have hSumLt : ∑ t : ZMod Nτ, hsDist N (sunTorusPlaqHol U (.temp t x i)) 1 <
      ∑ _t : ZMod Nτ, sunPlaqJumpThreshold Nτ N :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => hAll t
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hSumLt
  have hEq : (Nτ : ℝ) * sunPlaqJumpThreshold Nτ N = centerDist N / 2 := by
    unfold sunPlaqJumpThreshold; field_simp [hNτ.ne']
  linarith [centerDist_pos hN]

/-! ### 2. Labeled Contour Events & Single-Contour Chessboard Bound -/

/-- Event that a labeled edge `(e, ℓ)` exhibits an off-central endpoint (`inl`) or excited
temporal plaquette (`inr t`). -/
def edgeBadEvent {Nτ M N : ℕ} [NeZero Nτ] [NeZero N] (e : Box3Edge (2 * M))
    (ℓ : Bool ⊕ ZMod Nτ) : Set (SUNTorusConfig Nτ (2 * M) N) :=
  match ℓ with
  | Sum.inl false => { U | sunTorusPolyakovHol U (box3ToTorus e.src) ∈ badRegion N (sectorRadius2 N) }
  | Sum.inl true => { U | sunTorusPolyakovHol U (box3ToTorus e.dst) ∈ badRegion N (sectorRadius2 N) }
  | Sum.inr t => { U | sunPlaqJumpThreshold Nτ N ≤
      hsDist N (sunTorusPlaqHol U (.temp t (box3ToTorus e.src) e.1.2)) 1 }

lemma measurableSet_edgeBadEvent {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (e : Box3Edge (2 * M)) (ℓ : Bool ⊕ ZMod Nτ) :
    MeasurableSet (edgeBadEvent (Nτ := Nτ) (M := M) (N := N) e ℓ) := by
  have hMeasBad : MeasurableSet (badRegion N (sectorRadius2 N)) :=
    measurableSet_badRegion N (sectorRadius2 N)
  cases ℓ with
  | inl b =>
    cases b
    · exact hMeasBad.preimage (continuous_sunTorusPolyakovHol _).measurable
    · exact hMeasBad.preimage (continuous_sunTorusPolyakovHol _).measurable
  | inr t =>
    exact (isClosed_le continuous_const
      ((continuous_hsDist_right N 1).comp (continuous_sunTorusPlaqHol _))).measurableSet

/-- Joint bad event for a contour `Γ ⊆ Box3Edge (2 * M)` equipped with edge labels `ℓ`. -/
def contourLabelEvent {Nτ M N : ℕ} [NeZero Nτ] [NeZero N] (Γ : Finset (Box3Edge (2 * M)))
    (ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ) : Set (SUNTorusConfig Nτ (2 * M) N) :=
  ⋂ e : { e // e ∈ Γ }, edgeBadEvent e.1 (ℓ e)

lemma measurableSet_contourLabelEvent {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (Γ : Finset (Box3Edge (2 * M))) (ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ) :
    MeasurableSet (contourLabelEvent (Nτ := Nτ) (M := M) (N := N) Γ ℓ) :=
  MeasurableSet.iInter fun e => measurableSet_edgeBadEvent e.1 (ℓ e)

/-- **Single Labeled-Contour Probability Bound:**
for `β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`, and `M ≥ 2 * N + 2`, every labeled contour `(Γ, ℓ)`
satisfies `ℙ(contourLabelEvent Γ ℓ) ≤ (sunPeierlsTarget Nτ N) ^ |Γ|`. -/
lemma sunPer_contourLabelEvent_prob_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (Γ : Finset (Box3Edge (2 * M))) (ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ) :
    sunPerExpectR Nτ (2 * M) N βt βs ((contourLabelEvent (Nτ := Nτ) (M := M) (N := N) Γ ℓ).indicator 1) ≤
      (sunPeierlsTarget Nτ N) ^ Γ.card := by
  classical
  let E_site : Finset { e // e ∈ Γ } := Finset.univ.filter fun e => (ℓ e).isLeft
  let E_plaq : Finset { e // e ∈ Γ } := Finset.univ.filter fun e => ¬ (ℓ e).isLeft
  have hSplitCard : E_site.card + E_plaq.card = Γ.card := by
    have h := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset { e // e ∈ Γ })) (p := fun e => (ℓ e).isLeft) (f := fun _ => (1 : ℕ))
    simpa [E_site, E_plaq, Finset.sum_const, smul_eq_mul, mul_one] using h
  by_cases hCase : Γ.card ≤ 2 * E_site.card
  · -- Majority site-bad: pigeonhole endpoint map (at most `6` edges per site)
    let siteOf (e : { e // e ∈ Γ }) : TorusSite (2 * M) :=
      match ℓ e with
      | Sum.inl false => box3ToTorus e.1.src
      | Sum.inl true => box3ToTorus e.1.dst
      | Sum.inr _ => box3ToTorus e.1.src
    let S : Finset (TorusSite (2 * M)) := E_site.image siteOf
    have hCardSite : E_site.card ≤ 6 * S.card := by
      let enc : { e : { e // e ∈ Γ } // e ∈ E_site } →
          { z : TorusSite (2 * M) // z ∈ S } × Bool × Fin 3 := fun ⟨e, he⟩ =>
        (⟨siteOf e, Finset.mem_image_of_mem siteOf he⟩,
          match ℓ e with | Sum.inl b => b | Sum.inr _ => false,
          e.1.1.2)
      have hInj : Function.Injective enc := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq => by
        have hL1 : (ℓ e₁).isLeft = true := (Finset.mem_filter.mp he₁).2
        have hL2 : (ℓ e₂).isLeft = true := (Finset.mem_filter.mp he₂).2
        cases hl1 : ℓ e₁ with
        | inr _ => simp [hl1] at hL1
        | inl b1 =>
          cases hl2 : ℓ e₂ with
          | inr _ => simp [hl2] at hL2
          | inl b2 =>
            have hSiteEq : siteOf e₁ = siteOf e₂ := congrArg (fun p => p.1.1) hEq
            have hBoolEq : b1 = b2 := by
              have hb := congrArg (fun p => p.2.1) hEq
              simpa [enc, hl1, hl2] using hb
            have hDirEq : e₁.1.1.2 = e₂.1.1.2 := congrArg (fun p => p.2.2) hEq
            subst hBoolEq
            have hSrcTorus : box3ToTorus e₁.1.src = box3ToTorus e₂.1.src := by
              cases b1
              · simpa [siteOf, hl1, hl2] using hSiteEq
              · have hDst : box3ToTorus e₁.1.dst = box3ToTorus e₂.1.dst := by
                  simpa [siteOf, hl1, hl2] using hSiteEq
                rw [box3ToTorus_dst_eq_stepTorus, box3ToTorus_dst_eq_stepTorus, hDirEq] at hDst
                simpa [unstepTorus_stepTorus] using congrArg (fun z => unstepTorus z e₂.1.1.2) hDst
            have hSrcEq : e₁.1.src = e₂.1.src := box3ToTorus_inj hSrcTorus
            exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext hSrcEq hDirEq)))
      calc E_site.card = Fintype.card { e : { e // e ∈ Γ } // e ∈ E_site } := (Fintype.card_coe _).symm
        _ ≤ Fintype.card ({ z : TorusSite (2 * M) // z ∈ S } × Bool × Fin 3) :=
            Fintype.card_le_of_injective enc hInj
        _ = 6 * S.card := by
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin]
            ring
    have hSub : contourLabelEvent (Nτ := Nτ) (M := M) (N := N) Γ ℓ ⊆
        { U | ∀ z ∈ S, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) } := fun U hU z hz => by
      rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
      have heU := Set.mem_iInter.mp hU e
      have hL : (ℓ e).isLeft = true := (Finset.mem_filter.mp he).2
      cases hl : ℓ e with
      | inr _ => simp [hl] at hL
      | inl b => cases b <;> simpa [siteOf, edgeBadEvent, hl] using heU
    have hMeasS : MeasurableSet { U : SUNTorusConfig Nτ (2 * M) N |
        ∀ z ∈ S, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) } := by
      have hEq : { U : SUNTorusConfig Nτ (2 * M) N |
          ∀ z ∈ S, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) } =
          ⋂ z ∈ S, (fun U => sunTorusPolyakovHol U z) ⁻¹' badRegion N (sectorRadius2 N) := by ext U; simp
      rw [hEq]
      exact Finset.measurableSet_biInter _ fun z _ =>
        (isClosed_badRegion N (sectorRadius2 N)).measurableSet.preimage (continuous_sunTorusPolyakovHol z).measurable
    have hMono := sunPerExpectR_indicator_mono βt βs (measurableSet_contourLabelEvent Γ ℓ) hMeasS hSub
    have hDis := sunPer_badSiteSet_prob_le (Nτ := Nτ) (M := M) (N := N) βt βs S
    set p := (sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ))
    have hE0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1) :=
      div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
        (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
    have hMeasEv : MeasurableSet (badEvenSiteEvent Nτ M N) := by
      have hEq : badEvenSiteEvent Nτ M N =
          ⋂ z ∈ Finset.univ.filter (fun z : TorusSite (2 * M) => ∀ a : Fin 3, (z a).val % 2 = 0),
            (fun U => sunTorusPolyakovHol U z) ⁻¹' badRegion N (sectorRadius2 N) := by
        ext U; simp [badEvenSiteEvent]
      rw [hEq]
      exact Finset.measurableSet_biInter _ fun z _ =>
        (isClosed_badRegion N (sectorRadius2 N)).measurableSet.preimage (continuous_sunTorusPolyakovHol z).measurable
    have hp0 : 0 ≤ p := Real.rpow_nonneg hE0 _
    have hp1 : p ≤ 1 := Real.rpow_le_one hE0 (sunPerExpectR_indicator_le_one βt βs _ hMeasEv) (by positivity)
    have hExpGe : (Γ.card : ℝ) / 96 ≤ (S.card : ℝ) / 8 := by
      have h12 : Γ.card ≤ 12 * S.card := by omega
      have h12' : (Γ.card : ℝ) ≤ 12 * (S.card : ℝ) := by exact_mod_cast h12
      linarith
    calc sunPerExpectR Nτ (2 * M) N βt βs ((contourLabelEvent Γ ℓ).indicator 1)
        ≤ p ^ ((S.card : ℝ) / 8) := hMono.trans hDis
      _ ≤ p ^ ((Γ.card : ℝ) / 96) := Real.rpow_le_rpow_of_exponent_ge' hp0 hp1 (by positivity) hExpGe
      _ = (p ^ ((1 : ℝ) / 96)) ^ Γ.card := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; congr 1; ring
      _ ≤ (sunPeierlsTarget Nτ N) ^ Γ.card :=
          pow_le_pow_left₀ (Real.rpow_nonneg hp0 _)
            (p_bad_rpow_96_le_of_ge_sunBetaDeconf hN hM hβs hβt) Γ.card
  · -- Majority plaquette-bad: pigeonhole over `(t, i) ∈ ZMod Nτ × Fin 3`
    have hPlaqGe : Γ.card ≤ 2 * E_plaq.card := by omega
    let cls (ti : ZMod Nτ × Fin 3) : Finset { e // e ∈ Γ } :=
      E_plaq.filter fun e => ℓ e = Sum.inr ti.1 ∧ e.1.1.2 = ti.2
    have hSumCls : ∑ ti : ZMod Nτ × Fin 3, (cls ti).card = E_plaq.card := by
      rw [← Finset.card_biUnion (by
        intro a _ b _ hne
        refine Finset.disjoint_filter.mpr fun e _ ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => hne ?_
        exact Prod.ext (Sum.inr.inj (ha1.symm.trans hb1)) (ha2.symm.trans hb2))]
      congr 1; ext e; simp only [cls, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, he, _, _⟩; exact he
      · intro he
        have hNL : ¬ (ℓ e).isLeft := (Finset.mem_filter.mp he).2
        cases hl : ℓ e with
        | inl _ => simp [hl] at hNL
        | inr t => exact ⟨(t, e.1.1.2), he, rfl, rfl⟩
    have hExTI : ∃ ti : ZMod Nτ × Fin 3, E_plaq.card ≤ (3 * Nτ) * (cls ti).card := by
      by_contra hAll; push Not at hAll
      have hLt : ∑ ti : ZMod Nτ × Fin 3, (3 * Nτ) * (cls ti).card <
          ∑ _ti : ZMod Nτ × Fin 3, E_plaq.card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ti _ => hAll ti
      rw [← Finset.mul_sum, hSumCls, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        ZMod.card, Fintype.card_fin, smul_eq_mul] at hLt
      nlinarith
    rcases hExTI with ⟨⟨t₀, i₀⟩, hTI⟩
    let Q : Finset (TorusSite (2 * M)) := (cls (t₀, i₀)).image fun e => box3ToTorus e.1.src
    have hQcard : Q.card = (cls (t₀, i₀)).card := Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq => by
      have hd1 : e₁.1.1.2 = i₀ := (Finset.mem_filter.mp he₁).2.2
      have hd2 : e₂.1.1.2 = i₀ := (Finset.mem_filter.mp he₂).2.2
      exact Subtype.ext (Subtype.ext (Prod.ext (box3ToTorus_inj hEq) (hd1.trans hd2.symm)))
    have hSub : contourLabelEvent (Nτ := Nτ) (M := M) (N := N) Γ ℓ ⊆
        { U | ∀ z ∈ Q, sunPlaqJumpThreshold Nτ N ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 } := by
      intro U hU z hz
      rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
      have heU := Set.mem_iInter.mp hU e
      rcases (Finset.mem_filter.mp he).2 with ⟨ht, hi⟩
      simpa [edgeBadEvent, ht, hi] using heU
    have hMeasQ : MeasurableSet { U : SUNTorusConfig Nτ (2 * M) N |
        ∀ z ∈ Q, sunPlaqJumpThreshold Nτ N ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 } := by
      have hEq : { U : SUNTorusConfig Nτ (2 * M) N |
          ∀ z ∈ Q, sunPlaqJumpThreshold Nτ N ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 } =
          ⋂ z ∈ Q, { U | sunPlaqJumpThreshold Nτ N ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 } := by
        ext U; simp
      rw [hEq]
      exact Finset.measurableSet_biInter _ fun z _ =>
        (isClosed_le continuous_const ((continuous_hsDist_right N 1).comp (continuous_sunTorusPlaqHol _))).measurableSet
    have hMono := sunPerExpectR_indicator_mono βt βs (measurableSet_contourLabelEvent Γ ℓ) hMeasQ hSub
    have hDis := sunPer_badPlaqSet_prob_le (Nτ := Nτ) (M := M) (N := N) βt βs
      (sunPlaqJumpThreshold Nτ N) t₀ i₀ Q
    set p := (sunPerExpectR Nτ (2 * M) N βt βs
      ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ (sunPlaqJumpThreshold Nτ N)).indicator 1)) ^
        (1 / (((2 * M) ^ 3 : ℕ) : ℝ))
    have hE0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs
        ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ (sunPlaqJumpThreshold Nτ N)).indicator 1) :=
      div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
        (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
    have hMeasTE : MeasurableSet (allTempPlaqTransEvenEvent Nτ M N t₀ i₀ (sunPlaqJumpThreshold Nτ N)) := by
      have hEq : allTempPlaqTransEvenEvent Nτ M N t₀ i₀ (sunPlaqJumpThreshold Nτ N) =
          ⋂ z ∈ transEvenSet M i₀, { U | sunPlaqJumpThreshold Nτ N ≤
            hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 } := by
        ext U; simp [allTempPlaqTransEvenEvent]
      rw [hEq]
      exact Finset.measurableSet_biInter _ fun z _ =>
        (isClosed_le continuous_const ((continuous_hsDist_right N 1).comp (continuous_sunTorusPlaqHol _))).measurableSet
    have hp0 : 0 ≤ p := Real.rpow_nonneg hE0 _
    have hp1 : p ≤ 1 := Real.rpow_le_one hE0 (sunPerExpectR_indicator_le_one βt βs _ hMeasTE) (by positivity)
    have hExpGe : (Γ.card : ℝ) / ((6 * Nτ : ℕ) : ℝ) ≤ (Q.card : ℝ) := by
      have h6 : Γ.card ≤ (6 * Nτ) * Q.card := by rw [hQcard]; nlinarith
      have h6' : (Γ.card : ℝ) ≤ ((6 * Nτ : ℕ) : ℝ) * (Q.card : ℝ) := by exact_mod_cast h6
      have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
      exact (div_le_iff₀' (by positivity : (0 : ℝ) < ((6 * Nτ : ℕ) : ℝ))).mpr h6'
    calc sunPerExpectR Nτ (2 * M) N βt βs ((contourLabelEvent Γ ℓ).indicator 1)
        ≤ p ^ Q.card := hMono.trans hDis
      _ = p ^ (Q.card : ℝ) := (Real.rpow_natCast p Q.card).symm
      _ ≤ p ^ ((Γ.card : ℝ) / ((6 * Nτ : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge' hp0 hp1 (by positivity) hExpGe
      _ = (p ^ (1 / ((6 * Nτ : ℕ) : ℝ))) ^ Γ.card := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; congr 1; ring
      _ ≤ (sunPeierlsTarget Nτ N) ^ Γ.card :=
          pow_le_pow_left₀ (Real.rpow_nonneg hp0 _)
            (p_plaq_rpow_6Ntau_le_of_ge_sunBetaDeconf hN hβs hβt t₀ i₀) Γ.card

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
