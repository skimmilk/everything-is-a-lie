/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.ComplexHiggsMoments
import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.SmallBetaAnalyticity

/-!
# Charge-1 Unified Complex Polymer Domain, Activities & Separate Holomorphicity

Defines the unified open complex domain `OmegaU1FS = OmegaSmallBetaU1 ∪ OmegaHiggsWedgeU1 ⊂ ℂ × ℂ`,
its real slice `OpenRegionU1FS`, the connected physical region
`RegionU1FS = StripSmallBetaU1 ∪ WedgeHiggsU1 ⊂ OpenRegionU1FS`, and the translation-invariant
complex/real plaquette-cluster polymer activities `zU1C`, `zU1R` for the 4D compact `U(1)` charge-1
Villain–Higgs model.

Proves:
1. Openness of `OmegaSmallBetaU1`, `OmegaHiggsWedgeU1`, `OmegaU1FS`, and `OpenRegionU1FS`, plus
   explicit inclusions `StripSmallBetaU1 ⊆ OmegaSmallBetaU1` and
   `WedgeHiggsU1 ⊆ OmegaHiggsWedgeU1`.
2. Exact real-slice agreement (`zU1R_ofReal`) and `ℤ⁴`-translation invariance (`zU1R_shift`),
   packaging `u1Q1PolymerSystem β κ : PlaqPolymerSystem4D`.
3. Joint continuity (`continuousOn_zU1C`) and separate complex holomorphicity
   (`differentiableAt_zU1C_fst`, `differentiableAt_zU1C_snd`) on ALL of `OmegaU1FS`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

/-! ### 1. Open Complex Domain `OmegaU1FS` & Real Connected Domain `RegionU1FS` -/

/-- Open complex small-`β` strip for the 4D `U(1)` charge-1 Villain–Higgs model (all `κ.re ∈ ℝ`). -/
def OmegaSmallBetaU1 : Set (ℂ × ℂ) :=
  {p | 0 < p.1.re ∧ |p.2.im| < 1 / 4 ∧ Real.exp (-invRe p.1 / 2) < 1 / 8 ∧
    (2 : ℝ) ^ 36 * (160 * Real.exp (-invRe p.1 / 2)) < 1}

/-- Open complex Higgs wedge for the 4D `U(1)` charge-1 Villain–Higgs model (every real `β > 0`
admits all sufficiently large `κ.re`). -/
def OmegaHiggsWedgeU1 : Set (ℂ × ℂ) :=
  {p | 0 < p.1.re ∧ (1 / 2 : ℝ) < (hatVillainC p.1 0).re ∧ |p.2.im| < 1 / 4 ∧ 1 < p.2.re ∧
    (2 : ℝ) ^ 36 * (184320 * villainTailBound (invRe p.1) / p.2.re) < 1}

/-- Unified open complex domain `OmegaSmallBetaU1 ∪ OmegaHiggsWedgeU1 ⊂ ℂ × ℂ`. -/
def OmegaU1FS : Set (ℂ × ℂ) := OmegaSmallBetaU1 ∪ OmegaHiggsWedgeU1

/-- Open real slice of `OmegaU1FS` in `(0, ∞) × ℝ`. -/
def OpenRegionU1FS : Set (ℝ × ℝ) := {p | ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaU1FS}

/-- Physical small-`β` strip (`0 < β ≤ 1 / 200`, all `κ ∈ ℝ`). -/
def StripSmallBetaU1 : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ 1 / 200}

/-- Physical Higgs wedge (`0 < β`, `2 ^ 58 * (β ^ 2 + 1) ≤ κ`). -/
def WedgeHiggsU1 : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ (2 : ℝ) ^ 58 * (p.1 ^ 2 + 1) ≤ p.2}

/-- Connected real region `StripSmallBetaU1 ∪ WedgeHiggsU1 ⊂ OpenRegionU1FS`. -/
def RegionU1FS : Set (ℝ × ℝ) := StripSmallBetaU1 ∪ WedgeHiggsU1

lemma villainTailBound_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ villainTailBound t := by
  unfold villainTailBound
  have hDen : 0 < 1 - Real.exp (-t / 4) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  positivity

lemma villainTailBound_le_quad {t : ℝ} (ht : 0 < t) :
    villainTailBound t ≤ 16 / t ^ 2 + 4 / t := by
  unfold villainTailBound
  have hExpGe : 1 + t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
  have hDenPos : 0 < 1 - Real.exp (-t / 4) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hExpInv : Real.exp (-t / 4) ≤ 1 / (1 + t / 4) := by
    rw [show -t / 4 = -(t / 4) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) hExpGe
  have hDenLo : (t / 4) / (1 + t / 4) ≤ 1 - Real.exp (-t / 4) := by
    have hEq : 1 - 1 / (1 + t / 4) = (t / 4) / (1 + t / 4) := by field_simp; ring
    linarith
  have hInvHi : 1 / (1 - Real.exp (-t / 4)) ≤ 4 / t + 1 := by
    have hEq : (1 + t / 4) / (t / 4) = 4 / t + 1 := by field_simp [ht.ne']
    rw [← hEq, one_div, div_eq_mul_inv]
    calc (1 - Real.exp (-t / 4))⁻¹ ≤ ((t / 4) / (1 + t / 4))⁻¹ := inv_anti₀ (by positivity) hDenLo
      _ = (1 + t / 4) * (t / 4)⁻¹ := by rw [inv_div, div_eq_mul_inv]
  calc 4 / (t * (1 - Real.exp (-t / 4)))
      = (4 / t) * (1 / (1 - Real.exp (-t / 4))) := by field_simp [ht.ne', hDenPos.ne']
    _ ≤ (4 / t) * (4 / t + 1) := mul_le_mul_of_nonneg_left hInvHi (by positivity)
    _ = 16 / t ^ 2 + 4 / t := by ring

lemma isOpen_omegaSmallBetaU1 : IsOpen OmegaSmallBetaU1 := by
  let U : Set (ℂ × ℂ) := {p | 0 < p.1.re ∧ |p.2.im| < 1 / 4}
  have hU : IsOpen U := (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const)
  have hContInv : ContinuousOn (fun p : ℂ × ℂ => invRe p.1) U := continuousOn_invRe.comp continuousOn_fst fun _ hp => hp.1
  have hContExp : ContinuousOn (fun p : ℂ × ℂ => Real.exp (-invRe p.1 / 2)) U :=
    Real.continuous_exp.continuousOn.comp ((hContInv.neg).div_const 2) (fun _ _ => Set.mem_univ _)
  have hContScaled : ContinuousOn (fun p : ℂ × ℂ => (2 : ℝ) ^ 36 * (160 * Real.exp (-invRe p.1 / 2))) U :=
    continuousOn_const.mul (continuousOn_const.mul hContExp)
  have h1 := hContExp.isOpen_inter_preimage hU (isOpen_Iio (a := (1 / 8 : ℝ)))
  have h2 := hContScaled.isOpen_inter_preimage hU (isOpen_Iio (a := (1 : ℝ)))
  have hEq : OmegaSmallBetaU1 = (U ∩ (fun p : ℂ × ℂ => Real.exp (-invRe p.1 / 2)) ⁻¹' Iio (1 / 8)) ∩
      (U ∩ (fun p : ℂ × ℂ => (2 : ℝ) ^ 36 * (160 * Real.exp (-invRe p.1 / 2))) ⁻¹' Iio 1) := by
    ext p; simp only [OmegaSmallBetaU1, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [hEq]; exact h1.inter h2

lemma isOpen_omegaHiggsWedgeU1 : IsOpen OmegaHiggsWedgeU1 := by
  let U : Set (ℂ × ℂ) := {p | 0 < p.1.re ∧ |p.2.im| < 1 / 4 ∧ 1 < p.2.re}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      ((isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd)) continuous_const).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)))
  have hOpenRe : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hContHat0 : ContinuousOn (fun p : ℂ × ℂ => (hatVillainC p.1 0).re) U := fun p hp => by
    have hAt : ContinuousAt (fun z : ℂ => hatVillainC z 0) p.1 :=
      ((differentiableOn_hatVillainC 0).differentiableAt (hOpenRe.mem_nhds hp.1)).continuousAt
    exact (Complex.continuous_re.continuousAt.comp (hAt.comp continuous_fst.continuousAt)).continuousWithinAt
  have hContRat : ContinuousOn (fun p : ℂ × ℂ => (2 : ℝ) ^ 36 * (184320 * villainTailBound (invRe p.1) / p.2.re)) U := fun p hp => by
    have hInvAt : ContinuousAt invRe p.1 := continuousOn_invRe.continuousAt (hOpenRe.mem_nhds hp.1)
    have hTailAt : ContinuousAt villainTailBound (invRe p.1) :=
      continuousOn_villainTailBound.continuousAt (isOpen_Ioi.mem_nhds (invRe_pos hp.1))
    have hNumAt : ContinuousAt (fun q : ℂ × ℂ => 184320 * villainTailBound (invRe q.1)) p :=
      continuousAt_const.mul ((hTailAt.comp hInvAt).comp continuous_fst.continuousAt)
    have hDenAt : ContinuousAt (fun q : ℂ × ℂ => q.2.re) p :=
      Complex.continuous_re.continuousAt.comp continuous_snd.continuousAt
    exact (continuousAt_const.mul (hNumAt.div hDenAt (by linarith [hp.2.2]))).continuousWithinAt
  have h1 := hContHat0.isOpen_inter_preimage hU (isOpen_Ioi (a := (1 / 2 : ℝ)))
  have h2 := hContRat.isOpen_inter_preimage hU (isOpen_Iio (a := (1 : ℝ)))
  have hEq : OmegaHiggsWedgeU1 =
      (U ∩ (fun p : ℂ × ℂ => (hatVillainC p.1 0).re) ⁻¹' Ioi (1 / 2)) ∩
      (U ∩ (fun p : ℂ × ℂ => (2 : ℝ) ^ 36 * (184320 * villainTailBound (invRe p.1) / p.2.re)) ⁻¹' Iio 1) := by
    ext p; simp only [OmegaHiggsWedgeU1, U, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    tauto
  rw [hEq]; exact h1.inter h2

lemma isOpen_omegaU1FS : IsOpen OmegaU1FS := isOpen_omegaSmallBetaU1.union isOpen_omegaHiggsWedgeU1

lemma isOpen_openRegionU1FS : IsOpen OpenRegionU1FS :=
  isOpen_omegaU1FS.preimage (Complex.continuous_ofReal.prodMap Complex.continuous_ofReal)

lemma mem_omegaU1FS_hatVillain_re_gt_half {p : ℂ × ℂ} (hp : p ∈ OmegaU1FS) :
    0 < p.1.re ∧ (1 / 2 : ℝ) < (hatVillainC p.1 0).re ∧ |p.2.im| < 1 / 4 := by
  rcases hp with h1 | h2
  · exact ⟨h1.1, (norm_etaVillainC_smallBeta h1.1 h1.2.2.1.le 0).1, h1.2.1⟩
  · exact ⟨h2.1, h2.2.1, h2.2.2.1⟩

lemma stripSmallBetaU1_subset_omegaSmallBetaU1 {p : ℝ × ℝ} (hp : p ∈ StripSmallBetaU1) :
    ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaSmallBetaU1 := by
  rcases hp with ⟨hβPos, hβLe⟩
  have hInv : (200 : ℝ) ≤ invRe (p.1 : ℂ) := by
    rw [invRe_ofReal hβPos, le_div_iff₀ hβPos]; linarith
  have hExp100 : Real.exp (-invRe (p.1 : ℂ) / 2) ≤ Real.exp (-100) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hPow44 : (2 : ℝ) ^ 36 * 160 ≤ Real.exp 44 := by
    have h1 : (2 : ℝ) ^ 36 * 160 ≤ (2 : ℝ) ^ 44 := by norm_num
    have h2 : (2 : ℝ) ^ 44 ≤ (Real.exp 1) ^ 44 := pow_le_pow_left₀ (by norm_num) h2le 44
    rw [← Real.exp_nat_mul] at h2; norm_num at h2; linarith
  have hSmall1 : Real.exp (-100) < 1 / 8 := by
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
      calc (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2le 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [show (1 / 8 : ℝ) = 8⁻¹ by norm_num, Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) (lt_of_le_of_lt h3 (Real.exp_lt_exp.mpr (by norm_num)))
  have hSmall2 : (2 : ℝ) ^ 36 * (160 * Real.exp (-invRe (p.1 : ℂ) / 2)) < 1 := by
    calc (2 : ℝ) ^ 36 * (160 * Real.exp (-invRe (p.1 : ℂ) / 2))
        = ((2 : ℝ) ^ 36 * 160) * Real.exp (-invRe (p.1 : ℂ) / 2) := by ring
      _ ≤ Real.exp 44 * Real.exp (-100) := mul_le_mul hPow44 hExp100 (Real.exp_pos _).le (by positivity)
      _ = Real.exp (-56) := by rw [← Real.exp_add]; norm_num
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact ⟨by simpa using hβPos, by simp, lt_of_le_of_lt hExp100 hSmall1, hSmall2⟩

lemma wedgeHiggsU1_subset_omegaHiggsWedgeU1 {p : ℝ × ℝ} (hp : p ∈ WedgeHiggsU1) :
    ((p.1 : ℂ), (p.2 : ℂ)) ∈ OmegaHiggsWedgeU1 := by
  rcases hp with ⟨hβPos, hκGe⟩
  have hκGt1 : 1 < p.2 := by
    have h1 : (2 : ℝ) ^ 58 * 1 ≤ (2 : ℝ) ^ 58 * (p.1 ^ 2 + 1) := by nlinarith [sq_nonneg p.1]
    have h2 : (1 : ℝ) < (2 : ℝ) ^ 58 * 1 := by norm_num
    linarith
  have hRe0 : (1 / 2 : ℝ) < (hatVillainC (p.1 : ℂ) 0).re := by
    rw [hatVillainC_ofReal hβPos, Complex.ofReal_re]
    linarith [hatVillainR_zero_ge_one hβPos]
  have hTail : villainTailBound (invRe (p.1 : ℂ)) ≤ 20 * (p.1 ^ 2 + 1) := by
    rw [invRe_ofReal hβPos]
    have h1 := villainTailBound_le_quad (one_div_pos.mpr hβPos)
    have hEq : 16 / (1 / p.1) ^ 2 + 4 / (1 / p.1) = 16 * p.1 ^ 2 + 4 * p.1 := by field_simp [hβPos.ne']
    rw [hEq] at h1
    have hLin : p.1 ≤ p.1 ^ 2 + 1 := by nlinarith [sq_nonneg (p.1 - 1)]
    linarith
  have hSmall : (2 : ℝ) ^ 36 * (184320 * villainTailBound (invRe (p.1 : ℂ)) / p.2) < 1 := by
    rw [show (2 : ℝ) ^ 36 * (184320 * villainTailBound (invRe (p.1 : ℂ)) / p.2) =
        ((2 : ℝ) ^ 36 * 184320 * villainTailBound (invRe (p.1 : ℂ))) / p.2 by ring,
      div_lt_one (by linarith)]
    have hNum : (2 : ℝ) ^ 36 * 184320 * villainTailBound (invRe (p.1 : ℂ)) ≤
        (2 : ℝ) ^ 36 * 184320 * (20 * (p.1 ^ 2 + 1)) :=
      mul_le_mul_of_nonneg_left hTail (by positivity)
    have hConst : (2 : ℝ) ^ 36 * 184320 * 20 < (2 : ℝ) ^ 58 := by norm_num
    nlinarith [sq_nonneg p.1]
  exact ⟨by simpa using hβPos, hRe0, by simp, by simpa using hκGt1, by simpa using hSmall⟩

lemma regionU1FS_subset_openRegionU1FS : RegionU1FS ⊆ OpenRegionU1FS := fun _ hp =>
  hp.elim (fun h => Or.inl (stripSmallBetaU1_subset_omegaSmallBetaU1 h))
    (fun h => Or.inr (wedgeHiggsU1_subset_omegaHiggsWedgeU1 h))

/-! ### 2. Ambient Plaquette Angle, Cluster Activities & Translation Invariance -/

/-- Oriented 4D plaquette holonomy `(d₁ A)_p ∈ U(1)` on ambient link configurations `LinkZ4 → U1`. -/
def plaqAngleZ4 (A : LinkZ4 → U1) (p : PlaqZ4) : U1 :=
  A (p.1.1.1, p.2) + A (p.1.1.2, stepZ4 p.2 p.1.1.1) -
    A (p.1.1.1, stepZ4 p.2 p.1.1.2) - A (p.1.1.2, p.2)

/-- Zero-extension of a finite-link-set `U(1)` configuration `E → U1` to all of `LinkZ4`. -/
def extLinkCfg {E : Finset LinkZ4} (A : E → U1) : LinkZ4 → U1 :=
  fun e => if h : e ∈ E then A ⟨e, h⟩ else 0

lemma continuous_extLinkCfg_apply {E : Finset LinkZ4} (e : LinkZ4) :
    Continuous (fun A : E → U1 => extLinkCfg A e) := by
  unfold extLinkCfg; split_ifs with h
  · exact continuous_apply (⟨e, h⟩ : E)
  · exact continuous_const

lemma continuous_plaqAngleZ4_ext {E : Finset LinkZ4} (p : PlaqZ4) :
    Continuous (fun A : E → U1 => plaqAngleZ4 (extLinkCfg A) p) := by
  unfold plaqAngleZ4
  exact (((continuous_extLinkCfg_apply _).add (continuous_extLinkCfg_apply _)).sub
    (continuous_extLinkCfg_apply _)).sub (continuous_extLinkCfg_apply _)

/-- Links touched by a finite set of ambient 4D plaquettes `S`. -/
def plaqSetLinksZ4 (S : Finset PlaqZ4) : Finset LinkZ4 := S.biUnion plaqEdgesZ4

lemma card_plaqSetLinksZ4_le (S : Finset PlaqZ4) : (plaqSetLinksZ4 S).card ≤ 4 * S.card := by
  calc (plaqSetLinksZ4 S).card ≤ ∑ p ∈ S, (plaqEdgesZ4 p).card := Finset.card_biUnion_le
    _ = ∑ _p ∈ S, 4 := Finset.sum_congr rfl fun p _ => card_plaqEdgesZ4 p
    _ = 4 * S.card := by simp; ring

/-- Product Haar probability measure on `E → U1` for any finite set of ambient links `E`. -/
def μLinkSetZ4 (E : Finset LinkZ4) : Measure (E → U1) :=
  Measure.pi fun _ : E => u1HaarMeasure

instance instProbμLinkSetZ4 (E : Finset LinkZ4) : IsProbabilityMeasure (μLinkSetZ4 E) := by
  unfold μLinkSetZ4; infer_instance

/-- Complex polymer activity `zU1C (β, κ) γ` of a link-connected plaquette cluster `γ : PlaqClusterZ4`. -/
def zU1C (p : ℂ × ℂ) (γ : PlaqClusterZ4) : ℂ :=
  ((z1HiggsC p.2) ^ (plaqSetLinksZ4 γ.plaqs).card)⁻¹ *
    ∫ A : plaqSetLinksZ4 γ.plaqs → U1,
      (∏ q ∈ γ.plaqs, etaVillainC p.1 (plaqAngleZ4 (extLinkCfg A) q)) *
        (∏ e : plaqSetLinksZ4 γ.plaqs, higgsLinkWeightC p.2 (A e)) ∂(μLinkSetZ4 (plaqSetLinksZ4 γ.plaqs))

/-- Real polymer activity `zU1R β κ γ` of `γ : PlaqClusterZ4`. -/
def zU1R (β κ : ℝ) (γ : PlaqClusterZ4) : ℝ :=
  ((z1HiggsR κ) ^ (plaqSetLinksZ4 γ.plaqs).card)⁻¹ *
    ∫ A : plaqSetLinksZ4 γ.plaqs → U1,
      (∏ q ∈ γ.plaqs, etaVillainR β (plaqAngleZ4 (extLinkCfg A) q)) *
        (∏ e : plaqSetLinksZ4 γ.plaqs, Real.exp (κ * u1Cos (A e))) ∂(μLinkSetZ4 (plaqSetLinksZ4 γ.plaqs))

lemma zU1R_ofReal {β : ℝ} (hβ : 0 < β) (κ : ℝ) (γ : PlaqClusterZ4) :
    (zU1R β κ γ : ℂ) = zU1C ((β : ℂ), (κ : ℂ)) γ := by
  unfold zU1R zU1C
  set E := plaqSetLinksZ4 γ.plaqs
  have hContR : Continuous (fun A : E → U1 =>
      (∏ q ∈ γ.plaqs, etaVillainR β (plaqAngleZ4 (extLinkCfg A) q)) *
        (∏ e : E, Real.exp (κ * u1Cos (A e)))) :=
    (continuous_finsetProd _ fun q _ =>
      (((continuous_hatVillainR β).comp (continuous_plaqAngleZ4_ext q)).div_const _).sub continuous_const).mul
      (continuous_finsetProd _ fun e _ => Real.continuous_exp.comp
        (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e))))
  have hIntC := Complex.ofRealCLM.integral_comp_comm
    (hContR.integrable_of_hasCompactSupport (μ := μLinkSetZ4 E) (HasCompactSupport.of_compactSpace _))
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, ← z1HiggsC_ofReal]
  congr 1; change Complex.ofRealCLM _ = _
  rw [← hIntC]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  change (((∏ q ∈ γ.plaqs, etaVillainR β (plaqAngleZ4 (extLinkCfg A) q)) *
    (∏ e : E, Real.exp (κ * u1Cos (A e))) : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
  congr 1
  · exact Finset.prod_congr rfl fun q _ => (etaVillainC_ofReal hβ _).symm
  · exact Finset.prod_congr rfl fun e _ => by unfold higgsLinkWeightC; rw [Complex.ofReal_exp, Complex.ofReal_mul]

lemma plaqSetLinksZ4_shift (w : SiteZ4) (S : Finset PlaqZ4) :
    plaqSetLinksZ4 (S.map (shiftPlaqZ4 w)) = (plaqSetLinksZ4 S).map (shiftLinkZ4 w) := by
  ext e; simp only [plaqSetLinksZ4, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
    rw [shiftPlaqZ4_edges, Finset.mem_map] at he
    rcases he with ⟨e₀, he₀, rfl⟩; exact ⟨e₀, ⟨p, hp, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨p, hp, he₀⟩, rfl⟩
    exact ⟨shiftPlaqZ4 w p, ⟨p, hp, rfl⟩, by rw [shiftPlaqZ4_edges]; exact Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩

private def shiftLinkSetEquiv (w : SiteZ4) {E Ew : Finset LinkZ4} (hEw : Ew = E.map (shiftLinkZ4 w)) :
    E ≃ Ew where
  toFun x := ⟨shiftLinkZ4 w x.1, hEw ▸ Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    ⟨((y.1).1, shiftSiteZ4 (fun ρ => -w ρ) (y.1).2), by
      have hy : y.1 ∈ E.map (shiftLinkZ4 w) := hEw ▸ y.2
      rcases Finset.mem_map.mp hy with ⟨x, hx, hEq⟩
      have hBack : ((y.1).1, shiftSiteZ4 (fun ρ => -w ρ) (y.1).2) = x := by
        rw [← hEq]; exact Prod.ext rfl (funext fun ρ => by simp [shiftLinkZ4_apply, shiftSiteZ4])
      rwa [hBack]⟩
  left_inv x := Subtype.ext (Prod.ext rfl (funext fun ρ => by simp [shiftLinkZ4_apply, shiftSiteZ4]))
  right_inv y := Subtype.ext (Prod.ext rfl (funext fun ρ => by simp [shiftLinkZ4_apply, shiftSiteZ4]))

lemma zU1R_shift (β κ : ℝ) (w : SiteZ4) (γ : PlaqClusterZ4) :
    zU1R β κ (shiftClusterZ4 w γ) = zU1R β κ γ := by
  unfold zU1R; set E := plaqSetLinksZ4 γ.plaqs; set Ew := plaqSetLinksZ4 (shiftClusterZ4 w γ).plaqs
  have hEw : Ew = E.map (shiftLinkZ4 w) := plaqSetLinksZ4_shift w γ.plaqs
  rw [show Ew.card = E.card by rw [hEw, Finset.card_map]]; congr 1
  let eEquiv : E ≃ Ew := shiftLinkSetEquiv w hEw
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Ew => U1) eEquiv) (μLinkSetZ4 E) (μLinkSetZ4 Ew) := by
    unfold μLinkSetZ4; exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : Ew => u1HaarMeasure) eEquiv
  rw [← hmp.integral_comp']; refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  let Aw : Ew → U1 := MeasurableEquiv.piCongrLeft (fun _ : Ew => U1) eEquiv A
  have hAw : ∀ x : E, Aw (eEquiv x) = A x := fun x => MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Ew => U1) eEquiv A x
  have hExt : ∀ e ∈ E, extLinkCfg Aw (shiftLinkZ4 w e) = extLinkCfg A e := fun e he => by
    have hew : shiftLinkZ4 w e ∈ Ew := hEw ▸ Finset.mem_map.mpr ⟨e, he, rfl⟩
    simp only [extLinkCfg, dif_pos hew, dif_pos he]; exact hAw ⟨e, he⟩
  have hShiftStep : ∀ (v : SiteZ4) (μ : Fin 4), stepZ4 (shiftSiteZ4 w v) μ = shiftSiteZ4 w (stepZ4 v μ) := fun v μ => by
    funext ρ; by_cases h : ρ = μ <;> simp [stepZ4, shiftSiteZ4, h]; ring
  have hPlaq : ∀ q ∈ γ.plaqs, plaqAngleZ4 (extLinkCfg Aw) (shiftPlaqZ4 w q) = plaqAngleZ4 (extLinkCfg A) q := fun q hq => by
    have hMem : ∀ e ∈ plaqEdgesZ4 q, e ∈ E := fun e he => Finset.mem_biUnion.mpr ⟨q, hq, he⟩
    unfold plaqAngleZ4; simp only [shiftPlaqZ4_apply, hShiftStep]
    have h1 := hExt (q.1.1.1, q.2) (hMem _ (by simp [plaqEdgesZ4]))
    have h2 := hExt (q.1.1.2, stepZ4 q.2 q.1.1.1) (hMem _ (by simp [plaqEdgesZ4]))
    have h3 := hExt (q.1.1.1, stepZ4 q.2 q.1.1.2) (hMem _ (by simp [plaqEdgesZ4]))
    have h4 := hExt (q.1.1.2, q.2) (hMem _ (by simp [plaqEdgesZ4]))
    simp only [shiftLinkZ4_apply] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  change (∏ q ∈ (shiftClusterZ4 w γ).plaqs, etaVillainR β (plaqAngleZ4 (extLinkCfg Aw) q)) * (∏ y : Ew, Real.exp (κ * u1Cos (Aw y))) =
    (∏ q ∈ γ.plaqs, etaVillainR β (plaqAngleZ4 (extLinkCfg A) q)) * (∏ x : E, Real.exp (κ * u1Cos (A x)))
  congr 1
  · change ∏ q ∈ γ.plaqs.map (shiftPlaqZ4 w), _ = _
    rw [Finset.prod_map]; exact Finset.prod_congr rfl fun q hq => congrArg (etaVillainR β) (hPlaq q hq)
  · exact (Fintype.prod_equiv eEquiv (fun x : E => Real.exp (κ * u1Cos (A x)))
      (fun y : Ew => Real.exp (κ * u1Cos (Aw y))) fun x => by rw [hAw x]).symm

/-- 4D `U(1)` charge-1 Villain–Higgs plaquette-cluster polymer system as a `PlaqPolymerSystem4D`. -/
def u1Q1PolymerSystem (β κ : ℝ) : PlaqPolymerSystem4D where
  P := PlaqClusterZ4
  decEq := inferInstance
  plaqs := PlaqClusterZ4.plaqs
  plaqs_inj := fun _ _ h => PlaqClusterZ4.ext h
  nonempty := PlaqClusterZ4.nonempty
  connected := PlaqClusterZ4.connected
  shift := shiftClusterZ4
  plaqs_shift := fun _ _ => rfl
  polymersIn := clustersIn
  mem_polymersIn_iff := mem_clustersIn_iff
  zR := zU1R β κ
  zR_shift := zU1R_shift β κ

/-! ### 3. Joint Continuity & Separate Holomorphicity of `zU1C` on `OmegaU1FS` -/

private lemma differentiableAt_integral_of_uniform_bound {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [CompactSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {H : ℂ → X → ℂ} {z₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hCont : ContinuousOn (fun p : ℂ × X => H p.1 p.2) (closedBall z₀ r ×ˢ Set.univ))
    (hDiff : ∀ x : X, DifferentiableOn ℂ (fun z => H z x) (ball z₀ r))
    (hBnd : ∀ z ∈ closedBall z₀ r, ∀ x : X, ‖H z x‖ ≤ M) :
    DifferentiableAt ℂ (fun z => ∫ x, H z x ∂μ) z₀ := by
  have hr2 : 0 < r / 2 := half_pos hr
  have hSubBall : ∀ z ∈ ball z₀ (r / 2), closedBall z (r / 2) ⊆ closedBall z₀ r := fun z hz w hw => by
    rw [mem_closedBall] at hw ⊢; rw [mem_ball] at hz
    exact (dist_triangle w z z₀).trans (by linarith)
  have hSubOpen : ∀ z ∈ ball z₀ (r / 2), ball z (r / 2) ⊆ ball z₀ r := fun z hz w hw => by
    rw [mem_ball] at hz hw ⊢; exact (dist_triangle w z z₀).trans_lt (by linarith)
  have hDerivBnd : ∀ z ∈ ball z₀ (r / 2), ∀ x : X, ‖deriv (fun w => H w x) z‖ ≤ M / (r / 2) := fun z hz x => by
    have hDOn : DiffContOnCl ℂ (fun w => H w x) (ball z (r / 2)) := by
      refine ⟨(hDiff x).mono (hSubOpen z hz), ?_⟩
      rw [closure_ball z hr2.ne']
      exact (hCont.comp (continuousOn_id.prodMk continuousOn_const)
        fun w hw => ⟨hSubBall z hz hw, Set.mem_univ _⟩)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 hDOn fun w hw =>
      hBnd w (hSubBall z hz (sphere_subset_closedBall hw)) x
  have hContX : ∀ z ∈ ball z₀ (r / 2), Continuous (fun x : X => H z x) := fun z hz =>
    continuousOn_univ.mp (hCont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x _ => ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hz), Set.mem_univ _⟩)
  have hMeasDeriv : AEStronglyMeasurable (fun x : X => deriv (fun w => H w x) z₀) μ := by
    let g : ℕ → X → ℂ := fun n x =>
      let h : ℂ := ((r / (4 * ((n : ℝ) + 1)) : ℝ) : ℂ)
      (H (z₀ + h) x - H z₀ x) / h
    have hgMeas : ∀ n : ℕ, AEStronglyMeasurable (g n) μ := fun n => by
      have hzIn : z₀ + ((r / (4 * ((n : ℝ) + 1)) : ℝ) : ℂ) ∈ ball z₀ (r / 2) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      exact (((hContX _ hzIn).sub (hContX z₀ (mem_ball_self hr2))).div_const _).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hgMeas (Filter.Eventually.of_forall fun x => ?_)
    have hD := ((hDiff x z₀ (mem_ball_self hr)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasDerivAt
    have hSlope := hD.tendsto_slope_zero
    have hSeqR : Tendsto (fun n : ℕ => r / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (r / 4) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (r / 4)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n => ?_; push_cast; rw [div_div]
    have hSeqC : Tendsto (fun n : ℕ => ((r / (4 * ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => ((r / (4 * ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hSeqR
        simpa only [Complex.ofReal_zero] using h0
      · change ((r / (4 * ((n : ℝ) + 1)) : ℝ) : ℂ) ≠ 0
        exact Complex.ofReal_ne_zero.mpr (by positivity)
    refine (hSlope.comp hSeqC).congr fun n => ?_
    dsimp only [g, Function.comp_apply]
    rw [smul_eq_mul, inv_mul_eq_div]
  have hRes := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := H) (F' := fun z x => deriv (fun w => H w x) z)
    (bound := fun _ : X => M / (r / 2))
    (Metric.ball_mem_nhds z₀ hr2)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr2) fun z hz => (hContX z hz).aestronglyMeasurable)
    ((hContX z₀ (mem_ball_self hr2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hMeasDeriv
    (Filter.Eventually.of_forall fun x z hz => hDerivBnd z hz x)
    (integrable_const _)
    (Filter.Eventually.of_forall fun x z hz =>
      ((hDiff x z (ball_subset_ball (by linarith) hz)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hz))).hasDerivAt)
  exact hRes.2.differentiableAt

private lemma continuousAt_etaVillainC_pair {β : ℂ} (hβ : 0 < β.re)
    (hRe0 : (1 / 2 : ℝ) < (hatVillainC β 0).re) (u : U1) :
    ContinuousAt (fun q : ℂ × U1 => etaVillainC q.1 q.2) (β, u) := by
  have hOpen : IsOpen ({z : ℂ | 0 < z.re} ×ˢ (Set.univ : Set U1)) :=
    (isOpen_lt continuous_const Complex.continuous_re).prod isOpen_univ
  have hNum : ContinuousAt (fun q : ℂ × U1 => hatVillainC q.1 q.2) (β, u) :=
    continuousOn_hatVillainC.continuousAt (hOpen.mem_nhds ⟨hβ, Set.mem_univ _⟩)
  have hDen : ContinuousAt (fun q : ℂ × U1 => hatVillainC q.1 0) (β, u) :=
    ContinuousAt.comp (g := fun q : ℂ × U1 => hatVillainC q.1 q.2) (f := fun q : ℂ × U1 => (q.1, (0 : U1)))
      (continuousOn_hatVillainC.continuousAt (hOpen.mem_nhds (x := (β, (0 : U1))) ⟨hβ, Set.mem_univ _⟩))
      (continuousAt_fst.prodMk continuousAt_const)
  have hNe : hatVillainC β 0 ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
  exact (hNum.div hDen hNe).sub continuousAt_const

private lemma continuousAt_prod_finset {α β : Type*} [TopologicalSpace α] [DecidableEq β]
    (s : Finset β) {f : β → α → ℂ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∏ i ∈ s, f i x) a := by
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert b t hb ih =>
    have hEq : (fun x => ∏ i ∈ insert b t, f i x) = fun x => f b x * ∏ i ∈ t, f i x :=
      funext fun _ => Finset.prod_insert hb
    rw [hEq]; exact (hf b (Finset.mem_insert_self b t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_zU1C_integrand (γ : PlaqClusterZ4) {p : ℂ × ℂ} (hp : p ∈ OmegaU1FS)
    (A : plaqSetLinksZ4 γ.plaqs → U1) :
    ContinuousAt (fun q : (ℂ × ℂ) × (plaqSetLinksZ4 γ.plaqs → U1) =>
      (∏ p₀ ∈ γ.plaqs, etaVillainC q.1.1 (plaqAngleZ4 (extLinkCfg q.2) p₀)) *
        (∏ e : plaqSetLinksZ4 γ.plaqs, higgsLinkWeightC q.1.2 (q.2 e))) (p, A) := by
  have hRe := mem_omegaU1FS_hatVillain_re_gt_half hp
  have h1 : ContinuousAt (fun q : (ℂ × ℂ) × (plaqSetLinksZ4 γ.plaqs → U1) =>
      ∏ p₀ ∈ γ.plaqs, etaVillainC q.1.1 (plaqAngleZ4 (extLinkCfg q.2) p₀)) (p, A) :=
    continuousAt_prod_finset _ fun p₀ _ =>
      ContinuousAt.comp (g := fun q : ℂ × U1 => etaVillainC q.1 q.2)
        (f := fun q : (ℂ × ℂ) × (plaqSetLinksZ4 γ.plaqs → U1) => (q.1.1, plaqAngleZ4 (extLinkCfg q.2) p₀))
        (continuousAt_etaVillainC_pair hRe.1 hRe.2.1 (plaqAngleZ4 (extLinkCfg A) p₀))
        ((continuousAt_fst.comp continuousAt_fst).prodMk
          ((continuous_plaqAngleZ4_ext p₀).continuousAt.comp continuousAt_snd))
  have h2 : ContinuousAt (fun q : (ℂ × ℂ) × (plaqSetLinksZ4 γ.plaqs → U1) =>
      ∏ e : plaqSetLinksZ4 γ.plaqs, higgsLinkWeightC q.1.2 (q.2 e)) (p, A) :=
    continuousAt_prod_finset _ fun e _ =>
      Complex.continuous_exp.continuousAt.comp
        ((continuousAt_snd.comp continuousAt_fst).mul
          (Complex.continuous_ofReal.continuousAt.comp
            (continuous_u1Cos.continuousAt.comp ((continuous_apply e).continuousAt.comp continuousAt_snd))))
  exact h1.mul h2

private lemma continuousOn_zU1C_integrand (γ : PlaqClusterZ4) :
    ContinuousOn (fun q : (ℂ × ℂ) × (plaqSetLinksZ4 γ.plaqs → U1) =>
      (∏ p₀ ∈ γ.plaqs, etaVillainC q.1.1 (plaqAngleZ4 (extLinkCfg q.2) p₀)) *
        (∏ e : plaqSetLinksZ4 γ.plaqs, higgsLinkWeightC q.1.2 (q.2 e)))
      (OmegaU1FS ×ˢ Set.univ) := fun q hq => (continuousAt_zU1C_integrand γ hq.1 q.2).continuousWithinAt

/-- Joint continuity of `(β, κ) ↦ zU1C (β, κ) γ` on `OmegaU1FS`. -/
theorem continuousOn_zU1C (γ : PlaqClusterZ4) : ContinuousOn (fun p => zU1C p γ) OmegaU1FS := by
  intro p₀ hp₀
  set E := plaqSetLinksZ4 γ.plaqs
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_omegaU1FS p₀ hp₀
  let K : Set (ℂ × ℂ) := closedBall p₀ (δ / 2)
  have hKsub : K ⊆ OmegaU1FS := fun q hq => hBall (by
    rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hq) (half_lt_self hδ))
  let F : (ℂ × ℂ) × (E → U1) → ℂ := fun q =>
    (∏ p ∈ γ.plaqs, etaVillainC q.1.1 (plaqAngleZ4 (extLinkCfg q.2) p)) * (∏ e : E, higgsLinkWeightC q.1.2 (q.2 e))
  have hFCont : ContinuousOn F (K ×ˢ Set.univ) := (continuousOn_zU1C_integrand γ).mono (Set.prod_mono hKsub Subset.rfl)
  have hUC := ((isCompact_closedBall p₀ (δ / 2)).prod isCompact_univ).uniformContinuousOn_of_continuous hFCont
  have hIntCont : ContinuousAt (fun p : ℂ × ℂ => ∫ A : E → U1, F (p, A) ∂(μLinkSetZ4 E)) p₀ := by
    rw [Metric.continuousAt_iff]; intro ε hε; rw [Metric.uniformContinuousOn_iff] at hUC
    obtain ⟨η, hη, hUCη⟩ := hUC (ε / 2) (half_pos hε)
    refine ⟨min (δ / 2) η, lt_min (half_pos hδ) hη, fun p hp => ?_⟩
    have hpK : p ∈ K := mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hp (min_le_left _ _)))
    have hp₀K : p₀ ∈ K := mem_closedBall_self (half_pos hδ).le
    have hInt : ∀ q ∈ K, Integrable (fun A : E → U1 => F (q, A)) (μLinkSetZ4 E) := fun q hq =>
      (continuous_iff_continuousAt.mpr fun A =>
        (continuousAt_zU1C_integrand γ (hKsub hq) A).comp (continuousAt_const.prodMk continuousAt_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [dist_eq_norm, ← integral_sub (hInt p hpK) (hInt p₀ hp₀K)]
    have hLe : ‖∫ A : E → U1, (F (p, A) - F (p₀, A)) ∂(μLinkSetZ4 E)‖ ≤ ε / 2 :=
      (norm_integral_le_integral_norm _).trans ((integral_mono ((hInt p hpK).sub (hInt p₀ hp₀K)).norm
        (integrable_const _) fun A => by
          have hD : dist (p, A) (p₀, A) < η := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact lt_of_lt_of_le hp (min_le_right _ _)
          have hF := hUCη (p, A) ⟨hpK, Set.mem_univ _⟩ (p₀, A) ⟨hp₀K, Set.mem_univ _⟩ hD
          rw [dist_eq_norm] at hF; exact hF.le).trans (by simp))
    linarith
  have hPreCont : ContinuousAt (fun p : ℂ × ℂ => ((z1HiggsC p.2) ^ E.card)⁻¹) p₀ := by
    have hZNe : z1HiggsC p₀.2 ≠ 0 :=
      Complex.slitPlane_ne_zero (z1HiggsC_slitPlane_and_ratio (mem_omegaU1FS_hatVillain_re_gt_half hp₀).2.2).2.1
    exact (((differentiable_z1HiggsC p₀.2).continuousAt.comp continuous_snd.continuousAt).pow E.card).inv₀
      (pow_ne_zero E.card hZNe)
  exact (hPreCont.mul hIntCont).continuousWithinAt

private lemma differentiableAt_etaVillainC {β : ℂ} (hβ : 0 < β.re)
    (hRe0 : (1 / 2 : ℝ) < (hatVillainC β 0).re) (u : U1) :
    DifferentiableAt ℂ (fun ζ => etaVillainC ζ u) β := by
  have hOpen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hHat0Ne : hatVillainC β 0 ≠ 0 :=
    Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
  exact (((differentiableOn_hatVillainC u).differentiableAt (hOpen.mem_nhds hβ)).div
    ((differentiableOn_hatVillainC 0).differentiableAt (hOpen.mem_nhds hβ)) hHat0Ne).sub
    (differentiableAt_const _)

/-- Separate holomorphicity of `β ↦ zU1C (β, κ) γ` on `OmegaU1FS`. -/
theorem differentiableAt_zU1C_fst (γ : PlaqClusterZ4) {p : ℂ × ℂ} (hp : p ∈ OmegaU1FS) :
    DifferentiableAt ℂ (fun β => zU1C (β, p.2) γ) p.1 := by
  set E := plaqSetLinksZ4 γ.plaqs
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_omegaU1FS p hp
  have hSub : ∀ β ∈ closedBall p.1 (δ / 2), (β, p.2) ∈ OmegaU1FS := fun β hβ => hBall (by
    rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact lt_of_le_of_lt (mem_closedBall.mp hβ) (half_lt_self hδ))
  let H : ℂ → (E → U1) → ℂ := fun β A =>
    (∏ q ∈ γ.plaqs, etaVillainC β (plaqAngleZ4 (extLinkCfg A) q)) * (∏ e : E, higgsLinkWeightC p.2 (A e))
  have hContH : ContinuousOn (fun x : ℂ × (E → U1) => H x.1 x.2) (closedBall p.1 (δ / 2) ×ˢ Set.univ) :=
    fun x hx => (ContinuousAt.comp (f := fun y : ℂ × (E → U1) => ((y.1, p.2), y.2))
      (continuousAt_zU1C_integrand γ (hSub x.1 hx.1) x.2)
      ((continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd)).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p.1 (δ / 2)).prod isCompact_univ).exists_bound_of_continuousOn hContH
  have hDiffH : ∀ A : E → U1, DifferentiableOn ℂ (fun β => H β A) (ball p.1 (δ / 2)) := fun A β hβ => by
    have hRe0 := mem_omegaU1FS_hatVillain_re_gt_half (hSub β (ball_subset_closedBall hβ))
    have hProd : DifferentiableAt ℂ (fun ζ => ∏ q ∈ γ.plaqs, etaVillainC ζ (plaqAngleZ4 (extLinkCfg A) q)) β := by
      clear hM hContH hSub hBall hδ hβ
      induction γ.plaqs using Finset.induction_on with
      | empty => simp [differentiableAt_const]
      | insert q s hq ih =>
        have hEq : (fun ζ => ∏ r ∈ insert q s, etaVillainC ζ (plaqAngleZ4 (extLinkCfg A) r)) =
            fun ζ => etaVillainC ζ (plaqAngleZ4 (extLinkCfg A) q) * ∏ r ∈ s, etaVillainC ζ (plaqAngleZ4 (extLinkCfg A) r) :=
          funext fun _ => Finset.prod_insert hq
        rw [hEq]; exact (differentiableAt_etaVillainC hRe0.1 hRe0.2.1 _).mul ih
    exact (hProd.mul (differentiableAt_const _)).differentiableWithinAt
  change DifferentiableAt ℂ (fun β => ((z1HiggsC p.2) ^ E.card)⁻¹ * ∫ A : E → U1, H β A ∂(μLinkSetZ4 E)) p.1
  exact (differentiableAt_const _).mul
    (differentiableAt_integral_of_uniform_bound (μLinkSetZ4 E) (half_pos hδ) hContH hDiffH
      fun β hβ A => hM (β, A) ⟨hβ, Set.mem_univ _⟩)

/-- Separate holomorphicity of `κ ↦ zU1C (β, κ) γ` on `OmegaU1FS`. -/
theorem differentiableAt_zU1C_snd (γ : PlaqClusterZ4) {p : ℂ × ℂ} (hp : p ∈ OmegaU1FS) :
    DifferentiableAt ℂ (fun κ => zU1C (p.1, κ) γ) p.2 := by
  set E := plaqSetLinksZ4 γ.plaqs
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp isOpen_omegaU1FS p hp
  have hSub : ∀ κ ∈ closedBall p.2 (δ / 2), (p.1, κ) ∈ OmegaU1FS := fun κ hκ => hBall (by
    rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact lt_of_le_of_lt (mem_closedBall.mp hκ) (half_lt_self hδ))
  let H : ℂ → (E → U1) → ℂ := fun κ A =>
    (∏ q ∈ γ.plaqs, etaVillainC p.1 (plaqAngleZ4 (extLinkCfg A) q)) * (∏ e : E, higgsLinkWeightC κ (A e))
  have hContH : ContinuousOn (fun x : ℂ × (E → U1) => H x.1 x.2) (closedBall p.2 (δ / 2) ×ˢ Set.univ) :=
    fun x hx => (ContinuousAt.comp (f := fun y : ℂ × (E → U1) => ((p.1, y.1), y.2))
      (continuousAt_zU1C_integrand γ (hSub x.1 hx.1) x.2)
      ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd)).continuousWithinAt
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p.2 (δ / 2)).prod isCompact_univ).exists_bound_of_continuousOn hContH
  have hDiffH : ∀ A : E → U1, DifferentiableOn ℂ (fun κ => H κ A) (ball p.2 (δ / 2)) := fun A κ _ => by
    have hD : DifferentiableAt ℂ (fun η => H η A) κ := by
      refine (differentiableAt_const _).mul ?_
      have hProdExp : (fun η : ℂ => ∏ e : E, higgsLinkWeightC η (A e)) =
          fun η => Complex.exp (η * ((∑ e : E, u1Cos (A e) : ℝ) : ℂ)) := funext fun η => by
        unfold higgsLinkWeightC; rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
      rw [hProdExp]
      exact (Complex.differentiable_exp _).comp κ (differentiableAt_id.mul (differentiableAt_const _))
    exact hD.differentiableWithinAt
  have hZNe : z1HiggsC p.2 ≠ 0 :=
    Complex.slitPlane_ne_zero (z1HiggsC_slitPlane_and_ratio (mem_omegaU1FS_hatVillain_re_gt_half hp).2.2).2.1
  change DifferentiableAt ℂ (fun κ => ((z1HiggsC κ) ^ E.card)⁻¹ * ∫ A : E → U1, H κ A ∂(μLinkSetZ4 E)) p.2
  exact (((differentiable_z1HiggsC p.2).pow E.card).inv (pow_ne_zero E.card hZNe)).mul
    (differentiableAt_integral_of_uniform_bound (μLinkSetZ4 E) (half_pos hδ) hContH hDiffH
      fun κ hκ A => hM (κ, A) ⟨hκ, Set.mem_univ _⟩)

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
