/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.U1LinkMidBox

/-!
# 3-Way Configuration Split, Villain Weight Factorization & Fubini Integral Across `t = 1/2`

Decomposes `BoxConfig4D (u1LinkMidL n)` into `(uCut, uPlus, uMinus)` across the link-midpoint
hyperplane `t = 1/2`, proving:

1. **3-Way Cell Partition & Configuration Merging (`mergeU1LinkMidConfig`,
   `reflectU1LinkMidConfig_merge`).**
2. **Crossing-Plaquette Angle Formula (`boxPlaqAngle_merge_cut`):**
   `boxPlaqAngle (merge uCut uPlus uMinus) p = (uCut(right p) - uCut(left p)) - uPlus(top p) + uMinus(top p)`.
3. **Villain Weight Split (`boxVillainWeight_linkMid_split`):**
   Factors `boxVillainWeight` into crossing-plaquette Villain factors times
   `posVillainWtU1 n β uPlus * posVillainWtU1 n β uMinus`.
4. **Measure-Preserving Fubini Integral (`integral_mergeU1LinkMidConfig`).**
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

section LinkMidSplitU1

variable (n : ℕ)

def isCutU1MidCell {k : ℕ} (c : BoxCell (u1LinkMidL n) k) : Prop :=
  (3 : Fin 4) ∈ c.1.1.1 ∧ (c.1.2 3).val = n
def isPosU1MidCell {k : ℕ} (c : BoxCell (u1LinkMidL n) k) : Prop :=
  n + 1 ≤ (c.1.2 3).val
def isNegU1MidCell {k : ℕ} (c : BoxCell (u1LinkMidL n) k) : Prop :=
  ((3 : Fin 4) ∉ c.1.1.1 ∧ (c.1.2 3).val ≤ n) ∨ ((3 : Fin 4) ∈ c.1.1.1 ∧ (c.1.2 3).val < n)

instance instDecIsCutU1MidCell {k : ℕ} : DecidablePred (isCutU1MidCell (k := k) n) :=
  fun _ => by unfold isCutU1MidCell; infer_instance
instance instDecIsPosU1MidCell {k : ℕ} : DecidablePred (isPosU1MidCell (k := k) n) :=
  fun _ => by unfold isPosU1MidCell; infer_instance
instance instDecIsNegU1MidCell {k : ℕ} : DecidablePred (isNegU1MidCell (k := k) n) :=
  fun _ => by unfold isNegU1MidCell; infer_instance

lemma isCutU1MidCell_reflect_eq {k : ℕ} {c : BoxCell (u1LinkMidL n) k} (hc : isCutU1MidCell n c) :
    reflectU1LinkMidCell n c = c := by
  refine boxCell_ext (congrArg Subtype.val (reflectU1LinkMidCell_dir n c)) fun ρ => ?_
  by_cases hρ : ρ = 3
  · subst hρ; rw [reflectU1LinkMidCell_val_three_of_mem n hc.1, hc.2]; omega
  · rw [reflectU1LinkMidCell_val_ne_of_mem n hc.1 hρ]

lemma isPosU1MidCell_reflect_iff {k : ℕ} (c : BoxCell (u1LinkMidL n) k) :
    isPosU1MidCell n (reflectU1LinkMidCell n c) ↔ isNegU1MidCell n c := by
  unfold isPosU1MidCell isNegU1MidCell
  by_cases h3 : (3 : Fin 4) ∈ c.1.1.1
  · rw [reflectU1LinkMidCell_val_three_of_mem n h3]
    have hlt : (c.1.2 3).val + 1 < 2 * n + 2 := c.2 3 h3
    simp only [h3, not_true_eq_false, false_and, true_and, false_or]; omega
  · rw [reflectU1LinkMidCell_val_three_of_notMem n h3]
    have hlt : (c.1.2 3).val < 2 * n + 2 := (c.1.2 3).isLt
    simp only [h3, not_false_eq_true, true_and, false_and, or_false]; omega

lemma isNegU1MidCell_reflect_iff {k : ℕ} (c : BoxCell (u1LinkMidL n) k) :
    isNegU1MidCell n (reflectU1LinkMidCell n c) ↔ isPosU1MidCell n c := by
  have h := isPosU1MidCell_reflect_iff n (reflectU1LinkMidCell n c)
  rw [reflectU1LinkMidCell_invol] at h; exact h.symm

abbrev CutLinkU1 (n : ℕ) := { e : BoxCell (u1LinkMidL n) 1 // isCutU1MidCell n e }
abbrev PosLinkU1 (n : ℕ) := { e : BoxCell (u1LinkMidL n) 1 // isPosU1MidCell n e }
abbrev CutPlaqU1 (n : ℕ) := { p : BoxCell (u1LinkMidL n) 2 // isCutU1MidCell n p }

private lemma isNegU1MidCell_of_not_cut_not_pos {k : ℕ} {c : BoxCell (u1LinkMidL n) k}
    (hc : ¬ isCutU1MidCell n c) (hp : ¬ isPosU1MidCell n c) : isNegU1MidCell n c := by
  unfold isCutU1MidCell at hc; unfold isPosU1MidCell at hp; unfold isNegU1MidCell
  by_cases h3 : (3 : Fin 4) ∈ c.1.1.1
  · have hne : (c.1.2 3).val ≠ n := fun h => hc ⟨h3, h⟩
    exact Or.inr ⟨h3, by omega⟩
  · exact Or.inl ⟨h3, by omega⟩

/-- Reconstruct a full `BoxConfig4D (u1LinkMidL n)` from `(uCut, uPlus, uMinus)`. -/
def mergeU1LinkMidConfig (uCut : CutLinkU1 n → U1) (uPlus uMinus : PosLinkU1 n → U1) :
    BoxConfig4D (u1LinkMidL n) :=
  fun e =>
    if hc : isCutU1MidCell n e then uCut ⟨e, hc⟩
    else if hp : isPosU1MidCell n e then uPlus ⟨e, hp⟩
    else
      let u := uMinus ⟨reflectU1LinkMidCell n e,
        (isPosU1MidCell_reflect_iff n e).mpr (isNegU1MidCell_of_not_cut_not_pos n hc hp)⟩
      if (3 : Fin 4) ∈ e.1.1.1 then -u else u

lemma reflectU1LinkMidConfig_merge (uCut : CutLinkU1 n → U1) (uPlus uMinus : PosLinkU1 n → U1) :
    reflectU1LinkMidConfig n (mergeU1LinkMidConfig n uCut uPlus uMinus) =
      mergeU1LinkMidConfig n (-uCut) uMinus uPlus := by
  funext e; unfold reflectU1LinkMidConfig
  by_cases hc : isCutU1MidCell n e
  · simp only [hc.1, ↓reduceIte, isCutU1MidCell_reflect_eq n hc, mergeU1LinkMidConfig, dif_pos hc,
      Pi.neg_apply]
  · by_cases hp : isPosU1MidCell n e
    · have hnR : isNegU1MidCell n (reflectU1LinkMidCell n e) := (isNegU1MidCell_reflect_iff n e).mpr hp
      have hcR : ¬ isCutU1MidCell n (reflectU1LinkMidCell n e) := fun h => by
        rcases hnR with ⟨h3, _⟩ | ⟨_, hlt⟩
        · exact h3 h.1
        · rw [h.2] at hlt; omega
      have hpR : ¬ isPosU1MidCell n (reflectU1LinkMidCell n e) := fun h => by
        unfold isPosU1MidCell at h; rcases hnR with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega
      unfold mergeU1LinkMidConfig; rw [dif_neg hcR, dif_neg hpR, dif_neg hc, dif_pos hp]
      have hSub : (⟨reflectU1LinkMidCell n (reflectU1LinkMidCell n e),
          (isPosU1MidCell_reflect_iff n (reflectU1LinkMidCell n e)).mpr hnR⟩ : PosLinkU1 n) = ⟨e, hp⟩ :=
        Subtype.ext (reflectU1LinkMidCell_invol n e)
      dsimp only; rw [hSub, reflectU1LinkMidCell_dir]
      by_cases h3 : (3 : Fin 4) ∈ e.1.1.1 <;> simp [h3]
    · have hn := isNegU1MidCell_of_not_cut_not_pos n hc hp
      have hpR : isPosU1MidCell n (reflectU1LinkMidCell n e) := (isPosU1MidCell_reflect_iff n e).mpr hn
      have hcR : ¬ isCutU1MidCell n (reflectU1LinkMidCell n e) := fun h => by
        unfold isPosU1MidCell at hpR; rw [h.2] at hpR; omega
      unfold mergeU1LinkMidConfig; rw [dif_neg hcR, dif_pos hpR, dif_neg hc, dif_neg hp]

/-- The spatial direction `μ < 3` of a crossing temporal plaquette `p : CutPlaqU1 n`. -/
def cutPlaqSpatialDir (p : CutPlaqU1 n) : Fin 4 :=
  Classical.choose (show ∃ μ : Fin 4, μ ∈ p.1.1.1.1 ∧ μ ≠ 3 from by
    rcases Finset.card_eq_two.mp p.1.1.1.2 with ⟨a, b, hne, hEq⟩
    by_cases ha : a = 3
    · exact ⟨b, by rw [hEq]; simp, fun hb => hne (ha.trans hb.symm)⟩
    · exact ⟨a, by rw [hEq]; simp, ha⟩)

lemma cutPlaqSpatialDir_mem (p : CutPlaqU1 n) : cutPlaqSpatialDir n p ∈ p.1.1.1.1 :=
  (Classical.choose_spec (show ∃ μ : Fin 4, μ ∈ p.1.1.1.1 ∧ μ ≠ 3 from by
    rcases Finset.card_eq_two.mp p.1.1.1.2 with ⟨a, b, hne, hEq⟩
    by_cases ha : a = 3
    · exact ⟨b, by rw [hEq]; simp, fun hb => hne (ha.trans hb.symm)⟩
    · exact ⟨a, by rw [hEq]; simp, ha⟩)).1

lemma cutPlaqSpatialDir_ne_three (p : CutPlaqU1 n) : cutPlaqSpatialDir n p ≠ 3 :=
  (Classical.choose_spec (show ∃ μ : Fin 4, μ ∈ p.1.1.1.1 ∧ μ ≠ 3 from by
    rcases Finset.card_eq_two.mp p.1.1.1.2 with ⟨a, b, hne, hEq⟩
    by_cases ha : a = 3
    · exact ⟨b, by rw [hEq]; simp, fun hb => hne (ha.trans hb.symm)⟩
    · exact ⟨a, by rw [hEq]; simp, ha⟩)).2

lemma cutPlaq_dir_eq_pair (p : CutPlaqU1 n) :
    p.1.1.1.1 = {cutPlaqSpatialDir n p, 3} := by
  have hSub : ({cutPlaqSpatialDir n p, 3} : Finset (Fin 4)) ⊆ p.1.1.1.1 := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact cutPlaqSpatialDir_mem n p
    · exact p.2.1
  refine (Finset.eq_of_subset_of_card_le hSub ?_).symm
  rw [p.1.1.1.2, Finset.card_pair (cutPlaqSpatialDir_ne_three n p)]

/-- Top (`t_box = n + 1`), left, and right edges of a crossing plaquette `p : CutPlaqU1 n`. -/
def topCutEdgeU1 (p : CutPlaqU1 n) : PosLinkU1 n :=
  ⟨boxFacePlus p.1 3 p.2.1, by unfold isPosU1MidCell; simp [boxFacePlus, p.2.2]⟩

def leftCutEdgeU1 (p : CutPlaqU1 n) : CutLinkU1 n :=
  ⟨boxFaceMinus p.1 (cutPlaqSpatialDir n p) (cutPlaqSpatialDir_mem n p),
    ⟨Finset.mem_erase.mpr ⟨(cutPlaqSpatialDir_ne_three n p).symm, p.2.1⟩, p.2.2⟩⟩

def rightCutEdgeU1 (p : CutPlaqU1 n) : CutLinkU1 n :=
  ⟨boxFacePlus p.1 (cutPlaqSpatialDir n p) (cutPlaqSpatialDir_mem n p),
    ⟨Finset.mem_erase.mpr ⟨(cutPlaqSpatialDir_ne_three n p).symm, p.2.1⟩,
      by simp [boxFacePlus, (cutPlaqSpatialDir_ne_three n p).symm, p.2.2]⟩⟩

lemma boxPlaqAngle_merge_cut (uCut : CutLinkU1 n → U1) (uPlus uMinus : PosLinkU1 n → U1)
    (p : CutPlaqU1 n) :
    boxPlaqAngle (u1LinkMidL n) (mergeU1LinkMidConfig n uCut uPlus uMinus) p.1 =
      (uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p)) -
        uPlus (topCutEdgeU1 n p) + uMinus (topCutEdgeU1 n p) := by
  set μ := cutPlaqSpatialDir n p
  have hμ3 : μ ≠ 3 := cutPlaqSpatialDir_ne_three n p
  have hPair := cutPlaq_dir_eq_pair n p
  have hSignμ : orientSign μ p.1.1.1.1 = 1 := by
    rw [hPair]; unfold orientSign
    have hF : ({μ, 3} : Finset (Fin 4)).filter (fun ν => ν < μ) = ∅ := by
      ext ν; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hlt⟩
      · exact lt_irrefl _ hlt
      · exact not_lt.mpr (Fin.le_last μ) hlt
    rw [hF, Finset.card_empty]; rfl
  have hSign3 : orientSign 3 p.1.1.1.1 = -1 := by
    rw [hPair]; unfold orientSign
    have hlt : μ < 3 := lt_of_le_of_ne (Fin.le_last μ) hμ3
    have hF : ({μ, 3} : Finset (Fin 4)).filter (fun ν => ν < 3) = {μ} := by
      ext ν; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl, h⟩; rfl; exact absurd h (lt_irrefl _), fun h => ⟨Or.inl h, h ▸ hlt⟩⟩
    rw [hF, Finset.card_singleton]; rfl
  have hBot : mergeU1LinkMidConfig n uCut uPlus uMinus (boxFaceMinus p.1 3 p.2.1) =
      uMinus (topCutEdgeU1 n p) := by
    have h3not : (3 : Fin 4) ∉ (boxFaceMinus p.1 3 p.2.1).1.1.1 := by simp [boxFaceMinus]
    have hc : ¬ isCutU1MidCell n (boxFaceMinus p.1 3 p.2.1) := fun h => h3not h.1
    have hp : ¬ isPosU1MidCell n (boxFaceMinus p.1 3 p.2.1) := fun h => by
      unfold isPosU1MidCell at h; change n + 1 ≤ (p.1.1.2 3).val at h; rw [p.2.2] at h; omega
    unfold mergeU1LinkMidConfig; rw [dif_neg hc, dif_neg hp, if_neg h3not]
    congr 1; apply Subtype.ext
    refine boxCell_ext (by simp [reflectU1LinkMidCell_dir, topCutEdgeU1, boxFacePlus, boxFaceMinus]) fun ρ => ?_
    by_cases hρ : ρ = 3
    · subst hρ; rw [reflectU1LinkMidCell_val_three_of_notMem n h3not]
      change 2 * n + 1 - (p.1.1.2 3).val = (boxStep p.1.1.2 3 (p.1.2 3 p.2.1) 3).val
      rw [boxStep_self, p.2.2]; omega
    · rw [reflectU1LinkMidCell_val_ne_of_notMem n h3not hρ]
      change (p.1.1.2 ρ).val = (boxStep p.1.1.2 3 (p.1.2 3 p.2.1) ρ).val
      rw [boxStep_ne _ _ hρ]
  have hTop : mergeU1LinkMidConfig n uCut uPlus uMinus (boxFacePlus p.1 3 p.2.1) =
      uPlus (topCutEdgeU1 n p) := by
    have hp := (topCutEdgeU1 n p).2
    have hc : ¬ isCutU1MidCell n (topCutEdgeU1 n p).1 := fun h => by
      unfold isPosU1MidCell at hp; rw [h.2] at hp; omega
    change mergeU1LinkMidConfig n uCut uPlus uMinus (topCutEdgeU1 n p).1 = _
    simp only [mergeU1LinkMidConfig, dif_neg hc, dif_pos hp]
  have hRight : mergeU1LinkMidConfig n uCut uPlus uMinus
      (boxFacePlus p.1 μ (cutPlaqSpatialDir_mem n p)) = uCut (rightCutEdgeU1 n p) := by
    change mergeU1LinkMidConfig n uCut uPlus uMinus (rightCutEdgeU1 n p).1 = _
    simp only [mergeU1LinkMidConfig, dif_pos (rightCutEdgeU1 n p).2]
  have hLeft : mergeU1LinkMidConfig n uCut uPlus uMinus
      (boxFaceMinus p.1 μ (cutPlaqSpatialDir_mem n p)) = uCut (leftCutEdgeU1 n p) := by
    change mergeU1LinkMidConfig n uCut uPlus uMinus (leftCutEdgeU1 n p).1 = _
    simp only [mergeU1LinkMidConfig, dif_pos (leftCutEdgeU1 n p).2]
  unfold boxPlaqAngle
  rw [← Finset.sum_subset (Finset.subset_univ ({μ, 3} : Finset (Fin 4))) (fun ν _ hNot => by
    rw [dif_neg (by rw [hPair]; exact hNot)])]
  rw [Finset.sum_pair hμ3, dif_pos (cutPlaqSpatialDir_mem n p), dif_pos p.2.1,
    hSignμ, hSign3, hRight, hLeft, hTop, hBot]
  simp only [one_zsmul, neg_smul, one_zsmul]; abel

/-- Positive-half Villain Boltzmann weight (depends only on `uPlus`). -/
def posVillainWtU1 (β : ℝ) (uPlus : PosLinkU1 n → U1) : ℝ :=
  ∏ p ∈ Finset.univ.filter (isPosU1MidCell (k := 2) n),
    villainWeightU1 β (boxPlaqAngle (u1LinkMidL n) (mergeU1LinkMidConfig n 0 uPlus 0) p)

lemma continuous_mergeU1LinkMidConfig :
    Continuous (fun p : (CutLinkU1 n → U1) × (PosLinkU1 n → U1) × (PosLinkU1 n → U1) =>
      mergeU1LinkMidConfig n p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun e => ?_
  unfold mergeU1LinkMidConfig
  split_ifs with hc hp h3
  · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
  · exact ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).neg
  · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)

lemma continuous_posVillainWtU1 {β : ℝ} (hβ : 0 < β) : Continuous (posVillainWtU1 n β) :=
  continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ).comp
    ((continuous_boxPlaqAngle (u1LinkMidL n) p).comp ((continuous_mergeU1LinkMidConfig n).comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))))

lemma posVillainWtU1_neg (β : ℝ) (uPlus : PosLinkU1 n → U1) :
    posVillainWtU1 n β (-uPlus) = posVillainWtU1 n β uPlus := by
  unfold posVillainWtU1
  refine Finset.prod_congr rfl fun p _ => ?_
  have hEq : mergeU1LinkMidConfig n 0 (-uPlus) 0 = -mergeU1LinkMidConfig n 0 uPlus 0 := by
    funext e; unfold mergeU1LinkMidConfig
    by_cases hc : isCutU1MidCell n e
    · simp [hc]
    · by_cases hp : isPosU1MidCell n e
      · simp [hc, hp]
      · simp [hc, hp]
  rw [hEq, boxPlaqAngle_neg, villainWeightU1_neg]

private lemma boxPlaqAngle_merge_pos (uCut : CutLinkU1 n → U1) (uPlus uMinus : PosLinkU1 n → U1)
    {p : BoxCell (u1LinkMidL n) 2} (hp : isPosU1MidCell n p) :
    boxPlaqAngle (u1LinkMidL n) (mergeU1LinkMidConfig n uCut uPlus uMinus) p =
      boxPlaqAngle (u1LinkMidL n) (mergeU1LinkMidConfig n 0 uPlus 0) p := by
  unfold boxPlaqAngle; refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∈ p.1.1.1
  · rw [dif_pos hμ, dif_pos hμ]
    have hPos : ∀ c : BoxCell (u1LinkMidL n) 1, n + 1 ≤ (c.1.2 3).val →
        mergeU1LinkMidConfig n uCut uPlus uMinus c = mergeU1LinkMidConfig n 0 uPlus 0 c := fun c hc => by
      have hpc : isPosU1MidCell n c := hc
      have hcc : ¬ isCutU1MidCell n c := fun h => by rw [h.2] at hc; omega
      simp only [mergeU1LinkMidConfig, dif_neg hcc, dif_pos hpc]
    have hFP : n + 1 ≤ ((boxFacePlus p μ hμ).1.2 3).val := by
      unfold isPosU1MidCell at hp
      by_cases hμ3 : μ = 3
      · subst hμ3; simp [boxFacePlus]; omega
      · simp [boxFacePlus, Ne.symm hμ3]; exact hp
    have hFM : n + 1 ≤ ((boxFaceMinus p μ hμ).1.2 3).val := hp
    rw [hPos _ hFP, hPos _ hFM]
  · rw [dif_neg hμ, dif_neg hμ]

/-- Exact 3-way Villain Boltzmann weight factorization across `t = 1/2`. -/
theorem boxVillainWeight_linkMid_split (β : ℝ) (uCut : CutLinkU1 n → U1)
    (uPlus uMinus : PosLinkU1 n → U1) :
    boxVillainWeight (u1LinkMidL n) β (mergeU1LinkMidConfig n uCut uPlus uMinus) =
      (∏ p : CutPlaqU1 n, villainWeightU1 β
        ((uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p)) -
          uPlus (topCutEdgeU1 n p) + uMinus (topCutEdgeU1 n p))) *
      posVillainWtU1 n β uPlus * posVillainWtU1 n β uMinus := by
  let Sc := Finset.univ.filter (isCutU1MidCell (k := 2) n)
  let Sp := Finset.univ.filter (isPosU1MidCell (k := 2) n)
  let Sn := Finset.univ.filter (isNegU1MidCell (k := 2) n)
  have hDcp : Disjoint Sc Sp := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
    unfold isPosU1MidCell at b; rw [a.2] at b; omega
  have hDcpn : Disjoint (Sc ∪ Sp) Sn := Finset.disjoint_left.mpr fun p h1 h2 => by
    have c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have a := (Finset.mem_filter.mp h1).2; rcases c with ⟨h3, _⟩ | ⟨_, hlt⟩
      · exact h3 a.1
      · rw [a.2] at hlt; omega
    · have b := (Finset.mem_filter.mp h1).2; unfold isPosU1MidCell at b
      rcases c with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega
  have hUniv : (Finset.univ : Finset (BoxCell (u1LinkMidL n) 2)) = (Sc ∪ Sp) ∪ Sn := by
    ext p; simp only [Sc, Sp, Sn, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    unfold isCutU1MidCell isPosU1MidCell isNegU1MidCell
    by_cases h3 : (3 : Fin 4) ∈ p.1.1.1
    · rcases lt_trichotomy (p.1.2 3).val n with ht | ht | ht
      · exact Or.inr (Or.inr ⟨h3, ht⟩)
      · exact Or.inl (Or.inl ⟨h3, ht⟩)
      · exact Or.inl (Or.inr (by omega))
    · by_cases ht : (p.1.2 3).val ≤ n
      · exact Or.inr (Or.inl ⟨h3, ht⟩)
      · exact Or.inl (Or.inr (by omega))
  unfold boxVillainWeight
  rw [hUniv, Finset.prod_union hDcpn, Finset.prod_union hDcp]
  have hCut : (∏ p ∈ Sc, villainWeightU1 β (boxPlaqAngle (u1LinkMidL n) (mergeU1LinkMidConfig n uCut uPlus uMinus) p)) =
      ∏ p : CutPlaqU1 n, villainWeightU1 β
        ((uCut (rightCutEdgeU1 n p) - uCut (leftCutEdgeU1 n p)) -
          uPlus (topCutEdgeU1 n p) + uMinus (topCutEdgeU1 n p)) := by
    refine Finset.prod_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
      (fun p hp => by rw [boxPlaqAngle_merge_cut n uCut uPlus uMinus ⟨p, (Finset.mem_filter.mp hp).2⟩])
  have hPos : (∏ p ∈ Sp, villainWeightU1 β (boxPlaqAngle (u1LinkMidL n) (mergeU1LinkMidConfig n uCut uPlus uMinus) p)) =
      posVillainWtU1 n β uPlus :=
    Finset.prod_congr rfl fun p hp => by rw [boxPlaqAngle_merge_pos n uCut uPlus uMinus (Finset.mem_filter.mp hp).2]
  have hNeg : (∏ p ∈ Sn, villainWeightU1 β (boxPlaqAngle (u1LinkMidL n) (mergeU1LinkMidConfig n uCut uPlus uMinus) p)) =
      posVillainWtU1 n β uMinus := by
    refine Finset.prod_bij (fun p _ => reflectU1LinkMidCell n p)
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isPosU1MidCell_reflect_iff n p).mpr (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h => by have := congrArg (reflectU1LinkMidCell n) h; rwa [reflectU1LinkMidCell_invol, reflectU1LinkMidCell_invol] at this)
      (fun p hp => ⟨reflectU1LinkMidCell n p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isNegU1MidCell_reflect_iff n p).mpr (Finset.mem_filter.mp hp).2⟩, reflectU1LinkMidCell_invol n p⟩)
      (fun p hp => ?_)
    have hpR : isPosU1MidCell n (reflectU1LinkMidCell n p) :=
      (isPosU1MidCell_reflect_iff n p).mpr (Finset.mem_filter.mp hp).2
    have hV : villainWeightU1 β (boxPlaqAngle (u1LinkMidL n) (reflectU1LinkMidConfig n (mergeU1LinkMidConfig n (-uCut) uMinus uPlus)) p) =
        villainWeightU1 β (boxPlaqAngle (u1LinkMidL n) (mergeU1LinkMidConfig n (-uCut) uMinus uPlus) (reflectU1LinkMidCell n p)) := by
      rw [boxPlaqAngle_reflectU1LinkMidConfig]; split_ifs
      · exact villainWeightU1_neg β _
      · rfl
    rw [← reflectU1LinkMidConfig_invol n (mergeU1LinkMidConfig n uCut uPlus uMinus),
      reflectU1LinkMidConfig_merge n, hV, boxPlaqAngle_merge_pos n (-uCut) uMinus uPlus hpR]
  rw [hCut, hPos, hNeg]

private def u1LinkMidSplitEquiv :
    BoxCell (u1LinkMidL n) 1 ≃ CutLinkU1 n ⊕ (PosLinkU1 n ⊕ PosLinkU1 n) where
  toFun e :=
    if hc : isCutU1MidCell n e then Sum.inl ⟨e, hc⟩
    else if hp : isPosU1MidCell n e then Sum.inr (Sum.inl ⟨e, hp⟩)
    else
      Sum.inr (Sum.inr ⟨reflectU1LinkMidCell n e,
        (isPosU1MidCell_reflect_iff n e).mpr (isNegU1MidCell_of_not_cut_not_pos n hc hp)⟩)
  invFun x := match x with
    | Sum.inl e => e.1
    | Sum.inr (Sum.inl e) => e.1
    | Sum.inr (Sum.inr e) => reflectU1LinkMidCell n e.1
  left_inv e := by dsimp only; split_ifs <;> simp [reflectU1LinkMidCell_invol]
  right_inv x := by
    rcases x with e | (e | e)
    · dsimp only; rw [dif_pos e.2]
    · dsimp only
      have hc : ¬ isCutU1MidCell n e.1 := fun h => by have := e.2; unfold isPosU1MidCell at this; rw [h.2] at this; omega
      rw [dif_neg hc, dif_pos e.2]
    · dsimp only
      have hn : isNegU1MidCell n (reflectU1LinkMidCell n e.1) := (isNegU1MidCell_reflect_iff n e.1).mpr e.2
      have hc : ¬ isCutU1MidCell n (reflectU1LinkMidCell n e.1) := fun h => by
        rcases hn with ⟨h3, _⟩ | ⟨_, hlt⟩; exact h3 h.1; rw [h.2] at hlt; omega
      have hp : ¬ isPosU1MidCell n (reflectU1LinkMidCell n e.1) := fun h => by
        unfold isPosU1MidCell at h; rcases hn with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega
      rw [dif_neg hc, dif_neg hp]; congr 2; exact Subtype.ext (reflectU1LinkMidCell_invol n e.1)

/-- Measure-preserving Fubini integral decomposition of `μBox4D (u1LinkMidL n)` into `(uCut, uPlus, uMinus)`. -/
theorem integral_mergeU1LinkMidConfig (G : BoxConfig4D (u1LinkMidL n) → ℂ) :
    ∫ A : BoxConfig4D (u1LinkMidL n), G A ∂(μBox4D (u1LinkMidL n)) =
      ∫ p : (CutLinkU1 n → U1) × (PosLinkU1 n → U1) × (PosLinkU1 n → U1),
        G (mergeU1LinkMidConfig n p.1 p.2.1 p.2.2)
        ∂((μU1Torus (CutLinkU1 n)).prod ((μU1Torus (PosLinkU1 n)).prod (μU1Torus (PosLinkU1 n)))) := by
  let flipNegTemp : BoxConfig4D (u1LinkMidL n) ≃ᵐ BoxConfig4D (u1LinkMidL n) :=
    MeasurableEquiv.piCongrRight fun e =>
      if isNegU1MidCell n e ∧ (3 : Fin 4) ∈ e.1.1.1 then MeasurableEquiv.neg U1 else MeasurableEquiv.refl U1
  have hMPFlip : MeasurePreserving flipNegTemp (μBox4D (u1LinkMidL n)) (μBox4D (u1LinkMidL n)) := by
    unfold μBox4D
    have : ∀ _ : BoxCell (u1LinkMidL n) 1, SigmaFinite u1HaarMeasure := fun _ => inferInstance
    refine MeasureTheory.measurePreserving_pi (fun _ => u1HaarMeasure) (fun _ => u1HaarMeasure) fun e => ?_
    dsimp only [flipNegTemp, MeasurableEquiv.piCongrRight]
    by_cases h : isNegU1MidCell n e ∧ (3 : Fin 4) ∈ e.1.1.1
    · simp only [h]; exact measurePreserving_neg_u1
    · simp only [h]; exact MeasurePreserving.id u1HaarMeasure
  let eqv1 : BoxConfig4D (u1LinkMidL n) ≃ᵐ U1Torus (CutLinkU1 n ⊕ (PosLinkU1 n ⊕ PosLinkU1 n)) :=
    MeasurableEquiv.piCongrLeft (fun _ => U1) (u1LinkMidSplitEquiv n)
  let eqv2 := MeasurableEquiv.sumPiEquivProdPi (fun _ : CutLinkU1 n ⊕ (PosLinkU1 n ⊕ PosLinkU1 n) => U1)
  let eqv3 := MeasurableEquiv.sumPiEquivProdPi (fun _ : PosLinkU1 n ⊕ PosLinkU1 n => U1)
  let eqvProd : BoxConfig4D (u1LinkMidL n) ≃ᵐ (CutLinkU1 n → U1) × (PosLinkU1 n → U1) × (PosLinkU1 n → U1) :=
    (eqv1.trans eqv2).trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) eqv3)
  have hMP1 := measurePreserving_piCongrLeft (fun _ : CutLinkU1 n ⊕ (PosLinkU1 n ⊕ PosLinkU1 n) => u1HaarMeasure) (u1LinkMidSplitEquiv n)
  have hMP2 := measurePreserving_sumPiEquivProdPi (fun _ : CutLinkU1 n ⊕ (PosLinkU1 n ⊕ PosLinkU1 n) => u1HaarMeasure)
  have hMP3 := measurePreserving_sumPiEquivProdPi (fun _ : PosLinkU1 n ⊕ PosLinkU1 n => u1HaarMeasure)
  have hMPProd : MeasurePreserving eqvProd (μBox4D (u1LinkMidL n))
      ((μU1Torus (CutLinkU1 n)).prod ((μU1Torus (PosLinkU1 n)).prod (μU1Torus (PosLinkU1 n)))) :=
    (hMP2.comp hMP1).trans (MeasurePreserving.prod (MeasurePreserving.id _) hMP3)
  have hEqMerge : ∀ p : (CutLinkU1 n → U1) × (PosLinkU1 n → U1) × (PosLinkU1 n → U1),
      flipNegTemp (eqvProd.symm p) = mergeU1LinkMidConfig n p.1 p.2.1 p.2.2 := fun ⟨uCut, uPlus, uMinus⟩ => by
    funext e
    have hFl : flipNegTemp (eqvProd.symm (uCut, uPlus, uMinus)) e =
        if isNegU1MidCell n e ∧ (3 : Fin 4) ∈ e.1.1.1 then -(eqvProd.symm (uCut, uPlus, uMinus) e)
        else eqvProd.symm (uCut, uPlus, uMinus) e := by
      dsimp only [flipNegTemp, MeasurableEquiv.piCongrRight]
      by_cases h : isNegU1MidCell n e ∧ (3 : Fin 4) ∈ e.1.1.1 <;> simp [h]
    have hEqvSymm : ∀ (f : CutLinkU1 n → U1) (g h : PosLinkU1 n → U1) (c : BoxCell (u1LinkMidL n) 1),
        eqvProd.symm (f, g, h) c =
          match u1LinkMidSplitEquiv n c with
          | Sum.inl x => f x
          | Sum.inr (Sum.inl x) => g x
          | Sum.inr (Sum.inr x) => h x := fun f g h c => by
      change (eqv2.symm (f, eqv3.symm (g, h))) (u1LinkMidSplitEquiv n c) = _
      cases u1LinkMidSplitEquiv n c with
      | inl x => rfl
      | inr y => cases y with | inl x => rfl | inr x => rfl
    rw [hFl]; unfold mergeU1LinkMidConfig
    by_cases hc : isCutU1MidCell n e
    · have hNotN : ¬ isNegU1MidCell n e := fun hn => by
        rcases hn with ⟨h3, _⟩ | ⟨_, hlt⟩; exact h3 hc.1; rw [hc.2] at hlt; omega
      rw [dif_pos hc]; simp only [hNotN, false_and, ↓reduceIte]
      rw [hEqvSymm]; simp only [u1LinkMidSplitEquiv, Equiv.coe_fn_mk, dif_pos hc]
    · by_cases hp : isPosU1MidCell n e
      · have hNotN : ¬ isNegU1MidCell n e := fun hn => by
          unfold isPosU1MidCell at hp; rcases hn with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega
        simp only [hNotN, false_and, ↓reduceIte, dif_neg hc, dif_pos hp]
        rw [hEqvSymm]; simp only [u1LinkMidSplitEquiv, Equiv.coe_fn_mk, dif_neg hc, dif_pos hp]
      · have hn := isNegU1MidCell_of_not_cut_not_pos n hc hp
        simp only [hn, true_and, dif_neg hc, dif_neg hp]
        have hVal : eqvProd.symm (uCut, uPlus, uMinus) e =
            uMinus ⟨reflectU1LinkMidCell n e, (isPosU1MidCell_reflect_iff n e).mpr hn⟩ := by
          rw [hEqvSymm]; simp only [u1LinkMidSplitEquiv, Equiv.coe_fn_mk, dif_neg hc, dif_neg hp]
        rw [hVal]
  have h1 := (hMPFlip.integral_comp' (g := G)).symm
  have h2 := (hMPProd.symm.integral_comp' (g := fun A => G (flipNegTemp A))).symm
  rw [h1, h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => congrArg G (hEqMerge p))

end LinkMidSplitU1

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
