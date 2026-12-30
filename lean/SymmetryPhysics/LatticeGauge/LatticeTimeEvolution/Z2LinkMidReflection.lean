/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.Z2LinkMidSplit
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.Z2OSHilbert

/-!
# Finite-Box & Infinite-Volume Link-Midpoint OS Reflection Positivity for 4D Pure `ℤ₂` (`∀ β ≥ 0`)

Proves for 4D pure `ℤ₂` Wilson lattice gauge theory for **EVERY `β ≥ 0`**:

1. **Exact Finite-Box Link-Midpoint Expansion (`z2_box_linkMid_expansion`):**
   Integrating out the cut temporal links at `t = 0` projects onto cut-closed subsets
   `S : Finset (CutPlaqMidZ2 n)` (`isCutClosedZ2 n S`), yielding an exact sum of squares with
   nonnegative weights `(tanh β)^|S|`.
2. **Finite-Box & Infinite-Volume Link-Midpoint OS Reflection Positivity
   (`z2_box_linkMid_reflection_positivity`, `z2BulkState_linkMid_reflection_positive`):**
   `0 ≤ (z2BulkState β (Θ_{1/2} F * F)).re` and `(z2BulkState β (Θ_{1/2} F * F)).im = 0` for every
   strictly positive-time (`t ≥ 1`) observable `F : Z2StrictPosTimeObs`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real BigOperators
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. Exact Cut-Link Orthogonality & Finite-Box Link-Midpoint OS Expansion -/

section Z2LinkMidRP

/-- Mod-2 incidence count of a crossing-plaquette subset `S` at a cut temporal link `e`. -/
def cutParityZ2 (n : ℕ) (S : Finset (CutPlaqMidZ2 n)) (e : CutLinkMidZ2 n) : ZMod 2 :=
  ∑ p ∈ S, ((if leftCutEdgeZ2 n p = e then (1 : ZMod 2) else 0) +
            (if rightCutEdgeZ2 n p = e then (1 : ZMod 2) else 0))

/-- Cut-closedness predicate: every cut temporal link meets an even number of plaquettes in `S`. -/
def isCutClosedZ2 (n : ℕ) (S : Finset (CutPlaqMidZ2 n)) : Prop :=
  ∀ e : CutLinkMidZ2 n, cutParityZ2 n S e = 0

instance instDecIsCutClosedZ2 (n : ℕ) : DecidablePred (isCutClosedZ2 n) :=
  fun _ => by unfold isCutClosedZ2; infer_instance

lemma sum_cutSpin_eq (n : ℕ) (S : Finset (CutPlaqMidZ2 n)) :
    (∑ uCut : CutLinkMidZ2 n → ZMod 2,
      ∏ p ∈ S, (z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p)))) =
    if isCutClosedZ2 n S then (Fintype.card (CutLinkMidZ2 n → ZMod 2) : ℝ) else 0 := by
  let A : Finset (CutLinkMidZ2 n) := Finset.univ.filter fun e => cutParityZ2 n S e = 1
  have hProd : ∀ uCut : CutLinkMidZ2 n → ZMod 2,
      (∏ p ∈ S, (z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p)))) =
        spinProd uCut A := fun uCut => by
    have h1 : (∏ p ∈ S, (z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p)))) =
        z2Spin (∑ p ∈ S, (uCut (leftCutEdgeZ2 n p) + uCut (rightCutEdgeZ2 n p))) := by
      rw [z2Spin_sum]; exact Finset.prod_congr rfl fun p _ => (z2Spin_add _ _).symm
    have h2 : (∑ p ∈ S, (uCut (leftCutEdgeZ2 n p) + uCut (rightCutEdgeZ2 n p))) =
        ∑ e : CutLinkMidZ2 n, cutParityZ2 n S e * uCut e := by
      simp_rw [cutParityZ2, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq]
      simp
    have h3 : spinProd uCut A = z2Spin (∑ e : CutLinkMidZ2 n, cutParityZ2 n S e * uCut e) := by
      unfold spinProd; rw [← z2Spin_sum]; congr 1
      dsimp only [A]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases z2_cases (cutParityZ2 n S e) with h | h <;> simp [h]
    rw [h1, h2, h3]
  simp_rw [hProd, sum_spinProd_eq]
  have hIff : A = ∅ ↔ isCutClosedZ2 n S := by
    rw [Finset.eq_empty_iff_forall_notMem]; unfold isCutClosedZ2
    constructor
    · intro h e
      have hne : cutParityZ2 n S e ≠ 1 := fun h1 => h e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      rcases z2_cases (cutParityZ2 n S e) with h0 | h1
      · exact h0
      · exact absurd h1 hne
    · intro h e he
      have h1 := (Finset.mem_filter.mp he).2; rw [h e] at h1; exact absurd h1 (by decide)
  by_cases hC : isCutClosedZ2 n S
  · rw [if_pos (hIff.mpr hC), if_pos hC]
  · rw [if_neg (mt hIff.mp hC), if_neg hC]

/-- Positive-half amplitude `I_S(F)` indexed by a crossing-plaquette subset `S`. -/
def z2CutAmp (n : ℕ) (β : ℝ) (F : Z2Config4D (z2LinkMidL n) → ℂ)
    (S : Finset (CutPlaqMidZ2 n)) : ℂ :=
  ∑ uPlus : PosLinkMidZ2 n → ZMod 2,
    F (mergeLinkMidZ2 n 0 uPlus 0) *
      (((∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) * posWtZ2 n β uPlus : ℝ) : ℂ)

private lemma sum_equiv_triple {α β γ δ M : Type*} [AddCommMonoid M]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (e : α ≃ β × γ × δ) (f : α → M) :
    ∑ x : α, f x = ∑ b : β, ∑ c : γ, ∑ d : δ, f (e.symm (b, c, d)) := by
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

/-- **Exact Finite-Box Link-Midpoint Expansion (`∀ β : ℝ`):**
For any observable `F` depending only on `t ≥ 1` (`uPlus`), the link-midpoint OS pairing equals
a positive prefactor times `∑_{S cut-closed} (tanh β)^|S| * |I_S(F)|^2`. -/
theorem z2_box_linkMid_expansion (n : ℕ) (β : ℝ) (F : Z2Config4D (z2LinkMidL n) → ℂ)
    (hPosF : ∀ uCut uPlus uMinus,
      F (mergeLinkMidZ2 n uCut uPlus uMinus) = F (mergeLinkMidZ2 n 0 uPlus 0)) :
    (∑ U : Z2Config4D (z2LinkMidL n),
      starRingEnd ℂ (F (reflectLinkMidConfigZ2 n U)) * F U * (boltzmannWeight4D β U : ℂ)) =
    (((Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) *
        (Fintype.card (CutLinkMidZ2 n → ZMod 2) : ℝ) : ℝ) : ℂ) *
      ∑ S ∈ (Finset.univ : Finset (Finset (CutPlaqMidZ2 n))).filter (isCutClosedZ2 n),
        ((Real.tanh β) ^ S.card : ℂ) *
          (starRingEnd ℂ (z2CutAmp n β F S) * z2CutAmp n β F S) := by
  rw [sum_equiv_triple (linkMidConfigEquivZ2 n)]
  change ∑ uCut : CutLinkMidZ2 n → ZMod 2, ∑ uPlus : PosLinkMidZ2 n → ZMod 2,
      ∑ uMinus : PosLinkMidZ2 n → ZMod 2,
        starRingEnd ℂ (F (reflectLinkMidConfigZ2 n (mergeLinkMidZ2 n uCut uPlus uMinus))) *
          F (mergeLinkMidZ2 n uCut uPlus uMinus) *
          (boltzmannWeight4D β (mergeLinkMidZ2 n uCut uPlus uMinus) : ℂ) = _
  simp_rw [reflectLinkMidConfigZ2_merge, hPosF, boltzmannWeight4D_linkMid_expand]
  let term : Finset (CutPlaqMidZ2 n) → (CutLinkMidZ2 n → ZMod 2) →
      (PosLinkMidZ2 n → ZMod 2) → (PosLinkMidZ2 n → ZMod 2) → ℂ := fun S uCut uPlus uMinus =>
    (((Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) : ℝ) : ℂ) * ((Real.tanh β) ^ S.card : ℂ) *
    ((∏ p ∈ S, z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p)) : ℝ) : ℂ) *
    (starRingEnd ℂ (F (mergeLinkMidZ2 n 0 uMinus 0) *
      (((∏ p ∈ S, z2Spin (uMinus (topCutEdgeZ2 n p))) * posWtZ2 n β uMinus : ℝ) : ℂ)) *
     (F (mergeLinkMidZ2 n 0 uPlus 0) *
      (((∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) * posWtZ2 n β uPlus : ℝ) : ℂ)))
  have hRew : ∀ (uCut : CutLinkMidZ2 n → ZMod 2) (uPlus uMinus : PosLinkMidZ2 n → ZMod 2),
      starRingEnd ℂ (F (mergeLinkMidZ2 n 0 uMinus 0)) * F (mergeLinkMidZ2 n 0 uPlus 0) *
        ((posWtZ2 n β uPlus * posWtZ2 n β uMinus * (Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) *
          ∑ S : Finset (CutPlaqMidZ2 n), (Real.tanh β) ^ S.card *
            (∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) *
            (∏ p ∈ S, z2Spin (uMinus (topCutEdgeZ2 n p))) *
            (∏ p ∈ S, z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p))) : ℝ) : ℂ) =
      ∑ S : Finset (CutPlaqMidZ2 n), term S uCut uPlus uMinus := by
    intro uCut uPlus uMinus
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, map_mul,
      Complex.conj_ofReal, Finset.mul_sum, term]
    refine Finset.sum_congr rfl fun S _ => by ring
  simp_rw [hRew]
  have hSwapS : ∀ S : Finset (CutPlaqMidZ2 n),
      (∑ uCut : CutLinkMidZ2 n → ZMod 2, ∑ uPlus : PosLinkMidZ2 n → ZMod 2,
        ∑ uMinus : PosLinkMidZ2 n → ZMod 2, term S uCut uPlus uMinus) =
      (((Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) : ℝ) : ℂ) * ((Real.tanh β) ^ S.card : ℂ) *
        (((if isCutClosedZ2 n S then (Fintype.card (CutLinkMidZ2 n → ZMod 2) : ℝ) else 0) : ℝ) : ℂ) *
        (starRingEnd ℂ (z2CutAmp n β F S) * z2CutAmp n β F S) := fun S => by
    have hCutSum : (∑ uCut : CutLinkMidZ2 n → ZMod 2,
        ((∏ p ∈ S, z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p)) : ℝ) : ℂ)) =
        (((if isCutClosedZ2 n S then (Fintype.card (CutLinkMidZ2 n → ZMod 2) : ℝ) else 0) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, sum_cutSpin_eq]
    have hInner : ∀ uCut,
        (∑ uPlus : PosLinkMidZ2 n → ZMod 2, ∑ uMinus : PosLinkMidZ2 n → ZMod 2, term S uCut uPlus uMinus) =
        (((Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) : ℝ) : ℂ) * ((Real.tanh β) ^ S.card : ℂ) *
          ((∏ p ∈ S, z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p)) : ℝ) : ℂ) *
          (starRingEnd ℂ (z2CutAmp n β F S) * z2CutAmp n β F S) := fun uCut => by
      have hM : ∀ uPlus, (∑ uMinus : PosLinkMidZ2 n → ZMod 2, term S uCut uPlus uMinus) =
          ((((Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) : ℝ) : ℂ) * ((Real.tanh β) ^ S.card : ℂ) *
            ((∏ p ∈ S, z2Spin (uCut (leftCutEdgeZ2 n p)) * z2Spin (uCut (rightCutEdgeZ2 n p)) : ℝ) : ℂ) *
            starRingEnd ℂ (z2CutAmp n β F S)) *
          (F (mergeLinkMidZ2 n 0 uPlus 0) *
            (((∏ p ∈ S, z2Spin (uPlus (topCutEdgeZ2 n p))) * posWtZ2 n β uPlus : ℝ) : ℂ)) := fun uPlus => by
        dsimp only [term]
        simp_rw [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum]
        unfold z2CutAmp; ring
      simp_rw [hM, ← Finset.mul_sum]; unfold z2CutAmp; ring
    simp_rw [hInner, ← Finset.sum_mul, ← Finset.mul_sum, hCutSum]
  calc (∑ uCut : CutLinkMidZ2 n → ZMod 2, ∑ uPlus : PosLinkMidZ2 n → ZMod 2,
        ∑ uMinus : PosLinkMidZ2 n → ZMod 2, ∑ S : Finset (CutPlaqMidZ2 n), term S uCut uPlus uMinus)
      = ∑ uCut : CutLinkMidZ2 n → ZMod 2, ∑ uPlus : PosLinkMidZ2 n → ZMod 2,
        ∑ S : Finset (CutPlaqMidZ2 n), ∑ uMinus : PosLinkMidZ2 n → ZMod 2, term S uCut uPlus uMinus :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ uCut : CutLinkMidZ2 n → ZMod 2, ∑ S : Finset (CutPlaqMidZ2 n),
        ∑ uPlus : PosLinkMidZ2 n → ZMod 2, ∑ uMinus : PosLinkMidZ2 n → ZMod 2, term S uCut uPlus uMinus :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ S : Finset (CutPlaqMidZ2 n), ∑ uCut : CutLinkMidZ2 n → ZMod 2,
        ∑ uPlus : PosLinkMidZ2 n → ZMod 2, ∑ uMinus : PosLinkMidZ2 n → ZMod 2, term S uCut uPlus uMinus :=
        Finset.sum_comm
    _ = ∑ S : Finset (CutPlaqMidZ2 n),
        (((Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) : ℝ) : ℂ) * ((Real.tanh β) ^ S.card : ℂ) *
        (((if isCutClosedZ2 n S then (Fintype.card (CutLinkMidZ2 n → ZMod 2) : ℝ) else 0) : ℝ) : ℂ) *
        (starRingEnd ℂ (z2CutAmp n β F S) * z2CutAmp n β F S) :=
        Finset.sum_congr rfl fun S _ => hSwapS S
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases hC : isCutClosedZ2 n S
        · simp only [hC, ↓reduceIte, Complex.ofReal_mul]; ring
        · simp [hC]

/-- **Finite-Box Link-Midpoint OS Reflection Positivity for 4D Pure `ℤ₂` (`∀ β ≥ 0`):**
For every `β ≥ 0` and every observable `F` depending only on `t ≥ 1` (`uPlus`),
`0 ≤ (∑ U, star(F(θ_{1/2} U)) F(U) W(U)).re` and `.im = 0`. -/
theorem z2_box_linkMid_reflection_positivity (n : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (F : Z2Config4D (z2LinkMidL n) → ℂ)
    (hPosF : ∀ uCut uPlus uMinus,
      F (mergeLinkMidZ2 n uCut uPlus uMinus) = F (mergeLinkMidZ2 n 0 uPlus 0)) :
    0 ≤ (∑ U : Z2Config4D (z2LinkMidL n),
      starRingEnd ℂ (F (reflectLinkMidConfigZ2 n U)) * F U * (boltzmannWeight4D β U : ℂ)).re ∧
    (∑ U : Z2Config4D (z2LinkMidL n),
      starRingEnd ℂ (F (reflectLinkMidConfigZ2 n U)) * F U * (boltzmannWeight4D β U : ℂ)).im = 0 := by
  rw [z2_box_linkMid_expansion n β F hPosF]
  have hTanhNN : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    have hExp : Real.exp (-β) ≤ Real.exp β := Real.exp_le_exp.mpr (by linarith)
    exact div_nonneg (by linarith) (Real.cosh_pos β).le
  have hPreNN : 0 ≤ (Real.cosh β) ^ Fintype.card (CutPlaqMidZ2 n) *
      (Fintype.card (CutLinkMidZ2 n → ZMod 2) : ℝ) :=
    mul_nonneg (pow_nonneg (Real.cosh_pos β).le _) (Nat.cast_nonneg _)
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
  refine ⟨mul_nonneg hPreNN (Finset.sum_nonneg fun S _ => ?_), ?_⟩
  · rw [show ((Real.tanh β) ^ S.card : ℂ) = (((Real.tanh β) ^ S.card : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    have hSq : (starRingEnd ℂ (z2CutAmp n β F S) * z2CutAmp n β F S).re =
        (z2CutAmp n β F S).re ^ 2 + (z2CutAmp n β F S).im ^ 2 := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [hSq]; exact mul_nonneg (pow_nonneg hTanhNN _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · have hSum0 : (∑ S ∈ (Finset.univ : Finset (Finset (CutPlaqMidZ2 n))).filter (isCutClosedZ2 n),
        (((Real.tanh β) ^ S.card : ℂ) * (starRingEnd ℂ (z2CutAmp n β F S) * z2CutAmp n β F S)).im) = 0 :=
      Finset.sum_eq_zero fun S _ => by
        rw [show ((Real.tanh β) ^ S.card : ℂ) = (((Real.tanh β) ^ S.card : ℝ) : ℂ) by push_cast; rfl,
          Complex.im_ofReal_mul]
        have h0 : (starRingEnd ℂ (z2CutAmp n β F S) * z2CutAmp n β F S).im = 0 := by
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
        rw [h0, mul_zero]
    rw [hSum0, mul_zero]

lemma evalZ2ObsBox_strictPos_indep (n : ℕ) (F : Z2StrictPosTimeObs)
    (uCut : CutLinkMidZ2 n → ZMod 2) (uPlus uMinus : PosLinkMidZ2 n → ZMod 2) :
    evalZ2ObsBox (z2LinkMidLo n) (z2LinkMidL n) (z2StrictPosToLocal F)
      (mergeLinkMidZ2 n uCut uPlus uMinus) =
    evalZ2ObsBox (z2LinkMidLo n) (z2LinkMidL n) (z2StrictPosToLocal F)
      (mergeLinkMidZ2 n 0 uPlus 0) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalZ2ObsBox_zero]
  | add a b iha ihb => rw [map_add, evalZ2ObsBox_add, evalZ2ObsBox_add, iha, ihb]
  | single J c =>
    have hMap : z2StrictPosToLocal (AddMonoidAlgebra.single J c) = AddMonoidAlgebra.single J.1 c := by
      simp [z2StrictPosToLocal]
    rw [hMap, evalZ2ObsBox_single, evalZ2ObsBox_single]; congr 2
    unfold spinProd; refine Finset.prod_congr rfl fun e he => ?_
    have h1 : J.1.1 (shiftedEmbedLink4D (z2LinkMidLo n) e) = 1 := (Finset.mem_filter.mp he).2
    have hGe1 : 1 ≤ (shiftedEmbedLink4D (z2LinkMidLo n) e).2 3 :=
      J.2 _ (Finsupp.mem_support_iff.mpr (by rw [h1]; decide))
    simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D, z2LinkMidLo] at hGe1
    have hp : isPosLinkMidZ2 n e := by unfold isPosLinkMidZ2; omega
    have hc : ¬ isCutLinkMidZ2 n e := fun h => by unfold isPosLinkMidZ2 at hp; rw [h.2] at hp; omega
    simp only [mergeLinkMidZ2, dif_neg hc, dif_pos hp]

/-- **Infinite-Volume Link-Midpoint OS Reflection Positivity for 4D Pure `ℤ₂` (`∀ β ≥ 0`):**
For EVERY strictly positive-time (`t ≥ 1`) local observable `F : Z2StrictPosTimeObs` and EVERY
`β ≥ 0`, `0 ≤ (z2BulkState β (Θ_{1/2} F * F)).re` and `(z2BulkState β (Θ_{1/2} F * F)).im = 0`. -/
theorem z2BulkState_linkMid_reflection_positive {β : ℝ} (hβ : 0 ≤ β) (F : Z2StrictPosTimeObs) :
    0 ≤ (z2BulkState β (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal F)).re ∧
    (z2BulkState β (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal F)).im = 0 := by
  have hLim := tendsto_z2BoxState_z2LinkMidBox hβ
    (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal F)
  have hBoxRP : ∀ n : ℕ,
      0 ≤ (z2BoxState (z2LinkMidLo n) (z2LinkMidL n) β
        (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal F)).re ∧
      (z2BoxState (z2LinkMidLo n) (z2LinkMidL n) β
        (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal F)).im = 0 := fun n => by
    have hRP := z2_box_linkMid_reflection_positivity n hβ
      (evalZ2ObsBox (z2LinkMidLo n) (z2LinkMidL n) (z2StrictPosToLocal F))
      (evalZ2ObsBox_strictPos_indep n F)
    have hEqSum : (∑ U : Z2Config4D (z2LinkMidL n),
        evalZ2ObsBox (z2LinkMidLo n) (z2LinkMidL n)
          (z2ObsLinkMidReflect (z2StrictPosToLocal F) * z2StrictPosToLocal F) U *
          (boltzmannWeight4D β U : ℂ)) =
        ∑ U : Z2Config4D (z2LinkMidL n),
          starRingEnd ℂ (evalZ2ObsBox (z2LinkMidLo n) (z2LinkMidL n) (z2StrictPosToLocal F)
            (reflectLinkMidConfigZ2 n U)) *
          evalZ2ObsBox (z2LinkMidLo n) (z2LinkMidL n) (z2StrictPosToLocal F) U *
          (boltzmannWeight4D β U : ℂ) :=
      Finset.sum_congr rfl fun U _ => by rw [evalZ2ObsBox_mul, evalZ2ObsBox_linkMidReflect]
    unfold z2BoxState
    rw [hEqSum, Complex.div_ofReal_re, Complex.div_ofReal_im]
    exact ⟨div_nonneg hRP.1 (partitionFn4D_pos _ β).le, by rw [hRP.2, zero_div]⟩
  exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hLim)
      (Eventually.of_forall fun n => (hBoxRP n).1),
    tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hLim)
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hBoxRP n).2.symm)⟩

end Z2LinkMidRP

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
