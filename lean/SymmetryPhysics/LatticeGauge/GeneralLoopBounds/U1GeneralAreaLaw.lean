/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.MinimalSpanningArea
import SymmetryPhysics.LatticeGauge.U1Deconfinement.InteriorAreaLaw

/-!
# General-Loop Small-`β` Area Law for 4D Compact `U(1)` Villain Lattice Gauge Theory

Proves strict positivity (`∀ β > 0`) and the universal small-`β` exponential area law governed
by the global `ℤ⁴` minimal spanning-surface area `minSpanAreaZ4` (with integer multiplicity)
for **EVERY** finite closed integer 1-current `J : ClosedCurrentZ4` (arbitrary non-planar,
multi-component, and multi-charge loops):

1. `u1BulkWilson_pos`: for every `β > 0` and every `J : ClosedCurrentZ4`, `0 < u1BulkWilson β J`.
2. `u1BulkWilson_general_area_law`: for every `0 < β ≤ 1 / 210` and every `J : ClosedCurrentZ4`,
   `0 < u1BulkWilson β J ≤ Real.exp (-(1 / (8 * β)) * (minSpanAreaZ4 J : ℝ))`.
-/

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- **Unconditional Strict Positivity (`∀ β > 0`, `∀ J : ClosedCurrentZ4`):**
Every closed integer 1-current has strictly positive infinite-volume Villain expectation. -/
theorem u1BulkWilson_pos (J : ClosedCurrentZ4) {β : ℝ} (hβ : 0 < β) :
    0 < u1BulkWilson β J := by
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  obtain ⟨S, hS⟩ := exists_box_surface_of_currentInBox hIn₀
  have hBoxPos : 0 < u1CurrentBoxExpect lo₀ L₀ J.1 β := by
    unfold u1CurrentBoxExpect; rw [if_pos hIn₀]
    exact boxVillainWilsonExpect_re_pos L₀ hβ 1 S hS
  exact lt_of_lt_of_le hBoxPos (u1CurrentBoxExpect_le_bulk lo₀ L₀ J hIn₀ hβ)

/-- **Finite-Box General-Loop Small-`β` Area Law for 4D Compact `U(1)` Villain:**
For every `0 < β ≤ 1 / 210`, every `J : ClosedCurrentZ4`, and every box `[lo, lo + L)` containing `J`:
`u1CurrentBoxExpect lo L J.1 β ≤ Real.exp (-(1 / (8 * β)) * (minSpanAreaZ4 J : ℝ))`. -/
theorem u1CurrentBoxExpect_general_area_law (lo : SiteZ4) (L : Fin 4 → ℕ)
    {J : ClosedCurrentZ4} (hIn : CurrentInBoxU1 lo L J.1)
    {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / 210) :
    u1CurrentBoxExpect lo L J.1 β ≤ Real.exp (-(1 / (8 * β)) * (minSpanAreaZ4 J : ℝ)) := by
  classical
  by_cases hJ0 : J = 0
  · subst hJ0; rw [minSpanAreaZ4_zero, Nat.cast_zero, mul_zero, Real.exp_zero]
    exact (u1CurrentBoxExpect_bounds lo L (0 : ClosedCurrentZ4).1 hβ).2
  set A := minSpanAreaZ4 J
  have hApos : 1 ≤ A := minSpanAreaZ4_pos_of_ne_zero hJ0
  let Jb : BCochain ℤ L 1 := restrictCurrentToBox lo L J.1
  unfold u1CurrentBoxExpect; rw [if_pos hIn]
  change (boxVillainWilsonExpect L β 1 Jb).re ≤ _
  rw [boxVillainWilsonExpect_eq_dual_m L hβ 1 Jb, Complex.ofReal_re, one_smul]
  let B : Finset (BoxCell L 1) := (Finset.univ : Finset (BoxCell L 1)).filter (fun e => Jb e ≠ 0)
  let rootPlaqs : Finset (BoxCell L 2) := B.biUnion edgeIncPlaqs
  let w : BCochain ℤ L 2 → ℝ := fun m => Real.exp (-((bDot ℤ m m : ℝ) / (2 * β)))
  let w2 : BCochain ℤ L 2 → ℝ := fun m => Real.exp (-((bDot ℤ m m : ℝ) / (4 * β)))
  have hSumAll := summable_dual_m_weight L hβ
  have hSumAll2 : Summable w2 := by
    have h2β : 0 < 2 * β := by positivity
    simpa only [w2, show 2 * (2 * β) = 4 * β by ring] using summable_dual_m_weight L h2β
  have hSumDen : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } => w m.1) :=
    hSumAll.comp_injective Subtype.val_injective
  have hDenPos : 0 < ∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }, w m.1 :=
    lt_of_lt_of_le (Real.exp_pos _) (hSumDen.le_tsum ⟨0, map_zero _⟩ fun _ _ => (Real.exp_pos _).le)
  have hCardB : B.card ≤ l1NormCurrent J.1 := by
    have hMap : ∀ e ∈ B, embedBoxCell1 lo e ∈ J.1.support := fun e he =>
      Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp he).2
    exact (Finset.card_le_card_of_injOn (embedBoxCell1 lo) hMap
      (fun _ _ _ _ h => embedBoxCell1_injective lo h)).trans (card_support_le_l1NormCurrent J.1)
  have hCardRoot : rootPlaqs.card ≤ 24 * A := by
    have h1 : rootPlaqs.card ≤ B.card * 6 :=
      (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun e _ => card_edgeIncPlaqs_le e).trans (by simp))
    have h2 := l1NormCurrent_le_four_mul_minSpanAreaZ4 J
    omega
  let M_all := Fintype.card (BoxCell L 2)
  let BClust := (Finset.Icc 1 M_all).biUnion (frontierSets boxPlaqAdj rootPlaqs)
  let bdryType := { m₀ : BCochain ℤ L 2 // (Finset.univ.filter (fun p => m₀ p ≠ 0)) ∈ BClust }
  have hSumBdry2 : Summable (fun m₀ : bdryType => w2 m₀.1) := hSumAll2.comp_injective Subtype.val_injective
  have hNumLe : (∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = -Jb }, w m.1) ≤
      (Real.exp (-(1 / (4 * β)) * (A : ℝ)) * ∑' m₀ : bdryType, w2 m₀.1) *
        (∑' m_ext : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }, w m_ext.1) := by
    have hProdSum : Summable (fun p : bdryType × { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } => w2 p.1.1 * w p.2.1) := by
      refine summable_of_sum_le (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (c := (∑' m₀ : bdryType, w2 m₀.1) * (∑' m_ext : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }, w m_ext.1)) fun F => ?_
      calc ∑ p ∈ F, w2 p.1.1 * w p.2.1
          ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, w2 p.1.1 * w p.2.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩) fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        _ = (∑ a ∈ F.image Prod.fst, w2 a.1) * (∑ b ∈ F.image Prod.snd, w b.1) := by rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ _ := mul_le_mul (hSumBdry2.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
            (hSumDen.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
            (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (tsum_nonneg fun _ => (Real.exp_pos _).le)
    rw [mul_assoc, hSumBdry2.tsum_mul_tsum hSumDen hProdSum, ← tsum_mul_left]
    let C₀Of : BCochain ℤ L 2 → Finset (BoxCell L 2) := fun m =>
      (Finset.univ.filter (fun p => m p ≠ 0)).filter (reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter (fun p => m p ≠ 0)))
    let m₀Of : BCochain ℤ L 2 → BCochain ℤ L 2 := fun m p => if p ∈ C₀Of m then m p else 0
    let mExtOf : BCochain ℤ L 2 → BCochain ℤ L 2 := fun m p => if p ∈ C₀Of m then 0 else m p
    have hSplitSpec : ∀ (m : BCochain ℤ L 2), bdAdj ℤ L 1 m = -Jb →
        (Finset.univ.filter (fun p => m₀Of m p ≠ 0)) ∈ BClust ∧
        bdAdj ℤ L 1 (m₀Of m) = -Jb ∧ bdAdj ℤ L 1 (mExtOf m) = 0 := fun m hm => by
      let S := (Finset.univ : Finset (BoxCell L 2)).filter (fun p => m p ≠ 0)
      let C₀ := C₀Of m
      let m₀ := m₀Of m
      let m_ext := mExtOf m
      have hSupp0 : (Finset.univ : Finset (BoxCell L 2)).filter (fun p => m₀ p ≠ 0) = C₀ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m₀, m₀Of, C₀, C₀Of]
        by_cases h : m p ≠ 0 ∧ reachInGraph boxPlaqAdj rootPlaqs (Finset.univ.filter fun p => m p ≠ 0) p <;> simp [h]
      have hAdjSplit : bdAdj ℤ L 1 m₀ = -Jb ∧ bdAdj ℤ L 1 m_ext = 0 := by
        have hSum : m = m₀ + m_ext := funext fun p => by simp only [Pi.add_apply, m₀, m_ext, m₀Of, mExtOf]; split_ifs <;> simp
        have hAdjSum : ∀ e, bdAdj ℤ L 1 m₀ e + bdAdj ℤ L 1 m_ext e = -Jb e := fun e =>
          congrFun (by rw [← map_add, ← hSum, hm] : bdAdj ℤ L 1 m₀ + bdAdj ℤ L 1 m_ext = -Jb) e
        have hZeroOn : ∀ (f : BCochain ℤ L 2) (e : BoxCell L 1),
            (∀ p ∈ edgeIncPlaqs e, f p = 0) → bdAdj ℤ L 1 f e = 0 := fun f e hf => by
          simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_eq_zero fun μ _ => ?_; by_cases hμ : μ ∉ e.1.1.1
          · rw [dif_pos hμ]
            have h1 : (if hpos : 0 < (e.1.2 μ).val then f (boxCofaceBack e μ hμ hpos) else 0) = 0 := by
              split_ifs with hpos; (exact hf _ (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ, Finset.mem_union]; left; rw [dif_pos hpos]; exact Finset.mem_singleton_self _⟩)); rfl
            have h2 : (if hlt : (e.1.2 μ).val + 1 < L μ then f (boxCofaceFwd e μ hμ hlt) else 0) = 0 := by
              split_ifs with hlt; (exact hf _ (Finset.mem_biUnion.mpr ⟨μ, Finset.mem_univ _, by rw [dif_pos hμ, Finset.mem_union]; right; rw [dif_pos hlt]; exact Finset.mem_singleton_self _⟩)); rfl
            rw [h1, h2, sub_self, mul_zero]
          · rw [dif_neg hμ]
        have hExtZero : bdAdj ℤ L 1 m_ext = 0 := by
          ext e; by_cases hTouch : ∃ p ∈ C₀, p ∈ edgeIncPlaqs e
          · obtain ⟨p₀, hp₀C, hp₀e⟩ := hTouch
            refine hZeroOn m_ext e fun p hpe => ?_; dsimp only [m_ext, mExtOf]
            by_cases hpC : p ∈ C₀; (exact if_pos hpC); rw [if_neg hpC]; by_contra hmp
            have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
            have hAdj : boxPlaqAdj p₀ p := ⟨e, (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p₀ e).mpr hp₀e,
              (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p e).mpr hpe⟩
            rcases Finset.mem_filter.mp hp₀C with ⟨hp₀S, r, hrR, hrS, hrp₀⟩
            exact hpC (Finset.mem_filter.mpr ⟨hpS, r, hrR, hrS, hrp₀.tail ⟨hp₀S, hpS, hAdj⟩⟩)
          · push Not at hTouch
            have h0Zero : bdAdj ℤ L 1 m₀ e = 0 := hZeroOn m₀ e fun p hpe => by
              dsimp only [m₀, m₀Of]; exact if_neg fun hpC => hTouch p hpC hpe
            have hJe0 : Jb e = 0 := by
              by_contra hJe
              have hme : bdAdj ℤ L 1 m e ≠ 0 := by rw [hm]; simp [hJe]
              have hEx : ∃ p ∈ edgeIncPlaqs e, m p ≠ 0 := by by_contra hAll; push Not at hAll; exact hme (hZeroOn m e hAll)
              obtain ⟨p, hpe, hmp⟩ := hEx
              have hpR : p ∈ rootPlaqs := Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJe⟩, hpe⟩
              have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
              exact hTouch p (Finset.mem_filter.mpr ⟨hpS, p, hpR, hpS, .refl⟩) hpe
            have hA := hAdjSum e; rw [h0Zero, hJe0, neg_zero, zero_add] at hA; exact hA
        exact ⟨by ext e; have hA := hAdjSum e; rw [hExtZero, Pi.zero_apply, add_zero] at hA; exact hA, hExtZero⟩
      have hC0Pos : 1 ≤ C₀.card := by
        have hArea := minSpanAreaZ4_le_box_surface hIn hAdjSplit.1
        by_contra h0; push Not at h0
        have hEmp : C₀ = ∅ := Finset.card_eq_zero.mp (by omega)
        have hSum0 : ∑ p : BoxCell L 2, (m₀ p).natAbs = 0 := Finset.sum_eq_zero fun p _ => by
          have : m₀ p = 0 := by dsimp only [m₀, m₀Of]; rw [show C₀Of m = ∅ from hEmp]; simp
          simp [this]
        omega
      have hC0Mem : C₀ ∈ BClust := by
        refine Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hC0Pos, Finset.card_le_univ C₀⟩, ?_⟩
        simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and]
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, r, hrR, hrS, hrPath⟩
        refine ⟨r, hrR, Finset.mem_filter.mpr ⟨hrS, r, hrR, hrS, .refl⟩, ?_⟩
        clear hx; induction hrPath with
        | refl => exact .refl
        | @tail a b hra hab ih =>
          exact (ih hab.1).tail ⟨Finset.mem_filter.mpr ⟨hab.1, r, hrR, hrS, hra⟩,
            Finset.mem_filter.mpr ⟨hab.2.1, r, hrR, hrS, hra.tail hab⟩, hab.2.2⟩
      exact ⟨by rwa [hSupp0], hAdjSplit.1, hAdjSplit.2⟩
    let split : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = -Jb } →
        bdryType × { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } := fun ⟨m, hm⟩ =>
      (⟨m₀Of m, (hSplitSpec m hm).1⟩, ⟨mExtOf m, (hSplitSpec m hm).2.2⟩)
    have hSplitInj : Function.Injective split := by
      intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hEq
      apply Subtype.ext; funext p
      have h1 : m₀Of m₁ p = m₀Of m₂ p :=
        congrFun (congrArg (fun x : bdryType × { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } => x.1.1) hEq) p
      have h2 : mExtOf m₁ p = mExtOf m₂ p :=
        congrFun (congrArg (fun x : bdryType × { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } => x.2.1) hEq) p
      have hS1 : m₀Of m₁ p + mExtOf m₁ p = m₁ p := by dsimp only [m₀Of, mExtOf]; split_ifs <;> simp
      have hS2 : m₀Of m₂ p + mExtOf m₂ p = m₂ p := by dsimp only [m₀Of, mExtOf]; split_ifs <;> simp
      linarith
    have hSplitW : ∀ m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = -Jb },
        w m.1 ≤ Real.exp (-(1 / (4 * β)) * (A : ℝ)) * (w2 (split m).1.1 * w (split m).2.1) := fun ⟨m, hm⟩ => by
      have hDotSplit : bDot ℤ m m = bDot ℤ (m₀Of m) (m₀Of m) + bDot ℤ (mExtOf m) (mExtOf m) := by
        unfold bDot; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by dsimp only [m₀Of, mExtOf]; split_ifs <;> ring
      have hAreaLe : (A : ℝ) ≤ (bDot ℤ (m₀Of m) (m₀Of m) : ℝ) := by
        have h1 : A ≤ ∑ p : BoxCell L 2, (m₀Of m p).natAbs :=
          minSpanAreaZ4_le_box_surface hIn (hSplitSpec m hm).2.1
        have h2 : (∑ p : BoxCell L 2, ((m₀Of m p).natAbs : ℤ)) ≤ bDot ℤ (m₀Of m) (m₀Of m) := by
          unfold bDot; refine Finset.sum_le_sum fun p _ => ?_
          rcases Int.natAbs_eq (m₀Of m p) with h | h <;> nlinarith [Int.natCast_nonneg (m₀Of m p).natAbs]
        have h1Z : (A : ℤ) ≤ ∑ p : BoxCell L 2, ((m₀Of m p).natAbs : ℤ) := by exact_mod_cast h1
        exact_mod_cast h1Z.trans h2
      dsimp only [w, w2, split]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [hDotSplit, Int.cast_add]
      have hβPos : 0 < 4 * β := by positivity
      have hDiv : (A : ℝ) / (4 * β) ≤ (bDot ℤ (m₀Of m) (m₀Of m) : ℝ) / (4 * β) :=
        div_le_div_of_nonneg_right hAreaLe hβPos.le
      have hEq1 : -((bDot ℤ (m₀Of m) (m₀Of m) + bDot ℤ (mExtOf m) (mExtOf m) : ℝ) / (2 * β)) =
          -((bDot ℤ (m₀Of m) (m₀Of m) : ℝ) / (4 * β)) +
          (-((bDot ℤ (m₀Of m) (m₀Of m) : ℝ) / (4 * β)) + -((bDot ℤ (mExtOf m) (mExtOf m) : ℝ) / (2 * β))) := by ring
      rw [hEq1]; linarith [show -(1 / (4 * β)) * (A : ℝ) = -((A : ℝ) / (4 * β)) by ring]
    have hProdSumMul : Summable (fun p : bdryType × { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } =>
        Real.exp (-(1 / (4 * β)) * (A : ℝ)) * (w2 p.1.1 * w p.2.1)) := hProdSum.mul_left _
    have hSumM : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = -Jb } => w m.1) :=
      hSumAll.comp_injective Subtype.val_injective
    refine le_of_tendsto hSumM.hasSum (Filter.Eventually.of_forall fun F => ?_)
    calc ∑ m ∈ F, w m.1
        ≤ ∑ m ∈ F, Real.exp (-(1 / (4 * β)) * (A : ℝ)) * (w2 (split m).1.1 * w (split m).2.1) :=
          Finset.sum_le_sum fun m _ => hSplitW m
      _ = ∑ p ∈ F.image split, Real.exp (-(1 / (4 * β)) * (A : ℝ)) * (w2 p.1.1 * w p.2.1) :=
          (Finset.sum_image (f := fun p : bdryType × { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } =>
            Real.exp (-(1 / (4 * β)) * (A : ℝ)) * (w2 p.1.1 * w p.2.1))
            (fun _ _ _ _ h => hSplitInj h)).symm
      _ ≤ _ := hProdSumMul.sum_le_tsum _ fun _ _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hRatioLe : (∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = -Jb }, w m.1) /
      (∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }, w m.1) ≤
      Real.exp (-(1 / (4 * β)) * (A : ℝ)) * ∑' m₀ : bdryType, w2 m₀.1 := by
    rw [div_le_iff₀ hDenPos]; exact hNumLe
  refine hRatioLe.trans ?_
  let g2 : { r : ℤ // r ≠ 0 } → ℝ := fun r => Real.exp (-((1 / (4 * β)) * (r.1 : ℝ) ^ 2))
  let c₂ : ℝ := ∑' r : { r : ℤ // r ≠ 0 }, g2 r
  have hcGe2 : 2 ≤ 1 / (4 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hc2Le : c₂ ≤ 4 * Real.exp (-(1 / (4 * β))) := tsum_exp_neg_mul_sq_ne_zero_le hcGe2
  have hc2nn : 0 ≤ c₂ := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hSumG2 : Summable g2 := (summable_exp_neg_mul_sq (by positivity)).comp_injective Subtype.val_injective
  have hFiber : ∀ C₀ ∈ BClust,
      (∑' m₀ : { m₀ : BCochain ℤ L 2 // Finset.univ.filter (fun p => m₀ p ≠ 0) = C₀ }, w2 m₀.1) = c₂ ^ C₀.card := by
    intro C₀ _
    let eqv : { m₀ : BCochain ℤ L 2 // Finset.univ.filter (fun p => m₀ p ≠ 0) = C₀ } ≃
        (C₀ → { r : ℤ // r ≠ 0 }) :=
      { toFun := fun ⟨m₀, hm₀⟩ p => ⟨m₀ p.1, by have hp := p.2; simp only [← hm₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp⟩
        invFun := fun f => ⟨fun p => if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0, by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : p ∈ C₀; (rw [dif_pos h]; simp [h, (f ⟨p, h⟩).2]); rw [dif_neg h]; simp [h]⟩
        left_inv := fun ⟨m₀, hm₀⟩ => Subtype.ext (funext fun p => by
          dsimp only; by_cases h : p ∈ C₀; (exact dif_pos h)
          rw [dif_neg h]; by_contra hne; exact h (hm₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => hne h0.symm⟩))
        right_inv := fun f => funext fun ⟨p, hp⟩ => Subtype.ext (by dsimp only; exact dif_pos hp) }
    have hwEq : ∀ f : C₀ → { r : ℤ // r ≠ 0 }, w2 (eqv.symm f).1 = ∏ p : C₀, g2 (f p) := fun f => by
      dsimp only [w2, eqv, g2, Equiv.coe_fn_symm_mk]; rw [← Real.exp_sum]; congr 1
      unfold bDot; rw [show ∑ p : BoxCell L 2, (if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0) * (if h : p ∈ C₀ then (f ⟨p, h⟩).1 else 0) =
          ∑ p ∈ C₀, (if h : p ∈ C₀ then (f ⟨p, h⟩).1 * (f ⟨p, h⟩).1 else 0) from by
        rw [Finset.sum_subset (Finset.subset_univ C₀)]
        · exact Finset.sum_congr rfl fun p _ => by by_cases hp : p ∈ C₀ <;> simp [hp]
        · intro p _ hp; simp [hp]]
      rw [← Finset.sum_coe_sort C₀]; push_cast; rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by simp only [dif_pos p.2]; push_cast; ring
    rw [← eqv.symm.tsum_eq]; simp_rw [hwEq]
    exact (tsum_finset_pi_prod (fun _ => (Real.exp_pos _).le) hSumG2 C₀).2
  have hGroupSum : ∑' m₀ : bdryType, w2 m₀.1 = ∑ C₀ ∈ BClust, c₂ ^ C₀.card := by
    rw [tsum_subtype_mem_finset w2 (fun m₀ => Finset.univ.filter fun p => m₀ p ≠ 0) BClust hSumAll2 (fun _ => (Real.exp_pos _).le)]
    exact Finset.sum_congr rfl fun C₀ hC₀ => hFiber C₀ hC₀
  rw [hGroupSum]
  have hBaseLe : (2 : ℝ) ^ 24 * c₂ ≤ 1 / 2 := by
    have hExp27 : (2 : ℝ) ^ 27 ≤ Real.exp (1 / (4 * β)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h27 : (27 : ℝ) ≤ 1 / (4 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
      calc (2 : ℝ) ^ 27 ≤ (Real.exp 1) ^ 27 := pow_le_pow_left₀ (by norm_num) h2e 27
        _ = Real.exp 27 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (1 / (4 * β)) := Real.exp_le_exp.mpr h27
    calc (2 : ℝ) ^ 24 * c₂ ≤ (2 : ℝ) ^ 24 * (4 * Real.exp (-(1 / (4 * β)))) := mul_le_mul_of_nonneg_left hc2Le (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ 27 * Real.exp (-(1 / (4 * β)))) := by ring
      _ ≤ (1 / 2 : ℝ) * (Real.exp (1 / (4 * β)) * Real.exp (-(1 / (4 * β)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hExp27 (Real.exp_pos _).le) (by norm_num)
      _ = 1 / 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hDisj : Set.PairwiseDisjoint (Finset.Icc 1 M_all : Set ℕ) (frontierSets boxPlaqAdj rootPlaqs) :=
    fun n₁ _ n₂ _ hne => Finset.disjoint_left.mpr fun C h1 h2 => by
      simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact hne (h1.1.symm.trans h2.1)
  have hBdryBound : ∑ C₀ ∈ BClust, c₂ ^ C₀.card ≤ (2 : ℝ) ^ (24 * A) := by
    rw [Finset.sum_biUnion hDisj]
    have hEach : ∀ n ∈ Finset.Icc 1 M_all,
        ∑ C₀ ∈ frontierSets boxPlaqAdj rootPlaqs n, c₂ ^ C₀.card ≤ (2 : ℝ) ^ (24 * A) * (1 / 2 : ℝ) ^ n := fun n _ => by
      have hCardF := card_frontierSets_le boxPlaqAdj card_boxPlaqAdj_le n rootPlaqs
      have hCardR : ((frontierSets boxPlaqAdj rootPlaqs n).card : ℝ) ≤ (2 : ℝ) ^ (24 * A) * ((2 : ℝ) ^ 24) ^ n := by
        have hNat : (frontierSets boxPlaqAdj rootPlaqs n).card ≤ 2 ^ (24 * A) * (2 ^ 24) ^ n :=
          hCardF.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardRoot))
        exact_mod_cast hNat
      calc ∑ C₀ ∈ frontierSets boxPlaqAdj rootPlaqs n, c₂ ^ C₀.card
          = ((frontierSets boxPlaqAdj rootPlaqs n).card : ℝ) * c₂ ^ n := by
              rw [Finset.sum_congr rfl fun C₀ hC₀ => by
                simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at hC₀; rw [hC₀.1]]
              simp
        _ ≤ (2 : ℝ) ^ (24 * A) * ((2 : ℝ) ^ 24) ^ n * c₂ ^ n := mul_le_mul_of_nonneg_right hCardR (pow_nonneg hc2nn n)
        _ = (2 : ℝ) ^ (24 * A) * ((2 : ℝ) ^ 24 * c₂) ^ n := by rw [mul_assoc, ← mul_pow]
        _ ≤ (2 : ℝ) ^ (24 * A) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBaseLe n) (by positivity)
    calc ∑ n ∈ Finset.Icc 1 M_all, ∑ C₀ ∈ frontierSets boxPlaqAdj rootPlaqs n, c₂ ^ C₀.card
        ≤ ∑ n ∈ Finset.Icc 1 M_all, (2 : ℝ) ^ (24 * A) * (1 / 2 : ℝ) ^ n := Finset.sum_le_sum hEach
      _ = (2 : ℝ) ^ (24 * A) * ∑ n ∈ Finset.Icc 1 M_all, (1 / 2 : ℝ) ^ n := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 : ℝ) ^ (24 * A) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hSumK : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (1 + k)) := by
            simp_rw [pow_add]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          have hInj : Function.Injective (fun n : Finset.Icc 1 M_all => n.1 - 1) := fun a b h => Subtype.ext (by
            dsimp only at h; have ha := (Finset.mem_Icc.mp a.2).1; have hb := (Finset.mem_Icc.mp b.2).1; omega)
          have hLe : ∑ n ∈ Finset.Icc 1 M_all, (1 / 2 : ℝ) ^ n ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (1 + k) := by
            rw [← Finset.sum_coe_sort (Finset.Icc 1 M_all)]
            have hRe : ∑ n : Finset.Icc 1 M_all, (1 / 2 : ℝ) ^ n.1 = ∑ n : Finset.Icc 1 M_all, (1 / 2 : ℝ) ^ (1 + (n.1 - 1)) :=
              Finset.sum_congr rfl fun n _ => by rw [Nat.add_sub_of_le (Finset.mem_Icc.mp n.2).1]
            rw [hRe, ← Finset.sum_image (s := Finset.univ) (f := fun k => (1 / 2 : ℝ) ^ (1 + k))
                (g := fun n : Finset.Icc 1 M_all => n.1 - 1) (fun _ _ _ _ h => hInj h)]
            exact hSumK.sum_le_tsum _ fun _ _ => by positivity
          have hEq1 : (∑' k : ℕ, (1 / 2 : ℝ) ^ (1 + k)) = 1 := by
            simp_rw [pow_add, pow_one]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
          linarith
      _ = (2 : ℝ) ^ (24 * A) := mul_one _
  have h24Le : (2 : ℝ) ^ (24 * A) ≤ Real.exp ((1 / (8 * β)) * (A : ℝ)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h24 : (24 : ℝ) ≤ 1 / (8 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc (2 : ℝ) ^ (24 * A) = ((2 : ℝ) ^ 24) ^ A := pow_mul _ _ _
      _ ≤ (Real.exp 24) ^ A := pow_le_pow_left₀ (by positivity)
          (by calc (2 : ℝ) ^ 24 ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) h2e 24
                _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num) A
      _ = Real.exp (24 * (A : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp ((1 / (8 * β)) * (A : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h24 (Nat.cast_nonneg A))
  calc Real.exp (-(1 / (4 * β)) * (A : ℝ)) * ∑ C₀ ∈ BClust, c₂ ^ C₀.card
      ≤ Real.exp (-(1 / (4 * β)) * (A : ℝ)) * Real.exp ((1 / (8 * β)) * (A : ℝ)) :=
        mul_le_mul_of_nonneg_left (hBdryBound.trans h24Le) (Real.exp_pos _).le
    _ = Real.exp (-(1 / (8 * β)) * (A : ℝ)) := by rw [← Real.exp_add]; congr 1; ring

/-- **Infinite-Volume General-Loop Small-`β` Area Law for 4D Compact `U(1)` Villain:**
For every `0 < β ≤ 1 / 210` and EVERY closed integer 1-current `J : ClosedCurrentZ4` (arbitrary
non-planar, multi-component, multi-charge loops),
`0 < u1BulkWilson β J ≤ exp(-(1 / (8 * β)) * minSpanAreaZ4 J)`. -/
theorem u1BulkWilson_general_area_law {β : ℝ} (hβ : 0 < β) (hSmall : β ≤ 1 / 210)
    (J : ClosedCurrentZ4) :
    0 < u1BulkWilson β J ∧
    u1BulkWilson β J ≤ Real.exp (-(1 / (8 * β)) * (minSpanAreaZ4 J : ℝ)) := by
  refine ⟨u1BulkWilson_pos J hβ, ?_⟩
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
  have hLim := tendsto_u1CurrentBoxExpect_centeredBox J hβ
  refine le_of_tendsto hLim ?_
  filter_upwards [isExhaustionU1_centeredBox lo₀ L₀] with n hLe
  exact u1CurrentBoxExpect_general_area_law _ _ (currentInBoxU1_mono hLe hIn₀) hβ hSmall

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
