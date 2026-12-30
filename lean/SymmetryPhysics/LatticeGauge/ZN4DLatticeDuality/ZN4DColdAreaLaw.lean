/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DFreeAreaLaw
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DColdBulkLimit
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DColdDualExpansion

/-!
# Small-`β` Cold-BC Area Law for 4D `ℤ_N` Villain Lattice Gauge Theory

Proves the position-, volume-, and `N`-uniform small-`β` confining area law (`0 < β ≤ 1 / 210`)
for 4D `ℤ_N` Villain lattice gauge theory (`N ≥ 1`) with **cold** boundary conditions, matching the
same boundary condition as the dual 't Hooft disorder loop:

1. **Discrete IVT Boundary-Distance Bound (`card_ge_of_reflTransGen_coord_gap`):**
   Every `boxPlaqAdj`-step changes any coordinate by at most `1`, so any connected plaquette cluster
   reaching from a deep interior loop to a boundary link of `Λ_{L+1}` has cardinality at least the
   coordinate gap `≥ R * T`.
2. **Deep Finite-Box & Infinite-Volume Cold-BC Small-`β` Area Law
   (`znCold_interiorRect_area_law_deep`, `znColdBulkWilson_area_law`):**
   For every `N ≥ 1`, `0 < β ≤ 1 / 210`, and charge `q : ℤ` with `(q : ZMod N) ≠ 0`,
   `0 < znColdBulkWilson N β v₀ q R T ≤ exp(-(1 / (4 * β)) * (R * T))`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. Discrete IVT Boundary-Distance Bound for `boxPlaqAdj` -/

lemma mem_edgeIncPlaqs_coord_bounds (L : Fin 4 → ℕ) {e : BoxCell L 1} {p : BoxCell L 2}
    (hp : p ∈ edgeIncPlaqs e) (α : Fin 4) :
    (p.1.2 α).val = (e.1.2 α).val ∨ (p.1.2 α).val + 1 = (e.1.2 α).val := by
  rcases Finset.mem_biUnion.mp hp with ⟨μ, _, hμp⟩
  by_cases hμ : μ ∉ e.1.1.1
  · rw [dif_pos hμ, Finset.mem_union] at hμp
    rcases hμp with hBack | hFwd
    · by_cases hpos : 0 < (e.1.2 μ).val
      · rw [dif_pos hpos, Finset.mem_singleton] at hBack; subst hBack
        by_cases hα : α = μ
        · subst hα; right; simp [boxCofaceBack]; omega
        · left; simp [boxCofaceBack, hα]
      · rw [dif_neg hpos] at hBack; exact absurd hBack (Finset.notMem_empty _)
    · by_cases hlt : (e.1.2 μ).val + 1 < L μ
      · rw [dif_pos hlt, Finset.mem_singleton] at hFwd; subst hFwd
        left; simp [boxCofaceFwd]
      · rw [dif_neg hlt] at hFwd; exact absurd hFwd (Finset.notMem_empty _)
  · rw [dif_neg hμ] at hμp; exact absurd hμp (Finset.notMem_empty _)

lemma boxPlaqAdj_coord_diff_le_one (L : Fin 4 → ℕ) {p q : BoxCell L 2}
    (h : boxPlaqAdj p q) (α : Fin 4) :
    (p.1.2 α).val ≤ (q.1.2 α).val + 1 ∧ (q.1.2 α).val ≤ (p.1.2 α).val + 1 := by
  rcases h with ⟨e, hpe, hqe⟩
  have hp := mem_edgeIncPlaqs_coord_bounds L ((mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p e).mp hpe) α
  have hq := mem_edgeIncPlaqs_coord_bounds L ((mem_boxPlaqEdges_iff_mem_edgeIncPlaqs q e).mp hqe) α
  omega

private lemma mem_image_of_reflTransGen_step_le_one {V : Type*} [DecidableEq V]
    (adj : V → V → Prop) (f : V → ℕ)
    (hStep : ∀ a b, adj a b → f a ≤ f b + 1 ∧ f b ≤ f a + 1)
    (C : Finset V) {r p : V} (hr : r ∈ C)
    (hPath : Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ adj a b) r p) :
    ∀ k : ℕ, min (f r) (f p) ≤ k → k ≤ max (f r) (f p) → k ∈ C.image f := by
  induction hPath with
  | refl =>
      intro k h1 h2
      have hk : k = f r := by omega
      exact hk ▸ Finset.mem_image_of_mem f hr
  | @tail a b _ hab ih =>
      intro k h1 h2
      by_cases hkb : k = f b
      · exact hkb ▸ Finset.mem_image_of_mem f hab.2.1
      · have hs := hStep a b hab.2.2
        exact ih k (by omega) (by omega)

lemma card_ge_of_reflTransGen_coord_gap (L : Fin 4 → ℕ) (C : Finset (BoxCell L 2))
    {r p : BoxCell L 2} (hr : r ∈ C)
    (hPath : Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ boxPlaqAdj a b) r p)
    (α : Fin 4) :
    max (r.1.2 α).val (p.1.2 α).val - min (r.1.2 α).val (p.1.2 α).val ≤ C.card := by
  let f : BoxCell L 2 → ℕ := fun v => (v.1.2 α).val
  have hSub : Finset.Icc (min (f r) (f p)) (max (f r) (f p)) ⊆ C.image f := fun k hk =>
    mem_image_of_reflTransGen_step_le_one boxPlaqAdj f
      (fun _ _ h => boxPlaqAdj_coord_diff_le_one L h α) C hr hPath k
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have h1 := (Finset.card_le_card hSub).trans Finset.card_image_le
  rw [Nat.card_Icc] at h1; dsimp only [f] at h1; omega

/-! ### 2. Deep Cold-BC Finite-Box & Infinite-Volume Small-`β` Area Law -/

/-- A rectangular `R × T` loop at `x₀` in `Λ_{boxDualL L}` with L∞ distance `≥ R * T + 2` from
every boundary face of `Λ_{boxDualL L}`. -/
def DeepColdRectValid (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ) : Prop :=
  1 ≤ R ∧ 1 ≤ T ∧
  R * T + 2 ≤ x₀ 0 ∧ x₀ 0 + R + R * T + 2 ≤ L 0 ∧
  R * T + 2 ≤ x₀ 1 ∧ x₀ 1 + R * T + 2 ≤ L 1 ∧
  R * T + 2 ≤ x₀ 2 ∧ x₀ 2 + R * T + 2 ≤ L 2 ∧
  R * T + 2 ≤ x₀ 3 ∧ x₀ 3 + T + R * T + 2 ≤ L 3

lemma deepColdRectValid_to_interiorValid {L x₀ : Fin 4 → ℕ} {R T : ℕ}
    (hD : DeepColdRectValid L x₀ R T) :
    InteriorRectValid (boxDualL L) x₀ R T := by
  rcases hD with ⟨hR, hT, h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩
  exact ⟨hR, by dsimp [boxDualL]; omega, by dsimp [boxDualL]; omega,
    by dsimp [boxDualL]; omega, hT, by dsimp [boxDualL]; omega⟩

private lemma supp_rectLoop_coord_bounds {L x₀ : Fin 4 → ℕ} {R T : ℕ}
    (hD : DeepColdRectValid L x₀ R T) {e : BoxCell (boxDualL L) 1}
    (he : boxInteriorRectLoopCurrent (boxDualL L) x₀ R T e ≠ 0) :
    (x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val ≤ x₀ 0 + R) ∧
    (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧
    (x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val ≤ x₀ 3 + T) := by
  rw [boxInteriorRectLoopCurrent_apply (boxDualL L) x₀ R T (deepColdRectValid_to_interiorValid hD) e] at he
  by_cases h0 : e.1.1 = dir1 0
  · rw [if_pos h0] at he
    split_ifs at he with hb ht
    · exact ⟨⟨hb.1, by omega⟩, hb.2.2.1, hb.2.2.2.1, ⟨by omega, by omega⟩⟩
    · exact ⟨⟨ht.1, by omega⟩, ht.2.2.1, ht.2.2.2.1, ⟨by omega, by omega⟩⟩
    · exact absurd rfl he
  · rw [if_neg h0] at he
    by_cases h3 : e.1.1 = dir1 3
    · rw [if_pos h3] at he
      split_ifs at he with hr hl
      · exact ⟨⟨by omega, by omega⟩, hr.2.1, hr.2.2.1, ⟨hr.2.2.2.1, by omega⟩⟩
      · exact ⟨⟨by omega, by omega⟩, hl.2.1, hl.2.2.1, ⟨hl.2.2.2.1, by omega⟩⟩
      · exact absurd rfl he
    · rw [if_neg h3] at he; exact absurd rfl he

/-- **Deep Cold-BC Finite-Box Small-`β` Area Law (`0 < β ≤ 1 / 210`, `(q : ZMod N) ≠ 0`):** -/
theorem znCold_interiorRect_area_law_deep (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (hβSmall : β ≤ 1 / 210)
    (x₀ : Fin 4 → ℕ) {q : ℤ} (hq : (q : ZMod N) ≠ 0) (R T : ℕ)
    (hD : DeepColdRectValid L x₀ R T) :
    let Jc : ColdIntCell L 1 → ZMod N := fun e => znRectLoopCurrent (boxDualL L) N x₀ q R T e.1
    0 < znColdWilsonExpectRe L N β Jc ∧
    znColdWilsonExpectRe L N β Jc ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
  classical
  intro Jc
  have hV := deepColdRectValid_to_interiorValid hD
  rcases hD with ⟨hR, hT, h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩
  have hD' : DeepColdRectValid L x₀ R T := ⟨hR, hT, h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩
  have hSuppInt : ∀ e : BoxCell (boxDualL L) 1,
      boxInteriorRectLoopCurrent (boxDualL L) x₀ R T e ≠ 0 → IsColdIntCell L e := fun e he α _ => by
    have hB := supp_rectLoop_coord_bounds hD' he
    match α with
    | 0 => exact ⟨by omega, by omega⟩
    | 1 => exact ⟨by omega, by omega⟩
    | 2 => exact ⟨by omega, by omega⟩
    | 3 => exact ⟨by omega, by omega⟩
  have hPos : 0 < znColdWilsonExpectRe L N β Jc := by
    have hFree := (znFree_interiorRect_area_law (boxDualL L) N hβ hβSmall x₀ hq R T hV).1
    have hExtJ : extendColdZero (ZMod N) L Jc = znRectLoopCurrent (boxDualL L) N x₀ q R T := by
      ext e; simp only [extendColdZero, Jc]
      by_cases he : IsColdIntCell L e
      · rw [dif_pos he]
      · rw [dif_neg he]; unfold znRectLoopCurrent
        have h0 : boxInteriorRectLoopCurrent (boxDualL L) x₀ R T e = 0 := by
          by_contra hne; exact he (hSuppInt e hne)
        simp [h0]
    have hLe := znFreeWilsonExpectRe_le_znColdWilsonExpectRe L N hβ Jc
    rw [hExtJ] at hLe
    exact lt_of_lt_of_le hFree hLe
  refine ⟨hPos, ?_⟩
  rw [znColdWilsonExpectRe_eq_dual_int L N hβ Jc]
  let Ld := boxDualL L
  let B : Finset (BoxCell Ld 1) :=
    (Finset.univ : Finset (BoxCell Ld 1)).filter (fun e => boxInteriorRectLoopCurrent Ld x₀ R T e ≠ 0)
  let rootPlaqs : Finset (BoxCell Ld 2) := B.biUnion edgeIncPlaqs
  let w : BCochain ℤ Ld 2 → ℝ := fun m => Real.exp (-((bDot ℤ m m : ℝ) / (2 * β)))
  let wC : (ColdIntCell L 2 → ℤ) → ℝ := fun m => w (extendColdZero ℤ L m)
  let denType := { m : ColdIntCell L 2 → ℤ // ∀ e : ColdIntCell L 1,
    bdAdj (ZMod N) Ld 1 (intToZModCochain N (extendColdZero ℤ L m)) e.1 = 0 }
  let numType := { m : ColdIntCell L 2 → ℤ // ∀ e : ColdIntCell L 1,
    bdAdj (ZMod N) Ld 1 (intToZModCochain N (extendColdZero ℤ L m)) e.1 = -Jc e }
  have hSumAll := summable_dual_m_weight Ld hβ
  have hSumDen : Summable (fun m : denType => wC m.1) :=
    (hSumAll.comp_injective (extendColdZero_injective ℤ L 2)).comp_injective Subtype.val_injective
  have hDenPos : 0 < ∑' m : denType, wC m.1 :=
    lt_of_lt_of_le (Real.exp_pos _)
      (hSumDen.le_tsum ⟨0, fun e => by
        rw [show intToZModCochain N (extendColdZero ℤ L (0 : ColdIntCell L 2 → ℤ)) = 0 from
          funext fun p => by simp [intToZModCochain, extendColdZero], map_zero]; rfl⟩
        fun _ _ => (Real.exp_pos _).le)
  have hCardRoot : rootPlaqs.card ≤ 24 * (R * T) := zn_card_rootPlaqs_le Ld x₀ R T hV
  let BClust := (Finset.Icc (R * T) (Fintype.card (BoxCell Ld 2))).biUnion (frontierSets boxPlaqAdj rootPlaqs)
  let bdryType := { m₀ : BCochain ℤ Ld 2 // (Finset.univ.filter (fun p => m₀ p ≠ 0)) ∈ BClust }
  have hSumBdry : Summable (fun m₀ : bdryType => w m₀.1) := hSumAll.comp_injective Subtype.val_injective
  have hRootDeep : ∀ r ∈ rootPlaqs, ∀ α : Fin 4,
      R * T + 1 ≤ (r.1.2 α).val ∧ (r.1.2 α).val + R * T + 2 ≤ L α := fun r hr α => by
    rcases Finset.mem_biUnion.mp hr with ⟨e, heB, hre⟩
    have hBe := supp_rectLoop_coord_bounds hD' (Finset.mem_filter.mp heB).2
    have hC := mem_edgeIncPlaqs_coord_bounds Ld hre α
    match α with
    | 0 => omega
    | 1 => omega
    | 2 => omega
    | 3 => omega
  have hNumLe : (∑' m : numType, wC m.1) ≤ (∑' m₀ : bdryType, w m₀.1) * (∑' m_ext : denType, wC m_ext.1) := by
    have hProdSum : Summable (fun p : bdryType × denType => w p.1.1 * wC p.2.1) := by
      refine summable_of_sum_le (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (c := (∑' m₀ : bdryType, w m₀.1) * (∑' m_ext : denType, wC m_ext.1)) fun F => ?_
      calc ∑ p ∈ F, w p.1.1 * wC p.2.1
          ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, w p.1.1 * wC p.2.1 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
              fun _ _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        _ = (∑ a ∈ F.image Prod.fst, w a.1) * (∑ b ∈ F.image Prod.snd, wC b.1) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ _ := mul_le_mul (hSumBdry.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
            (hSumDen.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le)
            (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (tsum_nonneg fun _ => (Real.exp_pos _).le)
    rw [hSumBdry.tsum_mul_tsum hSumDen hProdSum]
    let C₀Of : (ColdIntCell L 2 → ℤ) → Finset (BoxCell Ld 2) := fun m =>
      let S := (Finset.univ : Finset (BoxCell Ld 2)).filter (fun p => extendColdZero ℤ L m p ≠ 0)
      S.filter (fun p => reachInGraph boxPlaqAdj rootPlaqs S p)
    let m₀Of : (ColdIntCell L 2 → ℤ) → BCochain ℤ Ld 2 := fun m p =>
      if p ∈ C₀Of m then extendColdZero ℤ L m p else 0
    let mExtOf : (ColdIntCell L 2 → ℤ) → (ColdIntCell L 2 → ℤ) := fun m q =>
      if q.1 ∈ C₀Of m then 0 else m q
    have hSplitProps : ∀ m : numType,
        (Finset.univ.filter (fun p => m₀Of m.1 p ≠ 0)) ∈ BClust ∧
        (∀ e : ColdIntCell L 1,
          bdAdj (ZMod N) Ld 1 (intToZModCochain N (extendColdZero ℤ L (mExtOf m.1))) e.1 = 0) := fun ⟨m, hm⟩ => by
      let mFull : BCochain ℤ Ld 2 := extendColdZero ℤ L m
      let S := (Finset.univ : Finset (BoxCell Ld 2)).filter (fun p => mFull p ≠ 0)
      let C₀ := C₀Of m
      have hExtEq : extendColdZero ℤ L (mExtOf m) = fun p => if p ∈ C₀ then 0 else mFull p := by
        ext p; simp only [extendColdZero, mExtOf, mFull, C₀]
        by_cases hp : IsColdIntCell L p
        · simp [hp]
        · by_cases hC : p ∈ C₀Of m <;> simp [hp, hC]
      have hSupp0 : (Finset.univ : Finset (BoxCell Ld 2)).filter (fun p => m₀Of m p ≠ 0) = C₀ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, m₀Of, C₀]
        by_cases hp : p ∈ C₀Of m
        · rw [if_pos hp]; exact ⟨fun _ => hp, fun _ => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩
        · rw [if_neg hp]; simp [hp]
      have hSum : intToZModCochain N mFull =
          intToZModCochain N (m₀Of m) + intToZModCochain N (extendColdZero ℤ L (mExtOf m)) := by
        rw [hExtEq]; ext p; simp only [Pi.add_apply, intToZModCochain, m₀Of, C₀, mFull]; split_ifs <;> simp
      have hAdjSum : ∀ e : ColdIntCell L 1,
          bdAdj (ZMod N) Ld 1 (intToZModCochain N (m₀Of m)) e.1 +
          bdAdj (ZMod N) Ld 1 (intToZModCochain N (extendColdZero ℤ L (mExtOf m))) e.1 = -(Jc e) := fun e => by
        have h := congrFun (by rw [← map_add, ← hSum] :
          bdAdj (ZMod N) Ld 1 (intToZModCochain N (m₀Of m)) +
            bdAdj (ZMod N) Ld 1 (intToZModCochain N (extendColdZero ℤ L (mExtOf m))) =
          bdAdj (ZMod N) Ld 1 (intToZModCochain N mFull)) e.1
        exact h.trans (hm e)
      have hExtZero : ∀ e : ColdIntCell L 1,
          bdAdj (ZMod N) Ld 1 (intToZModCochain N (extendColdZero ℤ L (mExtOf m))) e.1 = 0 := fun e => by
        by_cases hTouch : ∃ p ∈ C₀, p ∈ edgeIncPlaqs e.1
        · obtain ⟨p₀, hp₀C, hp₀e⟩ := hTouch
          refine zn_bdAdj_zero_of_incPlaqs_zero Ld N _ e.1 fun p hpe => ?_
          rw [hExtEq]; simp only [intToZModCochain]; by_cases hpC : p ∈ C₀
          · rw [if_pos hpC, Int.cast_zero]
          · rw [if_neg hpC]; by_contra hmpZ
            have hmp : mFull p ≠ 0 := fun h0 => hmpZ (by simp [h0])
            have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
            have hAdj : boxPlaqAdj p₀ p := ⟨e.1, (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p₀ e.1).mpr hp₀e,
              (mem_boxPlaqEdges_iff_mem_edgeIncPlaqs p e.1).mpr hpe⟩
            rcases Finset.mem_filter.mp hp₀C with ⟨hp₀S, r, hrR, hrS, hrp₀⟩
            exact hpC (Finset.mem_filter.mpr ⟨hpS, r, hrR, hrS, hrp₀.tail ⟨hp₀S, hpS, hAdj⟩⟩)
        · push Not at hTouch
          have h0Zero : bdAdj (ZMod N) Ld 1 (intToZModCochain N (m₀Of m)) e.1 = 0 :=
            zn_bdAdj_zero_of_incPlaqs_zero Ld N _ e.1 fun p hpe => by
              simp only [intToZModCochain, m₀Of]
              rw [if_neg (fun hpC => hTouch p hpC hpe), Int.cast_zero]
          have hJe0 : Jc e = 0 := by
            by_contra hJe
            have hIntJe : boxInteriorRectLoopCurrent Ld x₀ R T e.1 ≠ 0 := fun h0 => hJe (by
              dsimp only [Jc, znRectLoopCurrent]; dsimp only [Ld] at h0; rw [h0]; simp)
            have hme : bdAdj (ZMod N) Ld 1 (intToZModCochain N mFull) e.1 ≠ 0 := by
              rw [hm e]; simp [hJe]
            have hEx : ∃ p ∈ edgeIncPlaqs e.1, intToZModCochain N mFull p ≠ 0 := by
              by_contra hAll; push Not at hAll
              exact hme (zn_bdAdj_zero_of_incPlaqs_zero Ld N _ e.1 hAll)
            obtain ⟨p, hpe, hmpZ⟩ := hEx
            have hmp : mFull p ≠ 0 := fun h0 => hmpZ (by simp [intToZModCochain, h0])
            have hpR : p ∈ rootPlaqs := Finset.mem_biUnion.mpr
              ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIntJe⟩, hpe⟩
            have hpS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmp⟩
            exact hTouch p (Finset.mem_filter.mpr ⟨hpS, p, hpR, hpS, .refl⟩) hpe
          have hA := hAdjSum e; rw [h0Zero, hJe0, neg_zero, zero_add] at hA; exact hA
      have hC0Reach : ∀ x ∈ C₀, reachInGraph boxPlaqAdj rootPlaqs C₀ x := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨_, r, hrR, hrS, hrPath⟩
        refine ⟨r, hrR, Finset.mem_filter.mpr ⟨hrS, r, hrR, hrS, .refl⟩, ?_⟩
        have hLift : ∀ {y}, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ boxPlaqAdj a b) r y →
            Relation.ReflTransGen (fun a b => a ∈ C₀ ∧ b ∈ C₀ ∧ boxPlaqAdj a b) r y := fun hP => by
          induction hP with
          | refl => exact .refl
          | @tail a b hra hab ih =>
            exact ih.tail ⟨Finset.mem_filter.mpr ⟨hab.1, r, hrR, hrS, hra⟩,
              Finset.mem_filter.mpr ⟨hab.2.1, r, hrR, hrS, hra.tail hab⟩, hab.2.2⟩
        exact hLift hrPath
      have hC0Frontier : C₀ ∈ frontierSets boxPlaqAdj rootPlaqs C₀.card := by
        simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hC0Reach
      have hArea : R * T ≤ C₀.card := by
        by_cases hTouchBdry : ∃ e : BoxCell Ld 1, ¬ IsColdIntCell L e ∧ ∃ p₁ ∈ C₀, p₁ ∈ edgeIncPlaqs e
        · obtain ⟨e, heNot, p₁, hp₁C, hp₁e⟩ := hTouchBdry
          unfold IsColdIntCell at heNot; push Not at heNot
          obtain ⟨α, _, hOut⟩ := heNot
          have hC := mem_edgeIncPlaqs_coord_bounds Ld hp₁e α
          have hP1Out : (p₁.1.2 α).val = 0 ∨ L α ≤ (p₁.1.2 α).val + 1 := by
            rcases lt_or_ge (e.1.2 α).val 1 with h0 | h1
            · left; omega
            · have := hOut h1; right; omega
          rcases hC0Reach p₁ hp₁C with ⟨r, hrR, hrC, hrPath⟩
          have hRDeep := hRootDeep r hrR α
          have hGap := card_ge_of_reflTransGen_coord_gap Ld C₀ hrC hrPath α
          omega
        · push Not at hTouchBdry
          have hAllEq : bdAdj (ZMod N) Ld 1 (intToZModCochain N (m₀Of m)) = -(znRectLoopCurrent Ld N x₀ q R T) := by
            ext e; by_cases he : IsColdIntCell L e
            · have hA := hAdjSum ⟨e, he⟩; rw [hExtZero ⟨e, he⟩, add_zero] at hA; exact hA
            · have h0L : bdAdj (ZMod N) Ld 1 (intToZModCochain N (m₀Of m)) e = 0 :=
                zn_bdAdj_zero_of_incPlaqs_zero Ld N _ e fun p hpe => by
                  simp only [intToZModCochain, m₀Of]
                  rw [if_neg (fun hpC => hTouchBdry e he p hpC hpe), Int.cast_zero]
              have h0R : znRectLoopCurrent Ld N x₀ q R T e = 0 := by
                unfold znRectLoopCurrent
                have hInt0 : boxInteriorRectLoopCurrent Ld x₀ R T e = 0 := by
                  by_contra hne; exact he (hSuppInt e hne)
                simp [hInt0]
              rw [h0L, Pi.neg_apply, h0R, neg_zero]
          have hA := zn_int_area_le_card_supp_of_bdAdj_eq Ld N x₀ R T hV hq hAllEq
          rwa [hSupp0] at hA
      have hC0Mem : C₀ ∈ BClust :=
        Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hArea, Finset.card_le_univ C₀⟩, hC0Frontier⟩
      refine ⟨?_, hExtZero⟩
      rw [hSupp0]; exact hC0Mem
    let split : numType → bdryType × denType := fun m =>
      (⟨m₀Of m.1, (hSplitProps m).1⟩, ⟨mExtOf m.1, (hSplitProps m).2⟩)
    have hSplitInj : Function.Injective split := by
      intro m₁ m₂ hEq
      apply Subtype.ext; funext q
      have h1 : m₀Of m₁.1 q.1 = m₀Of m₂.1 q.1 := congrFun (congrArg (fun x : bdryType × denType => x.1.1) hEq) q.1
      have h2 : mExtOf m₁.1 q = mExtOf m₂.1 q := congrFun (congrArg (fun x : bdryType × denType => x.2.1) hEq) q
      have hSum : ∀ m : ColdIntCell L 2 → ℤ, m₀Of m q.1 + mExtOf m q = m q := fun m => by
        simp only [m₀Of, mExtOf, extendColdZero, dif_pos q.2]; split_ifs <;> simp
      linarith [hSum m₁.1, hSum m₂.1]
    have hSplitW : ∀ m : numType, wC m.1 = w (split m).1.1 * wC (split m).2.1 := fun ⟨m, _⟩ => by
      change w (extendColdZero ℤ L m) = w (m₀Of m) * w (extendColdZero ℤ L (mExtOf m))
      dsimp only [w]; rw [← Real.exp_add]; congr 1
      have hExtEq : extendColdZero ℤ L (mExtOf m) = fun p => if p ∈ C₀Of m then 0 else extendColdZero ℤ L m p := by
        ext p; simp only [extendColdZero, mExtOf]
        by_cases hp : IsColdIntCell L p
        · simp [hp]
        · by_cases hC : p ∈ C₀Of m <;> simp [hp, hC]
      rw [hExtEq]
      have hDot : bDot ℤ (extendColdZero ℤ L m) (extendColdZero ℤ L m) =
          bDot ℤ (m₀Of m) (m₀Of m) +
          bDot ℤ (fun p => if p ∈ C₀Of m then 0 else extendColdZero ℤ L m p)
            (fun p => if p ∈ C₀Of m then 0 else extendColdZero ℤ L m p) := by
        unfold bDot; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by dsimp only [m₀Of]; split_ifs <;> ring
      rw [hDot, Int.cast_add]; ring
    simp_rw [hSplitW]
    exact le_of_tendsto ((hProdSum.comp_injective hSplitInj).hasSum) (Eventually.of_forall fun F => by
      dsimp only [Function.comp_apply]
      rw [← Finset.sum_image (f := fun p : bdryType × denType => w p.1.1 * wC p.2.1)
        (g := split) (fun _ _ _ _ h => hSplitInj h)]
      exact hProdSum.sum_le_tsum _ fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hRatioLe : (∑' m : numType, wC m.1) / (∑' m : denType, wC m.1) ≤ ∑' m₀ : bdryType, w m₀.1 := by
    rw [div_le_iff₀ hDenPos]; exact hNumLe
  exact hRatioLe.trans (zn_cluster_tail_bound_le_exp Ld hβ hβSmall R T hR hT rootPlaqs hCardRoot)

/-- **Infinite-Volume Cold-BC Small-`β` Area Law (`0 < β ≤ 1 / 210`, `(q : ZMod N) ≠ 0`):**
`0 < znColdBulkWilson N β v₀ q R T ≤ exp(-(1 / (4 * β)) * (R * T))`. -/
theorem znColdBulkWilson_area_law (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (hβSmall : β ≤ 1 / 210)
    (v₀ : SiteZ4U1) {q : ℤ} (hq : (q : ZMod N) ≠ 0) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    0 < znColdBulkWilson N β v₀ q R T ∧
    znColdBulkWilson N β v₀ q R T ≤ Real.exp (-(1 / (4 * β)) * ((R * T : ℕ) : ℝ)) := by
  have hFreePos := (znFreeBulkWilson_area_law N hβ hβSmall v₀ hq R T hR hT).1
  have hFreeLeCold := (znFreeBulkWilson_le_znColdBulkWilson N v₀ q R T hR hT hβ).1
  refine ⟨lt_of_lt_of_le hFreePos hFreeLeCold, ?_⟩
  refine le_of_tendsto (tendsto_znColdRectBulk_centeredBox N v₀ q R T hR hT hβ) ?_
  let M : ℕ := (v₀ 0).natAbs + (v₀ 1).natAbs + (v₀ 2).natAbs + (v₀ 3).natAbs + R + T + R * T + 4
  filter_upwards [Filter.eventually_ge_atTop M] with n hn
  have hIn : RectInColdBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := by
    refine ⟨hR, hT, fun μ => ?_⟩
    match μ with
    | 0 => simp only [centeredBoxLo, centeredBoxL, isoL, minBoxL, Matrix.cons_val_zero]; omega
    | 1 => simp only [centeredBoxLo, centeredBoxL, isoL, minBoxL, Matrix.cons_val_one, Matrix.cons_val_zero]; omega
    | 2 => simp only [centeredBoxLo, centeredBoxL, isoL, minBoxL, Matrix.cons_val]; omega
    | 3 => simp only [centeredBoxLo, centeredBoxL, isoL, minBoxL, Matrix.cons_val]; omega
  have hDeep : DeepColdRectValid (centeredBoxL n) (fun μ => (v₀ μ - centeredBoxLo n μ).toNat) R T := by
    refine ⟨hR, hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [centeredBoxLo, centeredBoxL, isoL]; omega)
  unfold znColdRectBulkExpect; rw [if_pos hIn]
  exact (znCold_interiorRect_area_law_deep (centeredBoxL n) N hβ hβSmall _ hq R T hDeep).2

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
