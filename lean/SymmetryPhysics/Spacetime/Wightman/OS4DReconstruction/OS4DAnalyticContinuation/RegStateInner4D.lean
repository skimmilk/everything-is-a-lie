/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.BumpConvLimits4D

/-!
# Regularized OS State Inner Products and Tube Conjugation Symmetry

Identifies `OSHilbert E` inner products of complex-time-shifted regularized state vectors
`regStateShift4D` with `bumpConvTube4D` across the full right polytube:

1. `regStateShift4D`: complex-time and spatial shift `osHolT E s (osSpaceU E a (regStateTube4D ...))`,
   with joint continuity, operator-norm bound, and `ℂ`-holomorphy in `(s, w)`.
2. `inner_regStateShift4D_eq_bumpConv`: exact holomorphic inner product identity for arbitrary
   bump widths `ε₁, ε₂ ∈ (0, 1]` and arbitrary `(s₁, w₁)`, `(s₂, w₂)` in the right polytube.
3. `inner_osVac_regStateShift4D_eq_bumpConv`: vacuum-state specialization.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical InnerProductSpace

noncomputable section

/-! ### Right-Polytube Identity Principle and Bump Reflection Symmetry -/

lemma eqOn_rightPolytube_of_posReal {n : ℕ} {F G : (Fin n → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (RightPolytube (Fin n)))
    (hG : DifferentiableOn ℂ G (RightPolytube (Fin n)))
    (hreal : ∀ τ : Fin n → ℝ, (∀ j, 0 < τ j) → F (fun j => (τ j : ℂ)) = G (fun j => (τ j : ℂ))) :
    Set.EqOn F G (RightPolytube (Fin n)) := by
  have hopen : IsOpen (RightPolytube (Fin n)) := by
    rw [show RightPolytube (Fin n) = ⋂ j : Fin n, {w | 0 < (w j).re} by ext; simp [RightPolytube]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
  have hconv : Convex ℝ (RightPolytube (Fin n)) := fun w₁ hw₁ w₂ hw₂ a b ha hb hab j => by
    change 0 < ((a • w₁ + b • w₂) j).re
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 := hw₁ j; have h2 := hw₂ j
    by_cases ha0 : a = 0
    · subst ha0; simp at hab; subst hab; simpa using h2
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  refine multivar_eqOn_of_realBox hopen hconv hF hG (x₀ := fun _ => (1 : ℝ)) (δ := 1 / 2) (by norm_num)
    (fun z hz j => ?_) (fun σ hσ => hreal σ fun j => ?_)
  · have hre : |(z j - 1).re| ≤ ‖z j - 1‖ := Complex.abs_re_le_norm _
    have h1 : |(z j).re - 1| < 1 / 2 := by simpa using hre.trans_lt (hz j)
    linarith [(abs_lt.mp h1).1]
  · linarith [(abs_lt.mp (hσ j)).1]

/-! ### Shifted Bump Evaluation via `osWightmanDist_euclid_match_all` -/

lemma schwinger_shiftedBumps_eq_bumpConv (E : OS1975SchwingerSystem4D) {m : ℕ}
    (ε_vec : Fin (m + 1) → ℝ) (hε_vec : ∀ k, 0 < ε_vec k)
    (c : Fin (m + 1) → Momentum) (τ : Fin m → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin m → Fin 3 → ℝ)
    (ht : ∀ j : Fin m, c j.succ 0 - c j.castSucc 0 = (ε_vec j.castSucc + ε_vec j.succ) / 2 + τ j)
    (hs : ∀ (j : Fin m) (a : Fin 3), c j.succ a.succ - c j.castSucc a.succ = y j a)
    (hmem : prodSchwartz (fun k => euclidTransTestFn (c k) (gevreyBump4D (ε_vec k) (hε_vec k))) ∈
      ZeroAtCoincidences (m + 1)) :
    E.S (m + 1) ⟨prodSchwartz (fun k => euclidTransTestFn (c k) (gevreyBump4D (ε_vec k) (hε_vec k))), hmem⟩ =
      bumpConvTube4D E m ε_vec hε_vec (fun j => (τ j : ℂ)) y := by
  have hsep : IsTimeSeparated (fun k : Fin (m + 1) => euclidTransTestFn (c k) (gevreyBump4D (ε_vec k) (hε_vec k))) := by
    by_cases hm : m = 0
    · subst hm; exact ⟨1, zero_lt_one, fun k => Fin.elim0 k⟩
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
      let δ : ℝ := Finset.univ.inf' hne τ
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ => hτ j
      refine ⟨δ, hδ, fun j x₁ x₂ hx₁ hx₂ => ?_⟩
      have hlt1 : ‖x₁ - c j.castSucc‖ < ε_vec j.castSucc / 2 := by
        by_contra hge; push Not at hge
        exact hx₁ (by rw [euclidTransTestFn_apply]; exact gevreyBump4D_eq_zero_of_norm_ge (hε_vec j.castSucc) hge)
      have hlt2 : ‖x₂ - c j.succ‖ < ε_vec j.succ / 2 := by
        by_contra hge; push Not at hge
        exact hx₂ (by rw [euclidTransTestFn_apply]; exact gevreyBump4D_eq_zero_of_norm_ge (hε_vec j.succ) hge)
      have ha1 : |x₁ 0 - c j.castSucc 0| < ε_vec j.castSucc / 2 :=
        (show |x₁ 0 - c j.castSucc 0| ≤ ‖x₁ - c j.castSucc‖ by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - c j.castSucc) 0).trans_lt hlt1
      have ha2 : |x₂ 0 - c j.succ 0| < ε_vec j.succ / 2 :=
        (show |x₂ 0 - c j.succ 0| ≤ ‖x₂ - c j.succ‖ by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₂ - c j.succ) 0).trans_lt hlt2
      have hδ_le : δ ≤ τ j := Finset.inf'_le τ (Finset.mem_univ j)
      linarith [(abs_lt.mp ha1).2, (abs_lt.mp ha2).1, ht j]
  rw [osWightmanDist_euclid_match_all E m _ hsep, osWightmanDist_diffLift]
  let eSh : (Fin (m + 1) → Momentum) ≃ᵐ (Fin (m + 1) → Momentum) := MeasurableEquiv.addRight c
  have hmp : MeasurePreserving eSh volume volume := measurePreserving_add_right volume c
  rw [← hmp.integral_comp']
  unfold bumpConvTube4D
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only [eSh, MeasurableEquiv.coe_addRight]
  have hprod : (∏ k : Fin (m + 1), euclidTransTestFn (c k) (gevreyBump4D (ε_vec k) (hε_vec k)) ((u + c) k)) =
      ∏ k : Fin (m + 1), gevreyBump4D (ε_vec k) (hε_vec k) (u k) :=
    Finset.prod_congr rfl fun k _ => by rw [euclidTransTestFn_apply]; simp
  rw [hprod]
  refine congrArg (_ * tubeLaplace m (osWightmanDiff4D E m) ·) ?_
  ext j μ
  refine Fin.cases ?_ (fun a => ?_) μ
  · change I * ((((u + c) j.succ 0 - (u + c) j.castSucc 0 : ℝ) : ℂ)) =
      I * ((τ j : ℂ) + (((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
    have h0 : (u + c) j.succ 0 - (u + c) j.castSucc 0 =
        τ j + ((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0)) := by
      change (u j.succ 0 + c j.succ 0) - (u j.castSucc 0 + c j.castSucc 0) = _
      linarith [ht j]
    rw [h0]; push_cast; ring
  · have hlhs : euclidWickDiff m (u + c) j a.succ = (((u + c) j.succ a.succ - (u + c) j.castSucc a.succ : ℝ) : ℂ) := by
      fin_cases a <;> rfl
    have hrhs : wickOfRightPolytube m
        (fun j => (τ j : ℂ) + (((ε_vec j.castSucc + ε_vec j.succ) / 2 + (u j.succ 0 - u j.castSucc 0) : ℝ) : ℂ))
        (fun j a => y j a + (u j.succ a.succ - u j.castSucc a.succ)) j a.succ =
        ((y j a + (u j.succ a.succ - u j.castSucc a.succ) : ℝ) : ℂ) := by
      fin_cases a <;> rfl
    rw [hlhs, hrhs]; congr 1
    change (u j.succ a.succ + c j.succ a.succ) - (u j.castSucc a.succ + c j.castSucc a.succ) = _
    linarith [hs j a]

/-! ### Complex-Time and Spatial Shift of `regStateTube4D` -/

/-- Shifted regularized state vector `osHolT E s (osSpaceU1975 E a (regStateTube4D E d ε hε w y))`. -/
def regStateShift4D (E : OS1975SchwingerSystem4D) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (s : ℂ) (a : Fin 3 → ℝ) (w : Fin d → ℂ) (y : Fin d → Fin 3 → ℝ) : OSHilbert1975 E :=
  osHolT E s (osSpaceU1975 E a (regStateTube4D E d ε hε w y))

lemma norm_regStateShift4D_le (E : OS1975SchwingerSystem4D) (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {s : ℂ} (hs : 0 < s.re) (a : Fin 3 → ℝ) (w : Fin d → ℂ) (y : Fin d → Fin 3 → ℝ) :
    ‖regStateShift4D E d ε hε s a w y‖ ≤ ‖regStateTube4D E d ε hε w y‖ := by
  unfold regStateShift4D
  calc ‖osHolT E s (osSpaceU1975 E a (regStateTube4D E d ε hε w y))‖
      ≤ ‖osHolT E s‖ * ‖osSpaceU1975 E a (regStateTube4D E d ε hε w y)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖regStateTube4D E d ε hε w y‖ := by
        rw [(osSpaceU1975 E a).norm_map]
        exact mul_le_mul_of_nonneg_right (osHolT_norm_le E hs) (norm_nonneg _)
    _ = ‖regStateTube4D E d ε hε w y‖ := one_mul _

lemma continuous_osSpaceU_apply (E : OS1975SchwingerSystem4D) :
    Continuous (fun p : (Fin 3 → ℝ) × OSHilbert1975 E => osSpaceU1975 E p.1 p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨a₀, v₀⟩ r hr
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (osSpaceU1975_continuous E v₀) a₀ (r / 2) (half_pos hr)
  refine ⟨min δ (r / 2), lt_min hδ_pos (half_pos hr), ?_⟩
  rintro ⟨a, v⟩ hdist
  have ha : dist a a₀ < δ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hv : dist v v₀ < r / 2 := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  calc dist (osSpaceU1975 E a v) (osSpaceU1975 E a₀ v₀)
      ≤ dist (osSpaceU1975 E a v) (osSpaceU1975 E a v₀) + dist (osSpaceU1975 E a v₀) (osSpaceU1975 E a₀ v₀) := dist_triangle _ _ _
    _ = dist v v₀ + dist (osSpaceU1975 E a v₀) (osSpaceU1975 E a₀ v₀) := by rw [(osSpaceU1975 E a).dist_map]
    _ < r / 2 + r / 2 := add_lt_add hv (hδ a ha)
    _ = r := add_halves r

lemma regStateShift4D_continuousOn_joint (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ContinuousOn (fun p : ((ℂ × (Fin 3 → ℝ)) × ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ))) =>
        regStateShift4D E d ε hε p.1.1 p.1.2 p.2.1 p.2.2)
      (({s : ℂ | 0 < s.re} ×ˢ Set.univ) ×ˢ (RightPolytube (Fin d) ×ˢ Set.univ)) := by
  unfold regStateShift4D
  let S : Set ((ℂ × (Fin 3 → ℝ)) × ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ))) :=
    ({s : ℂ | 0 < s.re} ×ˢ Set.univ) ×ˢ (RightPolytube (Fin d) ×ˢ Set.univ)
  have h1 : ContinuousOn (fun p : ((ℂ × (Fin 3 → ℝ)) × ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ))) =>
      osHolT E p.1.1) S :=
    ((osHolT_differentiableOn E).continuousOn.comp (continuous_fst.comp continuous_fst).continuousOn
      fun p hp => hp.1.1).congr fun _ _ => rfl
  have hst : ContinuousOn (fun p : ((ℂ × (Fin 3 → ℝ)) × ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ))) =>
      regStateTube4D E d ε hε p.2.1 p.2.2) S :=
    ((regStateTube4D_continuousOn_joint E d hε hε1).comp
      (continuous_snd : Continuous fun p : ((ℂ × (Fin 3 → ℝ)) × ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ))) => p.2).continuousOn
      (s := S) (fun p hp => hp.2)).congr fun _ _ => rfl
  have h2 : ContinuousOn (fun p : ((ℂ × (Fin 3 → ℝ)) × ((Fin d → ℂ) × (Fin d → Fin 3 → ℝ))) =>
      osSpaceU1975 E p.1.2 (regStateTube4D E d ε hε p.2.1 p.2.2)) S :=
    ((continuous_osSpaceU_apply E).comp_continuousOn ((continuous_snd.comp continuous_fst).continuousOn.prodMk hst)).congr
      fun _ _ => rfl
  exact ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := OSHilbert1975 E) (F := OSHilbert1975 E)).continuous.comp_continuousOn
    (h1.prodMk h2)).congr fun _ _ => rfl

lemma regStateShift4D_differentiableOn (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (a : Fin 3 → ℝ) (y : Fin d → Fin 3 → ℝ) :
    DifferentiableOn ℂ (fun z : Fin (d + 1) → ℂ =>
        regStateShift4D E d ε hε (z 0) a (fun j => z j.succ) y)
      (RightPolytube (Fin (d + 1))) := by
  have h1 : DifferentiableOn ℂ (fun z : Fin (d + 1) → ℂ => osHolT E (z 0)) (RightPolytube (Fin (d + 1))) :=
    (osHolT_differentiableOn E).comp (differentiable_apply 0).differentiableOn fun z hz => hz 0
  have h2 : DifferentiableOn ℂ (fun z : Fin (d + 1) → ℂ =>
      osSpaceU1975 E a (regStateTube4D E d ε hε (fun j => z j.succ) y)) (RightPolytube (Fin (d + 1))) := by
    have hproj : Differentiable ℂ (fun z : Fin (d + 1) → ℂ => fun j : Fin d => z j.succ) :=
      differentiable_pi.mpr fun j => differentiable_apply j.succ
    exact (osSpaceU1975 E a).toContinuousLinearMap.differentiable.comp_differentiableOn
      ((regStateTube4D_differentiableOn E d hε hε1 y).comp hproj.differentiableOn fun z hz j => hz j.succ)
  exact h1.clm_apply h2

/-! ### Real-Parameter Expansion of `regStateShift4D` -/

def regShiftCenter (d : ℕ) (ε σ : ℝ) (a : Fin 3 → ℝ)
    (τ : Fin d → ℝ) (y : Fin d → Fin 3 → ℝ) (k : Fin (d + 1)) : Momentum :=
  Fin.cons (ε / 2 + σ + (k.1 : ℝ) * ε + ∑ j : Fin d, if j.1 < k.1 then τ j else 0)
    (fun b : Fin 3 => a b + ∑ j : Fin d, if j.1 < k.1 then y j b else 0)

lemma regStateShift4D_ofReal_word (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (a : Fin 3 → ℝ)
    (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → Fin 3 → ℝ) :
    ∃ (w : OrderedOSWord) (hlen : w.1.length = d + 1),
      regStateShift4D E d ε hε (σ : ℂ) a (fun j => (τ j : ℂ)) y = osEmbed1975 E (Finsupp.single w 1) ∧
      ∀ k : Fin (d + 1), (w.1[k.1]'(hlen.symm ▸ k.2)).1 =
        euclidTransTestFn (regShiftCenter d ε σ a τ y k) (gevreyBump4D ε hε) := by
  unfold regStateShift4D
  obtain ⟨w₀, hw₀_eq, hw₀_val⟩ := regStatePoly4D_zero_eq_single ε hε d τ hτ y
  rw [regStateTube4D_ofReal E d hε hε1 τ hτ y, regStateVec4D, hw₀_eq,
    osSpaceU1975_embed, osHolT_ofReal E hσ, osTimeT1975_embed, osSpaceAlgAct1975_single, osTimeAlgAct1975_single]
  refine ⟨orderedShiftTime σ hσ.le (orderedShiftSpace a w₀),
    by simp [orderedShiftTime, orderedShiftSpace, hw₀_val], rfl, fun k => ?_⟩
  simp only [orderedShiftTime, orderedShiftSpace, hw₀_val, List.getElem_map, List.getElem_ofFn,
    posShiftTime, posShiftSpace, gevreyPosBump4D]
  ext x; simp only [euclidTransTestFn_apply]
  refine congrArg (⇑(gevreyBump4D ε hε)) (funext fun μ => ?_)
  refine Fin.cases ?_ (fun b => ?_) μ
  · simp only [regShiftCenter, Fin.cons_zero, Pi.sub_apply, euclidTimeVec, euclidSpaceVec,
      Matrix.cons_val_zero]; ring
  · have hsum_b : (∑ j : Fin d, if j.1 < k.1 then y j else 0) b =
        ∑ j : Fin d, if j.1 < k.1 then y j b else 0 := by
      rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have he_t (r : ℝ) : euclidTimeVec r b.succ = 0 := by fin_cases b <;> rfl
    have he_s (v : Fin 3 → ℝ) : euclidSpaceVec v b.succ = v b := by fin_cases b <;> rfl
    simp only [Pi.sub_apply, he_t, he_s, regShiftCenter, Fin.cons_succ, hsum_b]; ring

lemma regShiftCenter_diff_time (d : ℕ) (ε σ : ℝ) (a : Fin 3 → ℝ)
    (τ : Fin d → ℝ) (y : Fin d → Fin 3 → ℝ) (j : Fin d) :
    regShiftCenter d ε σ a τ y j.succ 0 - regShiftCenter d ε σ a τ y j.castSucc 0 = ε + τ j := by
  simp only [regShiftCenter, Fin.cons_zero, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  have hsum : (∑ i : Fin d, if i.1 < j.1 + 1 then τ i else 0) -
      (∑ i : Fin d, if i.1 < j.1 then τ i else 0) = τ j := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      have h1 : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      by_cases hlt : i.1 < j.1
      · have hlt1 : i.1 < j.1 + 1 := by omega
        simp [hlt, hlt1]
      · have hge1 : ¬ i.1 < j.1 + 1 := by omega
        simp [hlt, hge1]
    · intro h; exact absurd (Finset.mem_univ j) h
  linarith

lemma regShiftCenter_diff_space (d : ℕ) (ε σ : ℝ) (a : Fin 3 → ℝ)
    (τ : Fin d → ℝ) (y : Fin d → Fin 3 → ℝ) (j : Fin d) (b : Fin 3) :
    regShiftCenter d ε σ a τ y j.succ b.succ - regShiftCenter d ε σ a τ y j.castSucc b.succ = y j b := by
  simp only [regShiftCenter, Fin.cons_succ, Fin.val_succ, Fin.val_castSucc]
  have hsum : (∑ i : Fin d, if i.1 < j.1 + 1 then y i b else 0) -
      (∑ i : Fin d, if i.1 < j.1 then y i b else 0) = y j b := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      have h1 : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      by_cases hlt : i.1 < j.1
      · have hlt1 : i.1 < j.1 + 1 := by omega
        simp [hlt, hlt1]
      · have hge1 : ¬ i.1 < j.1 + 1 := by omega
        simp [hlt, hge1]
    · intro h; exact absurd (Finset.mem_univ j) h
  linarith

/-! ### Seam Joining Helpers and Global Holomorphic Inner Product Identity -/

/-- Bump widths for an inner product between a `(d₁ + 1)`-point state and a `(d₂ + 1)`-point state. -/
def seamEps (d₁ d₂ : ℕ) (ε₁ ε₂ : ℝ) : Fin (d₁ + d₂ + 2) → ℝ :=
  fun k => if k.1 ≤ d₁ then ε₁ else ε₂

lemma seamEps_pos {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (k : Fin (d₁ + d₂ + 2)) :
    0 < seamEps d₁ d₂ ε₁ ε₂ k := by
  unfold seamEps; split_ifs <;> assumption

/-- Complex time differences formed across the reflection seam between two OS states. -/
def seamJoinTime (d₁ d₂ : ℕ) (s : ℂ) (w₁ : Fin d₁ → ℂ) (w₂ : Fin d₂ → ℂ) :
    Fin (d₁ + d₂ + 1) → ℂ :=
  fun j =>
    if h1 : j.1 < d₁ then w₁ ⟨d₁ - 1 - j.1, by omega⟩
    else if h2 : j.1 = d₁ then s
    else w₂ ⟨j.1 - d₁ - 1, by omega⟩

/-- Spatial differences formed across the reflection seam between two OS states. -/
def seamJoinSpace (d₁ d₂ : ℕ) (b : Fin 3 → ℝ) (y₁ : Fin d₁ → Fin 3 → ℝ) (y₂ : Fin d₂ → Fin 3 → ℝ) :
    Fin (d₁ + d₂ + 1) → Fin 3 → ℝ :=
  fun j =>
    if h1 : j.1 < d₁ then -y₁ ⟨d₁ - 1 - j.1, by omega⟩
    else if h2 : j.1 = d₁ then b
    else y₂ ⟨j.1 - d₁ - 1, by omega⟩

lemma seamJoinTime_mem_rightPolytube {d₁ d₂ : ℕ} {s : ℂ} (hs : 0 < s.re)
    {w₁ : Fin d₁ → ℂ} (hw₁ : w₁ ∈ RightPolytube (Fin d₁))
    {w₂ : Fin d₂ → ℂ} (hw₂ : w₂ ∈ RightPolytube (Fin d₂)) :
    seamJoinTime d₁ d₂ s w₁ w₂ ∈ RightPolytube (Fin (d₁ + d₂ + 1)) := fun j => by
  unfold seamJoinTime; split_ifs
  · exact hw₁ _
  · exact hs
  · exact hw₂ _

private lemma inner_regStateShift4D_ofReal (E : OS1975SchwingerSystem4D) {d₁ d₂ : ℕ}
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (a₁ a₂ : Fin 3 → ℝ)
    (τ₁ : Fin d₁ → ℝ) (hτ₁ : ∀ j, 0 < τ₁ j) (τ₂ : Fin d₂ → ℝ) (hτ₂ : ∀ j, 0 < τ₂ j)
    (y₁ : Fin d₁ → Fin 3 → ℝ) (y₂ : Fin d₂ → Fin 3 → ℝ) :
    ⟪regStateShift4D E d₁ ε₁ hε₁ (σ₁ : ℂ) a₁ (fun j => (τ₁ j : ℂ)) y₁,
      regStateShift4D E d₂ ε₂ hε₂ (σ₂ : ℂ) a₂ (fun j => (τ₂ j : ℂ)) y₂⟫_ℂ =
      bumpConvTube4D E (d₁ + d₂ + 1) (seamEps d₁ d₂ ε₁ ε₂) (seamEps_pos hε₁ hε₂)
        (seamJoinTime d₁ d₂ ((σ₁ + σ₂ : ℝ) : ℂ) (fun j => (τ₁ j : ℂ)) (fun j => (τ₂ j : ℂ)))
        (seamJoinSpace d₁ d₂ (a₂ - a₁) y₁ y₂) := by
  obtain ⟨w₁, hlen₁, heq₁, hget₁⟩ := regStateShift4D_ofReal_word E d₁ hε₁ hε₁1 hσ₁ a₁ τ₁ hτ₁ y₁
  obtain ⟨w₂, hlen₂, heq₂, hget₂⟩ := regStateShift4D_ofReal_word E d₂ hε₂ hε₂1 hσ₂ a₂ τ₂ hτ₂ y₂
  rw [heq₁, heq₂, osEmbed1975_inner, osInner1975_single_single, star_one, one_mul, one_mul]
  let c (k : Fin (d₁ + d₂ + 2)) : Momentum :=
    if hk : k.1 ≤ d₁ then timeReflect4D (regShiftCenter d₁ ε₁ σ₁ a₁ τ₁ y₁ ⟨d₁ - k.1, by omega⟩)
    else regShiftCenter d₂ ε₂ σ₂ a₂ τ₂ y₂ ⟨k.1 - d₁ - 1, by omega⟩
  have htot : (osWordReflect w₁.1 ++ w₂.1.map Subtype.val).length = d₁ + d₂ + 2 := by
    simp [osWordReflect, hlen₁, hlen₂]; omega
  have hpt : ∀ k : Fin (osWordReflect w₁.1 ++ w₂.1.map Subtype.val).length,
      (osWordReflect w₁.1 ++ w₂.1.map Subtype.val)[k.1]'k.2 =
        euclidTransTestFn (c (k.cast htot)) (gevreyBump4D (seamEps d₁ d₂ ε₁ ε₂ (k.cast htot))
          (seamEps_pos hε₁ hε₂ (k.cast htot))) := fun k => by
    have hk_bd : k.1 < d₁ + d₂ + 2 := htot ▸ k.2
    by_cases hk : k.1 ≤ d₁
    · have hlt : k.1 < (osWordReflect w₁.1).length := by simp [osWordReflect, hlen₁]; omega
      rw [List.getElem_append_left hlt]
      have hrl : (osWordReflect w₁.1)[k.1]'hlt = thetaTestFn (w₁.1[d₁ - k.1]'(by omega)).1 := by
        simp only [osWordReflect, List.getElem_map, List.getElem_reverse]
        have hidx : w₁.1.length - 1 - k.1 = d₁ - k.1 := by omega
        exact congrArg (fun p : Fin w₁.1.length => thetaTestFn (w₁.1[p.1]'p.2).1)
          (show (⟨w₁.1.length - 1 - k.1, by omega⟩ : Fin w₁.1.length) = ⟨d₁ - k.1, by omega⟩ from Fin.ext hidx)
      have hfn := hget₁ ⟨d₁ - k.1, by omega⟩
      rw [hrl, hfn, thetaTestFn_euclidTrans, thetaTestFn_gevreyBump4D]
      have hce : c (Fin.cast htot k) = timeReflect4D (regShiftCenter d₁ ε₁ σ₁ a₁ τ₁ y₁ ⟨d₁ - k.1, by omega⟩) := by
        dsimp only [c]; rw [dif_pos (by simpa using hk)]; rfl
      have hse : seamEps d₁ d₂ ε₁ ε₂ (Fin.cast htot k) = ε₁ := if_pos (by simpa using hk)
      rw [hce]; congr 1
      ext x; simp [gevreyBump4D_apply, hse]
    · have hge : (osWordReflect w₁.1).length ≤ k.1 := by simp [osWordReflect, hlen₁]; omega
      rw [List.getElem_append_right hge]
      simp only [List.getElem_map]
      have hfn := hget₂ ⟨k.1 - d₁ - 1, by omega⟩
      have hget_eq : w₂.1[k.1 - (osWordReflect w₁.1).length]'(by simp [osWordReflect, hlen₁, hlen₂]; omega) =
          w₂.1[k.1 - d₁ - 1]'(by omega) := by congr 1; simp [osWordReflect, hlen₁]; omega
      rw [hget_eq, hfn]
      have hce : c (Fin.cast htot k) = regShiftCenter d₂ ε₂ σ₂ a₂ τ₂ y₂ ⟨k.1 - d₁ - 1, by omega⟩ := by
        dsimp only [c]; rw [dif_neg (by simpa using hk)]; rfl
      have hse : seamEps d₁ d₂ ε₁ ε₂ (Fin.cast htot k) = ε₂ := if_neg (by simpa using hk)
      rw [hce]; congr 1
      ext x; simp [gevreyBump4D_apply, hse]
  have hmem : prodSchwartz (fun k =>
      euclidTransTestFn (c k) (gevreyBump4D (seamEps d₁ d₂ ε₁ ε₂ k) (seamEps_pos hε₁ hε₂ k))) ∈
      ZeroAtCoincidences (d₁ + d₂ + 2) :=
    prodSchwartz_mem_zeroAtCoincidences_of_len_eq htot
      (orderedReflectAppend_mem_zeroAtCoincidences w₁ w₂) hpt
  have heval : evalOrderedPair E.S w₁ w₂ =
      E.S (d₁ + d₂ + 2) ⟨prodSchwartz (fun k =>
        euclidTransTestFn (c k) (gevreyBump4D (seamEps d₁ d₂ ε₁ ε₂ k) (seamEps_pos hε₁ hε₂ k))), hmem⟩ :=
    evalS0List_eq_of_len_eq E.S htot _ _ _ hmem hpt
  rw [heval]
  let τJ (j : Fin (d₁ + d₂ + 1)) : ℝ :=
    if h1 : j.1 < d₁ then τ₁ ⟨d₁ - 1 - j.1, by omega⟩
    else if h2 : j.1 = d₁ then σ₁ + σ₂
    else τ₂ ⟨j.1 - d₁ - 1, by omega⟩
  have hτJ_pos (j : Fin (d₁ + d₂ + 1)) : 0 < τJ j := by
    dsimp only [τJ]; split_ifs
    · exact hτ₁ _
    · linarith
    · exact hτ₂ _
  have hτJ_eq : (fun j : Fin (d₁ + d₂ + 1) => (τJ j : ℂ)) =
      seamJoinTime d₁ d₂ ((σ₁ + σ₂ : ℝ) : ℂ) (fun j => (τ₁ j : ℂ)) (fun j => (τ₂ j : ℂ)) :=
    funext fun j => by dsimp only [τJ, seamJoinTime]; split_ifs <;> rfl
  rw [← hτJ_eq]
  refine schwinger_shiftedBumps_eq_bumpConv E (seamEps d₁ d₂ ε₁ ε₂) (seamEps_pos hε₁ hε₂) c τJ hτJ_pos
    (seamJoinSpace d₁ d₂ (a₂ - a₁) y₁ y₂) (fun j => ?_) (fun j b => ?_) hmem
  · dsimp only [c, seamEps, τJ]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : j.1 < d₁
    · have hle1 : j.1 + 1 ≤ d₁ := by omega
      have hle0 : j.1 ≤ d₁ := by omega
      rw [dif_pos hle1, dif_pos hle0, if_pos hle0, if_pos hle1, dif_pos h1]
      simp only [timeReflect4D, Matrix.cons_val_zero]
      have hd := regShiftCenter_diff_time d₁ ε₁ σ₁ a₁ τ₁ y₁ ⟨d₁ - 1 - j.1, by omega⟩
      have hs1 : (⟨d₁ - 1 - j.1, by omega⟩ : Fin d₁).succ = ⟨d₁ - j.1, by omega⟩ := Fin.ext (by simp; omega)
      have hs0 : (⟨d₁ - 1 - j.1, by omega⟩ : Fin d₁).castSucc = ⟨d₁ - (j.1 + 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [hs1, hs0] at hd; linarith
    · by_cases h2 : j.1 = d₁
      · have hle0 : j.1 ≤ d₁ := by omega
        have hgt1 : ¬ j.1 + 1 ≤ d₁ := by omega
        rw [dif_neg hgt1, dif_pos hle0, if_pos hle0, if_neg hgt1, dif_neg h1, dif_pos h2]
        simp only [timeReflect4D, Matrix.cons_val_zero, regShiftCenter, Fin.cons_zero]
        have hz1 : d₁ - j.1 = 0 := by omega
        have hz2 : j.1 + 1 - d₁ - 1 = 0 := by omega
        simp [hz1, hz2]; ring
      · have hgt0 : ¬ j.1 ≤ d₁ := by omega
        have hgt1 : ¬ j.1 + 1 ≤ d₁ := by omega
        rw [dif_neg hgt1, dif_neg hgt0, if_neg hgt0, if_neg hgt1, dif_neg h1, dif_neg h2]
        have hd := regShiftCenter_diff_time d₂ ε₂ σ₂ a₂ τ₂ y₂ ⟨j.1 - d₁ - 1, by omega⟩
        have hs1 : (⟨j.1 - d₁ - 1, by omega⟩ : Fin d₂).succ = ⟨j.1 + 1 - d₁ - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hs0 : (⟨j.1 - d₁ - 1, by omega⟩ : Fin d₂).castSucc = ⟨j.1 - d₁ - 1, by omega⟩ := Fin.ext rfl
        rw [hs1, hs0] at hd; linarith
  · dsimp only [c, seamJoinSpace]
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : j.1 < d₁
    · have hle1 : j.1 + 1 ≤ d₁ := by omega
      have hle0 : j.1 ≤ d₁ := by omega
      rw [dif_pos hle1, dif_pos hle0, dif_pos h1]
      have htr (v : Momentum) : timeReflect4D v b.succ = v b.succ := by fin_cases b <;> rfl
      rw [htr, htr]
      have hd := regShiftCenter_diff_space d₁ ε₁ σ₁ a₁ τ₁ y₁ ⟨d₁ - 1 - j.1, by omega⟩ b
      have hs1 : (⟨d₁ - 1 - j.1, by omega⟩ : Fin d₁).succ = ⟨d₁ - j.1, by omega⟩ := Fin.ext (by simp; omega)
      have hs0 : (⟨d₁ - 1 - j.1, by omega⟩ : Fin d₁).castSucc = ⟨d₁ - (j.1 + 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [hs1, hs0] at hd; change _ = -y₁ _ b; linarith
    · by_cases h2 : j.1 = d₁
      · have hle0 : j.1 ≤ d₁ := by omega
        have hgt1 : ¬ j.1 + 1 ≤ d₁ := by omega
        rw [dif_neg hgt1, dif_pos hle0, dif_neg h1, dif_pos h2]
        have htr (v : Momentum) : timeReflect4D v b.succ = v b.succ := by fin_cases b <;> rfl
        rw [htr]
        simp only [regShiftCenter, Fin.cons_succ]
        have hz1 : d₁ - j.1 = 0 := by omega
        have hz2 : j.1 + 1 - d₁ - 1 = 0 := by omega
        simp [hz1, hz2]
      · have hgt0 : ¬ j.1 ≤ d₁ := by omega
        have hgt1 : ¬ j.1 + 1 ≤ d₁ := by omega
        rw [dif_neg hgt1, dif_neg hgt0, dif_neg h1, dif_neg h2]
        have hd := regShiftCenter_diff_space d₂ ε₂ σ₂ a₂ τ₂ y₂ ⟨j.1 - d₁ - 1, by omega⟩ b
        have hs1 : (⟨j.1 - d₁ - 1, by omega⟩ : Fin d₂).succ = ⟨j.1 + 1 - d₁ - 1, by omega⟩ := Fin.ext (by simp; omega)
        have hs0 : (⟨j.1 - d₁ - 1, by omega⟩ : Fin d₂).castSucc = ⟨j.1 - d₁ - 1, by omega⟩ := Fin.ext rfl
        rw [hs1, hs0] at hd; exact hd

/-- **Global Holomorphic Inner Product Identity (`inner_regStateShift4D_eq_bumpConv`):**
For ALL bump widths `ε₁, ε₂ ∈ (0, 1]` and ALL complex time variables in the right polytube,
`⟪regStateShift4D E d₁ ε₁ hε₁ s₁ a₁ w₁ y₁, regStateShift4D E d₂ ε₂ hε₂ s₂ a₂ w₂ y₂⟫_ℂ` equals
`bumpConvTube4D` across the reflection seam. -/
theorem inner_regStateShift4D_eq_bumpConv (E : OS1975SchwingerSystem4D) {d₁ d₂ : ℕ}
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1)
    {s₁ s₂ : ℂ} (hs₁ : 0 < s₁.re) (hs₂ : 0 < s₂.re)
    (a₁ a₂ : Fin 3 → ℝ)
    {w₁ : Fin d₁ → ℂ} (hw₁ : w₁ ∈ RightPolytube (Fin d₁))
    {w₂ : Fin d₂ → ℂ} (hw₂ : w₂ ∈ RightPolytube (Fin d₂))
    (y₁ : Fin d₁ → Fin 3 → ℝ) (y₂ : Fin d₂ → Fin 3 → ℝ) :
    ⟪regStateShift4D E d₁ ε₁ hε₁ s₁ a₁ w₁ y₁, regStateShift4D E d₂ ε₂ hε₂ s₂ a₂ w₂ y₂⟫_ℂ =
      bumpConvTube4D E (d₁ + d₂ + 1) (seamEps d₁ d₂ ε₁ ε₂) (seamEps_pos hε₁ hε₂)
        (seamJoinTime d₁ d₂ (star s₁ + s₂) (fun j => star (w₁ j)) w₂)
        (seamJoinSpace d₁ d₂ (a₂ - a₁) y₁ y₂) := by
  have hRP_open (n : ℕ) : IsOpen (RightPolytube (Fin n)) := by
    rw [show RightPolytube (Fin n) = ⋂ j : Fin n, {w | 0 < (w j).re} by ext; simp [RightPolytube]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))
  -- Step 1: hold `(s₂, w₂)` at positive real `(σ₂, τ₂)`, continue `(s₁, w₁)` via `differentiableOn_inner_comp_star`.
  have hstep1 (σ₂ : ℝ) (hσ₂ : 0 < σ₂) (τ₂ : Fin d₂ → ℝ) (hτ₂ : ∀ j, 0 < τ₂ j) :
      ⟪regStateShift4D E d₁ ε₁ hε₁ s₁ a₁ w₁ y₁,
        regStateShift4D E d₂ ε₂ hε₂ (σ₂ : ℂ) a₂ (fun j => (τ₂ j : ℂ)) y₂⟫_ℂ =
        bumpConvTube4D E (d₁ + d₂ + 1) (seamEps d₁ d₂ ε₁ ε₂) (seamEps_pos hε₁ hε₂)
          (seamJoinTime d₁ d₂ (star s₁ + (σ₂ : ℂ)) (fun j => star (w₁ j)) (fun j => (τ₂ j : ℂ)))
          (seamJoinSpace d₁ d₂ (a₂ - a₁) y₁ y₂) := by
    let F₁ (z₁ : Fin (d₁ + 1) → ℂ) : ℂ :=
      ⟪regStateShift4D E d₁ ε₁ hε₁ (star (z₁ 0)) a₁ (fun j => star (z₁ j.succ)) y₁,
        regStateShift4D E d₂ ε₂ hε₂ (σ₂ : ℂ) a₂ (fun j => (τ₂ j : ℂ)) y₂⟫_ℂ
    let G₁ (z₁ : Fin (d₁ + 1) → ℂ) : ℂ :=
      bumpConvTube4D E (d₁ + d₂ + 1) (seamEps d₁ d₂ ε₁ ε₂) (seamEps_pos hε₁ hε₂)
        (seamJoinTime d₁ d₂ (z₁ 0 + (σ₂ : ℂ)) (fun j => z₁ j.succ) (fun j => (τ₂ j : ℂ)))
        (seamJoinSpace d₁ d₂ (a₂ - a₁) y₁ y₂)
    have hF₁ : DifferentiableOn ℂ F₁ (RightPolytube (Fin (d₁ + 1))) :=
      differentiableOn_inner_comp_star (U := RightPolytube (Fin (d₁ + 1)))
        (fun z hz j => by simpa using hz j)
        (regStateShift4D_differentiableOn E d₁ hε₁ hε₁1 a₁ y₁) (hRP_open (d₁ + 1)) _
    have hG₁ : DifferentiableOn ℂ G₁ (RightPolytube (Fin (d₁ + 1))) := by
      have hmap : Differentiable ℂ (fun z₁ : Fin (d₁ + 1) → ℂ =>
          seamJoinTime d₁ d₂ (z₁ 0 + (σ₂ : ℂ)) (fun j => z₁ j.succ) (fun j => (τ₂ j : ℂ))) :=
        differentiable_pi.mpr fun j => by
          unfold seamJoinTime; split_ifs
          · exact differentiable_apply _
          · exact (differentiable_apply 0).add (differentiable_const _)
          · exact differentiable_const _
      exact (bumpConvTube4D_differentiableOn E (d₁ + d₂ + 1) (seamEps d₁ d₂ ε₁ ε₂) (seamEps_pos hε₁ hε₂) _).comp
        hmap.differentiableOn fun z₁ hz₁ => seamJoinTime_mem_rightPolytube
          (by simpa using add_pos (hz₁ 0) hσ₂) (fun j => hz₁ j.succ) (fun j => by simpa using hτ₂ j)
    have heq := eqOn_rightPolytube_of_posReal hF₁ hG₁ (fun t ht => by
      dsimp only [F₁, G₁]
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_add]
      exact inner_regStateShift4D_ofReal E hε₁ hε₁1 hε₂ hε₂1 (ht 0) hσ₂ a₁ a₂ (fun j => t j.succ)
        (fun j => ht j.succ) τ₂ hτ₂ y₁ y₂)
    let z₁ : Fin (d₁ + 1) → ℂ := Fin.cons (star s₁) (fun j => star (w₁ j))
    have hz₁ : z₁ ∈ RightPolytube (Fin (d₁ + 1)) := fun k => by
      refine Fin.cases ?_ (fun j => ?_) k
      · simpa [z₁] using hs₁
      · simpa [z₁] using hw₁ j
    simpa [F₁, G₁, z₁] using heq hz₁
  -- Step 2: fix arbitrary `(s₁, w₁)` and continue `(s₂, w₂)` into `RightPolytube (Fin (d₂ + 1))`.
  let F₂ (z₂ : Fin (d₂ + 1) → ℂ) : ℂ :=
    ⟪regStateShift4D E d₁ ε₁ hε₁ s₁ a₁ w₁ y₁,
      regStateShift4D E d₂ ε₂ hε₂ (z₂ 0) a₂ (fun j => z₂ j.succ) y₂⟫_ℂ
  let G₂ (z₂ : Fin (d₂ + 1) → ℂ) : ℂ :=
    bumpConvTube4D E (d₁ + d₂ + 1) (seamEps d₁ d₂ ε₁ ε₂) (seamEps_pos hε₁ hε₂)
      (seamJoinTime d₁ d₂ (star s₁ + z₂ 0) (fun j => star (w₁ j)) (fun j => z₂ j.succ))
      (seamJoinSpace d₁ d₂ (a₂ - a₁) y₁ y₂)
  have hF₂ : DifferentiableOn ℂ F₂ (RightPolytube (Fin (d₂ + 1))) :=
    (innerSL ℂ (regStateShift4D E d₁ ε₁ hε₁ s₁ a₁ w₁ y₁)).differentiable.comp_differentiableOn
      (regStateShift4D_differentiableOn E d₂ hε₂ hε₂1 a₂ y₂)
  have hG₂ : DifferentiableOn ℂ G₂ (RightPolytube (Fin (d₂ + 1))) := by
    have hmap : Differentiable ℂ (fun z₂ : Fin (d₂ + 1) → ℂ =>
        seamJoinTime d₁ d₂ (star s₁ + z₂ 0) (fun j => star (w₁ j)) (fun j => z₂ j.succ)) :=
      differentiable_pi.mpr fun j => by
        unfold seamJoinTime; split_ifs
        · exact differentiable_const _
        · exact (differentiable_const _).add (differentiable_apply 0)
        · exact differentiable_apply _
    exact (bumpConvTube4D_differentiableOn E (d₁ + d₂ + 1) (seamEps d₁ d₂ ε₁ ε₂) (seamEps_pos hε₁ hε₂) _).comp
      hmap.differentiableOn fun z₂ hz₂ => seamJoinTime_mem_rightPolytube
        (by simpa using add_pos hs₁ (hz₂ 0)) (fun j => by simpa using hw₁ j) (fun j => hz₂ j.succ)
  have heq₂ := eqOn_rightPolytube_of_posReal hF₂ hG₂ (fun t ht => hstep1 (t 0) (ht 0) (fun j => t j.succ) (fun j => ht j.succ))
  let z₂ : Fin (d₂ + 1) → ℂ := Fin.cons s₂ w₂
  have hz₂ : z₂ ∈ RightPolytube (Fin (d₂ + 1)) := fun k => by
    refine Fin.cases ?_ (fun j => ?_) k
    · simpa [z₂] using hs₂
    · simpa [z₂] using hw₂ j
  simpa [F₂, G₂, z₂] using heq₂ hz₂

/-! ### Vacuum Inner Product and Conjugation Symmetry of `tubeLaplace` -/

/-- Vacuum-state inner product identity: `⟪osVac1975 E, regStateShift4D E d ε hε s a w y⟫_ℂ`
equals `bumpConvTube4D E d (fun _ => ε) _ w y` (independent of `(s, a)`). -/
theorem inner_osVac_regStateShift4D_eq_bumpConv (E : OS1975SchwingerSystem4D) (d : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {s : ℂ} (hs : 0 < s.re) (a : Fin 3 → ℝ)
    {w : Fin d → ℂ} (hw : w ∈ RightPolytube (Fin d)) (y : Fin d → Fin 3 → ℝ) :
    ⟪osVac1975 E, regStateShift4D E d ε hε s a w y⟫_ℂ =
      bumpConvTube4D E d (fun _ => ε) (fun _ => hε) w y := by
  have hvac : ⟪osVac1975 E, regStateShift4D E d ε hε s a w y⟫_ℂ = regTube4D E d ε hε w y := by
    unfold regStateShift4D regTube4D
    rw [← ContinuousLinearMap.adjoint_inner_left, osHolT_adjoint E hs,
      osHolT_vac E (by simpa using hs)]
    have hsp : ⟪osVac1975 E, osSpaceU1975 E a (regStateTube4D E d ε hε w y)⟫_ℂ =
        ⟪osSpaceU1975 E (-a) (osVac1975 E), osSpaceU1975 E (-a) (osSpaceU1975 E a (regStateTube4D E d ε hε w y))⟫_ℂ :=
      ((osSpaceU1975 E (-a)).inner_map_map _ _).symm
    rw [hsp, osSpaceU1975_vac, ← osSpaceU1975_add, neg_add_cancel, osSpaceU1975_zero]
  rw [hvac]
  have heq := eqOn_rightPolytube_of_posReal (regTube4D_differentiableOn E d hε hε1 y)
    (bumpConvTube4D_differentiableOn E d (fun _ => ε) (fun _ => hε) y) fun τ hτ => by
      obtain ⟨w₀, hlen, heq0, hget⟩ := regStateShift4D_ofReal_word E d hε hε1 zero_lt_one 0 τ hτ y
      rw [Complex.ofReal_one] at heq0
      have h1 : regTube4D E d ε hε (fun j => (τ j : ℂ)) y =
          ⟪osVac1975 E, regStateShift4D E d ε hε (1 : ℂ) 0 (fun j => (τ j : ℂ)) y⟫_ℂ := by
        unfold regStateShift4D regTube4D
        rw [← ContinuousLinearMap.adjoint_inner_left, osHolT_adjoint E (by simp),
          osHolT_vac E (by simp), osSpaceU1975_zero]
      rw [h1, heq0, osVac1975, osWordSingle1975, osEmbed1975_inner, osInner1975_single_single, star_one, one_mul, one_mul]
      have htot : (osWordReflect orderedNil.1 ++ w₀.1.map Subtype.val).length = d + 1 := by
        simp [osWordReflect, orderedNil, hlen]
      have hpt : ∀ k : Fin (osWordReflect orderedNil.1 ++ w₀.1.map Subtype.val).length,
          (osWordReflect orderedNil.1 ++ w₀.1.map Subtype.val)[k.1]'k.2 =
            euclidTransTestFn (regShiftCenter d ε 1 0 τ y (k.cast htot)) (gevreyBump4D ε hε) := fun k => by
        have h1 : (osWordReflect orderedNil.1 ++ w₀.1.map Subtype.val)[k.1]'k.2 =
            (w₀.1[k.1]'(by rw [hlen]; exact htot ▸ k.2)).1 := by
          simp [osWordReflect, orderedNil]
        exact h1.trans (hget (Fin.cast htot k))
      have hmem : prodSchwartz (fun k => euclidTransTestFn (regShiftCenter d ε 1 0 τ y k) (gevreyBump4D ε hε)) ∈
          ZeroAtCoincidences (d + 1) :=
        prodSchwartz_mem_zeroAtCoincidences_of_len_eq htot
          (orderedReflectAppend_mem_zeroAtCoincidences orderedNil w₀) hpt
      have heval : evalOrderedPair E.S orderedNil w₀ =
          E.S (d + 1) ⟨prodSchwartz (fun k => euclidTransTestFn (regShiftCenter d ε 1 0 τ y k) (gevreyBump4D ε hε)), hmem⟩ :=
        evalS0List_eq_of_len_eq E.S htot _ _ _ hmem hpt
      rw [heval]
      exact schwinger_shiftedBumps_eq_bumpConv E (fun _ => ε) (fun _ => hε) (regShiftCenter d ε 1 0 τ y)
        τ hτ y (fun j => by simpa [add_halves] using regShiftCenter_diff_time d ε 1 0 τ y j)
        (fun j b => regShiftCenter_diff_space d ε 1 0 τ y j b) hmem
  exact heq hw

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
