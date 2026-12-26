/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismDoubleNull

/-!
# Smooth 2D Concave-Fillet T-Junction Manifold

Constructs the 2-dimensional smooth manifold with boundary `TJunction2D ⊆ ℝ × ℝ` used to build
the cut-and-paste bordism between `(P ∪_N Q) ⊕ (Q ∪_N R)` and `P ∪_N R`.

The two concave corners at `(±tjL, tjL)` are rounded via the explicit closed-form `C^∞` profile
`filletH t = 2 * tjL + 1 / Real.log (tjC0 - expNegInvGlue (2 * tjL - t))` on `(tjL, ∞)`,
which is identically flat (`= tjL`) for `t ≥ 2 * tjL`. This yields explicit half-space charts
without corners, `TJunction2D.contMDiffAt_iff_val`, `TJunction2D.mem_boundary_iff`, and global
`C^∞` boundary parameterizations `filletX, filletY : ℝ → ℝ`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Explicit Smooth Concave Fillet Profile `filletH` -/

/-- Half-width of the T-junction arms (`doubleL / 2`, so `2 * tjL = doubleL`). -/
def tjL : ℝ := doubleL / 2
lemma tjL_pos : 0 < tjL := half_pos doubleL_pos
lemma two_mul_tjL : 2 * tjL = doubleL := by unfold tjL; ring

/-- Cutoff value `exp(-1 / tjL) ∈ (0, 1)` for the `expNegInvGlue` fillet. -/
def tjC0 : ℝ := expNegInvGlue tjL
lemma tjC0_pos : 0 < tjC0 := expNegInvGlue.pos_of_pos tjL_pos
lemma tjC0_eq_exp : tjC0 = Real.exp (-tjL⁻¹) := by unfold tjC0 expNegInvGlue; rw [if_neg (not_le.mpr tjL_pos)]

lemma expNegInvGlue_lt_of_lt {a b : ℝ} (hb : 0 < b) (hab : a < b) :
    expNegInvGlue a < expNegInvGlue b := by
  by_cases ha : a ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos ha]; exact expNegInvGlue.pos_of_pos hb
  · have ha' : 0 < a := lt_of_not_ge ha
    unfold expNegInvGlue; rw [if_neg (not_le.mpr ha'), if_neg (not_le.mpr hb)]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ ha' hab))

/-- Explicit `C^∞` concave fillet profile on `(tjL, ∞)`. -/
def filletH (t : ℝ) : ℝ := 2 * tjL + 1 / Real.log (tjC0 - expNegInvGlue (2 * tjL - t))

lemma filletArg_pos {t : ℝ} (ht : tjL < t) : 0 < tjC0 - expNegInvGlue (2 * tjL - t) :=
  sub_pos.mpr (expNegInvGlue_lt_of_lt tjL_pos (by linarith))
lemma filletLog_le {t : ℝ} (ht : tjL < t) : Real.log (tjC0 - expNegInvGlue (2 * tjL - t)) ≤ -tjL⁻¹ := by
  have h1 := Real.log_le_log (filletArg_pos ht) (sub_le_self tjC0 (expNegInvGlue.nonneg (2 * tjL - t)))
  rw [show Real.log tjC0 = -tjL⁻¹ by rw [tjC0_eq_exp, Real.log_exp]] at h1; exact h1
lemma filletLog_neg {t : ℝ} (ht : tjL < t) : Real.log (tjC0 - expNegInvGlue (2 * tjL - t)) < 0 :=
  lt_of_le_of_lt (filletLog_le ht) (neg_lt_zero.mpr (inv_pos.mpr tjL_pos))
lemma contDiffOn_filletH : ContDiffOn ℝ ∞ filletH (Ioi tjL) :=
  contDiffOn_const.add (contDiffOn_const.div ((contDiffOn_const.sub (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffOn).log fun _ ht ↦ (filletArg_pos ht).ne') fun _ ht ↦ (filletLog_neg ht).ne)
lemma filletH_of_ge {t : ℝ} (ht : 2 * tjL ≤ t) : filletH t = tjL := by
  unfold filletH; rw [expNegInvGlue.zero_of_nonpos (by linarith), sub_zero, tjC0_eq_exp, Real.log_exp]; field_simp [tjL_pos.ne']; ring
lemma filletH_lt_two_tjL {t : ℝ} (ht : tjL < t) : filletH t < 2 * tjL := by
  unfold filletH; linarith [div_neg_of_pos_of_neg one_pos (filletLog_neg ht)]
lemma filletH_gt_tjL {t : ℝ} (ht1 : tjL < t) (ht2 : t < 2 * tjL) : tjL < filletH t := by
  have hlog : Real.log (tjC0 - expNegInvGlue (2 * tjL - t)) < -tjL⁻¹ := by
    have h1 := Real.log_lt_log (filletArg_pos ht1) (sub_lt_self _ (expNegInvGlue.pos_of_pos (by linarith)))
    rwa [show Real.log tjC0 = -tjL⁻¹ by rw [tjC0_eq_exp, Real.log_exp]] at h1
  have h1 := mul_lt_mul_of_neg_left hlog (neg_lt_zero.mpr tjL_pos)
  rw [show -tjL * -tjL⁻¹ = 1 by rw [neg_mul_neg, mul_inv_cancel₀ tjL_pos.ne']] at h1
  have hinv : -tjL < 1 / Real.log (tjC0 - expNegInvGlue (2 * tjL - t)) := (lt_div_iff_of_neg (filletLog_neg ht1)).mpr (by linarith)
  unfold filletH; linarith

lemma le_filletH_iff {x y : ℝ} (hx : tjL < x) :
    y ≤ filletH x ↔ tjC0 ≤ expNegInvGlue (2 * tjL - x) + expNegInvGlue (2 * tjL - y) := by
  by_cases hy : 2 * tjL ≤ y
  · exact iff_of_false (not_le.mpr (lt_of_lt_of_le (filletH_lt_two_tjL hx) hy)) (by
      rw [expNegInvGlue.zero_of_nonpos (show 2 * tjL - y ≤ 0 by linarith), add_zero]
      exact not_le.mpr (expNegInvGlue_lt_of_lt tjL_pos (by linarith)))
  · have hy' : 0 < 2 * tjL - y := by linarith
    have he : expNegInvGlue (2 * tjL - y) = Real.exp (-(2 * tjL - y)⁻¹) := by unfold expNegInvGlue; rw [if_neg (not_le.mpr hy')]
    have hlog := filletLog_neg hx
    rw [he, show tjC0 ≤ expNegInvGlue (2 * tjL - x) + Real.exp (-(2 * tjL - y)⁻¹) ↔
      tjC0 - expNegInvGlue (2 * tjL - x) ≤ Real.exp (-(2 * tjL - y)⁻¹) by constructor <;> intro h <;> linarith,
      ← Real.log_le_iff_le_exp (filletArg_pos hx)]
    unfold filletH; constructor <;> intro h
    · have h2 := (le_div_iff_of_neg hlog).mp (by linarith : -(2 * tjL - y) ≤ 1 / Real.log (tjC0 - expNegInvGlue (2 * tjL - x)))
      rw [show -(2 * tjL - y)⁻¹ = (-1) / (2 * tjL - y) by ring]
      exact (le_div_iff₀ hy').mpr (by linarith)
    · have h1 := mul_le_mul_of_nonneg_right h hy'.le; rw [neg_mul, inv_mul_cancel₀ hy'.ne'] at h1
      have h2 : -(2 * tjL - y) ≤ 1 / Real.log (tjC0 - expNegInvGlue (2 * tjL - x)) :=
        (le_div_iff_of_neg hlog).mpr (by linarith)
      linarith

lemma lt_filletH_iff {x y : ℝ} (hx : tjL < x) :
    y < filletH x ↔ tjC0 < expNegInvGlue (2 * tjL - x) + expNegInvGlue (2 * tjL - y) := by
  by_cases hy : 2 * tjL ≤ y
  · exact iff_of_false (not_lt.mpr (le_trans (filletH_lt_two_tjL hx).le hy)) (by
      rw [expNegInvGlue.zero_of_nonpos (show 2 * tjL - y ≤ 0 by linarith), add_zero]
      exact not_lt.mpr (expNegInvGlue_lt_of_lt tjL_pos (by linarith)).le)
  · have hy' : 0 < 2 * tjL - y := by linarith
    have he : expNegInvGlue (2 * tjL - y) = Real.exp (-(2 * tjL - y)⁻¹) := by unfold expNegInvGlue; rw [if_neg (not_le.mpr hy')]
    have hlog := filletLog_neg hx
    rw [he, show tjC0 < expNegInvGlue (2 * tjL - x) + Real.exp (-(2 * tjL - y)⁻¹) ↔
      tjC0 - expNegInvGlue (2 * tjL - x) < Real.exp (-(2 * tjL - y)⁻¹) by constructor <;> intro h <;> linarith,
      ← Real.log_lt_iff_lt_exp (filletArg_pos hx)]
    unfold filletH; constructor <;> intro h
    · have h2 := (lt_div_iff_of_neg hlog).mp (by linarith : -(2 * tjL - y) < 1 / Real.log (tjC0 - expNegInvGlue (2 * tjL - x)))
      rw [show -(2 * tjL - y)⁻¹ = (-1) / (2 * tjL - y) by ring]
      exact (lt_div_iff₀ hy').mpr (by linarith)
    · have h1 := mul_lt_mul_of_pos_right h hy'; rw [neg_mul, inv_mul_cancel₀ hy'.ne'] at h1
      have h2 : -(2 * tjL - y) < 1 / Real.log (tjC0 - expNegInvGlue (2 * tjL - x)) :=
        (lt_div_iff_of_neg hlog).mpr (by linarith)
      linarith

lemma eq_filletH_iff {x y : ℝ} (hx : tjL < x) :
    y = filletH x ↔ expNegInvGlue (2 * tjL - x) + expNegInvGlue (2 * tjL - y) = tjC0 :=
  ⟨fun h ↦ le_antisymm (not_lt.mp fun hlt ↦ h.not_lt ((lt_filletH_iff hx).mpr hlt)) ((le_filletH_iff hx).mp h.le),
   fun h ↦ le_antisymm ((le_filletH_iff hx).mpr h.ge) (not_lt.mp fun hlt ↦ h.not_gt ((lt_filletH_iff hx).mp hlt))⟩
lemma filletH_antitoneOn : AntitoneOn filletH (Ioi tjL) := fun x hx y hy hxy ↦ by
  rw [le_filletH_iff hx]
  have h1 : tjC0 ≤ expNegInvGlue (2 * tjL - y) + expNegInvGlue (2 * tjL - filletH y) := ((eq_filletH_iff hy).mp rfl).ge
  have h2 : expNegInvGlue (2 * tjL - y) ≤ expNegInvGlue (2 * tjL - x) := expNegInvGlue.monotone (by linarith); linarith
lemma filletH_filletH {t : ℝ} (ht1 : tjL < t) (ht2 : t < 2 * tjL) : filletH (filletH t) = t := by
  symm; rw [eq_filletH_iff (filletH_gt_tjL ht1 ht2), add_comm]; exact (eq_filletH_iff ht1).mp rfl

/-! ### 2. Diagonal Reparametrization `filletX, filletY : ℝ → ℝ` -/

/-- Strictly increasing diagonal coordinate `t - filletH t` on `(tjL, ∞)`. -/
def filletDiag (t : ℝ) : ℝ := t - filletH t
lemma contDiffOn_filletDiag : ContDiffOn ℝ ∞ filletDiag (Ioi tjL) := contDiffOn_id.sub contDiffOn_filletH
lemma strictMonoOn_filletDiag : StrictMonoOn filletDiag (Ioi tjL) := fun _ ha _ hb hab ↦ by unfold filletDiag; linarith [filletH_antitoneOn ha hb hab.le]
lemma filletDiag_of_ge {t : ℝ} (ht : 2 * tjL ≤ t) : filletDiag t = t - tjL := by unfold filletDiag; rw [filletH_of_ge ht]

lemma deriv_filletDiag_ge_one {t : ℝ} (ht : tjL < t) : 1 ≤ deriv filletDiag t := by
  have hdH : DifferentiableAt ℝ filletH t := (contDiffOn_filletH.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)
  have hdn : 0 ≤ deriv (fun x ↦ -filletH x) t :=
    deriv_nonneg_of_monotoneOn (a := tjL) (b := t + 1)
      (fun _ ha _ hb hab ↦ neg_le_neg (filletH_antitoneOn ha.1 hb.1 hab)) ⟨ht, by linarith⟩ hdH.neg
  have hEq : filletDiag = fun x ↦ id x + (-filletH) x := rfl
  rw [hEq, deriv_fun_add differentiableAt_id hdH.neg, deriv_id]; exact le_add_of_nonneg_right hdn

lemma tendsto_filletH_right : Tendsto filletH (𝓝[>] tjL) (𝓝 (2 * tjL)) := by
  have h1 : Tendsto (fun t ↦ tjC0 - expNegInvGlue (2 * tjL - t)) (𝓝[>] tjL) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hcont : Continuous (fun t ↦ tjC0 - expNegInvGlue (2 * tjL - t)) :=
            continuous_const.sub ((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous.comp (continuous_const.sub continuous_id))
          have h0 : tjC0 - expNegInvGlue (2 * tjL - tjL) = 0 := by rw [show 2 * tjL - tjL = tjL by ring]; exact sub_self _
          rw [← h0]; exact (hcont.tendsto tjL).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ ht ↦ filletArg_pos ht)
  have hinv : Tendsto (fun t ↦ 1 / Real.log (tjC0 - expNegInvGlue (2 * tjL - t))) (𝓝[>] tjL) (𝓝 0) := by
    have h2 := tendsto_inv_atBot_zero.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
    exact h2.congr fun t ↦ (one_div _).symm
  have hadd := (tendsto_const_nhds (x := 2 * tjL)).add hinv
  rw [add_zero] at hadd; exact hadd

lemma filletDiag_mapsTo : MapsTo filletDiag (Ioi tjL) (Ioi (-tjL)) := fun t ht ↦ by
  change -tjL < t - filletH t; linarith [filletH_lt_two_tjL ht, mem_Ioi.mp ht]

lemma filletDiag_surjOn : SurjOn filletDiag (Ioi tjL) (Ioi (-tjL)) := fun y hy ↦ by
  have htd : Tendsto filletDiag (𝓝[>] tjL) (𝓝 (-tjL)) := by
    have hsub := (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi tjL) (a := tjL))).sub tendsto_filletH_right
    rw [show tjL - 2 * tjL = -tjL by ring] at hsub; exact hsub
  obtain ⟨t₁, ht₁_lt, ht₁_gt⟩ := ((htd.eventually (gt_mem_nhds hy)).and self_mem_nhdsWithin).exists
  let t₂ := max (2 * tjL) (max (y + tjL + 1) (t₁ + 1))
  have ht₁₂ : t₁ ≤ t₂ := by linarith [le_trans (le_max_right (y + tjL + 1) (t₁ + 1)) (le_max_right (2 * tjL) _)]
  have hmem : y ∈ Icc (filletDiag t₁) (filletDiag t₂) := ⟨ht₁_lt.le, by
    rw [filletDiag_of_ge (le_max_left _ _)]; linarith [le_trans (le_max_left (y + tjL + 1) (t₁ + 1)) (le_max_right (2 * tjL) _)]⟩
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc ht₁₂ (contDiffOn_filletDiag.continuousOn.mono fun _ ht ↦ lt_of_lt_of_le ht₁_gt ht.1) hmem
  exact ⟨t, lt_of_lt_of_le ht₁_gt ht.1, rfl⟩

/-- Inverse of `filletDiag` on `(-tjL, ∞)`. -/
def filletDiagInv : ℝ → ℝ := Function.invFunOn filletDiag (Ioi tjL)
lemma filletDiagInv_mem {y : ℝ} (hy : -tjL < y) : tjL < filletDiagInv y := Function.invFunOn_mem (filletDiag_surjOn hy)
lemma filletDiag_filletDiagInv {y : ℝ} (hy : -tjL < y) : filletDiag (filletDiagInv y) = y := Function.invFunOn_eq (filletDiag_surjOn hy)
lemma filletDiagInv_filletDiag {t : ℝ} (ht : tjL < t) : filletDiagInv (filletDiag t) = t :=
  strictMonoOn_filletDiag.injOn (filletDiagInv_mem (filletDiag_mapsTo ht)) ht (filletDiag_filletDiagInv (filletDiag_mapsTo ht))

lemma contDiffOn_filletDiagInv : ContDiffOn ℝ ∞ filletDiagInv (Ioi (-tjL)) := by
  have hcont : ContinuousOn filletDiagInv (Ioi (-tjL)) := fun y hy ↦ by
    let B := max (2 * tjL) (y + tjL + 2); have hB : 2 * tjL ≤ B := le_max_left _ _
    have hBlt : tjL < B := by linarith [tjL_pos]
    have hyB : y < filletDiag B := by rw [filletDiag_of_ge hB]; linarith [le_max_right (2 * tjL) (y + tjL + 2)]
    have hco := continuousOn_inv_of_strictMonoOn (a := tjL) (b := B) (c := -tjL) (d := filletDiag B)
      (strictMonoOn_filletDiag.mono fun _ h ↦ h.1)
      (fun t ht ↦ ⟨filletDiag_mapsTo ht.1, strictMonoOn_filletDiag ht.1 hBlt ht.2⟩)
      (fun z hz ↦ ⟨filletDiagInv_mem hz.1, by
        by_contra hge; have := strictMonoOn_filletDiag.monotoneOn hBlt (filletDiagInv_mem hz.1) (not_lt.mp hge)
        rw [filletDiag_filletDiagInv hz.1] at this; linarith [hz.2]⟩)
      (fun z hz ↦ filletDiag_filletDiagInv hz.1)
    exact (hco.continuousAt (isOpen_Ioo.mem_nhds ⟨hy, hyB⟩)).continuousWithinAt
  exact contDiffOn_inv_of_deriv_ne_zero isOpen_Ioi isOpen_Ioi contDiffOn_filletDiag
    (fun _ hx ↦ (lt_of_lt_of_le zero_lt_one (deriv_filletDiag_ge_one hx)).ne')
    (fun _ hy ↦ filletDiagInv_mem hy) (fun _ hy ↦ filletDiag_filletDiagInv hy) hcont

/-- Global `C^∞` `x`- and `y`-coordinates of the top-right concave fillet curve (`lam = x - y`). -/
def filletX (lam : ℝ) : ℝ := if -tjL < lam then filletDiagInv lam else tjL
def filletY (lam : ℝ) : ℝ := filletX (-lam)
lemma filletX_of_ge {lam : ℝ} (h : tjL ≤ lam) : filletX lam = lam + tjL := by
  unfold filletX; rw [if_pos (by linarith [tjL_pos])]
  have h1 : lam = filletDiag (lam + tjL) := by rw [filletDiag_of_ge (by linarith)]; ring
  conv_lhs => rw [h1]
  exact filletDiagInv_filletDiag (by linarith [tjL_pos])
lemma filletX_of_le {lam : ℝ} (h : lam ≤ -tjL) : filletX lam = tjL := by unfold filletX; rw [if_neg (not_lt.mpr h)]

lemma filletX_eq_filletH_neg {lam : ℝ} (h : lam < tjL) : filletX lam = filletH (filletDiagInv (-lam)) := by
  have hneg : -tjL < -lam := by linarith
  by_cases h1 : -tjL < lam
  · have hlt : filletDiagInv (-lam) < 2 * tjL := by
      by_contra hge; push Not at hge; have := filletDiag_filletDiagInv hneg; rw [filletDiag_of_ge hge] at this; linarith
    have ht : tjL < filletH (filletDiagInv (-lam)) := filletH_gt_tjL (filletDiagInv_mem hneg) hlt
    have hd : filletDiag (filletH (filletDiagInv (-lam))) = lam := by
      unfold filletDiag; rw [filletH_filletH (filletDiagInv_mem hneg) hlt]
      have := filletDiag_filletDiagInv hneg; unfold filletDiag at this; linarith
    unfold filletX; rw [if_pos h1]; conv_lhs => rw [← hd]
    exact filletDiagInv_filletDiag ht
  · rw [filletX_of_le (not_lt.mp h1), filletH_of_ge]
    have h1' : -lam = filletDiag (-lam + tjL) := by rw [filletDiag_of_ge (by linarith)]; ring
    have : filletDiagInv (-lam) = -lam + tjL := by conv_lhs => rw [h1']; exact filletDiagInv_filletDiag (by linarith [tjL_pos])
    linarith

lemma contDiff_filletX : ContDiff ℝ ∞ filletX := contDiff_iff_contDiffAt.mpr fun lam ↦ by
  by_cases h : -tjL < lam
  · exact (contDiffOn_filletDiagInv.contDiffAt (isOpen_Ioi.mem_nhds h)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h) fun t ht ↦ by unfold filletX; rw [if_pos (mem_Ioi.mp ht)])
  · have hlt : lam < tjL := by linarith [tjL_pos]
    have hcomp : ContDiffOn ℝ ∞ (fun t ↦ filletH (filletDiagInv (-t))) (Iio tjL) :=
      contDiffOn_filletH.comp (contDiffOn_filletDiagInv.comp contDiff_neg.contDiffOn fun t ht ↦ by change -tjL < -t; linarith [mem_Iio.mp ht])
        fun t ht ↦ filletDiagInv_mem (by linarith [mem_Iio.mp ht])
    exact (hcomp.contDiffAt (isOpen_Iio.mem_nhds hlt)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht ↦ filletX_eq_filletH_neg ht)

lemma contDiff_filletY : ContDiff ℝ ∞ filletY := contDiff_filletX.comp contDiff_neg
lemma filletX_ge_tjL (lam : ℝ) : tjL ≤ filletX lam := by
  unfold filletX; split_ifs with h
  · exact (filletDiagInv_mem h).le
  · exact le_rfl
lemma filletY_ge_tjL (lam : ℝ) : tjL ≤ filletY lam := filletX_ge_tjL (-lam)

lemma filletX_sub_filletY (lam : ℝ) : filletX lam - filletY lam = lam := by
  by_cases h1 : -tjL < lam
  · by_cases h2 : lam < tjL
    · have hX : filletX lam = filletDiagInv lam := by unfold filletX; rw [if_pos h1]
      have hY : filletY lam = filletH (filletDiagInv lam) := by unfold filletY; rw [filletX_eq_filletH_neg (by linarith), neg_neg]
      rw [hX, hY]; exact filletDiag_filletDiagInv h1
    · rw [filletX_of_ge (not_lt.mp h2), filletY, filletX_of_le (by linarith)]; ring
  · rw [filletX_of_le (not_lt.mp h1), filletY, filletX_of_ge (by linarith)]; ring

lemma fillet_curve_eq (lam : ℝ) :
    expNegInvGlue (2 * tjL - filletX lam) + expNegInvGlue (2 * tjL - filletY lam) = tjC0 := by
  by_cases h1 : -tjL < lam
  · have hY : filletY lam = filletH (filletX lam) := by unfold filletY; rw [filletX_eq_filletH_neg (by linarith), neg_neg]; unfold filletX; rw [if_pos h1]
    exact (eq_filletH_iff (by unfold filletX; rw [if_pos h1]; exact filletDiagInv_mem h1)).mp hY
  · rw [filletX_of_le (not_lt.mp h1), filletY, filletX_of_ge (by linarith),
      expNegInvGlue.zero_of_nonpos (show 2 * tjL - (-lam + tjL) ≤ 0 by linarith), add_zero, show 2 * tjL - tjL = tjL by ring]; rfl

lemma fillet_curve_unique {x y : ℝ} (hx : tjL ≤ x)
    (heq : expNegInvGlue (2 * tjL - x) + expNegInvGlue (2 * tjL - y) = tjC0) :
    x = filletX (x - y) ∧ y = filletY (x - y) := by
  by_cases hx' : tjL < x
  · have hd : x - y = filletDiag x := by unfold filletDiag; rw [(eq_filletH_iff hx').mpr heq]
    have hX : filletX (x - y) = x := by unfold filletX; rw [if_pos (hd ▸ filletDiag_mapsTo hx'), hd, filletDiagInv_filletDiag hx']
    exact ⟨hX.symm, by linarith [filletX_sub_filletY (x - y)]⟩
  · have hxeq : x = tjL := le_antisymm (not_lt.mp hx') hx
    rw [hxeq, show 2 * tjL - tjL = tjL by ring] at heq
    have hy2 : 2 * tjL ≤ y := by linarith [expNegInvGlue.zero_iff_nonpos.mp (show expNegInvGlue (2 * tjL - y) = 0 by unfold tjC0 at heq; linarith)]
    exact ⟨by rw [hxeq, filletX_of_le (by linarith)], by linarith [filletX_sub_filletY (x - y), filletX_of_le (lam := x - y) (by linarith)]⟩

/-! ### 3. The Smooth 2D T-Junction Manifold `TJunction2D` -/

/-- Underlying open-ended 2D T-junction region in `ℝ × ℝ`. -/
def tjSet : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (-2 * tjL - 1) (2 * tjL + 1) ∧ p.2 ∈ Ico 0 (2 * tjL + 1) ∧
    (0 ≤ p.1 → tjC0 ≤ expNegInvGlue (2 * tjL - p.1) + expNegInvGlue (2 * tjL - p.2)) ∧
    (p.1 ≤ 0 → tjC0 ≤ expNegInvGlue (2 * tjL + p.1) + expNegInvGlue (2 * tjL - p.2))}

/-- The 2D smooth T-junction manifold with boundary. -/
abbrev TJunction2D := {p : ℝ × ℝ // p ∈ tjSet}

lemma tjSet_reflectX {p : ℝ × ℝ} (hp : p ∈ tjSet) : (-p.1, p.2) ∈ tjSet :=
  ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2.1,
   fun h ↦ by simpa [sub_neg_eq_add] using hp.2.2.2 (by linarith),
   fun h ↦ by simpa [sub_eq_add_neg] using hp.2.2.1 (by linarith)⟩

lemma tjSet_mem_of_bot {x y : ℝ} (hx : x ∈ Ioo (-2 * tjL - 1) (2 * tjL + 1)) (hy0 : 0 ≤ y) (hyL : y ≤ tjL) :
    (x, y) ∈ tjSet := by
  have hy : tjC0 ≤ expNegInvGlue (2 * tjL - y) := expNegInvGlue.monotone (by linarith)
  exact ⟨hx, ⟨hy0, by linarith [tjL_pos]⟩,
    fun _ ↦ by dsimp only; linarith [expNegInvGlue.nonneg (2 * tjL - x)],
    fun _ ↦ by dsimp only; linarith [expNegInvGlue.nonneg (2 * tjL + x)]⟩

lemma tjSet_mem_of_top {x y : ℝ} (hx : x ∈ Icc (-tjL) tjL) (hy : y ∈ Ico 0 (2 * tjL + 1)) :
    (x, y) ∈ tjSet := by
  have hR : tjC0 ≤ expNegInvGlue (2 * tjL - x) := expNegInvGlue.monotone (by linarith [hx.2])
  have hL : tjC0 ≤ expNegInvGlue (2 * tjL + x) := expNegInvGlue.monotone (by linarith [hx.1])
  exact ⟨⟨by linarith [tjL_pos, hx.1], by linarith [tjL_pos, hx.2]⟩, hy,
    fun _ ↦ by dsimp only; linarith [expNegInvGlue.nonneg (2 * tjL - y)],
    fun _ ↦ by dsimp only; linarith [expNegInvGlue.nonneg (2 * tjL - y)]⟩

/-- Open subset of `ℝ × ℝ` strictly inside `tjSet`. -/
def tjIntSet : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (-2 * tjL - 1) (2 * tjL + 1) ∧ p.2 ∈ Ioo 0 (2 * tjL + 1) ∧
    (0 ≤ p.1 → tjC0 < expNegInvGlue (2 * tjL - p.1) + expNegInvGlue (2 * tjL - p.2)) ∧
    (p.1 ≤ 0 → tjC0 < expNegInvGlue (2 * tjL + p.1) + expNegInvGlue (2 * tjL - p.2))}

lemma isOpen_tjIntSet : IsOpen tjIntSet := by
  have hcG : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous
  have hcR : Continuous (fun p : ℝ × ℝ ↦ expNegInvGlue (2 * tjL - p.1) + expNegInvGlue (2 * tjL - p.2)) :=
    (hcG.comp (continuous_const.sub continuous_fst)).add (hcG.comp (continuous_const.sub continuous_snd))
  have hcL : Continuous (fun p : ℝ × ℝ ↦ expNegInvGlue (2 * tjL + p.1) + expNegInvGlue (2 * tjL - p.2)) :=
    (hcG.comp (continuous_const.add continuous_fst)).add (hcG.comp (continuous_const.sub continuous_snd))
  have hEq : tjIntSet = (Ioo (-2 * tjL - 1) (2 * tjL + 1) ×ˢ Ioo 0 (2 * tjL + 1)) ∩
      ({p : ℝ × ℝ | p.1 < 0} ∪ {p | tjC0 < expNegInvGlue (2 * tjL - p.1) + expNegInvGlue (2 * tjL - p.2)}) ∩
      ({p : ℝ × ℝ | 0 < p.1} ∪ {p | tjC0 < expNegInvGlue (2 * tjL + p.1) + expNegInvGlue (2 * tjL - p.2)}) := by
    ext ⟨x, y⟩; simp only [tjIntSet, mem_inter_iff, mem_prod, mem_union, mem_ofPred_eq]
    exact ⟨fun ⟨hx, hy, hR, hL⟩ ↦ ⟨⟨⟨hx, hy⟩, by by_cases h : x < 0; exact Or.inl h; exact Or.inr (hR (not_lt.mp h))⟩,
      by by_cases h : 0 < x; exact Or.inl h; exact Or.inr (hL (not_lt.mp h))⟩,
      fun ⟨⟨⟨hx, hy⟩, hR⟩, hL⟩ ↦ ⟨hx, hy, fun h0 ↦ hR.resolve_left (not_lt.mpr h0), fun h0 ↦ hL.resolve_left (not_lt.mpr h0)⟩⟩
  rw [hEq]
  exact ((isOpen_Ioo.prod isOpen_Ioo).inter ((isOpen_Iio.preimage continuous_fst).union (isOpen_Ioi.preimage hcR))).inter
    ((isOpen_Ioi.preimage continuous_fst).union (isOpen_Ioi.preimage hcL))

private abbrev M2 := ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)
private abbrev E2 := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)
private abbrev packM2 (u s : ℝ) : M2 := (WithLp.toLp 2 fun _ ↦ u, mkHalfClamped s)
private abbrev unpackM2 (m : M2) : ℝ × ℝ := (m.1 0, m.2.1 0)
private abbrev packE2 (p : ℝ × ℝ) : E2 := (WithLp.toLp 2 fun _ ↦ p.1, WithLp.toLp 2 fun _ ↦ p.2)
private abbrev unpackE2 (q : E2) : ℝ × ℝ := (q.1 0, q.2 0)

private lemma continuous_packM2 : Continuous (fun p : ℝ × ℝ ↦ packM2 p.1 p.2) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_fst)).prodMk
    (continuous_mkHalfClamped.comp continuous_snd)
private lemma continuous_unpackM2 : Continuous unpackM2 :=
  ((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 1) ℝ).continuous.comp continuous_fst)).prodMk
    (continuous_halfCoord.comp continuous_snd)
private lemma contDiff_packE2 : ContDiff ℝ ∞ packE2 :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_fst)).prodMk
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_snd))
private lemma contDiff_unpackE2 : ContDiff ℝ ∞ unpackE2 :=
  ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp ((EuclideanSpace.equiv (Fin 1) ℝ).contDiff.comp contDiff_fst)).prodMk
    ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp ((EuclideanSpace.equiv (Fin 1) ℝ).contDiff.comp contDiff_snd))

private lemma model_packM2_of_nonneg {u s : ℝ} (hs : 0 ≤ s) : ((𝓡 1).prod (𝓡∂ 1)) (packM2 u s) = packE2 (u, s) := by
  refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
  change (mkHalfClamped s).1 0 = s; rw [mkHalfClamped_val_zero, max_eq_left hs]

private lemma tjOrigin_mem : ((0 : ℝ), (0 : ℝ)) ∈ tjSet :=
  tjSet_mem_of_bot ⟨by linarith [tjL_pos], by linarith [tjL_pos]⟩ le_rfl tjL_pos.le

private structure TJChartSpec where
  src : Set (ℝ × ℝ)
  tgt : Set (ℝ × ℝ)
  isOpen_src : IsOpen src
  isOpen_tgt : IsOpen tgt
  toRaw : ℝ × ℝ → ℝ × ℝ
  invRaw : ℝ × ℝ → ℝ × ℝ
  contDiffOn_toRaw : ContDiffOn ℝ ∞ toRaw src
  contDiffOn_invRaw : ContDiffOn ℝ ∞ invRaw tgt
  mapsTo : ∀ p ∈ src, p ∈ tjSet → toRaw p ∈ tgt ∧ 0 ≤ (toRaw p).2
  invMapsTo : ∀ q ∈ tgt, 0 ≤ q.2 → invRaw q ∈ src ∧ invRaw q ∈ tjSet
  leftInv : ∀ p ∈ src, p ∈ tjSet → invRaw (toRaw p) = p
  rightInv : ∀ q ∈ tgt, 0 ≤ q.2 → toRaw (invRaw q) = q

private def TJChartSpec.reflectX (S : TJChartSpec) : TJChartSpec where
  src := (fun p : ℝ × ℝ ↦ (-p.1, p.2)) ⁻¹' S.src; tgt := S.tgt
  isOpen_src := S.isOpen_src.preimage (continuous_fst.neg.prodMk continuous_snd); isOpen_tgt := S.isOpen_tgt
  toRaw p := S.toRaw (-p.1, p.2); invRaw q := (-(S.invRaw q).1, (S.invRaw q).2)
  contDiffOn_toRaw := S.contDiffOn_toRaw.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun _ h ↦ h
  contDiffOn_invRaw := (contDiff_fst.neg.prodMk contDiff_snd).comp_contDiffOn S.contDiffOn_invRaw
  mapsTo p hp hts := S.mapsTo (-p.1, p.2) hp (tjSet_reflectX hts)
  invMapsTo q hq h0 := by
    have h1 := S.invMapsTo q hq h0
    refine ⟨?_, tjSet_reflectX h1.2⟩; change (-(-(S.invRaw q).1), (S.invRaw q).2) ∈ S.src; rw [neg_neg]; exact h1.1
  leftInv p hp hts := by rw [S.leftInv (-p.1, p.2) hp (tjSet_reflectX hts)]; exact Prod.ext (neg_neg _) rfl
  rightInv q hq h0 := by change S.toRaw (-(-(S.invRaw q).1), (S.invRaw q).2) = q; rw [neg_neg]; exact S.rightInv q hq h0

private def TJChartSpec.invPt (S : TJChartSpec) (m : M2) : TJunction2D :=
  if h : unpackM2 m ∈ S.tgt then ⟨S.invRaw (unpackM2 m), (S.invMapsTo _ h m.2.2).2⟩ else ⟨(0, 0), tjOrigin_mem⟩
private lemma TJChartSpec.invPt_val_of_mem (S : TJChartSpec) {m : M2} (hm : unpackM2 m ∈ S.tgt) :
    (S.invPt m).1 = S.invRaw (unpackM2 m) := by unfold TJChartSpec.invPt; rw [dif_pos hm]
private def TJChartSpec.toChart (S : TJChartSpec) : OpenPartialHomeomorph TJunction2D M2 where
  toFun w := packM2 (S.toRaw w.1).1 (S.toRaw w.1).2; invFun := S.invPt
  source := {w | w.1 ∈ S.src}; target := {m | unpackM2 m ∈ S.tgt}
  map_source' w hw := by
    have h1 := S.mapsTo w.1 hw w.2; change unpackM2 (packM2 (S.toRaw w.1).1 (S.toRaw w.1).2) ∈ S.tgt
    rw [show unpackM2 (packM2 (S.toRaw w.1).1 (S.toRaw w.1).2) = S.toRaw w.1 from
      Prod.ext rfl (by change (mkHalfClamped _).1 0 = _; rw [mkHalfClamped_val_zero, max_eq_left h1.2])]
    exact h1.1
  map_target' m hm := by change (S.invPt m).1 ∈ S.src; rw [S.invPt_val_of_mem hm]; exact (S.invMapsTo _ hm m.2.2).1
  left_inv' w hw := by
    have h1 := S.mapsTo w.1 hw w.2
    have hu : unpackM2 (packM2 (S.toRaw w.1).1 (S.toRaw w.1).2) = S.toRaw w.1 :=
      Prod.ext rfl (by change (mkHalfClamped _).1 0 = _; rw [mkHalfClamped_val_zero, max_eq_left h1.2])
    exact Subtype.ext ((S.invPt_val_of_mem (hu.symm ▸ h1.1)).trans (by rw [hu]; exact S.leftInv w.1 hw w.2))
  right_inv' m hm := by
    have hr := S.rightInv _ hm m.2.2
    refine Prod.ext (by ext i; rw [Subsingleton.elim i 0]; change (S.toRaw (S.invPt m).1).1 = m.1 0; rw [S.invPt_val_of_mem hm]; exact congrArg Prod.fst hr) ?_
    ext i; rw [Subsingleton.elim i 0]; change (mkHalfClamped (S.toRaw (S.invPt m).1).2).1 0 = m.2.1 0
    rw [S.invPt_val_of_mem hm, congrArg Prod.snd hr, mkHalfClamped_val_zero, max_eq_left m.2.2]
  open_source := S.isOpen_src.preimage continuous_subtype_val; open_target := S.isOpen_tgt.preimage continuous_unpackM2
  continuousOn_toFun := continuous_packM2.comp_continuousOn (S.contDiffOn_toRaw.continuousOn.comp continuous_subtype_val.continuousOn fun _ hw ↦ hw)
  continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr
    ((S.contDiffOn_invRaw.continuousOn.comp_continuous (continuous_unpackM2.comp continuous_subtype_val) fun m ↦ m.2).congr fun m ↦ (S.invPt_val_of_mem m.2).symm))
private lemma isOpen_filletTgt : IsOpen {q : ℝ × ℝ | q.1 ∈ Ioo tjL (2 * tjL + 1) ∧ q.2 < filletH q.1} := by
  have hc : ContinuousOn (fun q : ℝ × ℝ ↦ filletH q.1 - q.2) (Ioo tjL (2 * tjL + 1) ×ˢ univ) :=
    (contDiffOn_filletH.continuousOn.comp continuous_fst.continuousOn fun _ hq ↦ hq.1.1).sub continuous_snd.continuousOn
  have hEq : {q : ℝ × ℝ | q.1 ∈ Ioo tjL (2 * tjL + 1) ∧ q.2 < filletH q.1} =
      (Ioo tjL (2 * tjL + 1) ×ˢ univ) ∩ (fun q : ℝ × ℝ ↦ filletH q.1 - q.2) ⁻¹' Ioi 0 := by ext ⟨_, _⟩; simp [sub_pos]
  rw [hEq]; exact hc.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) isOpen_Ioi
private def specInt : TJChartSpec where
  src := tjIntSet; tgt := tjIntSet; isOpen_src := isOpen_tjIntSet; isOpen_tgt := isOpen_tjIntSet
  toRaw := id; invRaw := id; contDiffOn_toRaw := contDiffOn_id; contDiffOn_invRaw := contDiffOn_id
  mapsTo _ hp _ := ⟨hp, hp.2.1.1.le⟩; invMapsTo _ hq _ := ⟨hq, hq.1, ⟨hq.2.1.1.le, hq.2.1.2⟩, fun h ↦ (hq.2.2.1 h).le, fun h ↦ (hq.2.2.2 h).le⟩
  leftInv _ _ _ := rfl; rightInv _ _ _ := rfl
private def specBot : TJChartSpec where
  src := Ioo (-2 * tjL - 1) (2 * tjL + 1) ×ˢ Iio tjL; tgt := Ioo (-2 * tjL - 1) (2 * tjL + 1) ×ˢ Iio tjL
  isOpen_src := isOpen_Ioo.prod isOpen_Iio; isOpen_tgt := isOpen_Ioo.prod isOpen_Iio
  toRaw := id; invRaw := id; contDiffOn_toRaw := contDiffOn_id; contDiffOn_invRaw := contDiffOn_id
  mapsTo _ hp hts := ⟨hp, hts.2.1.1⟩; invMapsTo _ hq h0 := ⟨hq, tjSet_mem_of_bot hq.1 h0 hq.2.le⟩
  leftInv _ _ _ := rfl; rightInv _ _ _ := rfl

private def specRH : TJChartSpec where
  src := Ioo tjL (2 * tjL + 1) ×ˢ Ioi 0; tgt := {q : ℝ × ℝ | q.1 ∈ Ioo tjL (2 * tjL + 1) ∧ q.2 < filletH q.1}
  isOpen_src := isOpen_Ioo.prod isOpen_Ioi; isOpen_tgt := isOpen_filletTgt
  toRaw p := (p.1, filletH p.1 - p.2); invRaw q := (q.1, filletH q.1 - q.2)
  contDiffOn_toRaw := contDiffOn_fst.prodMk ((contDiffOn_filletH.comp contDiffOn_fst fun _ h ↦ h.1.1).sub contDiffOn_snd)
  contDiffOn_invRaw := contDiffOn_fst.prodMk ((contDiffOn_filletH.comp contDiffOn_fst fun _ h ↦ h.1.1).sub contDiffOn_snd)
  mapsTo p hp hts := by
    have hp2 : 0 < p.2 := hp.2
    have hle := (le_filletH_iff hp.1.1).mpr (hts.2.2.1 (by linarith [tjL_pos, hp.1.1]))
    exact ⟨⟨hp.1, by dsimp only; linarith⟩, by dsimp only; linarith⟩
  invMapsTo q hq h0 := by
    have hlt := filletH_lt_two_tjL hq.1.1; have hq2 : q.2 < filletH q.1 := hq.2
    refine ⟨⟨hq.1, by change 0 < filletH q.1 - q.2; linarith⟩, ⟨by dsimp only; linarith [tjL_pos, hq.1.1], hq.1.2⟩,
      ⟨by dsimp only; linarith, by dsimp only; linarith [tjL_pos]⟩,
      fun _ ↦ (le_filletH_iff hq.1.1).mp (by dsimp only; linarith), fun h ↦ by dsimp only at h; linarith [tjL_pos, hq.1.1]⟩
  leftInv _ _ _ := Prod.ext rfl (by ring); rightInv _ _ _ := Prod.ext rfl (by ring)

private def specRV : TJChartSpec where
  src := Ioi 0 ×ˢ Ioo tjL (2 * tjL + 1); tgt := {q : ℝ × ℝ | q.1 ∈ Ioo tjL (2 * tjL + 1) ∧ q.2 < filletH q.1}
  isOpen_src := isOpen_Ioi.prod isOpen_Ioo; isOpen_tgt := isOpen_filletTgt
  toRaw p := (p.2, filletH p.2 - p.1); invRaw q := (filletH q.1 - q.2, q.1)
  contDiffOn_toRaw := contDiffOn_snd.prodMk ((contDiffOn_filletH.comp contDiffOn_snd fun _ h ↦ h.2.1).sub contDiffOn_fst)
  contDiffOn_invRaw := ((contDiffOn_filletH.comp contDiffOn_fst fun _ h ↦ h.1.1).sub contDiffOn_snd).prodMk contDiffOn_fst
  mapsTo p hp hts := by
    have hp1 : 0 < p.1 := hp.1; have hle := hts.2.2.1 hp1.le; rw [add_comm] at hle
    exact ⟨⟨hp.2, by dsimp only; linarith⟩, by dsimp only; linarith [(le_filletH_iff hp.2.1).mpr hle]⟩
  invMapsTo q hq h0 := by
    have hlt := filletH_lt_two_tjL hq.1.1; have hq2 : q.2 < filletH q.1 := hq.2
    refine ⟨⟨by change 0 < filletH q.1 - q.2; linarith, hq.1⟩, ⟨by dsimp only; linarith [tjL_pos], by dsimp only; linarith [tjL_pos]⟩,
      ⟨by dsimp only; linarith [tjL_pos, hq.1.1], hq.1.2⟩,
      fun _ ↦ by dsimp only; rw [add_comm]; exact (le_filletH_iff hq.1.1).mp (by linarith),
      fun h ↦ by dsimp only at h; linarith⟩
  leftInv _ _ _ := Prod.ext (by ring) rfl; rightInv _ _ _ := Prod.ext rfl (by ring)

private def allTJSpecs : Set TJChartSpec := {specInt, specBot, specRH, specRV, specRH.reflectX, specRV.reflectX}

private lemma exists_spec_mem (w : TJunction2D) : ∃ S ∈ allTJSpecs, w.1 ∈ S.src := by
  by_cases hi : w.1 ∈ tjIntSet; · exact ⟨specInt, by simp [allTJSpecs], hi⟩
  by_cases hy : w.1.2 < tjL; · exact ⟨specBot, by simp [allTJSpecs], w.2.1, hy⟩
  have hyL : tjL ≤ w.1.2 := not_lt.mp hy; have hy0 : 0 < w.1.2 := lt_of_lt_of_le tjL_pos hyL
  by_cases hx0 : 0 ≤ w.1.1
  · by_cases hxL : tjL < w.1.1; · exact ⟨specRH, by simp [allTJSpecs], ⟨hxL, w.2.1.2⟩, hy0⟩
    have hxPos : 0 < w.1.1 := by
      by_contra hle; have h0 : w.1.1 = 0 := le_antisymm (not_lt.mp hle) hx0
      have hlt : tjC0 < expNegInvGlue (2 * tjL) := expNegInvGlue_lt_of_lt (by linarith [tjL_pos]) (by linarith [tjL_pos])
      exact hi ⟨w.2.1, ⟨hy0, w.2.2.1.2⟩, fun _ ↦ by rw [h0, sub_zero]; linarith [expNegInvGlue.nonneg (2 * tjL - w.1.2)],
        fun _ ↦ by rw [h0, add_zero]; linarith [expNegInvGlue.nonneg (2 * tjL - w.1.2)]⟩
    have hyGt : tjL < w.1.2 := by
      by_contra hle; have hyl : w.1.2 = tjL := le_antisymm (not_lt.mp hle) hyL
      have hge1 : tjC0 ≤ expNegInvGlue (2 * tjL - w.1.1) := expNegInvGlue.monotone (by linarith [not_lt.mp hxL])
      have hge2 : tjC0 ≤ expNegInvGlue (2 * tjL - w.1.2) := by rw [hyl, show 2 * tjL - tjL = tjL by ring]; rfl
      exact hi ⟨w.2.1, ⟨hy0, w.2.2.1.2⟩, fun _ ↦ by linarith [tjC0_pos], fun h ↦ by linarith [hxPos]⟩
    exact ⟨specRV, by simp [allTJSpecs], hxPos, ⟨hyGt, w.2.2.1.2⟩⟩
  · have hxNeg : w.1.1 < 0 := lt_of_not_ge hx0
    by_cases hxL : w.1.1 < -tjL; · exact ⟨specRH.reflectX, by simp [allTJSpecs], ⟨by linarith, by linarith [w.2.1.1]⟩, hy0⟩
    have hyGt : tjL < w.1.2 := by
      by_contra hle; have hyl : w.1.2 = tjL := le_antisymm (not_lt.mp hle) hyL
      have hge1 : tjC0 ≤ expNegInvGlue (2 * tjL + w.1.1) := expNegInvGlue.monotone (by linarith [not_lt.mp hxL])
      have hge2 : tjC0 ≤ expNegInvGlue (2 * tjL - w.1.2) := by rw [hyl, show 2 * tjL - tjL = tjL by ring]; rfl
      exact hi ⟨w.2.1, ⟨hy0, w.2.2.1.2⟩, fun h ↦ by linarith [hxNeg], fun _ ↦ by linarith [tjC0_pos]⟩
    exact ⟨specRV.reflectX, by simp [allTJSpecs], by change 0 < -w.1.1 ∧ _; exact ⟨by linarith, hyGt, w.2.2.1.2⟩⟩

instance TJunction2D.instChartedSpace : ChartedSpace M2 TJunction2D where
  atlas := {e | ∃ S ∈ allTJSpecs, e = S.toChart}
  chartAt w := (exists_spec_mem w).choose.toChart
  mem_chart_source w := (exists_spec_mem w).choose_spec.2
  chart_mem_atlas w := ⟨_, (exists_spec_mem w).choose_spec.1, rfl⟩

instance TJunction2D.instIsManifold : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ TJunction2D := by
  let J := (𝓡 1).prod (𝓡∂ 1)
  refine isManifold_of_contDiffOn J ∞ TJunction2D ?_
  rintro _ _ ⟨S₁, _, rfl⟩ ⟨S₂, _, rfl⟩
  let g : E2 → E2 := fun q ↦ packE2 (S₂.toRaw (S₁.invRaw (unpackE2 q)))
  have hdom : J.symm ⁻¹' (S₁.toChart.symm.trans S₂.toChart).source ∩ range J = J '' (S₁.toChart.symm.trans S₂.toChart).source := by
    ext q; constructor
    · rintro ⟨hq, m, rfl⟩; exact ⟨m, by rwa [mem_preimage, J.left_inv] at hq, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨by rw [mem_preimage, J.left_inv]; exact hm, m, rfl⟩
  rw [hdom]
  have hsub : J '' (S₁.toChart.symm.trans S₂.toChart).source ⊆ {q : E2 | unpackE2 q ∈ S₁.tgt ∧ S₁.invRaw (unpackE2 q) ∈ S₂.src} := by
    rintro _ ⟨m, hm, rfl⟩; have hm1 : unpackM2 m ∈ S₁.tgt := hm.1
    exact ⟨hm1, by change S₁.invRaw (unpackM2 m) ∈ S₂.src; rw [← S₁.invPt_val_of_mem hm1]; exact hm.2⟩
  have hg : ContDiffOn ℝ ∞ g {q : E2 | unpackE2 q ∈ S₁.tgt ∧ S₁.invRaw (unpackE2 q) ∈ S₂.src} :=
    contDiff_packE2.comp_contDiffOn (S₂.contDiffOn_toRaw.comp (S₁.contDiffOn_invRaw.comp contDiff_unpackE2.contDiffOn fun _ h ↦ h.1) fun _ h ↦ h.2)
  refine (hg.mono hsub).congr ?_
  rintro _ ⟨m, hm, rfl⟩; have hm1 : unpackM2 m ∈ S₁.tgt := hm.1
  have hinv := S₁.invPt_val_of_mem hm1; have h2 : S₁.invRaw (unpackM2 m) ∈ S₂.src := hinv ▸ hm.2
  have hts : S₁.invRaw (unpackM2 m) ∈ tjSet := (S₁.invMapsTo _ hm1 m.2.2).2
  change J (S₂.toChart (S₁.toChart.symm (J.symm (J m)))) = packE2 (S₂.toRaw (S₁.invRaw (unpackE2 (J m))))
  rw [J.left_inv m]; change J (packM2 (S₂.toRaw (S₁.invPt m).1).1 (S₂.toRaw (S₁.invPt m).1).2) = _
  rw [hinv, model_packM2_of_nonneg (S₂.mapsTo _ h2 hts).2]; rfl

lemma TJunction2D.contMDiff_val : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ (Subtype.val : TJunction2D → ℝ × ℝ) := by
  intro w; rw [contMDiffAt_iff]; refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let S := (exists_spec_mem w).choose; have hS : w.1 ∈ S.src := (exists_spec_mem w).choose_spec.2
  have h1 := S.mapsTo w.1 hS w.2; let J := (𝓡 1).prod (𝓡∂ 1)
  have hmem : unpackE2 (J (S.toChart w)) ∈ S.tgt := by
    change unpackE2 (J (packM2 (S.toRaw w.1).1 (S.toRaw w.1).2)) ∈ S.tgt; rw [model_packM2_of_nonneg h1.2]; exact h1.1
  have hcd : ContDiffWithinAt ℝ ∞ (fun q : E2 ↦ S.invRaw (unpackE2 q)) (range J) (J (S.toChart w)) :=
    ((S.contDiffOn_invRaw.comp contDiff_unpackE2.contDiffOn fun _ h ↦ h).contDiffAt
      ((S.isOpen_tgt.preimage contDiff_unpackE2.continuous).mem_nhds hmem)).contDiffWithinAt
  refine hcd.congr_of_eventuallyEq (Filter.eventually_of_mem (inter_mem (nhdsWithin_le_nhds
    ((S.isOpen_tgt.preimage contDiff_unpackE2.continuous).mem_nhds hmem)) self_mem_nhdsWithin) ?_) ?_
  · rintro q ⟨hqT, ⟨m, rfl⟩⟩; have hm : unpackM2 m ∈ S.tgt := hqT
    change (S.invPt (J.symm (J m))).1 = S.invRaw (unpackE2 (J m)); rw [J.left_inv m]; exact S.invPt_val_of_mem hm
  · change (S.invPt (J.symm (J (S.toChart w)))).1 = S.invRaw (unpackE2 (J (S.toChart w)))
    rw [J.left_inv]; exact S.invPt_val_of_mem hmem

/-- A map into `TJunction2D` is `C^∞` at `x` iff its underlying `ℝ × ℝ`-valued map is `C^∞` at `x`. -/
lemma TJunction2D.contMDiffAt_iff_val {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → TJunction2D} {x : X} :
    ContMDiffAt I ((𝓡 1).prod (𝓡∂ 1)) ∞ f x ↔ ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ (fun z ↦ (f z).1) x := by
  refine ⟨fun hf ↦ (TJunction2D.contMDiff_val (f x)).comp x hf, fun hf ↦ ?_⟩
  let J := (𝓡 1).prod (𝓡∂ 1); let S := (exists_spec_mem (f x)).choose
  have hS : (f x).1 ∈ S.src := (exists_spec_mem (f x)).choose_spec.2
  have hcont : ContinuousAt f x := (Topology.IsInducing.mk (f := (Subtype.val : TJunction2D → ℝ × ℝ)) rfl).continuousAt_iff.mpr hf.continuousAt
  rw [contMDiffAt_iff]; refine ⟨hcont, ?_⟩
  have hcdVal : ContDiffWithinAt ℝ ∞ (fun z ↦ (f ((extChartAt I x).symm z)).1) (range I) (extChartAt I x x) := by
    have h1 := (contMDiffAt_iff.mp hf).2; simpa [extChartAt, Function.comp_def, chartAt_self_eq] using h1
  have hmap_x : (f ((extChartAt I x).symm (extChartAt I x x))).1 = (f x).1 := by rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hcomp : ContDiffWithinAt ℝ ∞ (fun z ↦ packE2 (S.toRaw (f ((extChartAt I x).symm z)).1)) (range I) (extChartAt I x x) :=
    ((contDiff_packE2.comp_contDiffOn S.contDiffOn_toRaw).contDiffAt (S.isOpen_src.mem_nhds (hmap_x ▸ hS))).comp_contDiffWithinAt _ hcdVal
  have hnhds : ∀ᶠ z in 𝓝[range I] (extChartAt I x x), (f ((extChartAt I x).symm z)).1 ∈ S.src := by
    have hcs : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x x) :=
      (continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)
    have hcf : ContinuousAt (fun y : X ↦ (f y).1) ((extChartAt I x).symm (extChartAt I x x)) := by
      rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]; exact hf.continuousAt
    exact (hcf.continuousWithinAt.comp hcs (mapsTo_univ _ _)).preimage_mem_nhdsWithin
      (S.isOpen_src.mem_nhds (by change (f ((extChartAt I x).symm (extChartAt I x x))).1 ∈ S.src; rw [hmap_x]; exact hS))
  refine hcomp.congr_of_eventuallyEq (hnhds.mono fun z hz ↦ ?_) ?_
  · change J (S.toChart (f ((extChartAt I x).symm z))) = packE2 (S.toRaw (f ((extChartAt I x).symm z)).1)
    exact model_packM2_of_nonneg (S.mapsTo _ hz (f _).2).2
  · change J (S.toChart (f ((extChartAt I x).symm (extChartAt I x x)))) = packE2 (S.toRaw (f ((extChartAt I x).symm (extChartAt I x x))).1)
    exact model_packM2_of_nonneg (S.mapsTo _ (hmap_x ▸ hS) (f _).2).2

/-- Boundary characterization of `TJunction2D`: bottom edge `y = 0`, top-right concave curve,
or top-left concave curve. -/
lemma TJunction2D.mem_boundary_iff (w : TJunction2D) :
    w ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary TJunction2D ↔
      w.1.2 = 0 ∨
      (0 ≤ w.1.1 ∧ expNegInvGlue (2 * tjL - w.1.1) + expNegInvGlue (2 * tjL - w.1.2) = tjC0) ∨
      (w.1.1 ≤ 0 ∧ expNegInvGlue (2 * tjL + w.1.1) + expNegInvGlue (2 * tjL - w.1.2) = tjC0) := by
  let J := (𝓡 1).prod (𝓡∂ 1)
  have hiff : ∀ S ∈ allTJSpecs, ∀ (hw : w.1 ∈ S.src), w ∈ J.boundary TJunction2D ↔ (S.toRaw w.1).2 = 0 := fun S hS hw ↦ by
    change J.IsBoundaryPoint w ↔ _
    rw [isBoundaryPoint_iff_chart_snd_eq_zero (show S.toChart ∈ atlas M2 TJunction2D from ⟨S, hS, rfl⟩) hw]
    change mkHalfClamped (S.toRaw w.1).2 = 0 ↔ _
    refine ⟨fun h ↦ by have h0 := congrArg (fun t : EuclideanHalfSpace 1 ↦ t.1 0) h; rw [mkHalfClamped_val_zero, max_eq_left (S.mapsTo w.1 hw w.2).2] at h0; exact h0,
      fun h ↦ by ext i; rw [Subsingleton.elim i 0, mkHalfClamped_val_zero, h, max_self]; rfl⟩
  obtain ⟨S, hS, hw⟩ := exists_spec_mem w; rw [hiff S hS hw]
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h ↦ absurd h hw.2.1.1.ne', fun | Or.inl h => absurd h hw.2.1.1.ne' | Or.inr (Or.inl ⟨hx, h⟩) => absurd h (hw.2.2.1 hx).ne' | Or.inr (Or.inr ⟨hx, h⟩) => absurd h (hw.2.2.2 hx).ne'⟩
  · have hyLt : w.1.2 < tjL := hw.2
    have hs : ∀ a : ℝ, tjC0 < expNegInvGlue a + expNegInvGlue (2 * tjL - w.1.2) := fun a ↦
      lt_of_lt_of_le (expNegInvGlue_lt_of_lt (by linarith [tjL_pos]) (by linarith)) (le_add_of_nonneg_left (expNegInvGlue.nonneg a))
    exact ⟨Or.inl, fun | Or.inl h => h | Or.inr (Or.inl ⟨_, h⟩) => by linarith [hs (2 * tjL - w.1.1)] | Or.inr (Or.inr ⟨_, h⟩) => by linarith [hs (2 * tjL + w.1.1)]⟩
  · change filletH w.1.1 - w.1.2 = 0 ↔ _; rw [sub_eq_zero, eq_comm, eq_filletH_iff hw.1.1]
    exact ⟨fun h ↦ Or.inr (Or.inl ⟨(lt_trans tjL_pos hw.1.1).le, h⟩), fun | Or.inl h => absurd h hw.2.ne' | Or.inr (Or.inl ⟨_, h⟩) => h | Or.inr (Or.inr ⟨hx, _⟩) => by linarith [tjL_pos, hw.1.1]⟩
  · have hxPos : 0 < w.1.1 := hw.1
    change filletH w.1.2 - w.1.1 = 0 ↔ _; rw [sub_eq_zero, eq_comm, eq_filletH_iff hw.2.1, add_comm]
    exact ⟨fun h ↦ Or.inr (Or.inl ⟨hxPos.le, h⟩), fun | Or.inl h => by linarith [tjL_pos, hw.2.1] | Or.inr (Or.inl ⟨_, h⟩) => h | Or.inr (Or.inr ⟨hx, _⟩) => by linarith⟩
  · change filletH (-w.1.1) - w.1.2 = 0 ↔ _; rw [sub_eq_zero, eq_comm, eq_filletH_iff hw.1.1, show 2 * tjL - -w.1.1 = 2 * tjL + w.1.1 by ring]
    exact ⟨fun h ↦ Or.inr (Or.inr ⟨by linarith [tjL_pos, hw.1.1], h⟩), fun | Or.inl h => absurd h hw.2.ne' | Or.inr (Or.inl ⟨hx, _⟩) => by linarith [tjL_pos, hw.1.1] | Or.inr (Or.inr ⟨_, h⟩) => h⟩
  · have hxNeg : w.1.1 < 0 := by have : 0 < -w.1.1 := hw.1; linarith
    change filletH w.1.2 - (-w.1.1) = 0 ↔ _; rw [sub_eq_zero, eq_comm, eq_filletH_iff hw.2.1, add_comm, show 2 * tjL - -w.1.1 = 2 * tjL + w.1.1 by ring]
    exact ⟨fun h ↦ Or.inr (Or.inr ⟨hxNeg.le, h⟩), fun | Or.inl h => by linarith [tjL_pos, hw.2.1] | Or.inr (Or.inl ⟨hx, _⟩) => by linarith | Or.inr (Or.inr ⟨_, h⟩) => h⟩

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
