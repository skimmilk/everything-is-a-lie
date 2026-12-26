/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothOneManifoldCore

/-!
# Smooth Arc Extension Across a Chart on 1-Manifolds

Proves `SmoothArc.extend_smoothArc_across_chart`: when a smooth embedded open arc
`γ : (-1/2, T) → M` enters a smooth interval chart `V` (disjoint from `γ((-1/2, 1/2])`) at
`r ≥ 1/2` and stays in `V` up to `T`, `γ` smoothly extends to a `SmoothArc` `γ'` covering both
`γ.carrier` and `V.carrier`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

namespace SmoothArc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  {V₀ : SmoothIntervalChart M}

/-- Continuity of the inverse of a strictly increasing bijection `Ioo r T' → Ioo (-1) 1`. -/
lemma continuousOn_inv_of_strictMono_Ioo {r T' : ℝ} {h hinv : ℝ → ℝ}
    (hh_mono : StrictMonoOn h (Ioi r))
    (hhinv_mem : ∀ u ∈ Ioo (-1 : ℝ) 1, hinv u ∈ Ioo r T')
    (hhinv_right : ∀ u ∈ Ioo (-1 : ℝ) 1, h (hinv u) = u) :
    ContinuousOn hinv (Ioo (-1 : ℝ) 1) := by
  intro u hu
  refine (continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds hu)).mpr ?_
  rw [Metric.continuousAt_iff]; intro ε hε
  let t := hinv u
  have ht : t ∈ Ioo r T' := hhinv_mem u hu
  let tL := max ((r + t) / 2) (t - ε / 2)
  let tR := min ((t + T') / 2) (t + ε / 2)
  have htL : tL ∈ Ioo r T' := ⟨lt_max_of_lt_left (by linarith [ht.1]),
    max_lt (by linarith [ht.1, ht.2]) (by linarith [ht.2])⟩
  have htR : tR ∈ Ioo r T' := ⟨lt_min (by linarith [ht.1, ht.2]) (by linarith [ht.1]),
    min_lt_of_left_lt (by linarith [ht.2])⟩
  have hltL : h tL < u := hhinv_right u hu ▸ hh_mono htL.1 ht.1 (max_lt (by linarith [ht.1]) (by linarith))
  have hltR : u < h tR := hhinv_right u hu ▸ hh_mono ht.1 htR.1 (lt_min (by linarith [ht.2]) (by linarith))
  let δ₁ := min (u - h tL) (h tR - u)
  let δ₂ := min (u - (-1)) (1 - u)
  let δ := min δ₁ δ₂
  have hδ₁ : 0 < δ₁ := lt_min (by linarith) (by linarith)
  have hδ₂ : 0 < δ₂ := lt_min (by linarith [hu.1]) (by linarith [hu.2])
  refine ⟨δ, lt_min hδ₁ hδ₂, fun v hv ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hv ⊢
  have hle1 : δ ≤ δ₁ := min_le_left _ _
  have hle2 : δ ≤ δ₂ := min_le_right _ _
  have hv_mem : v ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [min_le_left (u - (-1)) (1 - u)], by linarith [min_le_right (u - (-1)) (1 - u)]⟩
  have hvL : h tL < v := by linarith [min_le_left (u - h tL) (h tR - u)]
  have hvR : v < h tR := by linarith [min_le_right (u - h tL) (h tR - u)]
  have hgtL : tL < hinv v := by
    by_contra hle; push Not at hle
    exact not_le_of_gt hvL (hhinv_right v hv_mem ▸ hh_mono.monotoneOn (hhinv_mem v hv_mem).1 htL.1 hle)
  have hltR' : hinv v < tR := by
    by_contra hge; push Not at hge
    exact not_le_of_gt hvR (hhinv_right v hv_mem ▸ hh_mono.monotoneOn htR.1 (hhinv_mem v hv_mem).1 hge)
  exact ⟨by linarith [le_max_right ((r + t) / 2) (t - ε / 2)],
    by linarith [min_le_right ((t + T') / 2) (t + ε / 2)]⟩

/-- Strict lower bound `-1 < h t` for a strictly increasing function on `(r, ∞)` tending to `-1` at `r⁺`. -/
lemma neg_one_lt_of_tendsto_nhdsGT {r : ℝ} {h : ℝ → ℝ}
    (hh_mono : StrictMonoOn h (Ioi r)) (hh_tend : Tendsto h (𝓝[>] r) (𝓝 (-1)))
    {t : ℝ} (hrt : r < t) : -1 < h t := by
  have hmid_gt : r < (r + t) / 2 := by linarith
  have hlt : h ((r + t) / 2) < h t := hh_mono hmid_gt hrt (by linarith)
  have hge : -1 ≤ h ((r + t) / 2) := by
    by_contra hlt'; push Not at hlt'
    obtain ⟨s, hs, hs2⟩ := (((tendsto_order.mp hh_tend).1 (h ((r + t) / 2)) hlt').and
      (Ioo_mem_nhdsGT hmid_gt)).exists
    exact not_lt_of_gt hs (hh_mono hs2.1 hmid_gt hs2.2)
  linarith

/-- Smoothly extend a `SmoothArc` across a chart `V` whose intersection with `γ` is `(r, γ.T)`
with `1/2 ≤ r`. -/
theorem extend_smoothArc_across_chart [T2Space M]
    (γ : SmoothArc V₀) (V : SmoothIntervalChart M)
    {r : ℝ} (hr : (1 / 2 : ℝ) ≤ r) (hrT : r < γ.T)
    (hS_eq : {t : ℝ | ∃ ht : t ∈ Ioo (-1 / 2 : ℝ) γ.T, γ.val ⟨t, ht⟩ ∈ (V.carrier : Set M)} = Ioo r γ.T) :
    ∃ γ' : SmoothArc V₀, (γ.carrier : Set M) ⊆ (γ'.carrier : Set M) ∧
      (V.carrier : Set M) ⊆ (γ'.carrier : Set M) := by
  classical
  have hr' : (-1 / 2 : ℝ) < r := by linarith
  have hIoo : ∀ t (ht : t ∈ Ioo r γ.T), γ.val ⟨t, hr'.trans ht.1, ht.2⟩ ∈ (V.carrier : Set M) := fun t ht ↦
    (hS_eq ▸ ht : t ∈ {t : ℝ | ∃ ht : t ∈ Ioo (-1 / 2 : ℝ) γ.T, γ.val ⟨t, ht⟩ ∈ (V.carrier : Set M)}).2
  have hrV : γ.val ⟨r, hr', hrT⟩ ∉ (V.carrier : Set M) := fun h ↦
    lt_irrefl r (hS_eq ▸ ⟨⟨hr', hrT⟩, h⟩ : r ∈ Ioo r γ.T).1
  let p₀ := γ.val ⟨r, hr', hrT⟩
  have hmono_ext : ∀ (V' : SmoothIntervalChart M) (hVeq : V'.carrier = V.carrier)
      (g : ℝ → ℝ)
      (hg : ∀ t (ht : t ∈ Ioo r γ.T), g t = (V'.toDiffeomorph.symm ⟨γ.val ⟨t, hr'.trans ht.1, ht.2⟩, hVeq.symm ▸ hIoo t ht⟩).1)
      (hmono : StrictMonoOn g (Ioo r γ.T)),
      ∃ γ' : SmoothArc V₀, (γ.carrier : Set M) ⊆ (γ'.carrier : Set M) ∧
        (V'.carrier : Set M) ⊆ (γ'.carrier : Set M) := fun V' hVeq g hg hmono ↦ by
    have hrange : ∀ t ∈ Ioo r γ.T, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by rw [hg t ht]; exact (V'.toDiffeomorph.symm _).2
    obtain ⟨hg_diff, hg_deriv⟩ := chart_transition_smooth_deriv_pos γ V' hr'.le le_rfl
      (fun t ht ↦ hVeq.symm ▸ hIoo t ht) hg hmono
    have hInf := sInf_eq_neg_one_of_exit_smooth γ V' hr' hrT le_rfl (hVeq.symm ▸ hrV)
      (fun t ht ↦ hVeq.symm ▸ hIoo t ht) hg hmono
    have hbddB : BddBelow (g '' Ioo r γ.T) := ⟨-1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).1.le⟩
    have hg_tend : Tendsto g (𝓝[>] r) (𝓝 (-1)) := hInf ▸ tendsto_sInf_nhdsGT' hrT hmono hbddB
    have hmid : (r + γ.T) / 2 ∈ Ioo r γ.T := ⟨by linarith, by linarith⟩
    obtain ⟨t₁, t₂, P, h, hrt₁, ht₁₂, ht₂T, ht₂P, hh_diff, hh_deriv, hh_mono, hh_left, hh_right, hh_tend⟩ :=
      smooth_glue_linear hg_diff hg_deriv hmono hg_tend ⟨(r + γ.T) / 2, hmid, (hrange _ hmid).2⟩
    let T' : ℝ := P + 1
    have ht₂T' : t₂ < T' := by dsimp only [T']; linarith
    have hrT' : r < T' := hrt₁.trans (ht₁₂.trans ht₂T')
    have hT'val : h T' = 1 := by rw [hh_right T' ht₂T'.le]; dsimp only [T']; ring
    have hh_mem : ∀ t ∈ Ioo r T', h t ∈ Ioo (-1 : ℝ) 1 := fun t ⟨hrt, htT'⟩ ↦
      ⟨neg_one_lt_of_tendsto_nhdsGT hh_mono hh_tend hrt, hT'val ▸ hh_mono hrt hrT' htT'⟩
    have hh_surj : ∀ u ∈ Ioo (-1 : ℝ) 1, ∃ t ∈ Ioo r T', h t = u := fun u hu ↦ by
      obtain ⟨s₁, hs₁_lt, hs₁⟩ := (((tendsto_order.mp hh_tend).2 u hu.1).and (Ioo_mem_nhdsGT hrT')).exists
      have hcont : ContinuousOn h (Icc s₁ T') := hh_diff.continuousOn.mono fun x hx ↦ hs₁.1.trans_le hx.1
      obtain ⟨t, ht, hht⟩ := intermediate_value_Icc hs₁.2.le hcont ⟨hs₁_lt.le, hT'val ▸ hu.2.le⟩
      have ht_lt : t < T' := lt_of_le_of_ne ht.2 (fun heq ↦ hu.2.ne (hht.symm.trans (heq ▸ hT'val)))
      exact ⟨t, ⟨hs₁.1.trans_le ht.1, ht_lt⟩, hht⟩
    let hinv : ℝ → ℝ := fun u ↦ if hu : u ∈ Ioo (-1 : ℝ) 1 then (hh_surj u hu).choose else r
    have hhinv_mem : ∀ u ∈ Ioo (-1 : ℝ) 1, hinv u ∈ Ioo r T' := fun u hu ↦ by
      simp only [hinv, dif_pos hu]; exact (hh_surj u hu).choose_spec.1
    have hhinv_right : ∀ u ∈ Ioo (-1 : ℝ) 1, h (hinv u) = u := fun u hu ↦ by
      simp only [hinv, dif_pos hu]; exact (hh_surj u hu).choose_spec.2
    have hhinv_diff : ContDiffOn ℝ ∞ hinv (Ioo (-1 : ℝ) 1) :=
      contDiffOn_inv_of_deriv_pos (hh_diff.mono fun _ ht ↦ ht.1) (fun t ht ↦ hh_deriv t ht.1)
        hhinv_mem hhinv_right (continuousOn_inv_of_strictMono_Ioo hh_mono hhinv_mem hhinv_right)
    let γ'Fun : ℝ → M := fun t ↦
      if ht : t ∈ Ioo (-1 / 2 : ℝ) t₁ then γ.val ⟨t, ht.1, ht.2.trans (ht₁₂.trans ht₂T)⟩
      else if ht2 : t ∈ Ioo r T' then V'.val ⟨h t, hh_mem t ht2⟩ else p₀
    have hγ'_tail : ∀ t (ht : t ∈ Ioo r T'), γ'Fun t = V'.val ⟨h t, hh_mem t ht⟩ := fun t ht ↦ by
      by_cases ht1 : t ∈ Ioo (-1 / 2 : ℝ) t₁
      · simp only [γ'Fun, dif_pos ht1]
        have hht : h t = g t := hh_left t ⟨ht.1, ht1.2.le⟩
        have hEq : (⟨h t, hh_mem t ht⟩ : iooOpen (-1) 1) =
            V'.toDiffeomorph.symm ⟨γ.val ⟨t, ht1.1, ht1.2.trans (ht₁₂.trans ht₂T)⟩,
              hVeq.symm ▸ hIoo t ⟨ht.1, ht1.2.trans (ht₁₂.trans ht₂T)⟩⟩ :=
          Subtype.ext (hht.trans (hg t ⟨ht.1, ht1.2.trans (ht₁₂.trans ht₂T)⟩))
        rw [hEq]; unfold SmoothIntervalChart.val; simp
      · simp only [γ'Fun, dif_neg ht1, dif_pos ht]
    have hγ'_inj : InjOn γ'Fun (Ioo (-1 / 2 : ℝ) T') := fun x hx y hy hxy ↦ by
      by_cases hx1 : x < t₁ <;> by_cases hy1 : y < t₁
      · simp only [γ'Fun, dif_pos (show x ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨hx.1, hx1⟩),
          dif_pos (show y ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨hy.1, hy1⟩)] at hxy
        exact congrArg Subtype.val (γ.toDiffeomorph.injective (Subtype.ext hxy))
      · have hyr : r < y := hrt₁.trans_le (not_lt.mp hy1)
        rw [hγ'_tail y ⟨hyr, hy.2⟩] at hxy
        simp only [γ'Fun, dif_pos (show x ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨hx.1, hx1⟩)] at hxy
        have hxV : γ.val ⟨x, hx.1, hx1.trans (ht₁₂.trans ht₂T)⟩ ∈ (V.carrier : Set M) := by
          rw [← hVeq, hxy]; exact (V'.toDiffeomorph _).2
        have hxS : x ∈ Ioo r γ.T := hS_eq ▸ ⟨⟨hx.1, hx1.trans (ht₁₂.trans ht₂T)⟩, hxV⟩
        have hEq := congrArg (fun z : iooOpen (-1) 1 ↦ z.1) (V'.toDiffeomorph.injective
          (Subtype.ext ((hγ'_tail x ⟨hxS.1, hx.2⟩).symm.trans (by
            simp only [γ'Fun, dif_pos (show x ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨hx.1, hx1⟩)]; exact hxy))))
        exact hh_mono.injOn hxS.1 hyr hEq
      · have hxr : r < x := hrt₁.trans_le (not_lt.mp hx1)
        rw [hγ'_tail x ⟨hxr, hx.2⟩] at hxy
        simp only [γ'Fun, dif_pos (show y ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨hy.1, hy1⟩)] at hxy
        have hyV : γ.val ⟨y, hy.1, hy1.trans (ht₁₂.trans ht₂T)⟩ ∈ (V.carrier : Set M) := by
          rw [← hVeq, ← hxy]; exact (V'.toDiffeomorph _).2
        have hyS : y ∈ Ioo r γ.T := hS_eq ▸ ⟨⟨hy.1, hy1.trans (ht₁₂.trans ht₂T)⟩, hyV⟩
        have hEq := congrArg (fun z : iooOpen (-1) 1 ↦ z.1) (V'.toDiffeomorph.injective
          (Subtype.ext (hxy.trans ((by
            simp only [γ'Fun, dif_pos (show y ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨hy.1, hy1⟩)] :
              γ.val ⟨y, hy.1, hy1.trans (ht₁₂.trans ht₂T)⟩ = γ'Fun y).trans (hγ'_tail y ⟨hyS.1, hy.2⟩)))))
        exact hh_mono.injOn hxr hyS.1 hEq
      · have hxr : r < x := hrt₁.trans_le (not_lt.mp hx1)
        have hyr : r < y := hrt₁.trans_le (not_lt.mp hy1)
        rw [hγ'_tail x ⟨hxr, hx.2⟩, hγ'_tail y ⟨hyr, hy.2⟩] at hxy
        exact hh_mono.injOn hxr hyr (congrArg Subtype.val (V'.toDiffeomorph.injective (Subtype.ext hxy)))
    let U₁ : Set M := γ.val '' {t : iooOpen (-1 / 2) γ.T | t.1 < t₁}
    have hU₁_open : IsOpen U₁ := by
      have h1 := γ.carrier.isOpen.isOpenMap_subtype_val _
        (γ.toDiffeomorph.toHomeomorph.isOpenMap {t : iooOpen (-1 / 2) γ.T | t.1 < t₁}
          (isOpen_lt continuous_subtype_val continuous_const))
      convert h1 using 1; ext w; simp only [U₁, SmoothArc.val, mem_image, mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨a, hx, ha, hEq⟩ ↦ ⟨w, hEq ▸ (γ.toDiffeomorph ⟨a, hx⟩).2, ⟨a, hx, ha, Subtype.ext hEq⟩, rfl⟩,
        fun ⟨_, _, ⟨a, hx, ha, hEq⟩, rfl⟩ ↦ ⟨a, hx, ha, congrArg Subtype.val hEq⟩⟩
    let car' : Opens M := ⟨U₁ ∪ (V'.carrier : Set M), hU₁_open.union V'.carrier.isOpen⟩
    have hγ'_maps : ∀ t : iooOpen (-1 / 2) T', γ'Fun t.1 ∈ (car' : Set M) := fun t ↦ by
      by_cases ht1 : t.1 < t₁
      · exact Or.inl ⟨⟨t.1, t.2.1, ht1.trans (ht₁₂.trans ht₂T)⟩, ht1, by
          simp only [γ'Fun, dif_pos (show t.1 ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨t.2.1, ht1⟩)]⟩
      · rw [hγ'_tail t.1 ⟨hrt₁.trans_le (not_lt.mp ht1), t.2.2⟩]; exact Or.inr (V'.toDiffeomorph _).2
    let invFun' : car' → iooOpen (-1 / 2) T' := fun w ↦
      if hw1 : w.1 ∈ U₁ then
        have hwγ : w.1 ∈ γ.carrier := by rcases hw1 with ⟨t, _, ht⟩; exact ht ▸ (γ.toDiffeomorph t).2
        have hlt : (γ.toDiffeomorph.symm ⟨w.1, hwγ⟩).1 < t₁ := by
          rcases hw1 with ⟨t, (ht1 : t.1 < t₁), hEq⟩
          have : (⟨w.1, hwγ⟩ : γ.carrier) = γ.toDiffeomorph t := Subtype.ext hEq.symm
          simpa [this] using ht1
        ⟨(γ.toDiffeomorph.symm ⟨w.1, hwγ⟩).1, (γ.toDiffeomorph.symm ⟨w.1, hwγ⟩).2.1,
          hlt.trans (ht₁₂.trans ht₂T')⟩
      else
        have hwV : w.1 ∈ V'.carrier := w.2.resolve_left hw1
        let u := V'.toDiffeomorph.symm ⟨w.1, hwV⟩
        ⟨hinv u.1, hr'.trans (hhinv_mem u.1 u.2).1, (hhinv_mem u.1 u.2).2⟩
    have hinv_right : ∀ w : car', γ'Fun (invFun' w).1 = w.1 := fun w ↦ by
      dsimp only [invFun']; split_ifs with hw1
      · rcases hw1 with ⟨t, (ht1 : t.1 < t₁), hEq⟩
        have hwγ : w.1 ∈ γ.carrier := hEq ▸ (γ.toDiffeomorph t).2
        have hteq : γ.toDiffeomorph.symm ⟨w.1, hwγ⟩ = t := by
          have : (⟨w.1, hwγ⟩ : γ.carrier) = γ.toDiffeomorph t := Subtype.ext hEq.symm
          simp [this]
        simp only [hteq, γ'Fun, dif_pos (show t.1 ∈ Ioo (-1 / 2 : ℝ) t₁ from ⟨t.2.1, ht1⟩)]; exact hEq
      · have hwV : w.1 ∈ V'.carrier := w.2.resolve_left hw1
        let u := V'.toDiffeomorph.symm ⟨w.1, hwV⟩
        rw [hγ'_tail (hinv u.1) (hhinv_mem u.1 u.2)]
        have hEq : (⟨h (hinv u.1), hh_mem _ (hhinv_mem u.1 u.2)⟩ : iooOpen (-1) 1) = u :=
          Subtype.ext (hhinv_right u.1 u.2)
        rw [hEq]; unfold SmoothIntervalChart.val; simp [u]
    let γ' : SmoothArc V₀ :=
      { T := T', hT := by linarith [hr, hrt₁, ht₁₂, ht₂T']
        carrier := car'
        toDiffeomorph :=
          { toFun := fun t ↦ ⟨γ'Fun t.1, hγ'_maps t⟩
            invFun := invFun'
            left_inv := fun t ↦ Subtype.ext (hγ'_inj (invFun' ⟨γ'Fun t.1, hγ'_maps t⟩).2 t.2 (hinv_right _))
            right_inv := fun w ↦ Subtype.ext (hinv_right w)
            contMDiff_toFun := contMDiff_to_opens_iff.mpr fun t ↦ by
              by_cases ht1 : t.1 < t₁
              · have hAt := γ.contMDiffAt_extFun p₀ ⟨t.2.1, ht1.trans (ht₁₂.trans ht₂T)⟩
                refine (((contMDiffAt_subtype_iff (U := iooOpen (-1 / 2) T') (x := t)).mpr hAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
                filter_upwards [(isOpen_lt continuous_subtype_val continuous_const).mem_nhds ht1] with s (hs : s.1 < t₁)
                have hs1 : s.1 ∈ Ioo (-1 / 2 : ℝ) t₁ := ⟨s.2.1, hs⟩
                change γ'Fun s.1 = γ.extFun p₀ s.1
                rw [γ.extFun_of_mem p₀ ⟨s.2.1, hs.trans (ht₁₂.trans ht₂T)⟩]; simp only [γ'Fun, dif_pos hs1]
              · have htr : r < t.1 := hrt₁.trans_le (not_lt.mp ht1)
                have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (V'.extFun p₀ ∘ h) t.1 :=
                  (V'.contMDiffAt_extFun p₀ (hh_mem t.1 ⟨htr, t.2.2⟩)).comp t.1
                    (hh_diff.contDiffAt (isOpen_Ioi.mem_nhds htr)).contMDiffAt
                refine (((contMDiffAt_subtype_iff (U := iooOpen (-1 / 2) T') (x := t)).mpr hcomp).congr_of_eventuallyEq ?_).contMDiffWithinAt
                filter_upwards [(isOpen_lt continuous_const continuous_subtype_val).mem_nhds htr] with s (hs : r < s.1)
                change γ'Fun s.1 = V'.extFun p₀ (h s.1)
                rw [V'.extFun_of_mem p₀ (hh_mem s.1 ⟨hs, s.2.2⟩), hγ'_tail s.1 ⟨hs, s.2.2⟩]
            contMDiff_invFun := contMDiff_to_opens_iff.mpr fun w ↦ by
              by_cases hw1 : w.1 ∈ U₁
              · have hwγ : w.1 ∈ γ.carrier := by rcases hw1 with ⟨t, _, ht⟩; exact ht ▸ (γ.toDiffeomorph t).2
                refine (((contMDiffAt_subtype_iff (U := car') (x := w)).mpr (γ.contMDiffAt_symmExt hwγ)).congr_of_eventuallyEq ?_).contMDiffWithinAt
                filter_upwards [(hU₁_open.preimage continuous_subtype_val).mem_nhds hw1] with z (hz : z.1 ∈ U₁)
                have hzγ : z.1 ∈ γ.carrier := by rcases hz with ⟨t, _, ht⟩; exact ht ▸ (γ.toDiffeomorph t).2
                change (invFun' z).1 = γ.symmExt z.1
                rw [γ.symmExt_of_mem hzγ]; dsimp only [invFun']; rw [dif_pos hz]
              · have hwV : w.1 ∈ V'.carrier := w.2.resolve_left hw1
                have hcomp : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (hinv ∘ V'.symmExt) w.1 := by
                  have hfw : V'.symmExt w.1 = (V'.toDiffeomorph.symm ⟨w.1, hwV⟩).1 := V'.symmExt_of_mem hwV
                  exact ((hhinv_diff.contDiffAt (isOpen_Ioo.mem_nhds
                    (hfw ▸ (V'.toDiffeomorph.symm ⟨w.1, hwV⟩).2))).contMDiffAt).comp w.1 (V'.contMDiffAt_symmExt hwV)
                refine (((contMDiffAt_subtype_iff (U := car') (x := w)).mpr hcomp).congr_of_eventuallyEq ?_).contMDiffWithinAt
                filter_upwards [(V'.carrier.isOpen.preimage continuous_subtype_val).mem_nhds hwV] with z (hz : z.1 ∈ V'.carrier)
                change (invFun' z).1 = hinv (V'.symmExt z.1)
                rw [V'.symmExt_of_mem hz]
                let u := V'.toDiffeomorph.symm ⟨z.1, hz⟩
                have htarget : γ'Fun (hinv u.1) = z.1 := by
                  rw [hγ'_tail (hinv u.1) (hhinv_mem u.1 u.2)]
                  have hEq : (⟨h (hinv u.1), hh_mem _ (hhinv_mem u.1 u.2)⟩ : iooOpen (-1) 1) = u :=
                    Subtype.ext (hhinv_right u.1 u.2)
                  rw [hEq]; unfold SmoothIntervalChart.val; simp [u]
                exact hγ'_inj (invFun' z).2 ⟨hr'.trans (hhinv_mem u.1 u.2).1, (hhinv_mem u.1 u.2).2⟩
                  ((hinv_right z).trans htarget.symm) }
        agree_V₀ := fun t ht ↦ by
          have ht1 : t ∈ Ioo (-1 / 2 : ℝ) t₁ := ⟨ht.1, ht.2.trans_le (hr.trans hrt₁.le)⟩
          change γ'Fun t = _; simp only [γ'Fun, dif_pos ht1]; exact γ.agree_V₀ t ht
        covers_right_V₀ := fun u hu ↦ by
          have hmem := γ.covers_right_V₀ u hu
          let t := γ.toDiffeomorph.symm ⟨V₀.val ⟨u, by linarith [hu.1], hu.2⟩, hmem⟩
          have htval : γ.val t = V₀.val ⟨u, by linarith [hu.1], hu.2⟩ := by
            unfold SmoothArc.val; simp [t]
          by_cases ht1 : t.1 < t₁
          · exact Or.inl ⟨t, ht1, htval⟩
          · exact Or.inr (hVeq.symm ▸ (htval ▸ hIoo t.1 ⟨hrt₁.trans_le (not_lt.mp ht1), t.2.2⟩)) }
    refine ⟨γ', fun w hw ↦ ?_, fun w hw ↦ Or.inr hw⟩
    let t := γ.toDiffeomorph.symm ⟨w, hw⟩
    have htval : γ.val t = w := by unfold SmoothArc.val; simp [t]
    by_cases ht1 : t.1 < t₁
    · exact Or.inl ⟨t, ht1, htval⟩
    · exact Or.inr (hVeq.symm ▸ (htval ▸ hIoo t.1 ⟨hrt₁.trans_le (not_lt.mp ht1), t.2.2⟩))
  let g0 := V.symmExt ∘ γ.extFun p₀
  obtain ⟨hg0_cont, hg0_inj⟩ := chart_coord_continuousOn_injOn γ V hr'.le le_rfl hIoo p₀
  have hg0_eq : ∀ t (ht : t ∈ Ioo r γ.T),
      g0 t = (V.toDiffeomorph.symm ⟨γ.val ⟨t, hr'.trans ht.1, ht.2⟩, hIoo t ht⟩).1 := fun t ht ↦ by
    dsimp only [g0]; rw [Function.comp_apply, γ.extFun_of_mem p₀ ⟨hr'.trans ht.1, ht.2⟩, V.symmExt_of_mem (hIoo t ht)]
  rcases strictMonoOn_or_strictAntiOn_Ioo' hg0_cont hg0_inj with hmono | hanti
  · exact hmono_ext V rfl g0 hg0_eq hmono
  · exact hmono_ext V.flip rfl (-g0)
      (fun t ht ↦ by simp only [Pi.neg_apply, hg0_eq t ht, SmoothIntervalChart.flip]; rfl)
      (fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy))

end SmoothArc

end SymmetryPhysics.Topology.GeometricBordism
