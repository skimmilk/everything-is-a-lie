/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.SardCore

/-!
# Sard's Theorem in Finite-Dimensional Euclidean Spaces

This file completes Milnor's inductive proof of Sard's theorem for `C^∞` maps
`f : U → ℝ^n` (`U ⊆ ℝ^m` open) on top of `SardCore.lean`:
- `sard_criticalValues_measure_zero` (open domain `U ⊆ EuclideanSpace ℝ (Fin m)`),
- `sard_criticalValues_measure_zero_univ` (global `C^∞` map `ℝ^m → ℝ^n`),
- `easy_sard_measure_zero` (`m < n`),
- `fixed_dim_sard_measure_zero` (`m = n`),
- `dense_setOf_isRegularValueOn` and `dense_setOf_isRegularValue`,
- concrete sanity check `normSq_regularValue_one`.
-/

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace SymmetryPhysics.Topology.GeometricBordism.Transversality

open SardInternal

/-! ### 1. Milnor's inductive proof of Sard's theorem on `Fin m → ℝ` -/

private theorem sard_pi :
    ∀ (m n : ℕ) {f : (Fin m → ℝ) → (Fin n → ℝ)} {U : Set (Fin m → ℝ)},
      IsOpen U → ContDiffOn ℝ ∞ f U → volume (f '' criticalSetOn f U) = 0
  | 0, 0, f, U, _, _ => by
      have hemp : criticalSetOn f U = ∅ := by
        ext x; simp only [criticalSetOn, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_and, not_not]; exact fun _ y => ⟨0, Subsingleton.elim _ _⟩
      simp [hemp]
  | 0, n + 1, f, U, _, _ =>
      measure_mono_null (fun _ ⟨x, _, hx⟩ => by rw [← hx, Subsingleton.elim x 0]; rfl)
        (measure_singleton (f 0))
  | m + 1, 0, f, U, _, _ => by
      have hemp : criticalSetOn f U = ∅ := by
        ext x; simp only [criticalSetOn, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
          not_and, not_not]; exact fun _ y => ⟨0, Subsingleton.elim _ _⟩
      simp [hemp]
  | m + 1, n + 1, f, U, hU, hf => by
      have hStep1 : volume (f '' (criticalSetOn f U \ higherCritSet f U 1)) = 0 := by
        refine measure_image_eq_zero_of_local fun x hx => ?_
        have hfd_ne : fderiv ℝ f x ≠ 0 := fun h0 => hx.2 ⟨hx.1.1, fun j hj1 hjle => by
          have : j = 1 := by omega
          subst this; exact (iteratedFDeriv_one_eq_zero_iff f x).mpr h0⟩
        obtain ⟨i, j, hij⟩ : ∃ (i : Fin (m + 1)) (j : Fin (n + 1)),
            (fderiv ℝ f x (Pi.single i 1)) j ≠ 0 := by
          by_contra hall; push Not at hall; apply hfd_ne; ext v j
          rw [pi_eq_sum_single v, map_sum]; simp [Finset.sum_apply, hall]
        let w : (Fin (m + 1) → ℝ) → ℝ := projCLM j ∘ f
        have hw : ContDiffOn ℝ ∞ w U := (projCLM j).contDiff.comp_contDiffOn hf
        have hwi : fderiv ℝ w x (Pi.single i 1) ≠ 0 := by
          have hd := (hf.contDiffAt (hU.mem_nhds hx.1.1)).differentiableAt (by simp)
          rw [((projCLM j).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]; exact hij
        obtain ⟨φ, hxφ, hφU, hφ_eq, hφ_symm⟩ :=
          exists_smooth_localDiffeo hU (contDiffOn_coordReplace i hw) hx.1.1
            (coordReplace_fderiv_injective i hU hw hx.1.1 hwi)
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp φ.open_source x hxφ
        let K := Metric.closedBall x (r / 2)
        have hK_sub : K ⊆ φ.source :=
          (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
        refine ⟨Metric.ball x (r / 2), Metric.isOpen_ball, Metric.mem_ball_self (half_pos hr_pos), ?_⟩
        refine measure_mono_null (image_mono (t := criticalSetOn f U ∩ K) fun z hz =>
          ⟨hz.1.1, Metric.ball_subset_closedBall hz.2⟩) ?_
        let S : Set (Fin (n + 1) → ℝ) := f '' (criticalSetOn f U ∩ K)
        change volume S = 0
        have hS_compact : IsCompact S :=
          (isCompact_criticalSetOn_inter hU hf (isCompact_closedBall x (r / 2))
            (hK_sub.trans hφU)).image_of_continuousOn
            (hf.continuousOn.mono (inter_subset_right.trans (hK_sub.trans hφU)))
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
        have hS_meas : MeasurableSet (e '' S) := e.measurableSet_image.mpr hS_compact.measurableSet
        have he_pre : volume S = volume (e '' S) := by
          rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j).measure_preimage
            hS_meas.nullMeasurableSet, e.preimage_image]
        rw [he_pre]
        change (volume.prod volume) (e '' S) = 0
        rw [Measure.prod_apply hS_meas, lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_meas)]
        refine Filter.Eventually.of_forall fun t => ?_
        let g : (Fin (m + 1) → ℝ) → (Fin (n + 1) → ℝ) := f ∘ φ.symm
        have hg_j : ∀ y ∈ φ.target, g y j = y i := fun y hy => by
          have h1 := congrFun (hφ_eq (φ.symm y) (φ.map_target hy)) i
          rw [φ.right_inv hy] at h1; simpa [g, coordReplace, w, projCLM] using h1.symm
        let Wt : Set (Fin m → ℝ) := insertAt i t ⁻¹' φ.target
        have hWt_open : IsOpen Wt := φ.open_target.preimage (contDiff_insertAt i t).continuous
        let gt : (Fin m → ℝ) → (Fin n → ℝ) := fun u k => g (insertAt i t u) (j.succAbove k)
        have hgt_smooth : ContDiffOn ℝ ∞ gt Wt := by
          have hg_smooth : ContDiffOn ℝ ∞ g φ.target :=
            hf.comp hφ_symm fun y hy => hφU (φ.map_target hy)
          rw [contDiffOn_pi]; intro k
          exact (projCLM (j.succAbove k)).contDiff.comp_contDiffOn
            (hg_smooth.comp (contDiff_insertAt i t).contDiffOn (mapsTo_preimage _ _))
        have hslice : Prod.mk t ⁻¹' (e '' S) ⊆ gt '' criticalSetOn gt Wt := by
          intro v hv
          rcases hv with ⟨_, ⟨z', ⟨⟨hz'U, hz'crit⟩, hz'K⟩, rfl⟩, hze⟩
          have hz'φ : z' ∈ φ.source := hK_sub hz'K
          let y := φ z'; have hy_tgt : y ∈ φ.target := φ.map_source hz'φ
          have hgy : g y = f z' := by simp [g, y, φ.left_inv hz'φ]
          have hyi : y i = t := by
            have hfst : f z' j = t := congrArg Prod.fst hze
            rw [← hg_j y hy_tgt, hgy, hfst]
          let u : Fin m → ℝ := fun l => y (i.succAbove l)
          have hins_u : insertAt i t u = y := by
            rw [insertAt_eq_insertNth]; ext k
            refine i.succAboveCases ?_ ?_ k
            · simpa using hyi.symm
            · intro l; simp [u]
          have huWt : u ∈ Wt := by simp [Wt, hins_u, hy_tgt]
          have hgtu : gt u = v := by
            ext k
            have hsnd : f z' (j.succAbove k) = v k := congrFun (congrArg Prod.snd hze) k
            simpa [gt, hins_u, hgy] using hsnd
          refine ⟨u, ⟨huWt, fun hsurj_gt => hz'crit ?_⟩, hgtu⟩
          have hdg : DifferentiableAt ℝ g y := by
            have h1 : DifferentiableAt ℝ f (φ.symm y) := by
              rw [show φ.symm y = z' from φ.left_inv hz'φ]
              exact (hf.contDiffAt (hU.mem_nhds (hφU hz'φ))).differentiableAt (by simp)
            have h2 := (hφ_symm.contDiffAt (φ.open_target.mem_nhds hy_tgt)).differentiableAt (by simp)
            exact h1.comp y h2
          have hdφ : DifferentiableAt ℝ φ z' :=
            (((contDiffOn_coordReplace i hw).contDiffAt (hU.mem_nhds hz'U)).differentiableAt
              (by simp)).congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hz'φ) hφ_eq)
          have hcomp_j : (fun y' => g y' j) =ᶠ[𝓝 y] (fun y' => y' i) :=
            Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds hy_tgt) hg_j
          have hdg_proj : (projCLM j).comp (fderiv ℝ g y) = projCLM i :=
            (((projCLM j).hasFDerivAt.comp y hdg.hasFDerivAt).congr_of_eventuallyEq
              hcomp_j.symm).unique (projCLM i).hasFDerivAt
          have hsurj_g : Surjective (fderiv ℝ g y) := fun q => by
            let dgi := fderiv ℝ g y (Pi.single i 1)
            have hdgi_j : dgi j = 1 := by
              simpa [dgi, projCLM] using congrArg (fun L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ =>
                L (Pi.single i 1)) hdg_proj
            obtain ⟨du, hdu⟩ := hsurj_gt fun k => (q - q j • dgi) (j.succAbove k)
            have hgt_fd : ∀ k, (fderiv ℝ gt u du) k =
                (fderiv ℝ g y (insertZeroCLM i du)) (j.succAbove k) := fun k => by
              have hdgk : HasFDerivAt (projCLM (j.succAbove k) ∘ g)
                  ((projCLM (j.succAbove k)).comp (fderiv ℝ g y)) (insertAt i t u) := by
                rw [hins_u]
                exact (projCLM (j.succAbove k)).hasFDerivAt.comp y hdg.hasFDerivAt
              have h1 := hdgk.comp u (hasFDerivAt_insertAt i t u)
              have h2 := (projCLM k).hasFDerivAt.comp u
                ((hgt_smooth.contDiffAt (hWt_open.mem_nhds huWt)).differentiableAt (by simp)).hasFDerivAt
              simpa [projCLM] using congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L du) (h2.unique h1)
            have hdg_ins : (fderiv ℝ g y (insertZeroCLM i du)) j = 0 := by
              simpa [projCLM, insertZeroCLM] using congrArg
                (fun L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ => L (insertZeroCLM i du)) hdg_proj
            refine ⟨q j • Pi.single i 1 + insertZeroCLM i du, ?_⟩
            ext k; refine j.succAboveCases ?_ ?_ k
            · simp [dgi, hdgi_j, hdg_ins]
            · intro l; have hl := congrFun hdu l; rw [hgt_fd l] at hl
              simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl,
                Pi.sub_apply, dgi]; ring
          have hchain : fderiv ℝ f z' = (fderiv ℝ g y).comp (fderiv ℝ φ z') :=
            ((hdg.hasFDerivAt.comp z' hdφ.hasFDerivAt).congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (φ.open_source.mem_nhds hz'φ) fun z hz => by
                simp [g, φ.left_inv hz]).symm).fderiv
          have hφ_surj : Surjective (fderiv ℝ φ z') := fun w' => by
            have hd_s := (hφ_symm.contDiffAt (φ.open_target.mem_nhds hy_tgt)).differentiableAt (by simp)
            have h1 := (by simpa [y, φ.left_inv hz'φ] using hdφ.hasFDerivAt :
              HasFDerivAt φ (fderiv ℝ φ z') (φ.symm y)).comp y hd_s.hasFDerivAt
            have heq := (h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
              (φ.open_target.mem_nhds hy_tgt) fun y' hy' => φ.right_inv hy').symm).unique
              (hasFDerivAt_id y)
            exact ⟨fderiv ℝ φ.symm y w', by simpa using congrArg (fun L : _ →L[ℝ] _ => L w') heq⟩
          rw [hchain]; exact hsurj_g.comp hφ_surj
        exact measure_mono_null hslice (sard_pi m n hWt_open hgt_smooth)
      have hStep2 : ∀ r : ℕ, 1 ≤ r →
          volume (f '' (higherCritSet f U r \ higherCritSet f U (r + 1))) = 0 := fun r hr1 => by
        refine measure_image_eq_zero_of_local fun x hx => ?_
        have hne : iteratedFDeriv ℝ (r + 1) f x ≠ 0 := fun h0 => hx.2 ⟨hx.1.1, fun j hj1 hjle =>
          (Nat.lt_or_eq_of_le hjle).elim (fun hlt => hx.1.2 j hj1 (by omega)) (fun h => h ▸ h0)⟩
        have hfd_ne : fderiv ℝ (iteratedFDeriv ℝ r f) x ≠ 0 := fun h0 => hne <| by
          have hval := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f) (n := r)) x
          rw [hval, Function.comp_apply, h0]
          exact LinearIsometryEquiv.map_zero _
        obtain ⟨i, u, j, hij⟩ : ∃ (i : Fin (m + 1)) (u : Fin r → (Fin (m + 1) → ℝ))
            (j : Fin (n + 1)), (fderiv ℝ (iteratedFDeriv ℝ r f) x (Pi.single i 1) u) j ≠ 0 := by
          by_contra hall; push Not at hall; apply hfd_ne; ext v u j
          rw [pi_eq_sum_single v, map_sum]; simp [Finset.sum_apply, hall]
        let eval_uj : ContinuousMultilinearMap ℝ (fun _ : Fin r => Fin (m + 1) → ℝ)
            (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
          (projCLM j).comp (ContinuousMultilinearMap.apply ℝ _ _ u)
        let w : (Fin (m + 1) → ℝ) → ℝ := eval_uj ∘ iteratedFDeriv ℝ r f
        have hw : ContDiffOn ℝ ∞ w U :=
          eval_uj.contDiff.comp_contDiffOn (contDiffOn_iteratedFDeriv hU hf r)
        have hwi : fderiv ℝ w x (Pi.single i 1) ≠ 0 := by
          have hdit := ((contDiffOn_iteratedFDeriv hU hf r).contDiffAt
            (hU.mem_nhds hx.1.1)).differentiableAt (by simp)
          rw [(eval_uj.hasFDerivAt.comp x hdit.hasFDerivAt).fderiv]; exact hij
        obtain ⟨φ, hxφ, hφU, hφ_eq, hφ_symm⟩ :=
          exists_smooth_localDiffeo hU (contDiffOn_coordReplace i hw) hx.1.1
            (coordReplace_fderiv_injective i hU hw hx.1.1 hwi)
        refine ⟨φ.source, φ.open_source, hxφ, ?_⟩
        let W₀ : Set (Fin m → ℝ) := insertAt i 0 ⁻¹' φ.target
        have hW₀_open : IsOpen W₀ := φ.open_target.preimage (contDiff_insertAt i 0).continuous
        let g₀ : (Fin m → ℝ) → (Fin (n + 1) → ℝ) := fun v => f (φ.symm (insertAt i 0 v))
        have hg₀_smooth : ContDiffOn ℝ ∞ g₀ W₀ :=
          hf.comp (hφ_symm.comp (contDiff_insertAt i 0).contDiffOn (mapsTo_preimage _ _))
            fun v hv => hφU (φ.map_target hv)
        have hsub : f '' ((higherCritSet f U r \ higherCritSet f U (r + 1)) ∩ φ.source) ⊆
            g₀ '' criticalSetOn g₀ W₀ := by
          rintro _ ⟨z, ⟨⟨hzCr, _⟩, hzφ⟩, rfl⟩
          have hwz : w z = 0 := by simp [w, hzCr.2 r hr1 le_rfl]
          have hφzi : φ z i = 0 := by
            simpa [coordReplace, hwz] using congrFun (hφ_eq z hzφ) i
          let v : Fin m → ℝ := fun l => φ z (i.succAbove l)
          have hins_v : insertAt i 0 v = φ z := by
            rw [insertAt_eq_insertNth]; ext k
            refine i.succAboveCases ?_ ?_ k
            · simpa using hφzi.symm
            · intro l; simp [v]
          refine ⟨v, ⟨by simp [W₀, hins_v, φ.map_source hzφ], fun hsurj => ?_⟩,
            by simp [g₀, hins_v, φ.left_inv hzφ]⟩
          have hfz0 : fderiv ℝ f z = 0 :=
            (iteratedFDeriv_one_eq_zero_iff f z).mp (hzCr.2 1 le_rfl hr1)
          have hds : HasFDerivAt φ.symm (fderiv ℝ φ.symm (insertAt i 0 v)) (insertAt i 0 v) :=
            ((hφ_symm.contDiffAt (φ.open_target.mem_nhds
              (by simpa [hins_v] using φ.map_source hzφ))).differentiableAt (by simp)).hasFDerivAt
          have hdin : HasFDerivAt (fun v' => φ.symm (insertAt i 0 v'))
              ((fderiv ℝ φ.symm (insertAt i 0 v)).comp (insertZeroCLM i)) v :=
            hds.comp v (hasFDerivAt_insertAt i 0 v)
          have hdf : HasFDerivAt f (fderiv ℝ f z) (φ.symm (insertAt i 0 v)) := by
            rw [hins_v, φ.left_inv hzφ]
            exact (hf.contDiffAt (hU.mem_nhds hzCr.1)).differentiableAt (by simp) |>.hasFDerivAt
          have hdg0 : fderiv ℝ g₀ v = 0 := by
            change fderiv ℝ (f ∘ fun v' => φ.symm (insertAt i 0 v')) v = 0
            rw [(hdf.comp v hdin).fderiv, hfz0, ContinuousLinearMap.zero_comp]
          obtain ⟨dv, hdv⟩ := hsurj (fun _ => 1)
          rw [hdg0] at hdv
          exact zero_ne_one (congrFun hdv 0)
        exact measure_mono_null hsub (sard_pi m (n + 1) hW₀_open hg₀_smooth)
      have hStep3 := measure_image_higherCritSet_eq_zero (Nat.succ_pos n) hU hf
      have hdecomp : criticalSetOn f U ⊆
          (criticalSetOn f U \ higherCritSet f U 1) ∪
          (⋃ r ∈ Finset.Ico 1 (m + 1), higherCritSet f U r \ higherCritSet f U (r + 1)) ∪
          higherCritSet f U (m + 1) := by
        intro x hx
        by_cases h1 : x ∈ higherCritSet f U 1
        · by_cases hm : x ∈ higherCritSet f U (m + 1)
          · exact Or.inr hm
          · left; right
            have : ∀ k, 1 ≤ k → x ∉ higherCritSet f U k →
                ∃ r ∈ Finset.Ico 1 k, x ∈ higherCritSet f U r \ higherCritSet f U (r + 1) := by
              intro k hk hnk
              induction k with
              | zero => omega
              | succ k ih =>
                by_cases hk1 : k = 0
                · subst hk1; exact absurd h1 hnk
                · by_cases hxk : x ∈ higherCritSet f U k
                  · exact ⟨k, Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_self k⟩, hxk, hnk⟩
                  · obtain ⟨r, hr, hxr⟩ := ih (by omega) hxk
                    exact ⟨r, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
                      Nat.lt_succ_of_lt (Finset.mem_Ico.mp hr).2⟩, hxr⟩
            obtain ⟨r, hr, hxr⟩ := this (m + 1) (Nat.succ_pos m) hm
            exact mem_biUnion hr hxr
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
      refine measure_mono_null (image_mono hdecomp) ?_
      rw [image_union, image_union, image_iUnion₂]
      refine measure_union_null (measure_union_null hStep1 ?_) hStep3
      exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun r hr =>
        hStep2 r (Finset.mem_Ico.mp hr).1

/-! ### 2. Sard's theorem on `EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` -/

/-- **Sard's theorem** on an open subset `U ⊆ ℝ^m`: critical values of a `C^∞` map
`f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` on `U` have Lebesgue measure zero. -/
theorem sard_criticalValues_measure_zero {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' criticalSetOn f U) = 0 := by
  let em := EuclideanSpace.equiv (Fin m) ℝ
  let en := EuclideanSpace.equiv (Fin n) ℝ
  let g : (Fin m → ℝ) → (Fin n → ℝ) := fun x => en (f (em.symm x))
  let V : Set (Fin m → ℝ) := em.symm ⁻¹' U
  have hV : IsOpen V := hU.preimage em.symm.continuous
  have hg : ContDiffOn ℝ ∞ g V :=
    en.contDiff.comp_contDiffOn (hf.comp em.symm.contDiff.contDiffOn (mapsTo_preimage _ _))
  have hfd_g : ∀ x ∈ V, fderiv ℝ g x =
      en.toContinuousLinearMap.comp
        ((fderiv ℝ f (em.symm x)).comp em.symm.toContinuousLinearMap) := fun x hxV => by
    have hdf := (hf.contDiffAt (hU.mem_nhds hxV)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun y => en (f y)) (en.toContinuousLinearMap.comp (fderiv ℝ f (em.symm x)))
        (em.symm x) := en.hasFDerivAt.comp (em.symm x) hdf.hasFDerivAt
    exact (h1.comp x em.symm.hasFDerivAt).fderiv
  have himg : WithLp.ofLp '' (f '' criticalSetOn f U) = g '' criticalSetOn g V := by
    ext z; simp only [mem_image, criticalSetOn, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, ⟨hxU, hcrit⟩, rfl⟩, rfl⟩
      have hxV : em x ∈ V := by simpa [V] using hxU
      refine ⟨em x, ⟨hxV, fun hsurj => hcrit fun y => ?_⟩, ?_⟩
      · obtain ⟨v, hv⟩ := hsurj (en y)
        rw [hfd_g (em x) hxV] at hv
        exact ⟨em.symm v, en.injective (by simpa using hv)⟩
      · show en (f (em.symm (em x))) = WithLp.ofLp (f x)
        rw [em.symm_apply_apply]; rfl
    · rintro ⟨x, ⟨hxV, hcrit⟩, rfl⟩
      refine ⟨f (em.symm x), ⟨em.symm x, ⟨hxV, fun hsurj => hcrit ?_⟩, rfl⟩, rfl⟩
      rw [hfd_g x hxV]
      exact en.surjective.comp (hsurj.comp em.symm.surjective)
  have hvol_g : volume (g '' criticalSetOn g V) = 0 := sard_pi m n hV hg
  have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' (g '' criticalSetOn g V) =
      f '' criticalSetOn f U := by
    rw [← himg]
    exact preimage_image_eq _ (WithLp.equiv 2 (Fin n → ℝ)).injective
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    (NullMeasurableSet.of_null hvol_g), hvol_g]

/-- Global **Sard's theorem** for a `C^∞` map `ℝ^m → ℝ^n`. -/
theorem sard_criticalValues_measure_zero_univ {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ ∞ f) :
    volume (f '' criticalSet f) = 0 := by
  simpa [criticalSet, criticalSetOn] using
    sard_criticalValues_measure_zero isOpen_univ hf.contDiffOn

/-- **Easy Sard** (`m < n`): the range of a `C^∞` map `ℝ^m → ℝ^n` has measure zero. -/
theorem easy_sard_measure_zero {m n : ℕ} (hmn : m < n)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ ∞ f) :
    volume (Set.range f) = 0 := by
  have hall : criticalSet f = Set.univ := by
    ext x; simp only [criticalSet, Set.mem_ofPred_eq, mem_univ, iff_true]
    intro hsurj
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simp at hle; omega
  rw [← image_univ, ← hall]
  exact sard_criticalValues_measure_zero_univ hf

/-- **Fixed-dimension Sard** (`m = n`). -/
theorem fixed_dim_sard_measure_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ ∞ f) :
    volume (f '' criticalSet f) = 0 :=
  sard_criticalValues_measure_zero_univ hf

/-- Regular values of any `C^∞` map `f : U → ℝ^n` are dense in `ℝ^n`. -/
theorem dense_setOf_isRegularValueOn {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    Dense {y : EuclideanSpace ℝ (Fin n) | IsRegularValueOn f U y} := by
  rw [dense_iff_inter_open]; intro W hW hWne
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : W ⊆ f '' criticalSetOn f U := fun y hyW => by
    by_contra hnot
    have : y ∈ W ∩ {y | IsRegularValueOn f U y} :=
      ⟨hyW, (isRegularValueOn_iff_not_mem_image f U y).mpr hnot⟩
    rw [hemp] at this; exact this
  exact (hW.measure_pos volume hWne).ne'
    (measure_mono_null hsub (sard_criticalValues_measure_zero hU hf))

/-- Regular values of any global `C^∞` map `ℝ^m → ℝ^n` are dense in `ℝ^n`. -/
theorem dense_setOf_isRegularValue {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ ∞ f) :
    Dense {y : EuclideanSpace ℝ (Fin n) | IsRegularValue f y} := by
  simpa [IsRegularValue, IsRegularValueOn] using
    dense_setOf_isRegularValueOn isOpen_univ hf.contDiffOn

/-! ### 3. Concrete sanity check -/

/-- Sanity check: for `f : ℝ² → ℝ`, `f(x) = ‖x‖²`, `1` is a regular value. -/
theorem normSq_regularValue_one :
    IsRegularValue (fun x : EuclideanSpace ℝ (Fin 2) =>
      WithLp.toLp 2 (fun _ : Fin 1 => ‖x‖ ^ 2)) (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))) := by
  intro x hx y
  have hx1 : ‖x‖ ^ 2 = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hx
  have hnorm_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
  change ∃ a, fderiv ℝ (L ∘ fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2) x a = y
  rw [(L.hasFDerivAt.comp x hnorm_sq).fderiv]
  refine ⟨((y 0) / 2) • x, ?_⟩
  apply PiLp.ext; intro i; fin_cases i
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, hx1, mul_one, smul_eq_mul, L]
  change (2 : ℝ) * (y 0 / 2) = y 0; ring

end SymmetryPhysics.Topology.GeometricBordism.Transversality
