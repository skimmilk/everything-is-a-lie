/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.BoundaryManifold

/-!
# Half-Space `C^∞` Inverse Function Theorem

Proves the Half-Space `C^∞` Inverse Function Theorem (`halfSpace_localDiffeo`):
if `F : ℝ^d × [0, ∞) → ℝ^d × [0, ∞)` is `C^∞` on `U ∩ halfPosSet d` (`U` open, `(x₀, 0) ∈ U`),
fixes the boundary `F (x, 0) = (x, 0)`, and has strictly positive inward normal derivative at
`(x₀, 0)`, then `F` admits a `C^∞` local inverse `G` on a half-ball `B(x₀, r) × [0, r)`.

The proof constructs a `C^1` odd reflection across the boundary hyperplane `t = 0`, applies
Mathlib's `C^1` inverse function theorem (`ContDiffAt.toOpenPartialHomeomorph`), shows the inverse
preserves the half-space via 1D monotonicity, and bootstraps regularity from `C^1` to `C^∞` on the
half-ball via `contDiffOn_succ_of_fderivWithin` and `contDiffAt_ringInverse`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

section HalfSpaceIFT

variable {d : ℕ}

/-- Ambient product space `ℝ^d × ℝ^1` for the half-space model `(𝓡 d).prod (𝓡∂ 1)`. -/
abbrev HalfProd (d : ℕ) := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)

/-- Continuous linear reflection `(x, t) ↦ (x, -t)` across the boundary hyperplane. -/
private def reflCLM (d : ℕ) : HalfProd d →L[ℝ] HalfProd d :=
  (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _) -
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] private lemma reflCLM_apply (p : HalfProd d) : reflCLM d p = (p.1, -p.2) := by
  ext <;> simp [reflCLM]

/-- Continuous linear projection `(x, t) ↦ (x, 0)`. -/
private def bdyProjCLM (d : ℕ) : HalfProd d →L[ℝ] HalfProd d :=
  (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

@[simp] private lemma bdyProjCLM_apply (p : HalfProd d) : bdyProjCLM d p = (p.1, 0) := by
  ext <;> simp [bdyProjCLM]

/-- Odd reflection of `F` across `t = 0`: `F p` for `t₀ ≥ 0`, `(2x, 0) - F (x, -t)` for `t₀ < 0`. -/
private def oddReflect (F : HalfProd d → HalfProd d) (p : HalfProd d) : HalfProd d :=
  if 0 ≤ p.2 0 then F p else (2 : ℝ) • bdyProjCLM d p - F (reflCLM d p)

private lemma oddReflect_of_nonneg (F : HalfProd d → HalfProd d) {p : HalfProd d} (hp : 0 ≤ p.2 0) :
    oddReflect F p = F p := if_pos hp

private lemma oddReflect_of_neg (F : HalfProd d → HalfProd d) {p : HalfProd d} (hp : p.2 0 < 0) :
    oddReflect F p = (2 : ℝ) • bdyProjCLM d p - F (reflCLM d p) := if_neg (not_le.mpr hp)

private lemma norm_refl_eq (p : HalfProd d) : ‖reflCLM d p‖ = ‖p‖ := by
  simp [Prod.norm_def]

private lemma clm_bijective_of_det_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (h : A.det ≠ 0) : Bijective A := by
  have hunit : IsUnit A.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  rcases hunit with ⟨u, hu⟩
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u.inv y, ?_⟩⟩
  · have h1 : u.val x = u.val y := by simpa [hu] using hxy
    have h2 : (u.inv * u.val) x = (u.inv * u.val) y := congrArg u.inv h1
    rwa [u.inv_val] at h2
  · change A.toLinearMap (u.inv y) = y
    rw [← hu]; change (u.val * u.inv) y = y; rw [u.val_inv]; rfl

private lemma fderivWithin_bdy_tang {F : HalfProd d → HalfProd d} {U : Set (HalfProd d)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ∩ halfPosSet d))
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR_pos : 0 < R)
    (hBox_sub : Metric.ball x₀ R ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R ⊆ U)
    (hF_bdy : ∀ x, ((x, 0) : HalfProd d) ∈ U → F (x, 0) = (x, 0))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ R) (v : EuclideanSpace ℝ (Fin d)) :
    fderivWithin ℝ F (halfPosSet d) (x, 0) (v, 0) = (v, 0) := by
  have hmem : ((x, 0) : HalfProd d) ∈ U ∩ halfPosSet d :=
    ⟨hBox_sub ⟨hx, Metric.mem_ball_self hR_pos⟩, (mem_halfPosSet_iff _).mpr le_rfl⟩
  have hF_fd_eq : fderivWithin ℝ F (U ∩ halfPosSet d) (x, 0) = fderivWithin ℝ F (halfPosSet d) (x, 0) := by
    rw [inter_comm, fderivWithin_inter (hU.mem_nhds hmem.1)]
  have hfd : HasFDerivWithinAt F (fderivWithin ℝ F (halfPosSet d) (x, 0)) (halfPosSet d) (x, 0) := by
    rw [← hF_fd_eq]
    exact ((hF.differentiableOn (by simp) _ hmem).hasFDerivWithinAt).mono_of_mem_nhdsWithin
      (Filter.inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hmem.1)) self_mem_nhdsWithin)
  let γ : ℝ → HalfProd d := fun s ↦ (x, 0) + s • (v, (0 : EuclideanSpace ℝ (Fin 1)))
  have hγ0 : γ 0 = (x, 0) := by simp [γ]
  have hγ_maps : MapsTo γ univ (halfPosSet d) := fun _ _ ↦ by
    rw [mem_halfPosSet_iff]; simp [γ]
  have hγ_d : HasDerivAt γ (v, (0 : EuclideanSpace ℝ (Fin 1))) 0 := by
    have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight (v, (0 : EuclideanSpace ℝ (Fin 1)))).hasFDerivAt.hasDerivAt (x := (0 : ℝ))
    have h' : HasDerivAt (fun s : ℝ ↦ s • (v, (0 : EuclideanSpace ℝ (Fin 1))))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (v, (0 : EuclideanSpace ℝ (Fin 1)))) 1) 0 := h
    have hlin : HasDerivAt (fun s : ℝ ↦ s • (v, (0 : EuclideanSpace ℝ (Fin 1)))) (v, (0 : EuclideanSpace ℝ (Fin 1))) 0 := by
      simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using h'
    exact hlin.const_add (x, 0)
  have hcomp : HasDerivAt (F ∘ γ) (fderivWithin ℝ F (halfPosSet d) (x, 0) (v, 0)) 0 := by
    have h1 := (hγ0 ▸ hfd).comp_hasDerivWithinAt 0 hγ_d.hasDerivWithinAt hγ_maps
    simpa only [hγ0] using h1.hasDerivAt univ_mem
  have hev : (F ∘ γ) =ᶠ[𝓝 (0 : ℝ)] γ := by
    have hcont_line : Continuous (fun s : ℝ ↦ x + s • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0_mem : (0 : ℝ) ∈ (fun s : ℝ ↦ x + s • v) ⁻¹' Metric.ball x₀ R := by simpa using hx
    filter_upwards [(Metric.isOpen_ball.preimage hcont_line).mem_nhds h0_mem] with s hs
    have hγs : γ s = (x + s • v, 0) := by ext <;> simp [γ]
    rw [Function.comp_apply, hγs]
    exact hF_bdy (x + s • v) (hBox_sub ⟨hs, Metric.mem_ball_self hR_pos⟩)
  exact hcomp.unique (hγ_d.congr_of_eventuallyEq hev)

/-- `oddReflect F` is `C^1` on `Box := ball x₀ R ×ˢ ball 0 R`, with Fréchet derivative matching
`fderivWithin ℝ F (halfPosSet d)` on `t₀ ≥ 0`. -/
private lemma contDiffOn_one_oddReflect {F : HalfProd d → HalfProd d} {U : Set (HalfProd d)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F (U ∩ halfPosSet d))
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR_pos : 0 < R)
    (hBox_sub : Metric.ball x₀ R ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R ⊆ U)
    (hF_bdy : ∀ x, ((x, 0) : HalfProd d) ∈ U → F (x, 0) = (x, 0)) :
    let Box := Metric.ball x₀ R ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R
    let D : HalfProd d → (HalfProd d →L[ℝ] HalfProd d) := fun p ↦
      if 0 ≤ p.2 0 then fderivWithin ℝ F (halfPosSet d) p
      else (2 : ℝ) • bdyProjCLM d - (fderivWithin ℝ F (halfPosSet d) (reflCLM d p)).comp (reflCLM d)
    ContDiffOn ℝ 1 (oddReflect F) Box ∧ ContinuousOn D Box ∧
      (∀ p ∈ Box, HasFDerivAt (oddReflect F) (D p) p) := by
  let Box : Set (HalfProd d) := Metric.ball x₀ R ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R
  have hBox_open : IsOpen Box := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hBox_refl : ∀ p ∈ Box, reflCLM d p ∈ Box := fun p ⟨h1, h2⟩ ↦ by
    rw [reflCLM_apply]; exact ⟨h1, by simpa [Metric.mem_ball, dist_zero_right] using h2⟩
  have hUH_uniq : UniqueDiffOn ℝ (U ∩ halfPosSet d) := by
    rw [inter_comm]; exact ((𝓡 d).prod (𝓡∂ 1)).uniqueDiffOn.inter hU
  have hF_fd_eq : ∀ p ∈ U ∩ halfPosSet d,
      fderivWithin ℝ F (U ∩ halfPosSet d) p = fderivWithin ℝ F (halfPosSet d) p := fun p hp ↦ by
    rw [inter_comm, fderivWithin_inter (hU.mem_nhds hp.1)]
  let D : HalfProd d → (HalfProd d →L[ℝ] HalfProd d) := fun p ↦
    if 0 ≤ p.2 0 then fderivWithin ℝ F (halfPosSet d) p
    else (2 : ℝ) • bdyProjCLM d - (fderivWithin ℝ F (halfPosSet d) (reflCLM d p)).comp (reflCLM d)
  have hD_zero : ∀ p ∈ Box, p.2 0 = 0 →
      (2 : ℝ) • bdyProjCLM d - (fderivWithin ℝ F (halfPosSet d) (reflCLM d p)).comp (reflCLM d) =
        fderivWithin ℝ F (halfPosSet d) p := fun p hp hp0 ↦ by
    have hp2 : p.2 = 0 := by rw [eq_smul_unitVec1 p.2, hp0, zero_smul]
    have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2
    have hrefl : reflCLM d p = p := by rw [hp_eq]; simp
    rw [hrefl]
    refine ContinuousLinearMap.ext fun ⟨v, t⟩ ↦ ?_
    have hdecomp : (v, -t) = (2 : ℝ) • (v, (0 : EuclideanSpace ℝ (Fin 1))) - (v, t) := by
      ext <;> simp [two_smul]
    have htang := fderivWithin_bdy_tang hU hF hR_pos hBox_sub hF_bdy hp.1 v
    apply Prod.ext
    · simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
        Pi.smul_apply, bdyProjCLM_apply, ContinuousLinearMap.comp_apply, reflCLM_apply, Prod.fst_sub]
      rw [hdecomp, map_sub, map_smul, hp_eq, htang]; simp [two_smul]
    · simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
        Pi.smul_apply, bdyProjCLM_apply, ContinuousLinearMap.comp_apply, reflCLM_apply, Prod.snd_sub]
      rw [hdecomp, map_sub, map_smul, hp_eq, htang]; simp
  have hD_cont : ContinuousOn D Box := by
    have hfd_cont : ContinuousOn (fun p ↦ fderivWithin ℝ F (halfPosSet d) p) (U ∩ halfPosSet d) :=
      (hF.fderivWithin (m := 0) hUH_uniq (by simp)).continuousOn.congr fun p hp ↦ (hF_fd_eq p hp).symm
    have hpos_cont : ContinuousOn (fun p ↦ fderivWithin ℝ F (halfPosSet d) p)
        (Box ∩ {p : HalfProd d | 0 ≤ p.2 0}) :=
      hfd_cont.mono fun p ⟨hpB, hp0⟩ ↦ ⟨hBox_sub hpB, (mem_halfPosSet_iff p).mpr hp0⟩
    have hneg_cont : ContinuousOn
        (fun p ↦ (2 : ℝ) • bdyProjCLM d -
          (fderivWithin ℝ F (halfPosSet d) (reflCLM d p)).comp (reflCLM d))
        (Box ∩ {p : HalfProd d | p.2 0 ≤ 0}) := by
      have hcomp := hfd_cont.comp (reflCLM d).continuous.continuousOn
        (fun p (hp : p ∈ Box ∩ {q : HalfProd d | q.2 0 ≤ 0}) ↦
          ⟨hBox_sub (hBox_refl p hp.1), (mem_halfPosSet_iff _).mpr (by
            rw [reflCLM_apply]; exact neg_nonneg.mpr hp.2)⟩)
      exact continuousOn_const.sub
        (((ContinuousLinearMap.compL ℝ (HalfProd d) (HalfProd d) (HalfProd d)).flip
          (reflCLM d)).continuous.comp_continuousOn hcomp)
    intro p hpB
    have hclosed_pos : IsClosed {q : HalfProd d | 0 ≤ q.2 0} :=
      isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
    have hclosed_neg : IsClosed {q : HalfProd d | q.2 0 ≤ 0} :=
      isClosed_le ((PiLp.continuous_apply 2 _ 0).comp continuous_snd) continuous_const
    have hD_pos : ContinuousWithinAt D (Box ∩ {q | 0 ≤ q.2 0}) p := by
      by_cases hp0 : 0 ≤ p.2 0
      · exact (hpos_cont p ⟨hpB, hp0⟩).congr
          (fun q hq ↦ by simp only [D, if_pos (show 0 ≤ q.2 0 from hq.2)])
          (by simp only [D, if_pos hp0])
      · exact continuousWithinAt_of_notMem_closure fun h ↦
          hp0 (closure_minimal inter_subset_right hclosed_pos h)
    have hD_neg : ContinuousWithinAt D (Box ∩ {q | q.2 0 ≤ 0}) p := by
      by_cases hp0 : p.2 0 ≤ 0
      · refine (hneg_cont p ⟨hpB, hp0⟩).congr (fun q hq ↦ ?_) ?_
        · by_cases hq0 : 0 ≤ q.2 0
          · simp only [D, if_pos hq0]; exact (hD_zero q hq.1 (le_antisymm hq.2 hq0)).symm
          · simp only [D, if_neg hq0]
        · by_cases h0 : 0 ≤ p.2 0
          · simp only [D, if_pos h0]; exact (hD_zero p hpB (le_antisymm hp0 h0)).symm
          · simp only [D, if_neg h0]
      · exact continuousWithinAt_of_notMem_closure fun h ↦
          hp0 (closure_minimal inter_subset_right hclosed_neg h)
    have hunion : (Box ∩ {q : HalfProd d | 0 ≤ q.2 0}) ∪ (Box ∩ {q : HalfProd d | q.2 0 ≤ 0}) = Box := by
      ext q; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun | Or.inl h => h.1 | Or.inr h => h.1, fun h ↦ (le_total 0 (q.2 0)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩
    rw [← hunion]; exact hD_pos.union hD_neg
  have hodd_hasFDeriv : ∀ p ∈ Box, HasFDerivAt (oddReflect F) (D p) p := fun p hpB ↦ by
    rcases lt_trichotomy (p.2 0) 0 with hlt | heq | hgt
    · have hopen_neg : IsOpen (Box ∩ {q : HalfProd d | q.2 0 < 0}) :=
        hBox_open.inter (isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp continuous_snd) continuous_const)
      have hrefl_int : reflCLM d p ∈ U ∩ interior (halfPosSet d) :=
        ⟨hBox_sub (hBox_refl p hpB), (mem_interior_halfPosSet_iff _).mpr (by simpa using hlt)⟩
      have hF_at : HasFDerivAt F (fderivWithin ℝ F (halfPosSet d) (reflCLM d p)) (reflCLM d p) := by
        have hmem : reflCLM d p ∈ U ∩ halfPosSet d := ⟨hrefl_int.1, interior_subset hrefl_int.2⟩
        have hfd : HasFDerivWithinAt F (fderivWithin ℝ F (halfPosSet d) (reflCLM d p))
            (U ∩ halfPosSet d) (reflCLM d p) := by
          rw [← hF_fd_eq _ hmem]; exact (hF.differentiableOn (by simp) _ hmem).hasFDerivWithinAt
        exact hfd.hasFDerivAt (Filter.mem_of_superset ((hU.inter isOpen_interior).mem_nhds hrefl_int)
          fun _ hz ↦ ⟨hz.1, interior_subset hz.2⟩)
      have hcomb : HasFDerivAt (fun q ↦ (2 : ℝ) • bdyProjCLM d q - F (reflCLM d q))
          ((2 : ℝ) • bdyProjCLM d -
            (fderivWithin ℝ F (halfPosSet d) (reflCLM d p)).comp (reflCLM d)) p :=
        ((bdyProjCLM d).hasFDerivAt.const_smul (2 : ℝ)).sub (hF_at.comp p (reflCLM d).hasFDerivAt)
      rw [show D p = (2 : ℝ) • bdyProjCLM d -
          (fderivWithin ℝ F (halfPosSet d) (reflCLM d p)).comp (reflCLM d) from if_neg (not_le.mpr hlt)]
      exact hcomb.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen_neg.mem_nhds ⟨hpB, hlt⟩) fun q hq ↦ oddReflect_of_neg F hq.2)
    · have hp2 : p.2 = 0 := by rw [eq_smul_unitVec1 p.2, heq, zero_smul]
      have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2
      have hmem : p ∈ U ∩ halfPosSet d := ⟨hBox_sub hpB, (mem_halfPosSet_iff p).mpr heq.ge⟩
      have hF_within : HasFDerivWithinAt F (fderivWithin ℝ F (halfPosSet d) p) (halfPosSet d) p := by
        rw [← hF_fd_eq _ hmem]
        exact ((hF.differentiableOn (by simp) _ hmem).hasFDerivWithinAt).mono_of_mem_nhdsWithin
          (Filter.inter_mem (nhdsWithin_le_nhds (hU.mem_nhds hmem.1)) self_mem_nhdsWithin)
      rw [show D p = fderivWithin ℝ F (halfPosSet d) p from if_pos heq.ge,
        hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        (Asymptotics.isLittleO_iff.mp (hasFDerivWithinAt_iff_isLittleO.mp hF_within) (half_pos hc))
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
      have hh_δ : ‖h‖ < δ := by simpa [dist_zero_right] using hh
      have hFp_eq : F p = p := by rw [hp_eq]; exact hF_bdy p.1 (hBox_sub (hp_eq ▸ hpB))
      by_cases hsign : 0 ≤ (p + h).2 0
      · rw [oddReflect_of_nonneg F hsign, oddReflect_of_nonneg F heq.ge]
        have h1 : ‖F (p + h) - F p - (fderivWithin ℝ F (halfPosSet d) p) (p + h - p)‖ ≤
            c / 2 * ‖p + h - p‖ :=
          hδ ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hh_δ, (mem_halfPosSet_iff _).mpr hsign⟩
        simp only [add_sub_cancel_left] at h1; exact h1.trans (by nlinarith [norm_nonneg h])
      · push Not at hsign
        rw [oddReflect_of_neg F hsign, oddReflect_of_nonneg F heq.ge]
        have hrefl_mem : reflCLM d (p + h) ∈ halfPosSet d :=
          (mem_halfPosSet_iff _).mpr (by rw [reflCLM_apply]; exact neg_nonneg.mpr hsign.le)
        have hrefl_p : reflCLM d (p + h) - p = reflCLM d h := by
          have : reflCLM d p = p := by rw [hp_eq]; simp
          rw [map_add, this, add_sub_cancel_left]
        have h1 : ‖F (reflCLM d (p + h)) - F p -
            (fderivWithin ℝ F (halfPosSet d) p) (reflCLM d (p + h) - p)‖ ≤
            c / 2 * ‖reflCLM d (p + h) - p‖ :=
          hδ ⟨by rw [Metric.mem_ball, dist_eq_norm, hrefl_p, norm_refl_eq]; exact hh_δ, hrefl_mem⟩
        rw [hrefl_p, norm_refl_eq] at h1
        have hL_eq : fderivWithin ℝ F (halfPosSet d) p h +
            fderivWithin ℝ F (halfPosSet d) p (reflCLM d h) = (2 : ℝ) • bdyProjCLM d h := by
          rw [← map_add]
          have hsum : h + reflCLM d h = (2 : ℝ) • (h.1, (0 : EuclideanSpace ℝ (Fin 1))) := by
            ext <;> simp [two_smul]
          rw [hsum, map_smul, hp_eq,
            fderivWithin_bdy_tang hU hF hR_pos hBox_sub hF_bdy (hp_eq ▸ hpB).1 h.1]; rfl
        have hbdy_p : bdyProjCLM d p = p := by rw [hp_eq]; simp
        have hident : (2 : ℝ) • bdyProjCLM d (p + h) - F (reflCLM d (p + h)) - F p -
            fderivWithin ℝ F (halfPosSet d) p h =
            -(F (reflCLM d (p + h)) - F p - fderivWithin ℝ F (halfPosSet d) p (reflCLM d h)) := by
          rw [map_add, smul_add, hbdy_p, hFp_eq]
          have hsub : (2 : ℝ) • bdyProjCLM d h - fderivWithin ℝ F (halfPosSet d) p h =
              fderivWithin ℝ F (halfPosSet d) p (reflCLM d h) := by rw [← hL_eq]; abel
          have h2p : (2 : ℝ) • p - p = p := by rw [two_smul, add_sub_cancel_right]
          calc (2 : ℝ) • p + (2 : ℝ) • bdyProjCLM d h - F (reflCLM d (p + h)) - p -
                fderivWithin ℝ F (halfPosSet d) p h
              = ((2 : ℝ) • p - p) + ((2 : ℝ) • bdyProjCLM d h - fderivWithin ℝ F (halfPosSet d) p h) -
                  F (reflCLM d (p + h)) := by abel
            _ = p + fderivWithin ℝ F (halfPosSet d) p (reflCLM d h) - F (reflCLM d (p + h)) := by
                rw [h2p, hsub]
            _ = -(F (reflCLM d (p + h)) - p - fderivWithin ℝ F (halfPosSet d) p (reflCLM d h)) := by abel
        rw [hident, norm_neg]; exact h1.trans (by nlinarith [norm_nonneg h])
    · have hopen_pos : IsOpen (Box ∩ {q : HalfProd d | 0 < q.2 0}) :=
        hBox_open.inter (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
      have hmem : p ∈ U ∩ halfPosSet d := ⟨hBox_sub hpB, (mem_halfPosSet_iff p).mpr hgt.le⟩
      have hF_at : HasFDerivAt F (fderivWithin ℝ F (halfPosSet d) p) p := by
        have hfd : HasFDerivWithinAt F (fderivWithin ℝ F (halfPosSet d) p) (U ∩ halfPosSet d) p := by
          rw [← hF_fd_eq _ hmem]; exact (hF.differentiableOn (by simp) _ hmem).hasFDerivWithinAt
        exact hfd.hasFDerivAt (Filter.mem_of_superset
          ((hU.inter isOpen_interior).mem_nhds ⟨hmem.1, (mem_interior_halfPosSet_iff p).mpr hgt⟩)
          fun _ hz ↦ ⟨hz.1, interior_subset hz.2⟩)
      rw [show D p = fderivWithin ℝ F (halfPosSet d) p from if_pos hgt.le]
      exact hF_at.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hopen_pos.mem_nhds ⟨hpB, hgt⟩) fun q hq ↦ oddReflect_of_nonneg F hq.2.le)
  have hodd_C1 : ContDiffOn ℝ 1 (oddReflect F) Box :=
    contDiffOn_succ_of_fderivWithin (n := 0)
      (fun p hp ↦ (hodd_hasFDeriv p hp).differentiableAt.differentiableWithinAt)
      (fun h ↦ by simp at h)
      (contDiffOn_zero.mpr (hD_cont.congr fun p hp ↦
        (hodd_hasFDeriv p hp).hasFDerivWithinAt.fderivWithin (hBox_open.uniqueDiffOn p hp)))
  exact ⟨hodd_C1, hD_cont, hodd_hasFDeriv⟩

/-- Bootstrap regularity of a `C^1` inverse `G : V → U ∩ halfPosSet d` to `C^∞` on `V` when
`fderivWithin ℝ G V z = Ring.inverse (fderivWithin ℝ F (U ∩ halfPosSet d) (G z))`. -/
private lemma contDiffOn_infty_of_inverse {F G : HalfProd d → HalfProd d} {U V : Set (HalfProd d)}
    (hUH_uniq : UniqueDiffOn ℝ (U ∩ halfPosSet d))
    (hF : ContDiffOn ℝ ∞ F (U ∩ halfPosSet d))
    (hG_C1 : ContDiffOn ℝ 1 G V)
    (hG_maps : MapsTo G V (U ∩ halfPosSet d))
    (hG_fderiv : ∀ z ∈ V,
      fderivWithin ℝ G V z = Ring.inverse (fderivWithin ℝ F (U ∩ halfPosSet d) (G z)))
    (hF_det : ∀ z ∈ V, (fderivWithin ℝ F (U ∩ halfPosSet d) (G z)).det ≠ 0) :
    ContDiffOn ℝ ∞ G V := by
  refine contDiffOn_infty.mpr fun k ↦ ?_
  induction k with
  | zero => exact hG_C1.of_le zero_le_one
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast]
    refine contDiffOn_succ_of_fderivWithin (hG_C1.differentiableOn one_ne_zero)
      (fun h ↦ absurd h WithTop.coe_ne_top) ?_
    have hk_le_inf : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
    have hDF_comp : ContDiffOn ℝ k (fun z ↦ fderivWithin ℝ F (U ∩ halfPosSet d) (G z)) V :=
      (hF.fderivWithin (m := k) hUH_uniq (by
        change ((k : ℕ∞) + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)
        exact_mod_cast (le_top : (k : ℕ∞) + 1 ≤ ⊤))).comp ih hG_maps
    have hinv_comp : ContDiffOn ℝ k
        (fun z ↦ Ring.inverse (fderivWithin ℝ F (U ∩ halfPosSet d) (G z))) V := by
      intro z hz
      let Az : HalfProd d ≃L[ℝ] HalfProd d :=
        (LinearEquiv.ofBijective _ (clm_bijective_of_det_ne_zero (hF_det z hz))).toContinuousLinearEquiv
      let uz : (HalfProd d →L[ℝ] HalfProd d)ˣ :=
        ⟨(Az : HalfProd d →L[ℝ] HalfProd d), (Az.symm : HalfProd d →L[ℝ] HalfProd d),
          ContinuousLinearMap.ext fun v ↦ Az.apply_symm_apply v,
          ContinuousLinearMap.ext fun v ↦ Az.symm_apply_apply v⟩
      have huz : (uz : HalfProd d →L[ℝ] HalfProd d) = fderivWithin ℝ F (U ∩ halfPosSet d) (G z) := rfl
      have hring_at : ContDiffAt ℝ k (Ring.inverse : (HalfProd d →L[ℝ] HalfProd d) → _)
          (fderivWithin ℝ F (U ∩ halfPosSet d) (G z)) := by
        rw [← huz]; exact (contDiffAt_ringInverse ℝ uz).of_le hk_le_inf
      exact hring_at.comp_contDiffWithinAt z (hDF_comp z hz)
    exact hinv_comp.congr hG_fderiv

/-- **Half-Space `C^∞` Inverse Function Theorem:** If `F : ℝ^d × [0, ∞) → ℝ^d × [0, ∞)` is `C^∞`
on `U ∩ halfPosSet d` (`U` open, `(x₀, 0) ∈ U`), fixes the boundary `F (x, 0) = (x, 0)`, and has
strictly positive inward normal derivative at `(x₀, 0)`, then `F` admits a `C^∞` local inverse `G`
on a half-ball `B(x₀, r) × [0, r)`. -/
theorem halfSpace_localDiffeo {F : HalfProd d → HalfProd d} {U : Set (HalfProd d)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F (U ∩ halfPosSet d))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : ((x₀, 0) : HalfProd d) ∈ U)
    (hF_maps : MapsTo F (U ∩ halfPosSet d) (halfPosSet d))
    (hF_bdy : ∀ x, ((x, 0) : HalfProd d) ∈ U → F (x, 0) = (x, 0))
    (hF_inward : 0 < (fderivWithin ℝ F (halfPosSet d) (x₀, 0) (0, unitVec1)).2 0) :
    ∃ (r : ℝ), 0 < r ∧ ∃ (G : HalfProd d → HalfProd d),
      let V : Set (HalfProd d) :=
        Metric.ball x₀ r ×ˢ {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0 ∧ t 0 < r}
      (∀ z ∈ V, G z ∈ U ∩ halfPosSet d ∧ F (G z) = z) ∧
      ContDiffOn ℝ ∞ G V ∧
      ∃ W₀ : Set (HalfProd d), IsOpen W₀ ∧ ((x₀, 0) : HalfProd d) ∈ W₀ ∧ W₀ ⊆ U ∧
        (∀ p ∈ W₀ ∩ halfPosSet d, F p ∈ V ∧ G (F p) = p) := by
  let a₀ : HalfProd d := (x₀, 0)
  obtain ⟨R, hR_pos, hBox_sub⟩ :
      ∃ R > 0, Metric.ball x₀ R ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R ⊆ U := by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU a₀ hx₀
    exact ⟨R, hR, fun p hp ↦ hball (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact hp)⟩
  let Box : Set (HalfProd d) := Metric.ball x₀ R ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R
  have hBox_open : IsOpen Box := Metric.isOpen_ball.prod Metric.isOpen_ball
  have ha₀_Box : a₀ ∈ Box := ⟨Metric.mem_ball_self hR_pos, Metric.mem_ball_self hR_pos⟩
  have hUH_uniq : UniqueDiffOn ℝ (U ∩ halfPosSet d) := by
    rw [inter_comm]; exact ((𝓡 d).prod (𝓡∂ 1)).uniqueDiffOn.inter hU
  have hF_fd_eq : ∀ p ∈ U ∩ halfPosSet d,
      fderivWithin ℝ F (U ∩ halfPosSet d) p = fderivWithin ℝ F (halfPosSet d) p := fun p hp ↦ by
    rw [inter_comm, fderivWithin_inter (hU.mem_nhds hp.1)]
  obtain ⟨hodd_C1, hD_cont, hodd_hasFDeriv⟩ :=
    contDiffOn_one_oddReflect hU hF hR_pos hBox_sub hF_bdy
  let L₀ : HalfProd d →L[ℝ] HalfProd d := fderivWithin ℝ F (halfPosSet d) a₀
  let aVec : EuclideanSpace ℝ (Fin d) := (L₀ (0, unitVec1)).1
  let bVal : ℝ := (L₀ (0, unitVec1)).2 0
  have hbVal_pos : 0 < bVal := hF_inward
  let L₀_inv_lm : HalfProd d →ₗ[ℝ] HalfProd d :=
    { toFun := fun q ↦ (q.1 - (q.2 0 / bVal) • aVec, (q.2 0 / bVal) • unitVec1)
      map_add' := fun q₁ q₂ ↦ by
        ext i
        · simp [add_div, add_smul]; ring
        · simp [add_div, add_smul]
      map_smul' := fun c q ↦ by
        ext i
        · simp [mul_div_assoc, smul_sub, smul_smul]
        · simp [mul_div_assoc, smul_smul] }
  let L₀_equiv : HalfProd d ≃L[ℝ] HalfProd d :=
    LinearEquiv.toContinuousLinearEquiv
      { toLinearMap := L₀.toLinearMap
        invFun := L₀_inv_lm
        left_inv := fun ⟨v, t⟩ ↦ by
          have hdecomp : (v, t) = (v, 0) + (t 0) • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1) :=
            Prod.ext (by simp) (by simp only [Prod.snd_add, zero_add]; exact eq_smul_unitVec1 t)
          have hval : L₀ (v, t) = (v + (t 0) • aVec, (t 0 * bVal) • unitVec1) := by
            conv_lhs => rw [hdecomp]
            rw [map_add, map_smul,
              fderivWithin_bdy_tang hU hF hR_pos hBox_sub hF_bdy (Metric.mem_ball_self hR_pos) v]
            apply Prod.ext
            · simp [aVec]
            · ext i; rw [Subsingleton.elim i 0]; simp [bVal]
          change L₀_inv_lm (L₀ (v, t)) = (v, t)
          rw [hval]
          apply Prod.ext
          · simp [L₀_inv_lm, mul_div_cancel_right₀ _ hbVal_pos.ne']
          · ext i; rw [Subsingleton.elim i 0]; simp [L₀_inv_lm, mul_div_cancel_right₀ _ hbVal_pos.ne']
        right_inv := fun ⟨w, s⟩ ↦ by
          change L₀ (w - (s 0 / bVal) • aVec, (s 0 / bVal) • unitVec1) = (w, s)
          have hdecomp : (w - (s 0 / bVal) • aVec, (s 0 / bVal) • unitVec1) =
              (w - (s 0 / bVal) • aVec, 0) + (s 0 / bVal) • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1) := by
            ext i <;> simp
          rw [hdecomp, map_add, map_smul,
            fderivWithin_bdy_tang hU hF hR_pos hBox_sub hF_bdy (Metric.mem_ball_self hR_pos)]
          apply Prod.ext
          · simp [aVec]
          · ext i; rw [Subsingleton.elim i 0]
            simp only [Prod.snd_add, zero_add]
            change (s 0 / bVal) * bVal = s 0
            exact div_mul_cancel₀ _ hbVal_pos.ne' }
  have hodd_C1_at : ContDiffAt ℝ 1 (oddReflect F) a₀ := hodd_C1.contDiffAt (hBox_open.mem_nhds ha₀_Box)
  have hL₀_fd : HasFDerivAt (oddReflect F) (L₀_equiv : HalfProd d →L[ℝ] HalfProd d) a₀ :=
    (show (L₀_equiv : HalfProd d →L[ℝ] HalfProd d) = L₀ from ContinuousLinearMap.ext fun _ ↦ rfl) ▸
      by simpa [a₀, L₀] using hodd_hasFDeriv a₀ ha₀_Box
  let ψ₀ := hodd_C1_at.toOpenPartialHomeomorph (oddReflect F) hL₀_fd one_ne_zero
  have ha₀_src : a₀ ∈ ψ₀.source := hodd_C1_at.mem_toOpenPartialHomeomorph_source hL₀_fd one_ne_zero
  have ha₀_val : ψ₀ a₀ = a₀ := by
    change oddReflect F a₀ = a₀
    rw [oddReflect_of_nonneg F le_rfl]; exact hF_bdy x₀ (hBox_sub ha₀_Box)
  have hdet_cont : ContinuousOn (fun p ↦ (fderiv ℝ (oddReflect F) p).det) Box :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hD_cont.congr fun p hp ↦ (hodd_hasFDeriv p hp).fderiv)
  have hdet_a₀ : (fderiv ℝ (oddReflect F) a₀).det ≠ 0 := by
    rw [hL₀_fd.fderiv]
    have hunit : IsUnit L₀_equiv.toLinearEquiv.toLinearMap :=
      ⟨⟨L₀_equiv.toLinearEquiv.toLinearMap, L₀_equiv.symm.toLinearEquiv.toLinearMap,
        LinearMap.ext L₀_equiv.apply_symm_apply, LinearMap.ext L₀_equiv.symm_apply_apply⟩, rfl⟩
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  let S_good : Set (HalfProd d) :=
    ψ₀.source ∩ (Box ∩ {p | (fderiv ℝ (oddReflect F) p).det ≠ 0})
  have hS_good_open : IsOpen S_good :=
    ψ₀.open_source.inter (hdet_cont.isOpen_inter_preimage hBox_open isOpen_ne)
  let ψ := ψ₀.restrOpen S_good hS_good_open
  have ha₀_ψsrc : a₀ ∈ ψ.source := ⟨ha₀_src, ha₀_src, ha₀_Box, hdet_a₀⟩
  have ha₀_ψval : ψ a₀ = a₀ := ha₀_val
  have ha₀_ψtgt : a₀ ∈ ψ.target := ha₀_ψval ▸ ψ.map_source ha₀_ψsrc
  have hψ_symm_mem : ∀ z ∈ ψ.target, ψ.symm z ∈ S_good := fun z hz ↦ (ψ.map_target hz).2
  have hψ_symm_C1At : ∀ z ∈ ψ.target, ContDiffAt ℝ 1 ψ.symm z ∧
      HasFDerivAt ψ.symm (Ring.inverse (fderiv ℝ (oddReflect F) (ψ.symm z))) z := fun z hz ↦ by
    have hzS : ψ.symm z ∈ S_good := hψ_symm_mem z hz
    let Az : HalfProd d ≃L[ℝ] HalfProd d :=
      (LinearEquiv.ofBijective (fderiv ℝ (oddReflect F) (ψ.symm z)).toLinearMap
        (clm_bijective_of_det_ne_zero hzS.2.2)).toContinuousLinearEquiv
    have hFz : ContDiffAt ℝ 1 ψ₀ (ψ.symm z) := hodd_C1.contDiffAt (hBox_open.mem_nhds hzS.2.1)
    have hAz_eq : (Az : HalfProd d →L[ℝ] HalfProd d) = fderiv ℝ (oddReflect F) (ψ.symm z) :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    have hfd_z : HasFDerivAt (ψ₀ : HalfProd d → HalfProd d) (Az : HalfProd d →L[ℝ] HalfProd d) (ψ.symm z) := by
      rw [hAz_eq]; exact ((hodd_hasFDeriv _ hzS.2.1).differentiableAt).hasFDerivAt
    have hC1 : ContDiffAt ℝ 1 ψ.symm z := ψ₀.contDiffAt_symm hz.1 hfd_z hFz
    have hfd_inv : HasFDerivAt ψ.symm (Az.symm : HalfProd d →L[ℝ] HalfProd d) z := by
      have hcomp_id : ψ₀ ∘ ψ.symm =ᶠ[𝓝 z] id :=
        Filter.eventuallyEq_of_mem (ψ.open_target.mem_nhds hz) fun w hw ↦ ψ₀.right_inv hw.1
      have hdg := (hC1.differentiableAt one_ne_zero).hasFDerivAt
      have heq_clm : (Az : HalfProd d →L[ℝ] HalfProd d).comp (fderiv ℝ ψ.symm z) =
          ContinuousLinearMap.id ℝ (HalfProd d) :=
        (hfd_z.comp z hdg).unique ((hasFDerivAt_id z).congr_of_eventuallyEq hcomp_id)
      have hsolve : fderiv ℝ ψ.symm z = (Az.symm : HalfProd d →L[ℝ] HalfProd d) :=
        ContinuousLinearMap.ext fun v ↦ by
          simpa using congrArg (fun T : HalfProd d →L[ℝ] HalfProd d ↦ Az.symm (T v)) heq_clm
      exact hsolve ▸ hdg
    let uz : (HalfProd d →L[ℝ] HalfProd d)ˣ :=
      ⟨(Az : HalfProd d →L[ℝ] HalfProd d), (Az.symm : HalfProd d →L[ℝ] HalfProd d),
        ContinuousLinearMap.ext fun v ↦ Az.apply_symm_apply v,
        ContinuousLinearMap.ext fun v ↦ Az.symm_apply_apply v⟩
    have hring : (Az.symm : HalfProd d →L[ℝ] HalfProd d) =
        Ring.inverse (fderiv ℝ (oddReflect F) (ψ.symm z)) := by
      rw [← hAz_eq]; exact (Ring.inverse_unit uz).symm
    exact ⟨hC1, hring ▸ hfd_inv⟩
  have hψ_symm_C1 : ContDiffOn ℝ 1 ψ.symm ψ.target :=
    fun z hz ↦ (hψ_symm_C1At z hz).1.contDiffWithinAt
  have hsymm_a₀_pos : 0 < (fderiv ℝ ψ.symm a₀ (0, unitVec1)).2 0 := by
    have hψa₀ : ψ.symm a₀ = a₀ := by have := ψ.left_inv ha₀_ψsrc; rwa [ha₀_ψval] at this
    rw [(hψ_symm_C1At a₀ ha₀_ψtgt).2.fderiv, hψa₀, hL₀_fd.fderiv]
    let u₀ : (HalfProd d →L[ℝ] HalfProd d)ˣ :=
      ⟨(L₀_equiv : HalfProd d →L[ℝ] HalfProd d), (L₀_equiv.symm : HalfProd d →L[ℝ] HalfProd d),
        ContinuousLinearMap.ext fun v ↦ L₀_equiv.apply_symm_apply v,
        ContinuousLinearMap.ext fun v ↦ L₀_equiv.symm_apply_apply v⟩
    have hu₀ : (u₀ : HalfProd d →L[ℝ] HalfProd d) = (L₀_equiv : HalfProd d →L[ℝ] HalfProd d) := rfl
    rw [← hu₀, Ring.inverse_unit]
    change 0 < (L₀_inv_lm (0, unitVec1)).2 0
    simp [L₀_inv_lm, hbVal_pos]
  have hfd_symm_cont : ContinuousOn (fun z ↦ (fderiv ℝ ψ.symm z (0, unitVec1)).2 0) ψ.target :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (HalfProd d) (0, unitVec1)).continuous.comp_continuousOn
        (hψ_symm_C1.fderiv_of_isOpen (m := 0) ψ.open_target (by simp)).continuousOn)
  have hopen_nhds : IsOpen (ψ.source ∩ (ψ.target ∩ {z | 0 < (fderiv ℝ ψ.symm z (0, unitVec1)).2 0})) :=
    ψ.open_source.inter (hfd_symm_cont.isOpen_inter_preimage ψ.open_target isOpen_Ioi)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen_nhds a₀ ⟨ha₀_ψsrc, ha₀_ψtgt, hsymm_a₀_pos⟩
  let B_r : Set (HalfProd d) := Metric.ball x₀ r ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r
  have hBr_sub : B_r ⊆ ψ.source ∩ (ψ.target ∩ {z | 0 < (fderiv ℝ ψ.symm z (0, unitVec1)).2 0}) :=
    fun p hp ↦ hr_ball (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact hp)
  let V : Set (HalfProd d) :=
    Metric.ball x₀ r ×ˢ {t : EuclideanSpace ℝ (Fin 1) | 0 ≤ t 0 ∧ t 0 < r}
  have hV_sub_Br : V ⊆ B_r := fun ⟨y, t⟩ ⟨hy, ht0, htr⟩ ↦ by
    refine ⟨hy, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖t‖ = |t 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonneg ht0]; exact htr
  have hV_maps : ∀ z ∈ V, ψ.symm z ∈ U ∩ halfPosSet d ∧ F (ψ.symm z) = z := by
    rintro ⟨y, t⟩ ⟨hy, ht0, htr⟩
    have hz_tgt : (y, t) ∈ ψ.target := (hBr_sub (hV_sub_Br ⟨hy, ht0, htr⟩)).2.1
    have hmemU : ψ.symm (y, t) ∈ U := hBox_sub (hψ_symm_mem _ hz_tgt).2.1
    have hy0_src : ((y, 0) : HalfProd d) ∈ ψ.source :=
      (hBr_sub (a := (y, 0)) ⟨hy, Metric.mem_ball_self hr_pos⟩).1
    have hsymm_y0 : ψ.symm (y, 0) = (y, 0) := by
      have hψy0 : ψ (y, 0) = (y, 0) := by
        change oddReflect F (y, 0) = (y, 0)
        rw [oddReflect_of_nonneg F le_rfl]; exact hF_bdy y (hBox_sub hy0_src.2.2.1)
      have := ψ.left_inv hy0_src; rwa [hψy0] at this
    let g : ℝ → ℝ := fun s ↦ (ψ.symm (y, s • unitVec1)).2 0
    have hs_in_ball : ∀ s ∈ Icc (0 : ℝ) (t 0), s • unitVec1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r :=
      fun s hs ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1,
          norm_unitVec1, mul_one]
        exact lt_of_le_of_lt hs.2 htr
    have hg_deriv : ∀ s ∈ Icc (0 : ℝ) (t 0),
        HasDerivAt g ((fderiv ℝ ψ.symm (y, s • unitVec1) (0, unitVec1)).2 0) s := fun s hs ↦ by
      have hs_tgt : (y, s • unitVec1) ∈ ψ.target :=
        (hBr_sub (a := (y, s • unitVec1)) ⟨hy, hs_in_ball s hs⟩).2.1
      have hγ : HasDerivAt (fun u : ℝ ↦ ((y, u • unitVec1) : HalfProd d)) (0, unitVec1) s := by
        have h := ((ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)).hasFDerivAt.hasDerivAt (x := s)
        have h' : HasDerivAt (fun u : ℝ ↦ u • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1))
            (((ContinuousLinearMap.id ℝ ℝ).smulRight ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)) 1) s := h
        have hlin : HasDerivAt (fun u : ℝ ↦ u • ((0 : EuclideanSpace ℝ (Fin d)), unitVec1)) ((0 : EuclideanSpace ℝ (Fin d)), unitVec1) s := by
          simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] using h'
        exact (hlin.const_add (y, (0 : EuclideanSpace ℝ (Fin 1)))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ by ext <;> simp)
      have hfd := ((hψ_symm_C1At _ hs_tgt).1.differentiableAt one_ne_zero).hasFDerivAt
      let π : HalfProd d →L[ℝ] ℝ := coordZeroCLM.comp (ContinuousLinearMap.snd ℝ _ _)
      exact π.hasFDerivAt.comp_hasDerivAt s (hfd.comp_hasDerivAt s hγ)
    have hg_mono : MonotoneOn g (Icc 0 (t 0)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (t 0))
        (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [(hg_deriv s (interior_subset hs)).deriv]
          exact ((hBr_sub (a := (y, s • unitVec1)) ⟨hy, hs_in_ball s (interior_subset hs)⟩).2.2).le)
    have hnonneg : 0 ≤ (ψ.symm (y, t)).2 0 := by
      have hle := hg_mono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
      have hg0 : g 0 = 0 := by simp [g, hsymm_y0]
      have hgt : g (t 0) = (ψ.symm (y, t)).2 0 := by simp [g, ← eq_smul_unitVec1 t]
      linarith
    refine ⟨⟨hmemU, (mem_halfPosSet_iff _).mpr hnonneg⟩, ?_⟩
    have hrig := ψ.right_inv hz_tgt
    change oddReflect F (ψ.symm (y, t)) = (y, t) at hrig
    rwa [oddReflect_of_nonneg F hnonneg] at hrig
  have hV_open_inter : V = halfPosSet d ∩ (Metric.ball x₀ r ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < r}) := by
    ext ⟨y, t⟩; simp only [V, mem_prod, mem_ofPred_eq, mem_inter_iff, mem_halfPosSet_iff]; tauto
  have hV_open_part : IsOpen (Metric.ball x₀ r ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < r}) :=
    Metric.isOpen_ball.prod (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hV_uniq : UniqueDiffOn ℝ V := by
    rw [hV_open_inter]; exact ((𝓡 d).prod (𝓡∂ 1)).uniqueDiffOn.inter hV_open_part
  have hfd_match : ∀ z ∈ V,
      fderiv ℝ (oddReflect F) (ψ.symm z) = fderivWithin ℝ F (U ∩ halfPosSet d) (ψ.symm z) := by
    intro z hz
    have hz_tgt : z ∈ ψ.target := (hBr_sub (hV_sub_Br hz)).2.1
    have hGz_mem : ψ.symm z ∈ U ∩ halfPosSet d := (hV_maps z hz).1
    rw [(hodd_hasFDeriv _ (hψ_symm_mem z hz_tgt).2.1).fderiv, hF_fd_eq _ hGz_mem]
    exact if_pos ((mem_halfPosSet_iff _).mp hGz_mem.2)
  have hG_Cinfty : ContDiffOn ℝ ∞ ψ.symm V :=
    contDiffOn_infty_of_inverse hUH_uniq hF
      (hψ_symm_C1.mono fun z hz ↦ (hBr_sub (hV_sub_Br hz)).2.1)
      (fun z hz ↦ (hV_maps z hz).1)
      (fun z hz ↦ by
        have hz_tgt : z ∈ ψ.target := (hBr_sub (hV_sub_Br hz)).2.1
        rw [(hψ_symm_C1At z hz_tgt).2.hasFDerivWithinAt.fderivWithin (hV_uniq z hz), hfd_match z hz])
      (fun z hz ↦ by
        have hz_tgt : z ∈ ψ.target := (hBr_sub (hV_sub_Br hz)).2.1
        rw [← hfd_match z hz]; exact (hψ_symm_mem z hz_tgt).2.2)
  let W₀ : Set (HalfProd d) :=
    ψ.source ∩ ψ ⁻¹' (Metric.ball x₀ r ×ˢ {t : EuclideanSpace ℝ (Fin 1) | t 0 < r})
  refine ⟨r, hr_pos, ψ.symm, hV_maps, hG_Cinfty, W₀, ?_, ?_, ?_, ?_⟩
  · exact ψ.continuousOn.isOpen_inter_preimage ψ.open_source hV_open_part
  · refine ⟨ha₀_ψsrc, ?_⟩
    rw [mem_preimage, ha₀_ψval]
    exact ⟨Metric.mem_ball_self hr_pos, by simpa [a₀] using hr_pos⟩
  · exact fun p hp ↦ hBox_sub hp.1.2.2.1
  · intro p ⟨hpW₀, hpH⟩
    have hFp_eq : F p = ψ p := (oddReflect_of_nonneg F ((mem_halfPosSet_iff p).mp hpH)).symm
    refine ⟨?_, by rw [hFp_eq]; exact ψ.left_inv hpW₀.1⟩
    change F p ∈ V
    rw [hV_open_inter]; exact ⟨hF_maps ⟨hBox_sub hpW₀.1.2.2.1, hpH⟩, hFp_eq ▸ hpW₀.2⟩

end HalfSpaceIFT

end SymmetryPhysics.Topology.GeometricBordism
