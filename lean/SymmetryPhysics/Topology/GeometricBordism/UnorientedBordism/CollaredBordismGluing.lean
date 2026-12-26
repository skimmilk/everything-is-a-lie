/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.CollaredBordismBody

/-!
# External Collar Gluing and Collared Bordism Extension Theorem

Given `n + 1 < k`, any smooth collared bordism `B : SmoothBordism s t`, and smooth embeddings
`e_s : s.M → ℝ^{n+k}`, `e_t : t.M → ℝ^{n+k}`, glues external cylinders
`(s.M × [0, 1]) ∪_{s.M} B.W ∪_{t.M} (t.M × [0, 1])`, passes to its boundaryless interior
`U = InteriorManifold n W_ext`, lifts an initial embedding straight on both collars, and applies
`exists_bordism_shear_drop` to construct `CollaredBordismData e_s e_t`
(`exists_collared_bordism_extension`).
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. External cylinder gluing and initial embedding on the interior manifold -/

section ExternalGluing

private lemma seamInvFun_indep {n : ℕ} {N W₁ W₂ : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace W₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W₁]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W₂]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W₂]
    (D : GluingData (𝓡 n) ∞ N W₁ W₂) (x₁ x₂ : N) {p : N × EuclideanHalfSpace 1} (hp : p ∈ seamDomain N) :
    D.seamInvFun x₁ p = D.seamInvFun x₂ p := by
  by_cases h1 : p.2.1 0 ≤ 1
  · rcases D.seamInvFun_of_le x₁ hp.1 h1 with ⟨_, hA⟩
    rcases D.seamInvFun_of_le x₂ hp.1 h1 with ⟨_, hB⟩
    exact hA.trans hB.symm
  · rcases D.seamInvFun_of_gt x₁ (not_le.mp h1) hp.2 with ⟨_, hA⟩
    rcases D.seamInvFun_of_gt x₂ (not_le.mp h1) hp.2 with ⟨_, hB⟩
    exact hA.trans hB.symm

private structure GluedExtData {n k : ℕ} {s t : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)}
    (e_s : s.M → EuclideanSpace ℝ (Fin (n + k)))
    (e_t : t.M → EuclideanSpace ℝ (Fin (n + k))) where
  U : Type
  [topU : TopologicalSpace U]
  [t2U : T2Space U]
  [chartedU : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
  [manifoldU : IsManifold (𝓡 (n + 1)) ∞ U]
  L : ℕ
  K : Set U
  K_compact : IsCompact K
  V : Set U
  V_open : IsOpen V
  V_sub_K : V ⊆ K
  F : U → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ
  F_smooth : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) ∞ F
  F_inj : Injective F
  F_imm : ∀ z : U, Injective (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + L)) × ℝ) F z)
  K_iff : ∀ z : U, z ∈ K ↔ -1 / 2 ≤ (F z).2 ∧ (F z).2 ≤ 3 / 2
  V_iff : ∀ z : U, z ∈ V ↔ -1 / 2 < (F z).2 ∧ (F z).2 < 3 / 2
  leftPt : s.M → ℝ → U
  rightPt : t.M → ℝ → U
  leftPt_F : ∀ x r, -3 / 4 < r → r < 1 / 4 → F (leftPt x r) = (packEquiv (n + k) L (e_s x, 0), r)
  rightPt_F : ∀ y r, 3 / 4 < r → r < 7 / 4 → F (rightPt y r) = (packEquiv (n + k) L (e_t y, 0), r)
  leftPt_cd : ∀ x r, -1 / 2 < r → r < 1 / 4 →
    ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ (fun p : s.M × ℝ => leftPt p.1 p.2) (x, r)
  rightPt_cd : ∀ y r, 3 / 4 < r → r < 3 / 2 →
    ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ (fun p : t.M × ℝ => rightPt p.1 p.2) (y, r)
  mid_band : ∀ z ∈ K,
    (¬ ∃ x r, -3 / 4 < r ∧ r < 1 / 4 ∧ z = leftPt x r) →
    (¬ ∃ y r, 1 - 1 / 4 < r ∧ r < 7 / 4 ∧ z = rightPt y r) →
    1 / 4 ≤ (F z).2 ∧ (F z).2 ≤ 1 - 1 / 4

attribute [instance] GluedExtData.topU GluedExtData.t2U GluedExtData.chartedU GluedExtData.manifoldU

private lemma exists_gluedExtData {n k : ℕ}
    {s t : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)} (B : SmoothBordism s t)
    {e_s : s.M → EuclideanSpace ℝ (Fin (n + k))}
    (he_s : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_s) (he_s_inj : Injective e_s)
    (he_s_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_s x))
    {e_t : t.M → EuclideanSpace ℝ (Fin (n + k))}
    (he_t : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_t) (he_t_inj : Injective e_t)
    (he_t_imm : ∀ y, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_t y)) :
    Nonempty (GluedExtData e_s e_t) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  obtain ⟨BM⟩ := exists_bodyMapData B he_s he_s_inj he_s_imm he_t he_t_inj he_t_imm
  let L := BM.L; let PE := packEquiv (n + k) L
  let D₂ : GluingData (𝓡 n) ∞ t.M B.W (t.M × Icc (0 : ℝ) 1) :=
    ⟨B.rightCollar, cylLeftCollar (𝓡 n) ∞ t.M,
      (isCompact_range B.rightCollar.continuous_bdy).isClosed,
      (isCompact_range (cylLeftCollar (𝓡 n) ∞ t.M).continuous_bdy).isClosed⟩
  have hdisjL : Disjoint B.leftCollar.target (Set.range D₂.c₁.bdy) :=
    B.disjoint_collars.mono_right fun _ ⟨y, hy⟩ => hy ▸ B.rightCollar.bdy_mem_target y
  let cL_R : BoundaryCollar (𝓡 n) ∞ s.M D₂.GluedManifold := D₂.pushCollarLeft B.leftCollar hdisjL
  let D₁ : GluingData (𝓡 n) ∞ s.M (s.M × Icc (0 : ℝ) 1) D₂.GluedManifold :=
    ⟨cylRightCollar (𝓡 n) ∞ s.M, cL_R,
      (isCompact_range (cylRightCollar (𝓡 n) ∞ s.M).continuous_bdy).isClosed,
      (isCompact_range cL_R.continuous_bdy).isClosed⟩
  let W_ext := D₁.GluedManifold; let U := InteriorManifold n W_ext
  have hUext : ∀ {a b : U}, a.val = b.val → a = b := fun {a b} h => by cases a; cases b; cases h; rfl
  -- Step 1: Glue `F_R` on `D₂.GluedManifold`.
  let F_cylR : t.M × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ :=
    fun p => (PE (e_t p.1, 0), 1 + 2 * (p.2 : ℝ))
  have hcompatR : ∀ y, BM.F_W (D₂.c₁.bdy y) = F_cylR (D₂.c₂.bdy y) := fun y => by
    have h := BM.on_right y 0 (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) ≤ 1 / 4; norm_num)
    change BM.F_W (B.rightCollar.val ⟨(y, 0), _⟩) = F_cylR ((cylLeftCollar (𝓡 n) ∞ t.M).bdy y)
    rw [h, cylLeftCollar_bdy]; exact Prod.ext rfl (by change 1 - (0 : ℝ) = 1 + 2 * 0; norm_num)
  let F_R := D₂.liftMap BM.F_W F_cylR hcompatR
  have hFR_seam : ∀ (y₀ : t.M) (p : t.M × EuclideanHalfSpace 1), 3 / 4 < p.2.1 0 → p.2.1 0 < 2 →
      F_R ((D₂.seamHomeo y₀).symm p) = (PE (e_t p.1, 0), p.2.1 0 + 0) := by
    intro y₀ ⟨y, r⟩ hr1 hr2
    by_cases h1 : r.1 0 ≤ 1
    · rcases D₂.seamInvFun_of_le y₀ (p := (y, r)) (by change 0 < r.1 0; linarith) h1 with ⟨hlt, hEq⟩
      change F_R (D₂.seamInvFun y₀ (y, r)) = _; rw [hEq]; dsimp only [F_R]; rw [GluingData.liftMap_ι₁]
      have hval : (mkHalfClamped (1 - r.1 0)).1 0 = 1 - r.1 0 := by
        simp [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr h1)]
      have hle4 : (mkHalfClamped (1 - r.1 0)).1 0 ≤ 1 / 4 := by rw [hval]; linarith
      rw [BM.on_right y _ hlt hle4, hval]; exact Prod.ext rfl (by ring)
    · rcases D₂.seamInvFun_of_gt y₀ (p := (y, r)) (not_le.mp h1) hr2 with ⟨hlt, hEq⟩
      change F_R (D₂.seamInvFun y₀ (y, r)) = _; rw [hEq]; dsimp only [F_R]; rw [GluingData.liftMap_ι₂]
      have hval : (mkHalfClamped (r.1 0 - 1)).1 0 = r.1 0 - 1 := by
        simp [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr (not_le.mp h1).le)]
      change (PE (e_t y, 0), 1 + 2 * ((mkHalfClamped (r.1 0 - 1)).1 0 / 2)) = (PE (e_t y, 0), r.1 0 + 0)
      rw [hval]; exact Prod.ext rfl (by ring)
  have hFR_cd_imm := contMDiffAt_and_imm_liftMap D₂ hcompatR BM.cd_imm
    (fun p => contMDiffAt_and_imm_cyl (L := L) he_t he_t_imm 1 2 (by norm_num) p)
    he_t he_t_imm (by norm_num : (3 / 4 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hFR_seam
  have hFR_inj : Injective F_R := by
    intro z₁ z₂ hEq
    have hc : ∀ z : D₂.GluedManifold, (∃ w : B.W, z = D₂.ι₁ w) ∨ (∃ p : t.M × Icc (0 : ℝ) 1, 0 < (p.2 : ℝ) ∧ z = D₂.ι₂ p) := by
      intro z; rcases Quotient.exists_rep z with ⟨w | p, rfl⟩
      · exact Or.inl ⟨w, rfl⟩
      · by_cases h0 : (p.2 : ℝ) = 0
        · refine Or.inl ⟨B.rightCollar.bdy p.1, ((D₂.ι₁_bdy_eq_ι₂_bdy p.1).trans (congrArg D₂.ι₂ ?_)).symm⟩
          rw [cylLeftCollar_bdy]; exact Prod.ext rfl (Subtype.ext h0.symm)
        · exact Or.inr ⟨p, lt_of_le_of_ne p.2.2.1 (Ne.symm h0), rfl⟩
    rcases hc z₁ with ⟨w₁, rfl⟩ | ⟨p₁, hp₁, rfl⟩ <;> rcases hc z₂ with ⟨w₂, rfl⟩ | ⟨p₂, hp₂, rfl⟩
    · exact congrArg D₂.ι₁ (BM.inj hEq)
    · exfalso; have hτ := congrArg Prod.snd hEq; dsimp [F_R, F_cylR] at hτ; linarith [(BM.bounds w₁).2]
    · exfalso; have hτ := congrArg Prod.snd hEq; dsimp [F_R, F_cylR] at hτ; linarith [(BM.bounds w₂).2]
    · have hy : p₁.1 = p₂.1 := he_t_inj (by simpa [F_R, F_cylR] using congrArg (fun q => (PE.symm q.1).1) hEq)
      have hr : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by have := congrArg Prod.snd hEq; dsimp [F_R, F_cylR] at this; linarith
      exact congrArg D₂.ι₂ (Prod.ext hy (Subtype.ext hr))
  have hFR_nonneg : ∀ z : D₂.GluedManifold, 0 ≤ (F_R z).2 := fun z => by
    rcases Quotient.exists_rep z with ⟨w | p, rfl⟩
    · exact (BM.bounds w).1
    · change 0 ≤ 1 + 2 * (p.2 : ℝ); linarith [p.2.2.1]
  -- Step 2: Glue `F_ext` on `W_ext = D₁.GluedManifold`.
  let F_cylL : s.M × Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin (n + k + L)) × ℝ :=
    fun p => (PE (e_s p.1, 0), (-2 : ℝ) + 2 * (p.2 : ℝ))
  have hcompatL : ∀ x, F_cylL (D₁.c₁.bdy x) = F_R (D₁.c₂.bdy x) := fun x => by
    have h := BM.on_left x 0 (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) ≤ 1 / 4; norm_num)
    change F_cylL ((cylRightCollar (𝓡 n) ∞ s.M).bdy x) = BM.F_W (B.leftCollar.val ⟨(x, 0), _⟩)
    rw [cylRightCollar_bdy, h]; exact Prod.ext rfl (by change (-2 : ℝ) + 2 * 1 = 0; norm_num)
  let F_ext := D₁.liftMap F_cylL F_R hcompatL
  have hFext_seam : ∀ (x₀ : s.M) (p : s.M × EuclideanHalfSpace 1), 0 < p.2.1 0 → p.2.1 0 < 5 / 4 →
      F_ext ((D₁.seamHomeo x₀).symm p) = (PE (e_s p.1, 0), p.2.1 0 + (-1 : ℝ)) := by
    intro x₀ ⟨x, r⟩ hr0 hr5
    by_cases h1 : r.1 0 ≤ 1
    · rcases D₁.seamInvFun_of_le x₀ (p := (x, r)) hr0 h1 with ⟨hlt, hEq⟩
      change F_ext (D₁.seamInvFun x₀ (x, r)) = _; rw [hEq]; dsimp only [F_ext]; rw [GluingData.liftMap_ι₁]
      have hval : (mkHalfClamped (1 - r.1 0)).1 0 = 1 - r.1 0 := by
        simp [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr h1)]
      change (PE (e_s x, 0), (-2 : ℝ) + 2 * (1 - (mkHalfClamped (1 - r.1 0)).1 0 / 2)) = (PE (e_s x, 0), r.1 0 + (-1 : ℝ))
      rw [hval]; exact Prod.ext rfl (by ring)
    · rcases D₁.seamInvFun_of_gt x₀ (p := (x, r)) (not_le.mp h1) (by linarith) with ⟨hlt, hEq⟩
      change F_ext (D₁.seamInvFun x₀ (x, r)) = _; rw [hEq]; dsimp only [F_ext]; rw [GluingData.liftMap_ι₂]
      change F_R (D₂.ι₁ (B.leftCollar.val ⟨(x, mkHalfClamped (r.1 0 - 1)), hlt⟩)) = _
      dsimp only [F_R]; rw [GluingData.liftMap_ι₁]
      have hval : (mkHalfClamped (r.1 0 - 1)).1 0 = r.1 0 - 1 := by
        simp [mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr (not_le.mp h1).le)]
      have hle4 : (mkHalfClamped (r.1 0 - 1)).1 0 ≤ 1 / 4 := by rw [hval]; linarith
      rw [BM.on_left x _ hlt hle4, hval]; exact Prod.ext rfl (by ring)
  have hFext_cd_imm := contMDiffAt_and_imm_liftMap D₁ hcompatL
    (fun p => contMDiffAt_and_imm_cyl (L := L) he_s he_s_imm (-2) 2 (by norm_num) p)
    hFR_cd_imm he_s he_s_imm (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 5 / 4) hFext_seam
  have hFext_inj : Injective F_ext := by
    intro z₁ z₂ hEq
    have hc : ∀ z : W_ext, (∃ p : s.M × Icc (0 : ℝ) 1, (p.2 : ℝ) < 1 ∧ z = D₁.ι₁ p) ∨ (∃ w : D₂.GluedManifold, z = D₁.ι₂ w) := by
      intro z; rcases Quotient.exists_rep z with ⟨p | w, rfl⟩
      · by_cases h1 : (p.2 : ℝ) = 1
        · refine Or.inr ⟨cL_R.bdy p.1, (congrArg D₁.ι₁ ?_).trans (D₁.ι₁_bdy_eq_ι₂_bdy p.1)⟩
          rw [cylRightCollar_bdy]; exact Prod.ext rfl (Subtype.ext h1)
        · exact Or.inl ⟨p, lt_of_le_of_ne p.2.2.2 h1, rfl⟩
      · exact Or.inr ⟨w, rfl⟩
    rcases hc z₁ with ⟨p₁, hp₁, rfl⟩ | ⟨w₁, rfl⟩ <;> rcases hc z₂ with ⟨p₂, hp₂, rfl⟩ | ⟨w₂, rfl⟩
    · have hx : p₁.1 = p₂.1 := he_s_inj (by simpa [F_ext, F_cylL] using congrArg (fun q => (PE.symm q.1).1) hEq)
      have hr : (p₁.2 : ℝ) = (p₂.2 : ℝ) := by have := congrArg Prod.snd hEq; dsimp [F_ext, F_cylL] at this; linarith
      exact congrArg D₁.ι₁ (Prod.ext hx (Subtype.ext hr))
    · exfalso; have hτ := congrArg Prod.snd hEq; dsimp [F_ext, F_cylL] at hτ; linarith [hFR_nonneg w₂]
    · exfalso; have hτ := congrArg Prod.snd hEq; dsimp [F_ext, F_cylL] at hτ; linarith [hFR_nonneg w₁]
    · exact congrArg D₁.ι₂ (hFR_inj hEq)
  -- Step 3: Boundary avoidance, `K`, `V`, and collar parameterizations `leftPt`, `rightPt`.
  have hInt_of_range : ∀ z : W_ext, -1 ≤ (F_ext z).2 → (F_ext z).2 ≤ 2 → J.IsInteriorPoint z := by
    intro z h1 h2; by_contra hnot
    have hb : z ∈ J.boundary W_ext := (J.isBoundaryPoint_iff_not_isInteriorPoint z).mpr hnot
    rw [D₁.boundary_gluedManifold enatTop_ne_zero] at hb
    rcases hb with ⟨p, ⟨hbp, hnotb⟩, rfl⟩ | ⟨w, ⟨hbw, hnotb⟩, rfl⟩
    · rcases icc_eq_zero_or_one_of_mem_boundary hbp with hr0 | hr1
      · have : (F_ext (D₁.ι₁ p)).2 = -2 := by dsimp [F_ext, F_cylL]; rw [hr0]; norm_num
        linarith
      · exact hnotb ⟨p.1, by rw [cylRightCollar_bdy]; exact Prod.ext rfl (Subtype.ext hr1.symm)⟩
    · rw [D₂.boundary_gluedManifold enatTop_ne_zero] at hbw
      rcases hbw with ⟨wb, ⟨hbW, hnotR⟩, rfl⟩ | ⟨p, ⟨hbp, hnotL⟩, rfl⟩
      · rw [B.boundary_eq] at hbW; rcases hbW with ⟨x, rfl⟩ | hR
        · exact hnotb ⟨x, rfl⟩
        · exact hnotR hR
      · rcases icc_eq_zero_or_one_of_mem_boundary hbp with hr0 | hr1
        · exact hnotL ⟨p.1, by rw [cylLeftCollar_bdy]; exact Prod.ext rfl (Subtype.ext hr0.symm)⟩
        · have : (F_ext (D₁.ι₂ (D₂.ι₂ p))).2 = 3 := by dsimp [F_ext, F_R, F_cylR]; rw [hr1]; norm_num
          linarith
  have hFext_cont : Continuous F_ext := continuous_iff_continuousAt.mpr fun z => (hFext_cd_imm z).1.continuousAt
  let K : Set U := {z : U | -1 / 2 ≤ (F_ext z.val).2 ∧ (F_ext z.val).2 ≤ 3 / 2}
  have hK_compact : IsCompact K := by
    have himg : InteriorManifold.val '' K = {z : W_ext | -1 / 2 ≤ (F_ext z).2 ∧ (F_ext z).2 ≤ 3 / 2} := by
      ext z; exact ⟨fun ⟨_, hu, h⟩ => h ▸ hu, fun hz => ⟨⟨z, hInt_of_range z (by linarith [hz.1]) (by linarith [hz.2])⟩, hz, rfl⟩⟩
    exact (InteriorManifold.isOpenEmbedding_val (n := n) (W := W_ext)).isInducing.isCompact_iff.mpr <| by
      rw [himg]
      exact ((isClosed_le continuous_const (continuous_snd.comp hFext_cont)).inter
        (isClosed_le (continuous_snd.comp hFext_cont) continuous_const)).isCompact
  let V : Set U := {z : U | -1 / 2 < (F_ext z.val).2 ∧ (F_ext z.val).2 < 3 / 2}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const (continuous_snd.comp (hFext_cont.comp InteriorManifold.continuous_val))).inter
      (isOpen_lt (continuous_snd.comp (hFext_cont.comp InteriorManifold.continuous_val)) continuous_const)
  let leftPt : s.M → ℝ → U := fun x r =>
    if h : -3 / 4 < r ∧ r < 1 / 4 then
      ⟨(D₁.seamHomeo x).symm (x, mkHalf (r + 1) (by linarith)),
        D₁.isInteriorPoint_of_mem_U_seam enatTop_ne_zero
          ((D₁.seamHomeo x).map_target ⟨by change 0 < r + 1; linarith, by change r + 1 < 2; linarith⟩)⟩
    else ⟨(D₁.seamHomeo x).symm (x, mkHalf 1 zero_le_one),
      D₁.isInteriorPoint_of_mem_U_seam enatTop_ne_zero
        ((D₁.seamHomeo x).map_target ⟨by change (0 : ℝ) < 1; norm_num, by change (1 : ℝ) < 2; norm_num⟩)⟩
  let rightPt : t.M → ℝ → U := fun y r =>
    if h : 3 / 4 < r ∧ r < 7 / 4 then
      ⟨D₁.ι₂ ((D₂.seamHomeo y).symm (y, mkHalf r (by linarith))),
        hInt_of_range _
          (by change -1 ≤ (F_R ((D₂.seamHomeo y).symm (y, mkHalf r (by linarith)))).2
              rw [hFR_seam y _ (by change 3 / 4 < r; exact h.1) (by change r < 2; linarith)]
              change -1 ≤ r + 0; linarith)
          (by change (F_R ((D₂.seamHomeo y).symm (y, mkHalf r (by linarith)))).2 ≤ 2
              rw [hFR_seam y _ (by change 3 / 4 < r; exact h.1) (by change r < 2; linarith)]
              change r + 0 ≤ 2; linarith)⟩
    else ⟨D₁.ι₂ ((D₂.seamHomeo y).symm (y, mkHalf 1 zero_le_one)),
      hInt_of_range _
        (by change -1 ≤ (F_R ((D₂.seamHomeo y).symm (y, mkHalf 1 zero_le_one))).2
            rw [hFR_seam y _ (by change 3 / 4 < (1 : ℝ); norm_num) (by change (1 : ℝ) < 2; norm_num)]
            change -1 ≤ (1 : ℝ) + 0; norm_num)
        (by change (F_R ((D₂.seamHomeo y).symm (y, mkHalf 1 zero_le_one))).2 ≤ 2
            rw [hFR_seam y _ (by change 3 / 4 < (1 : ℝ); norm_num) (by change (1 : ℝ) < 2; norm_num)]
            change (1 : ℝ) + 0 ≤ 2; norm_num)⟩
  have hL_val : ∀ x r, -3 / 4 < r → r < 1 / 4 → F_ext (leftPt x r).val = (PE (e_s x, 0), r) := fun x r h1 h2 => by
    simp only [leftPt, h1, h2, and_self, ↓reduceDIte]
    rw [hFext_seam x _ (by change 0 < r + 1; linarith) (by change r + 1 < 5 / 4; linarith)]
    exact Prod.ext rfl (by change r + 1 + (-1) = r; ring)
  have hR_val : ∀ y r, 3 / 4 < r → r < 7 / 4 → F_ext (rightPt y r).val = (PE (e_t y, 0), r) := fun y r h1 h2 => by
    simp only [rightPt, h1, h2, and_self, ↓reduceDIte, F_ext, GluingData.liftMap_ι₂]
    rw [hFR_seam y _ (by change 3 / 4 < r; exact h1) (by change r < 2; linarith)]
    exact Prod.ext rfl (by change r + 0 = r; ring)
  refine ⟨{
    U := U, L := L, K := K, K_compact := hK_compact, V := V, V_open := hV_open,
    V_sub_K := fun _ hz => ⟨hz.1.le, hz.2.le⟩,
    F := F_ext ∘ InteriorManifold.val,
    F_smooth := InteriorManifold.contMDiff_comp_val fun z => (hFext_cd_imm z).1,
    F_inj := fun z₁ z₂ h => hUext (hFext_inj h),
    F_imm := fun z => InteriorManifold.injective_mfderiv_comp_val (hFext_cd_imm z.val).1 (hFext_cd_imm z.val).2,
    K_iff := fun _ => Iff.rfl, V_iff := fun _ => Iff.rfl,
    leftPt := leftPt, rightPt := rightPt, leftPt_F := hL_val, rightPt_F := hR_val,
    leftPt_cd := fun x r h1 h2 => by
      apply contMDiffAt_to_interiorManifold
      have hsh := contMDiffAt_seamHomeo_symm D₁ x (p := (x, mkHalf (r + 1) (by linarith)))
        ⟨by change 0 < r + 1; linarith, by change r + 1 < 2; linarith⟩
      have hmk : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) J ∞ (fun p : s.M × ℝ => (p.1, mkHalfClamped (p.2 + 1))) (x, r) :=
        contMDiff_fst.contMDiffAt.prodMk ((contMDiffAt_mkHalfClamped_of_pos (by linarith : 0 < r + 1)).comp (x, r)
          (contMDiff_snd.contMDiffAt.add contMDiffAt_const))
      have hpt : mkHalfClamped (r + 1) = mkHalf (r + 1) (by linarith) := mkHalfClamped_eq_mkHalf (by linarith)
      refine ((hpt ▸ hsh).comp (x, r) hmk).congr_of_eventuallyEq (Filter.Eventually.mono
        (((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds
          (show -3 / 4 < r ∧ r < 1 / 4 from ⟨by linarith, h2⟩) : {p : s.M × ℝ | -3 / 4 < p.2 ∧ p.2 < 1 / 4} ∈ 𝓝 (x, r))
        fun ⟨x', r'⟩ hrr => ?_)
      have hr1 : -3 / 4 < r' := hrr.1; have hr2 : r' < 1 / 4 := hrr.2
      change (leftPt x' r').val = D₁.seamInvFun x (x', mkHalfClamped (r' + 1))
      simp only [leftPt, hr1, hr2, and_self, ↓reduceDIte, mkHalfClamped_eq_mkHalf (by linarith : 0 ≤ r' + 1)]
      exact seamInvFun_indep D₁ x' x ⟨by change 0 < r' + 1; linarith, by change r' + 1 < 2; linarith⟩,
    rightPt_cd := fun y r h1 h2 => by
      apply contMDiffAt_to_interiorManifold
      have hpt : mkHalfClamped r = mkHalf r (by linarith) := mkHalfClamped_eq_mkHalf (by linarith)
      let q0 : D₂.GluedManifold := (D₂.seamHomeo y).symm (y, mkHalfClamped r)
      have hq0_nbdy : q0 ∉ Set.range D₁.c₂.bdy := by
        rintro ⟨x, hx⟩
        have hτ0 : (F_R q0).2 = r + 0 := by
          dsimp only [q0]; rw [hpt, hFR_seam y _ (by change 3 / 4 < r; exact h1) (by change r < 2; linarith)]; rfl
        have hτx : (F_R (D₁.c₂.bdy x)).2 = 0 := by
          have h := BM.on_left x 0 (by change (0 : ℝ) < 1; norm_num) (by change (0 : ℝ) ≤ 1 / 4; norm_num)
          change (BM.F_W (B.leftCollar.val ⟨(x, 0), _⟩)).2 = 0; rw [h]; rfl
        rw [hx] at hτx; linarith
      have hι₂_sub : ContMDiffAt J J ∞ (D₁.ι₂ ∘ (Subtype.val : D₁.complBdy₂Open → D₂.GluedManifold)) ⟨q0, hq0_nbdy⟩ :=
        contMDiff_subtype_val.contMDiffAt.comp (⟨q0, hq0_nbdy⟩ : D₁.complBdy₂Open) D₁.openEmbedRightDiffeo.contMDiffAt
      have hι₂_cd : ContMDiffAt J J ∞ D₁.ι₂ q0 :=
        (contMDiffAt_subtype_iff (U := D₁.complBdy₂Open) (f := D₁.ι₂) (x := ⟨q0, hq0_nbdy⟩)).mp hι₂_sub
      have hsh := contMDiffAt_seamHomeo_symm D₂ y (p := (y, mkHalfClamped r))
        ⟨by rw [hpt]; change 0 < r; linarith, by rw [hpt]; change r < 2; linarith⟩
      have hmk : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) J ∞ (fun p : t.M × ℝ => (p.1, mkHalfClamped p.2)) (y, r) :=
        contMDiff_fst.contMDiffAt.prodMk ((contMDiffAt_mkHalfClamped_of_pos (by linarith : 0 < r)).comp (y, r) contMDiff_snd.contMDiffAt)
      refine (hι₂_cd.comp (y, r) (hsh.comp (y, r) hmk)).congr_of_eventuallyEq (Filter.Eventually.mono
        (((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds
          (show 3 / 4 < r ∧ r < 7 / 4 from ⟨h1, by linarith⟩) : {p : t.M × ℝ | 3 / 4 < p.2 ∧ p.2 < 7 / 4} ∈ 𝓝 (y, r))
        fun ⟨y', r'⟩ hrr => ?_)
      have hr1 : 3 / 4 < r' := hrr.1; have hr2 : r' < 7 / 4 := hrr.2
      change (rightPt y' r').val = D₁.ι₂ (D₂.seamInvFun y (y', mkHalfClamped r'))
      simp only [rightPt, hr1, hr2, and_self, ↓reduceDIte, mkHalfClamped_eq_mkHalf (by linarith : 0 ≤ r')]
      exact congrArg D₁.ι₂ (seamInvFun_indep D₂ y' y ⟨by change 0 < r'; linarith, by change r' < 2; linarith⟩),
    mid_band := fun z hz hnotL hnotR => by
      constructor
      · by_contra hlt; push Not at hlt
        have hr : -3 / 4 < (F_ext z.val).2 ∧ (F_ext z.val).2 < 1 / 4 := ⟨by linarith [hz.1], hlt⟩
        have hcap : ∃ x : s.M, z = leftPt x (F_ext z.val).2 := by
          rcases Quotient.exists_rep z.val with ⟨p | w, hrep⟩
          · exact ⟨p.1, hUext (hFext_inj (by rw [hL_val p.1 _ hr.1 hr.2, ← hrep]; rfl))⟩
          · rcases Quotient.exists_rep w with ⟨wb | p, hrep2⟩
            · have hτW : (BM.F_W wb).2 < 1 / 4 := by
                have : (F_ext z.val).2 = (BM.F_W wb).2 := by rw [← hrep, ← hrep2]; rfl
                linarith
              obtain ⟨x, hx⟩ := BM.left_capture wb hτW
              exact ⟨x, hUext (hFext_inj (by rw [hL_val x _ hr.1 hr.2, ← hrep, ← hrep2]; exact hx))⟩
            · exfalso; have : (F_ext z.val).2 = 1 + 2 * (p.2 : ℝ) := by rw [← hrep, ← hrep2]; rfl
              linarith [p.2.2.1]
        rcases hcap with ⟨x, hx⟩; exact hnotL ⟨x, (F_ext z.val).2, hr.1, hr.2, hx⟩
      · by_contra hgt; push Not at hgt
        change 1 - 1 / 4 < (F_ext z.val).2 at hgt
        have hr : 3 / 4 < (F_ext z.val).2 ∧ (F_ext z.val).2 < 7 / 4 := ⟨by linarith, by linarith [hz.2]⟩
        have hcap : ∃ y : t.M, z = rightPt y (F_ext z.val).2 := by
          rcases Quotient.exists_rep z.val with ⟨p | w, hrep⟩
          · exfalso; have : (F_ext z.val).2 = (-2 : ℝ) + 2 * (p.2 : ℝ) := by rw [← hrep]; rfl
            linarith [p.2.2.2]
          · rcases Quotient.exists_rep w with ⟨wb | p, hrep2⟩
            · have hτW : 3 / 4 < (BM.F_W wb).2 := by
                have : (F_ext z.val).2 = (BM.F_W wb).2 := by rw [← hrep, ← hrep2]; rfl
                linarith
              obtain ⟨y, hy⟩ := BM.right_capture wb hτW
              exact ⟨y, hUext (hFext_inj (by rw [hR_val y _ hr.1 hr.2, ← hrep, ← hrep2]; exact hy))⟩
            · exact ⟨p.1, hUext (hFext_inj (by rw [hR_val p.1 _ hr.1 hr.2, ← hrep, ← hrep2]; rfl))⟩
        rcases hcap with ⟨y, hy⟩; exact hnotR ⟨y, (F_ext z.val).2, by linarith [hr.1], hr.2, hy⟩ }⟩

end ExternalGluing

/-! ### 2. Main collared bordism extension theorem -/

/-- Any smooth collared bordism `B : SmoothBordism s t` between closed `n`-manifolds embedded in
`ℝ^{n+k}` (`n + 1 < k`) admits a boundaryless collared bordism extension in `ℝ^{n+k+1}`. -/
theorem exists_collared_bordism_extension {n k : ℕ} (hnk : n + 1 < k)
    {s t : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)} (B : SmoothBordism s t)
    {e_s : s.M → EuclideanSpace ℝ (Fin (n + k))}
    (he_s : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_s) (he_s_inj : Injective e_s)
    (he_s_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_s x))
    {e_t : t.M → EuclideanSpace ℝ (Fin (n + k))}
    (he_t : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_t) (he_t_inj : Injective e_t)
    (he_t_imm : ∀ y, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_t y)) :
    Nonempty (CollaredBordismData e_s e_t) := by
  obtain ⟨G⟩ := exists_gluedExtData B he_s he_s_inj he_s_imm he_t he_t_inj he_t_imm
  let π₁ : (EuclideanSpace ℝ (Fin (n + k + G.L)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + k + G.L)) :=
    ContinuousLinearMap.fst ℝ _ _
  let π₂ : (EuclideanSpace ℝ (Fin (n + k + G.L)) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ _ _
  obtain ⟨δ', hδ'0, hδ'le, f', τ', hf', hτ', h_inj, h_imm, hL', hR', hmid'⟩ :=
    exists_bordism_shear_drop (e_s := e_s) (e_t := e_t) (leftPt := G.leftPt) (rightPt := G.rightPt)
      hnk G.K_compact G.L (1 / 4) (by norm_num) le_rfl (fun z => (G.F z).1) (fun z => (G.F z).2)
      (π₁.contDiff.contMDiff.comp G.F_smooth) (π₂.contDiff.contMDiff.comp G.F_smooth)
      (fun z₁ _ z₂ _ h => G.F_inj h)
      (fun z _ v hfv hτv => by
        apply G.F_imm z; rw [map_zero]
        have h1 := (π₁.hasFDerivAt.hasMFDerivAt.comp z ((G.F_smooth z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        have h2 := (π₂.hasFDerivAt.hasMFDerivAt.comp z ((G.F_smooth z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        exact Prod.ext ((DFunLike.congr_fun h1 v).symm.trans hfv) ((DFunLike.congr_fun h2 v).symm.trans hτv))
      (fun x r h1 h2 => ⟨(congrArg Prod.fst (G.leftPt_F x r h1 h2)).trans (packEquiv_zero (n + k) G.L (e_s x)),
        congrArg Prod.snd (G.leftPt_F x r h1 h2)⟩)
      (fun y r h1 h2 => ⟨(congrArg Prod.fst (G.rightPt_F y r h1 h2)).trans (packEquiv_zero (n + k) G.L (e_t y)),
        congrArg Prod.snd (G.rightPt_F y r h1 h2)⟩)
      G.mid_band
  let E : G.U → EuclideanSpace ℝ (Fin (n + k + 1)) := fun z => snocVec (n + k) (f' z, τ' z)
  have hE_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E :=
    (snocVec (n + k)).contDiff.contMDiff.comp (hf'.prodMk_space hτ')
  let pr : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k)) := projVec (Nat.le_succ (n + k))
  let lc : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (n + k))
  have hE_imm : ∀ z ∈ G.K, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z) := fun z hz v₁ v₂ hv => by
    apply sub_eq_zero.mp
    have hv0 : mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    have h1 := (pr.hasFDerivAt.hasMFDerivAt.comp z ((hE_cd z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h2 := (lc.hasFDerivAt.hasMFDerivAt.comp z ((hE_cd z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [show (pr ∘ E) = f' from funext fun _ => projVec_snocVec _ _] at h1
    rw [show (lc ∘ E) = τ' from funext fun _ => snocVec_last _ _] at h2
    exact h_imm z hz (v₁ - v₂)
      ((DFunLike.congr_fun h1 (v₁ - v₂)).trans (by change pr (mfderiv _ _ E z (v₁ - v₂)) = 0; rw [hv0]; exact map_zero pr))
      ((DFunLike.congr_fun h2 (v₁ - v₂)).trans (by change lc (mfderiv _ _ E z (v₁ - v₂)) = 0; rw [hv0]; exact map_zero lc))
  refine ⟨{
    U := G.U, K := G.K, K_compact := G.K_compact, V := G.V, V_open := G.V_open, V_sub_K := G.V_sub_K,
    E := E, E_smooth := hE_cd, E_inj := fun z₁ hz₁ z₂ hz₂ hEq => h_inj hz₁ hz₂ ((snocVec (n + k)).injective hEq),
    E_imm := hE_imm, δ := δ', δ_pos := hδ'0, δ_le := hδ'le,
    mem_V_of_last := fun z hz hlo hhi => by
      have hlo' : -1 / 4 ≤ τ' z := by simpa [E] using hlo
      have hhi' : τ' z ≤ 5 / 4 := by simpa [E] using hhi
      have hzK := (G.K_iff z).mp hz
      rw [G.V_iff]; refine ⟨lt_of_le_of_ne hzK.1 fun hEq => ?_, lt_of_le_of_ne hzK.2 fun hEq => ?_⟩
      · have hcap : ∃ x : s.M, z = G.leftPt x (-1 / 2) := by
          by_contra hnot
          have hFz : (G.F z).2 = -1 / 2 := by linarith
          have hm := G.mid_band z hz (fun ⟨x, r, hr1, hr2, hzEq⟩ => by
            have hτr := congrArg Prod.snd (G.leftPt_F x r hr1 hr2); dsimp only at hτr; rw [← hzEq, hFz] at hτr
            exact hnot ⟨x, by rw [hzEq, ← hτr]⟩)
            (fun ⟨y, r, hr1, hr2, hzEq⟩ => by
              have hτr := congrArg Prod.snd (G.rightPt_F y r (by linarith) hr2); rw [← hzEq] at hτr; linarith)
          linarith
        rcases hcap with ⟨x, rfl⟩; linarith [(hL' x (-1 / 2) (by norm_num) (by norm_num)).2]
      · have hcap : ∃ y : t.M, z = G.rightPt y (3 / 2) := by
          by_contra hnot
          have hFz : (G.F z).2 = 3 / 2 := by linarith
          have hm := G.mid_band z hz (fun ⟨x, r, hr1, hr2, hzEq⟩ => by
            have hτr := congrArg Prod.snd (G.leftPt_F x r hr1 hr2); rw [← hzEq] at hτr; linarith)
            (fun ⟨y, r, hr1, hr2, hzEq⟩ => by
              have hτr := congrArg Prod.snd (G.rightPt_F y r (by linarith) hr2); dsimp only at hτr; rw [← hzEq, hFz] at hτr
              exact hnot ⟨y, by rw [hzEq, ← hτr]⟩)
          linarith
        rcases hcap with ⟨y, rfl⟩; linarith [(hR' y (3 / 2) (by norm_num) (by norm_num)).2]
    leftPt := G.leftPt,
    leftPt_mem_K := fun x r h1 h2 => (G.K_iff _).mpr (by rw [G.leftPt_F x r (by linarith) (by linarith)]; exact ⟨h1, by linarith⟩),
    leftPt_E := fun x r h1 h2 => by have h := hL' x r (by linarith) (by linarith); simp [E, h.1, h.2],
    rightPt := G.rightPt,
    rightPt_mem_K := fun y r h1 h2 => (G.K_iff _).mpr (by rw [G.rightPt_F y r (by linarith) (by linarith)]; exact ⟨by linarith, h2⟩),
    rightPt_E := fun y r h1 h2 => by have h := hR' y r (by linarith) (by linarith); simp [E, h.1, h.2],
    left_collar_capture := fun z hz _ h2 => by
      have hτ2 : τ' z < δ' := by simpa [E] using h2
      by_contra hnot
      have hnotL : ¬ ∃ x r, -3 / 4 < r ∧ r < δ' ∧ z = G.leftPt x r := by
        rintro ⟨x, r, hr1, hr2, rfl⟩; exact hnot ⟨x, by simp [E, (hL' x r hr1 (by linarith)).2]⟩
      have hnotR : ¬ ∃ y r, 1 - δ' < r ∧ r < 7 / 4 ∧ z = G.rightPt y r := by
        rintro ⟨y, r, hr1, hr2, rfl⟩; linarith [(hR' y r (by linarith) hr2).2]
      linarith [(hmid' z hz hnotL hnotR).1],
    left_normalSubspace := fun x r h1 h2 v =>
      normalSubspace_of_straight_chart he_s he_s_imm hE_cd (G.leftPt_cd x r h1 (lt_of_lt_of_le h2 hδ'le))
        (hE_imm _ ((G.K_iff _).mpr (by rw [G.leftPt_F x r (by linarith) (by linarith [hδ'le])]; exact ⟨h1.le, by linarith [hδ'le]⟩)))
        (Filter.Eventually.mono
          (((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds
            (show -3 / 4 < r ∧ r < 1 / 4 from ⟨by linarith, by linarith [hδ'le]⟩) :
            {p : s.M × ℝ | -3 / 4 < p.2 ∧ p.2 < 1 / 4} ∈ 𝓝 (x, r))
          fun p hp => by have h := hL' p.1 p.2 hp.1 hp.2; change E (G.leftPt p.1 p.2) = _; simp [E, h.1, h.2]) v,
    right_collar_capture := fun z hz h1 _ => by
      have hτ1 : 1 - δ' < τ' z := by simpa [E] using h1
      by_contra hnot
      have hnotL : ¬ ∃ x r, -3 / 4 < r ∧ r < δ' ∧ z = G.leftPt x r := by
        rintro ⟨x, r, hr1, hr2, rfl⟩; linarith [(hL' x r hr1 (by linarith)).2]
      have hnotR : ¬ ∃ y r, 1 - δ' < r ∧ r < 7 / 4 ∧ z = G.rightPt y r := by
        rintro ⟨y, r, hr1, hr2, rfl⟩; exact hnot ⟨y, by simp [E, (hR' y r (by linarith) hr2).2]⟩
      linarith [(hmid' z hz hnotL hnotR).2],
    right_normalSubspace := fun y r h1 h2 v =>
      normalSubspace_of_straight_chart he_t he_t_imm hE_cd (G.rightPt_cd y r (by linarith [hδ'le]) h2)
        (hE_imm _ ((G.K_iff _).mpr (by rw [G.rightPt_F y r (by linarith [hδ'le]) (by linarith)]; exact ⟨by linarith [hδ'le], h2.le⟩)))
        (Filter.Eventually.mono
          (((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)).mem_nhds
            (show 3 / 4 < r ∧ r < 7 / 4 from ⟨by linarith [hδ'le], by linarith⟩) :
            {p : t.M × ℝ | 3 / 4 < p.2 ∧ p.2 < 7 / 4} ∈ 𝓝 (y, r))
          fun p hp => by have h := hR' p.1 p.2 hp.1 hp.2; change E (G.rightPt p.1 p.2) = _; simp [E, h.1, h.2]) v }⟩

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
