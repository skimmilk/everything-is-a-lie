/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismGluingAlgebra

/-!
# Collar Stretching and Cylinder Double Null-Bordism

Constructs the full-boundary cylinder collar `cylCollarSum` on `N × [0, 1]`, the smooth
collar-stretch diffeomorphism

  `collarStretchDiffeo : M ∪_N (N × [0, 1]) ≃ₘ^∞ M`,

and proves `cylinder_double_nullBordant`: for any compact smooth `(d + 1)`-manifold with
boundary `M` and continuous `f : M → X`, the closed glued manifold
`(M ⊕ M) ∪_{∂M ⊕ ∂M} (∂M × [0, 1])` vanishes in `UnorientedBordismGroup (d + 1) X`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. 1D Smooth Collar-Stretch Profile `stretchPsi` and Inverse `stretchPsiInv` -/

section StretchProfile

/-- Smooth strictly increasing reparametrization `[0, 3) → [0, 1)` satisfying
`stretchPsi s = s / 12` for `s ≤ 19 / 8` and `stretchPsi s = s - 2` for `s ≥ 5 / 2`. -/
def stretchPsi (s : ℝ) : ℝ :=
  s / 12 + smoothStep (19 / 8) (5 / 2) s * (11 / 12 * s - 2)

lemma contDiff_stretchPsi : ContDiff ℝ ∞ stretchPsi :=
  (contDiff_id.div_const 12).add (((Real.smoothTransition.contDiff).comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

lemma stretchPsi_of_le {s : ℝ} (hs : s ≤ 19 / 8) : stretchPsi s = s / 12 := by
  unfold stretchPsi smoothStep; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))]; ring

lemma stretchPsi_of_ge {s : ℝ} (hs : 5 / 2 ≤ s) : stretchPsi s = s - 2 := by
  unfold stretchPsi smoothStep; rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 2 - 19 / 8)]; linarith)]; ring

lemma deriv_stretchPsi_pos (s : ℝ) : 0 < deriv stretchPsi s := by
  by_cases hlt : s < 19 / 8
  · have hev : stretchPsi =ᶠ[𝓝 s] fun t ↦ t / 12 := by filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht; exact stretchPsi_of_le (le_of_lt ht)
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 12) (1 / 12) s := (hasDerivAt_id s).div_const 12
    rw [hev.deriv_eq, h1.deriv]; norm_num
  · push Not at hlt
    have hst : HasDerivAt (smoothStep (19 / 8) (5 / 2)) (deriv Real.smoothTransition ((s - 19 / 8) / (5 / 2 - 19 / 8)) * (1 / (5 / 2 - 19 / 8))) s :=
      ((Real.smoothTransition.contDiff.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) _).hasDerivAt).comp s (((hasDerivAt_id s).sub_const _).div_const _)
    have hmul : HasDerivAt (fun t : ℝ ↦ 11 / 12 * t - 2) (11 / 12) s := by simpa using ((hasDerivAt_id s).const_mul (11 / 12)).sub_const 2
    have htot := ((hasDerivAt_id s).div_const 12).add (hst.mul hmul)
    have hEqF : stretchPsi = (fun x : ℝ ↦ id x / 12) + smoothStep (19 / 8) (5 / 2) * (fun t : ℝ ↦ 11 / 12 * t - 2) := rfl
    rw [hEqF, htot.deriv]
    have ht1 : 0 ≤ deriv Real.smoothTransition ((s - 19 / 8) / (5 / 2 - 19 / 8)) * (1 / (5 / 2 - 19 / 8)) * (11 / 12 * s - 2) :=
      mul_nonneg (mul_nonneg (deriv_smoothTransition_mem_Icc _).1 (by norm_num)) (by linarith)
    have ht2 : 0 ≤ smoothStep (19 / 8) (5 / 2) s * (11 / 12) := mul_nonneg (Real.smoothTransition.nonneg _) (by norm_num)
    linarith

lemma strictMono_stretchPsi : StrictMono stretchPsi := strictMono_of_deriv_pos deriv_stretchPsi_pos
lemma stretchPsi_mapsTo_Ioo : MapsTo stretchPsi (Ioo (-1) 4) (Ioo (-1 / 12) 2) := fun s hs ↦
  ⟨(by rw [stretchPsi_of_le (by norm_num)] : stretchPsi (-1) = -1 / 12) ▸ strictMono_stretchPsi hs.1,
   (by rw [stretchPsi_of_ge (by norm_num)]; norm_num : stretchPsi 4 = 2) ▸ strictMono_stretchPsi hs.2⟩
lemma stretchPsi_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ stretchPsi s :=
  (by rw [stretchPsi_of_le (by norm_num)]; norm_num : stretchPsi 0 = 0) ▸ strictMono_stretchPsi.monotone hs
lemma stretchPsi_lt_one {s : ℝ} (hs : s < 3) : stretchPsi s < 1 :=
  (by rw [stretchPsi_of_ge (by norm_num)]; norm_num : stretchPsi 3 = 1) ▸ strictMono_stretchPsi hs

private lemma exists_stretchPsi_preimage {y : ℝ} (hy : y ∈ Ioo (-1 / 12 : ℝ) 2) :
    ∃ s ∈ Ioo (-1 : ℝ) 4, stretchPsi s = y := by
  have h1 : stretchPsi (-1) = -1 / 12 := by rw [stretchPsi_of_le (by norm_num)]
  have h2 : stretchPsi 4 = 2 := by rw [stretchPsi_of_ge (by norm_num)]; norm_num
  exact intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 4) contDiff_stretchPsi.continuous.continuousOn
    ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Inverse of `stretchPsi` on `(-1 / 12, 2)`. -/
def stretchPsiInv (y : ℝ) : ℝ :=
  if hy : y ∈ Ioo (-1 / 12 : ℝ) 2 then Classical.choose (exists_stretchPsi_preimage hy) else 0

lemma stretchPsiInv_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (-1 / 12 : ℝ) 2) : stretchPsiInv y ∈ Ioo (-1 : ℝ) 4 := by
  unfold stretchPsiInv; rw [dif_pos hy]; exact (Classical.choose_spec (exists_stretchPsi_preimage hy)).1

lemma stretchPsi_stretchPsiInv {y : ℝ} (hy : y ∈ Ioo (-1 / 12 : ℝ) 2) : stretchPsi (stretchPsiInv y) = y := by
  unfold stretchPsiInv; rw [dif_pos hy]; exact (Classical.choose_spec (exists_stretchPsi_preimage hy)).2

lemma stretchPsiInv_stretchPsi {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 4) : stretchPsiInv (stretchPsi s) = s :=
  strictMono_stretchPsi.injective (stretchPsi_stretchPsiInv (stretchPsi_mapsTo_Ioo hs))

lemma stretchPsiInv_strictMonoOn : StrictMonoOn stretchPsiInv (Ioo (-1 / 12 : ℝ) 2) := fun a ha b hb hab ↦ by
  by_contra h; push Not at h
  have := strictMono_stretchPsi.monotone h
  rw [stretchPsi_stretchPsiInv ha, stretchPsi_stretchPsiInv hb] at this; linarith

lemma stretchPsiInv_of_le {y : ℝ} (hy1 : -1 / 12 < y) (hy2 : y ≤ 19 / 96) : stretchPsiInv y = 12 * y := by
  have h1 : stretchPsi (12 * y) = y := by rw [stretchPsi_of_le (by linarith)]; ring
  calc stretchPsiInv y = stretchPsiInv (stretchPsi (12 * y)) := by rw [h1]
    _ = 12 * y := stretchPsiInv_stretchPsi ⟨by linarith, by linarith⟩

lemma stretchPsiInv_of_ge {y : ℝ} (hy1 : 1 / 2 ≤ y) (hy2 : y < 2) : stretchPsiInv y = y + 2 := by
  have h1 : stretchPsi (y + 2) = y := by rw [stretchPsi_of_ge (by linarith)]; ring
  calc stretchPsiInv y = stretchPsiInv (stretchPsi (y + 2)) := by rw [h1]
    _ = y + 2 := stretchPsiInv_stretchPsi ⟨by linarith, by linarith⟩

lemma contDiffOn_stretchPsiInv : ContDiffOn ℝ ∞ stretchPsiInv (Ioo (-1 / 12 : ℝ) 2) :=
  contDiffOn_inv_of_deriv_ne_zero isOpen_Ioo isOpen_Ioo contDiff_stretchPsi.contDiffOn
    (fun s _ ↦ (deriv_stretchPsi_pos s).ne') (fun _ hy ↦ stretchPsiInv_mem_Ioo hy)
    (fun _ hy ↦ stretchPsi_stretchPsiInv hy)
    (continuousOn_inv_of_strictMonoOn (strictMono_stretchPsi.strictMonoOn _) stretchPsi_mapsTo_Ioo
      (fun _ hy ↦ stretchPsiInv_mem_Ioo hy) (fun _ hy ↦ stretchPsi_stretchPsiInv hy))

end StretchProfile

/-! ### 2. Full-Boundary Cylinder Collar `cylCollarSum` -/

section CylCollar

variable {d : ℕ}

/-- Full-boundary collar of `N ⊕ N` into `N × [0, 1]`. -/
def cylCollarSum (N : Type*) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] : BoundaryCollar (𝓡 d) ∞ (N ⊕ N) (N × Icc (0 : ℝ) 1) :=
  (cylLeftCollar (𝓡 d) ∞ N).sumDisjoint (cylRightCollar (𝓡 d) ∞ N) (disjoint_cylCollars (𝓡 d) ∞ N)

lemma range_cylCollarSum_bdy (N : Type*) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] :
    Set.range (cylCollarSum (d := d) N).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (N × Icc (0 : ℝ) 1) := by
  rw [boundary_product]; ext ⟨x, t⟩; constructor
  · rintro ⟨x' | x', h⟩
    · have h0 : (x', (⊥ : Icc (0 : ℝ) 1)) = (x, t) := by
        rw [← cylLeftCollar_bdy (𝓡 d) ∞ N x']; exact h
      rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; exact ⟨mem_univ _, Or.inl rfl⟩
    · have h1 : (x', (⊤ : Icc (0 : ℝ) 1)) = (x, t) := by
        rw [← cylRightCollar_bdy (𝓡 d) ∞ N x']; exact h
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; exact ⟨mem_univ _, Or.inr rfl⟩
  · rintro ⟨_, rfl | rfl⟩
    · exact ⟨.inl x, cylLeftCollar_bdy (𝓡 d) ∞ N x⟩
    · exact ⟨.inr x, cylRightCollar_bdy (𝓡 d) ∞ N x⟩

lemma cylCollarSum_splitSumLeft_target_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] (p : N × Icc (0 : ℝ) 1) :
    p ∈ (cylCollarSum (d := d) N).splitSumLeft.target ↔ (p.2 : ℝ) < 1 / 2 := by
  constructor
  · intro hp
    have hval := (cylCollarSum (d := d) N).splitSumLeft.val_symmVal ⟨p, hp⟩
    have hlt := (cylCollarSum (d := d) N).splitSumLeft.symmVal_mem_collar ⟨p, hp⟩
    have h2 : (((cylCollarSum (d := d) N).splitSumLeft.symmVal ⟨p, hp⟩).2.1 0) / 2 = (p.2 : ℝ) :=
      congrArg (fun q : N × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ)) hval
    linarith
  · intro hp
    have hv : (cylCollarSum (d := d) N).splitSumLeft.val
        ⟨(p.1, mkHalf (2 * p.2.1) (mul_nonneg zero_le_two p.2.2.1)), by change 2 * (p.2 : ℝ) < 1; linarith⟩ = p := by
      refine Prod.ext rfl ?_; ext; change (2 * (p.2 : ℝ)) / 2 = p.2; ring
    exact hv ▸ (cylCollarSum (d := d) N).splitSumLeft.val_mem_target _

lemma cylCollarSum_splitSumLeft_symmVal {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {p : N × Icc (0 : ℝ) 1} (hp : p ∈ (cylCollarSum (d := d) N).splitSumLeft.target) :
    (cylCollarSum (d := d) N).splitSumLeft.symmVal ⟨p, hp⟩ =
      (p.1, mkHalf (2 * p.2.1) (mul_nonneg zero_le_two p.2.2.1)) := by
  have hlt : (p.2 : ℝ) < 1 / 2 := (cylCollarSum_splitSumLeft_target_iff p).mp hp
  have hv : (cylCollarSum (d := d) N).splitSumLeft.val
      ⟨(p.1, mkHalf (2 * p.2.1) (mul_nonneg zero_le_two p.2.2.1)), by change 2 * (p.2 : ℝ) < 1; linarith⟩ = p := by
    refine Prod.ext rfl ?_; ext; change (2 * (p.2 : ℝ)) / 2 = p.2; ring
  exact congrArg Subtype.val ((cylCollarSum (d := d) N).splitSumLeft.toDiffeomorph.injective
    (Subtype.ext (((cylCollarSum (d := d) N).splitSumLeft.val_symmVal ⟨p, hp⟩).trans hv.symm)))

end CylCollar

/-! ### 3. Collar-Stretch Diffeomorphism `M ∪_N (N × [0, 1]) ≃ₘ^∞ M` and Cylinder Double Null-Bordism -/

section CollarStretch

variable {d : ℕ} {N M : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]

omit [IsManifold (𝓡 d) ∞ N] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
private lemma isOpen_collarOut (c : BoundaryCollar (𝓡 d) ∞ N M) :
    IsOpen {p : M | ∀ hp : p ∈ c.target, 3 / 4 < (c.symmVal ⟨p, hp⟩).2.1 0} := by
  have hcomp : IsCompact (c.val '' {q : collarOpen N | q.1.2.1 0 ≤ 3 / 4}) := by
    let K : Set (N × EuclideanHalfSpace 1) := univ ×ˢ {t | t.1 0 ≤ 3 / 4}
    have hK : IsCompact K := by
      have hH : IsCompact ({t : EuclideanHalfSpace 1 | t.1 0 ≤ 3 / 4} : Set (EuclideanHalfSpace 1)) := by
        have hI : IsCompact ((fun r : ℝ ↦ mkHalfClamped r) '' Icc (0 : ℝ) (3 / 4)) :=
          isCompact_Icc.image continuous_mkHalfClamped
        convert hI using 1; ext t; constructor
        · intro ht; exact ⟨t.1 0, ⟨t.2, ht⟩, mkHalfClamped_of_nonneg t⟩
        · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; change max r 0 ≤ 3 / 4; rwa [max_eq_left hr0]
      exact (isCompact_univ (X := N)).prod hH
    let emb : K → collarOpen N := fun q ↦ ⟨q.1, lt_of_le_of_lt (show q.1.2.1 0 ≤ 3 / 4 from q.2.2) (by norm_num)⟩
    have heq : c.val '' {q : collarOpen N | q.1.2.1 0 ≤ 3 / 4} = (fun q : K ↦ c.val (emb q)) '' univ := by
      ext p; constructor
      · rintro ⟨⟨q, hq⟩, hle, rfl⟩; exact ⟨⟨q, mem_univ _, hle⟩, mem_univ _, rfl⟩
      · rintro ⟨⟨q, _, hle⟩, _, rfl⟩; exact ⟨⟨q, lt_of_le_of_lt (show q.2.1 0 ≤ 3 / 4 from hle) (by norm_num)⟩, hle, rfl⟩
    rw [heq]
    have hemb : Continuous emb :=
      Continuous.subtype_mk (continuous_subtype_val : Continuous (fun q : K ↦ q.1))
        (fun q ↦ show q.1 ∈ collarOpen N from lt_of_le_of_lt (show q.1.2.1 0 ≤ 3 / 4 from q.2.2) (by norm_num))
    have hcont : Continuous (fun q : K ↦ c.val (emb q)) :=
      (continuous_subtype_val.comp c.toDiffeomorph.continuous).comp hemb
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact isCompact_univ.image hcont
  convert hcomp.isClosed.isOpen_compl using 1; ext p; constructor
  · rintro hp ⟨⟨q, hq⟩, hle, rfl⟩
    have h1 := hp (c.val_mem_target ⟨q, hq⟩)
    have hle' : q.2.1 0 ≤ 3 / 4 := hle
    rw [c.symmVal_val ⟨q, hq⟩] at h1; linarith
  · intro hp hm; by_contra hle; push Not at hle
    exact hp ⟨⟨c.symmVal ⟨p, hm⟩, c.symmVal_mem_collar ⟨p, hm⟩⟩, hle, c.val_symmVal ⟨p, hm⟩⟩

private def stretchToFun (c : BoundaryCollar (𝓡 d) ∞ N M)
    (hclM : IsClosed (Set.range c.bdy)) (hclL : IsClosed (Set.range (cylCollarSum (d := d) N).splitSumLeft.bdy)) :
    (splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL).GluedManifold → M :=
  (splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL).liftMap
    (fun p ↦ if hp : p ∈ c.target then
      let q := c.symmVal ⟨p, hp⟩
      c.val ⟨(q.1, mkHalf (stretchPsi (2 + q.2.1 0)) (stretchPsi_nonneg (by linarith [q.2.2]))),
        by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; exact stretchPsi_lt_one (by linarith [c.symmVal_mem_collar ⟨p, hp⟩])⟩ else p)
    (fun pt ↦ c.val ⟨(pt.1, mkHalf (stretchPsi (2 * (1 - pt.2.1))) (stretchPsi_nonneg (by linarith [pt.2.2.2]))),
      by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; exact stretchPsi_lt_one (by linarith [pt.2.2.1])⟩)
    (fun x ↦ by
      have hsb : c.symmVal ⟨c.bdy x, c.bdy_mem_target x⟩ = (x, 0) := c.symmVal_bdy x
      have hcy : ((cylCollarSum (d := d) N).splitSumLeft.bdy x) = (x, (⊥ : Icc (0 : ℝ) 1)) := cylLeftCollar_bdy (𝓡 d) ∞ N x
      let rhs : M := c.val ⟨(x, mkHalf (stretchPsi 2) (stretchPsi_nonneg (by norm_num))),
        by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; exact stretchPsi_lt_one (by norm_num)⟩
      have h1 : (if hp : c.bdy x ∈ c.target then
          let q := c.symmVal ⟨c.bdy x, hp⟩
          c.val ⟨(q.1, mkHalf (stretchPsi (2 + q.2.1 0)) (stretchPsi_nonneg (by linarith [q.2.2]))),
            by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; exact stretchPsi_lt_one (by linarith [c.symmVal_mem_collar ⟨c.bdy x, hp⟩])⟩ else c.bdy x) = rhs := by
        rw [dif_pos (c.bdy_mem_target x)]
        refine congrArg c.val (Subtype.ext (Prod.ext (by change (c.symmVal ⟨c.bdy x, c.bdy_mem_target x⟩).1 = x; rw [hsb]) ?_))
        ext i; rw [Subsingleton.elim i 0]; simp only [mkHalf_val_zero]
        have h0 : (c.symmVal ⟨c.bdy x, c.bdy_mem_target x⟩).2.1 0 = 0 := by rw [hsb]; rfl
        rw [h0, add_zero]
      have h2 : c.val ⟨(((cylCollarSum (d := d) N).splitSumLeft.bdy x).1,
            mkHalf (stretchPsi (2 * (1 - ((cylCollarSum (d := d) N).splitSumLeft.bdy x).2.1)))
              (stretchPsi_nonneg (by linarith [((cylCollarSum (d := d) N).splitSumLeft.bdy x).2.2.2]))),
            by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; exact stretchPsi_lt_one (by linarith [((cylCollarSum (d := d) N).splitSumLeft.bdy x).2.2.1])⟩ = rhs := by
        refine congrArg c.val (Subtype.ext (Prod.ext (by change ((cylCollarSum (d := d) N).splitSumLeft.bdy x).1 = x; rw [hcy]) ?_))
        ext i; rw [Subsingleton.elim i 0]; simp only [mkHalf_val_zero]
        have h0 : (((cylCollarSum (d := d) N).splitSumLeft.bdy x).2 : ℝ) = 0 := congrArg (fun p : N × Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) hcy
        rw [h0]; congr 1; ring
      exact h1.trans h2.symm)

private def stretchInvFun (c : BoundaryCollar (𝓡 d) ∞ N M)
    (hclM : IsClosed (Set.range c.bdy)) (hclL : IsClosed (Set.range (cylCollarSum (d := d) N).splitSumLeft.bdy)) :
    M → (splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL).GluedManifold :=
  let D := splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL
  fun p ↦ if hp : p ∈ c.target then
    let q := c.symmVal ⟨p, hp⟩
    let s := stretchPsiInv (q.2.1 0)
    have hqI : q.2.1 0 ∈ Ioo (-1 / 12 : ℝ) 2 := ⟨by linarith [q.2.2], by linarith [c.symmVal_mem_collar ⟨p, hp⟩]⟩
    have hs0 : 0 ≤ s := by
      have h0 : stretchPsiInv 0 = 0 := by rw [stretchPsiInv_of_le (by norm_num) (by norm_num)]; ring
      exact h0 ▸ stretchPsiInv_strictMonoOn.monotoneOn (by norm_num) hqI q.2.2
    have hs3 : s < 3 := by
      have h3 : stretchPsiInv 1 = 3 := by rw [stretchPsiInv_of_ge (by norm_num) (by norm_num)]; ring
      exact h3 ▸ stretchPsiInv_strictMonoOn hqI (by norm_num) (c.symmVal_mem_collar ⟨p, hp⟩)
    if hs2 : s < 2 then D.ι₂ (q.1, ⟨1 - s / 2, by linarith, by linarith⟩)
    else D.ι₁ (c.val ⟨(q.1, mkHalf (s - 2) (by linarith)), by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; linarith⟩)
  else D.ι₁ p

private lemma contMDiff_stretchToFun (c : BoundaryCollar (𝓡 d) ∞ N M)
    (hclM : IsClosed (Set.range c.bdy)) (hclL : IsClosed (Set.range (cylCollarSum (d := d) N).splitSumLeft.bdy)) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (stretchToFun c hclM hclL) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let D := splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL
  intro z
  rcases D.mem_U_seam_or_U₁_or_U₂ z with hz | ⟨p, hp, rfl⟩ | ⟨pt, hpt, rfl⟩
  · obtain ⟨x₀⟩ := D.nonempty_N_of_mem_U_seam hz
    let ψ : seamOpen N → collarOpen N := fun u ↦ ⟨(u.1.1, mkHalfClamped (stretchPsi (3 - u.1.2.1 0))), by
      change max (stretchPsi (3 - u.1.2.1 0)) 0 < 1
      rw [max_eq_left (stretchPsi_nonneg (by linarith [u.2.2]))]; exact stretchPsi_lt_one (by linarith [u.2.1])⟩
    have hψ : ContMDiff J J ∞ ψ := (BoundaryCollar.contMDiff_opens_iff (f := ψ)).mpr
      ((contMDiff_fst.comp (contMDiff_subtype_val (U := seamOpen N))).prodMk
        (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped
          ((contDiff_stretchPsi.contMDiff.comp (contMDiff_const.sub (contMDiff_halfCoord.comp (contMDiff_snd.comp (contMDiff_subtype_val (U := seamOpen N)))))).contMDiffOn)
          (fun u _ ↦ stretchPsi_nonneg (by linarith [u.2.2])))))
    refine contMDiffAt_of_diffeo_eq (φ := c.toDiffeomorph ∘ ψ ∘ seamDiffeo D x₀)
      (c.toDiffeomorph.contMDiff.comp (hψ.comp (seamDiffeo D x₀).contMDiff)) hz fun ⟨w, hw⟩ ↦ ?_
    change stretchToFun c hclM hclL w = c.val (ψ (seamDiffeo D x₀ ⟨w, hw⟩))
    rcases hw with ⟨p, hp, rfl⟩ | ⟨pt, hpt, rfl⟩
    · have h1 : (seamDiffeo D x₀ ⟨D.ι₁ p, Or.inl ⟨p, hp, rfl⟩⟩).1 = ((c.symmVal ⟨p, hp⟩).1, mkHalfClamped (1 - (c.symmVal ⟨p, hp⟩).2.1 0)) := by
        change D.seamToFun x₀ (D.ι₁ p) = _; simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hp, ↓reduceDIte]; rfl
      have hpc : p ∈ c.target := hp
      change (if h : p ∈ c.target then _ else p) = c.val ⟨((seamDiffeo D x₀ ⟨D.ι₁ p, _⟩).1.1, mkHalfClamped (stretchPsi (3 - (seamDiffeo D x₀ ⟨D.ι₁ p, _⟩).1.2.1 0))), _⟩
      rw [dif_pos hpc]; refine congrArg c.val (Subtype.ext (Prod.ext (by dsimp only; rw [h1]) ?_))
      ext i; rw [Subsingleton.elim i 0]; dsimp only; rw [h1]
      have hlt := c.symmVal_mem_collar ⟨p, hpc⟩; have hnn := (c.symmVal ⟨p, hpc⟩).2.2
      simp only [mkHalf_val_zero, mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr hlt.le),
        max_eq_left (stretchPsi_nonneg (by linarith : (0 : ℝ) ≤ 3 - (1 - (c.symmVal ⟨p, hpc⟩).2.1 0)))]
      congr 1; ring
    · have h1 : (seamDiffeo D x₀ ⟨D.ι₂ pt, Or.inr ⟨pt, hpt, rfl⟩⟩).1 = (pt.1, mkHalfClamped (1 + 2 * pt.2.1)) := by
        change D.seamToFun x₀ (D.ι₂ pt) = _; simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hpt, ↓reduceDIte]
        rw [show D.c₂.symmVal ⟨pt, hpt⟩ = (pt.1, mkHalf (2 * pt.2.1) (mul_nonneg zero_le_two pt.2.2.1)) from cylCollarSum_splitSumLeft_symmVal hpt]; rfl
      change c.val _ = c.val ⟨((seamDiffeo D x₀ ⟨D.ι₂ pt, _⟩).1.1, mkHalfClamped (stretchPsi (3 - (seamDiffeo D x₀ ⟨D.ι₂ pt, _⟩).1.2.1 0))), _⟩
      refine congrArg c.val (Subtype.ext (Prod.ext (by dsimp only; rw [h1]) ?_))
      ext i; rw [Subsingleton.elim i 0]; dsimp only; rw [h1]
      simp only [mkHalf_val_zero, mkHalfClamped_val_zero, max_eq_left (by linarith [pt.2.2.1] : (0 : ℝ) ≤ 1 + 2 * pt.2.1),
        max_eq_left (stretchPsi_nonneg (by linarith [pt.2.2.2] : (0 : ℝ) ≤ 3 - (1 + 2 * pt.2.1)))]
      congr 1; ring
  · refine contMDiffAt_of_comp_ι₁ D hp ?_
    by_cases hpc : p ∈ c.target
    · let ψ : c.targetOpen → collarOpen N := fun u ↦ ⟨((c.symmVal u).1, mkHalfClamped (stretchPsi (2 + (c.symmVal u).2.1 0))), by
        change max (stretchPsi (2 + (c.symmVal u).2.1 0)) 0 < 1
        rw [max_eq_left (stretchPsi_nonneg (by linarith [(c.symmVal u).2.2]))]; exact stretchPsi_lt_one (by linarith [c.symmVal_mem_collar u])⟩
      have hψ : ContMDiff J J ∞ ψ := (BoundaryCollar.contMDiff_opens_iff (f := ψ)).mpr
        ((contMDiff_fst.comp ((contMDiff_subtype_val (U := collarOpen N)).comp c.toDiffeomorph.symm.contMDiff)).prodMk
          (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped
            ((contDiff_stretchPsi.contMDiff.comp (contMDiff_const.add (contMDiff_halfCoord.comp (contMDiff_snd.comp ((contMDiff_subtype_val (U := collarOpen N)).comp c.toDiffeomorph.symm.contMDiff))))).contMDiffOn)
            (fun u _ ↦ stretchPsi_nonneg (by linarith [(c.symmVal u).2.2])))))
      refine contMDiffAt_of_diffeo_eq (φ := c.toDiffeomorph ∘ ψ) (c.toDiffeomorph.contMDiff.comp hψ) hpc fun u ↦ ?_
      have hu : u.1 ∈ c.target := u.2
      change (if h : u.1 ∈ c.target then _ else u.1) = c.val (ψ u); rw [dif_pos hu]
      refine congrArg c.val (Subtype.ext (Prod.ext rfl ?_)); ext i; rw [Subsingleton.elim i 0]
      dsimp only [ψ]; simp only [mkHalf_val_zero, mkHalfClamped_val_zero]
      exact (max_eq_left (stretchPsi_nonneg (by linarith [(c.symmVal u).2.2]))).symm
    · refine contMDiff_id.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_collarOut c).mem_nhds fun h ↦ absurd h hpc] with p' hp'
      change (if h : p' ∈ c.target then _ else p') = p'
      split_ifs with h'
      · have hgt := hp' h'
        convert c.val_symmVal ⟨p', h'⟩ using 2; ext1; refine Prod.ext rfl ?_
        ext i; rw [Subsingleton.elim i 0]; change stretchPsi (2 + (c.symmVal ⟨p', h'⟩).2.1 0) = _
        rw [stretchPsi_of_ge (by linarith)]; ring
      · rfl
  · refine contMDiffAt_of_comp_ι₂ D hpt ?_
    let ψ : N × Icc (0 : ℝ) 1 → collarOpen N := fun pt ↦ ⟨(pt.1, mkHalfClamped (stretchPsi (2 * (1 - pt.2.1)))), by
      change max (stretchPsi (2 * (1 - pt.2.1))) 0 < 1
      rw [max_eq_left (stretchPsi_nonneg (by linarith [pt.2.2.2]))]; exact stretchPsi_lt_one (by linarith [pt.2.2.1])⟩
    have hψ : ContMDiff J J ∞ ψ := (BoundaryCollar.contMDiff_opens_iff (f := ψ)).mpr
      (contMDiff_fst.prodMk (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped
        ((contDiff_stretchPsi.contMDiff.comp (contMDiff_const.mul (contMDiff_const.sub (contMDiff_icc_val.comp contMDiff_snd)))).contMDiffOn)
        (fun pt _ ↦ stretchPsi_nonneg (by linarith [pt.2.2.2])))))
    refine ((contMDiff_subtype_val (U := c.targetOpen)).comp (c.toDiffeomorph.contMDiff.comp hψ)).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun pt ↦ ?_)
    change c.val _ = c.val (ψ pt)
    refine congrArg c.val (Subtype.ext (Prod.ext rfl ?_)); ext i; rw [Subsingleton.elim i 0]
    dsimp only [ψ]; simp only [mkHalf_val_zero, mkHalfClamped_val_zero]
    exact (max_eq_left (stretchPsi_nonneg (by linarith [pt.2.2.2]))).symm

private lemma contMDiff_stretchInvFun (c : BoundaryCollar (𝓡 d) ∞ N M)
    (hclM : IsClosed (Set.range c.bdy)) (hclL : IsClosed (Set.range (cylCollarSum (d := d) N).splitSumLeft.bdy)) :
    ContMDiff ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (stretchInvFun c hclM hclL) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let D := splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL
  intro p
  by_cases hpc : p ∈ c.target
  · let r₀ := (c.symmVal ⟨p, hpc⟩).2.1 0
    by_cases hr : r₀ < 1 / 6
    · let U : Opens M := ⟨Subtype.val '' {u : c.targetOpen | (c.symmVal u).2.1 0 < 1 / 6},
        c.isOpen_target.isOpenMap_subtype_val _ (isOpen_lt (continuous_halfCoord.comp (continuous_snd.comp (continuous_subtype_val.comp c.toDiffeomorph.symm.continuous))) continuous_const)⟩
      have hpU : p ∈ U := ⟨⟨p, hpc⟩, hr, rfl⟩
      have htoC : ∀ u : U, u.1 ∈ c.target := fun ⟨_, v, _, hEq⟩ ↦ hEq ▸ v.2
      have hlt : ∀ u : U, (c.symmVal ⟨u.1, htoC u⟩).2.1 0 < 1 / 6 := fun ⟨_, v, hv, hEq⟩ ↦ by cases hEq; exact hv
      let gR : U → ℝ := fun u ↦ 1 - stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) / 2
      have hgI : ∀ u : U, gR u ∈ Icc (0 : ℝ) 1 := fun u ↦ by
        have hI : (c.symmVal ⟨u.1, htoC u⟩).2.1 0 ∈ Ioo (-1 / 12 : ℝ) 2 := ⟨by linarith [(c.symmVal ⟨u.1, htoC u⟩).2.2], by linarith [hlt u]⟩
        have h0 : 0 ≤ stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) := by
          rw [stretchPsiInv_of_le hI.1 (by linarith [hlt u])]; linarith [(c.symmVal ⟨u.1, htoC u⟩).2.2]
        have h2 : stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) < 2 := by
          rw [stretchPsiInv_of_le hI.1 (by linarith [hlt u])]; linarith [hlt u]
        dsimp only [gR]; exact ⟨by linarith, by linarith⟩
      have hcoord : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun v : U ↦ (c.symmVal ⟨v.1, htoC v⟩).2.1 0) :=
        contMDiff_halfCoord.comp (contMDiff_snd.comp ((contMDiff_subtype_val (U := collarOpen N)).comp
          (c.toDiffeomorph.symm.contMDiff.comp (contMDiff_liftSub (fun v : U ↦ v) htoC contMDiff_id))))
      have hg_cm : ContMDiff J 𝓘(ℝ, ℝ) ∞ gR := fun u ↦ by
        have hI : (c.symmVal ⟨u.1, htoC u⟩).2.1 0 ∈ Ioo (-1 / 12 : ℝ) 2 := ⟨by linarith [(c.symmVal ⟨u.1, htoC u⟩).2.2], by linarith [hlt u]⟩
        exact contMDiffAt_const.sub (((contDiffOn_stretchPsiInv.contDiffAt (isOpen_Ioo.mem_nhds hI)).contMDiffAt.comp u (hcoord u)).div_const 2)
      have hpos : 0 < gR ⟨p, hpU⟩ := by
        dsimp only [gR]; rw [stretchPsiInv_of_le (by linarith [(c.symmVal ⟨p, hpc⟩).2.2]) (by linarith)]; linarith
      have hnb : ((c.symmVal ⟨p, hpc⟩).1, (⟨gR ⟨p, hpU⟩, hgI ⟨p, hpU⟩⟩ : Icc (0 : ℝ) 1)) ∉ Set.range D.c₂.bdy := by
        rintro ⟨x, hx⟩; have h0 : (0 : ℝ) = gR ⟨p, hpU⟩ := congrArg (fun q : N × Icc (0 : ℝ) 1 ↦ (q.2 : ℝ)) ((cylLeftCollar_bdy (𝓡 d) ∞ N x).symm.trans hx)
        linarith
      let fCyl : U → N × Icc (0 : ℝ) 1 := fun u ↦ ((c.symmVal ⟨u.1, htoC u⟩).1, ⟨gR u, hgI u⟩)
      have hfCyl_at : ContMDiffAt J J ∞ fCyl ⟨p, hpU⟩ :=
        (contMDiff_fst.comp ((contMDiff_subtype_val (U := collarOpen N)).comp
          (c.toDiffeomorph.symm.contMDiff.comp (contMDiff_liftSub (fun v : U ↦ v) htoC contMDiff_id)))).contMDiffAt.prodMk
          (contMDiffAt_to_icc (hg_cm ⟨p, hpU⟩))
      refine (contMDiffAt_subtype_iff (U := U) (f := stretchInvFun c hclM hclL) (x := ⟨p, hpU⟩)).mp
        (((contMDiffAt_ι₂ D hnb).comp (⟨p, hpU⟩ : U) hfCyl_at).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_))
      dsimp only [stretchInvFun, Function.comp_apply]; rw [dif_pos (htoC u)]
      have hs2 : stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) < 2 := by
        rw [stretchPsiInv_of_le (by linarith [(c.symmVal ⟨u.1, htoC u⟩).2.2]) (by linarith [hlt u])]; linarith [hlt u]
      rw [dif_pos hs2]
    · push Not at hr
      let x₀ := (c.symmVal ⟨p, hpc⟩).1
      let U : Opens M := ⟨Subtype.val '' {u : c.targetOpen | 1 / 12 < (c.symmVal u).2.1 0},
        c.isOpen_target.isOpenMap_subtype_val _ (isOpen_lt continuous_const (continuous_halfCoord.comp (continuous_snd.comp (continuous_subtype_val.comp c.toDiffeomorph.symm.continuous))))⟩
      have hpU : p ∈ U := ⟨⟨p, hpc⟩, by change 1 / 12 < r₀; linarith, rfl⟩
      have htoC : ∀ u : U, u.1 ∈ c.target := fun ⟨_, v, _, hEq⟩ ↦ hEq ▸ v.2
      have hgt : ∀ u : U, 1 / 12 < (c.symmVal ⟨u.1, htoC u⟩).2.1 0 := fun ⟨_, v, hv, hEq⟩ ↦ by cases hEq; exact hv
      have hs13 : ∀ u : U, 1 < stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) ∧ stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) < 3 := fun u ↦ by
        have hI : (c.symmVal ⟨u.1, htoC u⟩).2.1 0 ∈ Ioo (-1 / 12 : ℝ) 2 := ⟨by linarith [(c.symmVal ⟨u.1, htoC u⟩).2.2], by linarith [c.symmVal_mem_collar ⟨u.1, htoC u⟩]⟩
        have h1 : stretchPsiInv (1 / 12) = 1 := by rw [stretchPsiInv_of_le (by norm_num) (by norm_num)]; norm_num
        have h3 : stretchPsiInv 1 = 3 := by rw [stretchPsiInv_of_ge (by norm_num) (by norm_num)]; norm_num
        exact ⟨h1 ▸ stretchPsiInv_strictMonoOn (by norm_num) hI (hgt u),
               h3 ▸ stretchPsiInv_strictMonoOn hI (by norm_num) (c.symmVal_mem_collar ⟨u.1, htoC u⟩)⟩
      let ψ : U → seamOpen N := fun u ↦ ⟨((c.symmVal ⟨u.1, htoC u⟩).1, mkHalfClamped (3 - stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0))),
        ⟨by change 0 < max _ 0; rw [max_eq_left (by linarith [(hs13 u).2])]; linarith [(hs13 u).2],
         by change max _ 0 < 2; rw [max_eq_left (by linarith [(hs13 u).2])]; linarith [(hs13 u).1]⟩⟩
      have hcoord : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun v : U ↦ (c.symmVal ⟨v.1, htoC v⟩).2.1 0) :=
        contMDiff_halfCoord.comp (contMDiff_snd.comp ((contMDiff_subtype_val (U := collarOpen N)).comp
          (c.toDiffeomorph.symm.contMDiff.comp (contMDiff_liftSub (fun v : U ↦ v) htoC contMDiff_id))))
      have hψ : ContMDiff J J ∞ ψ := (BoundaryCollar.contMDiff_opens_iff (f := ψ)).mpr
        ((contMDiff_fst.comp ((contMDiff_subtype_val (U := collarOpen N)).comp
          (c.toDiffeomorph.symm.contMDiff.comp (contMDiff_liftSub (fun v : U ↦ v) htoC contMDiff_id)))).prodMk
          (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped
            (fun u _ ↦ by
              have hI : (c.symmVal ⟨u.1, htoC u⟩).2.1 0 ∈ Ioo (-1 / 12 : ℝ) 2 := ⟨by linarith [(c.symmVal ⟨u.1, htoC u⟩).2.2], by linarith [c.symmVal_mem_collar ⟨u.1, htoC u⟩]⟩
              exact (contMDiffAt_const.sub ((contDiffOn_stretchPsiInv.contDiffAt (isOpen_Ioo.mem_nhds hI)).contMDiffAt.comp u (hcoord u))).contMDiffWithinAt)
            (fun u _ ↦ by linarith [(hs13 u).2]))))
      refine contMDiffAt_of_diffeo_eq (φ := (seamDiffeo D x₀).symm ∘ ψ) ((seamDiffeo D x₀).symm.contMDiff.comp hψ) hpU fun u ↦ ?_
      change stretchInvFun c hclM hclL u.1 = ((seamDiffeo D x₀).symm (ψ u)).1
      dsimp only [stretchInvFun]; rw [dif_pos (htoC u)]
      obtain ⟨hs1, hs3⟩ := hs13 u
      split_ifs with hs2
      · let pt : N × Icc (0 : ℝ) 1 := ((c.symmVal ⟨u.1, htoC u⟩).1, ⟨1 - stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) / 2, by linarith, by linarith⟩)
        have hpt : pt ∈ D.c₂.target := (cylCollarSum_splitSumLeft_target_iff pt).mpr (by change 1 - stretchPsiInv _ / 2 < 1 / 2; linarith)
        have hst : ψ u = seamDiffeo D x₀ ⟨D.ι₂ pt, Or.inr ⟨pt, hpt, rfl⟩⟩ := by
          apply Subtype.ext; change _ = D.seamToFun x₀ (D.ι₂ pt)
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₂, hpt, ↓reduceDIte]
          rw [show D.c₂.symmVal ⟨pt, hpt⟩ = (pt.1, mkHalf (2 * pt.2.1) (mul_nonneg zero_le_two pt.2.2.1)) from cylCollarSum_splitSumLeft_symmVal hpt]
          refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; dsimp only [ψ]
          simp only [mkHalf_val_zero, mkHalfClamped_val_zero]
          have hnn1 : 0 ≤ 3 - stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) := by linarith
          have hnn2 : 0 ≤ 1 + 2 * (pt.2 : ℝ) := by linarith [pt.2.2.1]
          rw [max_eq_left hnn1, max_eq_left hnn2]; change 3 - _ = 1 + 2 * (1 - _ / 2); ring
        rw [hst, (seamDiffeo D x₀).symm_apply_apply]
      · let p' : M := c.val ⟨((c.symmVal ⟨u.1, htoC u⟩).1, mkHalf (stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) - 2) (by linarith)), by
          change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; linarith⟩
        have hp' : p' ∈ D.c₁.target := c.val_mem_target _
        have hst : ψ u = seamDiffeo D x₀ ⟨D.ι₁ p', Or.inl ⟨p', hp', rfl⟩⟩ := by
          apply Subtype.ext; change _ = D.seamToFun x₀ (D.ι₁ p')
          simp only [GluingData.seamToFun, GluingData.liftMap_ι₁, hp', ↓reduceDIte]
          have hsv : D.c₁.symmVal ⟨p', hp'⟩ = ((c.symmVal ⟨u.1, htoC u⟩).1, mkHalf (stretchPsiInv ((c.symmVal ⟨u.1, htoC u⟩).2.1 0) - 2) (by linarith)) := c.symmVal_val _
          rw [hsv]; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; dsimp only [ψ]
          simp only [mkHalf_val_zero, mkHalfClamped_val_zero]
          rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        rw [hst, (seamDiffeo D x₀).symm_apply_apply]
  · have hnb : p ∉ Set.range D.c₁.bdy := fun ⟨x, hx⟩ ↦ hpc (hx ▸ c.bdy_mem_target x)
    refine (contMDiffAt_ι₁ D hnb).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_collarOut c).mem_nhds fun h ↦ absurd h hpc] with p' hp'
    dsimp only [stretchInvFun]
    split_ifs with h' hs2
    · exfalso; have hgt := hp' h'
      rw [stretchPsiInv_of_ge (by linarith) (by linarith [c.symmVal_mem_collar ⟨p', h'⟩])] at hs2; linarith
    · have hgt := hp' h'
      have hs : stretchPsiInv ((c.symmVal ⟨p', h'⟩).2.1 0) = (c.symmVal ⟨p', h'⟩).2.1 0 + 2 :=
        stretchPsiInv_of_ge (by linarith) (by linarith [c.symmVal_mem_collar ⟨p', h'⟩])
      congr 1; convert c.val_symmVal ⟨p', h'⟩ using 2; ext1; refine Prod.ext rfl ?_
      ext i; rw [Subsingleton.elim i 0]; change stretchPsiInv _ - 2 = _; rw [hs]; ring
    · rfl

/-- Smooth collar-stretch diffeomorphism `M ∪_N (N × [0, 1]) ≃ₘ^∞ M`. -/
def collarStretchDiffeo (c : BoundaryCollar (𝓡 d) ∞ N M)
    (hclM : IsClosed (Set.range c.bdy)) (hclL : IsClosed (Set.range (cylCollarSum (d := d) N).splitSumLeft.bdy)) :
    Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1))
      (splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL).GluedManifold M ∞ := by
  let D := splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL
  have hL : LeftInverse (stretchInvFun c hclM hclL) (stretchToFun c hclM hclL) := fun z ↦ Quotient.inductionOn' z fun
    | .inl p => by
      change stretchInvFun c hclM hclL (if hp : p ∈ c.target then _ else p) = D.ι₁ p
      by_cases hp : p ∈ c.target
      · rw [dif_pos hp]; unfold stretchInvFun; rw [dif_pos (c.val_mem_target _)]; dsimp only
        let q1 : collarOpen N := ⟨((c.symmVal ⟨p, hp⟩).1, mkHalf (stretchPsi (2 + (c.symmVal ⟨p, hp⟩).2.1 0))
          (stretchPsi_nonneg (by linarith [(c.symmVal ⟨p, hp⟩).2.2]))),
          by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; exact stretchPsi_lt_one (by linarith [c.symmVal_mem_collar ⟨p, hp⟩])⟩
        have hsv : c.symmVal ⟨c.val q1, c.val_mem_target q1⟩ = q1.1 := c.symmVal_val q1
        have hs : stretchPsiInv ((c.symmVal ⟨c.val q1, c.val_mem_target q1⟩).2.1 0) = 2 + (c.symmVal ⟨p, hp⟩).2.1 0 := by
          rw [hsv]; simp only [q1, mkHalf_val_zero]
          exact stretchPsiInv_stretchPsi ⟨by linarith [(c.symmVal ⟨p, hp⟩).2.2], by linarith [c.symmVal_mem_collar ⟨p, hp⟩]⟩
        rw [dif_neg (by linarith [hs, (c.symmVal ⟨p, hp⟩).2.2])]; congr 1
        trans c.val ⟨c.symmVal ⟨p, hp⟩, c.symmVal_mem_collar ⟨p, hp⟩⟩
        · refine congrArg c.val (Subtype.ext (Prod.ext (by dsimp only; rw [hsv]) ?_))
          ext i; rw [Subsingleton.elim i 0]; change stretchPsiInv _ - 2 = _; rw [hs]; ring
        · exact c.val_symmVal ⟨p, hp⟩
      · rw [dif_neg hp]; unfold stretchInvFun; rw [dif_neg hp]
    | .inr ⟨x, t⟩ => by
      change stretchInvFun c hclM hclL (c.val _) = D.ι₂ (x, t)
      unfold stretchInvFun; rw [dif_pos (c.val_mem_target _)]; dsimp only
      let q2 : collarOpen N := ⟨(x, mkHalf (stretchPsi (2 * (1 - t.1))) (stretchPsi_nonneg (by linarith [t.2.2]))),
        by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; exact stretchPsi_lt_one (by linarith [t.2.1])⟩
      have hsv : c.symmVal ⟨c.val q2, c.val_mem_target q2⟩ = q2.1 := c.symmVal_val q2
      have hs : stretchPsiInv ((c.symmVal ⟨c.val q2, c.val_mem_target q2⟩).2.1 0) = 2 * (1 - t.1) := by
        rw [hsv]; simp only [q2, mkHalf_val_zero]; exact stretchPsiInv_stretchPsi ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
      by_cases ht0 : t.1 = 0
      · rw [dif_neg (by linarith [hs])]
        trans D.ι₁ (c.bdy x)
        · refine congrArg D.ι₁ (congrArg c.val (Subtype.ext (Prod.ext (by dsimp only; rw [hsv]) ?_)))
          ext i; rw [Subsingleton.elim i 0]; change stretchPsiInv _ - 2 = 0; linarith [hs]
        · refine (D.ι₁_bdy_eq_ι₂_bdy x).trans (congrArg D.ι₂ ?_); exact (cylLeftCollar_bdy (𝓡 d) ∞ N x).trans (Prod.ext rfl (Subtype.ext ht0.symm))
      · rw [dif_pos (by have := lt_of_le_of_ne t.2.1 (Ne.symm ht0); linarith [hs])]
        congr 1; refine Prod.ext (by dsimp only; rw [hsv]) (Subtype.ext ?_); change 1 - stretchPsiInv _ / 2 = t.1; linarith [hs]
  have hR : RightInverse (stretchInvFun c hclM hclL) (stretchToFun c hclM hclL) := fun p ↦ by
    unfold stretchInvFun
    by_cases hp : p ∈ c.target
    · rw [dif_pos hp]; dsimp only
      have hqI : (c.symmVal ⟨p, hp⟩).2.1 0 ∈ Ioo (-1 / 12 : ℝ) 2 := ⟨by linarith [(c.symmVal ⟨p, hp⟩).2.2], by linarith [c.symmVal_mem_collar ⟨p, hp⟩]⟩
      split_ifs with hs2
      · change c.val _ = p; trans c.val ⟨c.symmVal ⟨p, hp⟩, c.symmVal_mem_collar ⟨p, hp⟩⟩
        · refine congrArg c.val (Subtype.ext (Prod.ext rfl ?_))
          ext i; rw [Subsingleton.elim i 0]; change stretchPsi (2 * (1 - (1 - stretchPsiInv _ / 2))) = _
          rw [show 2 * (1 - (1 - stretchPsiInv ((c.symmVal ⟨p, hp⟩).2.1 0) / 2)) = stretchPsiInv ((c.symmVal ⟨p, hp⟩).2.1 0) by ring, stretchPsi_stretchPsiInv hqI]
        · exact c.val_symmVal ⟨p, hp⟩
      · change (if h : _ ∈ c.target then _ else _) = p; rw [dif_pos (c.val_mem_target _)]
        have hs3 : stretchPsiInv ((c.symmVal ⟨p, hp⟩).2.1 0) < 3 :=
          (by rw [stretchPsiInv_of_ge (by norm_num) (by norm_num)]; norm_num : stretchPsiInv 1 = 3) ▸
            stretchPsiInv_strictMonoOn hqI (by norm_num) (c.symmVal_mem_collar ⟨p, hp⟩)
        let q3 : collarOpen N := ⟨((c.symmVal ⟨p, hp⟩).1, mkHalf (stretchPsiInv ((c.symmVal ⟨p, hp⟩).2.1 0) - 2) (by linarith)),
          by change (mkHalf _ _).1 0 < 1; rw [mkHalf_val_zero]; linarith⟩
        have hsv : c.symmVal ⟨c.val q3, c.val_mem_target q3⟩ = q3.1 := c.symmVal_val q3
        trans c.val ⟨c.symmVal ⟨p, hp⟩, c.symmVal_mem_collar ⟨p, hp⟩⟩
        · refine congrArg c.val (Subtype.ext (Prod.ext (by dsimp only; rw [hsv]) ?_))
          ext i; rw [Subsingleton.elim i 0]; change stretchPsi (2 + (c.symmVal ⟨c.val q3, c.val_mem_target q3⟩).2.1 0) = _
          rw [hsv]; simp only [q3, mkHalf_val_zero]
          rw [show 2 + (stretchPsiInv ((c.symmVal ⟨p, hp⟩).2.1 0) - 2) = stretchPsiInv ((c.symmVal ⟨p, hp⟩).2.1 0) by ring, stretchPsi_stretchPsiInv hqI]
        · exact c.val_symmVal ⟨p, hp⟩
    · rw [dif_neg hp]; change (if h : p ∈ c.target then _ else p) = p; rw [dif_neg hp]
  exact { toEquiv := ⟨stretchToFun c hclM hclL, stretchInvFun c hclM hclL, hL, hR⟩
          contMDiff_toFun := contMDiff_stretchToFun c hclM hclL
          contMDiff_invFun := contMDiff_stretchInvFun c hclM hclL }

/-- For any compact smooth `(d + 1)`-manifold with boundary `M`, full-boundary collar `c`, and
continuous `f : M → X`, the cylinder double `(M ⊕ M) ∪_{N ⊕ N} (N × [0, 1])` vanishes in
`UnorientedBordismGroup (d + 1) X`. -/
theorem cylinder_double_nullBordant [T2Space N] [CompactSpace M] {X : Type} [TopologicalSpace X]
    (c : BoundaryCollar (𝓡 d) ∞ N M)
    (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M)
    (f : M → X) (hf : Continuous f) :
    gluedClosedClass (c.sum c) (cylCollarSum (d := d) N) (range_sum_bdy_eq c c hM hM) (range_cylCollarSum_bdy N)
      (Sum.elim f f) (fun p ↦ f (c.bdy p.1)) (hf.sumElim hf) ((hf.comp c.continuous_bdy).comp continuous_fst)
      (fun | .inl _ => rfl | .inr x => by change f (c.bdy x) = f (c.bdy ((cylRightCollar (𝓡 d) ∞ N).bdy x).1); rw [cylRightCollar_bdy]) = 0 := by
  rw [glued_split_eq c c (cylCollarSum (d := d) N) hM hM (range_cylCollarSum_bdy N) f f (fun p ↦ f (c.bdy p.1))
    hf hf ((hf.comp c.continuous_bdy).comp continuous_fst) (fun _ ↦ rfl)
    (fun x ↦ by change f (c.bdy x) = f (c.bdy ((cylRightCollar (𝓡 d) ∞ N).bdy x).1); rw [cylRightCollar_bdy])]
  have hclM : IsClosed (Set.range c.bdy) := hM ▸ ((𝓡 d).prod (𝓡∂ 1)).isClosed_boundary enatTop_ne_zero
  have hclL : IsClosed (Set.range (cylCollarSum (d := d) N).splitSumLeft.bdy) :=
    (isCompact_range (cylCollarSum (d := d) N).splitSumLeft.continuous_bdy).isClosed
  let D₁ := splitGluingFirst c (cylCollarSum (d := d) N) hclM hclL
  let hdR : Disjoint (cylCollarSum (d := d) N).splitSumRight.target (Set.range (cylCollarSum (d := d) N).splitSumLeft.bdy) :=
    (cylCollarSum (d := d) N).disjoint_splitSum.symm.mono_right (range_bdy_subset_target (cylCollarSum (d := d) N).splitSumLeft)
  let cG := D₁.pushCollarRight (cylCollarSum (d := d) N).splitSumRight hdR
  let Φ := collarStretchDiffeo c hclM hclL
  have hbdyEq : (postCompGlobalDiffeo cG Φ).bdy = c.bdy := by
    funext x; change Φ (D₁.ι₂ ((cylRightCollar (𝓡 d) ∞ N).bdy x)) = c.bdy x
    rw [cylRightCollar_bdy]; change c.val ⟨(x, mkHalf (stretchPsi (2 * (1 - 1))) _), _⟩ = c.bdy x
    refine congrArg c.val (Subtype.ext (Prod.ext rfl ?_)); ext i; rw [Subsingleton.elim i 0]
    change stretchPsi (2 * (1 - 1)) = 0; rw [stretchPsi_of_le (by norm_num)]; ring
  have hM' : Set.range (postCompGlobalDiffeo cG Φ).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M := by rw [hbdyEq, hM]
  refine (gluedClosedClass_postCompRight c cG Φ hM _ hM' f (D₁.liftMap f (fun p ↦ f (c.bdy p.1)) (fun _ ↦ rfl)) hf
    (D₁.continuous_liftMap f (fun p ↦ f (c.bdy p.1)) hf ((hf.comp c.continuous_bdy).comp continuous_fst) (fun _ ↦ rfl)) _).trans ?_
  let sFn : ℝ → ℝ := fun r ↦ max (stretchPsiInv r - 2) 0
  have hsCont : ContinuousOn sFn (Ico 0 1) :=
    ((contDiffOn_stretchPsiInv.continuousOn.mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩).sub continuousOn_const).sup continuousOn_const
  obtain ⟨H, hH, hH0, hH1, hHb⟩ := exists_collarHomotopy f hf c sFn hsCont
    (fun r hr ↦ ⟨le_max_right _ _, max_lt (by
      have h3 : stretchPsiInv 1 = 3 := by rw [stretchPsiInv_of_ge (by norm_num) (by norm_num)]; norm_num
      have := stretchPsiInv_strictMonoOn ⟨by linarith [hr.1], by linarith [hr.2]⟩ (by norm_num) hr.2; linarith) zero_lt_one⟩)
    (fun r hr ↦ by
      dsimp only [sFn]; rw [stretchPsiInv_of_ge (by linarith [hr.1]) (by linarith [hr.2]), add_sub_cancel_right]
      exact max_eq_left (by linarith [hr.1]))
    (by dsimp only [sFn]; rw [stretchPsiInv_of_le (by norm_num) (by norm_num)]; norm_num)
  have hH0' : ∀ p, H (⊥, p) = (D₁.liftMap f (fun p ↦ f (c.bdy p.1)) (fun _ ↦ rfl) ∘ Φ.symm) p := fun p ↦ by
    rw [hH0 p]
    change f (if hp : p ∈ c.target then c.val ⟨((c.symmVal ⟨p, hp⟩).1, mkHalfClamped (sFn ((c.symmVal ⟨p, hp⟩).2.1 0))), _⟩ else p) =
      D₁.liftMap f (fun q ↦ f (c.bdy q.1)) (fun _ ↦ rfl) (stretchInvFun c hclM hclL p)
    by_cases hp : p ∈ c.target
    · rw [dif_pos hp]; unfold stretchInvFun; rw [dif_pos hp]; dsimp only
      split_ifs with hs2
      · change f (c.val _) = f (c.bdy _); congr 1; refine congrArg c.val (Subtype.ext (Prod.ext rfl ?_))
        ext i; rw [Subsingleton.elim i 0]; change max (max (stretchPsiInv _ - 2) 0) 0 = 0
        rw [max_eq_left (le_max_right _ _), max_eq_right (by linarith)]
      · change f (c.val _) = f (c.val _); congr 1; refine congrArg c.val (Subtype.ext (Prod.ext rfl ?_))
        ext i; rw [Subsingleton.elim i 0]; change max (max (stretchPsiInv _ - 2) 0) 0 = stretchPsiInv _ - 2
        rw [max_eq_left (le_max_right _ _), max_eq_left (by linarith)]
    · rw [dif_neg hp]; unfold stretchInvFun; rw [dif_neg hp]; rfl
  rw [gluedClosedClass_of_homotopy c (postCompGlobalDiffeo cG Φ) hM hM' hf hf _ hf _ (fun x ↦ congrArg f (congrFun hbdyEq.symm x))
    (fun p ↦ f p.2) H (hf.comp continuous_snd) hH (fun _ ↦ rfl) (fun _ ↦ rfl) hH0' hH1
    (fun t x ↦ by rw [hbdyEq, hHb t x])]
  exact double_nullBordant_anyCollars c (postCompGlobalDiffeo cG Φ) hM hM' hbdyEq.symm f hf

end CollarStretch

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
