/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismTwoSidedReglue
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ManifoldSard

/-!
# Smooth Urysohn, Interior Manifold Sard, and Level-Set Push-Up Map

Provides the smooth analysis ingredients for cutting a compact manifold with boundary along a
regular interior level set:

1. `exists_smooth_zero_one_on_bdy_manifold`: smooth separating function `G : M → [0, 1]` equal to
   `0` near `K₁` and `1` near `K₂` for disjoint closed sets `K₁, K₂` in a compact Hausdorff smooth
   manifold with boundary.
2. `secondCountable_of_compact_bdy_manifold`, `IntManifold`, and `exists_regular_level_value`:
   density of regular values on the interior of `M` via Manifold Sard.
3. `SubmersionBox`, `boxPush`, and `levelPush`: ODE-free finite composition of local submersion
   push-up diffeomorphisms satisfying `levelPush L 0 x = x`, exact `G`-monotonicity, and strictly
   positive derivative `deriv (t ↦ G (levelPush L t p)) 0 > 0` on the regular level set.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Smooth Separating Function on a Compact Manifold with Boundary -/

section SmoothUrysohn

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]

/-- Smooth Urysohn function on a compact Hausdorff manifold with boundary: for disjoint closed
subsets `K₁, K₂ ⊆ M`, there exists a `C^∞` function `G : M → [0, 1]` vanishing on an open
neighborhood of `K₁` and equal to `1` on an open neighborhood of `K₂`. -/
theorem exists_smooth_zero_one_on_bdy_manifold {K₁ K₂ : Set M}
    (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ G : C^∞⟮(𝓡 d).prod (𝓡∂ 1), M; 𝓘(ℝ), ℝ⟯,
      (∀ x : M, G x ∈ Icc (0 : ℝ) 1) ∧
      ∃ (O₁ O₂ : Set M), IsOpen O₁ ∧ IsOpen O₂ ∧ K₁ ⊆ O₁ ∧ K₂ ⊆ O₂ ∧
        (∀ x ∈ O₁, G x = 0) ∧ (∀ x ∈ O₂, G x = 1) := by
  let J := (𝓡 d).prod (𝓡∂ 1)
  let U : Bool → Set M := fun b ↦ if b then K₁ᶜ else K₂ᶜ
  have hUopen : ∀ b, IsOpen (U b) := fun b ↦ by cases b <;> [exact hK₂.isOpen_compl; exact hK₁.isOpen_compl]
  have hcov : (Set.univ : Set M) ⊆ ⋃ b, U b := fun x _ ↦ by
    by_cases hx : x ∈ K₁
    · exact mem_iUnion.mpr ⟨false, Set.disjoint_left.mp hdisj hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  obtain ⟨ρ, hsub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := J) (M := M) isClosed_univ U hUopen hcov
  have hsum : ∀ x : M, ρ true x + ρ false x = 1 := fun x ↦ by
    have h1 : ∑ᶠ b : Bool, ρ b x = 1 := ρ.sum_eq_one (x := x) trivial
    rwa [finsum_eq_sum_of_fintype, Fintype.sum_bool] at h1
  refine ⟨ρ true, fun x ↦ ⟨ρ.nonneg true x, by linarith [hsum x, ρ.nonneg false x]⟩,
    (tsupport (ρ true))ᶜ, (tsupport (ρ false))ᶜ, (isClosed_tsupport _).isOpen_compl,
    (isClosed_tsupport _).isOpen_compl, subset_compl_comm.mp (hsub true), subset_compl_comm.mp (hsub false),
    fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx, fun x hx ↦ by linarith [hsum x, image_eq_zero_of_notMem_tsupport hx]⟩

end SmoothUrysohn

/-! ### 2. Interior Manifold, Second Countability, and Manifold Sard -/

section InteriorSard

variable (d : ℕ) (M : Type) [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]

lemma isOpen_compl_boundary : IsOpen (((𝓡 d).prod (𝓡∂ 1)).boundary M)ᶜ := by
  let H := ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)
  rw [isOpen_iff_mem_nhds]; intro x hx
  let e := chartAt H x
  have hpos : 0 < (e x).2.1 0 := lt_of_le_of_ne (e x).2.2 fun h0 ↦ hx <|
    (isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas H x) (mem_chart_source H x)).mpr
      (by ext i; rw [Subsingleton.elim i 0]; exact h0.symm)
  have hopen : IsOpen (e.source ∩ e ⁻¹' {p : H | 0 < p.2.1 0}) :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source
      (isOpen_lt continuous_const (continuous_halfCoord.comp continuous_snd))
  exact Filter.mem_of_superset (hopen.mem_nhds ⟨mem_chart_source H x, hpos⟩) fun y hy hb ↦
    hy.2.ne' (congrArg (fun t : EuclideanHalfSpace 1 ↦ t.1 0)
      ((isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas H x) hy.1).mp hb))

/-- The open interior `M \ ∂M` of a manifold with boundary. -/
def intOpen : Opens M := ⟨(((𝓡 d).prod (𝓡∂ 1)).boundary M)ᶜ, isOpen_compl_boundary d M⟩

lemma boundary_intOpen : ((𝓡 d).prod (𝓡∂ 1)).boundary (intOpen d M) = ∅ := by
  ext x; simp only [mem_empty_iff_false, iff_false]; rw [ModelWithCorners.boundary_open]; exact x.2

/-- The interior `M \ ∂M` equipped with its canonical boundaryless `𝓡 (d + 1)` manifold structure. -/
abbrev IntManifold : Type := EmptyBdyClosed d (intOpen d M) (boundary_intOpen d M)

omit [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
/-- Every compact smooth manifold with boundary is second countable. -/
theorem secondCountable_of_compact_bdy_manifold {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [CompactSpace M] : SecondCountableTopology M := by
  let H := ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (chartAt H x).source)
    (fun x ↦ (chartAt H x).open_source) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  have hsc : ∀ x : M, ∃ B : Set (Set M), B.Countable ∧ (∀ U ∈ B, IsOpen U) ∧
      ∀ U : Set M, IsOpen U → ∀ p ∈ U ∩ (chartAt H x).source, ∃ V ∈ B, p ∈ V ∧ V ⊆ U := fun x ↦ by
    let e := chartAt H x
    have : SecondCountableTopology (EuclideanHalfSpace 1) :=
      (Topology.IsInducing.subtypeVal :
        Topology.IsInducing (Subtype.val : EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin 1))).secondCountableTopology
    have : SecondCountableTopology H := instSecondCountableTopologyProd
    have : SecondCountableTopology e.target := Topology.IsInducing.subtypeVal.secondCountableTopology
    have : SecondCountableTopology e.source := e.toHomeomorphSourceTarget.secondCountableTopology
    obtain ⟨B₀, hB₀c, _, hB₀⟩ := TopologicalSpace.exists_countable_basis (↥e.source)
    refine ⟨(fun V : Set e.source ↦ Subtype.val '' V) '' B₀, hB₀c.image _,
      fun _ ⟨V, hV, hEq⟩ ↦ hEq ▸ e.open_source.isOpenMap_subtype_val V (hB₀.isOpen hV),
      fun U hU p ⟨hpU, hpe⟩ ↦ ?_⟩
    obtain ⟨V, hVB, hpV, hVU⟩ := hB₀.isOpen_iff.mp (hU.preimage continuous_subtype_val) ⟨p, hpe⟩ hpU
    exact ⟨Subtype.val '' V, ⟨V, hVB, rfl⟩, ⟨⟨p, hpe⟩, hpV, rfl⟩, fun _ ⟨_, hqV, hEq⟩ ↦ hEq ▸ hVU hqV⟩
  choose B hBc hBo hBcov using hsc
  exact (isTopologicalBasis_of_isOpen_of_nhds
    (fun U hU ↦ by rcases mem_iUnion₂.mp hU with ⟨x, _, hUx⟩; exact hBo x U hUx)
    (fun p U hpU hU ↦ by
      rcases mem_iUnion₂.mp (hs (mem_univ p)) with ⟨x, hxs, hpx⟩
      obtain ⟨V, hVx, hpV, hVU⟩ := hBcov x U hU p ⟨hpU, hpx⟩
      exact ⟨V, mem_iUnion₂.mpr ⟨x, hxs, hVx⟩, hpV, hVU⟩)).secondCountableTopology
    (s.countable_toSet.biUnion fun x _ ↦ hBc x)

/-- View a scalar function `G : M → ℝ` as a map `IntManifold d M → ℝ^1`. -/
def toEuclid1 {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    (G : M → ℝ) (x : IntManifold d M) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ G x.val.1)

lemma contMDiff_toEuclid1 {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] {G : M → ℝ}
    (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G) :
    ContMDiff (𝓡 (d + 1)) (𝓡 1) ∞ (toEuclid1 d G) := by
  rw [EmptyBdyClosed.contMDiff_from_iff]
  exact (((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun _ ↦ contDiff_id)).contMDiff).comp (hG.comp contMDiff_subtype_val)

/-- Density of regular values on the interior of a compact manifold with boundary. -/
theorem exists_regular_level_value {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] [CompactSpace M]
    {G : M → ℝ} (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b,
      Transversality.IsManifoldRegularValue (d + 1) 1 (toEuclid1 d G) (WithLp.toLp 2 (fun _ : Fin 1 ↦ c)) := by
  have : SecondCountableTopology M := secondCountable_of_compact_bdy_manifold d
  have : SecondCountableTopology (intOpen d M) := Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (IntManifold d M) :=
    (EmptyBdyClosed.toHomeomorph (d := d) (M := intOpen d M) (hbdy := boundary_intOpen d M)).secondCountableTopology
  have hdense := Transversality.dense_setOf_isManifoldRegularValue (contMDiff_toEuclid1 hG)
  let W : Set (EuclideanSpace ℝ (Fin 1)) := {v | v 0 ∈ Ioo a b}
  obtain ⟨y, hyW, hyreg⟩ := dense_iff_inter_open.mp hdense W
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous)
    ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (a + b) / 2), ⟨by linarith, by linarith⟩⟩
  have hyEq : WithLp.toLp 2 (fun _ : Fin 1 ↦ y 0) = y := by ext i; rw [Subsingleton.elim i 0]
  exact ⟨y 0, hyW, hyEq.symm ▸ hyreg⟩

end InteriorSard

/-! ### 3. Local Submersion Boxes and Single-Box Push-Up Maps -/

section LevelSetPush

variable {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]

/-- Constant 1D Euclidean target point `(c) ∈ ℝ^1`. -/
abbrev levelTarget (c : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ c)

/-- Local submersion product box around a point `x₀` of the regular level set `G⁻¹(c) ⊆ int(M)`. -/
structure SubmersionBox (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] (G : M → ℝ) (c : ℝ)
    (x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)) where
  cM : OpenPartialHomeomorph (IntManifold d M) (EuclideanSpace ℝ (Fin (d + 1)))
  hcM : cM ∈ atlas (EuclideanSpace ℝ (Fin (d + 1))) (IntManifold d M)
  hxM : x₀.1 ∈ cM.source
  dsub : Transversality.SubmersionChartData (d + 1) 1 (toEuclid1 d G ∘ cM.symm) cM.target (cM x₀.1)
  r : ℝ
  δ : ℝ
  hr : 0 < r
  hδ : 0 < δ
  box_sub : Metric.ball (dsub.ψ (cM x₀.1)).1 r ×ˢ Metric.ball (levelTarget c) δ ⊆ dsub.ψ.target

/-- Existence of a local submersion product box at every point of a regular level set. -/
theorem exists_submersionBox {G : M → ℝ} (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G) {c : ℝ}
    (hreg : Transversality.IsManifoldRegularValue (d + 1) 1 (toEuclid1 d G) (levelTarget c))
    (x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)) :
    Nonempty (SubmersionBox d G c x₀) := by
  let cM := chartAt (EuclideanSpace ℝ (Fin (d + 1))) x₀.1
  have hxM : x₀.1 ∈ cM.source := mem_chart_source _ x₀.1
  have hfloc : ContDiffOn ℝ ∞ (toEuclid1 d G ∘ cM.symm) cM.target :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiff_toEuclid1 hG).comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 (d + 1)) x₀.1)))
  have hsurj : Surjective (fderiv ℝ (toEuclid1 d G ∘ cM.symm) (cM x₀.1)) := by
    have hmfd := ((contMDiff_toEuclid1 hG x₀.1).mdifferentiableAt (by simp)).mfderiv
    have hfeq : fderiv ℝ (toEuclid1 d G ∘ cM.symm) (cM x₀.1) = mfderiv (𝓡 (d + 1)) (𝓡 1) (toEuclid1 d G) x₀.1 := by
      rw [hmfd]; simp [writtenInExtChartAt, extChartAt, cM, fderivWithin_univ, chartAt_self_eq, Function.comp_def]
    rw [hfeq]; exact hreg x₀.1 x₀.2
  obtain ⟨dsub⟩ := Transversality.exists_submersionChartData (Nat.succ_le_succ (Nat.zero_le d))
    cM.open_target hfloc (cM.map_source hxM) hsurj
  have hpair : dsub.ψ (cM x₀.1) = ((dsub.ψ (cM x₀.1)).1, levelTarget c) := by
    rw [dsub.eq_pair (cM x₀.1) dsub.mem_source]; simp [cM.left_inv hxM, x₀.2]
  obtain ⟨U₁, U₂, hU₁, hU₂, hu₁, hy₂, hprod⟩ :=
    isOpen_prod_iff.mp dsub.ψ.open_target _ _ (hpair ▸ dsub.ψ.map_source dsub.mem_source)
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU₁ _ hu₁
  obtain ⟨δ, hδ, hbδ⟩ := Metric.isOpen_iff.mp hU₂ _ hy₂
  exact ⟨⟨cM, chart_mem_atlas _ x₀.1, hxM, dsub, r, δ, hr, hδ, fun _ hp ↦ hprod ⟨hbr hp.1, hbδ hp.2⟩⟩⟩

namespace SubmersionBox

variable {G : M → ℝ} {c : ℝ}
  {x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)}
  (B : SubmersionBox d G c x₀)

def u₀ : EuclideanSpace ℝ (Fin d) := (B.dsub.ψ (B.cM x₀.1)).1
def boxOpen : Set (IntManifold d M) :=
  {x | x ∈ B.cM.source ∧ B.cM x ∈ B.dsub.ψ.source ∧
    B.dsub.ψ (B.cM x) ∈ Metric.ball B.u₀ B.r ×ˢ Metric.ball (levelTarget c) B.δ}
def coreOpen : Set (IntManifold d M) :=
  {x | x ∈ B.boxOpen ∧ B.dsub.ψ (B.cM x) ∈ Metric.ball B.u₀ (B.r / 4) ×ˢ Metric.ball (levelTarget c) (B.δ / 4)}
def bumpU : ContDiffBump B.u₀ := ⟨B.r / 4, 3 * B.r / 4, by linarith [B.hr], by linarith [B.hr]⟩
def bumpS : ContDiffBump (levelTarget c) := ⟨B.δ / 4, 3 * B.δ / 4, by linarith [B.hδ], by linarith [B.hδ]⟩
def suppSet : Set (IntManifold d M) :=
  (B.cM.symm ∘ B.dsub.ψ.symm) ''
    (Metric.closedBall B.u₀ (3 * B.r / 4) ×ˢ Metric.closedBall (levelTarget c) (3 * B.δ / 4))

lemma isOpen_boxOpen : IsOpen B.boxOpen := by
  have h1 := B.cM.continuousOn_toFun.isOpen_inter_preimage B.cM.open_source B.dsub.ψ.open_source
  have hcont : ContinuousOn (fun x ↦ B.dsub.ψ (B.cM x)) (B.cM.source ∩ B.cM ⁻¹' B.dsub.ψ.source) :=
    B.dsub.ψ.continuousOn_toFun.comp (B.cM.continuousOn_toFun.mono inter_subset_left) (fun _ hx ↦ hx.2)
  have hEq : B.boxOpen = (B.cM.source ∩ B.cM ⁻¹' B.dsub.ψ.source) ∩
      (fun x ↦ B.dsub.ψ (B.cM x)) ⁻¹' (Metric.ball B.u₀ B.r ×ˢ Metric.ball (levelTarget c) B.δ) := by
    ext x; simp only [mem_inter_iff, mem_preimage, boxOpen, mem_ofPred_eq]; tauto
  rw [hEq]; exact hcont.isOpen_inter_preimage h1 (Metric.isOpen_ball.prod Metric.isOpen_ball)

lemma isOpen_coreOpen : IsOpen B.coreOpen :=
  (B.dsub.ψ.continuousOn_toFun.comp (B.cM.continuousOn_toFun.mono fun _ hx ↦ hx.1)
    (fun _ hx ↦ hx.2.1)).isOpen_inter_preimage B.isOpen_boxOpen (Metric.isOpen_ball.prod Metric.isOpen_ball)

lemma mem_coreOpen : x₀.1 ∈ B.coreOpen := by
  have hpair : B.dsub.ψ (B.cM x₀.1) = (B.u₀, levelTarget c) :=
    Prod.ext rfl (by rw [B.dsub.eq_pair (B.cM x₀.1) B.dsub.mem_source]; simp [B.cM.left_inv B.hxM, x₀.2])
  exact ⟨⟨B.hxM, B.dsub.mem_source, hpair ▸ ⟨Metric.mem_ball_self B.hr, Metric.mem_ball_self B.hδ⟩⟩,
    hpair ▸ ⟨Metric.mem_ball_self (by linarith [B.hr]), Metric.mem_ball_self (by linarith [B.hδ])⟩⟩

lemma suppSet_subset_boxOpen : B.suppSet ⊆ B.boxOpen := by
  rintro _ ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
  have hmem : (u, s) ∈ Metric.ball B.u₀ B.r ×ˢ Metric.ball (levelTarget c) B.δ :=
    ⟨Metric.closedBall_subset_ball (by linarith [B.hr]) hu,
     Metric.closedBall_subset_ball (by linarith [B.hδ]) hs⟩
  have htgt := B.box_sub hmem
  have hsrc := B.dsub.source_subset (B.dsub.ψ.map_target htgt)
  refine ⟨B.cM.map_target hsrc, ?_, ?_⟩
  · dsimp only [Function.comp_apply]; rw [B.cM.right_inv hsrc]; exact B.dsub.ψ.map_target htgt
  · dsimp only [Function.comp_apply]; rw [B.cM.right_inv hsrc, B.dsub.ψ.right_inv htgt]; exact hmem

lemma isClosed_suppSet [T2Space M] : IsClosed B.suppSet := by
  have hsubT : Metric.closedBall B.u₀ (3 * B.r / 4) ×ˢ Metric.closedBall (levelTarget c) (3 * B.δ / 4) ⊆ B.dsub.ψ.target :=
    fun _ hp ↦ B.box_sub ⟨Metric.closedBall_subset_ball (by linarith [B.hr]) hp.1,
      Metric.closedBall_subset_ball (by linarith [B.hδ]) hp.2⟩
  exact (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
    (B.cM.continuousOn_invFun.comp (B.dsub.ψ.continuousOn_invFun.mono hsubT)
      fun _ hp ↦ B.dsub.source_subset (B.dsub.ψ.map_target (hsubT hp)))).isClosed

/-- Local push-up speed `β_B : IntManifold d M → ℝ`. -/
def beta (x : IntManifold d M) : ℝ :=
  if x ∈ B.boxOpen then (B.δ / 8) * B.bumpU (B.dsub.ψ (B.cM x)).1 * B.bumpS (B.dsub.ψ (B.cM x)).2 else 0

lemma beta_nonneg (x : IntManifold d M) : 0 ≤ B.beta x := by
  unfold beta; split_ifs; exact mul_nonneg (mul_nonneg (by linarith [B.hδ]) B.bumpU.nonneg) B.bumpS.nonneg; exact le_rfl

lemma beta_le (x : IntManifold d M) : B.beta x ≤ B.δ / 8 := by
  unfold beta; split_ifs
  · have h1 : B.bumpU (B.dsub.ψ (B.cM x)).1 * B.bumpS (B.dsub.ψ (B.cM x)).2 ≤ 1 :=
      mul_le_one₀ B.bumpU.le_one B.bumpS.nonneg B.bumpS.le_one
    nlinarith [B.hδ]
  · linarith [B.hδ]

lemma beta_pos_of_mem_core {x : IntManifold d M} (hx : x ∈ B.coreOpen) : 0 < B.beta x := by
  unfold beta; rw [if_pos hx.1, B.bumpU.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2.1),
    B.bumpS.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2.2)]
  linarith [B.hδ]

lemma beta_eq_zero_of_notMem_supp {x : IntManifold d M} (hx : x ∉ B.suppSet) : B.beta x = 0 := by
  unfold beta; split_ifs with hbox
  · have hnot : B.dsub.ψ (B.cM x) ∉ Metric.closedBall B.u₀ (3 * B.r / 4) ×ˢ Metric.closedBall (levelTarget c) (3 * B.δ / 4) :=
      fun hmem ↦ hx ⟨B.dsub.ψ (B.cM x), hmem, by
        change B.cM.symm (B.dsub.ψ.symm (B.dsub.ψ (B.cM x))) = x
        rw [B.dsub.ψ.left_inv hbox.2.1, B.cM.left_inv hbox.1]⟩
    rw [mem_prod] at hnot; push Not at hnot
    by_cases hu : (B.dsub.ψ (B.cM x)).1 ∈ Metric.closedBall B.u₀ (3 * B.r / 4)
    · have hs := hnot hu; rw [Metric.mem_closedBall, not_le] at hs
      simp [B.bumpS.zero_of_le_dist hs.le]
    · rw [Metric.mem_closedBall, not_le] at hu; simp [B.bumpU.zero_of_le_dist hu.le]
  · rfl

lemma continuous_beta [T2Space M] : Continuous B.beta := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ B.boxOpen
  · have hψ : ContinuousOn (fun z ↦ B.dsub.ψ (B.cM z)) B.boxOpen :=
      B.dsub.ψ.continuousOn_toFun.comp (B.cM.continuousOn_toFun.mono fun _ h ↦ h.1) fun _ h ↦ h.2.1
    have hcont : ContinuousOn (fun z ↦ (B.δ / 8) * B.bumpU (B.dsub.ψ (B.cM z)).1 * B.bumpS (B.dsub.ψ (B.cM z)).2) B.boxOpen :=
      ((continuousOn_const (c := B.δ / 8)).mul
        (B.bumpU.continuous.comp_continuousOn (continuous_fst.comp_continuousOn hψ))).mul
        (B.bumpS.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hψ))
    exact (hcont.continuousAt (B.isOpen_boxOpen.mem_nhds hx)).congr
      (Filter.Eventually.mono (B.isOpen_boxOpen.mem_nhds hx) fun z hz ↦ by
        have hz' : z ∈ B.boxOpen := hz; simp [beta, hz'])
  · exact continuousAt_const.congr (Filter.Eventually.mono
      (B.isClosed_suppSet.isOpen_compl.mem_nhds fun h ↦ hx (B.suppSet_subset_boxOpen h))
      fun _ hz ↦ (B.beta_eq_zero_of_notMem_supp hz).symm)

/-- Single-box smooth push-up map `boxPush B t x` on `IntManifold d M`. -/
def boxPush (t : ℝ) (x : IntManifold d M) : IntManifold d M :=
  if x ∈ B.boxOpen then
    let p := B.dsub.ψ (B.cM x)
    B.cM.symm (B.dsub.ψ.symm (p.1, p.2 + WithLp.toLp 2 (fun _ : Fin 1 ↦ t * B.beta x)))
  else x

private lemma shifted_mem_box {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) {x : IntManifold d M} (hx : x ∈ B.boxOpen) :
    ((B.dsub.ψ (B.cM x)).1, (B.dsub.ψ (B.cM x)).2 + WithLp.toLp 2 (fun _ : Fin 1 ↦ t * B.beta x)) ∈
      Metric.ball B.u₀ B.r ×ˢ Metric.ball (levelTarget c) B.δ := by
  by_cases hsupp : x ∈ B.suppSet
  · rcases hsupp with ⟨⟨u, s⟩, ⟨hu, hs⟩, hEq⟩
    have htgt := B.box_sub ⟨Metric.closedBall_subset_ball (by linarith [B.hr]) hu,
      Metric.closedBall_subset_ball (by linarith [B.hδ]) hs⟩
    have hp : B.dsub.ψ (B.cM x) = (u, s) := by
      rw [← hEq]; change B.dsub.ψ (B.cM (B.cM.symm (B.dsub.ψ.symm (u, s)))) = (u, s)
      rw [B.cM.right_inv (B.dsub.source_subset (B.dsub.ψ.map_target htgt)), B.dsub.ψ.right_inv htgt]
    rw [hp]; refine ⟨Metric.closedBall_subset_ball (by linarith [B.hr]) hu, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖s - levelTarget c‖ ≤ 3 * B.δ / 4 := Metric.mem_closedBall.mp hs
    have h2 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t * B.beta x)‖ < B.δ / 8 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_mul, abs_abs, abs_of_nonneg (B.beta_nonneg x)]
      rcases eq_or_lt_of_le (B.beta_nonneg x) with h0 | hpos
      · rw [← h0, mul_zero]; linarith [B.hδ]
      · exact (mul_lt_mul_of_pos_right (abs_lt.mpr ht) hpos).trans_le (by linarith [B.beta_le x])
    calc ‖s + WithLp.toLp 2 (fun _ : Fin 1 ↦ t * B.beta x) - levelTarget c‖
        = ‖(s - levelTarget c) + WithLp.toLp 2 (fun _ : Fin 1 ↦ t * B.beta x)‖ := by congr 1; abel
      _ ≤ ‖s - levelTarget c‖ + ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ t * B.beta x)‖ := norm_add_le _ _
      _ < B.δ := by linarith [B.hδ]
  · have h0 : WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext i; rfl
    rw [B.beta_eq_zero_of_notMem_supp hsupp, mul_zero, h0, add_zero]; exact hx.2.2

lemma boxPush_eq_self_of_beta_zero {t : ℝ} {x : IntManifold d M} (h0 : B.beta x = 0) : B.boxPush t x = x := by
  unfold boxPush; split_ifs with hx
  · dsimp only; rw [h0, mul_zero, show WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from by ext i; rfl,
      add_zero, B.dsub.ψ.left_inv hx.2.1, B.cM.left_inv hx.1]
  · rfl

lemma boxPush_zero (x : IntManifold d M) : B.boxPush 0 x = x := by
  unfold boxPush; split_ifs with hx
  · dsimp only; rw [zero_mul, show WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from by ext i; rfl,
      add_zero, B.dsub.ψ.left_inv hx.2.1, B.cM.left_inv hx.1]
  · rfl

lemma boxPush_G {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (x : IntManifold d M) :
    G (B.boxPush t x).val.1 = G x.val.1 + t * B.beta x := by
  unfold boxPush; split_ifs with hx
  · set q := ((B.dsub.ψ (B.cM x)).1, (B.dsub.ψ (B.cM x)).2 + WithLp.toLp 2 (fun _ : Fin 1 ↦ t * B.beta x))
    have hqtgt := B.box_sub (B.shifted_mem_box ht hx)
    have h1 := B.dsub.eq_pair (B.dsub.ψ.symm q) (B.dsub.ψ.map_target hqtgt)
    rw [B.dsub.ψ.right_inv hqtgt] at h1
    have h2 := B.dsub.eq_pair (B.cM x) hx.2.1
    have hs1 : (toEuclid1 d G (B.cM.symm (B.dsub.ψ.symm q))) 0 = q.2 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (congrArg Prod.snd h1).symm
    have hs2 : (B.dsub.ψ (B.cM x)).2 0 = (toEuclid1 d G x) 0 := by
      simpa [B.cM.left_inv hx.1] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (congrArg Prod.snd h2)
    change (toEuclid1 d G (B.cM.symm (B.dsub.ψ.symm q))) 0 = (toEuclid1 d G x) 0 + t * B.beta x
    rw [hs1]; change (B.dsub.ψ (B.cM x)).2 0 + t * B.beta x = _; rw [hs2]
  · simp [beta, hx]

lemma contMDiffOn_boxPush [T2Space M] (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (d + 1))) (𝓡 (d + 1)) ∞
      (fun p : ℝ × IntManifold d M ↦ B.boxPush p.1 p.2) (Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
  rintro ⟨t₀, x₀'⟩ ⟨ht₀, _⟩
  by_cases hx₀ : x₀' ∈ B.boxOpen
  · have hopen : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ B.boxOpen) := isOpen_Ioo.prod B.isOpen_boxOpen
    have hcM_max := IsManifold.subset_maximalAtlas (I := 𝓡 (d + 1)) (n := ∞) B.hcM
    have hcM_symm := contMDiffOn_symm_of_mem_maximalAtlas hcM_max
    have hψ_smooth : ContDiffOn ℝ ∞ B.dsub.ψ B.dsub.ψ.source :=
      (B.dsub.π.contDiff.contDiffOn.prodMk
        ((contMDiffOn_iff_contDiffOn.mp ((contMDiff_toEuclid1 hG).comp_contMDiffOn hcM_symm)).mono B.dsub.source_subset)).congr
        B.dsub.eq_pair
    let shiftF : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ (p.2.1, p.2.2 + WithLp.toLp 2 (fun _ : Fin 1 ↦ p.1 * ((B.δ / 8) * B.bumpU p.2.1 * B.bumpS p.2.2)))
    have hshift : ContDiff ℝ ∞ shiftF :=
      (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
          (contDiff_pi.mpr fun _ ↦ contDiff_fst.mul
            ((contDiff_const.mul (B.bumpU.contDiff.comp (contDiff_fst.comp contDiff_snd))).mul
              (B.bumpS.contDiff.comp (contDiff_snd.comp contDiff_snd))))))
    let Uloc : Set (ℝ × EuclideanSpace ℝ (Fin (d + 1))) :=
      Ioo (-1 : ℝ) 1 ×ˢ (B.cM '' B.boxOpen)
    have hmaps1 : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ shiftF (q.1, B.dsub.ψ q.2))
        Uloc B.dsub.ψ.target := by
      rintro ⟨t, v⟩ ⟨ht, x, hx, rfl⟩
      have hEq : shiftF (t, B.dsub.ψ (B.cM x)) =
          ((B.dsub.ψ (B.cM x)).1, (B.dsub.ψ (B.cM x)).2 + WithLp.toLp 2 (fun _ : Fin 1 ↦ t * B.beta x)) := by
        simp [shiftF, beta, hx]
      dsimp only; rw [hEq]; exact B.box_sub (B.shifted_mem_box ht hx)
    have hlocCD : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦
        B.dsub.ψ.symm (shiftF (q.1, B.dsub.ψ q.2))) Uloc :=
      B.dsub.contDiffOn_symm.comp (hshift.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk
        (hψ_smooth.comp contDiff_snd.contDiffOn fun _ hq ↦ by
          rcases hq.2 with ⟨x, hx, hEq⟩; rw [← hEq]; exact hx.2.1))) hmaps1
    have hlocM : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (d + 1))) (𝓡 (d + 1)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin (d + 1)) ↦ B.dsub.ψ.symm (shiftF (q.1, B.dsub.ψ q.2))) Uloc :=
      fun q hq ↦ contMDiffWithinAt_iff.mpr ⟨hlocCD.continuousOn q hq, by
        simpa [chartAt_self_eq, Function.comp_def] using hlocCD q hq⟩
    have hcomp := hcM_symm.comp
      (hlocM.comp (contMDiff_fst.contMDiffOn.prodMk
        ((contMDiffOn_of_mem_maximalAtlas hcM_max).comp contMDiff_snd.contMDiffOn fun _ (hq : _ ∈ Ioo (-1 : ℝ) 1 ×ˢ B.boxOpen) ↦ hq.2.1))
        fun ⟨_, x⟩ ⟨ht, hx⟩ ↦ ⟨ht, x, hx, rfl⟩)
      (fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ B.dsub.source_subset (B.dsub.ψ.map_target (hmaps1 ⟨ht, x, hx, rfl⟩)))
    exact ((hcomp.contMDiffAt (hopen.mem_nhds ⟨ht₀, hx₀⟩)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hopen.mem_nhds ⟨ht₀, hx₀⟩) fun ⟨_, _⟩ ⟨_, hx⟩ ↦ by
        simp [boxPush, shiftF, beta, hx])).contMDiffWithinAt
  · exact (contMDiff_snd.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.mono
      ((isOpen_Ioo.prod B.isClosed_suppSet.isOpen_compl).mem_nhds ⟨ht₀, fun h ↦ hx₀ (B.suppSet_subset_boxOpen h)⟩)
      fun _ ⟨_, hx⟩ ↦ B.boxPush_eq_self_of_beta_zero (B.beta_eq_zero_of_notMem_supp hx))).contMDiffWithinAt

end SubmersionBox

/-! ### 4. Finite Composition `levelPush`, Monotonicity, and Normal Derivative -/

/-- Finite composition of single-box push-up maps on `IntManifold d M`. -/
def levelPush (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] {G : M → ℝ} {c : ℝ}
    (L : List (Σ x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c), SubmersionBox d G c x₀))
    (t : ℝ) (x : IntManifold d M) : IntManifold d M :=
  match L with | [] => x | B :: bs => B.2.boxPush t (levelPush d bs t x)

lemma levelPush_zero {G : M → ℝ} {c : ℝ}
    (L : List (Σ x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c), SubmersionBox d G c x₀))
    (x : IntManifold d M) : levelPush d L 0 x = x := by
  induction L with | nil => rfl | cons B bs ih => simp only [levelPush, ih, B.2.boxPush_zero]

lemma contMDiffOn_levelPush [T2Space M] {G : M → ℝ} (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G) {c : ℝ}
    (L : List (Σ x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c), SubmersionBox d G c x₀)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 (d + 1))) (𝓡 (d + 1)) ∞
      (fun p : ℝ × IntManifold d M ↦ levelPush d L p.1 p.2) (Ioo (-1 : ℝ) 1 ×ˢ Set.univ) := by
  induction L with
  | nil => exact contMDiff_snd.contMDiffOn
  | cons B bs ih => exact (B.2.contMDiffOn_boxPush hG).comp (contMDiff_fst.contMDiffOn.prodMk ih) fun _ hp ↦ ⟨hp.1, mem_univ _⟩

lemma levelPush_G_ge_of_nonneg {G : M → ℝ} {c : ℝ}
    (L : List (Σ x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c),
      SubmersionBox d G c x₀)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (x : IntManifold d M) :
    G x.val.1 ≤ G (levelPush d L t x).val.1 ∧
      (0 < t → G (levelPush d L t x).val.1 = G x.val.1 →
        levelPush d L t x = x ∧ ∀ B ∈ L, B.2.beta x = 0) := by
  have htI : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
  induction L with
  | nil => exact ⟨le_rfl, fun _ _ ↦ ⟨rfl, fun _ h ↦ by simp at h⟩⟩
  | cons B bs ih =>
    rcases ih with ⟨hge, heq⟩
    have hstep : G (levelPush d (B :: bs) t x).val.1 = G (levelPush d bs t x).val.1 + t * B.2.beta (levelPush d bs t x) :=
      B.2.boxPush_G htI _
    have hnn := mul_nonneg ht0 (B.2.beta_nonneg (levelPush d bs t x))
    refine ⟨by linarith, fun htp hEq ↦ ?_⟩
    have hβ0 : B.2.beta (levelPush d bs t x) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left htp.ne'
    rcases heq htp (by linarith) with ⟨hyx, hall⟩; rw [hyx] at hβ0
    exact ⟨by simp only [levelPush, hyx]; exact B.2.boxPush_eq_self_of_beta_zero hβ0,
      fun B' hB' ↦ (List.mem_cons.mp hB').elim (fun h ↦ h ▸ hβ0) (hall B')⟩

lemma levelPush_G_le_of_nonpos {G : M → ℝ} {c : ℝ}
    (L : List (Σ x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c),
      SubmersionBox d G c x₀)) {t : ℝ} (ht1 : -1 < t) (ht0 : t ≤ 0) (x : IntManifold d M) :
    G (levelPush d L t x).val.1 ≤ G x.val.1 ∧
      (t < 0 → G (levelPush d L t x).val.1 = G x.val.1 →
        levelPush d L t x = x ∧ ∀ B ∈ L, B.2.beta x = 0) := by
  have htI : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht1, by linarith⟩
  induction L with
  | nil => exact ⟨le_rfl, fun _ _ ↦ ⟨rfl, fun _ h ↦ by simp at h⟩⟩
  | cons B bs ih =>
    rcases ih with ⟨hle, heq⟩
    have hstep : G (levelPush d (B :: bs) t x).val.1 = G (levelPush d bs t x).val.1 + t * B.2.beta (levelPush d bs t x) :=
      B.2.boxPush_G htI _
    have hnp := mul_nonpos_of_nonpos_of_nonneg ht0 (B.2.beta_nonneg (levelPush d bs t x))
    refine ⟨by linarith, fun htn hEq ↦ ?_⟩
    have hβ0 : B.2.beta (levelPush d bs t x) = 0 := (mul_eq_zero.mp (by linarith)).resolve_left htn.ne
    rcases heq htn (by linarith) with ⟨hyx, hall⟩; rw [hyx] at hβ0
    exact ⟨by simp only [levelPush, hyx]; exact B.2.boxPush_eq_self_of_beta_zero hβ0,
      fun B' hB' ↦ (List.mem_cons.mp hB').elim (fun h ↦ h ▸ hβ0) (hall B')⟩

private lemma hasDerivAt_mul_continuousAt {h : ℝ → ℝ} (hh : ContinuousAt h 0) :
    HasDerivAt (fun t : ℝ ↦ t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (hh.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [smul_eq_mul, inv_mul_cancel_left₀ (show t ≠ 0 from ht)]

/-- Exact derivative of `t ↦ G (levelPush d L t x)` at `t = 0`: the sum of local push-up speeds. -/
lemma hasDerivAt_G_levelPush [T2Space M] {G : M → ℝ} (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G) {c : ℝ}
    (L : List (Σ x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c),
      SubmersionBox d G c x₀)) (x : IntManifold d M) :
    HasDerivAt (fun t : ℝ ↦ G (levelPush d L t x).val.1) ((L.map (fun B ↦ B.2.beta x)).sum) 0 := by
  induction L with
  | nil => simpa [levelPush] using hasDerivAt_const (0 : ℝ) (G x.val.1)
  | cons B bs ih =>
    have hcont : ContinuousAt (fun t : ℝ ↦ B.2.beta (levelPush d bs t x)) 0 :=
      B.2.continuous_beta.continuousAt.comp
        (((contMDiffOn_levelPush hG bs).continuousOn.continuousAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by norm_num, by norm_num⟩, mem_univ x⟩)).comp
          (continuousAt_id.prodMk continuousAt_const))
    have hterm : HasDerivAt (fun t : ℝ ↦ t * B.2.beta (levelPush d bs t x)) (B.2.beta x) 0 := by
      simpa [levelPush_zero] using hasDerivAt_mul_continuousAt hcont
    have hev : (fun t : ℝ ↦ G (levelPush d (B :: bs) t x).val.1) =ᶠ[𝓝 0]
        fun t : ℝ ↦ G (levelPush d bs t x).val.1 + t * B.2.beta (levelPush d bs t x) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
        fun t ht ↦ B.2.boxPush_G ht (levelPush d bs t x)
    simpa [List.map_cons, List.sum_cons, add_comm] using (ih.add hterm).congr_of_eventuallyEq hev

/-- Compactness of a regular interior level set `G⁻¹(c)` when `c` is not attained on `∂M`. -/
theorem compactSpace_regularLevel [CompactSpace M] {G : M → ℝ} (hG : Continuous G) {c : ℝ}
    (hbdy : ∀ x ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary M, G x ≠ c) :
    CompactSpace (Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)) := by
  let S := Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)
  let K : Set M := {x : M | G x = c}
  let hE := EmptyBdyClosed.toHomeomorph (d := d) (M := intOpen d M) (hbdy := boundary_intOpen d M)
  let e : S ≃ₜ K :=
    { toFun := fun x ↦ ⟨x.1.val.1, congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) x.2⟩
      invFun := fun y ↦ ⟨⟨⟨y.1, fun hb ↦ hbdy y.1 hb y.2⟩⟩, by ext i; rw [Subsingleton.elim i 0]; exact y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp (hE.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := Continuous.subtype_mk
        (hE.symm.continuous.comp (continuous_subtype_val.subtype_mk (fun y : K ↦ fun hb ↦ hbdy y.1 hb y.2)))
        (fun y : K ↦ by ext i; rw [Subsingleton.elim i 0]; exact y.2) }
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_eq hG continuous_const).isCompact
  exact e.symm.compactSpace

/-- Existence of a finite push-up box list covering a compact regular interior level set `G⁻¹(c)`,
giving strictly positive normal derivative and exact sign characterization. -/
theorem exists_levelPush_cover [T2Space M] [CompactSpace M]
    {G : M → ℝ} (hG : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞ G) {c : ℝ}
    (hbdy : ∀ x ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary M, G x ≠ c)
    (hreg : Transversality.IsManifoldRegularValue (d + 1) 1 (toEuclid1 d G) (levelTarget c)) :
    ∃ L : List (Σ x₀ : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c),
        SubmersionBox d G c x₀),
      ∀ p : Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c),
        0 < (L.map (fun B ↦ B.2.beta p.1)).sum ∧
        ∀ t ∈ Ioo (-1 : ℝ) 1,
          (c ≤ G (levelPush d L t p.1).val.1 ↔ 0 ≤ t) ∧
          (G (levelPush d L t p.1).val.1 ≤ c ↔ t ≤ 0) := by
  let S := Transversality.ManifoldRegularLevelSet (toEuclid1 d G) (levelTarget c)
  have : CompactSpace S := compactSpace_regularLevel hG.continuous hbdy
  let boxOf : ∀ x₀ : S, SubmersionBox d G c x₀ := fun x₀ ↦ Classical.choice (exists_submersionBox hG hreg x₀)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x₀ : S ↦ (Subtype.val : S → IntManifold d M) ⁻¹' (boxOf x₀).coreOpen)
    (fun x₀ ↦ (boxOf x₀).isOpen_coreOpen.preimage continuous_subtype_val)
    (fun p _ ↦ mem_iUnion.mpr ⟨p, (boxOf p).mem_coreOpen⟩)
  let L : List (Σ x₀ : S, SubmersionBox d G c x₀) := s.toList.map fun x₀ ↦ ⟨x₀, boxOf x₀⟩
  refine ⟨L, fun p ↦ ?_⟩
  have hmem : ∃ B ∈ L, 0 < B.2.beta p.1 := by
    rcases mem_iUnion₂.mp (hs (mem_univ p)) with ⟨x₀, hx₀s, hcore⟩
    exact ⟨⟨x₀, boxOf x₀⟩, List.mem_map.mpr ⟨x₀, Finset.mem_toList.mpr hx₀s, rfl⟩, (boxOf x₀).beta_pos_of_mem_core hcore⟩
  have hsumPos : 0 < (L.map (fun B ↦ B.2.beta p.1)).sum := by
    obtain ⟨B₀, hB₀L, hB₀pos⟩ := hmem
    linarith [List.single_le_sum (fun r hr ↦ by rcases List.mem_map.mp hr with ⟨B, _, rfl⟩; exact B.2.beta_nonneg p.1)
      _ (List.mem_map.mpr ⟨B₀, hB₀L, rfl⟩)]
  have hGp : G p.1.val.1 = c := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) p.2
  refine ⟨hsumPos, fun t ht ↦ ?_⟩
  have hpos : 0 < t → c < G (levelPush d L t p.1).val.1 := fun htp ↦ by
    rcases levelPush_G_ge_of_nonneg L htp.le ht.2 p.1 with ⟨hge, heq⟩; rw [hGp] at hge
    refine lt_of_le_of_ne hge fun hEq ↦ ?_; obtain ⟨B₀, hB₀L, _⟩ := hmem; linarith [(heq htp (hEq.symm.trans hGp.symm)).2 B₀ hB₀L]
  have hneg : t < 0 → G (levelPush d L t p.1).val.1 < c := fun htn ↦ by
    rcases levelPush_G_le_of_nonpos L ht.1 htn.le p.1 with ⟨hle, heq⟩; rw [hGp] at hle
    refine lt_of_le_of_ne hle fun hEq ↦ ?_; obtain ⟨B₀, hB₀L, _⟩ := hmem; linarith [(heq htn (hEq.trans hGp.symm)).2 B₀ hB₀L]
  exact ⟨⟨fun hge ↦ by by_contra h; exact (not_lt.mpr hge) (hneg (lt_of_not_ge h)),
          fun ht0 ↦ by rcases lt_or_eq_of_le ht0 with htp | rfl; exact (hpos htp).le; rw [levelPush_zero, hGp]⟩,
         ⟨fun hle ↦ by by_contra h; exact (not_lt.mpr hle) (hpos (lt_of_not_ge h)),
          fun ht0 ↦ by rcases lt_or_eq_of_le ht0 with htn | rfl; exact (hneg htn).le; rw [levelPush_zero, hGp]⟩⟩

end LevelSetPush

end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
