/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.LensSpaceAction
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore

/-!
# Smooth Quotient Lens Spaces `L(m; w₁, …, w_d) = S^{2d-1} / ℤ_m`

Constructs smooth closed manifold structures on arbitrary weighted lens spaces
`L(m; w₁, …, w_d) = S^{2d-1} / ℤ_m` for `d ≥ 1`, `m ≥ 1`, and coprime rotation weights
`w : Fin d → ℤ` (`∀ i, Nat.Coprime m (w i).natAbs`):
1. Quotient topology on `SmoothLensSpace d m w hw := Quotient (lensSetoid d m w)` with open
   covering projection `lensProj`, `CompactSpace`, and `T2Space`.
2. Local disjoint slice homeomorphisms and smooth atlas giving `ChartedSpace`,
   `IsManifold (𝓡 (2 * d - 1)) ∞`, `BoundarylessManifold`, and
   `IsLocalDiffeomorph (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1)) ∞ (lensProj d m w hw)`.
3. Placement into `HausdorffSingularManifold` and `UnorientedBordismGroup`, explicit `C^∞`
   diffeomorphisms `L(1; w) ≃ S^{2d-1}` and `L(2; 1, …, 1) ≃ ℝℙ^{2d-1}`, and 3D / 5D
   specializations (`L(3; 1, 1)`, `L(5; 1, 2)`, `L₅(4; 1, 1, 3)`).
-/

noncomputable section

open Metric Set Function Topology
open scoped Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Quotient space, open projection, compactness, and Hausdorff property -/

/-- Orbit equivalence relation on `S^{2d-1}` under the weighted `ZMod m`-action. -/
def lensSetoid (d m : ℕ) (w : Fin d → ℤ) : Setoid (SmoothSphere (2 * d - 1)) where
  r x y := ∃ k : ZMod m, lensAction d m w k x = y
  iseqv :=
    { refl := fun x => ⟨0, lensAction_zero d m w x⟩
      symm := fun {x y} ⟨k, hk⟩ => ⟨-k, by
        rw [← hk, ← lensAction_add, neg_add_cancel, lensAction_zero]⟩
      trans := fun {x y z} ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ => ⟨k₂ + k₁, by
        rw [lensAction_add, h₁, h₂]⟩ }

/-- The smooth quotient lens space `L(m; w₁, …, w_d) = S^{2d-1} / ℤ_m`. -/
def SmoothLensSpace (d m : ℕ) (w : Fin d → ℤ) (_hw : ∀ i, Nat.Coprime m (w i).natAbs) : Type :=
  Quotient (lensSetoid d m w)

instance (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    TopologicalSpace (SmoothLensSpace d m w hw) :=
  inferInstanceAs (TopologicalSpace (Quotient (lensSetoid d m w)))

/-- Canonical quotient covering projection `S^{2d-1} → L(m; w₁, …, w_d)`. -/
def lensProj (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    SmoothSphere (2 * d - 1) → SmoothLensSpace d m w hw :=
  Quotient.mk (lensSetoid d m w)

instance (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    Nonempty (SmoothLensSpace d m w hw) :=
  ⟨lensProj d m w hw (smoothSphereBasepoint (2 * d - 1))⟩

instance (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    CompactSpace (SmoothLensSpace d m w hw) :=
  inferInstanceAs (CompactSpace (Quotient (lensSetoid d m w)))

theorem lensProj_eq_iff {d m : ℕ} {w : Fin d → ℤ} {hw : ∀ i, Nat.Coprime m (w i).natAbs}
    {x y : SmoothSphere (2 * d - 1)} :
    lensProj d m w hw x = lensProj d m w hw y ↔ ∃ k : ZMod m, lensAction d m w k x = y :=
  Quotient.eq'

theorem lensProj_action (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (k : ZMod m) (x : SmoothSphere (2 * d - 1)) :
    lensProj d m w hw (lensAction d m w k x) = lensProj d m w hw x :=
  lensProj_eq_iff.mpr ⟨-k, by rw [← lensAction_add, neg_add_cancel, lensAction_zero]⟩

theorem continuous_lensProj (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    Continuous (lensProj d m w hw) :=
  continuous_quotient_mk'

theorem isQuotientMap_lensProj (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    IsQuotientMap (lensProj d m w hw) :=
  isQuotientMap_quotient_mk'

theorem lensProj_surjective (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    Surjective (lensProj d m w hw) :=
  Quotient.mk_surjective

theorem lensProj_preimage_image (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (U : Set (SmoothSphere (2 * d - 1))) :
    lensProj d m w hw ⁻¹' (lensProj d m w hw '' U) =
      ⋃ k : ZMod m, (lensAction d m w k) ⁻¹' U := by
  ext x
  simp only [mem_preimage, mem_image, mem_iUnion, lensProj_eq_iff]
  constructor
  · rintro ⟨y, hy, k, rfl⟩
    exact ⟨-k, by simpa [← lensAction_add, neg_add_cancel, lensAction_zero] using hy⟩
  · rintro ⟨k, hk⟩
    exact ⟨lensAction d m w k x, hk, -k, by rw [← lensAction_add, neg_add_cancel, lensAction_zero]⟩

theorem isOpenMap_lensProj (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    IsOpenMap (lensProj d m w hw) := by
  intro U hU
  rw [← (isQuotientMap_lensProj d m w hw).isOpen_preimage, lensProj_preimage_image]
  exact isOpen_iUnion fun k => hU.preimage (isometry_lensAction d m w k).continuous

instance instT2SpaceSmoothLensSpace (d m : ℕ) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    T2Space (SmoothLensSpace d m w hw) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨x, rfl⟩ := lensProj_surjective d m w hw p
  obtain ⟨y, rfl⟩ := lensProj_surjective d m w hw q
  by_cases hm : 1 ≤ m
  · have : NeZero m := ⟨by omega⟩
    have hpos : ∀ k : ZMod m, 0 < dist (lensAction d m w k x) y := fun k =>
      dist_pos.mpr fun h => hpq (lensProj_eq_iff.mpr ⟨k, h⟩)
    set δ := Finset.univ.inf' Finset.univ_nonempty (fun k : ZMod m => dist (lensAction d m w k x) y)
    have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ => hpos k
    refine ⟨lensProj d m w hw '' Metric.ball x (δ / 2), lensProj d m w hw '' Metric.ball y (δ / 2),
      isOpenMap_lensProj d m w hw _ Metric.isOpen_ball,
      isOpenMap_lensProj d m w hw _ Metric.isOpen_ball,
      ⟨x, Metric.mem_ball_self (by linarith), rfl⟩,
      ⟨y, Metric.mem_ball_self (by linarith), rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', hxy⟩
    obtain ⟨k, hk⟩ := lensProj_eq_iff.mp hxy.symm
    have hle : δ ≤ dist (lensAction d m w k x) y := Finset.inf'_le _ (Finset.mem_univ k)
    have htri : dist (lensAction d m w k x) y ≤
        dist (lensAction d m w k x) (lensAction d m w k x') + dist y' y := by
      simpa [hk] using dist_triangle (lensAction d m w k x) y' y
    have hiso : dist (lensAction d m w k x) (lensAction d m w k x') = dist x x' :=
      (isometry_lensAction d m w k).dist_eq x x'
    have hx'd : dist x x' < δ / 2 := by rw [dist_comm]; exact hx'
    have hy'd : dist y' y < δ / 2 := hy'
    linarith
  · have hm0 : m = 0 := by omega
    have hne : x ≠ y := fun h => hpq (congrArg _ h)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    refine ⟨lensProj d m w hw '' U, lensProj d m w hw '' V,
      isOpenMap_lensProj d m w hw _ hU, isOpenMap_lensProj d m w hw _ hV,
      ⟨x, hxU, rfl⟩, ⟨y, hyV, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', hxy⟩
    obtain ⟨k, hk⟩ := lensProj_eq_iff.mp hxy.symm
    rw [lensAction_zero_deg (Or.inr hm0)] at hk
    exact Set.disjoint_left.mp hUV hx' (hk ▸ hy')

/-! ### 2. Disjoint slices, smooth atlas, and local diffeomorphism covering projection -/

/-- Around every `x ∈ S^{2d-1}` there is an open ball on which `lensProj` is injective. -/
theorem exists_lens_disjoint_ball (d m : ℕ) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) (x : SmoothSphere (2 * d - 1)) :
    ∃ r > 0, ∀ y₁ ∈ Metric.ball x r, ∀ y₂ ∈ Metric.ball x r,
      lensProj d m w hw y₁ = lensProj d m w hw y₂ → y₁ = y₂ := by
  by_cases hdm : 1 ≤ d ∧ 1 ≤ m
  · have : NeZero m := ⟨by omega⟩
    by_cases hne : (Finset.univ.erase (0 : ZMod m)).Nonempty
    · have hpos : ∀ k ∈ Finset.univ.erase (0 : ZMod m), 0 < dist (lensAction d m w k x) x :=
        fun k hk => dist_pos.mpr fun h =>
          (Finset.mem_erase.mp hk).1 (lensAction_free hdm.1 hdm.2 hw k x h)
      set δ := (Finset.univ.erase (0 : ZMod m)).inf' hne
        (fun k : ZMod m => dist (lensAction d m w k x) x)
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr hpos
      refine ⟨δ / 2, by linarith, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
      obtain ⟨k, hk⟩ := lensProj_eq_iff.mp heq
      by_cases hk0 : k = 0
      · subst hk0; simpa [lensAction_zero] using hk
      · exfalso
        have hmem : k ∈ Finset.univ.erase (0 : ZMod m) :=
          Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
        have hle : δ ≤ dist (lensAction d m w k x) x := Finset.inf'_le _ hmem
        have htri : dist (lensAction d m w k x) x ≤
            dist (lensAction d m w k x) (lensAction d m w k y₁) + dist y₂ x := by
          simpa [hk] using dist_triangle (lensAction d m w k x) y₂ x
        have hiso : dist (lensAction d m w k x) (lensAction d m w k y₁) = dist x y₁ :=
          (isometry_lensAction d m w k).dist_eq x y₁
        have h1 : dist x y₁ < δ / 2 := by rw [dist_comm]; exact hy₁
        have h2 : dist y₂ x < δ / 2 := hy₂
        linarith
    · refine ⟨1, zero_lt_one, fun y₁ _ y₂ _ heq => ?_⟩
      obtain ⟨k, hk⟩ := lensProj_eq_iff.mp heq
      have hk0 : k = 0 := by
        by_contra h0
        exact hne ⟨k, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ k⟩⟩
      subst hk0; simpa [lensAction_zero] using hk
  · refine ⟨1, zero_lt_one, fun y₁ _ y₂ _ heq => ?_⟩
    obtain ⟨k, hk⟩ := lensProj_eq_iff.mp heq
    have hdeg : d = 0 ∨ m = 0 := by omega
    rw [lensAction_zero_deg hdeg] at hk
    exact hk

/-- Chosen open slice neighborhood of `x ∈ S^{2d-1}` inside the sphere chart at `x` on which
`lensProj` is injective. -/
def lensSliceDomain (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (x : SmoothSphere (2 * d - 1)) : Set (SmoothSphere (2 * d - 1)) :=
  Metric.ball x (Classical.choose (exists_lens_disjoint_ball d m w hw x)) ∩
    (chartAt (EuclideanSpace ℝ (Fin (2 * d - 1))) x).source

theorem isOpen_lensSliceDomain (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (x : SmoothSphere (2 * d - 1)) :
    IsOpen (lensSliceDomain d m w hw x) :=
  Metric.isOpen_ball.inter (chartAt _ x).open_source

theorem mem_lensSliceDomain_self (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (x : SmoothSphere (2 * d - 1)) :
    x ∈ lensSliceDomain d m w hw x :=
  ⟨Metric.mem_ball_self (Classical.choose_spec (exists_lens_disjoint_ball d m w hw x)).1,
    mem_chart_source _ x⟩

theorem lensProj_injOn_slice (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (x : SmoothSphere (2 * d - 1)) :
    Set.InjOn (lensProj d m w hw) (lensSliceDomain d m w hw x) :=
  fun _ hy₁ _ hy₂ heq =>
    (Classical.choose_spec (exists_lens_disjoint_ball d m w hw x)).2 _ hy₁.1 _ hy₂.1 heq

open Classical in
/-- Restriction of `lensProj` to `lensSliceDomain x` as an `OpenPartialHomeomorph`. -/
def lensSliceHomeo (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (x : SmoothSphere (2 * d - 1)) :
    OpenPartialHomeomorph (SmoothSphere (2 * d - 1)) (SmoothLensSpace d m w hw) where
  toFun := lensProj d m w hw
  invFun p :=
    if h : ∃ y ∈ lensSliceDomain d m w hw x, lensProj d m w hw y = p then Classical.choose h else x
  source := lensSliceDomain d m w hw x
  target := lensProj d m w hw '' lensSliceDomain d m w hw x
  map_source' y hy := ⟨y, hy, rfl⟩
  map_target' p hp := by
    have hp' : ∃ y ∈ lensSliceDomain d m w hw x, lensProj d m w hw y = p := hp
    rw [dif_pos hp']; exact (Classical.choose_spec hp').1
  left_inv' y hy := by
    have hp' : ∃ z ∈ lensSliceDomain d m w hw x, lensProj d m w hw z = lensProj d m w hw y :=
      ⟨y, hy, rfl⟩
    rw [dif_pos hp']
    exact lensProj_injOn_slice d m w hw x (Classical.choose_spec hp').1 hy
      (Classical.choose_spec hp').2
  right_inv' p hp := by
    have hp' : ∃ y ∈ lensSliceDomain d m w hw x, lensProj d m w hw y = p := hp
    rw [dif_pos hp']; exact (Classical.choose_spec hp').2
  open_source := isOpen_lensSliceDomain d m w hw x
  open_target := isOpenMap_lensProj d m w hw _ (isOpen_lensSliceDomain d m w hw x)
  continuousOn_toFun := (continuous_lensProj d m w hw).continuousOn
  continuousOn_invFun := by
    intro p hp
    have hopenT : IsOpen (lensProj d m w hw '' lensSliceDomain d m w hw x) :=
      isOpenMap_lensProj d m w hw _ (isOpen_lensSliceDomain d m w hw x)
    rw [continuousWithinAt_iff_continuousAt (hopenT.mem_nhds hp), ContinuousAt, _root_.tendsto_nhds]
    intro V hV hmemV
    have hp' : ∃ y ∈ lensSliceDomain d m w hw x, lensProj d m w hw y = p := hp
    have hspec := Classical.choose_spec hp'
    have hmemV' : Classical.choose hp' ∈ V := by
      change (if h : ∃ y ∈ lensSliceDomain d m w hw x, lensProj d m w hw y = p
        then Classical.choose h else x) ∈ V at hmemV
      rwa [dif_pos hp'] at hmemV
    refine _root_.mem_nhds_iff.mpr ⟨lensProj d m w hw '' (lensSliceDomain d m w hw x ∩ V), ?_,
      isOpenMap_lensProj d m w hw _ ((isOpen_lensSliceDomain d m w hw x).inter hV),
      ⟨Classical.choose hp', ⟨hspec.1, hmemV'⟩, hspec.2⟩⟩
    rintro _ ⟨z, ⟨hzW, hzV⟩, rfl⟩
    have hzp : ∃ y ∈ lensSliceDomain d m w hw x, lensProj d m w hw y = lensProj d m w hw z :=
      ⟨z, hzW, rfl⟩
    change (if h : ∃ y ∈ lensSliceDomain d m w hw x, lensProj d m w hw y = lensProj d m w hw z
      then Classical.choose h else x) ∈ V
    rw [dif_pos hzp]
    have heq := lensProj_injOn_slice d m w hw x
      (Classical.choose_spec hzp).1 hzW (Classical.choose_spec hzp).2
    rwa [heq]

/-- Smooth chart on `SmoothLensSpace d m w hw` induced by `chartAt` on `S^{2d-1}` over a slice. -/
def lensChart (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (x : SmoothSphere (2 * d - 1)) :
    OpenPartialHomeomorph (SmoothLensSpace d m w hw) (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
  (lensSliceHomeo d m w hw x).symm.trans (chartAt (EuclideanSpace ℝ (Fin (2 * d - 1))) x)

theorem lensChart_source (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs)
    (x : SmoothSphere (2 * d - 1)) :
    (lensChart d m w hw x).source = (lensSliceHomeo d m w hw x).target := by
  ext p
  simp only [lensChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    Set.mem_inter_iff, Set.mem_preimage, and_iff_left_iff_imp]
  intro hp
  exact ((lensSliceHomeo d m w hw x).map_target hp).2

/-- Charted space structure on `SmoothLensSpace d m w hw`. -/
instance instChartedSpaceSmoothLensSpace (d m : ℕ) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    ChartedSpace (EuclideanSpace ℝ (Fin (2 * d - 1))) (SmoothLensSpace d m w hw) where
  atlas := Set.range (lensChart d m w hw)
  chartAt p := lensChart d m w hw (Quotient.out p)
  mem_chart_source p := by
    rw [lensChart_source]
    exact ⟨Quotient.out p, mem_lensSliceDomain_self d m w hw _, Quotient.out_eq p⟩
  chart_mem_atlas p := ⟨Quotient.out p, rfl⟩

/-- `SmoothLensSpace d m w hw` is a `C^∞` smooth `(2d - 1)`-manifold. -/
instance instIsManifoldSmoothLensSpace (d m : ℕ) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    IsManifold (𝓡 (2 * d - 1)) ∞ (SmoothLensSpace d m w hw) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) = 2 * d - 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  refine isManifold_of_contDiffOn (𝓡 (2 * d - 1)) ∞ (SmoothLensSpace d m w hw) ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, Set.preimage_id_eq, id_eq, Set.range_id, Set.inter_univ]
  intro v hv
  let ex := chartAt (EuclideanSpace ℝ (Fin (2 * d - 1))) x
  let ey := chartAt (EuclideanSpace ℝ (Fin (2 * d - 1))) y
  let sx := lensSliceHomeo d m w hw x
  let sy := lensSliceHomeo d m w hw y
  have hv_tx : v ∈ ex.target := hv.1.1
  set zx : SmoothSphere (2 * d - 1) := ex.symm v
  have hzx_Wx : zx ∈ lensSliceDomain d m w hw x := hv.1.2
  have hpx_src : lensProj d m w hw zx ∈ (lensChart d m w hw y).source := hv.2
  rw [lensChart_source] at hpx_src
  set zy : SmoothSphere (2 * d - 1) := sy.symm (lensProj d m w hw zx)
  have hzy_Wy : zy ∈ lensSliceDomain d m w hw y := sy.map_target hpx_src
  have hproj_eq : lensProj d m w hw zx = lensProj d m w hw zy := (sy.right_inv hpx_src).symm
  obtain ⟨k, hk⟩ := lensProj_eq_iff.mp hproj_eq
  let Wxy : Set (SmoothSphere (2 * d - 1)) :=
    lensSliceDomain d m w hw x ∩ (lensAction d m w k) ⁻¹' lensSliceDomain d m w hw y
  have hWxy_open : IsOpen Wxy :=
    (isOpen_lensSliceDomain d m w hw x).inter
      ((isOpen_lensSliceDomain d m w hw y).preimage (isometry_lensAction d m w k).continuous)
  let V : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := ex.symm ⁻¹' Wxy ∩ ex.target
  have hV_open : IsOpen V := by
    dsimp only [V]; rw [Set.inter_comm]
    exact ex.symm.continuousOn_toFun.isOpen_inter_preimage ex.open_target hWxy_open
  have hv_V : v ∈ V := ⟨⟨hzx_Wx, show lensAction d m w k zx ∈ _ from hk.symm ▸ hzy_Wy⟩, hv_tx⟩
  have hact_smooth : ContMDiffAt (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1)) ∞ (lensAction d m w k) zx :=
    contMDiff_lensAction d m w k zx
  have hdiff : ContDiffAt ℝ ∞ (ey ∘ lensAction d m w k ∘ ex.symm) v := by
    have hchart := (contMDiffAt_iff_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas y)
      hzx_Wx.2 (hk.symm ▸ hzy_Wy.2)).mp hact_smooth
    have hcd := hchart.2
    simp only [Set.range_id, modelWithCornersSelf_coe, contDiffWithinAt_univ] at hcd
    change ContDiffAt ℝ ∞ (ey ∘ lensAction d m w k ∘ ex.symm) (ex zx) at hcd
    rwa [show ex zx = v from ex.right_inv hv_tx] at hcd
  refine (hdiff.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hV_open.mem_nhds hv_V] with u hu
  have hu_Wy : lensAction d m w k (ex.symm u) ∈ lensSliceDomain d m w hw y := hu.1.2
  have hsy_eq : sy.symm (lensProj d m w hw (ex.symm u)) = lensAction d m w k (ex.symm u) := by
    have h1 : lensProj d m w hw (lensAction d m w k (ex.symm u)) =
        lensProj d m w hw (ex.symm u) := lensProj_action d m w hw k _
    rw [← h1]
    exact sy.left_inv hu_Wy
  change ey (sy.symm (sx (ex.symm u))) = ey (lensAction d m w k (ex.symm u))
  exact congrArg ey hsy_eq

/-- On each slice `lensSliceDomain x`, `lensProj` is a `C^∞` `PartialDiffeomorph`. -/
def lensSlicePartialDiffeomorph (d m : ℕ) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) (x : SmoothSphere (2 * d - 1)) :
    PartialDiffeomorph (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1))
      (SmoothSphere (2 * d - 1)) (SmoothLensSpace d m w hw) ∞ where
  toPartialEquiv := (lensSliceHomeo d m w hw x).toPartialEquiv
  open_source := (lensSliceHomeo d m w hw x).open_source
  open_target := (lensSliceHomeo d m w hw x).open_target
  contMDiffOn_toFun := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) = 2 * d - 1 + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    intro z hz
    have hmemL : lensChart d m w hw x ∈
        IsManifold.maximalAtlas (𝓡 (2 * d - 1)) ∞ (SmoothLensSpace d m w hw) :=
      IsManifold.subset_maximalAtlas ⟨x, rfl⟩
    have hz_chart : z ∈ (chartAt (EuclideanSpace ℝ (Fin (2 * d - 1))) x).source := hz.2
    have hfz_chart : lensProj d m w hw z ∈ (lensChart d m w hw x).source := by
      rw [lensChart_source]; exact ⟨z, hz, rfl⟩
    refine ((contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hmemL
      hz_chart hfz_chart).mpr ⟨(continuous_lensProj d m w hw).continuousAt, ?_⟩).contMDiffWithinAt
    simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
    let ex := chartAt (EuclideanSpace ℝ (Fin (2 * d - 1))) x
    change ContDiffAt ℝ ∞ (lensChart d m w hw x ∘ lensProj d m w hw ∘ ex.symm) (ex z)
    let V := ex.symm ⁻¹' lensSliceDomain d m w hw x ∩ ex.target
    have hV_open : IsOpen V := by
      dsimp only [V]; rw [Set.inter_comm]
      exact ex.symm.continuousOn_toFun.isOpen_inter_preimage ex.open_target
        (isOpen_lensSliceDomain d m w hw x)
    have hzW : z ∈ lensSliceDomain d m w hw x := hz
    have hmemV : ex z ∈ V := ⟨by simpa [ex.left_inv hz_chart] using hzW, ex.map_source hz_chart⟩
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hV_open.mem_nhds hmemV] with u hu
    change ex ((lensSliceHomeo d m w hw x).symm ((lensSliceHomeo d m w hw x) (ex.symm u))) = u
    rw [(lensSliceHomeo d m w hw x).left_inv hu.1, ex.right_inv hu.2]
  contMDiffOn_invFun := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) = 2 * d - 1 + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    intro p hp
    have hmemL : lensChart d m w hw x ∈
        IsManifold.maximalAtlas (𝓡 (2 * d - 1)) ∞ (SmoothLensSpace d m w hw) :=
      IsManifold.subset_maximalAtlas ⟨x, rfl⟩
    have hp_chart : p ∈ (lensChart d m w hw x).source := by rwa [lensChart_source]
    have hfp_slice : (lensSliceHomeo d m w hw x).symm p ∈ lensSliceDomain d m w hw x :=
      (lensSliceHomeo d m w hw x).map_target hp
    have hcontAt : ContinuousAt (lensSliceHomeo d m w hw x).symm p :=
      (lensSliceHomeo d m w hw x).symm.continuousOn_toFun.continuousAt
        ((lensSliceHomeo d m w hw x).open_target.mem_nhds hp)
    refine ((contMDiffAt_iff_of_mem_maximalAtlas hmemL (IsManifold.chart_mem_maximalAtlas x)
      hp_chart hfp_slice.2).mpr ⟨hcontAt, ?_⟩).contMDiffWithinAt
    simp only [modelWithCornersSelf_coe, Set.range_id, contDiffWithinAt_univ]
    let ex := chartAt (EuclideanSpace ℝ (Fin (2 * d - 1))) x
    change ContDiffAt ℝ ∞
      (ex ∘ (lensSliceHomeo d m w hw x).symm ∘ (lensChart d m w hw x).symm)
      (lensChart d m w hw x p)
    let V := (lensChart d m w hw x).target
    have hmemV : lensChart d m w hw x p ∈ V := (lensChart d m w hw x).map_source hp_chart
    refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(lensChart d m w hw x).open_target.mem_nhds hmemV] with u hu
    have hu_Wx : ex.symm u ∈ lensSliceDomain d m w hw x := hu.2
    change ex ((lensSliceHomeo d m w hw x).symm
      ((lensSliceHomeo d m w hw x) (ex.symm u))) = u
    rw [(lensSliceHomeo d m w hw x).left_inv hu_Wx, ex.right_inv hu.1]

/-- The covering projection `S^{2d-1} → L(m; w₁, …, w_d)` is a `C^∞` local diffeomorphism. -/
theorem isLocalDiffeomorph_lensProj (d m : ℕ) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    IsLocalDiffeomorph (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1)) ∞ (lensProj d m w hw) :=
  fun x => ⟨lensSlicePartialDiffeomorph d m w hw x, mem_lensSliceDomain_self d m w hw x,
    fun _ _ => rfl⟩

/-- The covering projection `S^{2d-1} → L(m; w₁, …, w_d)` is `C^∞` smooth. -/
theorem contMDiff_lensProj (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    ContMDiff (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1)) ∞ (lensProj d m w hw) :=
  (isLocalDiffeomorph_lensProj d m w hw).contMDiff

/-- Smooth descent along a surjective `C^∞` local diffeomorphism. -/
theorem contMDiff_of_comp_isLocalDiffeomorph {n : ℕ}
    {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
    {π : M → N} (hπ_surj : Surjective π) (hπ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ π)
    {f : N → P} (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ (f ∘ π)) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
  intro y
  obtain ⟨x, rfl⟩ := hπ_surj y
  obtain ⟨φ, hxφ, hφ_eq⟩ := hπ x
  have hmem : π x ∈ φ.target := by rw [hφ_eq hxφ]; exact φ.map_source hxφ
  have hinv : ContMDiffAt (𝓡 n) (𝓡 n) ∞ φ.symm (π x) :=
    φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds hmem)
  have hcomp : ContMDiffAt (𝓡 n) (𝓡 n) ∞ ((f ∘ π) ∘ φ.symm) (π x) :=
    (hf (φ.symm (π x))).comp (π x) hinv
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [φ.open_target.mem_nhds hmem] with z hz
  exact congrArg f ((hφ_eq (φ.map_target hz)).trans (φ.right_inv hz)).symm

/-! ### 3. Main theorem, bordism classes, diffeomorphisms, and specializations -/

/-- Every smooth quotient lens space `L(m; w₁, …, w_d) = S^{2d-1} / ℤ_m` (`1 ≤ d`, `1 ≤ m`,
coprime weights `w`) is a compact Hausdorff `C^∞` boundaryless `(2d - 1)`-manifold whose quotient
projection `S^{2d-1} → L(m; w₁, …, w_d)` is a `C^∞` local diffeomorphism. -/
theorem smoothLensSpace_manifold_and_specializations
    (d m : ℕ) (_hd : 1 ≤ d) (_hm : 1 ≤ m) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    CompactSpace (SmoothLensSpace d m w hw) ∧
    T2Space (SmoothLensSpace d m w hw) ∧
    IsManifold (𝓡 (2 * d - 1)) (∞ : WithTop ℕ∞) (SmoothLensSpace d m w hw) ∧
    BoundarylessManifold (𝓡 (2 * d - 1)) (SmoothLensSpace d m w hw) ∧
    IsLocalDiffeomorph (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1)) (∞ : WithTop ℕ∞)
      (lensProj d m w hw) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    isLocalDiffeomorph_lensProj d m w hw⟩

/-- Every smooth lens space packaged as a closed `HausdorffSingularManifold` over a point. -/
def lensSingularManifold (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 (2 * d - 1)) where
  M := SmoothLensSpace d m w hw
  f := fun _ => PUnit.unit
  hf := continuous_const

/-- Unoriented bordism class `[L(m; w₁, …, w_d)] ∈ 𝔑_{2d-1}(*)`. -/
def lensBordismClass (d m : ℕ) (w : Fin d → ℤ) (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    UnorientedBordismGroup (2 * d - 1) PUnit :=
  UnorientedBordismGroupK.mk (lensSingularManifold d m w hw)

/-- Explicit `C^∞` diffeomorphism `L(1; w) ≃ S^{2d-1}`. -/
def lensSpaceOneDiffeomorph (d : ℕ) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime 1 (w i).natAbs := fun _ => Nat.coprime_one_left _) :
    Diffeomorph (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1))
      (SmoothLensSpace d 1 w hw) (SmoothSphere (2 * d - 1)) ∞ where
  toFun := Quotient.lift id (by
    intro x y ⟨k, hk⟩
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0; simpa [lensAction_zero] using hk)
  invFun := lensProj d 1 w hw
  left_inv p := Quotient.inductionOn p fun _ => rfl
  right_inv _ := rfl
  contMDiff_toFun :=
    contMDiff_of_comp_isLocalDiffeomorph (lensProj_surjective d 1 w hw)
      (isLocalDiffeomorph_lensProj d 1 w hw) contMDiff_id
  contMDiff_invFun := contMDiff_lensProj d 1 w hw

/-- Explicit `C^∞` diffeomorphism `L(2; 1, …, 1) ≃ ℝℙ^{2d-1}`. -/
def lensSpaceTwoDiffeomorphRP {d : ℕ} (hd : 1 ≤ d)
    (hw : ∀ _ : Fin d, Nat.Coprime 2 (1 : ℤ).natAbs := fun _ => by decide) :
    Diffeomorph (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1))
      (SmoothLensSpace d 2 (fun _ => 1) hw) (RealProjManifold (2 * d - 1)) ∞ where
  toFun := Quotient.lift (rpProj (2 * d - 1)) (by
    intro x y ⟨k, hk⟩
    have hk01 : k = 0 ∨ k = 1 := by fin_cases k; exact Or.inl rfl; exact Or.inr rfl
    rcases hk01 with rfl | rfl
    · rw [lensAction_zero] at hk; rw [hk]
    · rw [lensAction_two_one hd] at hk; rw [← hk, rpProj_neg])
  invFun := Quotient.lift (lensProj d 2 (fun _ => 1) hw) (by
    intro x y h
    rcases h with rfl | rfl
    · rfl
    · exact (lensProj_eq_iff.mpr ⟨1, lensAction_two_one hd y⟩).symm)
  left_inv p := Quotient.inductionOn p fun _ => rfl
  right_inv p := Quotient.inductionOn p fun _ => rfl
  contMDiff_toFun :=
    contMDiff_of_comp_isLocalDiffeomorph (lensProj_surjective d 2 _ hw)
      (isLocalDiffeomorph_lensProj d 2 _ hw) (contMDiff_rpProj (2 * d - 1))
  contMDiff_invFun :=
    contMDiff_of_comp_isLocalDiffeomorph (rpProj_surjective (2 * d - 1))
      (isLocalDiffeomorph_rpProj (2 * d - 1)) (contMDiff_lensProj d 2 _ hw)

/-! ### 4. 3D and 5D specializations and concrete non-vacuous witnesses -/

/-- General 3-dimensional smooth lens space `L(m; w₁, w₂) = S³ / ℤ_m`. -/
abbrev lensSpace3D (m : ℕ) (_hm : 1 ≤ m) (w₁ w₂ : ℤ)
    (hw₁ : Nat.Coprime m w₁.natAbs) (hw₂ : Nat.Coprime m w₂.natAbs) : Type :=
  SmoothLensSpace 2 m ![w₁, w₂] (fun i => by fin_cases i <;> assumption)

/-- General 5-dimensional smooth lens space `L₅(m; w₁, w₂, w₃) = S⁵ / ℤ_m`. -/
abbrev lensSpace5D (m : ℕ) (_hm : 1 ≤ m) (w₁ w₂ w₃ : ℤ)
    (hw₁ : Nat.Coprime m w₁.natAbs) (hw₂ : Nat.Coprime m w₂.natAbs)
    (hw₃ : Nat.Coprime m w₃.natAbs) : Type :=
  SmoothLensSpace 3 m ![w₁, w₂, w₃] (fun i => by fin_cases i <;> assumption)

/-- Concrete 3D homogeneous lens space `L(3; 1, 1)`. -/
abbrev lensL3_1_1 : Type :=
  lensSpace3D 3 (by omega) 1 1 (by decide) (by decide)

/-- Concrete 3D inhomogeneous lens space `L(5; 1, 2)`. -/
abbrev lensL5_1_2 : Type :=
  lensSpace3D 5 (by omega) 1 2 (by decide) (by decide)

/-- Concrete 5D inhomogeneous lens space `L₅(4; 1, 1, 3)`. -/
abbrev lens5DL4_1_1_3 : Type :=
  lensSpace5D 4 (by omega) 1 1 3 (by decide) (by decide) (by decide)

/-- For `d ≥ 2`, `SmoothLensSpace d m w hw` is nontrivial (`[e_0] ≠ [e_2]`). -/
theorem smoothLensSpace_nontrivial {d m : ℕ} (hd : 2 ≤ d) (w : Fin d → ℤ)
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) :
    Nontrivial (SmoothLensSpace d m w hw) := by
  have hd1 : 1 ≤ d := by omega
  let e0 : SmoothSphere (2 * d - 1) :=
    ⟨EuclideanSpace.single (evenIdx hd1 ⟨0, by omega⟩) 1, by simp⟩
  let e2 : SmoothSphere (2 * d - 1) :=
    ⟨EuclideanSpace.single (evenIdx hd1 ⟨1, by omega⟩) 1, by simp⟩
  refine ⟨lensProj d m w hw e0, lensProj d m w hw e2, fun h => ?_⟩
  obtain ⟨k, hk⟩ := lensProj_eq_iff.mp h
  have hnorm : ‖complexCoordEquiv hd1 (lensAction d m w k e0).1 ⟨1, by omega⟩‖ =
      ‖complexCoordEquiv hd1 e2.1 ⟨1, by omega⟩‖ := by rw [hk]
  have h0 : complexCoordEquiv hd1 (lensAction d m w k e0).1 ⟨1, by omega⟩ = 0 := by
    rw [show (lensAction d m w k e0).1 = lensActionVec d m w k e0.1 from rfl,
      complexCoordEquiv_lensActionVec hd1]
    have hzero : complexCoordEquiv hd1 e0.1 ⟨1, by omega⟩ = 0 := by
      rw [complexCoordEquiv_apply]
      apply Complex.ext
      · simp only [e0, EuclideanSpace.single, PiLp.single_apply, Complex.zero_re]
        rw [if_neg]
        intro hEq; have := congrArg Fin.val hEq; simp [evenIdx] at this
      · simp only [e0, EuclideanSpace.single, PiLp.single_apply, Complex.zero_im]
        rw [if_neg]
        intro hEq; have := congrArg Fin.val hEq; simp [evenIdx, oddIdx] at this
    simp [hzero]
  have h1 : complexCoordEquiv hd1 e2.1 ⟨1, by omega⟩ = 1 := by
    rw [complexCoordEquiv_apply]
    apply Complex.ext
    · simp [e2]
    · simp only [e2, EuclideanSpace.single, PiLp.single_apply, Complex.one_im]
      rw [if_neg]
      intro hEq; have := congrArg Fin.val hEq; simp [evenIdx, oddIdx] at this
  rw [h0, h1] at hnorm
  simp at hnorm

/-- Non-vacuous witness bundle: `L(3; 1, 1)`, `L(5; 1, 2)`, and `L₅(4; 1, 1, 3)` are nontrivial
compact Hausdorff `C^∞` boundaryless manifolds. -/
theorem concrete_lens_spaces_witness :
    (Nontrivial lensL3_1_1 ∧ IsManifold (𝓡 (2 * 2 - 1)) ∞ lensL3_1_1 ∧ T2Space lensL3_1_1) ∧
    (Nontrivial lensL5_1_2 ∧ IsManifold (𝓡 (2 * 2 - 1)) ∞ lensL5_1_2 ∧ T2Space lensL5_1_2) ∧
    (Nontrivial lens5DL4_1_1_3 ∧ IsManifold (𝓡 (2 * 3 - 1)) ∞ lens5DL4_1_1_3 ∧
      T2Space lens5DL4_1_1_3) :=
  ⟨⟨smoothLensSpace_nontrivial (by omega) _ _, inferInstance, inferInstance⟩,
   ⟨smoothLensSpace_nontrivial (by omega) _ _, inferInstance, inferInstance⟩,
   ⟨smoothLensSpace_nontrivial (by omega) _ _, inferInstance, inferInstance⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.Generators
