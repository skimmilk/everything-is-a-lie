/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth Boundary Collars

This file defines 1D half-space coordinate helpers and smooth boundary collars
`BoundaryCollar I k M W` for manifolds with boundary modelled on `I.prod (𝓡∂ 1)`.
Using `TopologicalSpace.Opens` for the collar domain `M × [0, 1)` and collar target
`targetOpen ⊆ W` handles empty boundary components uniformly alongside nonempty ones.

## Main definitions

- `mkHalf`, `mkHalfClamped`: constructors for `EuclideanHalfSpace 1`.
- `collarDomain`, `collarOpen`: the standard open collar `M × [0, 1) ⊆ M × EuclideanHalfSpace 1`.
- `seamDomain`: the open seam strip `N × (0, 2) ⊆ N × EuclideanHalfSpace 1`.
- `BoundaryCollar`: a `C^k` diffeomorphism `collarOpen M ≃ₘ^k targetOpen` for an open
  neighborhood `targetOpen` in `W`.
- `BoundaryCollar.empty`, `BoundaryCollar.postCompOpen`, `BoundaryCollar.preComp`,
  `BoundaryCollar.sumDisjoint`, `BoundaryCollar.sum`: functorial operations on collars.

## Main results

- `BoundaryCollar.target_inter_boundary`: for `k ≠ 0` and boundaryless `I`,
  `c.target ∩ ∂W = Set.range c.bdy`.
- `BoundaryCollar.contMDiffOn_extend` and `BoundaryCollar.contMDiffOn_symm_extend`:
  chart-level smoothness on `collarDomain M` and `c.target`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1D Half-Space Coordinate Helpers -/

/-- Construct a point of `EuclideanHalfSpace 1` from a nonnegative real number. -/
def mkHalf (r : ℝ) (hr : 0 ≤ r) : EuclideanHalfSpace 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ r), hr⟩

/-- Construct a point of `EuclideanHalfSpace 1` by clamping a real number at `0`. -/
def mkHalfClamped (r : ℝ) : EuclideanHalfSpace 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ max r 0), le_max_right r 0⟩

@[simp] lemma mkHalf_val_zero (r : ℝ) (hr : 0 ≤ r) : (mkHalf r hr).1 0 = r := rfl
@[simp] lemma mkHalfClamped_val_zero (r : ℝ) : (mkHalfClamped r).1 0 = max r 0 := rfl
@[simp] lemma halfZero_val_zero : ((0 : EuclideanHalfSpace 1).1 0) = 0 := rfl

lemma mkHalfClamped_eq_mkHalf {r : ℝ} (hr : 0 ≤ r) : mkHalfClamped r = mkHalf r hr := by
  ext i; rw [Subsingleton.elim i 0]; simp [mkHalfClamped, mkHalf, hr]

lemma mkHalfClamped_of_nonneg (t : EuclideanHalfSpace 1) : mkHalfClamped (t.1 0) = t := by
  ext i; rw [Subsingleton.elim i 0]; simp [mkHalfClamped, t.2]

@[simp] lemma mkHalf_zero : mkHalf 0 le_rfl = (0 : EuclideanHalfSpace 1) := by
  ext i; rw [Subsingleton.elim i 0]; rfl

lemma continuous_halfCoord : Continuous (fun t : EuclideanHalfSpace 1 ↦ t.1 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val

lemma continuous_mkHalfClamped : Continuous mkHalfClamped :=
  Continuous.subtype_mk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id.max continuous_const)) _

/-- The standard open collar domain `M × [0, 1)` inside `M × EuclideanHalfSpace 1`. -/
def collarDomain (M : Type*) : Set (M × EuclideanHalfSpace 1) := {p | p.2.1 0 < 1}

lemma isOpen_collarDomain (M : Type*) [TopologicalSpace M] : IsOpen (collarDomain M) :=
  isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const

/-- `M × [0, 1)` bundled as an open subset of `M × EuclideanHalfSpace 1`. -/
def collarOpen (M : Type*) [TopologicalSpace M] : Opens (M × EuclideanHalfSpace 1) :=
  ⟨collarDomain M, isOpen_collarDomain M⟩

lemma mem_collarDomain_zero {M : Type*} (x : M) :
    (x, (0 : EuclideanHalfSpace 1)) ∈ collarDomain M := by
  change (0 : ℝ) < 1; norm_num

/-- The open seam strip `N × (0, 2)` inside `N × EuclideanHalfSpace 1`. -/
def seamDomain (N : Type*) : Set (N × EuclideanHalfSpace 1) := {p | 0 < p.2.1 0 ∧ p.2.1 0 < 2}

lemma isOpen_seamDomain (N : Type*) [TopologicalSpace N] : IsOpen (seamDomain N) :=
  (isOpen_lt continuous_const (continuous_halfCoord.comp continuous_snd)).inter
    (isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const)

section BoundaryHalfSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

lemma isInteriorPoint_halfSpace_iff (t : EuclideanHalfSpace 1) :
    (𝓡∂ 1).IsInteriorPoint t ↔ 0 < t.1 0 := by
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]; rfl

lemma isBoundaryPoint_halfSpace_iff (t : EuclideanHalfSpace 1) :
    (𝓡∂ 1).IsBoundaryPoint t ↔ t = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, isInteriorPoint_halfSpace_iff, not_lt]
  exact ⟨fun h ↦ by ext i; rw [Subsingleton.elim i 0]; exact le_antisymm h t.2, fun h ↦ h ▸ le_rfl⟩

lemma isBoundaryPoint_prod_halfSpace_iff (p : M × EuclideanHalfSpace 1) :
    (I.prod (𝓡∂ 1)).IsBoundaryPoint p ↔ p.2 = 0 := by
  change p ∈ (I.prod (𝓡∂ 1)).boundary (M × EuclideanHalfSpace 1) ↔ p.2 = 0
  rw [I.boundary_of_boundaryless_left]
  exact ⟨fun h ↦ (isBoundaryPoint_halfSpace_iff p.2).mp h.2,
    fun h ↦ ⟨mem_univ _, (isBoundaryPoint_halfSpace_iff p.2).mpr h⟩⟩

end BoundaryHalfSpace

/-! ### Smooth Boundary Collars -/

/-- A `C^k` boundary collar embedding `M × [0, 1) → W` into a manifold with boundary `W`
modelled on `I.prod (𝓡∂ 1)`. -/
structure BoundaryCollar {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (k : WithTop ℕ∞)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (W : Type*) [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W] where
  /-- The open collar neighborhood in `W`. -/
  targetOpen : Opens W
  /-- The `C^k` diffeomorphism from `M × [0, 1)` onto `targetOpen`. -/
  toDiffeomorph :
    Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (collarOpen M) targetOpen k

namespace BoundaryCollar

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {k : WithTop ℕ∞}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W]

/-- The underlying open collar set in `W`. -/
abbrev target (c : BoundaryCollar I k M W) : Set W := c.targetOpen

lemma isOpen_target (c : BoundaryCollar I k M W) : IsOpen c.target := c.targetOpen.isOpen

/-- Forward map `collarOpen M → W`. -/
def val (c : BoundaryCollar I k M W) (p : collarOpen M) : W := (c.toDiffeomorph p).1

/-- Inverse map `targetOpen → M × EuclideanHalfSpace 1`. -/
def symmVal (c : BoundaryCollar I k M W) (w : c.targetOpen) : M × EuclideanHalfSpace 1 :=
  (c.toDiffeomorph.symm w).1

lemma val_mem_target (c : BoundaryCollar I k M W) (p : collarOpen M) : c.val p ∈ c.target :=
  (c.toDiffeomorph p).2

lemma symmVal_mem_collar (c : BoundaryCollar I k M W) (w : c.targetOpen) :
    (c.symmVal w).2.1 0 < 1 :=
  (c.toDiffeomorph.symm w).2

lemma symmVal_val (c : BoundaryCollar I k M W) (p : collarOpen M) :
    c.symmVal ⟨c.val p, c.val_mem_target p⟩ = p.1 := by
  simp [symmVal, val]

lemma val_symmVal (c : BoundaryCollar I k M W) (w : c.targetOpen) :
    c.val ⟨c.symmVal w, c.symmVal_mem_collar w⟩ = w.1 := by
  simp [symmVal, val]

/-- The boundary inclusion `M → W` at collar coordinate `t = 0`. -/
def bdy (c : BoundaryCollar I k M W) (x : M) : W := c.val ⟨(x, 0), mem_collarDomain_zero x⟩

lemma bdy_mem_target (c : BoundaryCollar I k M W) (x : M) : c.bdy x ∈ c.target :=
  c.val_mem_target _

lemma symmVal_bdy (c : BoundaryCollar I k M W) (x : M) :
    c.symmVal ⟨c.bdy x, c.bdy_mem_target x⟩ = (x, 0) :=
  c.symmVal_val _

lemma bdy_injective (c : BoundaryCollar I k M W) : Injective c.bdy := fun x y h ↦ by
  have h' : (⟨c.bdy x, c.bdy_mem_target x⟩ : c.targetOpen) = ⟨c.bdy y, c.bdy_mem_target y⟩ :=
    Subtype.ext h
  have := congrArg (fun w ↦ (c.symmVal w).1) h'
  simpa [c.symmVal_bdy] using this

lemma continuous_bdy (c : BoundaryCollar I k M W) : Continuous c.bdy :=
  (continuous_subtype_val.comp c.toDiffeomorph.continuous).comp
    ((continuous_id.prodMk continuous_const).subtype_mk fun x ↦ mem_collarDomain_zero x)

lemma bdy_mem_boundary [I.Boundaryless] (hk : k ≠ 0) (c : BoundaryCollar I k M W) (x : M) :
    c.bdy x ∈ (I.prod (𝓡∂ 1)).boundary W := by
  have hb : (⟨(x, 0), mem_collarDomain_zero x⟩ : collarOpen M) ∈
      (I.prod (𝓡∂ 1)).boundary (collarOpen M) := by
    rw [ModelWithCorners.boundary_open]
    exact (isBoundaryPoint_prod_halfSpace_iff (I := I) (x, 0)).mpr rfl
  have himg : c.toDiffeomorph ⟨(x, 0), mem_collarDomain_zero x⟩ ∈
      (I.prod (𝓡∂ 1)).boundary c.targetOpen := by
    rw [← c.toDiffeomorph.image_boundary hk]
    exact mem_image_of_mem _ hb
  rwa [ModelWithCorners.boundary_open] at himg

lemma target_inter_boundary [I.Boundaryless] (hk : k ≠ 0) (c : BoundaryCollar I k M W) :
    c.target ∩ (I.prod (𝓡∂ 1)).boundary W = Set.range c.bdy := by
  ext w; constructor
  · rintro ⟨hw, hb⟩
    have hb' : (⟨w, hw⟩ : c.targetOpen) ∈ (I.prod (𝓡∂ 1)).boundary c.targetOpen := by
      rwa [ModelWithCorners.boundary_open]
    have hpre : c.toDiffeomorph.symm ⟨w, hw⟩ ∈ (I.prod (𝓡∂ 1)).boundary (collarOpen M) := by
      rw [← c.toDiffeomorph.symm.image_boundary hk]; exact mem_image_of_mem _ hb'
    rw [ModelWithCorners.boundary_open] at hpre
    have hzero : (c.symmVal ⟨w, hw⟩).2 = 0 :=
      (isBoundaryPoint_prod_halfSpace_iff (I := I) _).mp hpre
    refine ⟨(c.symmVal ⟨w, hw⟩).1, ?_⟩
    have hEq : (⟨((c.symmVal ⟨w, hw⟩).1, 0), mem_collarDomain_zero _⟩ : collarOpen M) =
        c.toDiffeomorph.symm ⟨w, hw⟩ := by
      ext1; exact Prod.ext rfl hzero.symm
    change (c.toDiffeomorph _).1 = w
    rw [hEq, Diffeomorph.apply_symm_apply]
  · rintro ⟨x, rfl⟩; exact ⟨c.bdy_mem_target x, c.bdy_mem_boundary hk x⟩

lemma contMDiffOn_extend (c : BoundaryCollar I k M W) {f : M × EuclideanHalfSpace 1 → W}
    (hf : ∀ p : collarOpen M, f p.1 = c.val p) :
    ContMDiffOn (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k f (collarDomain M) := by
  intro p hp
  have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
      (Subtype.val ∘ c.toDiffeomorph) (⟨p, hp⟩ : collarOpen M) :=
    contMDiff_subtype_val.contMDiffAt.comp _ c.toDiffeomorph.contMDiffAt
  have h2 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
      (f ∘ (Subtype.val : collarOpen M → M × EuclideanHalfSpace 1)) ⟨p, hp⟩ :=
    h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ hf q)
  exact ((contMDiffAt_subtype_iff (U := collarOpen M) (f := f) (x := ⟨p, hp⟩)).mp h2).contMDiffWithinAt

lemma contMDiffOn_symm_extend (c : BoundaryCollar I k M W) {g : W → M × EuclideanHalfSpace 1}
    (hg : ∀ w : c.targetOpen, g w.1 = c.symmVal w) :
    ContMDiffOn (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k g c.target := by
  intro w hw
  have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
      (Subtype.val ∘ c.toDiffeomorph.symm) (⟨w, hw⟩ : c.targetOpen) :=
    contMDiff_subtype_val.contMDiffAt.comp _ c.toDiffeomorph.symm.contMDiffAt
  have h2 : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
      (g ∘ (Subtype.val : c.targetOpen → W)) ⟨w, hw⟩ :=
    h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ hg q)
  exact ((contMDiffAt_subtype_iff (U := c.targetOpen) (f := g) (x := ⟨w, hw⟩)).mp h2).contMDiffWithinAt

/-- Total extension of `c.val` to `M × EuclideanHalfSpace 1` using a default point `w₀ : W`. -/
def extendVal (c : BoundaryCollar I k M W) (w₀ : W) (p : M × EuclideanHalfSpace 1) : W :=
  if hp : p.2.1 0 < 1 then c.val ⟨p, hp⟩ else w₀

lemma extendVal_of_lt (c : BoundaryCollar I k M W) (w₀ : W) {p : M × EuclideanHalfSpace 1}
    (hp : p.2.1 0 < 1) : c.extendVal w₀ p = c.val ⟨p, hp⟩ := dif_pos hp

lemma contMDiffOn_extendVal (c : BoundaryCollar I k M W) (w₀ : W) :
    ContMDiffOn (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k (c.extendVal w₀) (collarDomain M) :=
  c.contMDiffOn_extend fun p ↦ c.extendVal_of_lt w₀ p.2

/-- Total extension of `c.symmVal` to `W` using a default point `p₀`. -/
def extendSymmVal (c : BoundaryCollar I k M W) (p₀ : M × EuclideanHalfSpace 1) (w : W) :
    M × EuclideanHalfSpace 1 :=
  open Classical in if hw : w ∈ c.target then c.symmVal ⟨w, hw⟩ else p₀

lemma extendSymmVal_of_mem (c : BoundaryCollar I k M W) (p₀ : M × EuclideanHalfSpace 1) {w : W}
    (hw : w ∈ c.target) : c.extendSymmVal p₀ w = c.symmVal ⟨w, hw⟩ := by
  unfold extendSymmVal; exact dif_pos hw

lemma contMDiffOn_extendSymmVal (c : BoundaryCollar I k M W) (p₀ : M × EuclideanHalfSpace 1) :
    ContMDiffOn (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k (c.extendSymmVal p₀) c.target :=
  c.contMDiffOn_symm_extend fun w ↦ c.extendSymmVal_of_mem p₀ w.2

/-- The empty collar for an empty boundary manifold `M` into any manifold with boundary `W`. -/
def empty [IsEmpty M] : BoundaryCollar I k M W where
  targetOpen := ⊥
  toDiffeomorph :=
    { toEquiv :=
        { toFun := fun p ↦ (IsEmpty.false p.1.1).elim
          invFun := fun w ↦ w.2.elim
          left_inv := fun p ↦ (IsEmpty.false p.1.1).elim
          right_inv := fun w ↦ w.2.elim }
      contMDiff_toFun := fun p ↦ (IsEmpty.false p.1.1).elim
      contMDiff_invFun := fun w ↦ w.2.elim }

/-- A map into an open subset `U : Opens M'` is `C^k` iff its composition with `Subtype.val` is `C^k`. -/
lemma contMDiff_opens_iff {E E' H H' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {k : WithTop ℕ∞} {U : Opens M'} {f : M → U} :
    ContMDiff I I' k f ↔ ContMDiff I I' k (Subtype.val ∘ f) :=
  forall_congr' fun _ ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).symm

/-- Pre-compose a collar with a `C^k` diffeomorphism `φ : M' ≃ₘ^k M` on the boundary manifold. -/
def preComp {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    (c : BoundaryCollar I k M W) (φ : Diffeomorph I I M' M k) : BoundaryCollar I k M' W where
  targetOpen := c.targetOpen
  toDiffeomorph :=
    let ψ : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (collarOpen M') (collarOpen M) k :=
      { toEquiv :=
          { toFun := fun p ↦ ⟨(φ p.1.1, p.1.2), p.2⟩
            invFun := fun q ↦ ⟨(φ.symm q.1.1, q.1.2), q.2⟩
            left_inv := fun p ↦ by ext1; simp
            right_inv := fun q ↦ by ext1; simp }
        contMDiff_toFun := by
          rw [contMDiff_opens_iff]
          exact ((φ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val
        contMDiff_invFun := by
          rw [contMDiff_opens_iff]
          exact ((φ.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).comp contMDiff_subtype_val }
    ψ.trans c.toDiffeomorph

@[simp]
lemma preComp_bdy {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    (c : BoundaryCollar I k M W) (φ : Diffeomorph I I M' M k) (x : M') :
    (c.preComp φ).bdy x = c.bdy (φ x) := rfl

@[simp]
lemma preComp_target {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
    (c : BoundaryCollar I k M W) (φ : Diffeomorph I I M' M k) :
    (c.preComp φ).target = c.target := rfl

/-- Post-compose a collar with a `C^k` diffeomorphism between open subsets `U ≃ₘ^k V`. -/
def postCompOpen {W' : Type*} [TopologicalSpace W']
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W']
    (c : BoundaryCollar I k M W) {U : Opens W} {V : Opens W'}
    (Φ : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) U V k)
    (hsub : c.targetOpen ≤ U) : BoundaryCollar I k M W' :=
  let target' : Opens W' :=
    ⟨Subtype.val '' (Φ '' {u : U | u.1 ∈ c.targetOpen}),
      V.isOpen.isOpenMap_subtype_val _
        (Φ.toHomeomorph.isOpenMap _ (c.isOpen_target.preimage continuous_subtype_val))⟩
  have hleV : target' ≤ V := fun _ ⟨v, _, hEq⟩ ↦ hEq ▸ v.2
  have hmemC : ∀ w' : target', (Φ.symm ⟨w'.1, hleV w'.2⟩).1 ∈ c.targetOpen := fun w' ↦ by
    rcases w'.2 with ⟨v, ⟨u, hu, rfl⟩, hEq⟩
    have hv : (⟨w'.1, hleV w'.2⟩ : V) = Φ u := Subtype.ext hEq.symm
    simpa [hv] using hu
  { targetOpen := target'
    toDiffeomorph :=
      { toEquiv :=
          { toFun := fun p ↦
              ⟨(Φ ⟨c.val p, hsub (c.val_mem_target p)⟩).1,
                ⟨Φ ⟨c.val p, hsub (c.val_mem_target p)⟩,
                  ⟨⟨c.val p, hsub (c.val_mem_target p)⟩, c.val_mem_target p, rfl⟩, rfl⟩⟩
            invFun := fun w' ↦ c.toDiffeomorph.symm ⟨(Φ.symm ⟨w'.1, hleV w'.2⟩).1, hmemC w'⟩
            left_inv := fun p ↦ by
              apply c.toDiffeomorph.injective
              ext1
              dsimp only
              rw [Diffeomorph.coe_toEquiv, c.toDiffeomorph.apply_symm_apply]
              change (Φ.symm (Φ ⟨c.val p, hsub (c.val_mem_target p)⟩)).1 = c.val p
              rw [Φ.symm_apply_apply]
            right_inv := fun w' ↦ by
              ext1
              dsimp only
              have h1 : (⟨c.val (c.toDiffeomorph.symm ⟨(Φ.symm ⟨w'.1, hleV w'.2⟩).1, hmemC w'⟩),
                  hsub (c.val_mem_target _)⟩ : U) = Φ.symm ⟨w'.1, hleV w'.2⟩ := by
                ext1
                exact c.val_symmVal ⟨(Φ.symm ⟨w'.1, hleV w'.2⟩).1, hmemC w'⟩
              rw [h1]
              exact congrArg Subtype.val (Φ.apply_symm_apply ⟨w'.1, hleV w'.2⟩) }
        contMDiff_toFun := by
          rw [contMDiff_opens_iff]
          exact (contMDiff_subtype_val (U := V)).comp
            (Φ.contMDiff.comp ((contMDiff_inclusion hsub).comp c.toDiffeomorph.contMDiff))
        contMDiff_invFun := by
          have hstep : ContMDiff (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
              (fun w' : target' ↦ (⟨(Φ.symm ⟨w'.1, hleV w'.2⟩).1, hmemC w'⟩ : c.targetOpen)) := by
            rw [contMDiff_opens_iff]
            exact (contMDiff_subtype_val (U := U)).comp
              (Φ.symm.contMDiff.comp (contMDiff_inclusion hleV))
          exact c.toDiffeomorph.symm.contMDiff.comp hstep } }

@[simp]
lemma postCompOpen_bdy {W' : Type*} [TopologicalSpace W']
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W']
    (c : BoundaryCollar I k M W) {U : Opens W} {V : Opens W'}
    (Φ : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) U V k)
    (hsub : c.targetOpen ≤ U) (x : M) :
    (c.postCompOpen Φ hsub).bdy x = (Φ ⟨c.bdy x, hsub (c.bdy_mem_target x)⟩).1 := rfl

lemma postCompOpen_target_subset {W' : Type*} [TopologicalSpace W']
    [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W']
    (c : BoundaryCollar I k M W) {U : Opens W} {V : Opens W'}
    (Φ : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) U V k)
    (hsub : c.targetOpen ≤ U) :
    (c.postCompOpen Φ hsub).target ⊆ V := fun _ ⟨v, _, hEq⟩ ↦ hEq ▸ v.2

/-- Combine two collars with disjoint targets in the same manifold `W` into a collar of `M₁ ⊕ M₂`. -/
def sumDisjoint {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂]
    (c₁ : BoundaryCollar I k M₁ W) (c₂ : BoundaryCollar I k M₂ W)
    (hdisj : Disjoint c₁.target c₂.target) : BoundaryCollar I k (M₁ ⊕ M₂) W :=
  let target' : Opens W := c₁.targetOpen ⊔ c₂.targetOpen
  { targetOpen := target'
    toDiffeomorph :=
      { toEquiv :=
          { toFun := fun p ↦ match p.1.1 with
              | .inl x => ⟨c₁.val ⟨(x, p.1.2), p.2⟩, Or.inl (c₁.val_mem_target _)⟩
              | .inr y => ⟨c₂.val ⟨(y, p.1.2), p.2⟩, Or.inr (c₂.val_mem_target _)⟩
            invFun := fun w ↦ open Classical in
              if hw₁ : w.1 ∈ c₁.target then
                let q := c₁.symmVal ⟨w.1, hw₁⟩; ⟨(.inl q.1, q.2), c₁.symmVal_mem_collar ⟨w.1, hw₁⟩⟩
              else
                have hw₂ : w.1 ∈ c₂.target := w.2.resolve_left hw₁
                let q := c₂.symmVal ⟨w.1, hw₂⟩; ⟨(.inr q.1, q.2), c₂.symmVal_mem_collar ⟨w.1, hw₂⟩⟩
            left_inv := fun p ↦ by
              rcases p with ⟨⟨x | y, t⟩, ht⟩
              · dsimp only; rw [dif_pos (c₁.val_mem_target _)]; ext1; simp [c₁.symmVal_val]
              · dsimp only
                have hnot : c₂.val ⟨(y, t), ht⟩ ∉ c₁.target :=
                  fun h1 ↦ Set.disjoint_left.mp hdisj h1 (c₂.val_mem_target _)
                rw [dif_neg hnot]; ext1; simp [c₂.symmVal_val]
            right_inv := fun ⟨w, hw⟩ ↦ by
              dsimp only; split_ifs with hw₁
              · ext1; simp [c₁.val_symmVal]
              · ext1; simp [c₂.val_symmVal] }
        contMDiff_toFun := by
          rw [contMDiff_opens_iff]
          rintro ⟨⟨x | y, t⟩, ht⟩
          · have hopen : IsOpen {p : collarOpen (M₁ ⊕ M₂) | p.1.1 ∈ Set.range (@Sum.inl M₁ M₂)} :=
              (isOpen_range_inl.preimage continuous_fst).preimage continuous_subtype_val
            have hAt : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
                (fun p : (M₁ ⊕ M₂) × EuclideanHalfSpace 1 ↦ (Sum.elim id (fun _ ↦ x) p.1, p.2)) (.inl x, t) :=
              (((contMDiff_id.sumElim contMDiff_const).comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
            have hf : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
                (fun p : collarOpen (M₁ ⊕ M₂) ↦ c₁.extendVal (c₁.bdy x) (Sum.elim id (fun _ ↦ x) p.1.1, p.1.2))
                ⟨(.inl x, t), ht⟩ :=
              ((c₁.contMDiffOn_extendVal (c₁.bdy x) (x, t) ht).contMDiffAt
                ((isOpen_collarDomain M₁).mem_nhds ht)).comp (⟨(.inl x, t), ht⟩ : collarOpen (M₁ ⊕ M₂))
                ((contMDiffAt_subtype_iff (U := collarOpen (M₁ ⊕ M₂)) (x := ⟨(.inl x, t), ht⟩)).mpr hAt)
            refine hf.congr_of_eventuallyEq ?_
            filter_upwards [hopen.mem_nhds ⟨x, rfl⟩] with p hp
            rcases p with ⟨⟨a | b, s⟩, hs⟩
            · exact (c₁.extendVal_of_lt _ (p := (a, s)) hs).symm
            · rcases hp with ⟨_, h⟩; exact False.elim (Sum.inl_ne_inr h)
          · have hopen : IsOpen {p : collarOpen (M₁ ⊕ M₂) | p.1.1 ∈ Set.range (@Sum.inr M₁ M₂)} :=
              (isOpen_range_inr.preimage continuous_fst).preimage continuous_subtype_val
            have hAt : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
                (fun p : (M₁ ⊕ M₂) × EuclideanHalfSpace 1 ↦ (Sum.elim (fun _ ↦ y) id p.1, p.2)) (.inr y, t) :=
              (((contMDiff_const.sumElim contMDiff_id).comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
            have hf : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
                (fun p : collarOpen (M₁ ⊕ M₂) ↦ c₂.extendVal (c₂.bdy y) (Sum.elim (fun _ ↦ y) id p.1.1, p.1.2))
                ⟨(.inr y, t), ht⟩ :=
              ((c₂.contMDiffOn_extendVal (c₂.bdy y) (y, t) ht).contMDiffAt
                ((isOpen_collarDomain M₂).mem_nhds ht)).comp (⟨(.inr y, t), ht⟩ : collarOpen (M₁ ⊕ M₂))
                ((contMDiffAt_subtype_iff (U := collarOpen (M₁ ⊕ M₂)) (x := ⟨(.inr y, t), ht⟩)).mpr hAt)
            refine hf.congr_of_eventuallyEq ?_
            filter_upwards [hopen.mem_nhds ⟨y, rfl⟩] with p hp
            rcases p with ⟨⟨a | b, s⟩, hs⟩
            · rcases hp with ⟨_, h⟩; exact False.elim (Sum.inr_ne_inl h)
            · exact (c₂.extendVal_of_lt _ (p := (b, s)) hs).symm
        contMDiff_invFun := by
          rw [contMDiff_opens_iff]
          rintro ⟨w, hw₁ | hw₂⟩
          · have hopen : IsOpen {z : target' | z.1 ∈ c₁.target} := c₁.isOpen_target.preimage continuous_subtype_val
            let f : W → (M₁ ⊕ M₂) × EuclideanHalfSpace 1 := fun x ↦
              let q := c₁.extendSymmVal (c₁.symmVal ⟨w, hw₁⟩) x; (.inl q.1, q.2)
            have hf : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k f w :=
              ((ContMDiff.inl.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt.comp _
                ((c₁.contMDiffOn_extendSymmVal _ w hw₁).contMDiffAt (c₁.isOpen_target.mem_nhds hw₁))
            refine ((contMDiffAt_subtype_iff (U := target') (f := f) (x := ⟨w, Or.inl hw₁⟩)).mpr hf).congr_of_eventuallyEq ?_
            filter_upwards [hopen.mem_nhds hw₁] with z hz
            dsimp only [Function.comp_apply, Equiv.coe_fn_symm_mk, f]
            rw [dif_pos hz, c₁.extendSymmVal_of_mem _ hz]
          · have hopen : IsOpen {z : target' | z.1 ∈ c₂.target} := c₂.isOpen_target.preimage continuous_subtype_val
            let f : W → (M₁ ⊕ M₂) × EuclideanHalfSpace 1 := fun x ↦
              let q := c₂.extendSymmVal (c₂.symmVal ⟨w, hw₂⟩) x; (.inr q.1, q.2)
            have hf : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k f w :=
              ((ContMDiff.inr.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt.comp _
                ((c₂.contMDiffOn_extendSymmVal _ w hw₂).contMDiffAt (c₂.isOpen_target.mem_nhds hw₂))
            refine ((contMDiffAt_subtype_iff (U := target') (f := f) (x := ⟨w, Or.inr hw₂⟩)).mpr hf).congr_of_eventuallyEq ?_
            filter_upwards [hopen.mem_nhds hw₂] with z hz
            have hnot : z.1 ∉ c₁.target := fun h1 ↦ Set.disjoint_left.mp hdisj h1 hz
            dsimp only [Function.comp_apply, Equiv.coe_fn_symm_mk, f]
            rw [dif_neg hnot, c₂.extendSymmVal_of_mem _ hz] } }

@[simp] lemma sumDisjoint_bdy_inl {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂]
    (c₁ : BoundaryCollar I k M₁ W) (c₂ : BoundaryCollar I k M₂ W)
    (hdisj : Disjoint c₁.target c₂.target) (x : M₁) :
    (c₁.sumDisjoint c₂ hdisj).bdy (.inl x) = c₁.bdy x := rfl

@[simp] lemma sumDisjoint_bdy_inr {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂]
    (c₁ : BoundaryCollar I k M₁ W) (c₂ : BoundaryCollar I k M₂ W)
    (hdisj : Disjoint c₁.target c₂.target) (y : M₂) :
    (c₁.sumDisjoint c₂ hdisj).bdy (.inr y) = c₂.bdy y := rfl

lemma sumDisjoint_target {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂]
    (c₁ : BoundaryCollar I k M₁ W) (c₂ : BoundaryCollar I k M₂ W)
    (hdisj : Disjoint c₁.target c₂.target) :
    (c₁.sumDisjoint c₂ hdisj).target = c₁.target ∪ c₂.target := rfl

/-- Disjoint union of collars `c₁` into `W₁` and `c₂` into `W₂`, yielding a collar into `W₁ ⊕ W₂`. -/
def sum {M₁ M₂ W₁ W₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂]
    [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
    (c₁ : BoundaryCollar I k M₁ W₁) (c₂ : BoundaryCollar I k M₂ W₂) :
    BoundaryCollar I k (M₁ ⊕ M₂) (W₁ ⊕ W₂) :=
  let U₁ : Opens (W₁ ⊕ W₂) := ⟨Set.range Sum.inl, isOpen_range_inl⟩
  let U₂ : Opens (W₁ ⊕ W₂) := ⟨Set.range Sum.inr, isOpen_range_inr⟩
  let inlD : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (⊤ : Opens W₁) U₁ k :=
    { toEquiv :=
        { toFun := fun w ↦ ⟨.inl w.1, ⟨w.1, rfl⟩⟩
          invFun := fun z ↦ ⟨z.2.choose, trivial⟩
          left_inv := fun w ↦ Subtype.ext (Sum.inl_injective (⟨w.1, rfl⟩ : Sum.inl w.1 ∈ Set.range Sum.inl).choose_spec)
          right_inv := fun z ↦ Subtype.ext z.2.choose_spec }
      contMDiff_toFun := by rw [contMDiff_opens_iff]; exact ContMDiff.inl.comp contMDiff_subtype_val
      contMDiff_invFun := by
        rw [contMDiff_opens_iff]
        rintro ⟨_, ⟨w, rfl⟩⟩
        have hAt : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
            (Sum.elim id (fun _ : W₂ ↦ w)) (.inl w) :=
          (contMDiff_id.sumElim contMDiff_const).contMDiffAt
        refine ((contMDiffAt_subtype_iff (U := U₁) (x := ⟨.inl w, ⟨w, rfl⟩⟩)).mpr hAt).congr_of_eventuallyEq ?_
        refine Filter.Eventually.of_forall fun ⟨z, ⟨a, ha⟩⟩ ↦ ?_
        have hch : (⟨a, ha⟩ : z ∈ Set.range Sum.inl).choose = a :=
          Sum.inl_injective ((⟨a, ha⟩ : z ∈ Set.range Sum.inl).choose_spec.trans ha.symm)
        subst ha; exact hch }
  let inrD : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (⊤ : Opens W₂) U₂ k :=
    { toEquiv :=
        { toFun := fun w ↦ ⟨.inr w.1, ⟨w.1, rfl⟩⟩
          invFun := fun z ↦ ⟨z.2.choose, trivial⟩
          left_inv := fun w ↦ Subtype.ext (Sum.inr_injective (⟨w.1, rfl⟩ : Sum.inr w.1 ∈ Set.range Sum.inr).choose_spec)
          right_inv := fun z ↦ Subtype.ext z.2.choose_spec }
      contMDiff_toFun := by rw [contMDiff_opens_iff]; exact ContMDiff.inr.comp contMDiff_subtype_val
      contMDiff_invFun := by
        rw [contMDiff_opens_iff]
        rintro ⟨_, ⟨w, rfl⟩⟩
        have hAt : ContMDiffAt (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) k
            (Sum.elim (fun _ : W₁ ↦ w) id) (.inr w) :=
          (contMDiff_const.sumElim contMDiff_id).contMDiffAt
        refine ((contMDiffAt_subtype_iff (U := U₂) (x := ⟨.inr w, ⟨w, rfl⟩⟩)).mpr hAt).congr_of_eventuallyEq ?_
        refine Filter.Eventually.of_forall fun ⟨z, ⟨b, hb⟩⟩ ↦ ?_
        have hch : (⟨b, hb⟩ : z ∈ Set.range Sum.inr).choose = b :=
          Sum.inr_injective ((⟨b, hb⟩ : z ∈ Set.range Sum.inr).choose_spec.trans hb.symm)
        subst hb; exact hch }
  have hdisj : Disjoint (Set.range (@Sum.inl W₁ W₂)) (Set.range (@Sum.inr W₁ W₂)) :=
    Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)
  (c₁.postCompOpen inlD (fun _ _ ↦ trivial)).sumDisjoint
    (c₂.postCompOpen inrD (fun _ _ ↦ trivial))
    (hdisj.mono (c₁.postCompOpen_target_subset inlD _) (c₂.postCompOpen_target_subset inrD _))

@[simp] lemma sum_bdy_inl {M₁ M₂ W₁ W₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂]
    [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
    (c₁ : BoundaryCollar I k M₁ W₁) (c₂ : BoundaryCollar I k M₂ W₂) (x : M₁) :
    (c₁.sum c₂).bdy (.inl x) = .inl (c₁.bdy x) := rfl

@[simp] lemma sum_bdy_inr {M₁ M₂ W₁ W₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂]
    [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
    (c₁ : BoundaryCollar I k M₁ W₁) (c₂ : BoundaryCollar I k M₂ W₂) (y : M₂) :
    (c₁.sum c₂).bdy (.inr y) = .inr (c₂.bdy y) := rfl

lemma sum_target_subset {M₁ M₂ W₁ W₂ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂]
    [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
    (c₁ : BoundaryCollar I k M₁ W₁) (c₂ : BoundaryCollar I k M₂ W₂) :
    (c₁.sum c₂).target ⊆ Sum.inl '' c₁.target ∪ Sum.inr '' c₂.target := by
  rintro z (⟨_, ⟨u, hu, rfl⟩, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
  · exact Or.inl ⟨u.1, hu, rfl⟩
  · exact Or.inr ⟨v.1, hv, rfl⟩

end BoundaryCollar

end SymmetryPhysics.Topology.GeometricBordism
