/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothCollarTheorem

/-!
# Equivalence of Uncollared and Collared Smooth Unoriented Bordism Groups

Defines `UncollaredSmoothBordism s t` — a compact Hausdorff `C^∞` manifold with boundary `W`
carrying a continuous map `F : W → X` and a `C^∞` boundary diffeomorphism `s.M ⊕ t.M ≃ₘ^∞ ∂W`
compatible with `F`, with no boundary collars included in the data — and proves:

1. `exists_disjoint_boundaryCollars_of_clopen`: any clopen partition `U₁ ⊔ U₂ = ∂W` of the
   boundary of a compact Hausdorff smooth manifold with boundary admits disjoint smooth collars.
2. `UncollaredSmoothBordism.exists_smoothBordism`: every uncollared bordism upgrades to a collared
   `SmoothBordism` via `exists_disjoint_boundaryCollars`, and conversely every `SmoothBordism`
   induces an `UncollaredSmoothBordism` (`SmoothBordism.toUncollared`).
3. `uncollaredBordismEquiv` and `uncollaredBordism_equiv_collared`: the canonical `AddEquiv`
   `UncollaredBordismGroup n X ≃+ UnorientedBordismGroup n X` (natural in `X`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Disjoint Collars for a Clopen Boundary Partition -/

section ClopenPartition

/-- A clopen partition `U₁ ⊔ U₂ = univ` of the boundary `∂W` of a compact Hausdorff smooth
manifold with boundary yields disjoint smooth boundary collars covering `∂W`. -/
theorem exists_disjoint_boundaryCollars_of_clopen {d : ℕ} {W : Type*}
    [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]
    (U₁ U₂ : Opens (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    (hdisj : Disjoint U₁.carrier U₂.carrier)
    (hcov : U₁.carrier ∪ U₂.carrier = Set.univ) :
    ∃ (c₁ : BoundaryCollar (𝓡 d) ∞ U₁ W) (c₂ : BoundaryCollar (𝓡 d) ∞ U₂ W),
      Disjoint c₁.target c₂.target ∧
      (∀ x : U₁, c₁.bdy x = x.1.1) ∧
      (∀ y : U₂, c₂.bdy y = y.1.1) ∧
      ((𝓡 d).prod (𝓡∂ 1)).boundary W = Set.range c₁.bdy ∪ Set.range c₂.bdy := by
  let B := ((𝓡 d).prod (𝓡∂ 1)).boundary W
  have hmem₂ : ∀ q : B, q ∉ (U₁ : Set B) → q ∈ (U₂ : Set B) := fun q hq₁ ↦ by
    have hq : q ∈ (U₁ : Set B) ∪ (U₂ : Set B) := hcov.symm ▸ mem_univ q
    exact hq.resolve_left hq₁
  let invFun : B → U₁ ⊕ U₂ := fun q ↦
    open Classical in if h : q ∈ (U₁ : Set B) then .inl ⟨q, h⟩ else .inr ⟨q, hmem₂ q h⟩
  let φ : Diffeomorph (𝓡 d) (𝓡 d) (U₁ ⊕ U₂) B ∞ :=
    { toEquiv :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := invFun
          left_inv := fun
            | .inl x => by dsimp only [Sum.elim_inl, invFun]; exact dif_pos x.2
            | .inr y => by
              dsimp only [Sum.elim_inr, invFun]
              exact dif_neg (Set.disjoint_right.mp hdisj y.2)
          right_inv := fun q ↦ by
            dsimp only [invFun]
            by_cases h : q ∈ (U₁ : Set B)
            · simp [dif_pos h]
            · simp [dif_neg h] }
      contMDiff_toFun := contMDiff_subtype_val.sumElim contMDiff_subtype_val
      contMDiff_invFun := fun q ↦ by
        by_cases h : q ∈ (U₁ : Set B)
        · rw [← contMDiffAt_subtype_iff (U := U₁) (x := ⟨q, h⟩)]
          exact ContMDiff.inl.contMDiffAt.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r ↦ by dsimp only [Function.comp_apply, invFun]; exact dif_pos r.2)
        · have hq₂ : q ∈ (U₂ : Set B) := hmem₂ q h
          rw [← contMDiffAt_subtype_iff (U := U₂) (x := ⟨q, hq₂⟩)]
          exact ContMDiff.inr.contMDiffAt.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun r ↦ by
              dsimp only [Function.comp_apply, invFun]
              exact dif_neg (Set.disjoint_right.mp hdisj r.2)) }
  exact exists_disjoint_boundaryCollars φ

end ClopenPartition

/-! ### 2. Uncollared Smooth Bordisms -/

/-- A smooth unoriented bordism between two `d`-dimensional Hausdorff singular `C^∞` manifolds
`s` and `t` on `X`, carrying only a `C^∞` boundary diffeomorphism `s.M ⊕ t.M ≃ₘ^∞ ∂W` and no
collar data. -/
structure UncollaredSmoothBordism.{u} {X : Type*} [TopologicalSpace X] {d : ℕ}
    (s t : HausdorffSingularManifold.{u} X ∞ (𝓡 d)) where
  W : Type u
  [topSpaceW : TopologicalSpace W]
  [t2SpaceW : T2Space W]
  [chartedSpaceW : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [isManifoldW : IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]
  [compactSpaceW : CompactSpace W]
  F : W → X
  hF : Continuous F
  bdyDiffeo : Diffeomorph (𝓡 d) (𝓡 d) (s.M ⊕ t.M) (((𝓡 d).prod (𝓡∂ 1)).boundary W) ∞
  left_compat : ∀ x : s.M, F (bdyDiffeo (.inl x)).1 = s.f x
  right_compat : ∀ y : t.M, F (bdyDiffeo (.inr y)).1 = t.f y

namespace UncollaredSmoothBordism

variable {X : Type*} [TopologicalSpace X] {d : ℕ}

instance {s t : HausdorffSingularManifold X ∞ (𝓡 d)} (U : UncollaredSmoothBordism s t) :
    TopologicalSpace U.W := U.topSpaceW
instance {s t : HausdorffSingularManifold X ∞ (𝓡 d)} (U : UncollaredSmoothBordism s t) :
    T2Space U.W := U.t2SpaceW
instance {s t : HausdorffSingularManifold X ∞ (𝓡 d)} (U : UncollaredSmoothBordism s t) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) U.W :=
  U.chartedSpaceW
instance {s t : HausdorffSingularManifold X ∞ (𝓡 d)} (U : UncollaredSmoothBordism s t) :
    IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ U.W := U.isManifoldW
instance {s t : HausdorffSingularManifold X ∞ (𝓡 d)} (U : UncollaredSmoothBordism s t) :
    CompactSpace U.W := U.compactSpaceW

/-- Every uncollared smooth bordism upgrades to a collared `SmoothBordism` by the smooth collar
neighborhood theorem. -/
theorem exists_smoothBordism {s t : HausdorffSingularManifold.{u} X ∞ (𝓡 d)}
    (U : UncollaredSmoothBordism s t) : Nonempty (SmoothBordism s t) := by
  obtain ⟨c₁, c₂, hdisj, h1, h2, hbdy⟩ := exists_disjoint_boundaryCollars U.bdyDiffeo
  exact ⟨{
    W := U.W
    F := U.F
    hF := U.hF
    leftCollar := c₁
    rightCollar := c₂
    disjoint_collars := hdisj
    boundary_eq := hbdy
    left_compat := fun x ↦ by rw [h1 x]; exact U.left_compat x
    right_compat := fun y ↦ by rw [h2 y]; exact U.right_compat y }⟩

end UncollaredSmoothBordism

/-- Forget the collar data of a `SmoothBordism`, retaining only the induced `C^∞` boundary
diffeomorphism `s.M ⊕ t.M ≃ₘ^∞ ∂W`. -/
def SmoothBordism.toUncollared {X : Type*} [TopologicalSpace X] {d : ℕ}
    {s t : HausdorffSingularManifold.{u} X ∞ (𝓡 d)}
    (B : SmoothBordism s t) : UncollaredSmoothBordism s t :=
  let c := B.leftCollar.sumDisjoint B.rightCollar B.disjoint_collars
  have hbdy : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary B.W := by
    rw [B.boundary_eq]
    ext w; constructor
    · rintro ⟨x | y, rfl⟩
      exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨y, rfl⟩]
    · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
      exacts [⟨.inl x, rfl⟩, ⟨.inr y, rfl⟩]
  { W := B.W
    F := B.F
    hF := B.hF
    bdyDiffeo := boundaryDiffeoOfCollar c hbdy
    left_compat := fun x ↦ B.left_compat x
    right_compat := fun y ↦ B.right_compat y }

/-! ### 3. Uncollared Bordism Relation, Group, and Canonical Equivalence -/

/-- Two `d`-dimensional Hausdorff singular `C^∞` manifolds on `X` are uncollared-bordant if there
exists an `UncollaredSmoothBordism` between them. -/
def UncollaredSmoothBordant {X : Type*} [TopologicalSpace X] {d : ℕ}
    (s t : HausdorffSingularManifold.{0} X ∞ (𝓡 d)) : Prop :=
  Nonempty (UncollaredSmoothBordism s t)

/-- Uncollared smooth bordism coincides with collared smooth bordism. -/
theorem uncollaredSmoothBordant_iff_smoothBordant {X : Type*} [TopologicalSpace X] {d : ℕ}
    (s t : HausdorffSingularManifold.{0} X ∞ (𝓡 d)) :
    UncollaredSmoothBordant s t ↔ SmoothBordant s t :=
  ⟨fun ⟨U⟩ ↦ U.exists_smoothBordism, fun ⟨B⟩ ↦ ⟨B.toUncollared⟩⟩

/-- Setoid of uncollared smooth bordism on `n`-dimensional Hausdorff singular `C^∞` manifolds. -/
def uncollaredBordismSetoid (n : ℕ) (X : Type*) [TopologicalSpace X] :
    Setoid (HausdorffSingularManifold.{0} X ∞ (𝓡 n)) where
  r := UncollaredSmoothBordant
  iseqv := by
    have h := (smoothBordismSetoid ∞ enatTop_ne_zero n X).iseqv
    refine ⟨fun s ↦ (uncollaredSmoothBordant_iff_smoothBordant s s).mpr (h.refl s),
      fun hab ↦ (uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
        (h.symm ((uncollaredSmoothBordant_iff_smoothBordant _ _).mp hab)),
      fun hab hbc ↦ (uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
        (h.trans ((uncollaredSmoothBordant_iff_smoothBordant _ _).mp hab)
          ((uncollaredSmoothBordant_iff_smoothBordant _ _).mp hbc))⟩

/-- The `n`-th uncollared smooth unoriented geometric bordism group of `X`. -/
def UncollaredBordismGroup (n : ℕ) (X : Type*) [TopologicalSpace X] : Type _ :=
  Quotient (uncollaredBordismSetoid n X)

namespace UncollaredBordismGroup

variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Equivalence class of a Hausdorff singular manifold in `UncollaredBordismGroup n X`. -/
def mk (s : HausdorffSingularManifold.{0} X ∞ (𝓡 n)) : UncollaredBordismGroup n X :=
  Quotient.mk (uncollaredBordismSetoid n X) s

instance : Zero (UncollaredBordismGroup n X) :=
  ⟨mk (HausdorffSingularManifold.empty X PEmpty (𝓡 n))⟩

instance : Add (UncollaredBordismGroup n X) :=
  ⟨Quotient.lift₂ (fun s t ↦ mk (s.sum t)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr <|
      let ⟨B₁⟩ := (uncollaredSmoothBordant_iff_smoothBordant _ _).mp h₁
      let ⟨B₂⟩ := (uncollaredSmoothBordant_iff_smoothBordant _ _).mp h₂
      ⟨B₁.sum B₂⟩)⟩

instance : Neg (UncollaredBordismGroup n X) := ⟨id⟩

lemma mk_add_mk (s t : HausdorffSingularManifold.{0} X ∞ (𝓡 n)) :
    (mk s : UncollaredBordismGroup n X) + mk t = mk (s.sum t) := rfl

lemma add_self_eq_zero (x : UncollaredBordismGroup n X) : x + x = 0 :=
  Quotient.inductionOn' x fun s ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
      ⟨SmoothBordism.sumSelfEmpty s⟩)

instance : AddCommGroup (UncollaredBordismGroup n X) where
  add := (· + ·); zero := 0; neg := id; nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := Quotient.inductionOn₃' a b c fun s t u ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
      ⟨SmoothBordism.ofDiffeomorph
        (Diffeomorph.sumAssoc (I := 𝓡 n) (M := s.M) (M' := t.M) (M'' := u.M) (n := ∞))
        (fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)⟩)
  zero_add a := Quotient.inductionOn' a fun s ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
      ⟨SmoothBordism.ofDiffeomorph
        ((Diffeomorph.sumComm (I := 𝓡 n) (M := PEmpty) (M' := s.M) (n := ∞)).trans
          (Diffeomorph.sumEmpty (I := 𝓡 n) (M := s.M) (M' := PEmpty) (n := ∞)))
        (fun | .inl e => e.elim | .inr _ => rfl)⟩)
  add_zero a := Quotient.inductionOn' a fun s ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
      ⟨SmoothBordism.ofDiffeomorph
        (Diffeomorph.sumEmpty (I := 𝓡 n) (M := s.M) (M' := PEmpty) (n := ∞))
        (fun | .inl _ => rfl | .inr e => e.elim)⟩)
  add_comm a b := Quotient.inductionOn₂' a b fun s t ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
      ⟨SmoothBordism.ofDiffeomorph
        (Diffeomorph.sumComm (I := 𝓡 n) (M := s.M) (M' := t.M) (n := ∞))
        (fun | .inl _ => rfl | .inr _ => rfl)⟩)
  neg_add_cancel a := add_self_eq_zero a

private def zmod2Smul (r : ZMod 2) (x : UncollaredBordismGroup n X) :
    UncollaredBordismGroup n X :=
  match r with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x

/-- Every uncollared bordism group is a `ZMod 2`-vector space. -/
instance : Module (ZMod 2) (UncollaredBordismGroup n X) where
  smul := zmod2Smul; one_smul _ := rfl; zero_smul _ := rfl
  mul_smul r s x := by
    change zmod2Smul (r * s) x = zmod2Smul r (zmod2Smul s x)
    fin_cases r <;> fin_cases s <;> rfl
  smul_zero r := by change zmod2Smul r 0 = 0; fin_cases r <;> rfl
  smul_add r x y := by
    change zmod2Smul r (x + y) = zmod2Smul r x + zmod2Smul r y
    fin_cases r; exact (zero_add 0).symm; rfl
  add_smul r s x := by
    change zmod2Smul (r + s) x = zmod2Smul r x + zmod2Smul s x
    fin_cases r <;> fin_cases s
    exacts [(zero_add 0).symm, (zero_add x).symm, (add_zero x).symm, (add_self_eq_zero x).symm]

/-- Functorial induced homomorphism on uncollared bordism groups for `φ : C(X, Y)`. -/
def map (φ : C(X, Y)) : UncollaredBordismGroup n X →+ UncollaredBordismGroup n Y where
  toFun := Quotient.lift (fun s ↦ mk (s.map φ.continuous)) fun _ _ h ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr <|
      let ⟨B⟩ := (uncollaredSmoothBordant_iff_smoothBordant _ _).mp h
      ⟨B.map φ.continuous⟩)
  map_zero' := Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
    ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) PEmpty ∞) (fun e ↦ e.elim)⟩)
  map_add' a b := Quotient.inductionOn₂' a b fun s t ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr
      ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) (s.M ⊕ t.M) ∞)
        (fun | .inl _ => rfl | .inr _ => rfl)⟩)

end UncollaredBordismGroup

/-- Canonical additive equivalence between the uncollared and collared smooth unoriented
bordism groups `UncollaredBordismGroup n X ≃+ UnorientedBordismGroup n X`. -/
def uncollaredBordismEquiv (n : ℕ) (X : Type*) [TopologicalSpace X] :
    UncollaredBordismGroup n X ≃+ UnorientedBordismGroup n X where
  toFun := Quotient.lift (fun s ↦ UnorientedBordismGroupK.mk s) fun _ _ h ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mp h)
  invFun := Quotient.lift (fun s ↦ UncollaredBordismGroup.mk s) fun _ _ h ↦
    Quotient.sound ((uncollaredSmoothBordant_iff_smoothBordant _ _).mpr h)
  left_inv a := Quotient.inductionOn' a fun _ ↦ rfl
  right_inv a := Quotient.inductionOn' a fun _ ↦ rfl
  map_add' a b := Quotient.inductionOn₂' a b fun _ _ ↦ rfl

@[simp] lemma uncollaredBordismEquiv_mk {n : ℕ} {X : Type*} [TopologicalSpace X]
    (s : HausdorffSingularManifold.{0} X ∞ (𝓡 n)) :
    uncollaredBordismEquiv n X (UncollaredBordismGroup.mk s) = UnorientedBordismGroupK.mk s := rfl

lemma uncollaredBordismEquiv_naturality {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y))
    (a : UncollaredBordismGroup n X) :
    uncollaredBordismEquiv n Y (UncollaredBordismGroup.map φ a) =
      UnorientedBordismGroup.map n φ (uncollaredBordismEquiv n X a) :=
  Quotient.inductionOn' a fun _ ↦ rfl

/-- The uncollared smooth unoriented bordism group is canonically isomorphic to the collared
smooth unoriented bordism group for every dimension `n` and topological space `X`. -/
theorem uncollaredBordism_equiv_collared (n : ℕ) (X : Type) [TopologicalSpace X] :
    Nonempty (UncollaredBordismGroup n X ≃+ UnorientedBordismGroup n X) :=
  ⟨uncollaredBordismEquiv n X⟩

/-! ### 4. Concrete Non-Vacuous Sanity Checks -/

section SanityChecks

/-- Concrete 0-dimensional uncollared smooth bordism: the cylinder `Unit × [0, 1]` from a point
to itself. -/
def pointCylinderUncollared :
    UncollaredSmoothBordism pointSingularManifold pointSingularManifold :=
  (SmoothBordism.refl pointSingularManifold).toUncollared

/-- The uncollared point cylinder upgrades to a collared `SmoothBordism`. -/
theorem pointCylinderUncollared_upgrades :
    Nonempty (SmoothBordism pointSingularManifold pointSingularManifold) :=
  pointCylinderUncollared.exists_smoothBordism

/-- The equivalence `uncollaredBordismEquiv` preserves the 0-dimensional point class. -/
theorem uncollaredBordismEquiv_point :
    uncollaredBordismEquiv 0 PUnit (UncollaredBordismGroup.mk pointSingularManifold) =
      UnorientedBordismGroupK.mk pointSingularManifold := rfl

/-- Twice the uncollared bordism class of a single point vanishes in
`UncollaredBordismGroup 0 PUnit`. -/
theorem two_nsmul_uncollared_point_eq_zero :
    (2 : ℕ) • (UncollaredBordismGroup.mk pointSingularManifold : UncollaredBordismGroup 0 PUnit) =
      0 := by
  rw [two_nsmul]; exact UncollaredBordismGroup.add_self_eq_zero _

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism
