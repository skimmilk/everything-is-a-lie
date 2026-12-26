/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.RelativeBordismCore
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ZeroDimBordismNonzero

/-!
# Smooth Unoriented Relative Bordism Groups `𝔑_n(X, A)`

Formalizes the smooth unoriented relative bordism groups `UnorientedRelBordismGroup n X A` via
the Conner–Floyd corner-free formulation, proving:

- `AddCommGroup` and `Module (ZMod 2)` structure on `UnorientedRelBordismGroup n X A`
- Functoriality (`relBordismMap`, `relBordismMap_id`, `relBordismMap_comp`)
- Pair homotopy invariance (`relBordismMap_of_pairHomotopy`)
- Empty-subspace identification `relBordismEmptyEquiv : UnorientedRelBordismGroup n X ∅ ≃+ UnorientedBordismGroup n X`
- Vanishing on `(X, X)` (`subsingleton_relBordism_univ`) and nontriviality on `(PUnit, ∅)`
  (`nontrivial_relBordism_zero_punit_empty`)
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism

open RelBordismAux

/-! ### 1. Diffeomorphism, Self-Sum, and Pushforward on `RelBordantPos` -/

section RelBordantPosExtra

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- Two relative singular `(d + 1)`-manifolds linked by a map-preserving diffeomorphism are
relatively bordant. -/
theorem relBordantPos_of_diffeo {s₁ s₂ : RelSingularManifoldPos d X A}
    (Φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) s₁.M s₂.M ∞)
    (hcompat : ∀ p, s₂.f (Φ p) = s₁.f p) : RelBordantPos s₁ s₂ := by
  obtain ⟨c, hc⟩ := exists_boundaryCollar_of_compact (d := d) (W := s₁.M)
  have h1r : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M := by ext p; simp [hc]
  have h2r : Set.range (postCompGlobalDiffeo c Φ).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M := by
    ext q; constructor
    · rintro ⟨x, rfl⟩; exact Φ.image_boundary enatTop_ne_zero ▸ ⟨c.bdy x, c.bdy_mem_boundary enatTop_ne_zero x, rfl⟩
    · intro hq
      have hq' : Φ.symm q ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M := by
        rw [← Φ.symm.image_boundary enatTop_ne_zero]; exact ⟨q, hq, rfl⟩
      exact ⟨⟨Φ.symm q, hq'⟩, by change Φ (c.bdy _) = q; rw [hc, Φ.apply_symm_apply]⟩
  refine relBordantPos_mk (fun p : ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M) × Icc (0 : ℝ) 1 ↦ ⟨s₁.f p.1.1, s₁.mapsTo_bdy p.1.2⟩)
    (((s₁.hf.comp continuous_subtype_val).comp continuous_fst).subtype_mk _)
    c (postCompGlobalDiffeo c Φ) (cylCollarSum _) h1r h2r (range_cylCollarSum_bdy _)
    (fun q ↦ by change s₁.f (c.bdy q) = s₁.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hc, cylLeftCollar_bdy])
    (fun q ↦ by change s₂.f (Φ (c.bdy q)) = s₁.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hcompat, hc, cylRightCollar_bdy]) ?_
  let Φsum := diffeoSumCongr (Diffeomorph.refl ((𝓡 d).prod (𝓡∂ 1)) s₁.M ∞) Φ.symm
  refine (gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) (fun z ↦ Quotient.inductionOn' z fun
      | .inl _ => rfl | .inr _ => rfl)).trans
    ((gluedClosedClass_reparam_left (Diffeomorph.refl _ _ _) Φsum
      (c.sum (postCompGlobalDiffeo c Φ)) (cylCollarSum _)
      (range_sum_bdy_eq c (postCompGlobalDiffeo c Φ) h1r h2r) (range_cylCollarSum_bdy _)
      (c.sum c) (cylCollarSum _) (range_sum_bdy_eq c c h1r h1r) (range_cylCollarSum_bdy _)
      (fun | .inl _ => rfl | .inr q => by change Sum.inr (Φ.symm (Φ (c.bdy q))) = Sum.inr (c.bdy q); exact congrArg Sum.inr (Φ.symm_apply_apply _))
      (fun _ ↦ rfl) (Sum.elim s₁.f s₂.f) (Sum.elim s₁.f s₁.f) (fun p ↦ s₁.f p.1.1)
      (s₁.hf.sumElim s₂.hf) (s₁.hf.sumElim s₁.hf) ((s₁.hf.comp continuous_subtype_val).comp continuous_fst)
      (fun | .inl q => by change s₁.f (c.bdy q) = s₁.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hc, cylLeftCollar_bdy]
           | .inr q => by change s₂.f (Φ (c.bdy q)) = s₁.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hcompat, hc, cylRightCollar_bdy])
      (fun | .inl q => by change s₁.f (c.bdy q) = s₁.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hc, cylLeftCollar_bdy]
           | .inr q => by change s₁.f (c.bdy q) = s₁.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hc, cylRightCollar_bdy])
      (fun | .inl _ => rfl | .inr q => by change s₂.f q = s₁.f (Φ.symm q); rw [← hcompat, Φ.apply_symm_apply])).trans
      ((gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) fun z ↦ Quotient.inductionOn' z fun
        | .inl _ => rfl | .inr p => by change s₁.f (c.bdy p.1) = s₁.f p.1.1; rw [hc]).trans
        (cylinder_double_nullBordant c h1r s₁.f s₁.hf)))

theorem relBordantPos_sum_self_empty (s : RelSingularManifoldPos d X A) :
    RelBordantPos (s.sum s) (RelSingularManifoldPos.empty d X A) := by
  obtain ⟨c, hc⟩ := exists_boundaryCollar_of_compact (d := d) (W := s.M)
  have h1r : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s.M := by ext p; simp [hc]
  have hEr : Set.range (BoundaryCollar.empty (I := 𝓡 d) (k := ∞) (M := PEmpty) (W := PEmpty)).bdy =
      ((𝓡 d).prod (𝓡∂ 1)).boundary PEmpty := by ext e; exact e.elim
  let φE := Diffeomorph.sumEmpty (I := 𝓡 d)
    (M := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) ⊕ ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M)) (M' := PEmpty) (n := ∞)
  let ΦE := Diffeomorph.sumEmpty (I := (𝓡 d).prod (𝓡∂ 1)) (M := s.M ⊕ s.M) (M' := PEmpty) (n := ∞)
  let cV := (cylCollarSum (d := d) (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M))).preComp φE
  have hVr : Set.range cV.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) × Icc (0 : ℝ) 1) :=
    (range_preComp_bdy (cylCollarSum _) φE).trans (range_cylCollarSum_bdy _)
  let gV : ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) × Icc (0 : ℝ) 1 → ↥A := fun p ↦ ⟨s.f p.1.1, s.mapsTo_bdy p.1.2⟩
  have hgV : Continuous gV := ((s.hf.comp continuous_subtype_val).comp continuous_fst).subtype_mk _
  have hagC : ∀ q, Sum.elim s.f s.f ((c.sum c).bdy q) = s.f ((cylCollarSum (d := d) (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M))).bdy q).1.1 := fun
    | .inl q => by change s.f (c.bdy q) = s.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hc, cylLeftCollar_bdy]
    | .inr q => by change s.f (c.bdy q) = s.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1; rw [hc, cylRightCollar_bdy]
  have hagE : ∀ q, Sum.elim (Sum.elim s.f s.f) PEmpty.elim (((c.sum c).sum BoundaryCollar.empty).bdy q) = s.f (cV.bdy q).1.1 :=
    fun | .inl q => hagC q | .inr e => e.elim
  have hcyl : gluedClosedClass (c.sum c) (cylCollarSum _) (range_sum_bdy_eq c c h1r h1r) (range_cylCollarSum_bdy _)
      (Sum.elim s.f s.f) (fun p ↦ s.f p.1.1) (s.hf.sumElim s.hf) ((s.hf.comp continuous_subtype_val).comp continuous_fst) hagC = 0 :=
    (gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) fun z ↦ Quotient.inductionOn' z fun
      | .inl _ => rfl | .inr p => by change s.f (c.bdy p.1) = s.f p.1.1; rw [hc]).trans
      (cylinder_double_nullBordant c h1r s.f s.hf)
  have hrepar := gluedClosedClass_reparam_left φE.symm ΦE ((c.sum c).sum BoundaryCollar.empty) cV
    (range_sum_bdy_eq (c.sum c) BoundaryCollar.empty (range_sum_bdy_eq c c h1r h1r) hEr) hVr
    (c.sum c) (cylCollarSum _) (range_sum_bdy_eq c c h1r h1r) (range_cylCollarSum_bdy _)
    (fun q ↦ by change ΦE (Sum.inl ((c.sum c).bdy q)) = (c.sum c).bdy q; rfl)
    (fun q ↦ by change (cylCollarSum _).bdy (φE (φE.symm q)) = (cylCollarSum _).bdy q; rw [φE.apply_symm_apply])
    (Sum.elim (Sum.elim s.f s.f) PEmpty.elim) (Sum.elim s.f s.f) (fun p ↦ s.f p.1.1)
    ((s.hf.sumElim s.hf).sumElim continuous_of_discreteTopology) (s.hf.sumElim s.hf)
    ((s.hf.comp continuous_subtype_val).comp continuous_fst) hagE hagC (fun | .inl _ => rfl | .inr e => e.elim)
  refine relBordantPos_mk (N₁ := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) ⊕ ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M))
    (N₂ := PEmpty) (V := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) × Icc (0 : ℝ) 1)
    gV hgV (c.sum c) (BoundaryCollar.empty (I := 𝓡 d) (k := ∞)) cV
    (range_sum_bdy_eq c c h1r h1r) hEr hVr (fun q ↦ hagC q) (fun e ↦ e.elim) ?_
  have hconv : gluedClosedClass ((c.sum c).sum BoundaryCollar.empty) cV
      (range_sum_bdy_eq (c.sum c) BoundaryCollar.empty (range_sum_bdy_eq c c h1r h1r) hEr) hVr
      (Sum.elim (Sum.elim s.f s.f) PEmpty.elim) (Subtype.val ∘ gV)
      ((s.hf.sumElim s.hf).sumElim continuous_of_discreteTopology) (continuous_subtype_val.comp hgV) hagE =
    gluedClosedClass ((c.sum c).sum BoundaryCollar.empty) cV
      (range_sum_bdy_eq (c.sum c) BoundaryCollar.empty (range_sum_bdy_eq c c h1r h1r) hEr) hVr
      (Sum.elim (Sum.elim s.f s.f) PEmpty.elim) (fun p ↦ s.f p.1.1)
      ((s.hf.sumElim s.hf).sumElim continuous_of_discreteTopology) ((s.hf.comp continuous_subtype_val).comp continuous_fst) hagE :=
    gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr _ => rfl
  exact (hconv.trans hrepar).trans hcyl

theorem relBordantPos_map {φ : C(X, Y)} (hAB : Set.MapsTo φ A B)
    {s₁ s₂ : RelSingularManifoldPos d X A} (h : RelBordantPos s₁ s₂) :
    RelBordantPos (s₁.map φ.continuous hAB) (s₂.map φ.continuous hAB) := by
  rcases h with ⟨V, _, _, _, _, _, g, hg, c₁, c₂, cV, h₁, h₂, hV, hag₁, hag₂, hzero⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun v ↦ ⟨φ (g v).1, hAB (g v).2⟩, (φ.continuous.comp (continuous_subtype_val.comp hg)).subtype_mk _,
    c₁, c₂, cV, h₁, h₂, hV, fun q ↦ congrArg φ (hag₁ q), fun q ↦ congrArg φ (hag₂ q), ?_⟩
  have hmap := congrArg (UnorientedBordismGroup.map (d + 1) φ) hzero
  rw [map_zero] at hmap; rw [← hmap]
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 (d + 1)) _ ∞) fun ⟨z⟩ ↦
    Quotient.inductionOn' z fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl⟩

end RelBordantPosExtra

/-! ### 2. Unified Relative Bordism Group `UnorientedRelBordismGroup n X A` -/

/-- Relative singular `n`-manifolds in a topological pair `(X, A)`. -/
abbrev RelSingularManifold : (n : ℕ) → (X : Type) → [TopologicalSpace X] → Set X → Type 1
  | 0, X, _, _ => HausdorffSingularManifold.{0} X ∞ (𝓡 0)
  | d + 1, X, _, A => RelSingularManifoldPos d X A

/-- Relative bordism relation in dimension `n`. -/
def RelBordant : {n : ℕ} → {X : Type} → [TopologicalSpace X] → {A : Set X} →
    RelSingularManifold n X A → RelSingularManifold n X A → Prop
  | 0, X, _, A, s₁, s₂ =>
      ∃ V : HausdorffSingularManifold.{0} (↥A) ∞ (𝓡 0),
        (UnorientedBordismGroupK.mk s₁ : UnorientedBordismGroup 0 X) + UnorientedBordismGroupK.mk s₂ =
          UnorientedBordismGroupK.mk (V.map continuous_subtype_val)
  | _ + 1, _, _, _, s₁, s₂ => RelBordantPos s₁ s₂

private lemma zero_bordism_empty_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → Y} (hφ : Continuous φ) :
    (UnorientedBordismGroupK.mk ((HausdorffSingularManifold.empty X PEmpty (𝓡 0)).map hφ) :
      UnorientedBordismGroup 0 Y) = 0 :=
  Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) PEmpty ∞) (fun e ↦ e.elim)⟩

private lemma zero_bordism_sum_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {φ : X → Y} (hφ : Continuous φ) (s₁ s₂ : HausdorffSingularManifold.{0} X ∞ (𝓡 0)) :
    (UnorientedBordismGroupK.mk ((s₁.sum s₂).map hφ) : UnorientedBordismGroup 0 Y) =
      UnorientedBordismGroupK.mk (s₁.map hφ) + UnorientedBordismGroupK.mk (s₂.map hφ) :=
  Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) (s₁.M ⊕ s₂.M) ∞)
    (fun | .inl _ => rfl | .inr _ => rfl)⟩

/-- Setoid of relative singular `n`-manifolds modulo relative bordism. -/
def relBordismSetoid (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) :
    Setoid (RelSingularManifold n X A) where
  r := RelBordant
  iseqv := by
    cases n with
    | zero =>
      refine ⟨fun s ↦ ⟨HausdorffSingularManifold.empty (↥A) PEmpty (𝓡 0), by
          rw [UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]⟩,
        fun ⟨V, hV⟩ ↦ ⟨V, by rw [add_comm]; exact hV⟩,
        fun {s₁ s₂ s₃} ⟨V₁, h₁⟩ ⟨V₂, h₂⟩ ↦ ⟨V₁.sum V₂, by
          rw [zero_bordism_sum_map, ← h₁, ← h₂]
          calc (UnorientedBordismGroupK.mk s₁ : UnorientedBordismGroup 0 X) + UnorientedBordismGroupK.mk s₃ =
                (UnorientedBordismGroupK.mk s₁ + (UnorientedBordismGroupK.mk s₂ + UnorientedBordismGroupK.mk s₂)) +
                  UnorientedBordismGroupK.mk s₃ := by rw [UnorientedBordismGroupK.add_self_eq_zero, add_zero]
            _ = _ := by abel⟩⟩
    | succ d => exact ⟨relBordantPos_refl, relBordantPos_symm, relBordantPos_trans⟩

/-- The `n`-th smooth unoriented relative bordism group `𝔑_n(X, A)`. -/
def UnorientedRelBordismGroup (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) : Type 1 :=
  Quotient (relBordismSetoid n X A)

namespace UnorientedRelBordismGroup

variable {n : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z}

/-- Equivalence class of a relative singular `n`-manifold. -/
def mk (s : RelSingularManifold n X A) : UnorientedRelBordismGroup n X A :=
  Quotient.mk (relBordismSetoid n X A) s

/-- Empty relative singular `n`-manifold. -/
abbrev emptyRel : (n : ℕ) → (X : Type) → [TopologicalSpace X] → (A : Set X) → RelSingularManifold n X A
  | 0, X, _, _ => HausdorffSingularManifold.empty X PEmpty (𝓡 0)
  | d + 1, X, _, A => RelSingularManifoldPos.empty d X A

/-- Disjoint union of two relative singular `n`-manifolds. -/
abbrev sumRel : {n : ℕ} → RelSingularManifold n X A → RelSingularManifold n X A → RelSingularManifold n X A
  | 0, s₁, s₂ => s₁.sum s₂
  | _ + 1, s₁, s₂ => s₁.sum s₂

instance : Zero (UnorientedRelBordismGroup n X A) := ⟨mk (emptyRel n X A)⟩

instance : Add (UnorientedRelBordismGroup n X A) :=
  ⟨Quotient.lift₂ (fun s₁ s₂ ↦ mk (sumRel s₁ s₂)) fun s₁ s₂ t₁ t₂ h₁ h₂ ↦ Quotient.sound <| by
    cases n with
    | zero =>
      rcases h₁ with ⟨V₁, hV₁⟩; rcases h₂ with ⟨V₂, hV₂⟩
      refine ⟨V₁.sum V₂, ?_⟩
      change (UnorientedBordismGroupK.mk s₁ + UnorientedBordismGroupK.mk s₂) +
        (UnorientedBordismGroupK.mk t₁ + UnorientedBordismGroupK.mk t₂) = _
      rw [zero_bordism_sum_map, ← hV₁, ← hV₂]; abel
    | succ d => exact relBordantPos_sum h₁ h₂⟩

instance : Neg (UnorientedRelBordismGroup n X A) := ⟨id⟩

lemma mk_add_mk (s t : RelSingularManifold n X A) :
    (mk s : UnorientedRelBordismGroup n X A) + mk t = mk (sumRel s t) := rfl

lemma add_self_eq_zero (x : UnorientedRelBordismGroup n X A) : x + x = 0 :=
  Quotient.inductionOn' x fun s ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥A) PEmpty (𝓡 0), ?_⟩
      change (UnorientedBordismGroupK.mk s + UnorientedBordismGroupK.mk s) + 0 = _
      rw [UnorientedBordismGroupK.add_self_eq_zero, zero_add, zero_bordism_empty_map]
    | succ d => exact relBordantPos_sum_self_empty s

instance : AddCommGroup (UnorientedRelBordismGroup n X A) where
  add := (· + ·); zero := 0; neg := id; nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := Quotient.inductionOn₃' a b c fun s t u ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥A) PEmpty (𝓡 0), ?_⟩
      change ((UnorientedBordismGroupK.mk s + UnorientedBordismGroupK.mk t) + UnorientedBordismGroupK.mk u) +
        (UnorientedBordismGroupK.mk s + (UnorientedBordismGroupK.mk t + UnorientedBordismGroupK.mk u)) = _
      rw [← add_assoc (UnorientedBordismGroupK.mk s) (UnorientedBordismGroupK.mk t) (UnorientedBordismGroupK.mk u),
        UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]
    | succ d =>
      exact relBordantPos_of_diffeo (Diffeomorph.sumAssoc (I := (𝓡 d).prod (𝓡∂ 1)) (M := s.M) (M' := t.M) (M'' := u.M) (n := ∞))
        (fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl)
  zero_add a := Quotient.inductionOn' a fun s ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥A) PEmpty (𝓡 0), ?_⟩
      change (0 + UnorientedBordismGroupK.mk s) + UnorientedBordismGroupK.mk s = _
      rw [zero_add, UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]
    | succ d =>
      exact relBordantPos_of_diffeo ((Diffeomorph.sumComm (I := (𝓡 d).prod (𝓡∂ 1)) (M := PEmpty) (M' := s.M) (n := ∞)).trans
        (Diffeomorph.sumEmpty (I := (𝓡 d).prod (𝓡∂ 1)) (M := s.M) (M' := PEmpty) (n := ∞))) (fun | .inl e => e.elim | .inr _ => rfl)
  add_zero a := Quotient.inductionOn' a fun s ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥A) PEmpty (𝓡 0), ?_⟩
      change (UnorientedBordismGroupK.mk s + 0) + UnorientedBordismGroupK.mk s = _
      rw [add_zero, UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]
    | succ d =>
      exact relBordantPos_of_diffeo (Diffeomorph.sumEmpty (I := (𝓡 d).prod (𝓡∂ 1)) (M := s.M) (M' := PEmpty) (n := ∞))
        (fun | .inl _ => rfl | .inr e => e.elim)
  add_comm a b := Quotient.inductionOn₂' a b fun s t ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥A) PEmpty (𝓡 0), ?_⟩
      change (UnorientedBordismGroupK.mk s + UnorientedBordismGroupK.mk t) +
        (UnorientedBordismGroupK.mk t + UnorientedBordismGroupK.mk s) = _
      rw [add_comm (UnorientedBordismGroupK.mk t), UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]
    | succ d =>
      exact relBordantPos_of_diffeo (Diffeomorph.sumComm (I := (𝓡 d).prod (𝓡∂ 1)) (M := s.M) (M' := t.M) (n := ∞))
        (fun | .inl _ => rfl | .inr _ => rfl)
  neg_add_cancel a := add_self_eq_zero a

private def zmod2Smul (r : ZMod 2) (x : UnorientedRelBordismGroup n X A) :
    UnorientedRelBordismGroup n X A :=
  match r with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => x

/-- Every relative unoriented bordism group is a `ZMod 2`-vector space. -/
instance : Module (ZMod 2) (UnorientedRelBordismGroup n X A) where
  smul := zmod2Smul; one_smul _ := rfl; zero_smul _ := rfl
  mul_smul r s x := by change zmod2Smul (r * s) x = zmod2Smul r (zmod2Smul s x); fin_cases r <;> fin_cases s <;> rfl
  smul_zero r := by change zmod2Smul r 0 = 0; fin_cases r <;> rfl
  smul_add r x y := by change zmod2Smul r (x + y) = zmod2Smul r x + zmod2Smul r y; fin_cases r; exact (zero_add 0).symm; rfl
  add_smul r s x := by
    change zmod2Smul (r + s) x = zmod2Smul r x + zmod2Smul s x
    fin_cases r <;> fin_cases s
    exacts [(zero_add 0).symm, (zero_add x).symm, (add_zero x).symm, (add_self_eq_zero x).symm]

end UnorientedRelBordismGroup

/-! ### 3. Functoriality, Pair Homotopy Invariance, Empty & Full Subspaces -/

section FunctorialityAndHomotopy

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y} {C : Set Z}

/-- Pushforward of a relative singular `n`-manifold along a continuous map of pairs. -/
abbrev pushRelManifold : {n : ℕ} → (φ : C(X, Y)) → Set.MapsTo φ A B →
    RelSingularManifold n X A → RelSingularManifold n Y B
  | 0, φ, _, s => s.map φ.continuous
  | _ + 1, φ, hAB, s => s.map φ.continuous hAB

/-- Functorial pushforward `𝔑_n(X, A) →+ 𝔑_n(Y, B)` induced by a continuous map of pairs. -/
def relBordismMap (n : ℕ) (φ : C(X, Y)) (hAB : Set.MapsTo φ A B) :
    UnorientedRelBordismGroup n X A →+ UnorientedRelBordismGroup n Y B where
  toFun := Quotient.lift (fun s ↦ UnorientedRelBordismGroup.mk (pushRelManifold φ hAB s)) fun s₁ s₂ h ↦ Quotient.sound <| by
    cases n with
    | zero =>
      rcases h with ⟨V, hV⟩
      let φA : C(↥A, ↥B) := ⟨fun a ↦ ⟨φ a.1, hAB a.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
      refine ⟨V.map φA.continuous, ?_⟩
      have hmap := congrArg (UnorientedBordismGroup.map 0 φ) hV
      rw [map_add] at hmap
      exact hmap.trans (Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) V.M ∞) (fun _ ↦ rfl)⟩)
    | succ d => exact relBordantPos_map hAB h
  map_zero' := Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥B) PEmpty (𝓡 0), ?_⟩
      change UnorientedBordismGroupK.mk ((HausdorffSingularManifold.empty X PEmpty (𝓡 0)).map φ.continuous) + 0 = _
      rw [add_zero, zero_bordism_empty_map, zero_bordism_empty_map]
    | succ d => exact relBordantPos_of_diffeo (Diffeomorph.refl _ PEmpty ∞) (fun e ↦ e.elim)
  map_add' x y := Quotient.inductionOn₂' x y fun s t ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥B) PEmpty (𝓡 0), ?_⟩
      change UnorientedBordismGroupK.mk ((s.sum t).map φ.continuous) +
        (UnorientedBordismGroupK.mk (s.map φ.continuous) + UnorientedBordismGroupK.mk (t.map φ.continuous)) = _
      rw [zero_bordism_sum_map, UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]
    | succ d => exact relBordantPos_of_diffeo (Diffeomorph.refl _ (s.M ⊕ t.M) ∞) (fun | .inl _ => rfl | .inr _ => rfl)

lemma relBordismMap_id (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) :
    relBordismMap n (ContinuousMap.id X) (mapsTo_id A) = AddMonoidHom.id _ := by
  ext x; exact Quotient.inductionOn' x fun s ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥A) PEmpty (𝓡 0), ?_⟩
      have h1 : (UnorientedBordismGroupK.mk (s.map (ContinuousMap.id X).continuous) : UnorientedBordismGroup 0 X) = UnorientedBordismGroupK.mk s :=
        Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) s.M ∞) (fun _ ↦ rfl)⟩
      change UnorientedBordismGroupK.mk (s.map (ContinuousMap.id X).continuous) + UnorientedBordismGroupK.mk s = _
      rw [h1, UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]
    | succ d => exact relBordantPos_of_diffeo (Diffeomorph.refl _ s.M ∞) (fun _ ↦ rfl)

lemma relBordismMap_comp (n : ℕ) (ψ : C(Y, Z)) (φ : C(X, Y))
    (hBC : Set.MapsTo ψ B C) (hAB : Set.MapsTo φ A B) :
    relBordismMap n (ψ.comp φ) (hBC.comp hAB) = (relBordismMap n ψ hBC).comp (relBordismMap n φ hAB) := by
  ext x; exact Quotient.inductionOn' x fun s ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨HausdorffSingularManifold.empty (↥C) PEmpty (𝓡 0), ?_⟩
      have heq : (UnorientedBordismGroupK.mk (s.map (ψ.comp φ).continuous) : UnorientedBordismGroup 0 Z) =
          UnorientedBordismGroupK.mk ((s.map φ.continuous).map ψ.continuous) :=
        Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) s.M ∞) (fun _ ↦ rfl)⟩
      change _ + _ = _; rw [heq, UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]
    | succ d => exact relBordantPos_of_diffeo (Diffeomorph.refl _ s.M ∞) (fun _ ↦ rfl)

/-- **Pair Homotopy Invariance:** Homotopic continuous maps of pairs `(X, A) → (Y, B)` induce the
same homomorphism on `UnorientedRelBordismGroup n`. -/
theorem relBordismMap_of_pairHomotopy (n : ℕ) {φ₀ φ₁ : C(X, Y)}
    (hAB₀ : Set.MapsTo φ₀ A B) (hAB₁ : Set.MapsTo φ₁ A B)
    (H : C(Icc (0 : ℝ) 1 × X, Y))
    (hH0 : ∀ x, H (⊥, x) = φ₀ x) (hH1 : ∀ x, H (⊤, x) = φ₁ x)
    (hHAB : ∀ (t : Icc (0 : ℝ) 1) {a : X}, a ∈ A → H (t, a) ∈ B) :
    relBordismMap n φ₀ hAB₀ = relBordismMap n φ₁ hAB₁ := by
  ext x; exact Quotient.inductionOn' x fun s ↦ Quotient.sound <| by
    cases n with
    | zero =>
      have hhom : ContinuousMap.Homotopic φ₀ φ₁ := ⟨⟨H, fun x ↦ hH0 x, fun x ↦ hH1 x⟩⟩
      have heq := congrFun (congrArg DFunLike.coe (UnorientedBordismGroup.map_eq_of_homotopic 0 hhom)) (UnorientedBordismGroupK.mk s)
      refine ⟨HausdorffSingularManifold.empty (↥B) PEmpty (𝓡 0), ?_⟩
      change (UnorientedBordismGroup.map 0 φ₀ (UnorientedBordismGroupK.mk s)) +
        (UnorientedBordismGroup.map 0 φ₁ (UnorientedBordismGroupK.mk s)) = _
      rw [heq, UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]
    | succ d =>
      obtain ⟨c, hc⟩ := exists_boundaryCollar_of_compact (d := d) (W := s.M)
      have hMr : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s.M := by ext p; simp [hc]
      let gV : ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) × Icc (0 : ℝ) 1 → ↥B :=
        fun p ↦ ⟨H (p.2, s.f p.1.1), hHAB p.2 (s.mapsTo_bdy p.1.2)⟩
      have hgV : Continuous gV :=
        (H.continuous.comp (continuous_snd.prodMk ((s.hf.comp continuous_subtype_val).comp continuous_fst))).subtype_mk _
      refine ⟨↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) × Icc (0 : ℝ) 1, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, gV, hgV, c, c, cylCollarSum _, hc, hc, range_cylCollarSum_bdy _,
        fun q ↦ by change φ₀ (s.f (c.bdy q)) = H (((cylLeftCollar (𝓡 d) ∞ _).bdy q).2, s.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1); rw [hc, cylLeftCollar_bdy, hH0],
        fun q ↦ by change φ₁ (s.f (c.bdy q)) = H (((cylRightCollar (𝓡 d) ∞ _).bdy q).2, s.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1); rw [hc, cylRightCollar_bdy, hH1], ?_⟩
      let HP : Icc (0 : ℝ) 1 × (s.M ⊕ s.M) → Y := fun ⟨τ, z⟩ ↦ Sum.elim (fun p ↦ φ₀ (s.f p)) (fun p ↦ H (τ, s.f p)) z
      let HQ : Icc (0 : ℝ) 1 × (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M) × Icc (0 : ℝ) 1) → Y :=
        fun ⟨τ, q, t⟩ ↦ H (min t τ, s.f q.1)
      have hHP : Continuous HP := by
        refine continuous_iff_continuousAt.mpr fun ⟨τ, z⟩ ↦ ?_
        cases z with
        | inl p =>
          refine ((φ₀.continuous.comp s.hf).comp ((continuous_id.sumElim (continuous_const (y := p))).comp continuous_snd)).continuousAt.congr ?_
          filter_upwards [(isOpen_univ.prod isOpen_range_inl).mem_nhds ⟨trivial, p, rfl⟩] with ⟨τ', z'⟩ ⟨_, p', hp'⟩; cases hp'; rfl
        | inr p =>
          refine (H.continuous.comp (continuous_fst.prodMk (s.hf.comp (((continuous_const (y := p)).sumElim continuous_id).comp continuous_snd)))).continuousAt.congr ?_
          filter_upwards [(isOpen_univ.prod isOpen_range_inr).mem_nhds ⟨trivial, p, rfl⟩] with ⟨τ', z'⟩ ⟨_, p', hp'⟩; cases hp'; rfl
      have hHQ : Continuous HQ := H.continuous.comp (((continuous_snd.comp continuous_snd).min continuous_fst).prodMk
        ((s.hf.comp continuous_subtype_val).comp (continuous_fst.comp continuous_snd)))
      have hhom := gluedClosedClass_of_homotopy (c.sum c) (cylCollarSum _)
        (range_sum_bdy_eq c c hMr hMr) (range_cylCollarSum_bdy _)
        ((φ₀.continuous.comp s.hf).sumElim (φ₀.continuous.comp s.hf))
        ((φ₀.continuous.comp s.hf).sumElim (φ₁.continuous.comp s.hf))
        ((φ₀.continuous.comp (s.hf.comp continuous_subtype_val)).comp continuous_fst)
        (continuous_subtype_val.comp hgV)
        (fun | .inl q => by change φ₀ (s.f (c.bdy q)) = φ₀ (s.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1); rw [hc, cylLeftCollar_bdy]
             | .inr q => by change φ₀ (s.f (c.bdy q)) = φ₀ (s.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1); rw [hc, cylRightCollar_bdy])
        (fun | .inl q => by change φ₀ (s.f (c.bdy q)) = H (((cylLeftCollar (𝓡 d) ∞ _).bdy q).2, s.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1); rw [hc, cylLeftCollar_bdy, hH0]
             | .inr q => by change φ₁ (s.f (c.bdy q)) = H (((cylRightCollar (𝓡 d) ∞ _).bdy q).2, s.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1); rw [hc, cylRightCollar_bdy, hH1])
        HP HQ hHP hHQ (fun | .inl _ => rfl | .inr p => hH0 (s.f p)) (fun | .inl _ => rfl | .inr p => hH1 (s.f p))
        (fun ⟨q, t⟩ => by change H (min t ⊥, s.f q.1) = φ₀ (s.f q.1); rw [min_eq_right bot_le, hH0])
        (fun ⟨q, t⟩ => by change H (min t ⊤, s.f q.1) = H (t, s.f q.1); rw [min_eq_left le_top])
        (fun τ q => by
          cases q with
          | inl q => change φ₀ (s.f (c.bdy q)) = H (min ((cylLeftCollar (𝓡 d) ∞ _).bdy q).2 τ, s.f ((cylLeftCollar (𝓡 d) ∞ _).bdy q).1.1); rw [hc, cylLeftCollar_bdy, min_eq_left bot_le, hH0]
          | inr q => change H (τ, s.f (c.bdy q)) = H (min ((cylRightCollar (𝓡 d) ∞ _).bdy q).2 τ, s.f ((cylRightCollar (𝓡 d) ∞ _).bdy q).1.1); rw [hc, cylRightCollar_bdy, min_eq_right le_top])
      rw [← hhom]
      exact (gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) fun z ↦ Quotient.inductionOn' z fun
        | .inl _ => rfl | .inr p => by change φ₀ (s.f (c.bdy p.1)) = φ₀ (s.f p.1.1); rw [hc]).trans
        (cylinder_double_nullBordant c hMr (φ₀ ∘ s.f) (φ₀.continuous.comp s.hf))

private def emptyBdyLiftDiffeo {d : ℕ} {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
    (h₁ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₁ = ∅) (h₂ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₂ = ∅)
    (φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) M₁ M₂ ∞) :
    Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1)) (EmptyBdyClosed d M₁ h₁) (EmptyBdyClosed d M₂ h₂) ∞ where
  toEquiv := { toFun := fun p ↦ ⟨φ p.val⟩, invFun := fun r ↦ ⟨φ.symm r.val⟩
               left_inv := fun _ ↦ EmptyBdyClosed.ext (φ.symm_apply_apply _)
               right_inv := fun _ ↦ EmptyBdyClosed.ext (φ.apply_symm_apply _) }
  contMDiff_toFun := EmptyBdyClosed.contMDiff_to_iff.mpr (φ.contMDiff.comp (EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_id (I := (𝓡 d).prod (𝓡∂ 1)))))
  contMDiff_invFun := EmptyBdyClosed.contMDiff_to_iff.mpr (φ.symm.contMDiff.comp (EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_id (I := (𝓡 d).prod (𝓡∂ 1)))))

private def emptyBdySumDiffeo {d : ℕ} {M₁ M₂ : Type}
    [TopologicalSpace M₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₁] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M₂] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M₂]
    (h₁ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₁ = ∅) (h₂ : ((𝓡 d).prod (𝓡∂ 1)).boundary M₂ = ∅)
    (h₁₂ : ((𝓡 d).prod (𝓡∂ 1)).boundary (M₁ ⊕ M₂) = ∅) :
    Diffeomorph (𝓡 (d + 1)) (𝓡 (d + 1))
      (EmptyBdyClosed d (M₁ ⊕ M₂) h₁₂) (EmptyBdyClosed d M₁ h₁ ⊕ EmptyBdyClosed d M₂ h₂) ∞ where
  toEquiv :=
    { toFun := Sum.elim (Sum.inl ∘ EmptyBdyClosed.mk) (Sum.inr ∘ EmptyBdyClosed.mk) ∘ EmptyBdyClosed.val
      invFun := EmptyBdyClosed.mk ∘ Sum.elim (Sum.inl ∘ EmptyBdyClosed.val) (Sum.inr ∘ EmptyBdyClosed.val)
      left_inv := fun | ⟨.inl _⟩ => rfl | ⟨.inr _⟩ => rfl
      right_inv := fun | .inl ⟨_⟩ => rfl | .inr ⟨_⟩ => rfl }
  contMDiff_toFun := EmptyBdyClosed.contMDiff_from_iff.mpr
    ((ContMDiff.inl.comp (EmptyBdyClosed.contMDiff_to_iff.mpr contMDiff_id)).sumElim
      (ContMDiff.inr.comp (EmptyBdyClosed.contMDiff_to_iff.mpr contMDiff_id)))
  contMDiff_invFun := EmptyBdyClosed.contMDiff_to_iff.mpr
    ((ContMDiff.inl.comp (EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_id (I := (𝓡 d).prod (𝓡∂ 1))))).sumElim
      (ContMDiff.inr.comp (EmptyBdyClosed.contMDiff_from_iff.mpr (contMDiff_id (I := (𝓡 d).prod (𝓡∂ 1))))))

/-- Relative bordism of `(X, ∅)` recovers absolute bordism: `𝔑_n(X, ∅) ≃+ 𝔑_n(X)`. -/
def relBordismEmptyEquiv (n : ℕ) (X : Type) [TopologicalSpace X] :
    UnorientedRelBordismGroup n X ∅ ≃+ UnorientedBordismGroup n X := by
  cases n with
  | zero =>
    refine AddEquiv.ofBijective ({
        toFun := Quotient.lift UnorientedBordismGroupK.mk fun s₁ s₂ ⟨V, hV⟩ ↦ by
          have : IsEmpty V.M := ⟨fun v ↦ (V.f v).2⟩
          have h0 : (UnorientedBordismGroupK.mk (V.map continuous_subtype_val) : UnorientedBordismGroup 0 X) = 0 :=
            Quotient.sound ⟨SmoothBordism.ofDiffeomorph
              { toEquiv := Equiv.equivOfIsEmpty V.M PEmpty
                contMDiff_toFun := fun v ↦ (IsEmpty.false v).elim
                contMDiff_invFun := fun e ↦ e.elim } (fun v ↦ (IsEmpty.false v).elim)⟩
          rw [h0] at hV
          calc (UnorientedBordismGroupK.mk s₁ : UnorientedBordismGroup 0 X) = UnorientedBordismGroupK.mk s₁ + 0 := (add_zero _).symm
            _ = (UnorientedBordismGroupK.mk s₁ + UnorientedBordismGroupK.mk s₂) + UnorientedBordismGroupK.mk s₂ := by
                rw [add_assoc, UnorientedBordismGroupK.add_self_eq_zero]
            _ = UnorientedBordismGroupK.mk s₂ := by rw [hV, zero_add]
        map_zero' := rfl
        map_add' := fun a b ↦ Quotient.inductionOn₂' a b fun _ _ ↦ rfl } :
        UnorientedRelBordismGroup 0 X ∅ →+ UnorientedBordismGroup 0 X)
      ⟨fun a b hab ↦ Quotient.inductionOn₂' a b (fun s₁ s₂ h ↦ Quotient.sound
        ⟨HausdorffSingularManifold.empty (↥(∅ : Set X)) PEmpty (𝓡 0), by
          change (UnorientedBordismGroupK.mk s₁ : UnorientedBordismGroup 0 X) = UnorientedBordismGroupK.mk s₂ at h
          rw [h, UnorientedBordismGroupK.add_self_eq_zero, zero_bordism_empty_map]⟩) hab,
       fun y ↦ Quotient.inductionOn' y fun s ↦ ⟨UnorientedRelBordismGroup.mk s, rfl⟩⟩
  | succ d =>
    have hbdyE : ∀ s : RelSingularManifoldPos d X ∅, ((𝓡 d).prod (𝓡∂ 1)).boundary s.M = ∅ :=
      fun s ↦ eq_empty_iff_forall_notMem.mpr fun p hp ↦ s.mapsTo_bdy hp
    let toClosed : RelSingularManifoldPos d X ∅ → HausdorffSingularManifold.{0} X ∞ (𝓡 (d + 1)) := fun s ↦
      { M := EmptyBdyClosed d s.M (hbdyE s), f := fun p ↦ s.f p.val, hf := s.hf.comp EmptyBdyClosed.toHomeomorph.continuous }
    let fromClosed : HausdorffSingularManifold.{0} X ∞ (𝓡 (d + 1)) → RelSingularManifoldPos d X ∅ := fun s ↦
      { M := ClosedAsHalf d s.M, f := fun p ↦ s.f p.val, hf := s.hf.comp ClosedAsHalf.toHomeomorph.continuous
        mapsTo_bdy := by rw [ClosedAsHalf.boundary_eq_empty]; exact mapsTo_empty _ _ }
    let toHom : UnorientedRelBordismGroup (d + 1) X ∅ →+ UnorientedBordismGroup (d + 1) X :=
      { toFun := Quotient.lift (fun s ↦ UnorientedBordismGroupK.mk (toClosed s)) fun s₁ s₂ h ↦ by
          rcases h with ⟨V, _, _, _, _, _, g, _, c₁, c₂, cV, h₁, h₂, hV, _, _, hzero⟩
          have hVe : IsEmpty V := ⟨fun v ↦ (g v).2⟩
          have h1e : IsEmpty (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₁.M)) := ⟨fun q ↦ s₁.mapsTo_bdy q.2⟩
          have h2e : IsEmpty (↥(((𝓡 d).prod (𝓡∂ 1)).boundary s₂.M)) := ⟨fun q ↦ s₂.mapsTo_bdy q.2⟩
          have hsum : (UnorientedBordismGroupK.mk (toClosed s₁) : UnorientedBordismGroup (d + 1) X) +
              UnorientedBordismGroupK.mk (toClosed s₂) = 0 := by
            rw [← hzero]
            let D := fullGluingData (c₁.sum c₂) cV (range_sum_bdy_eq c₁ c₂ (by ext p; simp [h₁, hbdyE s₁]) (by ext p; simp [h₂, hbdyE s₂])) hV
            let φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (s₁.M ⊕ s₂.M) D.GluedManifold ∞ :=
              { toEquiv :=
                  { toFun := D.ι₁
                    invFun := D.liftMap id (fun v ↦ (hVe.false v).elim) (fun | .inl q => (h1e.false q).elim | .inr q => (h2e.false q).elim)
                    left_inv := fun _ ↦ rfl
                    right_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr v => (hVe.false v).elim }
                contMDiff_toFun := fun x ↦ contMDiffAt_ι₁ D fun ⟨q, _⟩ ↦ by rcases q with q | q; exact (h1e.false q).elim; exact (h2e.false q).elim
                contMDiff_invFun := fun z ↦ by
                  rcases Quotient.exists_rep z with ⟨x | v, rfl⟩
                  · exact contMDiffAt_of_comp_ι₁ D (fun ⟨q, _⟩ ↦ by rcases q with q | q; exact (h1e.false q).elim; exact (h2e.false q).elim) contMDiff_id.contMDiffAt
                  · exact (hVe.false v).elim }
            let ψ := (emptyBdySumDiffeo (hbdyE s₁) (hbdyE s₂) (hbdyE (s₁.sum s₂))).symm.trans
              (emptyBdyLiftDiffeo (hbdyE (s₁.sum s₂)) (boundary_fullGluingData _ _ _ _) φ)
            exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph ψ fun | .inl ⟨_⟩ => rfl | .inr ⟨_⟩ => rfl⟩
          calc UnorientedBordismGroupK.mk (toClosed s₁) = UnorientedBordismGroupK.mk (toClosed s₁) + 0 := (add_zero _).symm
            _ = (UnorientedBordismGroupK.mk (toClosed s₁) + UnorientedBordismGroupK.mk (toClosed s₂)) + UnorientedBordismGroupK.mk (toClosed s₂) := by
                rw [add_assoc, UnorientedBordismGroupK.add_self_eq_zero]
            _ = UnorientedBordismGroupK.mk (toClosed s₂) := by rw [hsum, zero_add]
        map_zero' := by
          have : IsEmpty (toClosed (UnorientedRelBordismGroup.emptyRel (d + 1) X ∅)).M := ⟨fun p ↦ p.val.elim⟩
          exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph
            { toEquiv := Equiv.equivOfIsEmpty _ PEmpty
              contMDiff_toFun := fun p ↦ p.val.elim, contMDiff_invFun := fun e ↦ e.elim } (fun p ↦ p.val.elim)⟩
        map_add' := fun a b ↦ Quotient.inductionOn₂' a b fun s₁ s₂ ↦ Quotient.sound ⟨SmoothBordism.ofDiffeomorph
          (emptyBdySumDiffeo (hbdyE s₁) (hbdyE s₂) (hbdyE (s₁.sum s₂))) (fun | ⟨.inl _⟩ => rfl | ⟨.inr _⟩ => rfl)⟩ }
    refine AddEquiv.ofBijective toHom ⟨?_, ?_⟩
    · intro a b hab; refine Quotient.inductionOn₂' a b (fun s₁ s₂ h ↦ Quotient.sound ?_) hab
      have hsum0 : (UnorientedBordismGroupK.mk (toClosed s₁) : UnorientedBordismGroup (d + 1) X) +
          UnorientedBordismGroupK.mk (toClosed s₂) = 0 := by
        change UnorientedBordismGroupK.mk (toClosed s₁) = UnorientedBordismGroupK.mk (toClosed s₂) at h
        rw [h, UnorientedBordismGroupK.add_self_eq_zero]
      refine relBordantPos_mk (V := PEmpty) (N₁ := PEmpty) (N₂ := PEmpty) PEmpty.elim continuous_of_discreteTopology
        BoundaryCollar.empty BoundaryCollar.empty (BoundaryCollar.empty (I := 𝓡 d) (k := ∞))
        (by rw [hbdyE]; ext p; simp) (by rw [hbdyE]; ext p; simp) (by ext e; exact e.elim)
        (fun e ↦ e.elim) (fun e ↦ e.elim) ?_
      rw [← hsum0]
      let D := fullGluingData ((BoundaryCollar.empty (I := 𝓡 d) (k := ∞) (M := PEmpty) (W := s₁.M)).sum
          (BoundaryCollar.empty (I := 𝓡 d) (k := ∞) (M := PEmpty) (W := s₂.M)))
        (BoundaryCollar.empty (I := 𝓡 d) (k := ∞) (M := PEmpty ⊕ PEmpty) (W := PEmpty))
        (range_sum_bdy_eq _ _ (by rw [hbdyE]; ext p; simp) (by rw [hbdyE]; ext p; simp)) (by ext e; exact e.elim)
      let φ : Diffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) D.GluedManifold (s₁.M ⊕ s₂.M) ∞ :=
        { toEquiv :=
            { toFun := D.liftMap id (fun e ↦ e.elim) (fun | .inl e => e.elim | .inr e => e.elim)
              invFun := D.ι₁
              left_inv := fun z ↦ Quotient.inductionOn' z fun | .inl _ => rfl | .inr e => e.elim
              right_inv := fun _ ↦ rfl }
          contMDiff_toFun := fun z ↦ by
            rcases Quotient.exists_rep z with ⟨x | e, rfl⟩
            · exact contMDiffAt_of_comp_ι₁ D (fun ⟨q, _⟩ ↦ by rcases q with e | e <;> exact e.elim) contMDiff_id.contMDiffAt
            · exact e.elim
          contMDiff_invFun := fun x ↦ contMDiffAt_ι₁ D fun ⟨q, _⟩ ↦ by rcases q with e | e <;> exact e.elim }
      let ψ := (emptyBdyLiftDiffeo (boundary_fullGluingData _ _ _ _) (hbdyE (s₁.sum s₂)) φ).trans
        (emptyBdySumDiffeo (hbdyE s₁) (hbdyE s₂) (hbdyE (s₁.sum s₂)))
      exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph ψ fun ⟨z⟩ ↦ Quotient.inductionOn' z fun
        | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr e => e.elim⟩
    · intro y; refine Quotient.inductionOn' y fun s ↦ ⟨UnorientedRelBordismGroup.mk (fromClosed s), ?_⟩
      exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph (ClosedAsHalf.equivSelf (d := d) (M := s.M)) (fun _ ↦ rfl)⟩

/-- Relative bordism of `(X, X)` vanishes in every dimension. -/
theorem subsingleton_relBordism_univ (n : ℕ) (X : Type) [TopologicalSpace X] :
    Subsingleton (UnorientedRelBordismGroup n X Set.univ) := by
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ x : UnorientedRelBordismGroup n X Set.univ, x = 0 by rw [h0 a, h0 b]
  intro x; refine Quotient.inductionOn' x fun s ↦ Quotient.sound <| by
    cases n with
    | zero =>
      refine ⟨s.map (continuous_id.subtype_mk fun _ ↦ mem_univ _), ?_⟩
      change UnorientedBordismGroupK.mk s + 0 = _; rw [add_zero]
      exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 0) s.M ∞) (fun _ ↦ rfl)⟩
    | succ d =>
      obtain ⟨c, hc⟩ := exists_boundaryCollar_of_compact (d := d) (W := s.M)
      have hMr : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s.M := by ext p; simp [hc]
      have hEr : Set.range (BoundaryCollar.empty (I := 𝓡 d) (k := ∞) (M := PEmpty) (W := PEmpty)).bdy =
          ((𝓡 d).prod (𝓡∂ 1)).boundary PEmpty := by ext e; exact e.elim
      let φE := Diffeomorph.sumEmpty (I := 𝓡 d) (M := ↥(((𝓡 d).prod (𝓡∂ 1)).boundary s.M)) (M' := PEmpty) (n := ∞)
      let ΦE := Diffeomorph.sumEmpty (I := (𝓡 d).prod (𝓡∂ 1)) (M := s.M) (M' := PEmpty) (n := ∞)
      have hVr : Set.range (c.preComp φE).bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary s.M :=
        (range_preComp_bdy c φE).trans hMr
      refine relBordantPos_mk (V := s.M) (fun p ↦ ⟨s.f p, mem_univ _⟩) (s.hf.subtype_mk _)
        c BoundaryCollar.empty (c.preComp φE) hMr hEr hVr (fun _ ↦ rfl) (fun e ↦ e.elim) ?_
      refine (gluedClosedClass_eq_of_diffeo (Diffeomorph.refl _ _ _) (fun z ↦ Quotient.inductionOn' z fun
        | .inl _ => rfl | .inr _ => rfl)).trans ((gluedClosedClass_reparam_left φE.symm ΦE (c.sum BoundaryCollar.empty)
        (c.preComp φE) (range_sum_bdy_eq c BoundaryCollar.empty hMr hEr) hVr c c hMr hMr
        (fun _ ↦ rfl) (fun _ ↦ rfl) (Sum.elim s.f PEmpty.elim) s.f s.f
        (s.hf.sumElim continuous_of_discreteTopology) s.hf s.hf
        (fun | .inl _ => rfl | .inr e => e.elim) (fun _ ↦ rfl)
        (fun | .inl _ => rfl | .inr e => e.elim)).trans (double_nullBordant_anyCollars c c hMr hMr rfl s.f s.hf))

/-- Non-vacuity witness: `UnorientedRelBordismGroup 0 PUnit ∅` is nontrivial (the point class is nonzero). -/
theorem nontrivial_relBordism_zero_punit_empty :
    Nontrivial (UnorientedRelBordismGroup 0 PUnit ∅) := by
  have : Nontrivial (UnorientedBordismGroup 0 PUnit) :=
    ⟨⟨UnorientedBordismGroupK.mk pointSingularManifold, 0, point_ne_zero⟩⟩
  exact (relBordismEmptyEquiv 0 PUnit).symm.injective.nontrivial

end FunctorialityAndHomotopy

end SymmetryPhysics.Topology.GeometricBordism
