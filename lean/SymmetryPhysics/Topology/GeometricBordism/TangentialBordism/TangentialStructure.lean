/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Instances.Matrix
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomNormEquiv

/-!
# General Tangential Structures, Their Thom Spaces, and `O` / `SO` Structures

This module defines tangential structures in full generality over real Grassmannians `Gr_k(ℝ^N)`,
constructs their Thom spaces and stabilization suspension equivalences once for all structures,
and instantiates the unoriented (`O`) and oriented (`SO`) tangential structures:

1. **General `TangentialStructure k N`:** a Hausdorff classifying space `B` with a continuous map
   `map : C(B, Grassmannian k N)`, pullback tautological bundle `θ.tautBundle`, continuous fiber
   norm `θ.continuous_norm`, Thom space `Mθ θ`, basepoint `mthetaBase θ`, and pointed canonical
   map `θ.thomMap : C(Mθ θ, MO k N)`.
2. **Morphisms and normal structures:** `TangentialHom θ₁ θ₂` inducing pointed Thom maps
   `f.thomMap : C(Mθ θ₁, Mθ θ₂)`, and `NormalThetaStructure θ gaussMap` lifting a continuous normal
   Gauss map `M → Gr_k(ℝ^N)` to `θ.B`.
3. **Stabilization:** `θ.stabilize : TangentialStructure (k + 1) (N + 1)` via `P ↦ P ⊕ 1`, with
   canonical suspension homeomorphism `Mθ θ.stabilize ≃ₜ ReducedSuspension (Mθ θ) (mthetaBase θ)`.
4. **Stiefel manifolds, `O(k)` / `SO(k)`, and `OrientedGrassmannian k N`:** compact Hausdorff
   Stiefel manifold `Stiefel k N`, `unorientedStructure k N` (`Mθ ≃ₜ MO k N`), and
   `orientedStructure k N` via `OrientedGrassmannian k N = Stiefel k N / SO(k)`, with witness
   `OrientedGrassmannian 1 (n + 1) ≃ₜ SmoothSphere n`.
-/

noncomputable section

open Matrix Set Metric FiberBundle Topology
open scoped Manifold

namespace SymmetryPhysics.Topology.GeometricBordism.Tangential

open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Compact Group Quotients and General Tangential Structures -/

/-- A continuous action of a compact group on a Hausdorff space is proper. -/
lemma properSMul_of_compactSpace {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace X] [CompactSpace G] [T2Space X]
    [ContinuousSMul G X] : ProperSMul G X := by
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨inferInstance, fun 𝒰 _ _ _ => ?_⟩
  obtain ⟨g, -, hg⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map Prod.fst) (by simp)
  exact ⟨g, hg⟩

/-- A tangential structure of rank `k` in ambient dimension `N`: a Hausdorff classifying space `B`
equipped with a continuous classifying map `map : B → Gr_k(ℝ^N)`. -/
structure TangentialStructure (k N : ℕ) where
  B : Type
  [topB : TopologicalSpace B]
  [t2B : T2Space B]
  map : C(B, Grassmannian k N)

attribute [instance] TangentialStructure.topB TangentialStructure.t2B

namespace TangentialStructure

/-- Pullback of the tautological `k`-plane bundle along `θ.map`. -/
abbrev tautBundle {k N : ℕ} (θ : TangentialStructure k N) : θ.B → Type :=
  Bundle.Pullback θ.map (TautFiber k N)

instance instNormedAddCommGroupTautBundle {k N : ℕ} (θ : TangentialStructure k N) (b : θ.B) :
    NormedAddCommGroup (θ.tautBundle b) :=
  inferInstanceAs (NormedAddCommGroup (TautFiber k N (θ.map b)))

instance instInnerProductSpaceTautBundle {k N : ℕ} (θ : TangentialStructure k N) (b : θ.B) :
    InnerProductSpace ℝ (θ.tautBundle b) :=
  inferInstanceAs (InnerProductSpace ℝ (TautFiber k N (θ.map b)))

/-- The pullback tautological bundle `θ.tautBundle` has a continuous fiber norm. -/
lemma continuous_norm {k N : ℕ} (θ : TangentialStructure k N) :
    Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle => ‖p.2‖) :=
  continuous_pullback_norm θ.map (continuous_tautFiber_norm k N)

/-- The Thom space `Mθ = Th(θ.tautBundle)` of a tangential structure `θ`. -/
abbrev Mθ {k N : ℕ} (θ : TangentialStructure k N) : Type :=
  ThomSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle

/-- Canonical basepoint `∞ ∈ Mθ`. -/
def mthetaBase {k N : ℕ} (θ : TangentialStructure k N) : Mθ θ :=
  thomBasepoint (EuclideanSpace ℝ (Fin k)) θ.tautBundle

/-- Canonical continuous pointed Thom map `Mθ → MO(k, N)` induced by `θ.map`. -/
def thomMap {k N : ℕ} (θ : TangentialStructure k N) : C(Mθ θ, MO k N) :=
  ⟨Thom.thomMap (Bundle.Pullback.lift θ.map) (fun _ => rfl),
    continuous_thomMap (Bundle.Pullback.lift θ.map)
      (Pullback.continuous_lift _ _ θ.map) (fun _ => rfl)⟩

@[simp] lemma thomMap_basepoint {k N : ℕ} (θ : TangentialStructure k N) :
    θ.thomMap (mthetaBase θ) = thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := rfl

end TangentialStructure

/-- Exported Thom space notation `Mθ θ` and basepoint `mthetaBase θ`. -/
abbrev Mθ {k N : ℕ} (θ : TangentialStructure k N) : Type := θ.Mθ
abbrev mthetaBase {k N : ℕ} (θ : TangentialStructure k N) : Mθ θ := θ.mthetaBase

/-! ### 2. Morphisms of Tangential Structures and Normal `θ`-Structures -/

/-- A morphism `θ₁ → θ₂` of tangential structures over `Gr_k(ℝ^N)`: a continuous map between
classifying spaces commuting with the classifying maps to `Gr_k(ℝ^N)`. -/
structure TangentialHom {k N : ℕ} (θ₁ θ₂ : TangentialStructure k N) where
  toFun : C(θ₁.B, θ₂.B)
  map_comp : ∀ b : θ₁.B, θ₂.map (toFun b) = θ₁.map b

namespace TangentialHom

/-- Identity morphism on a tangential structure. -/
def id {k N : ℕ} (θ : TangentialStructure k N) : TangentialHom θ θ where
  toFun := ContinuousMap.id θ.B
  map_comp _ := rfl

/-- Composition of morphisms of tangential structures. -/
def comp {k N : ℕ} {θ₁ θ₂ θ₃ : TangentialStructure k N}
    (g : TangentialHom θ₂ θ₃) (f : TangentialHom θ₁ θ₂) : TangentialHom θ₁ θ₃ where
  toFun := g.toFun.comp f.toFun
  map_comp b := (g.map_comp (f.toFun b)).trans (f.map_comp b)

/-- Fiberwise isometric total-space lift `θ₁.tautBundle → θ₂.tautBundle` induced by `f`. -/
def liftTotal {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N} (f : TangentialHom θ₁ θ₂) :
    Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ₁.tautBundle →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ₂.tautBundle :=
  fun p => Bundle.TotalSpace.mk (f.toFun p.1)
    (cast (congrArg (TautFiber k N) (f.map_comp p.1).symm) p.2)

lemma pull_liftTotal {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N} (f : TangentialHom θ₁ θ₂)
    (p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ₁.tautBundle) :
    Bundle.Pullback.lift θ₂.map (f.liftTotal p) = Bundle.Pullback.lift θ₁.map p := by
  rcases p with ⟨b, v⟩
  exact Bundle.TotalSpace.ext (f.map_comp b) ((cast_heq _ _).trans HEq.rfl)

private lemma norm_cast_tautFiber {k N : ℕ} {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂)
    (v : TautFiber k N P₁) : ‖cast (congrArg (TautFiber k N) h) v‖ = ‖v‖ := by
  subst h; rfl

lemma norm_liftTotal {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N} (f : TangentialHom θ₁ θ₂)
    (p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ₁.tautBundle) :
    ‖(f.liftTotal p).2‖ = ‖p.2‖ :=
  norm_cast_tautFiber (f.map_comp p.1).symm p.2

lemma continuous_liftTotal {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N} (f : TangentialHom θ₁ θ₂) :
    Continuous f.liftTotal := by
  rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k))
    (TautFiber k N) θ₂.map).continuous_iff]
  refine (f.toFun.continuous.comp (Pullback.continuous_proj _ _ θ₁.map)).prodMk ?_
  have heq : (fun p => Bundle.Pullback.lift θ₂.map (f.liftTotal p)) =
      Bundle.Pullback.lift θ₁.map := funext f.pull_liftTotal
  change Continuous (fun p => Bundle.Pullback.lift θ₂.map (f.liftTotal p))
  rw [heq]; exact Pullback.continuous_lift _ _ θ₁.map

/-- Induced continuous pointed map `Mθ θ₁ → Mθ θ₂` between Thom spaces. -/
def thomMap {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N} (f : TangentialHom θ₁ θ₂) :
    C(Mθ θ₁, Mθ θ₂) :=
  ⟨Thom.thomMap f.liftTotal f.norm_liftTotal,
    continuous_thomMap f.liftTotal f.continuous_liftTotal f.norm_liftTotal⟩

@[simp] lemma thomMap_basepoint {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N}
    (f : TangentialHom θ₁ θ₂) : f.thomMap (mthetaBase θ₁) = mthetaBase θ₂ := rfl

lemma thomMap_comp_canonical {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N}
    (f : TangentialHom θ₁ θ₂) : θ₂.thomMap.comp f.thomMap = θ₁.thomMap := by
  ext x; induction x using Quotient.inductionOn with
  | h o => cases o with | inr _ => rfl | inl p => exact congrArg thomMk (Subtype.ext (f.pull_liftTotal p.1))

lemma thomMap_id {k N : ℕ} (θ : TangentialStructure k N) :
    (TangentialHom.id θ).thomMap = ContinuousMap.id (Mθ θ) := by
  ext x; induction x using Quotient.inductionOn with | h o => cases o <;> rfl

lemma thomMap_comp {k N : ℕ} {θ₁ θ₂ θ₃ : TangentialStructure k N}
    (g : TangentialHom θ₂ θ₃) (f : TangentialHom θ₁ θ₂) :
    (g.comp f).thomMap = g.thomMap.comp f.thomMap := by
  ext x; induction x using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => rfl
    | inl p => exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl
        ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm)))

end TangentialHom

/-- A tangential `θ`-structure on a rank-`k` normal bundle with continuous Gauss map
`gaussMap : C(M, Gr_k(ℝ^N))`: a continuous lift `lift : C(M, θ.B)` satisfying `θ.map ∘ lift = gaussMap`. -/
structure NormalThetaStructure {k N : ℕ} (θ : TangentialStructure k N)
    {M : Type*} [TopologicalSpace M] (gaussMap : C(M, Grassmannian k N)) where
  lift : C(M, θ.B)
  map_lift : ∀ x : M, θ.map (lift x) = gaussMap x

/-- Push forward a normal `θ₁`-structure along a morphism `f : TangentialHom θ₁ θ₂`. -/
def NormalThetaStructure.map {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N}
    {M : Type*} [TopologicalSpace M] {gaussMap : C(M, Grassmannian k N)}
    (f : TangentialHom θ₁ θ₂) (s : NormalThetaStructure θ₁ gaussMap) :
    NormalThetaStructure θ₂ gaussMap where
  lift := f.toFun.comp s.lift
  map_lift x := (f.map_comp (s.lift x)).trans (s.map_lift x)

/-! ### 3. Stabilization and Suspension Comparison `Mθ(θ.stabilize) ≃ₜ Σ Mθ(θ)` -/

/-- Block-diagonal projector stabilization `P ↦ P ⊕ 1 : Gr_k(ℝ^N) → Gr_{k+1}(ℝ^{N+1})`. -/
def stabilizeGr {k N : ℕ} (P : Grassmannian k N) : Grassmannian (k + 1) (N + 1) :=
  let Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j)
      (fun i' => Fin.lastCases 0 (fun j' => P.1 i' j') j) i
  have hQ_cast : ∀ (i j : Fin N), Q i.castSucc j.castSucc = P.1 i j := fun i j => by simp [Q]
  have hQ_ll : Q (Fin.last N) (Fin.last N) = 1 := by simp [Q]
  have hQ_lc : ∀ j : Fin N, Q (Fin.last N) j.castSucc = 0 := fun j => by simp [Q]
  have hQ_cl : ∀ i : Fin N, Q i.castSucc (Fin.last N) = 0 := fun i => by simp [Q]
  ⟨Q, ⟨by
    ext i j; refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [hQ_ll]
    · simp [hQ_lc, hQ_cl]
    · simp [hQ_lc, hQ_cl]
    · simpa [hQ_cast] using congrFun (congrFun P.2.1 i') j',
   by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [hQ_lc, hQ_ll]
    · simp [hQ_lc, hQ_ll]
    · simp [hQ_cl, hQ_ll]
    · simp only [hQ_cast, hQ_cl, hQ_lc, mul_zero, add_zero]
      exact congrFun (congrFun P.2.2.1 i') j',
   by
    rw [Matrix.trace, Fin.sum_univ_castSucc]
    simp only [Matrix.diag_apply, hQ_cast, hQ_ll, Nat.cast_add, Nat.cast_one]
    exact congrArg (· + 1) P.2.2.2⟩⟩

/-- Continuous stabilization map `Gr_k(ℝ^N) → Gr_{k+1}(ℝ^{N+1})`. -/
def stabilizeGrMap (k N : ℕ) : C(Grassmannian k N, Grassmannian (k + 1) (N + 1)) where
  toFun := stabilizeGr
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.lastCases_last]; exact continuous_const
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact continuous_const
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]; exact continuous_const
    · simp only [Fin.lastCases_castSucc]
      exact (continuous_apply j').comp ((continuous_apply i').comp continuous_grassmannian_val)

/-- Stabilized tangential structure `θ ⊕ ℝ : B → Gr_{k+1}(ℝ^{N+1})`. -/
def TangentialStructure.stabilize {k N : ℕ} (θ : TangentialStructure k N) :
    TangentialStructure (k + 1) (N + 1) where
  B := θ.B
  map := (stabilizeGrMap k N).comp θ.map

private lemma stabilizeGr_mulVec_iff {k N : ℕ} (P : Grassmannian k N)
    (w : EuclideanSpace ℝ (Fin (N + 1))) :
    (stabilizeGr P).1 *ᵥ w = w ↔
      P.1 *ᵥ (fun i : Fin N => w i.castSucc) = (fun i : Fin N => w i.castSucc) := by
  constructor
  · intro hw; funext i
    have hi := congrFun hw i.castSucc
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at hi
    simpa [stabilizeGr, Matrix.mulVec, dotProduct] using hi
  · intro hv; funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [stabilizeGr]
    · simpa [stabilizeGr, Matrix.mulVec, dotProduct] using congrFun hv i'

/-- Norm-preserving total-space homeomorphism identifying `θ.stabilize.tautBundle` with the
Euclidean (`L²`) direct sum `θ.tautBundle ⊕₂ ℝ`. -/
def TangentialStructure.stabilizeTotalHomeomorph {k N : ℕ} (θ : TangentialStructure k N) :
    Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1))) θ.stabilize.tautBundle ≃ₜ
      Bundle.TotalSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
        (fun b => WithLp 2 (θ.tautBundle b × Bundle.Trivial θ.B ℝ b)) := by
  let splitVec : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin N) := fun w =>
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => w i.castSucc)
  let snocVec : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin (N + 1)) := fun v t =>
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm (Fin.snoc (fun i => v i) t)
  let fwd : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1))) θ.stabilize.tautBundle →
      Bundle.TotalSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
        (fun b => WithLp 2 (θ.tautBundle b × Bundle.Trivial θ.B ℝ b)) := fun p =>
    let v : θ.tautBundle p.1 := ⟨splitVec p.2.1, (stabilizeGr_mulVec_iff (θ.map p.1) p.2.1).mp p.2.2⟩
    Bundle.TotalSpace.mk' (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ)) p.1
      (WithLp.toLp 2 (v, (p.2.1 (Fin.last N) : Bundle.Trivial θ.B ℝ p.1)))
  let bwd : Bundle.TotalSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
        (fun b => WithLp 2 (θ.tautBundle b × Bundle.Trivial θ.B ℝ b)) →
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1))) θ.stabilize.tautBundle := fun q =>
    let pair := @WithLp.ofLp 2 (θ.tautBundle q.1 × Bundle.Trivial θ.B ℝ q.1) q.2
    let w : θ.stabilize.tautBundle q.1 :=
      ⟨snocVec pair.1.1 pair.2,
        (stabilizeGr_mulVec_iff (θ.map q.1) (snocVec pair.1.1 pair.2)).mpr (by
          have hcast : (fun i : Fin N => (snocVec pair.1.1 pair.2) i.castSucc) = pair.1.1 := by
            funext i; simp [snocVec]
          rw [hcast]; exact pair.1.2)⟩
    Bundle.TotalSpace.mk q.1 w
  refine
    { toFun := fwd, invFun := bwd
      left_inv := fun ⟨b, w⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq <| Subtype.ext <| PiLp.ext fun i =>
        Fin.lastCases (by simp [fwd, bwd, snocVec]) (fun i' => by simp [fwd, bwd, snocVec, splitVec]) i)
      right_inv := fun ⟨b, u⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq <| by
        let pair := @WithLp.ofLp 2 (θ.tautBundle b × Bundle.Trivial θ.B ℝ b) u
        have hv : splitVec (snocVec pair.1.1 pair.2) = pair.1.1 :=
          PiLp.ext fun i => by simp [splitVec, snocVec]
        have ht : (snocVec pair.1.1 pair.2) (Fin.last N) = pair.2 := by simp [snocVec]
        exact congrArg (WithLp.toLp 2) (Prod.ext (Subtype.ext hv) ht))
      continuous_toFun := by
        rw [withLpProdTotalHomeomorph.isInducing.continuous_iff]
        rw [(FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin k)) θ.tautBundle ℝ
          (Bundle.Trivial θ.B ℝ)).continuous_iff]
        have hproj : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1)))
            θ.stabilize.tautBundle => p.1) := Pullback.continuous_proj _ _ θ.stabilize.map
        have hvec : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1)))
            θ.stabilize.tautBundle => p.2.1) :=
          continuous_snd.comp ((isInducing_tautEmbed (k + 1) (N + 1)).continuous.comp
            (Pullback.continuous_lift _ _ θ.stabilize.map))
        refine Continuous.prodMk ?_ ?_
        · rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N)
            θ.map).continuous_iff]
          refine hproj.prodMk ?_
          rw [(isInducing_tautEmbed k N).continuous_iff]
          exact (θ.map.continuous.comp hproj).prodMk
            ((EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp
              (continuous_pi fun i => (EuclideanSpace.proj i.castSucc).continuous.comp hvec))
        · exact (Bundle.Trivial.homeomorphProd θ.B ℝ).symm.continuous.comp
            (hproj.prodMk ((EuclideanSpace.proj (Fin.last N)).continuous.comp hvec))
      continuous_invFun := by
        rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin (k + 1)))
          (TautFiber (k + 1) (N + 1)) θ.stabilize.map).continuous_iff]
        have hprod := (FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin k)) θ.tautBundle ℝ
          (Bundle.Trivial θ.B ℝ)).continuous.comp withLpProdTotalHomeomorph.continuous
        have hproj : Continuous (fun q : Bundle.TotalSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
            (fun b => WithLp 2 (θ.tautBundle b × Bundle.Trivial θ.B ℝ b)) => q.1) :=
          (Pullback.continuous_proj _ _ θ.map).comp (continuous_fst.comp hprod)
        have hv : Continuous (fun q : Bundle.TotalSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
            (fun b => WithLp 2 (θ.tautBundle b × Bundle.Trivial θ.B ℝ b)) =>
            (@WithLp.ofLp 2 (θ.tautBundle q.1 × Bundle.Trivial θ.B ℝ q.1) q.2).1.1) :=
          continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
            ((Pullback.continuous_lift _ _ θ.map).comp (continuous_fst.comp hprod)))
        have ht : Continuous (fun q : Bundle.TotalSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
            (fun b => WithLp 2 (θ.tautBundle b × Bundle.Trivial θ.B ℝ b)) =>
            ((@WithLp.ofLp 2 (θ.tautBundle q.1 × Bundle.Trivial θ.B ℝ q.1) q.2).2 : ℝ)) :=
          continuous_snd.comp ((Bundle.Trivial.homeomorphProd θ.B ℝ).continuous.comp
            (continuous_snd.comp hprod))
        refine hproj.prodMk ?_
        rw [(isInducing_tautEmbed (k + 1) (N + 1)).continuous_iff]
        refine (θ.stabilize.map.continuous.comp hproj).prodMk ?_
        refine (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · exact ht.congr fun q => by simp [Fin.snoc_last]
        · exact ((EuclideanSpace.proj i').continuous.comp hv).congr fun q => by simp [Fin.snoc_castSucc] }

/-- Suspension comparison for any tangential structure: `Mθ(θ.stabilize) ≃ₜ Σ Mθ(θ)`. -/
def TangentialStructure.mthetaStabilizeHomeomorph {k N : ℕ} (θ : TangentialStructure k N) :
    Mθ θ.stabilize ≃ₜ ReducedSuspension (Mθ θ) (mthetaBase θ) :=
  (thomHomeomorphOfTotalHomeo θ.stabilizeTotalHomeomorph fun p => by
    rw [WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => p.2.1 i.castSucc)‖ ^ 2 +
      ‖p.2.1 (Fin.last N)‖ ^ 2) = ‖p.2.1‖
    have hsq : ‖(EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => p.2.1 i.castSucc)‖ ^ 2 +
        ‖p.2.1 (Fin.last N)‖ ^ 2 = ‖p.2.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; rfl
    rw [hsq, Real.sqrt_sq (norm_nonneg _)]).trans
    (thomEuclideanDirectSumRealHomeomorph θ.continuous_norm)

/-! ### 4. Stiefel Manifolds, `O(k)` / `SO(k)`, and Genuine `O` and `SO` Structures -/

/-- The compact Stiefel manifold `V_k(ℝ^N)` of orthonormal `k`-frames in `ℝ^N`. -/
abbrev Stiefel (k N : ℕ) : Type :=
  {F : Matrix (Fin N) (Fin k) ℝ // Fᵀ * F = 1}

lemma stiefel_entry_mem_Icc {k N : ℕ} (F : Stiefel k N) (i : Fin N) (a : Fin k) :
    F.1 i a ∈ Set.Icc (-1 : ℝ) 1 := by
  have hcol : ∑ r : Fin N, (F.1 r a) ^ 2 = 1 := by
    have h := congrFun (congrFun F.2 a) a
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simpa [Matrix.transpose_apply, sq] using h
  have hsq : (F.1 i a) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun r _ => sq_nonneg (F.1 r a)) (Finset.mem_univ i)).trans_eq hcol
  exact ⟨by nlinarith, by nlinarith⟩

instance instCompactSpaceStiefel (k N : ℕ) : CompactSpace (Stiefel k N) := by
  have hclosed : IsClosed {F : Matrix (Fin N) (Fin k) ℝ | Fᵀ * F = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  exact isCompact_iff_compactSpace.mp <|
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed
      fun F hF i _ a _ => stiefel_entry_mem_Icc ⟨F, hF⟩ i a

/-- The canonical projection `F ↦ F Fᵀ` from orthonormal `k`-frames `V_k(ℝ^N)` to `Gr_k(ℝ^N)`. -/
def stiefelToGr {k N : ℕ} (F : Stiefel k N) : Grassmannian k N :=
  ⟨F.1 * F.1ᵀ, ⟨by simp [Matrix.transpose_mul],
    by calc (F.1 * F.1ᵀ) * (F.1 * F.1ᵀ) = F.1 * (F.1ᵀ * F.1) * F.1ᵀ := by simp only [Matrix.mul_assoc]
         _ = F.1 * F.1ᵀ := by rw [F.2, Matrix.mul_one],
    by rw [Matrix.trace_mul_comm, F.2]; simp [Matrix.trace]⟩⟩

lemma continuous_stiefelToGr (k N : ℕ) : Continuous (stiefelToGr (k := k) (N := N)) :=
  (continuous_subtype_val.matrix_mul continuous_subtype_val.matrix_transpose).subtype_mk _

/-- Compactness and topological group structure on `O(k) = Matrix.orthogonalGroup (Fin k) ℝ`. -/
instance instCompactSpaceOrthogonalGroup (k : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin k) ℝ) := by
  have hclosed : IsClosed (Matrix.orthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) := by
    have heq : (Matrix.orthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) =
        {A | Aᵀ * A = 1} := Set.ext fun _ => Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ
    rw [heq]
    exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  exact isCompact_iff_compactSpace.mp <|
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed
      fun A hA i _ j _ => stiefel_entry_mem_Icc
        ⟨A, (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hA⟩ i j

instance instIsTopologicalGroupOrthogonalGroup (k : ℕ) :
    IsTopologicalGroup (Matrix.orthogonalGroup (Fin k) ℝ) where
  continuous_mul :=
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := continuous_subtype_val.matrix_transpose.subtype_mk _

instance instCompactSpaceSpecialOrthogonalGroup (k : ℕ) :
    CompactSpace (Matrix.specialOrthogonalGroup (Fin k) ℝ) := by
  have hclosed : IsClosed {A : Matrix.orthogonalGroup (Fin k) ℝ | A.1.det = 1} :=
    isClosed_eq (continuous_subtype_val.matrix_det) continuous_const
  let e : Matrix.specialOrthogonalGroup (Fin k) ℝ ≃ₜ
      {A : Matrix.orthogonalGroup (Fin k) ℝ // A.1.det = 1} :=
    { toFun := fun A => ⟨⟨A.1, A.2.1⟩, A.2.2⟩
      invFun := fun A => ⟨A.1.1, A.1.2, A.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have : CompactSpace {A : Matrix.orthogonalGroup (Fin k) ℝ // A.1.det = 1} :=
    isCompact_iff_compactSpace.mp hclosed.isCompact
  exact e.symm.compactSpace

/-- Left action of `O(k)` on `Stiefel k N` by `A • F = F * Aᵀ`. -/
instance instMulActionOrthogonalStiefel (k N : ℕ) :
    MulAction (Matrix.orthogonalGroup (Fin k) ℝ) (Stiefel k N) where
  smul A F := ⟨F.1 * A.1ᵀ, by
    calc (F.1 * A.1ᵀ)ᵀ * (F.1 * A.1ᵀ) = A.1 * (F.1ᵀ * F.1) * A.1ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [F.2, Matrix.mul_one]; exact (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp A.2⟩
  one_smul F := Subtype.ext (by change F.1 * (1 : Matrix (Fin k) (Fin k) ℝ)ᵀ = F.1; simp)
  mul_smul A B F := Subtype.ext (by
    change F.1 * (A.1 * B.1)ᵀ = (F.1 * B.1ᵀ) * A.1ᵀ
    rw [Matrix.transpose_mul, Matrix.mul_assoc])

instance instContinuousSMulOrthogonalStiefel (k N : ℕ) :
    ContinuousSMul (Matrix.orthogonalGroup (Fin k) ℝ) (Stiefel k N) where
  continuous_smul :=
    ((continuous_subtype_val.comp continuous_snd).matrix_mul
      (continuous_subtype_val.comp continuous_fst).matrix_transpose).subtype_mk _

/-- Left action of `SO(k)` on `Stiefel k N` by `A • F = F * Aᵀ`. -/
instance instMulActionSpecialOrthogonalStiefel (k N : ℕ) :
    MulAction (Matrix.specialOrthogonalGroup (Fin k) ℝ) (Stiefel k N) where
  smul A F := (⟨A.1, A.2.1⟩ : Matrix.orthogonalGroup (Fin k) ℝ) • F
  one_smul F := one_smul (Matrix.orthogonalGroup (Fin k) ℝ) F
  mul_smul A B F := mul_smul (⟨A.1, A.2.1⟩ : Matrix.orthogonalGroup (Fin k) ℝ) ⟨B.1, B.2.1⟩ F

instance instContinuousSMulSpecialOrthogonalStiefel (k N : ℕ) :
    ContinuousSMul (Matrix.specialOrthogonalGroup (Fin k) ℝ) (Stiefel k N) where
  continuous_smul :=
    (continuous_smul (M := Matrix.orthogonalGroup (Fin k) ℝ) (X := Stiefel k N)).comp
      ((continuous_subtype_val.subtype_mk _).prodMap continuous_id)

lemma stiefelToGr_smul {k N : ℕ} (A : Matrix.orthogonalGroup (Fin k) ℝ) (F : Stiefel k N) :
    stiefelToGr (A • F) = stiefelToGr F := by
  apply Subtype.ext
  change (F.1 * A.1ᵀ) * (F.1 * A.1ᵀ)ᵀ = F.1 * F.1ᵀ
  calc (F.1 * A.1ᵀ) * (F.1 * A.1ᵀ)ᵀ = F.1 * (A.1ᵀ * A.1) * F.1ᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = F.1 * F.1ᵀ := by rw [(Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp A.2, Matrix.mul_one]

/-- The unoriented tangential structure `O(k)`: `B = Gr_k(ℝ^N)`, `map = id`. -/
def unorientedStructure (k N : ℕ) : TangentialStructure k N where
  B := Grassmannian k N
  map := ContinuousMap.id (Grassmannian k N)

/-- `Mθ (unorientedStructure k N) ≃ₜ MO k N`. -/
def mthetaUnorientedHomeomorph (k N : ℕ) :
    Mθ (unorientedStructure k N) ≃ₜ MO k N :=
  let eTot : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (unorientedStructure k N).tautBundle ≃ₜ
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N) :=
    { toFun := Bundle.Pullback.lift (unorientedStructure k N).map
      invFun := fun p => Bundle.TotalSpace.mk (p.1 : (unorientedStructure k N).B) p.2
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      continuous_toFun := Pullback.continuous_lift _ _ _
      continuous_invFun := by
        rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k))
          (TautFiber k N) (unorientedStructure k N).map).continuous_iff]
        exact (continuous_fst.comp (isInducing_tautEmbed k N).continuous).prodMk continuous_id }
  thomHomeomorphOfTotalHomeo eTot (fun _ => rfl)

/-- Every normal Gauss map carries a canonical unoriented tangential structure. -/
def NormalThetaStructure.ofUnoriented {k N : ℕ} {M : Type*} [TopologicalSpace M]
    (gaussMap : C(M, Grassmannian k N)) :
    NormalThetaStructure (unorientedStructure k N) gaussMap where
  lift := gaussMap
  map_lift _ := rfl

/-- The oriented Grassmannian `Gr̃_k(ℝ^N) = Stiefel k N / SO(k)` of oriented `k`-planes in `ℝ^N`. -/
def OrientedGrassmannian (k N : ℕ) : Type :=
  Quotient (MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin k) ℝ) (Stiefel k N))

instance instTopologicalSpaceOrientedGrassmannian (k N : ℕ) :
    TopologicalSpace (OrientedGrassmannian k N) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel _ _)))

instance instCompactSpaceOrientedGrassmannian (k N : ℕ) :
    CompactSpace (OrientedGrassmannian k N) :=
  inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel _ _)))

instance instT2SpaceOrientedGrassmannian (k N : ℕ) :
    T2Space (OrientedGrassmannian k N) := by
  have : ProperSMul (Matrix.specialOrthogonalGroup (Fin k) ℝ) (Stiefel k N) :=
    properSMul_of_compactSpace
  exact t2Space_quotient_mulAction_of_properSMul

/-- Canonical projection `Gr̃_k(ℝ^N) → Gr_k(ℝ^N)` forgetting the orientation. -/
def orientedGrProj (k N : ℕ) : C(OrientedGrassmannian k N, Grassmannian k N) where
  toFun := Quotient.lift (stiefelToGr (k := k) (N := N)) fun _ _ ⟨A, hA⟩ => by
    rw [← hA]; exact stiefelToGr_smul ⟨A.1, A.2.1⟩ _
  continuous_toFun := (continuous_stiefelToGr k N).quotient_lift _

/-- The oriented tangential structure `SO(k)`: `B = Gr̃_k(ℝ^N)`, `map = orientedGrProj k N`. -/
def orientedStructure (k N : ℕ) : TangentialStructure k N where
  B := OrientedGrassmannian k N
  map := orientedGrProj k N

/-- Forgetful morphism `SO → O` of tangential structures. -/
def orientedToUnoriented (k N : ℕ) :
    TangentialHom (orientedStructure k N) (unorientedStructure k N) where
  toFun := orientedGrProj k N
  map_comp _ := rfl

/-! ### 5. Non-Vacuous Witnesses: `Gr̃_1(ℝ^{n+1}) ≃ₜ S^n` and Stabilization -/

/-- Oriented 1-planes in `ℝ^{n+1}` are canonically homeomorphic to the unit sphere `S^n`. -/
def orientedGrassmannianOneHomeomorphSphere (n : ℕ) :
    OrientedGrassmannian 1 (n + 1) ≃ₜ SmoothSphere n := by
  let toSphRaw : Stiefel 1 (n + 1) → SmoothSphere n := fun F =>
    ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => F.1 i 0), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => F.1 i 0)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        have h := congrFun (congrFun F.2 0) 0
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
        simpa [Matrix.transpose_apply, sq] using h
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (fun i => F.1 i 0))]⟩
  have hSO1 : ∀ A : Matrix.specialOrthogonalGroup (Fin 1) ℝ, A = 1 := fun A => by
    apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    have hd : A.1.det = 1 := A.2.2
    simpa [Matrix.det_fin_one] using hd
  let fwd : OrientedGrassmannian 1 (n + 1) → SmoothSphere n :=
    Quotient.lift toSphRaw fun F₁ F₂ ⟨A, hA⟩ => by
      dsimp only at hA; rw [hSO1 A, one_smul] at hA; rw [hA]
  let bwdStiefel : SmoothSphere n → Stiefel 1 (n + 1) := fun x =>
    ⟨(fun i _ => x.1 i : Matrix (Fin (n + 1)) (Fin 1) ℝ), by
      ext a b; fin_cases a; fin_cases b
      change ∑ i : Fin (n + 1), x.1 i * x.1 i = 1
      have hnorm : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
      have := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_sq_eq] at this; simpa [sq] using this⟩
  exact
    { toFun := fwd, invFun := fun x => Quotient.mk _ (bwdStiefel x)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with
        | h F => apply congrArg (Quotient.mk _); apply Subtype.ext; ext i a; fin_cases a; rfl
      right_inv := fun x => Subtype.ext (PiLp.ext fun _ => rfl)
      continuous_toFun := by
        have ht : Continuous toSphRaw :=
          ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp (continuous_pi fun i =>
            ((continuous_apply (0 : Fin 1)).comp (continuous_apply i)).comp
              (continuous_subtype_val (p := fun F : Matrix (Fin (n + 1)) (Fin 1) ℝ => Fᵀ * F = 1)))).subtype_mk _
        exact ht.quotient_lift _
      continuous_invFun := continuous_quotient_mk'.comp <|
        (continuous_matrix fun i _ => (EuclideanSpace.proj i).continuous.comp continuous_subtype_val).subtype_mk _ }

/-- Under `Gr̃_1(ℝ^{n+1}) ≃ₜ S^n`, `orientedGrProj` is the 2-to-1 covering `S^n → ℝℙ^n ≃ Gr_1(ℝ^{n+1})`. -/
lemma orientedGrProj_one_eq_rpProj (n : ℕ) (x : SmoothSphere n) :
    orientedGrProj 1 (n + 1) ((orientedGrassmannianOneHomeomorphSphere n).symm x) =
      realProjHomeomorphGrassmannian n (rpProj n x) := by
  apply Subtype.ext; ext i j
  change (∑ _ : Fin 1, x.1 i * x.1 j) = x.1 i * x.1 j
  simp

/-- Sanity check: `Mθ` for `unorientedStructure 1 (n + 1)` is `ℝℙ^{n+1}`. -/
example (n : ℕ) : Mθ (unorientedStructure 1 (n + 1)) ≃ₜ RealProjManifold (n + 1) :=
  (mthetaUnorientedHomeomorph 1 (n + 1)).trans (moOneHomeomorphRealProj n)

/-- Sanity check: `Mθ` for the stabilized oriented structure suspends `Mθ (orientedStructure k N)`. -/
example (k N : ℕ) :
    Mθ (orientedStructure k N).stabilize ≃ₜ
      ReducedSuspension (Mθ (orientedStructure k N)) (mthetaBase (orientedStructure k N)) :=
  (orientedStructure k N).mthetaStabilizeHomeomorph

end SymmetryPhysics.Topology.GeometricBordism.Tangential
