/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismOperations

/-!
# Embedded Codimension-`k` `θ`-Bordism Groups `ThetaBordismGroup n k N`

Constructs the **embedded codimension-`k` `θ`-bordism group** `ThetaBordismGroup n k N h2 hN2 θ X`
of closed smooth `n`-manifolds embedded in `ℝ^{n+k}` (with bordisms embedded in `ℝ^{n+k+1}`)
uniformly for any ambient `SO(N)`-equivariant tangential structure `θ : TangentialStructure k N`
(`2 ≤ n + k`, `n + k + 2 ≤ N`). In the stable Whitney range `n + 1 < k` this recovers the usual
abstract bordism group `Ωₙ^θ(X)` (proved explicitly for `θ = O` in `ThetaBordismUnoriented.lean`);
for small codimension `k` it is the unstable embedded group (e.g. framed `n = 1, k = 2` corresponds
to `π₃(S²) = ℤ` rather than stable `ℤ₂`).

1. `ThetaBordant` and `thetaBordismSetoid`: equivalence relation via cylinders (`refl`),
   height reversal with `SO(N)`-equivariant lift (`symm`), and open-collar gluing (`trans`).
2. `AddCommGroup (ThetaBordismGroup n k N h2 hN2 θ X)`: disjoint union gives `AddCommMonoid`,
   and the geometric U-turn bordism `sum_neg_empty` supplies genuine additive inverses `-[M]`
   (with uniqueness of inverses yielding well-definedness on the quotient).
3. Functoriality (`ThetaBordismGroup.map`, `map_id`, `map_comp`), homotopy invariance
   (`map_eq_of_homotopic`), and tangential naturality (`changeStructure`, specializing to the
   forgetful homomorphism `orientedToUnorientedHom : Ωₙ^SO(X) →+ Ωₙ^O(X)`).
4. Concrete non-vacuous witnesses: `pointOThetaManifold`, `pointSOThetaManifold`, and
   `pointSOThetaManifold_neg_lift_ne` showing that orientation reversal flips the lift in
   `OrientedGrassmannian 2 4`.

## Normal vs. Tangential Convention for `Pin⁺` and `Pin⁻`

Because `ThetaSingularManifold` lifts the **normal** Gauss map `ν(M) → Gr_k(ℝ^N)` of an embedding
`M ↪ ℝ^{n+k} ⊂ ℝ^N` (where `TM ⊕ ν(M)` is stably trivial), the Stiefel–Whitney classes satisfy
`w₁(ν) = w₁(TM)` and `w₂(ν) = w₂(TM) + w₁(TM)²`. Consequently:
- A **normal `Pin⁻` structure** (`w₂(ν) + w₁(ν)² = 0`) is a **tangential `Pin⁺` structure**
  (`w₂(TM) = 0`), corresponding to `Ω₄^{Pin⁺} ≅ ℤ/16` (with `ℝℙ⁴` tangential `Pin⁺`).
- A **normal `Pin⁺` structure** (`w₂(ν) = 0`) is a **tangential `Pin⁻` structure**
  (`w₂(TM) + w₁(TM)² = 0`, with `ℝℙ²` tangential `Pin⁻`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Equivalence relation and `ThetaBordismGroup` -/

section GroupDefinition

/-- Two `θ`-singular `n`-manifolds over `X` are `θ`-bordant if there exists a collared
`θ`-bordism between them. -/
def ThetaBordant {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) : Prop :=
  Nonempty (ThetaBordism hN1 s t)

/-- Setoid of `θ`-singular `n`-manifolds over `X` modulo collared `θ`-bordism (`n + k + 2 ≤ N`). -/
def thetaBordismSetoid {n k N : ℕ} (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ]
    (X : Type*) [TopologicalSpace X] :
    Setoid (ThetaSingularManifold n k N (by omega) θ X) where
  r := ThetaBordant (by omega)
  iseqv :=
    { refl := fun s => ⟨ThetaBordism.refl (by omega) s⟩
      symm := fun ⟨B⟩ => ⟨B.symm hN2⟩
      trans := fun ⟨B₁⟩ ⟨B₂⟩ => ⟨B₁.trans B₂⟩ }

/-- The `n`-th `θ`-bordism group `Ωₙ^θ(X)` for an `SO(N)`-equivariant tangential structure
`θ : TangentialStructure k N` with `2 ≤ n + k` and `n + k + 2 ≤ N`. -/
def ThetaBordismGroup (n k N : ℕ) (_h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ]
    (X : Type*) [TopologicalSpace X] :=
  Quotient (thetaBordismSetoid (n := n) (k := k) (N := N) hN2 θ X)

namespace ThetaBordismGroup

variable {n k N : ℕ} {h2 : 2 ≤ n + k} {hN2 : n + k + 2 ≤ N}
  {θ : TangentialStructure k N} [SOEquivariantStructure θ]
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Equivalence class of a `θ`-singular manifold in `ThetaBordismGroup`. -/
def mk (s : ThetaSingularManifold n k N (by omega) θ X) :
    ThetaBordismGroup n k N h2 hN2 θ X :=
  Quotient.mk (thetaBordismSetoid hN2 θ X) s

lemma sound {s t : ThetaSingularManifold n k N (by omega) θ X}
    (h : Nonempty (ThetaBordism (by omega) s t)) :
    (mk s : ThetaBordismGroup n k N h2 hN2 θ X) = mk t :=
  Quotient.sound h

lemma exact {s t : ThetaSingularManifold n k N (by omega) θ X}
    (h : (mk s : ThetaBordismGroup n k N h2 hN2 θ X) = mk t) :
    Nonempty (ThetaBordism (by omega) s t) :=
  Quotient.exact h

instance instZero : Zero (ThetaBordismGroup n k N h2 hN2 θ X) :=
  ⟨mk (ThetaSingularManifold.empty n k N (by omega) θ X)⟩

instance instAdd : Add (ThetaBordismGroup n k N h2 hN2 θ X) where
  add := Quotient.lift₂ (fun s t => mk (s.sum (by omega) t)) fun _ _ _ _ ⟨B₁⟩ ⟨B₂⟩ =>
    sound (ThetaBordism.sum h2 B₁ B₂)

@[simp] lemma mk_add_mk (s t : ThetaSingularManifold n k N (by omega) θ X) :
    (mk s : ThetaBordismGroup n k N h2 hN2 θ X) + mk t = mk (s.sum (by omega) t) := rfl

lemma mk_empty :
    (mk (ThetaSingularManifold.empty n k N (by omega) θ X) : ThetaBordismGroup n k N h2 hN2 θ X) = 0 := rfl

instance instAddCommMonoid : AddCommMonoid (ThetaBordismGroup n k N h2 hN2 θ X) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun s t u => sound (ThetaBordism.sum_assoc h2 (by omega) s t u)
  zero_add a := Quotient.inductionOn a fun s => sound (ThetaBordism.empty_sum (by omega) (by omega) s)
  add_zero a := Quotient.inductionOn a fun s => sound (ThetaBordism.sum_empty (by omega) (by omega) s)
  add_comm a b := Quotient.inductionOn₂ a b fun s t => sound (ThetaBordism.sum_comm h2 (by omega) s t)
  nsmul := nsmulRec

lemma mk_add_mk_neg (s : ThetaSingularManifold n k N (by omega) θ X) :
    (mk s : ThetaBordismGroup n k N h2 hN2 θ X) + mk (s.neg (by omega) (by omega)) = 0 :=
  sound (ThetaBordism.sum_neg_empty h2 (by omega) s)

instance instNeg : Neg (ThetaBordismGroup n k N h2 hN2 θ X) where
  neg := Quotient.lift (fun s => mk (s.neg (by omega) (by omega))) fun s t hst => by
    have heq : (mk s : ThetaBordismGroup n k N h2 hN2 θ X) = mk t := sound hst
    calc (mk (s.neg (by omega) (by omega)) : ThetaBordismGroup n k N h2 hN2 θ X)
        = mk (s.neg (by omega) (by omega)) + 0 := (add_zero _).symm
      _ = mk (s.neg (by omega) (by omega)) + (mk t + mk (t.neg (by omega) (by omega))) := by
          rw [mk_add_mk_neg]
      _ = (mk s + mk (s.neg (by omega) (by omega))) + mk (t.neg (by omega) (by omega)) := by
          rw [← heq, ← add_assoc, add_comm (mk (s.neg (by omega) (by omega))) (mk s)]
      _ = 0 + mk (t.neg (by omega) (by omega)) := by rw [mk_add_mk_neg]
      _ = mk (t.neg (by omega) (by omega)) := zero_add _

@[simp] lemma neg_mk (s : ThetaSingularManifold n k N (by omega) θ X) :
    -(mk s : ThetaBordismGroup n k N h2 hN2 θ X) = mk (s.neg (by omega) (by omega)) := rfl

instance instAddCommGroup : AddCommGroup (ThetaBordismGroup n k N h2 hN2 θ X) where
  neg_add_cancel a := Quotient.inductionOn a fun s => by
    change -(mk s : ThetaBordismGroup n k N h2 hN2 θ X) + mk s = 0
    rw [neg_mk, add_comm, mk_add_mk_neg]
  zsmul := zsmulRec

/-! ### 2. Functoriality, homotopy invariance, and tangential naturality -/

/-- Push forward a collared `θ`-bordism along a continuous map `φ : C(X, Y)`. -/
def bordismMap (φ : C(X, Y)) {s t : ThetaSingularManifold n k N (by omega) θ X}
    (B : ThetaBordism (by omega : n + k + 1 ≤ N) s t) :
    ThetaBordism (by omega : n + k + 1 ≤ N) (s.map φ) (t.map φ) where
  L := B.L; L_pos := B.L_pos; δ := B.δ; δ_pos := B.δ_pos; δ_lt := B.δ_lt
  U := B.U; E := B.E; E_smooth := B.E_smooth; E_inj := B.E_inj; E_imm := B.E_imm
  tau_bounds := B.tau_bounds; slab_compact := B.slab_compact
  F := φ.comp B.F
  leftCollar := B.leftCollar; rightCollar := B.rightCollar
  leftCollar_E := B.leftCollar_E; rightCollar_E := B.rightCollar_E
  leftCollar_F := fun x r => congrArg φ (B.leftCollar_F x r)
  rightCollar_F := fun y r => congrArg φ (B.rightCollar_F y r)
  lift := B.lift; leftCollar_lift := B.leftCollar_lift; rightCollar_lift := B.rightCollar_lift

/-- Push forward a `θ`-bordism class along a continuous map `φ : C(X, Y)`. -/
def map (φ : C(X, Y)) :
    ThetaBordismGroup n k N h2 hN2 θ X →+ ThetaBordismGroup n k N h2 hN2 θ Y where
  toFun := Quotient.lift (fun s => mk (s.map φ)) fun _ _ ⟨B⟩ => sound ⟨bordismMap (hN2 := hN2) φ B⟩
  map_zero' := sound ⟨ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 n) PEmpty ∞)
    (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)⟩
  map_add' a b := Quotient.inductionOn₂ a b fun s t => by
    change (mk ((s.sum (by omega) t).map φ) : ThetaBordismGroup n k N h2 hN2 θ Y) =
      mk ((s.map φ).sum (by omega) (t.map φ))
    let hpos : 0 < n + k := by omega
    have B₁ : ThetaBordism (by omega) ((s.sum hpos t).map φ)
        ((s.map φ).disjointSum ((t.map φ).shift
          (ThetaSingularManifold.sepShift hpos s t • EuclideanSpace.single ⟨0, hpos⟩ 1))
          (fun x y h => by
            have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v ⟨0, hpos⟩) h
            simp only [ThetaSingularManifold.shift, ThetaSingularManifold.map, PiLp.add_apply,
              PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h0
            linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])) :=
      ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 n) (s.M ⊕ t.M) ∞)
        (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl)
    obtain ⟨B₂⟩ := ThetaBordism.slideSecond h2 (by omega) (s.map φ) (t.map φ)
      (ThetaSingularManifold.sepShift hpos s t) (ThetaSingularManifold.sepShift hpos (s.map φ) (t.map φ))
      (fun x y h => by
        change (s.e x) ⟨0, hpos⟩ = (t.e y) ⟨0, hpos⟩ + ThetaSingularManifold.sepShift hpos s t at h
        linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])
      (fun x y h => by linarith [ThetaSingularManifold.sepShift_lt hpos (s.map φ) (t.map φ) x y])
    exact sound ⟨B₁.trans B₂⟩

@[simp] lemma map_mk (φ : C(X, Y)) (s : ThetaSingularManifold n k N (by omega) θ X) :
    (map (h2 := h2) (hN2 := hN2) (θ := θ) φ) (mk s) = mk (s.map φ) := rfl

lemma map_id :
    map (n := n) (k := k) (N := N) (h2 := h2) (hN2 := hN2) (θ := θ) (ContinuousMap.id X) =
      AddMonoidHom.id _ := by
  ext a; refine Quotient.inductionOn a fun s => sound ?_
  exact ⟨ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 n) s.M ∞)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

lemma map_comp (ψ : C(Y, Z)) (φ : C(X, Y)) :
    map (n := n) (k := k) (N := N) (h2 := h2) (hN2 := hN2) (θ := θ) (ψ.comp φ) =
      (map ψ).comp (map φ) := by
  ext a; refine Quotient.inductionOn a fun s => sound ?_
  exact ⟨ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 n) s.M ∞)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

private def clampUnit (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private lemma clampUnit_of_le_zero {t : ℝ} (ht : t ≤ 0) : clampUnit t = 0 :=
  Subtype.ext (by simp [clampUnit, min_eq_right (ht.trans zero_le_one), max_eq_left ht])

private lemma clampUnit_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampUnit t = 1 :=
  Subtype.ext (by simp [clampUnit, min_eq_left ht])

/-- Homotopy invariance: homotopic continuous maps `φ ≃ ψ : C(X, Y)` induce the same
homomorphism `Ωₙ^θ(X) →+ Ωₙ^θ(Y)`. -/
theorem map_eq_of_homotopic {φ ψ : C(X, Y)} (h : ContinuousMap.Homotopic φ ψ) :
    map (n := n) (k := k) (N := N) (h2 := h2) (hN2 := hN2) (θ := θ) φ = map ψ := by
  obtain ⟨H⟩ := h
  ext a; refine Quotient.inductionOn a fun s => sound ?_
  let B₀ := ThetaBordism.refl (by omega : n + k + 1 ≤ N) (s.map φ)
  let Fh : C(B₀.U, Y) :=
    ⟨fun z => H (clampUnit (2 * (B₀.E z (Fin.last (n + k))) - 1 / 2), s.f z.1.1),
      H.continuous.comp
        ((continuous_clampUnit.comp
          ((continuous_const.mul B₀.continuous_tau).sub continuous_const)).prodMk
          (s.f.continuous.comp (continuous_fst.comp ProdOpen.toProdHomeo.continuous)))⟩
  have hB₀_L : B₀.L = 1 := rfl
  have hB₀_δ : B₀.δ = 1 / 4 := rfl
  refine ⟨{ L := B₀.L, L_pos := B₀.L_pos, δ := B₀.δ, δ_pos := B₀.δ_pos, δ_lt := B₀.δ_lt
            U := B₀.U, E := B₀.E, E_smooth := B₀.E_smooth, E_inj := B₀.E_inj, E_imm := B₀.E_imm
            tau_bounds := B₀.tau_bounds, slab_compact := B₀.slab_compact
            F := Fh
            leftCollar := B₀.leftCollar, rightCollar := B₀.rightCollar
            leftCollar_E := B₀.leftCollar_E, rightCollar_E := B₀.rightCollar_E
            leftCollar_F := fun x r => by
              change H (clampUnit (2 * (B₀.E (B₀.leftCollar (x, r)).1 (Fin.last (n + k))) - 1 / 2),
                s.f (B₀.leftCollar (x, r)).1.1.1) = φ (s.f x)
              rw [B₀.leftCollar_E, snocVec_last]
              have hr : r.1 < 1 / 4 := r.2.2
              rw [clampUnit_of_le_zero (by linarith)]
              exact H.apply_zero (s.f x)
            rightCollar_F := fun x r => by
              change H (clampUnit (2 * (B₀.E (B₀.rightCollar (x, r)).1 (Fin.last (n + k))) - 1 / 2),
                s.f (B₀.rightCollar (x, r)).1.1.1) = ψ (s.f x)
              have hE : B₀.E (B₀.rightCollar (x, r)).1 = snocVec (n + k) (s.e x, r.1) :=
                B₀.rightCollar_E x r
              rw [hE, snocVec_last]
              have hr : 3 / 4 < r.1 := by have h := r.2.1; linarith [hB₀_L, hB₀_δ]
              rw [clampUnit_of_one_le (by linarith)]
              exact H.apply_one (s.f x)
            lift := B₀.lift
            leftCollar_lift := B₀.leftCollar_lift
            rightCollar_lift := B₀.rightCollar_lift }⟩

/-- Change tangential structure on a collared `θ`-bordism along `g : TangentialHom θ₁ θ₂`. -/
def bordismChangeStructure {θ₁ θ₂ : TangentialStructure k N}
    (g : TangentialHom θ₁ θ₂) {s t : ThetaSingularManifold n k N (by omega) θ₁ X}
    (B : ThetaBordism (by omega : n + k + 1 ≤ N) s t) :
    ThetaBordism (by omega : n + k + 1 ≤ N) (s.changeStructure g) (t.changeStructure g) where
  L := B.L; L_pos := B.L_pos; δ := B.δ; δ_pos := B.δ_pos; δ_lt := B.δ_lt
  U := B.U; E := B.E; E_smooth := B.E_smooth; E_inj := B.E_inj; E_imm := B.E_imm
  tau_bounds := B.tau_bounds; slab_compact := B.slab_compact
  F := B.F
  leftCollar := B.leftCollar; rightCollar := B.rightCollar
  leftCollar_E := B.leftCollar_E; rightCollar_E := B.rightCollar_E
  leftCollar_F := B.leftCollar_F; rightCollar_F := B.rightCollar_F
  lift := B.lift.map g
  leftCollar_lift := fun x r => congrArg g.toFun (B.leftCollar_lift x r)
  rightCollar_lift := fun y r => congrArg g.toFun (B.rightCollar_lift y r)

/-- Naturality in the tangential structure: any morphism `g : TangentialHom θ₁ θ₂` induces a
group homomorphism `Ωₙ^{θ₁}(X) →+ Ωₙ^{θ₂}(X)`. -/
def changeStructure {θ₁ θ₂ : TangentialStructure k N}
    [SOEquivariantStructure θ₁] [SOEquivariantStructure θ₂]
    (g : TangentialHom θ₁ θ₂) :
    ThetaBordismGroup n k N h2 hN2 θ₁ X →+ ThetaBordismGroup n k N h2 hN2 θ₂ X where
  toFun := Quotient.lift (fun s => mk (s.changeStructure g)) fun _ _ ⟨B⟩ =>
    sound ⟨bordismChangeStructure (hN2 := hN2) g B⟩
  map_zero' := sound ⟨ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 n) PEmpty ∞)
    (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)⟩
  map_add' a b := Quotient.inductionOn₂ a b fun s t => by
    change (mk ((s.sum (by omega) t).changeStructure g) : ThetaBordismGroup n k N h2 hN2 θ₂ X) =
      mk ((s.changeStructure g).sum (by omega) (t.changeStructure g))
    let hpos : 0 < n + k := by omega
    have B₁ : ThetaBordism (by omega) ((s.sum hpos t).changeStructure g)
        ((s.changeStructure g).disjointSum ((t.changeStructure g).shift
          (ThetaSingularManifold.sepShift hpos s t • EuclideanSpace.single ⟨0, hpos⟩ 1))
          (fun x y h => by
            have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v ⟨0, hpos⟩) h
            simp only [ThetaSingularManifold.shift, ThetaSingularManifold.changeStructure,
              PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul,
              mul_one] at h0
            linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])) :=
      ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 n) (s.M ⊕ t.M) ∞)
        (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl) (fun z => by cases z <;> rfl)
    obtain ⟨B₂⟩ := ThetaBordism.slideSecond h2 (by omega) (s.changeStructure g) (t.changeStructure g)
      (ThetaSingularManifold.sepShift hpos s t)
      (ThetaSingularManifold.sepShift hpos (s.changeStructure g) (t.changeStructure g))
      (fun x y h => by
        change (s.e x) ⟨0, hpos⟩ = (t.e y) ⟨0, hpos⟩ + ThetaSingularManifold.sepShift hpos s t at h
        linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])
      (fun x y h => by
        linarith [ThetaSingularManifold.sepShift_lt hpos (s.changeStructure g) (t.changeStructure g) x y])
    exact sound ⟨B₁.trans B₂⟩

/-- Forgetful homomorphism `Ωₙ^SO(X) →+ Ωₙ^O(X)`. -/
def orientedToUnorientedHom :
    ThetaBordismGroup n k N h2 hN2 (orientedStructure k N) X →+
      ThetaBordismGroup n k N h2 hN2 (unorientedStructure k N) X :=
  changeStructure (orientedToUnoriented k N)

end ThetaBordismGroup

end GroupDefinition

/-! ### 3. Concrete Non-Vacuous Witnesses (`O` and `SO` Points and Orientation Reversal) -/

section ConcreteWitnesses

private lemma unit_const_zero_imm :
    ∀ x : Unit, Injective (mfderiv (𝓡 0) (𝓡 (0 + 2)) (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin (0 + 2)))) x) :=
  fun _ u₁ u₂ _ => show (u₁ : EuclideanSpace ℝ (Fin 0)) = u₂ from PiLp.ext fun i => i.elim0

/-- Explicit 0-dimensional unoriented `θ`-singular manifold: a single point `Unit` embedded at
`0 ∈ ℝ²` with its canonical `unorientedStructure 2 4` lift. -/
def pointOThetaManifold :
    ThetaSingularManifold 0 2 4 (by omega) (unorientedStructure 2 4) PUnit where
  M := Unit
  e := fun _ => 0
  e_smooth := contMDiff_const
  e_inj := fun () () _ => rfl
  e_imm := unit_const_zero_imm
  f := ContinuousMap.const Unit PUnit.unit
  lift := ⟨⟨normalGaussMap 0 (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin (0 + 2)))) unit_const_zero_imm (by omega),
    continuous_normalGaussMap contMDiff_const unit_const_zero_imm (by omega)⟩, fun _ => rfl⟩

/-- Standard orthonormal 2-frame `[e₀, e₁] ∈ Stiefel 2 4` spanning `ℝ² × {0} ⊂ ℝ⁴`. -/
def pointFrame24 : Stiefel 2 4 :=
  ⟨Matrix.of fun i j => if i.1 = j.1 then (1 : ℝ) else 0, by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_four]⟩

private lemma pointFrame24_toGr :
    stiefelToGr pointFrame24 =
      normalGaussMap 0 (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin (0 + 2)))) unit_const_zero_imm (by omega) () := by
  have hnorm_top : normalSubspace 0 (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin (0 + 2)))) () = ⊤ := by
    rw [eq_top_iff]; intro v _
    rintro u ⟨t, rfl⟩
    let tv : EuclideanSpace ℝ (Fin (0 + 2)) :=
      (mfderiv (𝓡 0) (𝓡 (0 + 2)) (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin (0 + 2)))) ()) t
    have htv : tv = 0 := by
      have ht0 : t = (0 : TangentSpace (𝓡 0) ()) :=
        show (t : EuclideanSpace ℝ (Fin 0)) = 0 from PiLp.ext fun i => i.elim0
      change (mfderiv (𝓡 0) (𝓡 (0 + 2)) (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin (0 + 2)))) ()) t = 0
      rw [ht0]; exact map_zero _
    change ⟪tv, v⟫ = 0; rw [htv, inner_zero_left]
  apply Subtype.ext; ext a b
  have hL : (stiefelToGr pointFrame24).1 a b = if a = b ∧ a.1 < 2 then (1 : ℝ) else 0 := by
    change ∑ j : Fin 2, (if a.1 = j.1 then (1 : ℝ) else 0) * (if b.1 = j.1 then (1 : ℝ) else 0) = _
    rw [Fin.sum_univ_two]
    by_cases ha : a.1 < 2 <;> by_cases hab : a = b
    · subst hab; interval_cases a.1 <;> simp
    · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
      interval_cases a.1 <;> simp [hab, hne.symm]
    · subst hab; simp [show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, ha]
    · simp [show a.1 ≠ 0 by omega, show a.1 ≠ 1 by omega, ha]
  have hR : (normalGaussMap 0 (fun _ : Unit => (0 : EuclideanSpace ℝ (Fin (0 + 2)))) unit_const_zero_imm (by omega) ()).1 a b =
      if a = b ∧ a.1 < 2 then (1 : ℝ) else 0 := by
    simp only [normalGaussMap, normalProjMatrix, normalProjOp, ContinuousLinearMap.comp_apply]
    rw [normalProj_eq_self (hnorm_top ▸ Submodule.mem_top)]
    by_cases ha : a.1 < 2
    · rw [padVec_apply_lt (by omega) _ ha]
      simp only [projVec_apply, PiLp.single_apply]
      by_cases hab : a = b
      · subst hab; simp [ha]
      · simp [hab]
    · rw [padVec_apply_ge (by omega) _ (not_lt.mp ha)]
      simp [ha]
  rw [hL, hR]

/-- Explicit non-empty 0-dimensional **oriented** (`SO`) `θ`-singular manifold: a single point
`Unit` embedded at `0 ∈ ℝ²` with positive frame lift `⟦pointFrame24⟧ ∈ OrientedGrassmannian 2 4`. -/
def pointSOThetaManifold :
    ThetaSingularManifold 0 2 4 (by omega) (orientedStructure 2 4) PUnit where
  M := Unit
  e := fun _ => 0
  e_smooth := contMDiff_const
  e_inj := fun () () _ => rfl
  e_imm := unit_const_zero_imm
  f := ContinuousMap.const Unit PUnit.unit
  lift := ⟨ContinuousMap.const Unit (Quotient.mk _ pointFrame24), fun _ => pointFrame24_toGr⟩

/-- Concrete orientation-reversal sanity check: `pointSOThetaManifold.neg` carries the strictly
opposite orientation in `OrientedGrassmannian 2 4` (`det diag(-1, 1) = -1 ≠ 1`). -/
theorem pointSOThetaManifold_neg_lift_ne :
    (pointSOThetaManifold.neg (by omega) (by omega)).lift.lift () ≠
      pointSOThetaManifold.lift.lift () := by
  intro heq
  obtain ⟨B, hB⟩ := Quotient.exact heq
  let R := planarRot (N := 4) ⟨0, by omega⟩ ⟨0 + 2, by omega⟩ (by decide) Real.pi
  have hB' : B • pointFrame24 = stiefelLeftMul R pointFrame24 := hB
  have hmul : pointFrame24.1ᵀ * (stiefelLeftMul R pointFrame24).1 = B.1ᵀ := by
    rw [← hB']
    change pointFrame24.1ᵀ * (pointFrame24.1 * B.1ᵀ) = B.1ᵀ
    rw [← Matrix.mul_assoc, pointFrame24.2, Matrix.one_mul]
  have hM : pointFrame24.1ᵀ * (stiefelLeftMul R pointFrame24).1 = Matrix.diagonal ![-1, 1] := by
    ext i j
    change (pointFrame24.1ᵀ * (R.1 * pointFrame24.1)) i j = Matrix.diagonal ![-1, 1] i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pointFrame24, Matrix.of_apply,
      R, planarRot, planarRotMat, Matrix.diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, Real.cos_pi, Real.sin_pi]
  have hdiagB : Matrix.diagonal ![-1, 1] = B.1ᵀ := hM.symm.trans hmul
  have hdet := congrArg Matrix.det hdiagB
  have hdetB : B.1.det = 1 := B.2.2
  rw [Matrix.det_diagonal, Matrix.det_transpose, hdetB] at hdet
  norm_num [Fin.prod_univ_two] at hdet

end ConcreteWitnesses

end SymmetryPhysics.Topology.GeometricBordism.Theta
