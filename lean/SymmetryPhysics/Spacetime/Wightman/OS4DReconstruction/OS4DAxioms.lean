/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.WightmanClusterUniqueness
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# 4D Scalar Osterwalder–Schrader 1975 Axioms (`OSSchwingerSystem4D`)

Defines the 4D Euclidean scalar Osterwalder–Schrader 1975 axiom system (`OSSchwingerSystem4D`)
for a sequence of `n`-point Euclidean Schwinger tempered distributions `S n : SchwartzConfig n →L[ℂ] ℂ`
on `ℝ^{4n}` with Euclidean time coordinate `x⁰ = x 0` and spatial coordinates `(x 1, x 2, x 3)`:

- **(E0) Temperedness & Vacuum Normalization:** `S n` is a tempered distribution on `𝒮(ℝ^{4n})`
  with `S 0 (prodSchwartz Fin.elim0) = 1`.
  *Domain note:* Osterwalder–Schrader (1975) defines Schwinger distributions on the subspace
  `𝒮₀(ℝ^{4n}) ⊂ 𝒮(ℝ^{4n})` of Schwartz functions vanishing with all derivatives at coinciding
  points `x_i = x_j`. Requiring each `S n` to extend continuously to all of `𝒮(ℝ^{4n})` is a
  strictly stronger domain axiom than OS 1975's `𝒮₀(ℝ^{4n})` (satisfied by the 4D free massive
  Euclidean scalar field since its propagator `G_m(x - y) ~ |x - y|⁻²` is locally integrable on
  `ℝ⁴`, though not by general interacting 4D fields with non-integrable short-distance
  singularities).
- **(E0') Exact OS 1975 Linear Growth Condition:** Explicitly bounds BOTH the constants by a power
  of `n!` (`C₁ · C₂^n · (n!)^β`) AND the per-factor Schwartz seminorm order by a single fixed
  `s : ℕ` independent of `n` (giving total Schwartz seminorm order `s · n` on `ℝ^{4n}`, strictly
  linear in `n`, as required for iterated Cauchy–Schwarz in OS 1975).
- **(E1) 4D Euclidean `ISO(4)` Invariance:** Invariance under all `ℝ⁴` translations
  (`transConfigSchwartz`) and proper Euclidean rotations `R ∈ SO(4)` (`so4ConfigSchwartz`).
- **(E2) OS Reflection Positivity:** Positivity of the Borchers sesquilinear form on the
  positive-time Borchers algebra (`PosTestFn4D`, functions vanishing on `{x | x 0 ≤ 0}`) with
  antilinear time-reflection `(θ f)(x⁰, x⃗) = star (f(-x⁰, x⃗))`.
  *Time-ordering note:* Requiring reflection positivity on all positive-time products (including
  coinciding times) is strictly stronger than OS 1975's condition restricted to strictly time-ordered
  products `0 < t₁ < … < tₙ` (like the `𝒮(ℝ^{4n})` vs. `𝒮₀(ℝ^{4n})` domain strengthening, it holds
  for the 4D free massive Euclidean scalar field).
- **(E3) Permutation Symmetry:** Full `Equiv.Perm (Fin n)` symmetry of `S n` on `SchwartzConfig n`.
- **(E4) Euclidean Cluster Property (optional):** Defined separately as `SatisfiesEuclideanCluster`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: 4D Euclidean Inner Product, `SO(4)`, Time Reflection, and Permutations -/

/-- 4D Euclidean dot product on `ℝ⁴` (`Momentum = Fin 4 → ℝ`). -/
def euclidDot4D (x y : Momentum) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- 4D Euclidean squared norm `‖x‖₂² = x₀² + x₁² + x₂² + x₃²`. -/
def euclidNormSq4D (x : Momentum) : ℝ := euclidDot4D x x

lemma euclidDot4D_comm (x y : Momentum) : euclidDot4D x y = euclidDot4D y x := by
  unfold euclidDot4D; ring

lemma euclidNormSq4D_nonneg (x : Momentum) : 0 ≤ euclidNormSq4D x := by
  unfold euclidNormSq4D euclidDot4D
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]

/-- The proper 4D Euclidean rotation group `SO(4) = { R ∈ Mat₄(ℝ) | Rᵀ R = I₄ ∧ det R = 1 }`. -/
abbrev SO4 := Matrix.specialOrthogonalGroup (Fin 4) ℝ

/-- Continuous linear equivalence on `ℝ⁴` induced by `R ∈ SO(4)`. -/
def so4CLE (R : SO4) : Momentum ≃L[ℝ] Momentum :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => R.1 *ᵥ x
      invFun := fun x => R.1ᵀ *ᵥ x
      map_add' := fun x y => Matrix.mulVec_add R.1 x y
      map_smul' := fun c x => Matrix.mulVec_smul R.1 c x
      left_inv := fun x => by
        dsimp only; rw [Matrix.mulVec_mulVec]
        have h : R.1ᵀ * R.1 = 1 := R.2.1.1
        rw [h, Matrix.one_mulVec]
      right_inv := fun x => by
        dsimp only; rw [Matrix.mulVec_mulVec]
        have h : R.1 * R.1ᵀ = 1 := R.2.1.2
        rw [h, Matrix.one_mulVec] }

/-- Continuous linear equivalence applying `R ∈ SO(4)` simultaneously to all `n` coordinates. -/
def so4ConfigCLE (n : ℕ) (R : SO4) : (Fin n → Momentum) ≃L[ℝ] (Fin n → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x k => R.1 *ᵥ x k
      invFun := fun x k => R.1ᵀ *ᵥ x k
      map_add' := fun x y => funext fun k => Matrix.mulVec_add R.1 (x k) (y k)
      map_smul' := fun c x => funext fun k => Matrix.mulVec_smul R.1 c (x k)
      left_inv := fun x => funext fun k => (so4CLE R).left_inv (x k)
      right_inv := fun x => funext fun k => (so4CLE R).right_inv (x k) }

/-- Pullback of `n`-point Schwartz functions under simultaneous `SO(4)` rotation:
`(so4ConfigSchwartz n R Φ)(x₁, ..., xₙ) = Φ(Rᵀ x₁, ..., Rᵀ xₙ)`. -/
def so4ConfigSchwartz (n : ℕ) (R : SO4) : SchwartzConfig n ≃L[ℂ] SchwartzConfig n :=
  schwartzCompCLE (so4ConfigCLE n R).symm

lemma so4ConfigSchwartz_apply (n : ℕ) (R : SO4) (Φ : SchwartzConfig n) (x : Fin n → Momentum) :
    so4ConfigSchwartz n R Φ x = Φ (fun k => R.1ᵀ *ᵥ x k) := rfl

/-- Coordinate-permutation continuous linear equivalence on `(ℝ⁴)^n`. -/
def permConfigCLE (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n → Momentum) ≃L[ℝ] (Fin n → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x k => x (σ k)
      invFun := fun x k => x (σ⁻¹ k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => funext fun k => by simp
      right_inv := fun x => funext fun k => by simp }

/-- Coordinate-permutation pullback on `SchwartzConfig n`: `(permConfigSchwartz n σ Φ) x = Φ (x ∘ σ)`. -/
def permConfigSchwartz (n : ℕ) (σ : Equiv.Perm (Fin n)) : SchwartzConfig n ≃L[ℂ] SchwartzConfig n :=
  schwartzCompCLE (permConfigCLE n σ)

lemma permConfigSchwartz_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (Φ : SchwartzConfig n)
    (x : Fin n → Momentum) :
    permConfigSchwartz n σ Φ x = Φ (fun k => x (σ k)) := rfl

lemma permConfigSchwartz_prodSchwartz {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → TestFn4D) :
    permConfigSchwartz n σ (prodSchwartz f) = prodSchwartz (f ∘ σ.symm) := by
  ext x
  change ∏ k : Fin n, f k (x (σ k)) = ∏ k : Fin n, f (σ.symm k) (x k)
  exact (Equiv.prod_comp σ.symm fun k => f k (x (σ k))).symm.trans
    (Finset.prod_congr rfl fun k _ => by simp)

/-- Euclidean time reflection `r(x⁰, x⃗) = (-x⁰, x⃗)` on `ℝ⁴`. -/
def timeReflect4D (x : Momentum) : Momentum := ![-x 0, x 1, x 2, x 3]

lemma timeReflect4D_invol (x : Momentum) : timeReflect4D (timeReflect4D x) = x := by
  ext μ; fin_cases μ <;> simp [timeReflect4D]

/-- Continuous linear equivalence for Euclidean time reflection `r(x⁰, x⃗) = (-x⁰, x⃗)`. -/
def timeReflectCLE : Momentum ≃L[ℝ] Momentum :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := timeReflect4D
      invFun := timeReflect4D
      map_add' := fun x y => by ext μ; fin_cases μ <;> simp [timeReflect4D]; ring
      map_smul' := fun c x => by ext μ; fin_cases μ <;> simp [timeReflect4D]
      left_inv := timeReflect4D_invol
      right_inv := timeReflect4D_invol }

/-- Real time-reflection pullback `(timeReflectTestFn f)(x⁰, x⃗) = f(-x⁰, x⃗)`. -/
def timeReflectTestFn : TestFn4D ≃L[ℂ] TestFn4D := schwartzCompCLE timeReflectCLE

lemma timeReflectTestFn_apply (f : TestFn4D) (x : Momentum) :
    timeReflectTestFn f x = f (timeReflect4D x) := rfl

lemma timeReflectTestFn_invol (f : TestFn4D) : timeReflectTestFn (timeReflectTestFn f) = f := by
  ext x; simp [timeReflectTestFn_apply, timeReflect4D_invol]

/-- Osterwalder–Schrader antilinear time reflection `(θ f)(x⁰, x⃗) = star (f(-x⁰, x⃗))`. -/
def thetaTestFn (f : TestFn4D) : TestFn4D := conjTestFn (timeReflectTestFn f)

lemma thetaTestFn_apply (f : TestFn4D) (x : Momentum) :
    thetaTestFn f x = star (f (timeReflect4D x)) := by
  simp [thetaTestFn, conjTestFn_apply, timeReflectTestFn_apply]

lemma thetaTestFn_invol (f : TestFn4D) : thetaTestFn (thetaTestFn f) = f := by
  ext x; simp [thetaTestFn_apply, timeReflect4D_invol]

lemma thetaTestFn_add (f g : TestFn4D) : thetaTestFn (f + g) = thetaTestFn f + thetaTestFn g := by
  ext x; simp [thetaTestFn_apply]

lemma thetaTestFn_smul (c : ℂ) (f : TestFn4D) : thetaTestFn (c • f) = star c • thetaTestFn f := by
  ext x; simp [thetaTestFn_apply]

/-- Euclidean spacetime translation `(euclidTransTestFn a f)(x) = f(x - a)` on `TestFn4D`. -/
def euclidTransTestFn (a : Momentum) (f : TestFn4D) : TestFn4D :=
  poincareTestAct (poincareTrans a) f

lemma euclidTransTestFn_apply (a : Momentum) (f : TestFn4D) (x : Momentum) :
    euclidTransTestFn a f x = f (x - a) := by
  simp [euclidTransTestFn, poincareTestAct_apply, poincareTrans, sl2Act_one]

lemma euclidTransTestFn_zero (f : TestFn4D) : euclidTransTestFn 0 f = f := by
  ext x; simp [euclidTransTestFn_apply]

lemma euclidTransTestFn_add (a b : Momentum) (f : TestFn4D) :
    euclidTransTestFn a (euclidTransTestFn b f) = euclidTransTestFn (a + b) f := by
  ext x; simp [euclidTransTestFn_apply, sub_sub]

lemma thetaTestFn_euclidTrans (a : Momentum) (f : TestFn4D) :
    thetaTestFn (euclidTransTestFn a f) = euclidTransTestFn (timeReflect4D a) (thetaTestFn f) := by
  ext x
  simp only [thetaTestFn_apply, euclidTransTestFn_apply]
  congr 2; ext μ; fin_cases μ <;> simp [timeReflect4D]; ring

/-- Pure Euclidean time shift `e_t = (t, 0, 0, 0)` and spatial shift `e_a = (0, a₁, a₂, a₃)`. -/
def euclidTimeVec (t : ℝ) : Momentum := ![t, 0, 0, 0]
def euclidSpaceVec (a : Fin 3 → ℝ) : Momentum := ![0, a 0, a 1, a 2]

lemma timeReflect4D_euclidTimeVec (t : ℝ) : timeReflect4D (euclidTimeVec t) = euclidTimeVec (-t) := by
  ext μ; fin_cases μ <;> simp [timeReflect4D, euclidTimeVec]

lemma timeReflect4D_euclidSpaceVec (a : Fin 3 → ℝ) :
    timeReflect4D (euclidSpaceVec a) = euclidSpaceVec a := by
  ext μ; fin_cases μ <;> simp [timeReflect4D, euclidSpaceVec]

/-! ### Section 2: Positive-Time Schwartz Subspace & Positive-Time Borchers Words -/

/-- Positive-time 4D Schwartz test functions: Schwartz functions vanishing on the closed
non-positive Euclidean time half-space `{x ∈ ℝ⁴ | x⁰ ≤ 0}`. -/
abbrev PosTestFn4D : Type := { f : TestFn4D // ∀ x : Momentum, x 0 ≤ 0 → f x = 0 }

/-- Shift a positive-time test function forward in Euclidean time by `t ≥ 0`. -/
def posShiftTime (t : ℝ) (ht : 0 ≤ t) (f : PosTestFn4D) : PosTestFn4D :=
  ⟨euclidTransTestFn (euclidTimeVec t) f.1, fun x hx => by
    rw [euclidTransTestFn_apply]
    exact f.2 (x - euclidTimeVec t) (by simp [euclidTimeVec]; linarith)⟩

/-- Shift a positive-time test function in space by `a ∈ ℝ³`. -/
def posShiftSpace (a : Fin 3 → ℝ) (f : PosTestFn4D) : PosTestFn4D :=
  ⟨euclidTransTestFn (euclidSpaceVec a) f.1, fun x hx => by
    rw [euclidTransTestFn_apply]
    exact f.2 (x - euclidSpaceVec a) (by simp [euclidSpaceVec]; exact hx)⟩

lemma posShiftTime_zero (f : PosTestFn4D) : posShiftTime 0 le_rfl f = f :=
  Subtype.ext (by
    change euclidTransTestFn (euclidTimeVec 0) f.1 = f.1
    rw [show euclidTimeVec 0 = 0 by ext μ; fin_cases μ <;> simp [euclidTimeVec], euclidTransTestFn_zero])

lemma posShiftTime_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (f : PosTestFn4D) :
    posShiftTime t₁ ht₁ (posShiftTime t₂ ht₂ f) = posShiftTime (t₁ + t₂) (add_nonneg ht₁ ht₂) f :=
  Subtype.ext (by
    change euclidTransTestFn (euclidTimeVec t₁) (euclidTransTestFn (euclidTimeVec t₂) f.1) = _
    rw [euclidTransTestFn_add]
    congr 1; ext μ; fin_cases μ <;> simp [euclidTimeVec])

lemma posShiftSpace_zero (f : PosTestFn4D) : posShiftSpace 0 f = f :=
  Subtype.ext (by
    change euclidTransTestFn (euclidSpaceVec 0) f.1 = f.1
    rw [show euclidSpaceVec 0 = 0 by ext μ; fin_cases μ <;> simp [euclidSpaceVec], euclidTransTestFn_zero])

lemma posShiftSpace_add (a b : Fin 3 → ℝ) (f : PosTestFn4D) :
    posShiftSpace a (posShiftSpace b f) = posShiftSpace (a + b) f :=
  Subtype.ext (by
    change euclidTransTestFn (euclidSpaceVec a) (euclidTransTestFn (euclidSpaceVec b) f.1) = _
    rw [euclidTransTestFn_add]
    congr 1; ext μ; fin_cases μ <;> simp [euclidSpaceVec])

lemma posShiftTime_space_comm (t : ℝ) (ht : 0 ≤ t) (a : Fin 3 → ℝ) (f : PosTestFn4D) :
    posShiftTime t ht (posShiftSpace a f) = posShiftSpace a (posShiftTime t ht f) :=
  Subtype.ext (by
    change euclidTransTestFn (euclidTimeVec t) (euclidTransTestFn (euclidSpaceVec a) f.1) =
      euclidTransTestFn (euclidSpaceVec a) (euclidTransTestFn (euclidTimeVec t) f.1)
    rw [euclidTransTestFn_add, euclidTransTestFn_add, add_comm])

/-- A positive-time Borchers word `w = [f₁, ..., fₙ]` of 4D Euclidean test functions. -/
abbrev OSWord := List PosTestFn4D

/-- Evaluate a sequence of `n`-point Euclidean distributions on a list of 4D Schwartz functions. -/
def evalSchwingerList (S : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ) (w : List TestFn4D) : ℂ :=
  S w.length (prodSchwartz fun k : Fin w.length => w[k.1])

/-- OS-reflected test-function list `Θ(w)` obtained by reversing `w` and applying `thetaTestFn`. -/
def osWordReflect (w : OSWord) : List TestFn4D :=
  w.reverse.map fun f => thetaTestFn f.1

lemma evalSchwingerList_eq_of_len_eq (S : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ) {n m : ℕ}
    (h : n = m) (f₁ : Fin n → TestFn4D) (f₂ : Fin m → TestFn4D)
    (hf : ∀ i : Fin n, f₁ i = f₂ (i.cast h)) :
    S n (prodSchwartz f₁) = S m (prodSchwartz f₂) := by
  subst h; simp only [Fin.cast_refl, id_eq] at hf; rw [funext hf]

lemma evalSchwingerList_ofFn (S : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ) {n : ℕ} (f : Fin n → TestFn4D) :
    evalSchwingerList S (List.ofFn f) = S n (prodSchwartz f) := by
  unfold evalSchwingerList
  exact evalSchwingerList_eq_of_len_eq S List.length_ofFn _ f fun i => by
    simp only [List.getElem_ofFn]; exact congrArg f (Fin.ext rfl)

/-! ### Section 3: 4D Scalar Osterwalder–Schrader 1975 Axiom System (`OSSchwingerSystem4D`) -/

/-- **4D Scalar Osterwalder–Schrader 1975 Axiom System (`OSSchwingerSystem4D`):**
A sequence of `n`-point Euclidean Schwinger tempered distributions `S n : SchwartzConfig n →L[ℂ] ℂ`
on `𝒮(ℝ^{4n})` satisfying:
- `(E0)` Vacuum normalization `S 0 (prodSchwartz Fin.elim0) = 1`;
- `(E0')` Exact OS 1975 linear growth condition: factorial constant bound `C₁ · C₂^n · (n!)^β`
  WITH a single fixed per-factor Schwartz seminorm order `s` independent of `n` (total order `s · n`
  on `ℝ^{4n}`, strictly linear in `n`);
- `(E1)` 4D Euclidean `ISO(4)` invariance (`ℝ⁴` translations + `SO(4)` rotations);
- `(E2)` OS reflection positivity on the positive-time Borchers algebra (all positive-time products,
  including coinciding times);
- `(E3)` Full `Equiv.Perm (Fin n)` permutation symmetry.

Note on domain and time-ordering: working on all of `𝒮(ℝ^{4n})` and allowing coinciding positive
times in `(E2)` are both strictly stronger than OS 1975's coinciding-point-vanishing subspace
`𝒮₀(ℝ^{4n})` and strictly ordered times `0 < t₁ < … < tₙ`. The Euclidean cluster property `(E4)`
is stated separately as `SatisfiesEuclideanCluster`. -/
structure OSSchwingerSystem4D where
  S : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ
  norm_zero : S 0 (prodSchwartz Fin.elim0) = 1
  linear_growth : ∃ (C₁ C₂ β : ℝ) (s : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ β ∧
    ∀ (n : ℕ) (f : Fin n → TestFn4D),
      ‖S n (prodSchwartz f)‖ ≤
        C₁ * C₂ ^ n * ((Nat.factorial n : ℝ) ^ β) *
          ∏ i : Fin n, ∑ p ∈ Finset.Iic s ×ˢ Finset.Iic s,
            SchwartzMap.seminorm ℂ p.1 p.2 (f i)
  trans_inv : ∀ (n : ℕ) (a : Momentum) (Φ : SchwartzConfig n),
    S n (transConfigSchwartz n a Φ) = S n Φ
  so4_inv : ∀ (n : ℕ) (R : SO4) (Φ : SchwartzConfig n),
    S n (so4ConfigSchwartz n R Φ) = S n Φ
  reflection_positive : ∀ (N : ℕ) (w : Fin N → OSWord) (c : Fin N → ℂ),
    let Q : ℂ := ∑ i : Fin N, ∑ j : Fin N,
      star (c i) * c j * evalSchwingerList S (osWordReflect (w i) ++ (w j).map Subtype.val)
    Q.im = 0 ∧ 0 ≤ Q.re
  perm_inv : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (Φ : SchwartzConfig n),
    S n (permConfigSchwartz n σ Φ) = S n Φ

/-- **Optional Axiom (E4) — 4D Euclidean Spatial Cluster Property:**
Translating the second block of test functions along any unit spatial direction `v ∈ S²`
factorizes the `(n₁ + n₂)`-point Schwinger distribution as `r → ∞`. -/
def SatisfiesEuclideanCluster (E : OSSchwingerSystem4D) : Prop :=
  ∀ {n₁ n₂ : ℕ} (f₁ : Fin n₁ → TestFn4D) (f₂ : Fin n₂ → TestFn4D)
    (v : Fin 3 → ℝ), IsUnitSpatialVec v →
    Tendsto (fun r : ℝ =>
      E.S (n₁ + n₂) (prodSchwartz (Fin.append f₁
        (fun j => euclidTransTestFn (spatialShift r v) (f₂ j)))))
      atTop (𝓝 (E.S n₁ (prodSchwartz f₁) * E.S n₂ (prodSchwartz f₂)))

lemma OSSchwingerSystem4D.evalSchwingerList_nil (E : OSSchwingerSystem4D) :
    evalSchwingerList E.S [] = 1 := by
  have h : evalSchwingerList E.S [] = E.S 0 (prodSchwartz Fin.elim0) :=
    evalSchwingerList_eq_of_len_eq E.S rfl _ _ fun i => Fin.elim0 i
  rw [h, E.norm_zero]

lemma OSSchwingerSystem4D.evalSchwingerList_trans (E : OSSchwingerSystem4D)
    (a : Momentum) (w : List TestFn4D) :
    evalSchwingerList E.S (w.map (euclidTransTestFn a)) = evalSchwingerList E.S w := by
  unfold evalSchwingerList
  have hlen : (w.map (euclidTransTestFn a)).length = w.length := List.length_map _
  rw [evalSchwingerList_eq_of_len_eq E.S hlen _ (fun k : Fin w.length => euclidTransTestFn a w[k.1])
    (fun i => by simp)]
  have hprod : prodSchwartz (fun k : Fin w.length => euclidTransTestFn a w[k.1]) =
      transConfigSchwartz w.length a (prodSchwartz fun k : Fin w.length => w[k.1]) := by
    ext x
    change ∏ k : Fin w.length, euclidTransTestFn a w[k.1] (x k) =
      ∏ k : Fin w.length, w[k.1] (x k - a)
    exact Finset.prod_congr rfl fun k _ => euclidTransTestFn_apply a w[k.1] (x k)
  rw [hprod, E.trans_inv]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
