/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.DirectSum.Algebra
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismProduct
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ZeroDimBordismNonzero
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# The Graded Commutative Unoriented Bordism Ring `𝔑_*`

Packages the bilinear Cartesian product pairing on smooth unoriented bordism groups
`UnorientedBordismGroup n PUnit` into the graded commutative `ZMod 2`-algebra
`UnorientedBordismRing := DirectSum ℕ (fun n => UnorientedBordismGroup n PUnit.{1})`.

## Main Definitions and Theorems

1. **Product laws on `UnorientedBordismGroup n PUnit`:**
   - `bordismOne : UnorientedBordismGroup 0 PUnit` (`[pt]`), `bordismProd`, and `bordismCast`.
   - Biadditivity (`bordismProd_zero_left`, `bordismProd_zero_right`, `bordismProd_add_left`,
     `bordismProd_add_right`) and `ZMod 2`-bilinearity.
   - Unit, associativity, and commutativity laws (`bordismProd_one_left`, `bordismProd_one_right`,
     `bordismProd_assoc`, `bordismProd_comm`) proved via explicit `C^∞` diffeomorphisms.
2. **Graded commutative `𝔽₂`-algebra structure (`UnorientedBordismRing`):**
   - `DirectSum.GCommRing` and `DirectSum.GAlgebra (ZMod 2)` instances on
     `fun n => UnorientedBordismGroup n PUnit`, endowing `UnorientedBordismRing` with
     `CommRing` and `Algebra (ZMod 2)` structures.
   - `of_mul_of`: multiplication of homogeneous elements agrees with `bordismProd`.
3. **Non-triviality, characteristic 2, and concrete geometric witnesses:**
   - `unorientedBordismRing_nontrivial_char2`: `Nontrivial UnorientedBordismRing`,
     `∀ x, x + x = 0`, and `1 = DirectSum.of _ 0 [pt]`.
   - Concrete witnesses `sphereRingClass n`, `rpRingClass n`, and `rp2RingClass`, together with
     `sphereRingClass_zero`, `rpRingClass_zero`, and product/degree checks.
-/

noncomputable section

open Set Function Topology TopologicalSpace Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Structural Diffeomorphisms for Product Laws -/

section ProductLawDiffeos

private def diffeoProdCongr {k : WithTop ℕ∞}
    {E₁ H₁ E₂ H₂ E₃ H₃ E₄ H₄ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [TopologicalSpace H₄]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃} {I₄ : ModelWithCorners ℝ E₄ H₄}
    {M₁ M₂ M₃ M₄ : Type*}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    [TopologicalSpace M₄] [ChartedSpace H₄ M₄]
    (φ : Diffeomorph I₁ I₃ M₁ M₃ k) (ψ : Diffeomorph I₂ I₄ M₂ M₄ k) :
    Diffeomorph (I₁.prod I₂) (I₃.prod I₄) (M₁ × M₂) (M₃ × M₄) k where
  toEquiv := Equiv.prodCongr φ.toEquiv ψ.toEquiv
  contMDiff_toFun :=
    (φ.contMDiff.comp contMDiff_fst).prodMk (ψ.contMDiff.comp contMDiff_snd)
  contMDiff_invFun :=
    (φ.symm.contMDiff.comp contMDiff_fst).prodMk (ψ.symm.contMDiff.comp contMDiff_snd)

private def unitProdDiffeo {n : ℕ} (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    Diffeomorph ((𝓡 0).prod (𝓡 n)) (𝓡 n) (Unit × M) M ∞ where
  toEquiv :=
    { toFun := Prod.snd
      invFun := fun y ↦ ((), y)
      left_inv := fun ⟨(), _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  contMDiff_toFun := contMDiff_snd
  contMDiff_invFun := contMDiff_const.prodMk contMDiff_id

private def prodUnitDiffeo {n : ℕ} (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    Diffeomorph ((𝓡 n).prod (𝓡 0)) (𝓡 n) (M × Unit) M ∞ where
  toEquiv :=
    { toFun := Prod.fst
      invFun := fun x ↦ (x, ())
      left_inv := fun ⟨_, ()⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  contMDiff_toFun := contMDiff_fst
  contMDiff_invFun := contMDiff_id.prodMk contMDiff_const

private def prodCommDiffeo {m n : ℕ} (M N : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] :
    Diffeomorph ((𝓡 m).prod (𝓡 n)) ((𝓡 n).prod (𝓡 m)) (M × N) (N × M) ∞ where
  toEquiv := Equiv.prodComm M N
  contMDiff_toFun := contMDiff_snd.prodMk contMDiff_fst
  contMDiff_invFun := contMDiff_snd.prodMk contMDiff_fst

private def prodAssocDiffeo {m n k : ℕ} (M N K : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin k)) K] :
    Diffeomorph (((𝓡 m).prod (𝓡 n)).prod (𝓡 k)) ((𝓡 m).prod ((𝓡 n).prod (𝓡 k)))
      ((M × N) × K) (M × (N × K)) ∞ where
  toEquiv := Equiv.prodAssoc M N K
  contMDiff_toFun :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_invFun :=
    (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
      (contMDiff_snd.comp contMDiff_snd)

end ProductLawDiffeos

/-! ### 2. Product Laws on `UnorientedBordismGroup n PUnit` -/

section ProductLaws

universe u

/-- The 0-dimensional bordism class `[pt] ∈ 𝔑_0(pt)` of a single point. -/
def bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1} :=
  UnorientedBordismGroupK.mk pointSingularManifold

/-- Cartesian product pairing `𝔑_m(pt) → 𝔑_n(pt) → 𝔑_{m+n}(pt)`. -/
def bordismProd {m n : ℕ} (x : UnorientedBordismGroup m PUnit.{u + 1})
    (y : UnorientedBordismGroup n PUnit.{u + 1}) : UnorientedBordismGroup (m + n) PUnit.{u + 1} :=
  UnorientedBordismGroup.mul m n x y

/-- Transport a bordism class along an equality of dimensions `m = n`. -/
def bordismCast {m n : ℕ} (h : m = n) (x : UnorientedBordismGroup m PUnit.{u + 1}) :
    UnorientedBordismGroup n PUnit.{u + 1} :=
  h ▸ x

@[simp]
lemma bordismCast_rfl {n : ℕ} (x : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismCast rfl x = x := rfl

lemma bordismCast_smul {m n : ℕ} (h : m = n) (r : ZMod 2)
    (x : UnorientedBordismGroup m PUnit.{u + 1}) :
    bordismCast h (r • x) = r • bordismCast h x := by
  subst h; rfl

private lemma bordismCast_mk_eq_mk_of_diffeo {d₁ d₂ : ℕ} (h : d₁ = d₂)
    {s : HausdorffSingularManifold.{0} PUnit.{u + 1} ∞ (𝓡 d₁)}
    {t : HausdorffSingularManifold.{0} PUnit.{u + 1} ∞ (𝓡 d₂)}
    (φ : Diffeomorph (𝓡 d₁) (𝓡 d₂) s.M t.M ∞) :
    bordismCast h (UnorientedBordismGroupK.mk s) = UnorientedBordismGroupK.mk t := by
  subst h
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph φ (fun _ ↦ rfl)⟩

/-- Left zero law: `0 × y = 0`. -/
theorem bordismProd_zero_left {m n : ℕ} (y : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismProd (0 : UnorientedBordismGroup m PUnit.{u + 1}) y = 0 := by
  change (UnorientedBordismGroup.mul m n 0) y = 0
  rw [map_zero, AddMonoidHom.zero_apply]

/-- Right zero law: `x × 0 = 0`. -/
theorem bordismProd_zero_right {m n : ℕ} (x : UnorientedBordismGroup m PUnit.{u + 1}) :
    bordismProd x (0 : UnorientedBordismGroup n PUnit.{u + 1}) = 0 :=
  map_zero (UnorientedBordismGroup.mul m n x)

/-- Left additivity: `(x₁ + x₂) × y = x₁ × y + x₂ × y`. -/
theorem bordismProd_add_left {m n : ℕ} (x₁ x₂ : UnorientedBordismGroup m PUnit.{u + 1})
    (y : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismProd (x₁ + x₂) y = bordismProd x₁ y + bordismProd x₂ y := by
  change (UnorientedBordismGroup.mul m n (x₁ + x₂)) y = _
  rw [map_add, AddMonoidHom.add_apply]; rfl

/-- Right additivity: `x × (y₁ + y₂) = x × y₁ + x × y₂`. -/
theorem bordismProd_add_right {m n : ℕ} (x : UnorientedBordismGroup m PUnit.{u + 1})
    (y₁ y₂ : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismProd x (y₁ + y₂) = bordismProd x y₁ + bordismProd x y₂ :=
  map_add (UnorientedBordismGroup.mul m n x) y₁ y₂

/-- Left `ZMod 2`-linearity: `(r • x) × y = r • (x × y)`. -/
theorem bordismProd_smul_left {m n : ℕ} (r : ZMod 2)
    (x : UnorientedBordismGroup m PUnit.{u + 1}) (y : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismProd (r • x) y = r • bordismProd x y := by
  fin_cases r
  · change bordismProd (0 : UnorientedBordismGroup m PUnit.{u + 1}) y = 0
    exact bordismProd_zero_left y
  · rfl

/-- Right `ZMod 2`-linearity: `x × (r • y) = r • (x × y)`. -/
theorem bordismProd_smul_right {m n : ℕ} (r : ZMod 2)
    (x : UnorientedBordismGroup m PUnit.{u + 1}) (y : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismProd x (r • y) = r • bordismProd x y := by
  fin_cases r
  · change bordismProd x (0 : UnorientedBordismGroup n PUnit.{u + 1}) = 0
    exact bordismProd_zero_right x
  · rfl

/-- Left unit law: `[pt] × [M] = [M]` (transported along `0 + n = n`). -/
theorem bordismProd_one_left {n : ℕ} (x : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismCast (Nat.zero_add n) (bordismProd bordismOne x) = x :=
  Quotient.inductionOn' x fun s ↦
    bordismCast_mk_eq_mk_of_diffeo (Nat.zero_add n)
      ((ProdModelTransport.toDiffeomorph (finAddCLE 0 n) (Unit × s.M) ∞).symm.trans
        (unitProdDiffeo s.M))

/-- Right unit law: `[M] × [pt] = [M]` (transported along `n + 0 = n`). -/
theorem bordismProd_one_right {n : ℕ} (x : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismCast (Nat.add_zero n) (bordismProd x bordismOne) = x :=
  Quotient.inductionOn' x fun s ↦
    bordismCast_mk_eq_mk_of_diffeo (Nat.add_zero n)
      ((ProdModelTransport.toDiffeomorph (finAddCLE n 0) (s.M × Unit) ∞).symm.trans
        (prodUnitDiffeo s.M))

/-- Associativity: `([M] × [N]) × [K] = [M] × ([N] × [K])`
(transported along `(m + n) + k = m + (n + k)`). -/
theorem bordismProd_assoc {m n k : ℕ}
    (x : UnorientedBordismGroup m PUnit.{u + 1})
    (y : UnorientedBordismGroup n PUnit.{u + 1})
    (z : UnorientedBordismGroup k PUnit.{u + 1}) :
    bordismCast (Nat.add_assoc m n k) (bordismProd (bordismProd x y) z) =
      bordismProd x (bordismProd y z) :=
  Quotient.inductionOn₃' x y z fun s t u ↦
    let d1 := (ProdModelTransport.toDiffeomorph (finAddCLE (m + n) k)
      (ProdModelTransport (finAddCLE m n) (s.M × t.M) × u.M) ∞).symm
    let d2 := diffeoProdCongr
      (ProdModelTransport.toDiffeomorph (finAddCLE m n) (s.M × t.M) ∞).symm
      (Diffeomorph.refl (𝓡 k) u.M ∞)
    let d3 := prodAssocDiffeo (m := m) (n := n) (k := k) s.M t.M u.M
    let d4 := diffeoProdCongr
      (Diffeomorph.refl (𝓡 m) s.M ∞)
      (ProdModelTransport.toDiffeomorph (finAddCLE n k) (t.M × u.M) ∞)
    let d5 := ProdModelTransport.toDiffeomorph (finAddCLE m (n + k))
      (s.M × ProdModelTransport (finAddCLE n k) (t.M × u.M)) ∞
    bordismCast_mk_eq_mk_of_diffeo (Nat.add_assoc m n k)
      ((((d1.trans d2).trans d3).trans d4).trans d5)

/-- Commutativity: `[M] × [N] = [N] × [M]` (transported along `m + n = n + m`). -/
theorem bordismProd_comm {m n : ℕ}
    (x : UnorientedBordismGroup m PUnit.{u + 1})
    (y : UnorientedBordismGroup n PUnit.{u + 1}) :
    bordismCast (Nat.add_comm m n) (bordismProd x y) = bordismProd y x :=
  Quotient.inductionOn₂' x y fun s t ↦
    let d1 := (ProdModelTransport.toDiffeomorph (finAddCLE m n) (s.M × t.M) ∞).symm
    let d2 := prodCommDiffeo (m := m) (n := n) s.M t.M
    let d3 := ProdModelTransport.toDiffeomorph (finAddCLE n m) (t.M × s.M) ∞
    bordismCast_mk_eq_mk_of_diffeo (Nat.add_comm m n) ((d1.trans d2).trans d3)

/-! ### 3. Graded Commutative `𝔽₂`-Algebra Structure on `UnorientedBordismRing` -/

private lemma gradedMonoid_mk_eq_of_bordismCast {m n : ℕ} (h : m = n)
    {x : UnorientedBordismGroup m PUnit.{u + 1}} {y : UnorientedBordismGroup n PUnit.{u + 1}}
    (hxy : bordismCast h x = y) :
    (GradedMonoid.mk m x : GradedMonoid (fun k => UnorientedBordismGroup k PUnit.{u + 1})) =
      GradedMonoid.mk n y := by
  subst h
  exact congrArg (GradedMonoid.mk m) hxy

/-- Graded multiplicative unit on `n ↦ 𝔑_n(pt)` given by `bordismOne = [pt] ∈ 𝔑_0(pt)`. -/
instance instGOneUnorientedBordismGroup :
    GradedMonoid.GOne (fun n => UnorientedBordismGroup n PUnit.{u + 1}) where
  one := bordismOne

/-- Graded multiplication on `n ↦ 𝔑_n(pt)` given by `bordismProd`. -/
instance instGMulUnorientedBordismGroup :
    GradedMonoid.GMul (fun n => UnorientedBordismGroup n PUnit.{u + 1}) where
  mul := fun a b => bordismProd a b

/-- Graded commutative ring structure on `n ↦ 𝔑_n(pt)` induced by the Cartesian product. -/
instance instGCommRingUnorientedBordismGroup :
    DirectSum.GCommRing (fun n => UnorientedBordismGroup n PUnit.{u + 1}) where
  mul_zero := fun a => bordismProd_zero_right a
  zero_mul := fun b => bordismProd_zero_left b
  mul_add := fun a b c => bordismProd_add_right a b c
  add_mul := fun a b c => bordismProd_add_left a b c
  one_mul := fun ⟨n, x⟩ =>
    gradedMonoid_mk_eq_of_bordismCast (Nat.zero_add n) (bordismProd_one_left x)
  mul_one := fun ⟨n, x⟩ =>
    gradedMonoid_mk_eq_of_bordismCast (Nat.add_zero n) (bordismProd_one_right x)
  mul_assoc := fun ⟨m, x⟩ ⟨n, y⟩ ⟨k, z⟩ =>
    gradedMonoid_mk_eq_of_bordismCast (Nat.add_assoc m n k) (bordismProd_assoc x y z)
  mul_comm := fun ⟨m, x⟩ ⟨n, y⟩ =>
    gradedMonoid_mk_eq_of_bordismCast (Nat.add_comm m n) (bordismProd_comm x y)
  natCast := fun n => n • (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1})
  natCast_zero := zero_nsmul _
  natCast_succ := fun n => succ_nsmul (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1}) n
  intCast := fun z => z • (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1})
  intCast_ofNat := fun n => natCast_zsmul _ n
  intCast_negSucc_ofNat := fun n => negSucc_zsmul _ n

/-- Graded `ZMod 2`-algebra structure on `n ↦ 𝔑_n(pt)`. -/
instance instGAlgebraUnorientedBordismGroup :
    DirectSum.GAlgebra (ZMod 2) (fun n => UnorientedBordismGroup n PUnit.{u + 1}) where
  toFun :=
    (LinearMap.smulRight (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1})).toAddMonoidHom
  map_one := one_smul (ZMod 2) (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1})
  map_mul := fun r s => by
    refine (gradedMonoid_mk_eq_of_bordismCast (Nat.zero_add 0) ?_).symm
    change bordismCast (Nat.zero_add 0)
        (bordismProd (r • (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1}))
          (s • (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1}))) =
      (r * s) • (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1})
    rw [bordismProd_smul_left, bordismProd_smul_right, smul_smul, bordismCast_smul,
      bordismProd_one_left, mul_comm]
  commutes := fun r ⟨n, x⟩ =>
    gradedMonoid_mk_eq_of_bordismCast (Nat.add_comm 0 n)
      (bordismProd_comm (r • (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1})) x)
  smul_def := fun r ⟨n, x⟩ => by
    refine (gradedMonoid_mk_eq_of_bordismCast (Nat.zero_add n) ?_).symm
    change bordismCast (Nat.zero_add n)
        (bordismProd (r • (bordismOne : UnorientedBordismGroup 0 PUnit.{u + 1})) x) = r • x
    rw [bordismProd_smul_left, bordismCast_smul, bordismProd_one_left]

/-- Multiplication of homogeneous generators in `DirectSum ℕ (fun n => UnorientedBordismGroup n PUnit)`
is `bordismProd`. -/
@[simp]
theorem of_mul_of {m n : ℕ}
    (x : UnorientedBordismGroup m PUnit.{u + 1}) (y : UnorientedBordismGroup n PUnit.{u + 1}) :
    DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{u + 1}) m x *
      DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{u + 1}) n y =
    DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{u + 1}) (m + n) (bordismProd x y) :=
  DirectSum.of_mul_of (A := fun k => UnorientedBordismGroup k PUnit.{u + 1}) x y

/-- Degree transport inside `DirectSum.of` leaves the element of the bordism ring unchanged. -/
lemma of_bordismCast {m n : ℕ} (h : m = n) (x : UnorientedBordismGroup m PUnit.{u + 1}) :
    DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{u + 1}) n (bordismCast h x) =
    DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{u + 1}) m x := by
  subst h; rfl

end ProductLaws

/-- The graded unoriented bordism ring `𝔑_* = ⨁ n : ℕ, 𝔑_n(pt)`. -/
abbrev UnorientedBordismRing : Type 1 :=
  DirectSum ℕ (fun n => UnorientedBordismGroup n PUnit.{1})

/-! ### 4. Non-Triviality, Characteristic 2, and Concrete Witnesses -/

/-- Every element of `UnorientedBordismRing` has additive order dividing 2. -/
theorem unorientedBordismRing_add_self (x : UnorientedBordismRing) : x + x = 0 := by
  ext n
  exact UnorientedBordismGroupK.add_self_eq_zero (x n)

/-- The multiplicative identity of `UnorientedBordismRing` is the degree-0 point class `[pt]`. -/
theorem unorientedBordismRing_one_eq :
    (1 : UnorientedBordismRing) =
      DirectSum.of (fun n => UnorientedBordismGroup n PUnit) 0
        (UnorientedBordismGroupK.mk pointSingularManifold) := rfl

/-- `UnorientedBordismRing` is nontrivial (`1 ≠ 0`, witnessed by `[pt] ≠ 0` in degree 0). -/
instance instNontrivialUnorientedBordismRing : Nontrivial UnorientedBordismRing := by
  refine ⟨1, 0, fun h ↦ ?_⟩
  have h0 := congrArg (fun z : UnorientedBordismRing ↦ z 0) h
  rw [unorientedBordismRing_one_eq, DirectSum.of_eq_same, DirectSum.zero_apply] at h0
  exact point_ne_zero h0

/-- The unoriented bordism ring `𝔑_*` is a nontrivial graded commutative `𝔽₂`-algebra of
characteristic 2 whose unit is the degree-0 point class `[pt]`. -/
theorem unorientedBordismRing_nontrivial_char2 :
    Nontrivial UnorientedBordismRing ∧
    (∀ x : UnorientedBordismRing, x + x = 0) ∧
    (1 : UnorientedBordismRing) =
      DirectSum.of (fun n => UnorientedBordismGroup n PUnit) 0
        (UnorientedBordismGroupK.mk pointSingularManifold) :=
  ⟨instNontrivialUnorientedBordismRing, unorientedBordismRing_add_self, rfl⟩

/-- The smooth `n`-sphere `S^n` as a Hausdorff singular manifold over a point. -/
def sphereHausdorffManifold (n : ℕ) : HausdorffSingularManifold.{0} PUnit.{1} ∞ (𝓡 n) where
  M := Generators.SmoothSphere n
  f := fun _ ↦ PUnit.unit
  hf := continuous_const

/-- Real projective `n`-space `ℝℙ^n` as a Hausdorff singular manifold over a point. -/
def rpHausdorffManifold (n : ℕ) : HausdorffSingularManifold.{0} PUnit.{1} ∞ (𝓡 n) where
  M := Generators.RealProjManifold n
  f := fun _ ↦ PUnit.unit
  hf := continuous_const

/-- The bordism ring class `[S^n] ∈ 𝔑_*` of the smooth `n`-sphere. -/
def sphereRingClass (n : ℕ) : UnorientedBordismRing :=
  DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) n
    (UnorientedBordismGroupK.mk (sphereHausdorffManifold n))

/-- The bordism ring class `[ℝℙ^n] ∈ 𝔑_*` of real projective `n`-space. -/
def rpRingClass (n : ℕ) : UnorientedBordismRing :=
  DirectSum.of (fun k => UnorientedBordismGroup k PUnit.{1}) n
    (UnorientedBordismGroupK.mk (rpHausdorffManifold n))

/-- The bordism ring class `[ℝℙ²] ∈ 𝔑_*` of the real projective plane. -/
def rp2RingClass : UnorientedBordismRing :=
  rpRingClass 2

private lemma sphereZero_coord_eq_one_or_neg_one (x : Generators.SmoothSphere 0) :
    x.1 0 = 1 ∨ x.1 0 = -1 := by
  have hnorm : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  have hsq : (x.1 0) ^ 2 = 1 := by
    have h2 := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h2
    simpa [Real.norm_eq_abs, sq_abs] using h2
  exact sq_eq_one_iff.mp hsq

/-- Sanity check: `[S⁰] = 0` in `UnorientedBordismRing`, since `S⁰ ≅ pt ⊔ pt`. -/
theorem sphereRingClass_zero : sphereRingClass 0 = 0 := by
  let posPt : Generators.SmoothSphere 0 :=
    ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by simp⟩
  let negPt : Generators.SmoothSphere 0 :=
    ⟨EuclideanSpace.single (0 : Fin 1) (-1 : ℝ), by simp⟩
  have hpos_val : posPt.1 0 = 1 := by simp [posPt]
  have hneg_val : negPt.1 0 = -1 := by simp [negPt]
  let d0 : Diffeomorph (𝓡 0) (𝓡 0) (Generators.SmoothSphere 0) (Unit ⊕ Unit) ∞ :=
    { toEquiv :=
        { toFun := fun x ↦ if 0 < x.1 0 then Sum.inl () else Sum.inr ()
          invFun := Sum.elim (fun _ ↦ posPt) (fun _ ↦ negPt)
          left_inv := fun x ↦ by
            rcases sphereZero_coord_eq_one_or_neg_one x with h | h
            · simp only [h, zero_lt_one, ↓reduceIte, Sum.elim_inl]
              ext i; rw [Fin.eq_zero i]; exact hpos_val.trans h.symm
            · simp only [h, show ¬ (0 : ℝ) < -1 by norm_num, ↓reduceIte, Sum.elim_inr]
              ext i; rw [Fin.eq_zero i]; exact hneg_val.trans h.symm
          right_inv := fun
            | .inl () => by simp [hpos_val]
            | .inr () => by simp [hneg_val] }
      contMDiff_toFun := fun x ↦ by
        rw [contMDiffAt_iff]
        refine ⟨?_, contDiffWithinAt_id.congr (fun _ _ ↦ by ext i; exact i.elim0) (by ext i; exact i.elim0)⟩
        have hcont : Continuous (fun y : Generators.SmoothSphere 0 ↦
            if 0 < y.1 0 then (Sum.inl () : Unit ⊕ Unit) else Sum.inr ()) := by
          rw [continuous_def]
          intro U _
          have hopenPos : IsOpen {y : Generators.SmoothSphere 0 | 0 < y.1 0} :=
            isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
          have hopenNeg : IsOpen {y : Generators.SmoothSphere 0 | y.1 0 < 0} :=
            isOpen_lt ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val) continuous_const
          classical
          have hpre : (fun y : Generators.SmoothSphere 0 ↦
              if 0 < y.1 0 then (Sum.inl () : Unit ⊕ Unit) else Sum.inr ()) ⁻¹' U =
              (if Sum.inl () ∈ U then {y | 0 < y.1 0} else ∅) ∪
              (if Sum.inr () ∈ U then {y | y.1 0 < 0} else ∅) := by
            ext y
            rcases sphereZero_coord_eq_one_or_neg_one y with h | h <;>
              by_cases hL : Sum.inl () ∈ U <;> by_cases hR : Sum.inr () ∈ U <;>
              simp [h, hL, hR, show ¬ (1 : ℝ) < 0 by norm_num]
          rw [hpre]
          refine IsOpen.union ?_ ?_
          · split_ifs <;> [exact hopenPos; exact isOpen_empty]
          · split_ifs <;> [exact hopenNeg; exact isOpen_empty]
        exact hcont.continuousAt
      contMDiff_invFun := fun z ↦ by
        rw [contMDiffAt_iff]
        refine ⟨?_, contDiffWithinAt_id.congr (fun _ _ ↦ by ext i; exact i.elim0) (by ext i; exact i.elim0)⟩
        exact (continuous_const.sumElim continuous_const).continuousAt }
  have hclass : UnorientedBordismGroupK.mk (sphereHausdorffManifold 0) =
      bordismOne + bordismOne :=
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph d0 (fun _ ↦ rfl)⟩
  rw [sphereRingClass, hclass, UnorientedBordismGroupK.add_self_eq_zero, map_zero]

/-- Sanity check: `[ℝℙ⁰] = 1` in `UnorientedBordismRing`, since `ℝℙ⁰ ≅ pt`. -/
theorem rpRingClass_zero : rpRingClass 0 = 1 := by
  have hsub : Subsingleton (Generators.RealProjManifold 0) := ⟨fun p q ↦ by
    induction p using Quotient.inductionOn with
    | h x =>
      induction q using Quotient.inductionOn with
      | h y =>
        apply Generators.rpProj_eq_iff.mpr
        rcases sphereZero_coord_eq_one_or_neg_one x with hx | hx <;>
          rcases sphereZero_coord_eq_one_or_neg_one y with hy | hy
        · left; ext i; rw [Fin.eq_zero i]; exact hx.trans hy.symm
        · right; ext i; rw [Fin.eq_zero i]; simp [hx, hy]
        · right; ext i; rw [Fin.eq_zero i]; simp [hx, hy]
        · left; ext i; rw [Fin.eq_zero i]; exact hx.trans hy.symm⟩
  let d0 : Diffeomorph (𝓡 0) (𝓡 0) (Generators.RealProjManifold 0) Unit ∞ :=
    { toEquiv :=
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦ Generators.rpBasepoint 0
          left_inv := fun p ↦ Subsingleton.elim _ p
          right_inv := fun () ↦ rfl }
      contMDiff_toFun := fun _ ↦ by
        rw [contMDiffAt_iff]; refine ⟨continuousAt_const, ?_⟩
        exact contDiffWithinAt_id.congr (fun _ _ ↦ by ext i; exact i.elim0) (by ext i; exact i.elim0)
      contMDiff_invFun := fun _ ↦ by
        rw [contMDiffAt_iff]; refine ⟨continuousAt_const, ?_⟩
        exact contDiffWithinAt_id.congr (fun _ _ ↦ by ext i; exact i.elim0) (by ext i; exact i.elim0) }
  have hclass : UnorientedBordismGroupK.mk (rpHausdorffManifold 0) = bordismOne :=
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph d0 (fun _ ↦ rfl)⟩
  rw [rpRingClass, hclass, unorientedBordismRing_one_eq]; rfl

/-- Sanity check on `ℝℙ²` and `S^n` in `UnorientedBordismRing`: commutativity,
characteristic 2, and unit multiplication. -/
theorem rp2RingClass_sanity (n : ℕ) :
    rp2RingClass + rp2RingClass = 0 ∧
    rp2RingClass * 1 = rp2RingClass ∧
    rp2RingClass * sphereRingClass n = sphereRingClass n * rp2RingClass ∧
    (rp2RingClass ^ 2) 4 =
      bordismProd (UnorientedBordismGroupK.mk (rpHausdorffManifold 2))
        (UnorientedBordismGroupK.mk (rpHausdorffManifold 2)) := by
  refine ⟨unorientedBordismRing_add_self rp2RingClass, mul_one rp2RingClass,
    mul_comm rp2RingClass (sphereRingClass n), ?_⟩
  rw [sq, rp2RingClass, rpRingClass, of_mul_of]
  exact DirectSum.of_eq_same _ _

end SymmetryPhysics.Topology.GeometricBordism
