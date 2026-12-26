/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CapProductAbsolute

/-!
# Relative Mod-2 Alexander–Whitney Cap Product, Connecting Homomorphisms, and `Δ[2]` Sanity Checks

This module constructs the relative Kronecker pairing, relative cup products, both relative cap
products (`H_{p+q}(S, A) × H^q(S) → H_p(S, A)` and `H_{p+q}(S, A) × H^q(S, A) → H_p(S)`), and the
homology and cohomology connecting homomorphisms `∂_*` and `δ^*` for any subcomplex
`A : S.Subcomplex`.

## Main Theorems

1. **Relative Kronecker–cup–cap adjointness:** `relKronecker_relCapAbs` and `kronecker_relCapRel`.
2. **Relative associativity & unit:** `relCapAbs_assoc`, `relCapRel_assoc`, `relCapAbs_one`.
3. **Boundary compatibility:** `boundaryConnect_relCapAbs` (`∂_* (z ∩ α) = (∂_* z) ∩ (i^* α)`).
4. **Relative cup–coboundary compatibility:** `coboundaryConnect_cup`
   (`δ^* (i^* a ⌣ x) = a ⌣ δ^* x`).
5. **Nonzero sanity checks on `(Δ[2], ∂Δ[2])`:** `stdSimplexTwo_cochain_cup_cap_sanity` and
   `stdSimplexTwo_relCap_sanity`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

universe u

/-! ### 1. Relative Kronecker Pairing and Relative Cup Products -/

private lemma relCohomologyMk_eq_zero_of_cochainCast (S : SSet.{u}) (A : S.Subcomplex)
    {m n : ℕ} (h : m + 1 = n) (α : relCocycles S A n) (β : relCochains S A m)
    (hβ : cochainCast S h (coboundary S m β.1) = α.1) :
    relCohomologyMk S A n α = 0 := by
  subst h; rw [cochainCast_refl] at hβ
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext hβ⟩

/-- Relative Kronecker pairing `⟨·, ·⟩ : H^n(S, A; 𝔽₂) →ₗ H_n(S, A; 𝔽₂) →ₗ 𝔽₂`. -/
noncomputable def relKronecker (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    RelCohomology S A n →ₗ[ZMod 2] RelHomology S A n →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (relCoboundaries S A n)
    { toFun := fun α => Submodule.liftQ (relBoundaries S A n)
        ((kronecker S n α.1).comp (relCycles S A n).subtype)
        (sup_le
          (by rintro _ ⟨w, rfl⟩; change kronecker S n α.1 (boundary S n w) = 0
              rw [← kronecker_coboundary, show coboundary S n α.1 = 0 from α.2.2,
                map_zero, LinearMap.zero_apply])
          (by rintro _ ⟨a, rfl⟩
              exact kronecker_eq_zero_of_rel_subcomplex S A α.2.1 ⟨a, rfl⟩))
      map_add' := fun _ _ => LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
        change kronecker S n _ z.1 = kronecker S n _ z.1 + kronecker S n _ z.1; simp
      map_smul' := fun c _ => LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
        change kronecker S n _ z.1 = c * kronecker S n _ z.1; simp }
    (by
      cases n with
      | zero => simp [relCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩; refine LinearMap.ext fun z => Quotient.inductionOn' z fun z => ?_
        change kronecker S (k + 1) (coboundary S k β.1) z.1 = 0
        rw [kronecker_coboundary]; exact kronecker_eq_zero_of_rel_subcomplex S A β.2 z.2)

@[simp]
lemma relKronecker_mk (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ)
    (α : relCocycles S A n) (z : relCycles S A n) :
    relKronecker S A n (relCohomologyMk S A n α) (relHomologyMk S A n z) =
      kronecker S n α.1 z.1 := rfl

private lemma cochainCup_mem_relCocycles_left (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (α : relCocycles S A p) (β : cocycles S q) :
    cochainCup S α.1 β.1 ∈ relCocycles S A (p + q) :=
  ⟨cochainCup_mem_relCochains_left S A α.2.1 β.1, by
    change coboundary S (p + q) (cochainCup S α.1 β.1) = 0
    rw [coboundary_cochainCup, show coboundary S p α.1 = 0 from α.2.2,
      show coboundary S q β.1 = 0 from β.2]; simp⟩

private lemma cochainCup_mem_relCocycles_right (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (α : cocycles S p) (β : relCocycles S A q) :
    cochainCup S α.1 β.1 ∈ relCocycles S A (p + q) :=
  ⟨cochainCup_mem_relCochains_right S A α.1 β.2.1, by
    change coboundary S (p + q) (cochainCup S α.1 β.1) = 0
    rw [coboundary_cochainCup, show coboundary S p α.1 = 0 from α.2,
      show coboundary S q β.1 = 0 from β.2.2]; simp⟩

/-- Relative cup product `H^p(S, A; 𝔽₂) →ₗ H^q(S; 𝔽₂) →ₗ H^{p+q}(S, A; 𝔽₂)`. -/
def cupRelLeft (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ} :
    RelCohomology S A p →ₗ[ZMod 2] Cohomology S q →ₗ[ZMod 2] RelCohomology S A (p + q) :=
  Submodule.liftQ (relCoboundaries S A p)
    { toFun := fun α => Submodule.liftQ (coboundaries S q)
        { toFun := fun β => relCohomologyMk S A (p + q)
            ⟨cochainCup S α.1 β.1, cochainCup_mem_relCocycles_left S A α β⟩
          map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => by rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
        (by cases q with
          | zero => simp [coboundaries]
          | succ q' =>
            rintro _ ⟨γ, rfl⟩
            refine relCohomologyMk_eq_zero_of_cochainCast S A rfl _
              ⟨cochainCup S α.1 γ, cochainCup_mem_relCochains_left S A α.2.1 γ⟩ ?_
            rw [cochainCast_refl]
            change coboundary S (p + q') (cochainCup S α.1 γ) = cochainCup S α.1 (coboundary S q' γ)
            rw [coboundary_cochainCup, show coboundary S p α.1 = 0 from α.2.2]; simp)
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change relCohomologyMk S A _ _ = relCohomologyMk S A _ _ + relCohomologyMk S A _ _
        rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change relCohomologyMk S A _ _ = c • relCohomologyMk S A _ _
        rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (by cases p with
      | zero => simp [relCoboundaries]
      | succ p' =>
        rintro _ ⟨γ, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
        refine relCohomologyMk_eq_zero_of_cochainCast S A (Nat.add_right_comm p' q 1) _
          ⟨cochainCup S γ.1 β.1, cochainCup_mem_relCochains_left S A γ.2 β.1⟩ ?_
        rw [coboundary_cochainCup, show coboundary S q β.1 = 0 from β.2]; simp [cochainCast_trans]; rfl)

@[simp] lemma cupRelLeft_mk (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (α : relCocycles S A p) (β : cocycles S q) :
    cupRelLeft S A (relCohomologyMk S A p α) (cohomologyMk S q β) =
      relCohomologyMk S A (p + q) ⟨cochainCup S α.1 β.1, cochainCup_mem_relCocycles_left S A α β⟩ := rfl

/-- Relative cup product `H^p(S; 𝔽₂) →ₗ H^q(S, A; 𝔽₂) →ₗ H^{p+q}(S, A; 𝔽₂)`. -/
def cupRelRight (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ} :
    Cohomology S p →ₗ[ZMod 2] RelCohomology S A q →ₗ[ZMod 2] RelCohomology S A (p + q) :=
  Submodule.liftQ (coboundaries S p)
    { toFun := fun α => Submodule.liftQ (relCoboundaries S A q)
        { toFun := fun β => relCohomologyMk S A (p + q)
            ⟨cochainCup S α.1 β.1, cochainCup_mem_relCocycles_right S A α β⟩
          map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => by rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
        (by cases q with
          | zero => simp [relCoboundaries]
          | succ q' =>
            rintro _ ⟨γ, rfl⟩
            refine relCohomologyMk_eq_zero_of_cochainCast S A rfl _
              ⟨cochainCup S α.1 γ.1, cochainCup_mem_relCochains_right S A α.1 γ.2⟩ ?_
            rw [cochainCast_refl]
            change coboundary S (p + q') (cochainCup S α.1 γ.1) = cochainCup S α.1 (coboundary S q' γ.1)
            rw [coboundary_cochainCup, show coboundary S p α.1 = 0 from α.2]; simp)
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change relCohomologyMk S A _ _ = relCohomologyMk S A _ _ + relCohomologyMk S A _ _
        rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change relCohomologyMk S A _ _ = c • relCohomologyMk S A _ _
        rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (by cases p with
      | zero => simp [coboundaries]
      | succ p' =>
        rintro _ ⟨γ, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
        refine relCohomologyMk_eq_zero_of_cochainCast S A (Nat.add_right_comm p' q 1) _
          ⟨cochainCup S γ β.1, cochainCup_mem_relCochains_right S A γ β.2.1⟩ ?_
        rw [coboundary_cochainCup, show coboundary S q β.1 = 0 from β.2.2]; simp [cochainCast_trans]; rfl)

@[simp] lemma cupRelRight_mk (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (α : cocycles S p) (β : relCocycles S A q) :
    cupRelRight S A (cohomologyMk S p α) (relCohomologyMk S A q β) =
      relCohomologyMk S A (p + q) ⟨cochainCup S α.1 β.1, cochainCup_mem_relCocycles_right S A α β⟩ := rfl

/-! ### 2. Relative Cap Products, Adjointness, Associativity, and Unit -/

private lemma chainCap_mem_relCycles (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (z : relCycles S A (p + q)) (β : cocycles S q) :
    chainCap S z.1 β.1 ∈ relCycles S A p := by
  cases p with
  | zero => trivial
  | succ p' =>
    change boundary S p' (chainCap S z.1 β.1) ∈ subcomplexChains S A p'
    let z' := chainCast S (Nat.add_right_comm p' 1 q) z.1
    have hz : chainCast S (Nat.add_right_comm p' q 1) z' = z.1 := by
      simp only [z', chainCast_trans, chainCast_refl]
    rw [← hz, boundary_chainCap, show coboundary S q β.1 = 0 from β.2, map_zero, add_zero]
    exact chainCap_mem_subcomplexChains S A
      (boundary_chainCast_of_mem_relCycles S A (Nat.add_right_comm p' 1 q) z.2) β.1

private lemma relCapAbs_coboundary_mem (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (z : relCycles S A (p + (q + 1))) (γ : Mod2Cochain S q) :
    (⟨chainCap S z.1 (coboundary S q γ),
        chainCap_mem_relCycles S A z ⟨coboundary S q γ, coboundary_coboundary S q γ⟩⟩ :
      relCycles S A p) ∈ relBoundaries S A p := by
  have hmem : boundary S (p + q) z.1 ∈ subcomplexChains S A (p + q) := z.2
  rcases chainCap_mem_subcomplexChains S A hmem γ with ⟨a, ha⟩
  let u : relCycles S A p :=
    ⟨boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q 1) z.1) γ),
      boundary_mem_relCycles S A p _⟩
  let v : relCycles S A p := ⟨chainMap A.ι p a, chainMap_ι_mem_relCycles S A p a⟩
  have hEq : (⟨chainCap S z.1 (coboundary S q γ),
        chainCap_mem_relCycles S A z ⟨coboundary S q γ, coboundary_coboundary S q γ⟩⟩ :
      relCycles S A p) = u + v := by
    refine Subtype.ext ?_
    change chainCap S z.1 (coboundary S q γ) =
      boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q 1) z.1) γ) + chainMap A.ι p a
    rw [boundary_chainCap, ha, add_comm (chainCap S (boundary S (p + q) z.1) γ), add_assoc]
    ext σ; simp only [Finsupp.coe_add, Pi.add_apply]; rw [zmod2_add_self, add_zero]
  rw [hEq]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ⟨a, rfl⟩)

/-- First relative cap product `H_{p+q}(S, A; 𝔽₂) →ₗ H^q(S; 𝔽₂) →ₗ H_p(S, A; 𝔽₂)`. -/
noncomputable def relCapAbs (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ} :
    RelHomology S A (p + q) →ₗ[ZMod 2] Cohomology S q →ₗ[ZMod 2] RelHomology S A p :=
  Submodule.liftQ (relBoundaries S A (p + q))
    { toFun := fun z => Submodule.liftQ (coboundaries S q)
        { toFun := fun β => relHomologyMk S A p ⟨chainCap S z.1 β.1, chainCap_mem_relCycles S A z β⟩
          map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => by rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
        (by cases q with
          | zero => simp [coboundaries]
          | succ q' => rintro _ ⟨γ, rfl⟩
                       exact (Submodule.Quotient.mk_eq_zero _).mpr (relCapAbs_coboundary_mem S A z γ))
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change relHomologyMk S A p _ = relHomologyMk S A p _ + relHomologyMk S A p _
        rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change relHomologyMk S A p _ = c • relHomologyMk S A p _
        rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (sup_le
      (by rintro _ ⟨w, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
          refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left
            ⟨chainCap S (chainCast S (Nat.add_right_comm p q 1) w) β.1, Subtype.ext ?_⟩)
          change boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q 1) w) β.1) =
            chainCap S (boundary S (p + q) w) β.1
          rw [boundary_chainCap, show coboundary S q β.1 = 0 from β.2, map_zero, add_zero])
      (by rintro _ ⟨a, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
          refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right
            ⟨chainCap (A : SSet.{u}) a (cochainMap A.ι q β.1), Subtype.ext (chainMap_chainCap A.ι a β.1)⟩)))

@[simp] lemma relCapAbs_mk (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (z : relCycles S A (p + q)) (β : cocycles S q) :
    relCapAbs S A (relHomologyMk S A (p + q) z) (cohomologyMk S q β) =
      relHomologyMk S A p ⟨chainCap S z.1 β.1, chainCap_mem_relCycles S A z β⟩ := rfl

private lemma chainCap_mem_cycles_of_rel (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (z : relCycles S A (p + q)) (β : relCocycles S A q) : chainCap S z.1 β.1 ∈ cycles S p := by
  cases p with
  | zero => trivial
  | succ p' =>
    change boundary S p' (chainCap S z.1 β.1) = 0
    let z' := chainCast S (Nat.add_right_comm p' 1 q) z.1
    have hz : chainCast S (Nat.add_right_comm p' q 1) z' = z.1 := by simp only [z', chainCast_trans, chainCast_refl]
    rw [← hz, boundary_chainCap, show coboundary S q β.1 = 0 from β.2.2, map_zero, add_zero]
    exact chainCap_eq_zero_of_subcomplex_rel S A
      (boundary_chainCast_of_mem_relCycles S A (Nat.add_right_comm p' 1 q) z.2) β.2.1

/-- Second relative cap product `H_{p+q}(S, A; 𝔽₂) →ₗ H^q(S, A; 𝔽₂) →ₗ H_p(S; 𝔽₂)`. -/
noncomputable def relCapRel (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ} :
    RelHomology S A (p + q) →ₗ[ZMod 2] RelCohomology S A q →ₗ[ZMod 2] Homology S p :=
  Submodule.liftQ (relBoundaries S A (p + q))
    { toFun := fun z => Submodule.liftQ (relCoboundaries S A q)
        { toFun := fun β => homologyMk S p ⟨chainCap S z.1 β.1, chainCap_mem_cycles_of_rel S A z β⟩
          map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => by rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
        (by cases q with
          | zero => simp [relCoboundaries]
          | succ q' =>
            rintro _ ⟨γ, rfl⟩
            refine (Submodule.Quotient.mk_eq_zero _).mpr
              ⟨chainCap S (chainCast S (Nat.add_right_comm p q' 1) z.1) γ.1, Subtype.ext ?_⟩
            change boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q' 1) z.1) γ.1) =
              chainCap S z.1 (coboundary S q' γ.1)
            have hmem : boundary S (p + q') z.1 ∈ subcomplexChains S A (p + q') := z.2
            rw [boundary_chainCap, chainCap_eq_zero_of_subcomplex_rel S A hmem γ.2, zero_add])
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change homologyMk S p _ = homologyMk S p _ + homologyMk S p _
        rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => by
        change homologyMk S p _ = c • homologyMk S p _
        rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (sup_le
      (by rintro _ ⟨w, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
          refine (Submodule.Quotient.mk_eq_zero _).mpr
            ⟨chainCap S (chainCast S (Nat.add_right_comm p q 1) w) β.1, Subtype.ext ?_⟩
          change boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q 1) w) β.1) =
            chainCap S (boundary S (p + q) w) β.1
          rw [boundary_chainCap, show coboundary S q β.1 = 0 from β.2.2, map_zero, add_zero])
      (by rintro _ ⟨a, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
          refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, Subtype.ext ?_⟩
          change boundary S p 0 = chainCap S (chainMap A.ι (p + q) a) β.1
          rw [map_zero, chainCap_eq_zero_of_subcomplex_rel S A ⟨a, rfl⟩ β.2.1]))

@[simp] lemma relCapRel_mk (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (z : relCycles S A (p + q)) (β : relCocycles S A q) :
    relCapRel S A (relHomologyMk S A (p + q) z) (relCohomologyMk S A q β) =
      homologyMk S p ⟨chainCap S z.1 β.1, chainCap_mem_cycles_of_rel S A z β⟩ := rfl

/-- Relative Kronecker–cup–cap adjointness (first version):
`⟨α, z ∩ β⟩_{S,A} = ⟨α ⌣ β, z⟩_{S,A}`. -/
theorem relKronecker_relCapAbs (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (α : RelCohomology S A p) (z : RelHomology S A (p + q)) (β : Cohomology S q) :
    relKronecker S A p α (relCapAbs S A z β) =
      relKronecker S A (p + q) (cupRelLeft S A α β) z :=
  Quotient.inductionOn' α fun α => Quotient.inductionOn' z fun z =>
    Quotient.inductionOn' β fun β => kronecker_chainCap S α.1 z.1 β.1

/-- Relative Kronecker–cup–cap adjointness (second version):
`⟨α, z ∩ β⟩_S = ⟨α ⌣ β, z⟩_{S,A}`. -/
theorem kronecker_relCapRel (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (α : Cohomology S p) (z : RelHomology S A (p + q)) (β : RelCohomology S A q) :
    homologyKronecker S p α (relCapRel S A z β) =
      relKronecker S A (p + q) (cupRelRight S A α β) z :=
  Quotient.inductionOn' α fun α => Quotient.inductionOn' z fun z =>
    Quotient.inductionOn' β fun β => kronecker_chainCap S α.1 z.1 β.1

/-- Relative cap associativity: `(z ∩ β) ∩ α = z ∩ (α ⌣ β)` on `H_*(S, A)`. -/
theorem relCapAbs_assoc (S : SSet.{u}) (A : S.Subcomplex) {p q r : ℕ}
    (z : RelHomology S A ((p + q) + r)) (β : Cohomology S r) (α : Cohomology S q) :
    relCapAbs S A (relCapAbs S A z β) α =
      relCapAbs S A (relHomologyCast S A (Nat.add_assoc p q r) z) (cup S α β) := by
  refine Quotient.inductionOn' z fun z => Quotient.inductionOn' β fun β =>
    Quotient.inductionOn' α fun α => ?_
  change relHomologyMk S A p _ =
    relCapAbs S A (relHomologyCast S A (Nat.add_assoc p q r) (relHomologyMk S A _ z))
      (cup S (cohomologyMk S q α) (cohomologyMk S r β))
  rw [relHomologyCast_mk, cup_mk, relCapAbs_mk]
  congr 1; exact Subtype.ext (chainCap_assoc S z.1 β.1 α.1)

/-- Mixed relative cap associativity: `(z ∩ β) ∩ α = z ∩ (α ⌣ β)` landing in `H_p(S)`. -/
theorem relCapRel_assoc (S : SSet.{u}) (A : S.Subcomplex) {p q r : ℕ}
    (z : RelHomology S A ((p + q) + r)) (β : RelCohomology S A r) (α : Cohomology S q) :
    cap S (relCapRel S A z β) α =
      relCapRel S A (relHomologyCast S A (Nat.add_assoc p q r) z) (cupRelRight S A α β) := by
  refine Quotient.inductionOn' z fun z => Quotient.inductionOn' β fun β =>
    Quotient.inductionOn' α fun α => ?_
  change homologyMk S p _ =
    relCapRel S A (relHomologyCast S A (Nat.add_assoc p q r) (relHomologyMk S A _ z))
      (cupRelRight S A (cohomologyMk S q α) (relCohomologyMk S A r β))
  rw [relHomologyCast_mk, cupRelRight_mk, relCapRel_mk]
  congr 1; exact Subtype.ext (chainCap_assoc S z.1 β.1 α.1)

/-- Right unit law for the relative cap product: `z ∩ 1 = z`. -/
theorem relCapAbs_one (S : SSet.{u}) (A : S.Subcomplex) {p : ℕ}
    (z : RelHomology S A (p + 0)) :
    relCapAbs S A z (cohomologyOne S) = z := by
  refine Quotient.inductionOn' z fun z => ?_
  change relHomologyMk S A p _ = relHomologyMk S A p z
  congr 1; exact Subtype.ext (chainCap_one S z.1)

/-! ### 3. Connecting Homomorphisms and Boundary / Coboundary Compatibilities -/

private noncomputable def relCycleBoundaryLift (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    relCycles S A (n + 1) →ₗ[ZMod 2] cycles (A : SSet.{u}) n where
  toFun z := ⟨Classical.choose z.2, by
    cases n with
    | zero => trivial
    | succ k =>
      change boundary (A : SSet.{u}) k (Classical.choose z.2) = 0
      refine chainMap_subcomplex_ι_injective S A k ?_
      rw [chainMap_boundary, Classical.choose_spec z.2, boundary_boundary, map_zero]⟩
  map_add' z₁ z₂ := Subtype.ext <| chainMap_subcomplex_ι_injective S A n <| by
    change chainMap A.ι n (Classical.choose (z₁ + z₂).2) =
      chainMap A.ι n (Classical.choose z₁.2 + Classical.choose z₂.2)
    rw [map_add, Classical.choose_spec (z₁ + z₂).2, Classical.choose_spec z₁.2,
      Classical.choose_spec z₂.2, Submodule.coe_add, map_add]
  map_smul' c z := Subtype.ext <| chainMap_subcomplex_ι_injective S A n <| by
    change chainMap A.ι n (Classical.choose (c • z).2) =
      chainMap A.ι n (c • Classical.choose z.2)
    rw [map_smul, Classical.choose_spec (c • z).2, Classical.choose_spec z.2,
      Submodule.coe_smul, map_smul]

private lemma chainMap_relCycleBoundaryLift (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ)
    (z : relCycles S A (n + 1)) :
    chainMap A.ι n (relCycleBoundaryLift S A n z).1 = boundary S n z.1 :=
  Classical.choose_spec z.2

/-- Homology connecting homomorphism `∂_* : H_{n+1}(S, A; 𝔽₂) →ₗ H_n(A; 𝔽₂)`. -/
noncomputable def boundaryConnect (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    RelHomology S A (n + 1) →ₗ[ZMod 2] Homology (A : SSet.{u}) n :=
  Submodule.liftQ (relBoundaries S A (n + 1))
    ((homologyMk (A : SSet.{u}) n).comp (relCycleBoundaryLift S A n))
    (sup_le
      (by rintro _ ⟨w, rfl⟩
          let bw : relCycles S A (n + 1) := ⟨boundary S (n + 1) w, boundary_mem_relCycles S A _ w⟩
          have h0 : relCycleBoundaryLift S A n bw = 0 := Subtype.ext <|
            chainMap_subcomplex_ι_injective S A n <| by
              rw [chainMap_relCycleBoundaryLift, Submodule.coe_zero, map_zero]
              exact boundary_boundary S n w
          change homologyMk (A : SSet.{u}) n (relCycleBoundaryLift S A n bw) = 0; rw [h0, map_zero])
      (by rintro _ ⟨a, rfl⟩
          refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨a, Subtype.ext ?_⟩
          refine chainMap_subcomplex_ι_injective S A n ?_
          rw [chainMap_relCycleBoundaryLift]; exact chainMap_boundary A.ι n a))

/-- Boundary compatibility of the cap product:
`∂_* (z ∩ α) = (∂_* z) ∩ (i^* α)` for `z ∈ H_{p+q+1}(S, A)` and `α ∈ H^q(S)`. -/
theorem boundaryConnect_relCapAbs (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (z : RelHomology S A (p + (q + 1))) (α : Cohomology S q) :
    boundaryConnect S A p (relCapAbs S A (relHomologyCast S A (Nat.add_right_comm p q 1) z) α) =
      cap (A : SSet.{u}) (boundaryConnect S A (p + q) z) (cohomologyMap A.ι q α) := by
  refine Quotient.inductionOn' z fun z => Quotient.inductionOn' α fun α => ?_
  change boundaryConnect S A p
    (relCapAbs S A (relHomologyCast S A (Nat.add_right_comm p q 1) (relHomologyMk S A _ z))
      (cohomologyMk S q α)) = _
  rw [relHomologyCast_mk, relCapAbs_mk]
  change homologyMk (A : SSet.{u}) p _ = homologyMk (A : SSet.{u}) p _
  congr 1; refine Subtype.ext (chainMap_subcomplex_ι_injective S A p ?_)
  rw [chainMap_relCycleBoundaryLift]
  change boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q 1) z.1) α.1) =
    chainMap A.ι p (chainCap (A : SSet.{u}) (relCycleBoundaryLift S A (p + q) z).1 (cochainMap A.ι q α.1))
  rw [boundary_chainCap, show coboundary S q α.1 = 0 from α.2, map_zero, add_zero,
    chainMap_chainCap, chainMap_relCycleBoundaryLift]

open Classical in
/-- Zero-extension of a cochain on `A` to a cochain on `S`. -/
noncomputable def extendZero (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Mod2Cochain (A : SSet.{u}) n →ₗ[ZMod 2] Mod2Cochain S n where
  toFun x σ := if h : σ ∈ A.obj (op ⦋n⦌) then x ⟨σ, h⟩ else 0
  map_add' _ _ := by funext σ; by_cases h : σ ∈ A.obj (op ⦋n⦌) <;> simp [h]; rfl
  map_smul' _ _ := by funext σ; by_cases h : σ ∈ A.obj (op ⦋n⦌) <;> simp [h]; rfl

lemma cochainMap_extendZero (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ)
    (x : Mod2Cochain (A : SSet.{u}) n) : cochainMap A.ι n (extendZero S A n x) = x := by
  classical
  funext ⟨σ, hσ⟩
  change (if h : σ ∈ A.obj (op ⦋n⦌) then x ⟨σ, h⟩ else 0) = x ⟨σ, hσ⟩; rw [dif_pos hσ]

/-- Cohomology connecting homomorphism `δ^* : H^n(A; 𝔽₂) →ₗ H^{n+1}(S, A; 𝔽₂)`. -/
noncomputable def coboundaryConnect (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Cohomology (A : SSet.{u}) n →ₗ[ZMod 2] RelCohomology S A (n + 1) :=
  Submodule.liftQ (coboundaries (A : SSet.{u}) n)
    { toFun := fun x => relCohomologyMk S A (n + 1) ⟨coboundary S n (extendZero S A n x.1),
        ⟨by change cochainMap A.ι (n + 1) (coboundary S n (extendZero S A n x.1)) = 0
            rw [cochainMap_coboundary, cochainMap_extendZero]; exact x.2,
         coboundary_coboundary S n _⟩⟩
      map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun _ _ => by rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (by cases n with
      | zero => simp [coboundaries]
      | succ k =>
        rintro _ ⟨y, rfl⟩
        have hdiff : extendZero S A (k + 1) (coboundary (A : SSet.{u}) k y) +
            coboundary S k (extendZero S A k y) ∈ relCochains S A (k + 1) := by
          change cochainMap A.ι (k + 1) _ = 0
          rw [map_add, cochainMap_extendZero, cochainMap_coboundary, cochainMap_extendZero]
          funext σ; exact zmod2_add_self _
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext ?_⟩
        change coboundary S (k + 1) (extendZero S A (k + 1) (coboundary (A : SSet.{u}) k y) +
            coboundary S k (extendZero S A k y)) =
          coboundary S (k + 1) (extendZero S A (k + 1) (coboundary (A : SSet.{u}) k y))
        rw [map_add, coboundary_coboundary, add_zero])

/-- Relative cup–coboundary compatibility:
`δ^* (i^* a ⌣ x) = a ⌣ δ^* x` in `H^{p+q+1}(S, A; 𝔽₂)` for `a ∈ H^p(S)` and `x ∈ H^q(A)`. -/
theorem coboundaryConnect_cup (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (a : Cohomology S p) (x : Cohomology (A : SSet.{u}) q) :
    coboundaryConnect S A (p + q) (cup (A : SSet.{u}) (cohomologyMap A.ι p a) x) =
      cupRelRight S A a (coboundaryConnect S A q x) := by
  refine Quotient.inductionOn' a fun a => Quotient.inductionOn' x fun x => ?_
  let lhs : relCocycles S A (p + (q + 1)) :=
    ⟨coboundary S (p + q) (extendZero S A (p + q) (cochainCup (A : SSet.{u}) (cochainMap A.ι p a.1) x.1)),
      ⟨by change cochainMap A.ι (p + q + 1) _ = 0
          rw [cochainMap_coboundary, cochainMap_extendZero, coboundary_cochainCup,
            ← cochainMap_coboundary, show coboundary S p a.1 = 0 from a.2,
            show coboundary (A : SSet.{u}) q x.1 = 0 from x.2]; simp,
       coboundary_coboundary S (p + q) _⟩⟩
  let rhs : relCocycles S A (p + (q + 1)) :=
    ⟨cochainCup S a.1 (coboundary S q (extendZero S A q x.1)),
      ⟨cochainCup_mem_relCochains_right S A a.1 (by
          change cochainMap A.ι (q + 1) _ = 0
          rw [cochainMap_coboundary, cochainMap_extendZero]; exact x.2),
       by change coboundary S (p + (q + 1)) _ = 0
          rw [coboundary_cochainCup, show coboundary S p a.1 = 0 from a.2,
            coboundary_coboundary]; simp⟩⟩
  change relCohomologyMk S A (p + (q + 1)) lhs = relCohomologyMk S A (p + (q + 1)) rhs
  rw [← sub_eq_zero, ← map_sub]
  have hdiff : extendZero S A (p + q) (cochainCup (A : SSet.{u}) (cochainMap A.ι p a.1) x.1) +
      cochainCup S a.1 (extendZero S A q x.1) ∈ relCochains S A (p + q) := by
    change cochainMap A.ι (p + q) _ = 0
    rw [map_add, cochainMap_extendZero, cochainMap_cochainCup, cochainMap_extendZero]
    funext σ; exact zmod2_add_self _
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext ?_⟩
  change coboundary S (p + q)
      (extendZero S A (p + q) (cochainCup (A : SSet.{u}) (cochainMap A.ι p a.1) x.1) +
        cochainCup S a.1 (extendZero S A q x.1)) = lhs.1 - rhs.1
  rw [map_add, coboundary_cochainCup, show coboundary S p a.1 = 0 from a.2,
    map_zero, LinearMap.zero_apply, map_zero, zero_add]
  funext σ; exact (zmod2_sub_eq_add _ _).symm

/-! ### 4. Nonzero Sanity Checks on `(Δ[2], ∂Δ[2])` -/

/-- Fundamental 2-simplex of `Δ[2]`. -/
def stdSimplexTwoTop : (Δ[2] : SSet.{0}) _⦋2⦌ := SSet.stdSimplex.objMk OrderHom.id

open Classical in
/-- Indicator 1-cochain on `Δ[2]` supported on the front 1-face `(0, 1)`. -/
noncomputable def stdSimplexTwoFrontCochain : Mod2Cochain (Δ[2] : SSet.{0}) 1 := fun τ =>
  if τ = (Δ[2] : SSet.{0}).map (frontFace 1 1).op stdSimplexTwoTop then 1 else 0

open Classical in
/-- Indicator 1-cochain on `Δ[2]` supported on the back 1-face `(1, 2)`. -/
noncomputable def stdSimplexTwoBackCochain : Mod2Cochain (Δ[2] : SSet.{0}) 1 := fun τ =>
  if τ = (Δ[2] : SSet.{0}).map (backFace 1 1).op stdSimplexTwoTop then 1 else 0

/-- Cochain-level sanity check: `α₁ ⌣ β₁`, `σ₂ ∩ β₁`, and Kronecker adjointness are all `1 ≠ 0`
on the standard 2-simplex `Δ[2]`. -/
theorem stdSimplexTwo_cochain_cup_cap_sanity :
    cochainCup (Δ[2] : SSet.{0}) stdSimplexTwoFrontCochain stdSimplexTwoBackCochain stdSimplexTwoTop = 1 ∧
      chainCap (Δ[2] : SSet.{0}) (simplexChain (Δ[2] : SSet.{0}) stdSimplexTwoTop) stdSimplexTwoBackCochain =
        simplexChain (Δ[2] : SSet.{0}) ((Δ[2] : SSet.{0}).map (frontFace 1 1).op stdSimplexTwoTop) ∧
      kronecker (Δ[2] : SSet.{0}) 1 stdSimplexTwoFrontCochain
        (chainCap (Δ[2] : SSet.{0}) (simplexChain (Δ[2] : SSet.{0}) stdSimplexTwoTop)
          stdSimplexTwoBackCochain) = 1 := by
  have hF : stdSimplexTwoFrontCochain ((Δ[2] : SSet.{0}).map (frontFace 1 1).op stdSimplexTwoTop) = 1 := by
    unfold stdSimplexTwoFrontCochain; exact if_pos rfl
  have hB : stdSimplexTwoBackCochain ((Δ[2] : SSet.{0}).map (backFace 1 1).op stdSimplexTwoTop) = 1 := by
    unfold stdSimplexTwoBackCochain; exact if_pos rfl
  refine ⟨by rw [cochainCup_apply, hF, hB, mul_one], by rw [chainCap_simplexChain, hB, one_smul],
    by rw [kronecker_chainCap, kronecker_simplexChain, cochainCup_apply, hF, hB, mul_one]⟩

private lemma stdSimplexTwo_boundary_mem :
    simplexChain (Δ[2] : SSet.{0}) stdSimplexTwoTop ∈
      relCycles (Δ[2] : SSet.{0}) (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) 2 := by
  change boundary (Δ[2] : SSet.{0}) 1 (simplexChain (Δ[2] : SSet.{0}) stdSimplexTwoTop) ∈
    subcomplexChains (Δ[2] : SSet.{0}) ∂Δ[2] 1
  rw [simplexChain, boundary_single]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : (Δ[2] : SSet.{0}).δ i stdSimplexTwoTop ∈
      (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
    rw [SSet.boundary_obj_eq_univ 1 2 (by omega)]; trivial
  exact ⟨Finsupp.single ⟨(Δ[2] : SSet.{0}).δ i stdSimplexTwoTop, hmem⟩ 1,
    chainMap_single (S₁ := (∂Δ[2] : SSet.{0})) (S₂ := (Δ[2] : SSet.{0})) ∂Δ[2].ι 1
      ⟨(Δ[2] : SSet.{0}).δ i stdSimplexTwoTop, hmem⟩ 1⟩

/-- Fundamental relative 2-homology class `μ₂ ∈ H_2(Δ[2], ∂Δ[2]; 𝔽₂)`. -/
noncomputable def stdSimplexTwoFundClass :
    RelHomology (Δ[2] : SSet.{0}) (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) 2 :=
  relHomologyMk (Δ[2] : SSet.{0}) ∂Δ[2] 2 ⟨simplexChain (Δ[2] : SSet.{0}) stdSimplexTwoTop,
    stdSimplexTwo_boundary_mem⟩

open Classical in
/-- Fundamental relative 2-cocycle `u₂` on `(Δ[2], ∂Δ[2])` supported on `stdSimplexTwoTop`. -/
noncomputable def stdSimplexTwoTopCochain : Mod2Cochain (Δ[2] : SSet.{0}) 2 := fun τ =>
  if τ = stdSimplexTwoTop then 1 else 0

private lemma stdSimplexTwoTopCochain_mem_relCocycles :
    stdSimplexTwoTopCochain ∈ relCocycles (Δ[2] : SSet.{0}) (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) 2 := by
  refine ⟨funext fun ⟨τ, hτ⟩ => if_neg fun heq => by subst heq; exact SSet.stdSimplex.notMem_boundary 2 hτ, ?_⟩
  funext τ
  change ∑ i : Fin 4, (if (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoTop then (1 : ZMod 2) else 0) = 0
  let f : Fin 4 →o Fin 3 := SSet.stdSimplex.asOrderHom τ
  have hiff : ∀ i : Fin 4, (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoTop ↔
      (f (i.succAbove 0) = 0 ∧ f (i.succAbove 1) = 1 ∧ f (i.succAbove 2) = 2) := fun i =>
    ⟨fun h => let hord := congrArg SSet.stdSimplex.asOrderHom h
      ⟨congrArg (fun g : Fin 3 →o Fin 3 => g 0) hord,
       congrArg (fun g : Fin 3 →o Fin 3 => g 1) hord,
       congrArg (fun g : Fin 3 →o Fin 3 => g 2) hord⟩,
     fun ⟨h0, h1, h2⟩ => SSet.stdSimplex.objEquiv.injective <| by
       ext x; fin_cases x
       · exact congrArg Fin.val h0
       · exact congrArg Fin.val h1
       · exact congrArg Fin.val h2⟩
  have hdec : ∀ (a b c d : Fin 3), a ≤ b → b ≤ c → c ≤ d →
      (∑ i : Fin 4, if (![a, b, c, d] (i.succAbove 0) = 0 ∧ ![a, b, c, d] (i.succAbove 1) = 1 ∧
        ![a, b, c, d] (i.succAbove 2) = 2) then (1 : ZMod 2) else 0) = 0 := by decide
  have hv : ∀ j : Fin 4, f j = ![f 0, f 1, f 2, f 3] j := fun j => by fin_cases j <;> rfl
  calc ∑ i : Fin 4, (if (Δ[2] : SSet.{0}).δ i τ = stdSimplexTwoTop then (1 : ZMod 2) else 0)
      = ∑ i : Fin 4, (if (![f 0, f 1, f 2, f 3] (i.succAbove 0) = 0 ∧
          ![f 0, f 1, f 2, f 3] (i.succAbove 1) = 1 ∧
          ![f 0, f 1, f 2, f 3] (i.succAbove 2) = 2) then (1 : ZMod 2) else 0) :=
        Finset.sum_congr rfl fun i _ => by simp only [hiff i, ← hv]
    _ = 0 := hdec (f 0) (f 1) (f 2) (f 3)
        (f.monotone (by decide)) (f.monotone (by decide)) (f.monotone (by decide))

/-- Fundamental relative 2-cohomology class `u₂ ∈ H^2(Δ[2], ∂Δ[2]; 𝔽₂)`. -/
noncomputable def stdSimplexTwoTopClass :
    RelCohomology (Δ[2] : SSet.{0}) (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) 2 :=
  relCohomologyMk (Δ[2] : SSet.{0}) ∂Δ[2] 2 ⟨stdSimplexTwoTopCochain, stdSimplexTwoTopCochain_mem_relCocycles⟩

/-- Relative homology/cohomology sanity check on `(Δ[2], ∂Δ[2])`:
`⟨u₂, μ₂⟩ = 1`, `⟨1, μ₂ ∩ u₂⟩ = ⟨1 ⌣ u₂, μ₂⟩ = 1`, and `⟨u₂, μ₂ ∩ 1⟩ = 1`. -/
theorem stdSimplexTwo_relCap_sanity :
    relKronecker (Δ[2] : SSet.{0}) ∂Δ[2] 2 stdSimplexTwoTopClass stdSimplexTwoFundClass = 1 ∧
      homologyKronecker (Δ[2] : SSet.{0}) 0 (cohomologyOne (Δ[2] : SSet.{0}))
        (relCapRel (Δ[2] : SSet.{0}) ∂Δ[2] (p := 0) (q := 2) stdSimplexTwoFundClass stdSimplexTwoTopClass) = 1 ∧
      relKronecker (Δ[2] : SSet.{0}) ∂Δ[2] 2 stdSimplexTwoTopClass
        (relCapAbs (Δ[2] : SSet.{0}) ∂Δ[2] (p := 2) (q := 0) stdSimplexTwoFundClass (cohomologyOne (Δ[2] : SSet.{0}))) = 1 := by
  have hu : stdSimplexTwoTopCochain stdSimplexTwoTop = 1 := by unfold stdSimplexTwoTopCochain; exact if_pos rfl
  have hpair : relKronecker (Δ[2] : SSet.{0}) ∂Δ[2] 2 stdSimplexTwoTopClass stdSimplexTwoFundClass = 1 := by
    change kronecker (Δ[2] : SSet.{0}) 2 stdSimplexTwoTopCochain
      (simplexChain (Δ[2] : SSet.{0}) stdSimplexTwoTop) = 1
    rw [kronecker_simplexChain, hu]
  refine ⟨hpair, ?_, by rw [relCapAbs_one]; exact hpair⟩
  rw [kronecker_relCapRel]
  change kronecker (Δ[2] : SSet.{0}) 2 (cochainCup (Δ[2] : SSet.{0}) (cochainOne (Δ[2] : SSet.{0}))
    stdSimplexTwoTopCochain) (simplexChain (Δ[2] : SSet.{0}) stdSimplexTwoTop) = 1
  rw [kronecker_simplexChain, cochainCup_apply]
  have hback : backFace 0 2 = 𝟙 ⦋2⦌ := by ext i; change 0 + i.1 = i.1; omega
  rw [hback, op_id, (Δ[2] : SSet.{0}).map_id]
  change (1 : ZMod 2) * stdSimplexTwoTopCochain stdSimplexTwoTop = 1; rw [one_mul, hu]

end SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
