/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2RelativeChains

/-!
# Long Exact Sequence of a Pair in Mod-2 Singular Homology and Cohomology

Building on `Mod2RelativeChains`, this module constructs the long exact sequence of a
topological pair `(X, A)` in mod-2 singular homology and cohomology and proves Kronecker
evaluation adjointness between the connecting homomorphisms `∂_*` and `δ^*`.

## Main Definitions and Theorems

1. **Homology long exact sequence of a pair `(X, A)`:** `inclHomologyMap`,
   `quotHomologyMap`, `relBoundaryMap`, `relBoundaryMap_spec`, `exact_incl_quot_homology`,
   `exact_quot_relBoundary_homology`, `quotHomologyMap_zero_surjective`, and
   `exact_relBoundary_incl_homology`.
2. **Cohomology long exact sequence and Kronecker adjointness:** `relInclCohomologyMap`,
   `resCohomologyMap`, `relCoboundaryMap`, `relCoboundaryMap_spec`,
   `relKroneckerEval_relCoboundaryMap`, `exact_relIncl_res_cohomology`,
   `exact_res_relCoboundary_cohomology`, `exact_relCoboundary_relIncl_cohomology`, and
   `relInclCohomologyMap_zero_injective`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology

noncomputable section

/-! ### 1. Long Exact Sequence of a Pair `(X, A)` in Homology -/

section HomologyLES

variable (X : Type) [TopologicalSpace X] (A : Set X)

lemma relChainMk_surjective (n : ℕ) : Function.Surjective (relChainMk X A n) :=
  Submodule.Quotient.mk_surjective _

lemma homologyMk_surjective (n : ℕ) : Function.Surjective (homologyMk X n) :=
  Submodule.Quotient.mk_surjective _

lemma relHomologyMk_surjective (n : ℕ) : Function.Surjective (relHomologyMk X A n) :=
  Submodule.Quotient.mk_surjective _

lemma cohomologyMk_surjective (n : ℕ) : Function.Surjective (cohomologyMk X n) :=
  Submodule.Quotient.mk_surjective _

lemma relCohomologyMk_surjective (n : ℕ) : Function.Surjective (relCohomologyMk X A n) :=
  Submodule.Quotient.mk_surjective _

/-- Homology map `i_* : H_n(A; 𝔽₂) →ₗ[ZMod 2] H_n(X; 𝔽₂)` induced by `A ↪ X`. -/
def inclHomologyMap (n : ℕ) : Mod2Homology A n →ₗ[ZMod 2] Mod2Homology X n :=
  homologyMap (subspaceInclusion A) n

lemma relChainMk_mem_relCycles {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {c : Mod2Chain X n} (hc : c ∈ Mod2Cycles X n) :
    relChainMk X A n c ∈ Mod2RelCycles X A n := by
  cases n with
  | zero => trivial
  | succ n =>
    change relBoundary X A n (relChainMk X A (n + 1) c) = 0
    have hc' : boundary X n c = 0 := hc
    rw [relBoundary_mk, hc', map_zero]

/-- Quotient map `q_* : H_n(X; 𝔽₂) →ₗ[ZMod 2] H_n(X, A; 𝔽₂)`. -/
def quotHomologyMap (n : ℕ) : Mod2Homology X n →ₗ[ZMod 2] Mod2RelHomology X A n :=
  Submodule.mapQ (gradedBoundariesInCycles (boundary X) n)
    (gradedBoundariesInCycles (relBoundary X A) n)
    ((relChainMk X A n).restrict (fun _ hc ↦ relChainMk_mem_relCycles hc))
    (by
      rintro ⟨c, _⟩ ⟨d, hd⟩
      exact ⟨relChainMk X A (n + 1) d, by
        change relBoundary X A n (relChainMk X A (n + 1) d) = relChainMk X A n c
        rw [relBoundary_mk, hd]; rfl⟩)

@[simp] lemma quotHomologyMap_mk (n : ℕ) (z : Mod2Cycles X n) :
    quotHomologyMap X A n (homologyMk X n z) =
      relHomologyMk X A n ⟨relChainMk X A n z.1, relChainMk_mem_relCycles z.2⟩ := rfl

lemma quotHomologyMap_zero_surjective : Function.Surjective (quotHomologyMap X A 0) := by
  intro y
  obtain ⟨⟨z, _⟩, rfl⟩ := relHomologyMk_surjective X A 0 y
  obtain ⟨c, rfl⟩ := relChainMk_surjective X A 0 z
  exact ⟨homologyMk X 0 ⟨c, trivial⟩, rfl⟩

lemma preimage_boundary_mem_cycles {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {c : Mod2Chain X (n + 1)} {a : Mod2Chain A n}
    (ha : chainMap (subspaceInclusion A) n a = boundary X n c) : a ∈ Mod2Cycles A n := by
  cases n with
  | zero => trivial
  | succ n =>
    change boundary A n a = 0
    apply chainMap_injective (f := subspaceInclusion A) Subtype.val_injective n
    rw [map_zero, ← boundary_chainMap, ha, boundary_boundary]

lemma relBoundary_witness_exists {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (z : Mod2RelCycles X A (n + 1)) :
    ∃ (c : Mod2Chain X (n + 1)) (a : Mod2Chain A n),
      relChainMk X A (n + 1) c = z.1 ∧ chainMap (subspaceInclusion A) n a = boundary X n c := by
  obtain ⟨c, hc⟩ := relChainMk_surjective X A (n + 1) z.1
  have hz : relBoundary X A n (relChainMk X A (n + 1) c) = 0 := by rw [hc]; exact z.2
  rw [relBoundary_mk] at hz
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (subspaceChains X A n)).mp hz
  exact ⟨c, a, hc, ha⟩

private lemma relBoundary_class_eq {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {c₁ c₂ : Mod2Chain X (n + 1)} {a₁ a₂ : Mod2Chain A n}
    (hc : relChainMk X A (n + 1) c₁ = relChainMk X A (n + 1) c₂)
    (ha₁ : chainMap (subspaceInclusion A) n a₁ = boundary X n c₁)
    (ha₂ : chainMap (subspaceInclusion A) n a₂ = boundary X n c₂) :
    homologyMk A n ⟨a₁, preimage_boundary_mem_cycles ha₁⟩ =
      homologyMk A n ⟨a₂, preimage_boundary_mem_cycles ha₂⟩ := by
  rw [← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff]
  have hsub : c₁ - c₂ ∈ subspaceChains X A (n + 1) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change relChainMk X A (n + 1) (c₁ - c₂) = 0
    rw [map_sub, sub_eq_zero]; exact hc
  obtain ⟨b, hb⟩ := hsub
  refine ⟨b, chainMap_injective (f := subspaceInclusion A) Subtype.val_injective n ?_⟩
  rw [← boundary_chainMap, hb, map_sub, ← ha₁, ← ha₂, ← map_sub]; rfl

private def relBoundaryOnCycles (n : ℕ) :
    Mod2RelCycles X A (n + 1) →ₗ[ZMod 2] Mod2Homology A n where
  toFun z :=
    let h := relBoundary_witness_exists z
    homologyMk A n ⟨h.choose_spec.choose, preimage_boundary_mem_cycles h.choose_spec.choose_spec.2⟩
  map_add' z₁ z₂ := by
    have h₁ := (relBoundary_witness_exists z₁).choose_spec.choose_spec
    have h₂ := (relBoundary_witness_exists z₂).choose_spec.choose_spec
    have h₁₂ := (relBoundary_witness_exists (z₁ + z₂)).choose_spec.choose_spec
    have hc : relChainMk X A (n + 1) (relBoundary_witness_exists (z₁ + z₂)).choose =
        relChainMk X A (n + 1)
          ((relBoundary_witness_exists z₁).choose + (relBoundary_witness_exists z₂).choose) := by
      rw [h₁₂.1, map_add, h₁.1, h₂.1]; rfl
    have ha : chainMap (subspaceInclusion A) n
        ((relBoundary_witness_exists z₁).choose_spec.choose +
          (relBoundary_witness_exists z₂).choose_spec.choose) =
        boundary X n
          ((relBoundary_witness_exists z₁).choose + (relBoundary_witness_exists z₂).choose) := by
      rw [map_add, map_add, h₁.2, h₂.2]
    exact relBoundary_class_eq hc h₁₂.2 ha
  map_smul' r z := by
    have h := (relBoundary_witness_exists z).choose_spec.choose_spec
    have hr := (relBoundary_witness_exists (r • z)).choose_spec.choose_spec
    have hc : relChainMk X A (n + 1) (relBoundary_witness_exists (r • z)).choose =
        relChainMk X A (n + 1) (r • (relBoundary_witness_exists z).choose) := by
      rw [hr.1, map_smul, h.1]; rfl
    have ha : chainMap (subspaceInclusion A) n (r • (relBoundary_witness_exists z).choose_spec.choose) =
        boundary X n (r • (relBoundary_witness_exists z).choose) := by
      rw [map_smul, map_smul, h.2]
    exact relBoundary_class_eq hc hr.2 ha

/-- Connecting homomorphism `∂_* : H_{n+1}(X, A; 𝔽₂) →ₗ[ZMod 2] H_n(A; 𝔽₂)`. -/
def relBoundaryMap (n : ℕ) : Mod2RelHomology X A (n + 1) →ₗ[ZMod 2] Mod2Homology A n :=
  Submodule.liftQ (gradedBoundariesInCycles (relBoundary X A) (n + 1)) (relBoundaryOnCycles X A n)
    (by
      rintro z ⟨d, hd⟩
      obtain ⟨d', rfl⟩ := relChainMk_surjective X A (n + 2) d
      have h := (relBoundary_witness_exists z).choose_spec.choose_spec
      have hdz : relChainMk X A (n + 1) (boundary X (n + 1) d') = z.1 := by
        simpa [relBoundary_mk] using hd
      have hc : relChainMk X A (n + 1) (relBoundary_witness_exists z).choose =
          relChainMk X A (n + 1) (boundary X (n + 1) d') := h.1.trans hdz.symm
      have ha0 : chainMap (subspaceInclusion A) n (0 : Mod2Chain A n) =
          boundary X n (boundary X (n + 1) d') := by rw [map_zero, boundary_boundary]
      exact (relBoundary_class_eq hc h.2 ha0).trans (map_zero _))

lemma relBoundaryMap_spec {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {c : Mod2Chain X (n + 1)} {a : Mod2Chain A n}
    (hc : relChainMk X A (n + 1) c ∈ Mod2RelCycles X A (n + 1))
    (ha : chainMap (subspaceInclusion A) n a = boundary X n c) :
    relBoundaryMap X A n (relHomologyMk X A (n + 1) ⟨relChainMk X A (n + 1) c, hc⟩) =
      homologyMk A n ⟨a, preimage_boundary_mem_cycles ha⟩ := by
  have h := (relBoundary_witness_exists ⟨relChainMk X A (n + 1) c, hc⟩).choose_spec.choose_spec
  exact relBoundary_class_eq h.1 h.2 ha

/-- Exactness of `H_n(A; 𝔽₂) → H_n(X; 𝔽₂) → H_n(X, A; 𝔽₂)` at `H_n(X; 𝔽₂)`. -/
theorem exact_incl_quot_homology (n : ℕ) :
    LinearMap.range (inclHomologyMap X A n) = LinearMap.ker (quotHomologyMap X A n) := by
  ext y
  obtain ⟨z, rfl⟩ := homologyMk_surjective X n y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := homologyMk_surjective A n x
    rw [LinearMap.mem_ker, ← hx]
    change relHomologyMk X A n ⟨relChainMk X A n (chainMap (subspaceInclusion A) n w.1), _⟩ = 0
    rw [relHomologyMk_eq_zero_iff]
    change relChainMk X A n (chainMap (subspaceInclusion A) n w.1) ∈ Mod2RelBoundaries X A n
    have h0 : relChainMk X A n (chainMap (subspaceInclusion A) n w.1) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨w.1, rfl⟩
    rw [h0]; exact Submodule.zero_mem _
  · intro hy
    rw [LinearMap.mem_ker] at hy
    obtain ⟨d, hd⟩ := (relHomologyMk_eq_zero_iff _).mp hy
    obtain ⟨d', rfl⟩ := relChainMk_surjective X A (n + 1) d
    have hsub : z.1 - boundary X n d' ∈ subspaceChains X A n := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change relChainMk X A n (z.1 - boundary X n d') = 0
      rw [map_sub, sub_eq_zero]
      exact (by simpa [relBoundary_mk] using hd : relChainMk X A n (boundary X n d') = relChainMk X A n z.1).symm
    obtain ⟨a, ha⟩ := hsub
    have ha_cyc : a ∈ Mod2Cycles A n := by
      cases n with
      | zero => trivial
      | succ n =>
        change boundary A n a = 0
        apply chainMap_injective (f := subspaceInclusion A) Subtype.val_injective n
        have hz : boundary X n z.1 = 0 := z.2
        rw [map_zero, ← boundary_chainMap, ha, map_sub, hz, boundary_boundary, sub_self]
    refine ⟨homologyMk A n ⟨a, ha_cyc⟩, ?_⟩
    rw [← sub_eq_zero]
    change homologyMk X n (⟨chainMap (subspaceInclusion A) n a, _⟩ - z) = 0
    rw [homologyMk_eq_zero_iff]
    refine ⟨-d', ?_⟩
    change boundary X n (-d') = chainMap (subspaceInclusion A) n a - z.1
    rw [map_neg, ha, sub_sub_cancel_left]

/-- Exactness of `H_{n+1}(X; 𝔽₂) → H_{n+1}(X, A; 𝔽₂) → H_n(A; 𝔽₂)` at `H_{n+1}(X, A; 𝔽₂)`. -/
theorem exact_quot_relBoundary_homology (n : ℕ) :
    LinearMap.range (quotHomologyMap X A (n + 1)) = LinearMap.ker (relBoundaryMap X A n) := by
  ext y
  obtain ⟨z, rfl⟩ := relHomologyMk_surjective X A (n + 1) y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := homologyMk_surjective X (n + 1) x
    rw [LinearMap.mem_ker, ← hx]
    have ha0 : chainMap (subspaceInclusion A) n (0 : Mod2Chain A n) = boundary X n w.1 := by
      rw [map_zero]; exact (LinearMap.mem_ker.mp w.2).symm
    exact (relBoundaryMap_spec (relChainMk_mem_relCycles w.2) ha0).trans (map_zero _)
  · intro hy
    obtain ⟨c, a, hc, ha⟩ := relBoundary_witness_exists z
    have hzc : z = ⟨relChainMk X A (n + 1) c, by rw [hc]; exact z.2⟩ := Subtype.ext hc.symm
    rw [LinearMap.mem_ker] at hy
    rw [hzc, relBoundaryMap_spec _ ha, homologyMk_eq_zero_iff] at hy
    obtain ⟨b, hb⟩ := hy
    let c' : Mod2Chain X (n + 1) := c - chainMap (subspaceInclusion A) (n + 1) b
    have hc'_cyc : c' ∈ Mod2Cycles X (n + 1) := by
      change boundary X n (c - chainMap (subspaceInclusion A) (n + 1) b) = 0
      rw [map_sub, boundary_chainMap, hb, ha, sub_self]
    refine ⟨homologyMk X (n + 1) ⟨c', hc'_cyc⟩, ?_⟩
    rw [quotHomologyMap_mk, hzc]
    congr 1; apply Subtype.ext
    have hb0 : relChainMk X A (n + 1) (chainMap (subspaceInclusion A) (n + 1) b) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, rfl⟩
    change relChainMk X A (n + 1) (c - chainMap (subspaceInclusion A) (n + 1) b) =
      relChainMk X A (n + 1) c
    rw [map_sub, hb0, sub_zero]

/-- Exactness of `H_{n+1}(X, A; 𝔽₂) → H_n(A; 𝔽₂) → H_n(X; 𝔽₂)` at `H_n(A; 𝔽₂)`. -/
theorem exact_relBoundary_incl_homology (n : ℕ) :
    LinearMap.range (relBoundaryMap X A n) = LinearMap.ker (inclHomologyMap X A n) := by
  ext y
  obtain ⟨z, rfl⟩ := homologyMk_surjective A n y
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨u, rfl⟩ := relHomologyMk_surjective X A (n + 1) w
    obtain ⟨c, a, hc, ha⟩ := relBoundary_witness_exists u
    have hu : u = ⟨relChainMk X A (n + 1) c, by rw [hc]; exact u.2⟩ := Subtype.ext hc.symm
    rw [LinearMap.mem_ker, ← hw, hu, relBoundaryMap_spec _ ha]
    change homologyMk X n ⟨chainMap (subspaceInclusion A) n a, _⟩ = 0
    rw [homologyMk_eq_zero_iff]; exact ⟨c, ha.symm⟩
  · intro hy
    rw [LinearMap.mem_ker] at hy
    obtain ⟨c, hc⟩ := (homologyMk_eq_zero_iff _).mp hy
    have hrel : relChainMk X A (n + 1) c ∈ Mod2RelCycles X A (n + 1) := by
      change relBoundary X A n (relChainMk X A (n + 1) c) = 0
      rw [relBoundary_mk, hc]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z.1, rfl⟩
    exact ⟨relHomologyMk X A (n + 1) ⟨relChainMk X A (n + 1) c, hrel⟩,
      relBoundaryMap_spec hrel hc.symm⟩

end HomologyLES

/-! ### 2. Cohomology Long Exact Sequence and Kronecker Evaluation Adjointness -/

section CohomologyLES

variable (X : Type) [TopologicalSpace X] (A : Set X)

/-- Inclusion map `q^* : H^n(X, A; 𝔽₂) →ₗ[ZMod 2] H^n(X; 𝔽₂)` in cohomology. -/
def relInclCohomologyMap (n : ℕ) : Mod2RelCohomology X A n →ₗ[ZMod 2] Mod2Cohomology X n :=
  Submodule.mapQ (Mod2RelCoboundariesInCocycles X A n)
    (gradedCoboundariesInCocycles (boundary X) n)
    ((relCochainSubmodule X A n).subtype.restrict fun α hα ↦ by
      ext c; exact LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hα)) c)
    (by
      cases n with
      | zero => rintro ⟨α, _⟩ h0; have hα0 : α = 0 := h0; change α.1 = 0; simp [hα0]
      | succ n => rintro ⟨α, _⟩ ⟨β, hβ⟩; exact ⟨β.1, congrArg Subtype.val hβ⟩)

@[simp] lemma relInclCohomologyMap_mk (n : ℕ) (α : Mod2RelCocycles X A n) :
    relInclCohomologyMap X A n (relCohomologyMk X A n α) =
      cohomologyMk X n ⟨α.1.1, by
        ext c; exact LinearMap.congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp α.2)) c⟩ := rfl

/-- Restriction map `i^* : H^n(X; 𝔽₂) →ₗ[ZMod 2] H^n(A; 𝔽₂)` in cohomology. -/
def resCohomologyMap (n : ℕ) : Mod2Cohomology X n →ₗ[ZMod 2] Mod2Cohomology A n :=
  cohomologyMap (subspaceInclusion A) n

lemma kroneckerEval_relInclCohomologyMap (n : ℕ) (x : Mod2RelCohomology X A n)
    (y : Mod2Homology X n) :
    kroneckerEval X n (relInclCohomologyMap X A n x) y =
      relKroneckerEval X A n x (quotHomologyMap X A n y) := by
  obtain ⟨α, rfl⟩ := relCohomologyMk_surjective X A n x
  obtain ⟨z, rfl⟩ := homologyMk_surjective X n y; rfl

lemma kroneckerEval_resCohomologyMap (n : ℕ) (x : Mod2Cohomology X n) (y : Mod2Homology A n) :
    kroneckerEval A n (resCohomologyMap X A n x) y =
      kroneckerEval X n x (inclHomologyMap X A n y) :=
  kroneckerEval_natural (subspaceInclusion A) n x y

private lemma coboundary_ext_mem_relCocycles {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {α : Mod2Cocycles A n} {β : Mod2Cochain X n}
    (hβ : cochainMap (subspaceInclusion A) n β = α.1) :
    coboundary X n β ∈ relCochainSubmodule X A (n + 1) ∧
      ⟨coboundary X n β, by
        rw [relCochainSubmodule, LinearMap.mem_ker, ← coboundary_cochainMap, hβ]; exact α.2⟩ ∈
        Mod2RelCocycles X A (n + 1) := by
  have hrel : coboundary X n β ∈ relCochainSubmodule X A (n + 1) := by
    rw [relCochainSubmodule, LinearMap.mem_ker, ← coboundary_cochainMap, hβ]; exact α.2
  exact ⟨hrel, by ext c; exact LinearMap.congr_fun (coboundary_coboundary n β) c⟩

private lemma relCoboundary_class_eq {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {α : Mod2Cocycles A n} {β₁ β₂ : Mod2Cochain X n}
    (h₁ : cochainMap (subspaceInclusion A) n β₁ = α.1)
    (h₂ : cochainMap (subspaceInclusion A) n β₂ = α.1) :
    relCohomologyMk X A (n + 1)
        ⟨⟨coboundary X n β₁, (coboundary_ext_mem_relCocycles h₁).1⟩,
          (coboundary_ext_mem_relCocycles h₁).2⟩ =
      relCohomologyMk X A (n + 1)
        ⟨⟨coboundary X n β₂, (coboundary_ext_mem_relCocycles h₂).1⟩,
          (coboundary_ext_mem_relCocycles h₂).2⟩ := by
  rw [← sub_eq_zero, ← map_sub, relCohomologyMk_eq_zero_iff]
  have hsub : β₁ - β₂ ∈ relCochainSubmodule X A n := by
    rw [relCochainSubmodule, LinearMap.mem_ker, map_sub, h₁, h₂, sub_self]
  exact ⟨⟨β₁ - β₂, hsub⟩, by ext c; simp⟩

private lemma cochainMap_subspace_surjective {X : Type} [TopologicalSpace X] {A : Set X} (n : ℕ) :
    Function.Surjective (cochainMap (subspaceInclusion A) n) :=
  dualMap_surjective_of_injective
    (chainMap_injective (f := subspaceInclusion A) Subtype.val_injective n)

private def relCoboundaryOnCocycles (n : ℕ) :
    Mod2Cocycles A n →ₗ[ZMod 2] Mod2RelCohomology X A (n + 1) where
  toFun α :=
    let h := cochainMap_subspace_surjective (X := X) (A := A) n α.1
    relCohomologyMk X A (n + 1)
      ⟨⟨coboundary X n h.choose, (coboundary_ext_mem_relCocycles h.choose_spec).1⟩,
        (coboundary_ext_mem_relCocycles h.choose_spec).2⟩
  map_add' α₁ α₂ := by
    have h₁ := (cochainMap_subspace_surjective (X := X) (A := A) n α₁.1).choose_spec
    have h₂ := (cochainMap_subspace_surjective (X := X) (A := A) n α₂.1).choose_spec
    have h₁₂ := (cochainMap_subspace_surjective (X := X) (A := A) n (α₁ + α₂).1).choose_spec
    have hsum : cochainMap (subspaceInclusion A) n
        ((cochainMap_subspace_surjective (X := X) (A := A) n α₁.1).choose +
          (cochainMap_subspace_surjective (X := X) (A := A) n α₂.1).choose) = (α₁ + α₂).1 := by
      rw [map_add, h₁, h₂]; rfl
    rw [relCoboundary_class_eq h₁₂ hsum, ← map_add]
    congr 1
  map_smul' r α := by
    have h := (cochainMap_subspace_surjective (X := X) (A := A) n α.1).choose_spec
    have hr := (cochainMap_subspace_surjective (X := X) (A := A) n (r • α).1).choose_spec
    have hsm : cochainMap (subspaceInclusion A) n
        (r • (cochainMap_subspace_surjective (X := X) (A := A) n α.1).choose) = (r • α).1 := by
      rw [map_smul, h]; rfl
    rw [relCoboundary_class_eq hr hsm, ← map_smul]
    congr 1

/-- Connecting homomorphism `δ^* : H^n(A; 𝔽₂) →ₗ[ZMod 2] H^{n+1}(X, A; 𝔽₂)`. -/
def relCoboundaryMap (n : ℕ) : Mod2Cohomology A n →ₗ[ZMod 2] Mod2RelCohomology X A (n + 1) :=
  Submodule.liftQ (gradedCoboundariesInCocycles (boundary A) n) (relCoboundaryOnCocycles X A n)
    (by
      rintro ⟨α, hα⟩ hB
      change relCoboundaryOnCocycles X A n ⟨α, hα⟩ = 0
      cases n with
      | zero =>
        have h0 : α = 0 := hB
        have hsub : (⟨α, hα⟩ : Mod2Cocycles A 0) = 0 := Subtype.ext h0
        rw [hsub, map_zero]
      | succ n =>
        obtain ⟨γ, hγ⟩ := hB
        obtain ⟨β, hβ⟩ := cochainMap_subspace_surjective (X := X) (A := A) n γ
        have hδβ : cochainMap (subspaceInclusion A) (n + 1) (coboundary X n β) =
            (⟨α, hα⟩ : Mod2Cocycles A (n + 1)).1 := by
          rw [← coboundary_cochainMap, hβ]; exact hγ
        have hch := (cochainMap_subspace_surjective (X := X) (A := A) (n + 1) α).choose_spec
        change relCohomologyMk X A (n + 2) _ = 0
        rw [relCoboundary_class_eq (α := ⟨α, hα⟩) hch hδβ, relCohomologyMk_eq_zero_iff]
        have hzero : (⟨coboundary X (n + 1) (coboundary X n β),
            (coboundary_ext_mem_relCocycles hδβ).1⟩ : Mod2RelCochain X A (n + 2)) = 0 := by
          ext c; simp
        change (⟨coboundary X (n + 1) (coboundary X n β), _⟩ : Mod2RelCochain X A (n + 2)) ∈
          Mod2RelCoboundaries X A (n + 2)
        rw [hzero]; exact Submodule.zero_mem _)

lemma relCoboundaryMap_spec {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (α : Mod2Cocycles A n) {β : Mod2Cochain X n}
    (hβ : cochainMap (subspaceInclusion A) n β = α.1) :
    relCoboundaryMap X A n (cohomologyMk A n α) =
      relCohomologyMk X A (n + 1)
        ⟨⟨coboundary X n β, (coboundary_ext_mem_relCocycles hβ).1⟩,
          (coboundary_ext_mem_relCocycles hβ).2⟩ := by
  have hch := (cochainMap_subspace_surjective (X := X) (A := A) n α.1).choose_spec
  exact relCoboundary_class_eq hch hβ

/-- Kronecker evaluation adjointness between the cohomology and homology connecting maps:
`⟨δ^* x, z⟩ = ⟨x, ∂_* z⟩`. -/
theorem relKroneckerEval_relCoboundaryMap (n : ℕ) (x : Mod2Cohomology A n)
    (z : Mod2RelHomology X A (n + 1)) :
    relKroneckerEval X A (n + 1) (relCoboundaryMap X A n x) z =
      kroneckerEval A n x (relBoundaryMap X A n z) := by
  obtain ⟨α, rfl⟩ := cohomologyMk_surjective A n x
  obtain ⟨u, rfl⟩ := relHomologyMk_surjective X A (n + 1) z
  obtain ⟨β, hβ⟩ := cochainMap_subspace_surjective (X := X) (A := A) n α.1
  obtain ⟨c, a, hc, ha⟩ := relBoundary_witness_exists u
  have hu : u = ⟨relChainMk X A (n + 1) c, by rw [hc]; exact u.2⟩ := Subtype.ext hc.symm
  rw [relCoboundaryMap_spec α hβ, hu, relBoundaryMap_spec _ ha,
    relKroneckerEval_mk_chain, kroneckerEval_mk, coboundary_apply, ← ha,
    ← cochainMap_apply, hβ]

private lemma exact_of_dual_equiv {U V W U' V' W' : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup U'] [Module (ZMod 2) U']
    [AddCommGroup V'] [Module (ZMod 2) V'] [AddCommGroup W'] [Module (ZMod 2) W']
    {f : U →ₗ[ZMod 2] V} {g : V →ₗ[ZMod 2] W}
    {f' : W' →ₗ[ZMod 2] V'} {g' : V' →ₗ[ZMod 2] U'}
    (eU : U' ≃ₗ[ZMod 2] Module.Dual (ZMod 2) U)
    (eV : V' ≃ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (eW : W' ≃ₗ[ZMod 2] Module.Dual (ZMod 2) W)
    (hf : ∀ w v, eV (f' w) v = eW w (g v)) (hg : ∀ v u, eU (g' v) u = eV v (f u))
    (hex : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range f' = LinearMap.ker g' := by
  have hdual := exact_dualMap hex
  ext v
  have hmem : eV v ∈ LinearMap.range g.dualMap ↔ eV v ∈ LinearMap.ker f.dualMap := by rw [hdual]
  constructor
  · rintro ⟨w, rfl⟩
    rw [LinearMap.mem_ker]; apply eU.injective; rw [map_zero]; ext u
    rw [hg, hf]
    have hgf : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ ⟨u, rfl⟩)
    rw [hgf, map_zero]; rfl
  · intro hv
    have hker : eV v ∈ LinearMap.ker f.dualMap := by
      ext u; change eV v (f u) = 0; rw [← hg, LinearMap.mem_ker.mp hv, map_zero]; rfl
    obtain ⟨φ, hφ⟩ := hmem.mpr hker
    refine ⟨eW.symm φ, eV.injective ?_⟩
    ext x; rw [hf, LinearEquiv.apply_symm_apply]; exact LinearMap.congr_fun hφ x

/-- Exactness of `H^n(X, A; 𝔽₂) → H^n(X; 𝔽₂) → H^n(A; 𝔽₂)` at `H^n(X; 𝔽₂)`. -/
theorem exact_relIncl_res_cohomology (n : ℕ) :
    LinearMap.range (relInclCohomologyMap X A n) = LinearMap.ker (resCohomologyMap X A n) :=
  exact_of_dual_equiv (universalCoeffEquiv A n) (universalCoeffEquiv X n)
    (relUniversalCoeffEquiv X A n) (kroneckerEval_relInclCohomologyMap X A n)
    (kroneckerEval_resCohomologyMap X A n) (exact_incl_quot_homology X A n)

/-- Exactness of `H^n(X; 𝔽₂) → H^n(A; 𝔽₂) → H^{n+1}(X, A; 𝔽₂)` at `H^n(A; 𝔽₂)`. -/
theorem exact_res_relCoboundary_cohomology (n : ℕ) :
    LinearMap.range (resCohomologyMap X A n) = LinearMap.ker (relCoboundaryMap X A n) :=
  exact_of_dual_equiv (relUniversalCoeffEquiv X A (n + 1)) (universalCoeffEquiv A n)
    (universalCoeffEquiv X n) (kroneckerEval_resCohomologyMap X A n)
    (relKroneckerEval_relCoboundaryMap X A n) (exact_relBoundary_incl_homology X A n)

/-- Exactness of `H^n(A; 𝔽₂) → H^{n+1}(X, A; 𝔽₂) → H^{n+1}(X; 𝔽₂)` at `H^{n+1}(X, A; 𝔽₂)`. -/
theorem exact_relCoboundary_relIncl_cohomology (n : ℕ) :
    LinearMap.range (relCoboundaryMap X A n) = LinearMap.ker (relInclCohomologyMap X A (n + 1)) :=
  exact_of_dual_equiv (universalCoeffEquiv X (n + 1)) (relUniversalCoeffEquiv X A (n + 1))
    (universalCoeffEquiv A n) (relKroneckerEval_relCoboundaryMap X A n)
    (kroneckerEval_relInclCohomologyMap X A (n + 1)) (exact_quot_relBoundary_homology X A n)

lemma relInclCohomologyMap_zero_injective : Function.Injective (relInclCohomologyMap X A 0) := by
  intro x₁ x₂ h
  apply (relUniversalCoeffEquiv X A 0).injective
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨y, rfl⟩ := quotHomologyMap_zero_surjective X A z
  rw [relUniversalCoeffEquiv_apply, relUniversalCoeffEquiv_apply,
    ← kroneckerEval_relInclCohomologyMap, ← kroneckerEval_relInclCohomologyMap, h]

end CohomologyLES

end

end SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
