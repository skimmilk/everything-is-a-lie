/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralRelativeCohomology

/-!
# Integral Singular Homology and Signed Alexander–Whitney Cap Product

Builds signed integral singular homology, Kronecker evaluation, and Alexander–Whitney cap products:

1. **Signed integral simplicial chains and homology:** `IntChain`, `intBoundary`, `IntHomology`,
   `IntRelHomology`, `IntTopHomology`, `IntTopRelHomology`, `intTopRelHomologyEmptyEquiv`,
   `intTopHomologyEquivOfHomeomorph`, `intTopCohomologyEquivOfHomeomorph`, `intTopPairHomologyEquiv`.
2. **Kronecker pairing and signed Alexander–Whitney cap product:** `intKronecker`, `intChainCap`,
   exact boundary Leibniz formula `intBoundary_intChainCap`
   (`∂(z ∩ β) = (∂z) ∩ β - (-1)^p • (z ∩ δβ)`), homology-level `intHomologyKronecker`,
   `intRelKronecker`, `intCap`, `intRelCapRel`, exact adjointness
   `intKronecker_intCap` and `intKronecker_intRelCapRel`, and `intCap_punit_sanity`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open scoped BigOperators

/-! ### 1. Signed Integral Simplicial Chains, Kronecker Pairing, and Homology -/

/-- Signed integral simplicial `n`-chains on `S : SSet.{0}`. -/
abbrev IntChain (S : SSet.{0}) (n : ℕ) : Type := (S _⦋n⦌) →₀ ℤ

/-- Basis `n`-chain corresponding to a single `n`-simplex `σ`. -/
def intSimplexChain (S : SSet.{0}) {n : ℕ} (σ : S _⦋n⦌) : IntChain S n := Finsupp.single σ 1

private lemma int_map_simplexCast_comp (S : SSet.{0}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (σ : S _⦋n⦌) :
    S.map (simplexCast h₁).op (S.map (simplexCast h₂).op σ) = S.map (simplexCast (h₁.trans h₂)).op σ := by
  change (S.map (simplexCast h₂).op ≫ S.map (simplexCast h₁).op) σ = _
  rw [← S.map_comp, ← op_comp, simplexCast_comp]

private lemma int_map_simplexCast_refl (S : SSet.{0}) {n : ℕ} (σ : S _⦋n⦌) :
    S.map (simplexCast (rfl : n = n)).op σ = σ := by rw [simplexCast_refl, op_id, S.map_id]; rfl

/-- Degree cast on integral chains. -/
def intChainCast (S : SSet.{0}) {m n : ℕ} (h : m = n) : IntChain S m ≃ₗ[ℤ] IntChain S n :=
  { Finsupp.lmapDomain ℤ ℤ (S.map (simplexCast h.symm).op) with
    invFun := Finsupp.lmapDomain ℤ ℤ (S.map (simplexCast h).op)
    left_inv := fun z => by
      change Finsupp.mapDomain (S.map (simplexCast h).op) (Finsupp.mapDomain (S.map (simplexCast h.symm).op) z) = z
      rw [← Finsupp.mapDomain_comp, show S.map (simplexCast h).op ∘ S.map (simplexCast h.symm).op = id from
        funext fun σ => (int_map_simplexCast_comp S h h.symm σ).trans (int_map_simplexCast_refl S σ), Finsupp.mapDomain_id]
    right_inv := fun z => by
      change Finsupp.mapDomain (S.map (simplexCast h.symm).op) (Finsupp.mapDomain (S.map (simplexCast h).op) z) = z
      rw [← Finsupp.mapDomain_comp, show S.map (simplexCast h.symm).op ∘ S.map (simplexCast h).op = id from
        funext fun σ => (int_map_simplexCast_comp S h.symm h σ).trans (int_map_simplexCast_refl S σ), Finsupp.mapDomain_id] }

@[simp] lemma intChainCast_single (S : SSet.{0}) {m n : ℕ} (h : m = n) (σ : S _⦋m⦌) (r : ℤ) :
    intChainCast S h (Finsupp.single σ r) = Finsupp.single (S.map (simplexCast h.symm).op σ) r := by
  simp [intChainCast, Finsupp.lmapDomain_apply]

@[simp] lemma intChainCast_refl (S : SSet.{0}) (n : ℕ) (z : IntChain S n) :
    intChainCast S (rfl : n = n) z = z := by
  change Finsupp.mapDomain (S.map (simplexCast (rfl : n = n)).op) z = z
  rw [show (S.map (simplexCast (rfl : n = n)).op : S _⦋n⦌ → S _⦋n⦌) = id from funext (int_map_simplexCast_refl S), Finsupp.mapDomain_id]

lemma intChainCast_trans (S : SSet.{0}) {k m n : ℕ} (h₁ : k = m) (h₂ : m = n) (z : IntChain S k) :
    intChainCast S h₂ (intChainCast S h₁ z) = intChainCast S (h₁.trans h₂) z :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun _ _ => by simp only [intChainCast_single, int_map_simplexCast_comp]

/-- Signed integral simplicial boundary operator `∂(σ) = ∑ i, (-1)^i • δ_i σ`. -/
def intBoundary (S : SSet.{0}) (n : ℕ) : IntChain S (n + 1) →ₗ[ℤ] IntChain S n :=
  Finsupp.lsum ℤ fun σ => ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • Finsupp.lsingle (R := ℤ) (S.δ i σ)

@[simp] lemma intBoundary_single (S : SSet.{0}) (n : ℕ) (σ : S _⦋n + 1⦌) (r : ℤ) :
    intBoundary S n (Finsupp.single σ r) = ∑ i : Fin (n + 2), Finsupp.single (S.δ i σ) ((-1 : ℤ) ^ i.val * r) := by
  simp [intBoundary, Finsupp.smul_single]

/-- Integral Kronecker evaluation pairing `⟨α, z⟩ : C^n(S; ℤ) →ₗ C_n(S; ℤ) →ₗ ℤ`. -/
def intKronecker (S : SSet.{0}) (n : ℕ) : IntCochain S n →ₗ[ℤ] IntChain S n →ₗ[ℤ] ℤ where
  toFun α := Finsupp.lsum ℤ fun σ => LinearMap.mulLeft ℤ (α σ)
  map_add' _ _ := by ext σ; simp
  map_smul' _ _ := by ext σ; simp

@[simp] lemma intKronecker_single (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) (σ : S _⦋n⦌) (r : ℤ) :
    intKronecker S n α (Finsupp.single σ r) = α σ * r := by simp [intKronecker]

lemma intKronecker_simplexChain (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) (σ : S _⦋n⦌) :
    intKronecker S n α (intSimplexChain S σ) = α σ := by simp [intSimplexChain]

lemma intKronecker_chainCast (S : SSet.{0}) {m n : ℕ} (h : m = n) (α : IntCochain S n) (z : IntChain S m) :
    intKronecker S n α (intChainCast S h z) = intKronecker S m (intCochainCast S h.symm α) z :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun _ _ => by simp [intCochainCast]

lemma eq_of_intKronecker_eq (S : SSet.{0}) {n : ℕ} {z₁ z₂ : IntChain S n}
    (h : ∀ α : IntCochain S n, intKronecker S n α z₁ = intKronecker S n α z₂) : z₁ = z₂ := by
  classical
  ext σ
  have heval : ∀ z : IntChain S n, intKronecker S n (fun τ => if τ = σ then 1 else 0) z = z σ := fun z =>
    Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun τ r => by by_cases hτσ : τ = σ <;> simp [hτσ]
  have hσ := h (fun τ => if τ = σ then 1 else 0); rwa [heval z₁, heval z₂] at hσ

/-- Exact adjointness `⟨δα, z⟩ = ⟨α, ∂z⟩`. -/
lemma intKronecker_coboundary (S : SSet.{0}) (n : ℕ) (α : IntCochain S n) (z : IntChain S (n + 1)) :
    intKronecker S (n + 1) (intCoboundary S n α) z = intKronecker S n α (intBoundary S n z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => by
    simp only [intKronecker_single, intCoboundary_apply, intBoundary_single, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- `∂ ∘ ∂ = 0` on signed integral chains. -/
theorem intBoundary_intBoundary (S : SSet.{0}) (n : ℕ) (z : IntChain S (n + 2)) :
    intBoundary S n (intBoundary S (n + 1) z) = 0 :=
  eq_of_intKronecker_eq S fun α => by
    rw [← intKronecker_coboundary, ← intKronecker_coboundary, intCoboundary_intCoboundary, map_zero, LinearMap.zero_apply, map_zero]

/-- Pushforward of integral chains along `f : S₁ ⟶ S₂`. -/
def intChainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : IntChain S₁ n →ₗ[ℤ] IntChain S₂ n :=
  Finsupp.lmapDomain ℤ ℤ (f.app (op ⦋n⦌))

@[simp] lemma intChainMap_single {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (σ : S₁ _⦋n⦌) (r : ℤ) :
    intChainMap f n (Finsupp.single σ r) = Finsupp.single (f.app (op ⦋n⦌) σ) r := by simp [intChainMap, Finsupp.lmapDomain_apply]

lemma intChainMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ) (z : IntChain S₁ n) :
    intChainMap (f ≫ g) n z = intChainMap g n (intChainMap f n z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun _ _ => by simp

lemma intChainMap_id (S : SSet.{0}) (n : ℕ) (z : IntChain S n) : intChainMap (𝟙 S) n z = z :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun _ _ => by simp

lemma intKronecker_chainMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (α : IntCochain S₂ n) (z : IntChain S₁ n) :
    intKronecker S₂ n α (intChainMap f n z) = intKronecker S₁ n (intCochainMap f n α) z :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun _ _ => by simp [intCochainMap]

lemma intChainMap_boundary {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) (z : IntChain S₁ (n + 1)) :
    intChainMap f n (intBoundary S₁ n z) = intBoundary S₂ n (intChainMap f (n + 1) z) :=
  eq_of_intKronecker_eq S₂ fun α => by
    rw [intKronecker_chainMap, ← intKronecker_coboundary, ← intCochainMap_coboundary, ← intKronecker_chainMap, intKronecker_coboundary]

/-- Integral cycles, boundaries, and absolute homology `H_n(S; ℤ)`. -/
def intCycles (S : SSet.{0}) (n : ℕ) : Submodule ℤ (IntChain S n) :=
  match n with
  | 0 => ⊤
  | k + 1 => LinearMap.ker (intBoundary S k)

lemma intBoundary_mem_cycles (S : SSet.{0}) (n : ℕ) (w : IntChain S (n + 1)) : intBoundary S n w ∈ intCycles S n := by
  cases n with
  | zero => trivial
  | succ k => exact intBoundary_intBoundary S k w

def intBoundaries (S : SSet.{0}) (n : ℕ) : Submodule ℤ (intCycles S n) :=
  LinearMap.range ((intBoundary S n).codRestrict (intCycles S n) (intBoundary_mem_cycles S n))

def IntHomology (S : SSet.{0}) (n : ℕ) : Type := intCycles S n ⧸ intBoundaries S n
instance (S : SSet.{0}) (n : ℕ) : AddCommGroup (IntHomology S n) := Submodule.Quotient.addCommGroup _
instance (S : SSet.{0}) (n : ℕ) : Module ℤ (IntHomology S n) := Submodule.Quotient.module _

def intHomologyMk (S : SSet.{0}) (n : ℕ) : intCycles S n →ₗ[ℤ] IntHomology S n := (intBoundaries S n).mkQ
def intHomologyCast (S : SSet.{0}) {m n : ℕ} (h : m = n) : IntHomology S m ≃ₗ[ℤ] IntHomology S n := by subst h; exact LinearEquiv.refl ℤ _

def intHomologyMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) (n : ℕ) : IntHomology S₁ n →ₗ[ℤ] IntHomology S₂ n :=
  Submodule.mapQ _ _ ((intChainMap f n).restrict fun z hz => by
      cases n with
      | zero => trivial
      | succ k => change intBoundary S₂ k (intChainMap f (k + 1) z) = 0; rw [← intChainMap_boundary, show intBoundary S₁ k z = 0 from hz, map_zero])
    (by rintro _ ⟨w, rfl⟩; exact ⟨intChainMap f (n + 1) w, Subtype.ext (intChainMap_boundary f n w).symm⟩)

/-- Subcomplex chains, relative cycles, relative boundaries, and `H_n(S, A; ℤ)`. -/
def intSubcomplexChains (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℤ (IntChain S n) := LinearMap.range (intChainMap A.ι n)

lemma intKronecker_eq_zero_of_rel_subcomplex (S : SSet.{0}) (A : S.Subcomplex) {n : ℕ} {α : IntCochain S n} {z : IntChain S n}
    (hα : α ∈ intRelCochains S A n) (hz : z ∈ intSubcomplexChains S A n) : intKronecker S n α z = 0 := by
  rcases hz with ⟨a, rfl⟩; rw [intKronecker_chainMap, show intCochainMap A.ι n α = 0 from hα, map_zero, LinearMap.zero_apply]

def intRelCycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℤ (IntChain S n) :=
  match n with
  | 0 => ⊤
  | k + 1 => (intSubcomplexChains S A k).comap (intBoundary S k)

lemma intBoundary_mem_relCycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) (w : IntChain S (n + 1)) :
    intBoundary S n w ∈ intRelCycles S A n := by
  cases n with
  | zero => trivial
  | succ k => change intBoundary S k (intBoundary S (k + 1) w) ∈ intSubcomplexChains S A k; rw [intBoundary_intBoundary]; exact Submodule.zero_mem _

lemma intChainMap_ι_mem_relCycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) (a : IntChain (A : SSet.{0}) n) :
    intChainMap A.ι n a ∈ intRelCycles S A n := by
  cases n with
  | zero => trivial
  | succ k => change intBoundary S k (intChainMap A.ι (k + 1) a) ∈ intSubcomplexChains S A k; rw [← intChainMap_boundary]; exact ⟨intBoundary (A : SSet.{0}) k a, rfl⟩

def intRelBoundaries (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℤ (intRelCycles S A n) :=
  LinearMap.range ((intBoundary S n).codRestrict (intRelCycles S A n) (intBoundary_mem_relCycles S A n)) ⊔
    LinearMap.range ((intChainMap A.ι n).codRestrict (intRelCycles S A n) (intChainMap_ι_mem_relCycles S A n))

def IntRelHomology (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type := intRelCycles S A n ⧸ intRelBoundaries S A n
instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : AddCommGroup (IntRelHomology S A n) := Submodule.Quotient.addCommGroup _
instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Module ℤ (IntRelHomology S A n) := Submodule.Quotient.module _

def intRelHomologyMk (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : intRelCycles S A n →ₗ[ℤ] IntRelHomology S A n := (intRelBoundaries S A n).mkQ
def intRelHomologyCast (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) : IntRelHomology S A m ≃ₗ[ℤ] IntRelHomology S A n := by subst h; exact LinearEquiv.refl ℤ _
def intRelHomologySubCast {S : SSet.{0}} {A B : S.Subcomplex} (h : A = B) (n : ℕ) : IntRelHomology S A n ≃ₗ[ℤ] IntRelHomology S B n := by subst h; exact LinearEquiv.refl ℤ _

def intRelHomologyMap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) : IntRelHomology S₁ A₁ n →ₗ[ℤ] IntRelHomology S₂ A₂ n :=
  let fA : (A₁ : SSet.{0}) ⟶ (A₂ : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun σ => ⟨f.app m σ.1, hf m σ.1 σ.2⟩
      naturality := fun _ _ g => by ext ⟨σ, _⟩; apply Subtype.ext; exact congrFun (congrArg (fun φ => φ.hom) (f.naturality g)) σ }
  have hι : fA ≫ A₂.ι = A₁.ι ≫ f := rfl
  Submodule.mapQ _ _ ((intChainMap f n).restrict fun z hz => by
      cases n with
      | zero => trivial
      | succ k =>
        change intBoundary S₂ k (intChainMap f (k + 1) z) ∈ intSubcomplexChains S₂ A₂ k
        rw [← intChainMap_boundary]; rcases hz with ⟨a, ha⟩
        exact ⟨intChainMap fA k a, by rw [← intChainMap_comp, hι, intChainMap_comp, ha]⟩)
    (sup_le
      (by rintro _ ⟨w, rfl⟩; exact Submodule.mem_sup_left ⟨intChainMap f (n + 1) w, Subtype.ext (intChainMap_boundary f n w).symm⟩)
      (by rintro _ ⟨a, rfl⟩; exact Submodule.mem_sup_right ⟨intChainMap fA n a, Subtype.ext (by
            change intChainMap A₂.ι n (intChainMap fA n a) = intChainMap f n (intChainMap A₁.ι n a)
            rw [← intChainMap_comp, hι, intChainMap_comp])⟩))

abbrev IntTopHomology (X : Type) [TopologicalSpace X] (n : ℕ) : Type := IntHomology (topSSet X) n
abbrev IntTopRelHomology (X : Type) [TopologicalSpace X] (A : Set X) (n : ℕ) : Type := IntRelHomology (topSSet X) (subspaceSubcomplex X A) n

def intTopHomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) :
    IntTopHomology X n →ₗ[ℤ] IntTopHomology Y n := intHomologyMap (topSSetMap f) n

def intTopRelHomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hAB : Set.MapsTo f A B) (n : ℕ) : IntTopRelHomology X A n →ₗ[ℤ] IntTopRelHomology Y B n :=
  intRelHomologyMap (topSSetMap f) (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hAB (hσ ⟨t, rfl⟩)) n

def intTopRelHomologyEmptyEquiv (X : Type) [TopologicalSpace X] (n : ℕ) : IntTopRelHomology X ∅ n ≃ₗ[ℤ] IntTopHomology X n := by
  have hEmp : ∀ k, IsEmpty (((subspaceSubcomplex X ∅ : (topSSet X).Subcomplex) : SSet.{0}) _⦋k⦌) :=
    fun k => ⟨fun ⟨_, hσ⟩ => hσ ⟨stdSimplexZeroVertex k, rfl⟩⟩
  have hsub : ∀ k, intSubcomplexChains (topSSet X) (subspaceSubcomplex X ∅) k = ⊥ := fun k => by
    ext z; simp only [intSubcomplexChains, LinearMap.mem_range, Submodule.mem_bot]
    exact ⟨fun ⟨a, ha⟩ => by rw [← ha, show a = 0 from by ext τ; exact (hEmp k).elim τ, map_zero], fun h => ⟨0, by rw [h, map_zero]⟩⟩
  have hcyc : intRelCycles (topSSet X) (subspaceSubcomplex X ∅) n = intCycles (topSSet X) n := by
    cases n with
    | zero => rfl
    | succ k => ext z; simp [intRelCycles, intCycles, hsub k]
  refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hcyc) ?_
  ext ⟨z, hz⟩; simp only [Submodule.mem_map, intRelBoundaries, intBoundaries, Submodule.mem_sup,
    LinearMap.mem_range, LinearMap.codRestrict_apply, Subtype.ext_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨w, h1⟩, _, ⟨a, h2⟩, h3⟩, h4⟩
    have ha0 : a = 0 := by ext τ; exact (hEmp n).elim τ
    exact ⟨w, by have hsum : intBoundary (topSSet X) n w + intChainMap (subspaceSubcomplex X ∅).ι n a = z := by rw [h1, h2]; exact h3.trans h4
                 simpa [ha0] using hsum⟩
  · rintro ⟨w, hw⟩
    let bw : intRelCycles (topSSet X) (subspaceSubcomplex X ∅) n := ⟨intBoundary (topSSet X) n w, intBoundary_mem_relCycles _ _ n w⟩
    exact ⟨bw, ⟨bw, ⟨w, rfl⟩, 0, ⟨0, by simp⟩, by simp⟩, hw⟩

private lemma intChainMap_topSSet_cancel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (h : ∀ y, f (g y) = y) (n : ℕ) (z : IntChain (topSSet Y) n) :
    intChainMap (topSSetMap f) n (intChainMap (topSSetMap g) n z) = z := by
  rw [← intChainMap_comp, ← TopCat.toSSet.map_comp,
    show TopCat.ofHom g ≫ TopCat.ofHom f = 𝟙 (TopCat.of Y) from by ext y; exact h y, TopCat.toSSet.map_id, intChainMap_id]

def intTopHomologyEquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    IntTopHomology X n ≃ₗ[ℤ] IntTopHomology Y n :=
  LinearEquiv.ofLinearMap (intTopHomologyMap ⟨e, e.continuous⟩ n) (intTopHomologyMap ⟨e.symm, e.symm.continuous⟩ n)
    (LinearMap.ext fun z => Quotient.inductionOn' z fun z => congrArg (intHomologyMk _ n) (Subtype.ext (intChainMap_topSSet_cancel _ _ e.apply_symm_apply n z.1)))
    (LinearMap.ext fun z => Quotient.inductionOn' z fun z => congrArg (intHomologyMk _ n) (Subtype.ext (intChainMap_topSSet_cancel _ _ e.symm_apply_apply n z.1)))

def intTopCohomologyEquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    IntTopCohomology X n ≃ₗ[ℤ] IntTopCohomology Y n :=
  LinearEquiv.ofLinearMap (intTopCohomologyMap ⟨e.symm, e.symm.continuous⟩ n) (intTopCohomologyMap ⟨e, e.continuous⟩ n)
    (LinearMap.ext fun α => Quotient.inductionOn' α fun α => congrArg (intCohomologyMk _ n) (Subtype.ext (funext fun _ =>
      congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext _; exact e.apply_symm_apply _)))))
    (LinearMap.ext fun α => Quotient.inductionOn' α fun α => congrArg (intCohomologyMk _ n) (Subtype.ext (funext fun _ =>
      congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; exact e.symm_apply_apply _)))))

def intTopPairHomologyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (e : X ≃ₜ Y) (hAB : ∀ x, x ∈ A ↔ e x ∈ B) (n : ℕ) : IntTopRelHomology X A n ≃ₗ[ℤ] IntTopRelHomology Y B n :=
  LinearEquiv.ofLinearMap (intTopRelHomologyMap ⟨e, e.continuous⟩ (fun x hx => (hAB x).mp hx) n)
    (intTopRelHomologyMap ⟨e.symm, e.symm.continuous⟩ (fun y hy => (hAB (e.symm y)).mpr (by simpa using hy)) n)
    (LinearMap.ext fun z => Quotient.inductionOn' z fun z => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (intChainMap_topSSet_cancel _ _ e.apply_symm_apply n z.1)))
    (LinearMap.ext fun z => Quotient.inductionOn' z fun z => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (intChainMap_topSSet_cancel _ _ e.symm_apply_apply n z.1)))

/-! ### 2. Signed Alexander–Whitney Cap Product and Homology-Level Pairings -/

/-- Integral Alexander–Whitney chain cap product `C_{p+q}(S; ℤ) →ₗ C^q(S; ℤ) →ₗ C_p(S; ℤ)`. -/
def intChainCap (S : SSet.{0}) {p q : ℕ} : IntChain S (p + q) →ₗ[ℤ] IntCochain S q →ₗ[ℤ] IntChain S p :=
  LinearMap.flip
    { toFun := fun β => Finsupp.lsum ℤ fun σ => (β (S.map (backFace p q).op σ)) • Finsupp.lsingle (R := ℤ) (S.map (frontFace p q).op σ)
      map_add' := fun β₁ β₂ => by ext σ; simp [add_smul, Finsupp.smul_single]
      map_smul' := fun c β => by ext σ; simp [Finsupp.smul_single] }

@[simp] lemma intChainCap_single (S : SSet.{0}) {p q : ℕ} (σ : S _⦋p + q⦌) (r : ℤ) (β : IntCochain S q) :
    intChainCap S (Finsupp.single σ r) β = Finsupp.single (S.map (frontFace p q).op σ) (β (S.map (backFace p q).op σ) * r) := by
  simp [intChainCap, Finsupp.smul_single]

/-- Exact Kronecker–cup–cap adjointness at chain level: `⟨α, z ∩ β⟩ = ⟨α ⌣ β, z⟩`. -/
theorem intKronecker_intChainCap (S : SSet.{0}) {p q : ℕ} (α : IntCochain S p) (z : IntChain S (p + q)) (β : IntCochain S q) :
    intKronecker S p α (intChainCap S z β) = intKronecker S (p + q) (intCochainCup S α β) z :=
  Finsupp.induction_linear z (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun σ r => by
    simp only [intChainCap_single, intKronecker_single]; change α _ * (β _ * r) = (α _ * β _) * r; ring

/-- Exact signed boundary Leibniz formula: `∂(cast(z) ∩ β) = (∂z) ∩ β - (-1)^p • (z ∩ δβ)`. -/
theorem intBoundary_intChainCap (S : SSet.{0}) {p q : ℕ} (z : IntChain S (p + (q + 1))) (β : IntCochain S q) :
    intBoundary S p (intChainCap S (intChainCast S (Nat.add_right_comm p q 1) z) β) =
      intChainCap S (intBoundary S (p + q) z) β - (-1 : ℤ) ^ p • intChainCap S z (intCoboundary S q β) :=
  eq_of_intKronecker_eq S fun α => by
    have hleib := congrArg (fun γ => intKronecker S (p + q + 1) γ z) (intCoboundary_intCochainCup S α β)
    have h1 : intKronecker S (p + q + 1) (intCoboundary S (p + q) (intCochainCup S α β)) z =
        intKronecker S p α (intChainCap S (intBoundary S (p + q) z) β) := by
      rw [intKronecker_coboundary, ← intKronecker_intChainCap]
    have h2 : intKronecker S (p + q + 1) (intCochainCast S (Nat.add_right_comm p 1 q) (intCochainCup S (intCoboundary S p α) β)) z =
        intKronecker S p α (intBoundary S p (intChainCap S (intChainCast S (Nat.add_right_comm p q 1) z) β)) := by
      rw [← intKronecker_coboundary, intKronecker_intChainCap, ← intKronecker_chainCast]
    have h3 : intKronecker S (p + q + 1) ((-1 : ℤ) ^ p • intCochainCup S α (intCoboundary S q β)) z =
        (-1 : ℤ) ^ p * intKronecker S p α (intChainCap S z (intCoboundary S q β)) := by
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, intKronecker_intChainCap]; rfl
    rw [map_add, LinearMap.add_apply, h1, h2, h3] at hleib
    rw [map_sub, map_zsmul, smul_eq_mul]; linarith

lemma intChainMap_intChainCap {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {p q : ℕ} (z : IntChain S₁ (p + q)) (β : IntCochain S₂ q) :
    intChainMap f p (intChainCap S₁ z (intCochainMap f q β)) = intChainCap S₂ (intChainMap f (p + q) z) β :=
  eq_of_intKronecker_eq S₂ fun α => by
    rw [intKronecker_chainMap, intKronecker_intChainCap, intKronecker_intChainCap, intKronecker_chainMap]
    refine congrArg (fun γ => intKronecker S₁ (p + q) γ z) (funext fun σ => ?_)
    have hF := congrFun (congrArg (fun φ => φ.hom) (f.naturality (frontFace p q).op)) σ
    have hB := congrFun (congrArg (fun φ => φ.hom) (f.naturality (backFace p q).op)) σ
    exact congrArg₂ (· * ·) (congrArg α hF) (congrArg β hB)

lemma intChainCap_eq_zero_of_subcomplex_rel (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ} {z : IntChain S (p + q)} {β : IntCochain S q}
    (hz : z ∈ intSubcomplexChains S A (p + q)) (hβ : β ∈ intRelCochains S A q) : intChainCap S z β = 0 := by
  rcases hz with ⟨a, rfl⟩; rw [← intChainMap_intChainCap, show intCochainMap A.ι q β = 0 from hβ, map_zero, map_zero]

lemma intChainCap_one (S : SSet.{0}) {p : ℕ} (z : IntChain S p) : intChainCap S (p := p) (q := 0) z (intCochainOne S) = z :=
  eq_of_intKronecker_eq S fun α => by rw [intKronecker_intChainCap, intCochainCup_one_right]; rfl

/-- Homology-level Kronecker pairing `H^n(S; ℤ) →ₗ H_n(S; ℤ) →ₗ ℤ`. -/
def intHomologyKronecker (S : SSet.{0}) (n : ℕ) : IntCohomology S n →ₗ[ℤ] IntHomology S n →ₗ[ℤ] ℤ :=
  Submodule.liftQ _
    { toFun := fun α => Submodule.liftQ _ ((intKronecker S n α.1).comp (intCycles S n).subtype)
        (by rintro _ ⟨w, rfl⟩; change intKronecker S n α.1 (intBoundary S n w) = 0
            rw [← intKronecker_coboundary, show intCoboundary S n α.1 = 0 from α.2, map_zero, LinearMap.zero_apply])
      map_add' := fun _ _ => LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
        change intKronecker S n (_ + _) z.1 = intKronecker S n _ z.1 + intKronecker S n _ z.1; simp
      map_smul' := fun c _ => LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
        change intKronecker S n (c • _) z.1 = c * intKronecker S n _ z.1
        rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] }
    (by cases n with
      | zero => simp [intCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; refine LinearMap.ext fun z => Quotient.inductionOn' z fun z => ?_
                  change intKronecker S (k + 1) (intCoboundary S k β) z.1 = 0
                  rw [intKronecker_coboundary, show intBoundary S k z.1 = 0 from z.2, map_zero])

@[simp] lemma intHomologyKronecker_mk (S : SSet.{0}) (n : ℕ) (α : intCocycles S n) (z : intCycles S n) :
    intHomologyKronecker S n (intCohomologyMk S n α) (intHomologyMk S n z) = intKronecker S n α.1 z.1 := rfl

/-- Relative Kronecker pairing `H^n(S, A; ℤ) →ₗ H_n(S, A; ℤ) →ₗ ℤ`. -/
def intRelKronecker (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : IntRelCohomology S A n →ₗ[ℤ] IntRelHomology S A n →ₗ[ℤ] ℤ :=
  Submodule.liftQ _
    { toFun := fun α => Submodule.liftQ _ ((intKronecker S n α.1).comp (intRelCycles S A n).subtype)
        (sup_le
          (by rintro _ ⟨w, rfl⟩; change intKronecker S n α.1 (intBoundary S n w) = 0
              rw [← intKronecker_coboundary, show intCoboundary S n α.1 = 0 from α.2.2, map_zero, LinearMap.zero_apply])
          (by rintro _ ⟨a, rfl⟩; exact intKronecker_eq_zero_of_rel_subcomplex S A α.2.1 ⟨a, rfl⟩))
      map_add' := fun _ _ => LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
        change intKronecker S n (_ + _) z.1 = intKronecker S n _ z.1 + intKronecker S n _ z.1; simp
      map_smul' := fun c _ => LinearMap.ext fun z => Quotient.inductionOn' z fun z => by
        change intKronecker S n (c • _) z.1 = c * intKronecker S n _ z.1
        rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] }
    (by cases n with
      | zero => simp [intRelCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; refine LinearMap.ext fun z => Quotient.inductionOn' z fun z => ?_
                  change intKronecker S (k + 1) (intCoboundary S k β.1) z.1 = 0
                  rw [intKronecker_coboundary]; exact intKronecker_eq_zero_of_rel_subcomplex S A β.2 z.2)

@[simp] lemma intRelKronecker_mk (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) (α : intRelCocycles S A n) (z : intRelCycles S A n) :
    intRelKronecker S A n (intRelCohomologyMk S A n α) (intRelHomologyMk S A n z) = intKronecker S n α.1 z.1 := rfl

private lemma intChainCast_mem_cycles (S : SSet.{0}) {m n : ℕ} (h : m = n) {z : IntChain S m} (hz : z ∈ intCycles S m) :
    intChainCast S h z ∈ intCycles S n := by subst h; simpa using hz

private lemma intChainCast_mem_relCycles (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) {z : IntChain S m}
    (hz : z ∈ intRelCycles S A m) : intChainCast S h z ∈ intRelCycles S A n := by subst h; simpa using hz

private lemma neg_one_pow_cancel (p : ℕ) : (-1 : ℤ) ^ (p + 1) * (-1 : ℤ) ^ p = -1 := by
  rw [pow_succ, show (-1 : ℤ) ^ p * -1 * (-1 : ℤ) ^ p = -((-1 : ℤ) ^ p * (-1 : ℤ) ^ p) by ring,
    ← pow_add, show p + p = 2 * p by ring, pow_mul]; norm_num

private lemma intChainCap_mem_cycles (S : SSet.{0}) {p q : ℕ} (z : intCycles S (p + q)) (β : intCocycles S q) :
    intChainCap S z.1 β.1 ∈ intCycles S p := by
  cases p with
  | zero => trivial
  | succ p' =>
    change intBoundary S p' (intChainCap S z.1 β.1) = 0
    let z' := intChainCast S (Nat.add_right_comm p' 1 q) z.1
    have hbd : intBoundary S (p' + q) z' = 0 := intChainCast_mem_cycles S (Nat.add_right_comm p' 1 q) z.2
    rw [← show intChainCast S (Nat.add_right_comm p' q 1) z' = z.1 by simp only [z', intChainCast_trans, intChainCast_refl],
      intBoundary_intChainCap, show intCoboundary S q β.1 = 0 from β.2, map_zero, smul_zero, sub_zero, hbd, map_zero, LinearMap.zero_apply]

/-- Absolute integral cap product `H_{p+q}(S; ℤ) →ₗ H^q(S; ℤ) →ₗ H_p(S; ℤ)`. -/
def intCap (S : SSet.{0}) {p q : ℕ} : IntHomology S (p + q) →ₗ[ℤ] IntCohomology S q →ₗ[ℤ] IntHomology S p :=
  Submodule.liftQ _
    { toFun := fun z => Submodule.liftQ _
        { toFun := fun β => intHomologyMk S p ⟨intChainCap S z.1 β.1, intChainCap_mem_cycles S z β⟩
          map_add' := fun _ _ => congrArg (intHomologyMk S p) (Subtype.ext (map_add _ _ _))
          map_smul' := fun _ _ => congrArg (intHomologyMk S p) (Subtype.ext (map_smul _ _ _)) }
        (by cases q with
          | zero => simp [intCoboundaries]
          | succ q' =>
            rintro _ ⟨γ, rfl⟩
            refine (Submodule.Quotient.mk_eq_zero _).mpr
              ⟨(-1 : ℤ) ^ (p + 1) • intChainCap S (intChainCast S (Nat.add_right_comm p q' 1) z.1) γ, Subtype.ext ?_⟩
            change intBoundary S p _ = intChainCap S z.1 (intCoboundary S q' γ)
            rw [map_zsmul, intBoundary_intChainCap, show intBoundary S (p + q') z.1 = 0 from z.2,
              map_zero, LinearMap.zero_apply, zero_sub, smul_neg, smul_smul, neg_one_pow_cancel, neg_one_smul, neg_neg])
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => congrArg (intHomologyMk S p) (Subtype.ext (by simp))
      map_smul' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => congrArg (intHomologyMk S p) (Subtype.ext (by simp)) }
    (by rintro _ ⟨w, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨intChainCap S (intChainCast S (Nat.add_right_comm p q 1) w) β.1, Subtype.ext ?_⟩
        change intBoundary S p _ = intChainCap S (intBoundary S (p + q) w) β.1
        rw [intBoundary_intChainCap, show intCoboundary S q β.1 = 0 from β.2, map_zero, smul_zero, sub_zero])

@[simp] lemma intCap_mk (S : SSet.{0}) {p q : ℕ} (z : intCycles S (p + q)) (β : intCocycles S q) :
    intCap S (intHomologyMk S (p + q) z) (intCohomologyMk S q β) = intHomologyMk S p ⟨intChainCap S z.1 β.1, intChainCap_mem_cycles S z β⟩ := rfl

private lemma intChainCap_mem_cycles_of_rel (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ}
    (z : intRelCycles S A (p + q)) (β : intRelCocycles S A q) : intChainCap S z.1 β.1 ∈ intCycles S p := by
  cases p with
  | zero => trivial
  | succ p' =>
    change intBoundary S p' (intChainCap S z.1 β.1) = 0
    let z' := intChainCast S (Nat.add_right_comm p' 1 q) z.1
    have hbd : intBoundary S (p' + q) z' ∈ intSubcomplexChains S A (p' + q) :=
      intChainCast_mem_relCycles S A (Nat.add_right_comm p' 1 q) z.2
    rw [← show intChainCast S (Nat.add_right_comm p' q 1) z' = z.1 by simp only [z', intChainCast_trans, intChainCast_refl],
      intBoundary_intChainCap, show intCoboundary S q β.1 = 0 from β.2.2, map_zero, smul_zero, sub_zero]
    exact intChainCap_eq_zero_of_subcomplex_rel S A hbd β.2.1

/-- Relative cap product `H_{p+q}(S, A; ℤ) →ₗ H^q(S, A; ℤ) →ₗ H_p(S; ℤ)`. -/
def intRelCapRel (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ} :
    IntRelHomology S A (p + q) →ₗ[ℤ] IntRelCohomology S A q →ₗ[ℤ] IntHomology S p :=
  Submodule.liftQ _
    { toFun := fun z => Submodule.liftQ _
        { toFun := fun β => intHomologyMk S p ⟨intChainCap S z.1 β.1, intChainCap_mem_cycles_of_rel S A z β⟩
          map_add' := fun _ _ => congrArg (intHomologyMk S p) (Subtype.ext (map_add _ _ _))
          map_smul' := fun _ _ => congrArg (intHomologyMk S p) (Subtype.ext (map_smul _ _ _)) }
        (by cases q with
          | zero => simp [intRelCoboundaries]
          | succ q' =>
            rintro _ ⟨γ, rfl⟩
            refine (Submodule.Quotient.mk_eq_zero _).mpr
              ⟨(-1 : ℤ) ^ (p + 1) • intChainCap S (intChainCast S (Nat.add_right_comm p q' 1) z.1) γ.1, Subtype.ext ?_⟩
            change intBoundary S p _ = intChainCap S z.1 (intCoboundary S q' γ.1)
            have hz2 : intBoundary S (p + q') z.1 ∈ intSubcomplexChains S A (p + q') := z.2
            rw [map_zsmul, intBoundary_intChainCap, intChainCap_eq_zero_of_subcomplex_rel S A hz2 γ.2,
              zero_sub, smul_neg, smul_smul, neg_one_pow_cancel, neg_one_smul, neg_neg])
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => congrArg (intHomologyMk S p) (Subtype.ext (by simp))
      map_smul' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun _ => congrArg (intHomologyMk S p) (Subtype.ext (by simp)) }
    (sup_le
      (by rintro _ ⟨w, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
          refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨intChainCap S (intChainCast S (Nat.add_right_comm p q 1) w) β.1, Subtype.ext ?_⟩
          change intBoundary S p _ = intChainCap S (intBoundary S (p + q) w) β.1
          rw [intBoundary_intChainCap, show intCoboundary S q β.1 = 0 from β.2.2, map_zero, smul_zero, sub_zero])
      (by rintro _ ⟨a, rfl⟩; refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
          refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, Subtype.ext ?_⟩
          change intBoundary S p 0 = intChainCap S (intChainMap A.ι (p + q) a) β.1
          rw [map_zero, intChainCap_eq_zero_of_subcomplex_rel S A ⟨a, rfl⟩ β.2.1]))

@[simp] lemma intRelCapRel_mk (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ} (z : intRelCycles S A (p + q)) (β : intRelCocycles S A q) :
    intRelCapRel S A (intRelHomologyMk S A (p + q) z) (intRelCohomologyMk S A q β) =
      intHomologyMk S p ⟨intChainCap S z.1 β.1, intChainCap_mem_cycles_of_rel S A z β⟩ := rfl

/-- Exact Kronecker–cup–cap adjointness: `⟨α, z ∩ β⟩ = ⟨α ⌣ β, z⟩`. -/
theorem intKronecker_intCap (S : SSet.{0}) {p q : ℕ} (α : IntCohomology S p) (z : IntHomology S (p + q)) (β : IntCohomology S q) :
    intHomologyKronecker S p α (intCap S z β) = intHomologyKronecker S (p + q) (intCup S α β) z :=
  Quotient.inductionOn₃' α z β fun α z β => by
    change intKronecker S p α.1 (intChainCap S z.1 β.1) =
      intHomologyKronecker S (p + q) (intCup S (intCohomologyMk S p α) (intCohomologyMk S q β)) (intHomologyMk S (p + q) z)
    rw [intCup_mk, intHomologyKronecker_mk]; exact intKronecker_intChainCap S α.1 z.1 β.1

/-- Relative Kronecker–cup–cap adjointness: `⟨α, z ∩ β⟩_S = ⟨α ⌣ β, z⟩_{S,A}`. -/
theorem intKronecker_intRelCapRel (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ}
    (α : IntCohomology S p) (z : IntRelHomology S A (p + q)) (β : IntRelCohomology S A q) :
    intHomologyKronecker S p α (intRelCapRel S A z β) = intRelKronecker S A (p + q) (intCupRelRight S A α β) z :=
  Quotient.inductionOn₃' α z β fun α z β => by
    change intKronecker S p α.1 (intChainCap S z.1 β.1) =
      intRelKronecker S A (p + q) (intCupRelRight S A (intCohomologyMk S p α) (intRelCohomologyMk S A q β)) (intRelHomologyMk S A (p + q) z)
    rw [intCupRelRight_mk, intRelKronecker_mk]; exact intKronecker_intChainCap S α.1 z.1 β.1

/-- Naturality of `intRelCapRel` under continuous pair maps: `f_*(z ∩ f^* α) = (f_* z) ∩ α`. -/
theorem intTopRelCapRel_natural {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hAB : Set.MapsTo f A B) {p q : ℕ} (z : IntTopRelHomology X A (p + q)) (α : IntTopRelCohomology Y B q) :
    intTopHomologyMap f p (intRelCapRel (topSSet X) (subspaceSubcomplex X A) z (intTopRelCohomologyMap f hAB q α)) =
      intRelCapRel (topSSet Y) (subspaceSubcomplex Y B) (intTopRelHomologyMap f hAB (p + q) z) α :=
  Quotient.inductionOn₂' z α fun z α => congrArg (intHomologyMk (topSSet Y) p) (Subtype.ext (intChainMap_intChainCap (topSSetMap f) z.1 α.1))

lemma intTopRelCapRel_empty_eq_cap (X : Type) [TopologicalSpace X] {p q : ℕ}
    (z : IntTopRelHomology X ∅ (p + q)) (α : IntTopRelCohomology X ∅ q) :
    intRelCapRel (topSSet X) (subspaceSubcomplex X ∅) z α =
      intCap (topSSet X) (intTopRelHomologyEmptyEquiv X (p + q) z) (intTopRelCohomologyEmptyEquiv X q α) :=
  Quotient.inductionOn₂' z α fun z α => by
    have hEmp : ∀ k, IsEmpty (((subspaceSubcomplex X ∅ : (topSSet X).Subcomplex) : SSet.{0}) _⦋k⦌) :=
      fun k => ⟨fun ⟨_, hσ⟩ => hσ ⟨stdSimplexZeroVertex k, rfl⟩⟩
    have hz_all : ∀ {n : ℕ} (w : intRelCycles (topSSet X) (subspaceSubcomplex X ∅) n), w.1 ∈ intCycles (topSSet X) n := fun {n} w => by
      cases n with
      | zero => trivial
      | succ k => rcases w.2 with ⟨a, ha⟩; have ha0 : a = 0 := by ext τ; exact (hEmp k).elim τ
                  rw [ha0, map_zero] at ha; exact ha.symm
    have h1 : intTopRelHomologyEmptyEquiv X (p + q) (intRelHomologyMk _ _ (p + q) z) = intHomologyMk (topSSet X) (p + q) ⟨z.1, hz_all z⟩ := rfl
    have h2 : intTopRelCohomologyEmptyEquiv X q (intRelCohomologyMk _ _ q α) = intCohomologyMk (topSSet X) q ⟨α.1, α.2.2⟩ := by
      change intRelCohomologyBotEquiv (topSSet X) q (intRelCohomologySubCast _ q (intRelCohomologyMk _ _ q α)) = _
      rw [intRelCohomologySubCast_mk]; rfl
    change intRelCapRel (topSSet X) (subspaceSubcomplex X ∅) (intRelHomologyMk _ _ (p + q) z) (intRelCohomologyMk _ _ q α) =
      intCap (topSSet X) (intTopRelHomologyEmptyEquiv X (p + q) (intRelHomologyMk _ _ (p + q) z))
        (intTopRelCohomologyEmptyEquiv X q (intRelCohomologyMk _ _ q α))
    rw [h1, h2]; rfl

/-- Canonical `0`-cycle `[pt] ∈ H_0(PUnit; ℤ)`. -/
def punitZeroCycle : IntTopHomology PUnit.{1} 0 :=
  intHomologyMk (topSSet PUnit.{1}) 0
    ⟨intSimplexChain (topSSet PUnit.{1})
      (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩),
      Submodule.mem_top⟩

/-- Non-vacuous sanity check: on `PUnit.{1}`, `⟨1, [pt] ∩ 1⟩ = ⟨1 ⌣ 1, [pt]⟩ = 1`. -/
theorem intCap_punit_sanity :
    intHomologyKronecker (topSSet PUnit.{1}) 0 (intCohomologyOne (topSSet PUnit.{1}))
        (intCap (topSSet PUnit.{1}) (p := 0) (q := 0) punitZeroCycle (intCohomologyOne (topSSet PUnit.{1}))) = 1 := by
  rw [intKronecker_intCap (topSSet PUnit.{1}) (p := 0) (q := 0), intCup_one_right]
  exact intKronecker_simplexChain (topSSet PUnit.{1}) 0 (intCochainOne (topSSet PUnit.{1})) _

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
