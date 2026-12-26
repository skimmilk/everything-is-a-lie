/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCapProduct

/-!
# Compactly Supported Integral Cohomology, Orientation Systems, and the Duality Map

Builds on `IntegralCapProduct` to define:
1. `IntZHomology`: `ℤ`-graded integral singular homology (avoiding `ℕ`-subtraction degeneracies).
2. `IntCompactCohomology U k`: compactly supported integral cohomology as the directed colimit
   over compact subsets `K ⊆ U`, plus `intCompactCohomologyUnivEquiv` for compact `M`.
3. `IntOrientationSystem M d`: compatible family of relative integral fundamental classes
   `fundClass U hU K ∈ H_d(U, U \ K; ℤ)` generating `H_d(U, U \ {x}; ℤ) ≃ ℤ` at every `x ∈ U`,
   plus `intGlobalFundClass`, `intDualityMap`, `intDualityMap_univ_eq_cap`, and
   `intDualityMap_empty_bijective`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open scoped BigOperators

/-! ### 1. `ℤ`-Graded Integral Singular Homology -/

/-- `ℤ`-graded integral singular homology: `H_n(X; ℤ)` for `m = n ≥ 0` and `PUnit.{1}` for `m < 0`. -/
def IntZHomology (X : Type) [TopologicalSpace X] (m : ℤ) : Type :=
  match m with
  | Int.ofNat n => IntTopHomology X n
  | Int.negSucc _ => PUnit.{1}

instance (X : Type) [TopologicalSpace X] (m : ℤ) : AddCommGroup (IntZHomology X m) :=
  match m with
  | Int.ofNat n => inferInstanceAs (AddCommGroup (IntTopHomology X n))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit.{1})

instance (X : Type) [TopologicalSpace X] (m : ℤ) : Module ℤ (IntZHomology X m) :=
  match m with
  | Int.ofNat n => inferInstanceAs (Module ℤ (IntTopHomology X n))
  | Int.negSucc _ => inferInstanceAs (Module ℤ PUnit.{1})

def intZHomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (m : ℤ) :
    IntZHomology X m →ₗ[ℤ] IntZHomology Y m :=
  match m with
  | Int.ofNat n => intTopHomologyMap f n
  | Int.negSucc _ => 0

def intZHomologyOfNatEquiv (X : Type) [TopologicalSpace X] (n : ℕ) : IntZHomology X (n : ℤ) ≃ₗ[ℤ] IntTopHomology X n :=
  LinearEquiv.refl ℤ _

def intZHomologySubEquiv (X : Type) [TopologicalSpace X] {d k : ℕ} (hk : k ≤ d) :
    IntZHomology X ((d : ℤ) - k) ≃ₗ[ℤ] IntTopHomology X (d - k) :=
  (show ((d : ℤ) - k) = ((d - k : ℕ) : ℤ) by omega).symm ▸ intZHomologyOfNatEquiv X (d - k)

lemma intZHomologyNeg_subsingleton (X : Type) [TopologicalSpace X] (n : ℕ) : Subsingleton (IntZHomology X (Int.negSucc n)) :=
  inferInstanceAs (Subsingleton PUnit.{1})

/-! ### 2. Compactly Supported Integral Cohomology -/

def intCompactRes {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ) (K₁ K₂ : CompactIn U) (h : K₁ ≤ K₂) :
    IntTopRelCohomology ↥U (uCompl U K₁) k →ₗ[ℤ] IntTopRelCohomology ↥U (uCompl U K₂) k :=
  intTopRelCohomologyMap (ContinuousMap.id ↥U) (uCompl_mapsTo U h) k

/-- Compactly supported integral cohomology `H^k_c(U; ℤ) = colim_{K ⊆ U compact} H^k(U, U \ K; ℤ)`. -/
abbrev IntCompactCohomology {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ) : Type :=
  Module.DirectLimit (fun K : CompactIn U => IntTopRelCohomology ↥U (uCompl U K) k) (intCompactRes U k)

def intCompactCohomologyOf {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ) (K : CompactIn U) :
    IntTopRelCohomology ↥U (uCompl U K) k →ₗ[ℤ] IntCompactCohomology U k where
  toFun := Module.DirectLimit.of ℤ (CompactIn U) (fun K : CompactIn U => IntTopRelCohomology ↥U (uCompl U K) k) (intCompactRes U k) K
  map_add' _ _ := map_add _ _ _
  map_smul' r x := (Module.DirectLimit.of ℤ (CompactIn U) (fun K : CompactIn U => IntTopRelCohomology ↥U (uCompl U K) k) (intCompactRes U k) K).toAddMonoidHom.map_zsmul r x

def intCompactCohomologyLift {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ) {P : Type} [AddCommGroup P] [Module ℤ P]
    (g : ∀ K : CompactIn U, IntTopRelCohomology ↥U (uCompl U K) k →ₗ[ℤ] P)
    (hg : ∀ K₁ K₂ (h : K₁ ≤ K₂) x, g K₂ (intCompactRes U k K₁ K₂ h x) = g K₁ x) : IntCompactCohomology U k →ₗ[ℤ] P where
  toFun := Module.DirectLimit.lift ℤ (CompactIn U) (fun K : CompactIn U => IntTopRelCohomology ↥U (uCompl U K) k) (intCompactRes U k) g hg
  map_add' _ _ := map_add _ _ _
  map_smul' r x := by
    rw [RingHom.id_apply]
    exact ((Module.DirectLimit.lift ℤ (CompactIn U)
      (fun K : CompactIn U => IntTopRelCohomology ↥U (uCompl U K) k) (intCompactRes U k) g hg).toAddMonoidHom.map_zsmul r x).trans
      (by rw [← Int.cast_smul_eq_zsmul ℤ, Int.cast_id]; rfl)

@[simp] lemma intCompactCohomologyLift_of {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ)
    {P : Type} [AddCommGroup P] [Module ℤ P]
    (g : ∀ K : CompactIn U, IntTopRelCohomology ↥U (uCompl U K) k →ₗ[ℤ] P)
    (hg : ∀ K₁ K₂ (h : K₁ ≤ K₂) x, g K₂ (intCompactRes U k K₁ K₂ h x) = g K₁ x)
    (K : CompactIn U) (x : IntTopRelCohomology ↥U (uCompl U K) k) :
    intCompactCohomologyLift U k g hg (intCompactCohomologyOf U k K x) = g K x :=
  Module.DirectLimit.lift_of g hg x

lemma intCompactCohomology_hom_ext {M : Type} [TopologicalSpace M] {U : Set M} {k : ℕ}
    {P : Type} [AddCommGroup P] [Module ℤ P] {f g : IntCompactCohomology U k →ₗ[ℤ] P}
    (h : ∀ K x, f (intCompactCohomologyOf U k K x) = g (intCompactCohomologyOf U k K x)) : f = g :=
  LinearMap.ext fun y => by
    obtain ⟨K, x, rfl⟩ := Module.DirectLimit.exists_of y
    exact h K x

lemma intCompactRes_comp {M : Type} [TopologicalSpace M] {U : Set M} {k : ℕ} {K₁ K₂ K₃ : CompactIn U}
    (h₁₂ : K₁ ≤ K₂) (h₂₃ : K₂ ≤ K₃) (α : IntTopRelCohomology ↥U (uCompl U K₁) k) :
    intCompactRes U k K₂ K₃ h₂₃ (intCompactRes U k K₁ K₂ h₁₂ α) = intCompactRes U k K₁ K₃ (h₁₂.trans h₂₃) α :=
  Quotient.inductionOn' α fun _ => rfl

lemma intCompactCohomology_exists_of {M : Type} [TopologicalSpace M] (W : Set M) (k : ℕ) (x : IntCompactCohomology W k) :
    ∃ K α, x = intCompactCohomologyOf W k K α := by
  obtain ⟨K, α, h⟩ := Module.DirectLimit.exists_of x; exact ⟨K, α, h.symm⟩

lemma intCompactCohomologyOf_res {M : Type} [TopologicalSpace M] {W : Set M} {k : ℕ} {K₁ K₂ : CompactIn W}
    (h : K₁ ≤ K₂) (α : IntTopRelCohomology ↥W (uCompl W K₁) k) :
    intCompactCohomologyOf W k K₂ (intCompactRes W k K₁ K₂ h α) = intCompactCohomologyOf W k K₁ α :=
  Module.DirectLimit.of_f

lemma intCompactCohomologyOf_eq_zero_iff {M : Type} [TopologicalSpace M] {W : Set M} {k : ℕ}
    {K : CompactIn W} {α : IntTopRelCohomology ↥W (uCompl W K) k} :
    intCompactCohomologyOf W k K α = 0 ↔ ∃ K' : CompactIn W, ∃ h : K ≤ K', intCompactRes W k K K' h α = 0 := by
  let _ : DirectedSystem (fun K : CompactIn W => IntTopRelCohomology ↥W (uCompl W K) k) (fun K₁ K₂ h => intCompactRes W k K₁ K₂ h) :=
    ⟨fun _ x => Quotient.inductionOn' x fun _ => rfl, fun _ _ _ h₁₂ h₂₃ α => intCompactRes_comp h₁₂ h₂₃ α⟩
  exact ⟨fun h0 => Module.DirectLimit.of.zero_exact h0, fun ⟨K', h, h0⟩ => by rw [← intCompactCohomologyOf_res h, h0, map_zero]⟩

/-- For compact `M`, `IntCompactCohomology Set.univ k ≃ₗ[ℤ] IntTopCohomology M k`. -/
def intCompactCohomologyUnivEquiv (M : Type) [TopologicalSpace M] [CompactSpace M] (k : ℕ) :
    IntCompactCohomology (Set.univ : Set M) k ≃ₗ[ℤ] IntTopCohomology M k := by
  let topK : CompactIn (Set.univ : Set M) := univCompact M
  have hle : ∀ K : CompactIn (Set.univ : Set M), K ≤ topK := fun _ _ _ => trivial
  let eLim : IntCompactCohomology (Set.univ : Set M) k ≃ₗ[ℤ] IntTopRelCohomology ↥(Set.univ : Set M) (uCompl Set.univ topK) k :=
    LinearEquiv.ofLinearMap
      (intCompactCohomologyLift Set.univ k (fun K => intCompactRes Set.univ k K topK (hle K)) fun _ _ _ x => intCompactRes_comp _ _ x)
      (intCompactCohomologyOf Set.univ k topK)
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, intCompactCohomologyLift_of]
        exact Quotient.inductionOn' x fun _ => rfl)
      (intCompactCohomology_hom_ext fun K x => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, intCompactCohomologyLift_of]
        exact intCompactCohomologyOf_res (hle K) x)
  have huEmpty : uCompl (Set.univ : Set M) topK = ∅ := by ext x; simp [uCompl, topK, univCompact]
  exact eLim.trans ((huEmpty.symm ▸ intTopRelCohomologyEmptyEquiv ↥(Set.univ : Set M) k).trans
    (intTopCohomologyEquivOfHomeomorph (Homeomorph.Set.univ M) k))

/-! ### 3. Integral Orientation Systems and the Cap-Product Duality Map -/

/-- Compatible family of integral local fundamental classes `μ_{U, K} ∈ H_d(U, U \ K; ℤ)` whose
restriction to every singleton `{x}` generates `H_d(U, U \ {x}; ℤ) ≃ ℤ`. -/
structure IntOrientationSystem (M : Type) [TopologicalSpace M] (d : ℕ) where
  fundClass : ∀ (U : Set M), IsOpen U → ∀ (K : CompactIn U), IntTopRelHomology ↥U (uCompl U K) d
  compat_compact : ∀ (U : Set M) (hU : IsOpen U) (K₁ K₂ : CompactIn U) (h : K₁ ≤ K₂),
    intTopRelHomologyMap (ContinuousMap.id ↥U) (uCompl_mapsTo U h) d (fundClass U hU K₂) = fundClass U hU K₁
  compat_open : ∀ (U V : Set M) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V) (K : CompactIn U),
    intTopRelHomologyMap (openIncl hUV) (uCompl_openIncl_mapsTo hUV K) d (fundClass U hU K) =
      fundClass V hV ⟨K.1, K.2.1, K.2.2.trans hUV⟩
  fundClass_singleton_generates : ∀ (U : Set M) (hU : IsOpen U) (x : M) (hx : x ∈ U),
    Function.Bijective (LinearMap.toSpanSingleton ℤ _ (fundClass U hU ⟨{x}, isCompact_singleton, Set.singleton_subset_iff.mpr hx⟩))

/-- Global integral fundamental class `[M]_ℤ ∈ H_d(M; ℤ)` extracted from an integral orientation system. -/
def intGlobalFundClass {M : Type} [TopologicalSpace M] [CompactSpace M] {d : ℕ}
    (O : IntOrientationSystem M d) : IntTopHomology M d :=
  have huEmpty : uCompl (Set.univ : Set M) (univCompact M) = ∅ := by ext x; simp [uCompl, univCompact]
  intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) d
    (intTopRelHomologyEmptyEquiv ↥(Set.univ : Set M) d (huEmpty ▸ O.fundClass Set.univ isOpen_univ (univCompact M)))

/-- Integral cap-product duality map `H^k_c(U; ℤ) →ₗ[ℤ] H_{d-k}(U; ℤ)`. -/
def intDualityMap {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : IntOrientationSystem M d) (U : Set M) (hU : IsOpen U) (k : ℕ) :
    IntCompactCohomology U k →ₗ[ℤ] IntZHomology ↥U ((d : ℤ) - k) :=
  if hk : k ≤ d then
    (intZHomologySubEquiv ↥U hk).symm.toLinearMap.comp <|
      intCompactCohomologyLift U k
        (fun K => intRelCapRel (topSSet ↥U) (subspaceSubcomplex ↥U (uCompl U K))
          (intRelHomologyCast (topSSet ↥U) (subspaceSubcomplex ↥U (uCompl U K)) (Nat.sub_add_cancel hk).symm (O.fundClass U hU K)))
        (fun K₁ K₂ h α => by
          have hnat := intTopRelCapRel_natural (ContinuousMap.id ↥U) (uCompl_mapsTo U h)
            (intRelHomologyCast (topSSet ↥U) (subspaceSubcomplex ↥U (uCompl U K₂)) (Nat.sub_add_cancel hk).symm (O.fundClass U hU K₂)) α
          have hid : intTopHomologyMap (ContinuousMap.id ↥U) (d - k) = LinearMap.id :=
            LinearMap.ext fun z => Quotient.inductionOn' z fun z => congrArg (intHomologyMk _ _) (Subtype.ext (by
              change intChainMap (topSSetMap (ContinuousMap.id ↥U)) (d - k) z.1 = z.1
              rw [show topSSetMap (ContinuousMap.id ↥U) = 𝟙 (topSSet ↥U) from TopCat.toSSet.map_id _, intChainMap_id]))
          rw [hid, LinearMap.id_apply] at hnat; dsimp only [intCompactRes]; rw [hnat]; congr 1
          have hcast : ∀ (m : ℕ) (heq : d = m) (z : IntTopRelHomology ↥U (uCompl U K₂) d),
              intTopRelHomologyMap (ContinuousMap.id ↥U) (uCompl_mapsTo U h) m (intRelHomologyCast _ _ heq z) =
              intRelHomologyCast _ _ heq (intTopRelHomologyMap (ContinuousMap.id ↥U) (uCompl_mapsTo U h) d z) := by rintro _ rfl z; rfl
          rw [hcast _ _ _, O.compat_compact U hU K₁ K₂ h])
  else 0

/-- On compact `M`, `intDualityMap` on `Set.univ` equals cap product with `intGlobalFundClass O`. -/
theorem intDualityMap_univ_eq_cap {M : Type} [TopologicalSpace M] [CompactSpace M] {d : ℕ}
    (O : IntOrientationSystem M d) {k : ℕ} (hk : k ≤ d) (x : IntCompactCohomology (Set.univ : Set M) k) :
    intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) (d - k)
        (intZHomologySubEquiv ↥(Set.univ : Set M) hk (intDualityMap O Set.univ isOpen_univ k x)) =
      intCap (topSSet M) (intHomologyCast (topSSet M) (Nat.sub_add_cancel hk).symm (intGlobalFundClass O))
        (intCompactCohomologyUnivEquiv M k x) := by
  obtain ⟨K, α, rfl⟩ := intCompactCohomology_exists_of Set.univ k x
  have hle : K ≤ univCompact M := fun _ _ => trivial
  rw [← intCompactCohomologyOf_res hle α]
  generalize intCompactRes Set.univ k K (univCompact M) hle α = β
  have hD : intZHomologySubEquiv ↥(Set.univ : Set M) hk
      (intDualityMap O Set.univ isOpen_univ k (intCompactCohomologyOf Set.univ k (univCompact M) β)) =
      intRelCapRel (topSSet ↥(Set.univ : Set M)) (subspaceSubcomplex ↥(Set.univ : Set M) (uCompl Set.univ (univCompact M)))
        (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm (O.fundClass Set.univ isOpen_univ (univCompact M))) β := by
    dsimp only [intDualityMap]; rw [dif_pos hk]; change intZHomologySubEquiv _ hk ((intZHomologySubEquiv _ hk).symm _) = _
    rw [LinearEquiv.apply_symm_apply, intCompactCohomologyLift_of]
  rw [hD]
  have huEmpty : uCompl (Set.univ : Set M) (univCompact M) = ∅ := by ext y; simp [uCompl, univCompact]
  have hEq : ∀ (A : Set ↥(Set.univ : Set M)) (hA : A = ∅) (z : IntTopRelHomology ↥(Set.univ : Set M) A d)
      (γ : IntTopRelCohomology ↥(Set.univ : Set M) A k),
      intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) (d - k)
        (intRelCapRel (topSSet ↥(Set.univ : Set M)) (subspaceSubcomplex ↥(Set.univ : Set M) A)
          (intRelHomologyCast _ _ (Nat.sub_add_cancel hk).symm z) γ) =
      intCap (topSSet M) (intHomologyCast (topSSet M) (Nat.sub_add_cancel hk).symm
          (intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) d (intTopRelHomologyEmptyEquiv _ d (hA ▸ z))))
        (intTopCohomologyEquivOfHomeomorph (Homeomorph.Set.univ M) k (intTopRelCohomologyEmptyEquiv _ k (hA ▸ γ))) := by
    rintro _ rfl z γ; rw [intTopRelCapRel_empty_eq_cap]
    have hcast : ∀ {a b : ℕ} (hab : a = b) (w : IntTopRelHomology ↥(Set.univ : Set M) ∅ a),
        intTopRelHomologyEmptyEquiv _ b (intRelHomologyCast _ _ hab w) = intHomologyCast _ hab (intTopRelHomologyEmptyEquiv _ a w) := by rintro _ _ rfl _; rfl
    rw [hcast]; generalize intTopRelHomologyEmptyEquiv _ d z = u; generalize intTopRelCohomologyEmptyEquiv _ k γ = v
    have hcastH : ∀ {a b : ℕ} (hab : a = b) (w : IntTopHomology ↥(Set.univ : Set M) a),
        intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) b (intHomologyCast _ hab w) =
          intHomologyCast _ hab (intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) a w) := by rintro _ _ rfl _; rfl
    rw [← hcastH]; generalize intHomologyCast _ (Nat.sub_add_cancel hk).symm u = u'
    refine Quotient.inductionOn₂' u' v fun u' v => congrArg (intHomologyMk (topSSet M) (d - k)) (Subtype.ext ?_)
    have h := intChainMap_intChainCap (topSSetMap ⟨Homeomorph.Set.univ M, (Homeomorph.Set.univ M).continuous⟩)
      u'.1 (intCochainMap (topSSetMap ⟨(Homeomorph.Set.univ M).symm, (Homeomorph.Set.univ M).symm.continuous⟩) k v.1)
    have hinv : intCochainMap (topSSetMap ⟨Homeomorph.Set.univ M, (Homeomorph.Set.univ M).continuous⟩) k
        (intCochainMap (topSSetMap ⟨(Homeomorph.Set.univ M).symm, (Homeomorph.Set.univ M).symm.continuous⟩) k v.1) = v.1 :=
      funext fun _ => congrArg v.1 (((TopCat.of ↥(Set.univ : Set M)).toSSetObjEquiv _).injective (by ext _; rfl))
    rwa [hinv] at h
  refine (hEq _ huEmpty (O.fundClass Set.univ isOpen_univ (univCompact M)) β).trans ?_
  congr 1; simp only [intCompactCohomologyUnivEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap, intCompactCohomologyLift_of]
  congr 1
  have hβ : intCompactRes Set.univ k (univCompact M) (univCompact M) (le_refl _) β = β := Quotient.inductionOn' β fun _ => rfl
  rw [hβ]
  have htr : ∀ (S : Set ↥(Set.univ : Set M)) (hS : S = ∅) (w : IntTopRelCohomology ↥(Set.univ : Set M) S k),
      intTopRelCohomologyEmptyEquiv ↥(Set.univ : Set M) k (hS ▸ w) =
        (hS.symm ▸ intTopRelCohomologyEmptyEquiv ↥(Set.univ : Set M) k) w := by rintro _ rfl _; rfl
  exact htr _ huEmpty β

/-- On `∅`, `intDualityMap` is unconditionally bijective for every `k`. -/
theorem intDualityMap_empty_bijective {M : Type} [TopologicalSpace M] {d : ℕ}
    (O : IntOrientationSystem M d) (k : ℕ) : Function.Bijective (intDualityMap O ∅ isOpen_empty k) := by
  have hdom : Subsingleton (IntCompactCohomology (∅ : Set M) k) := ⟨fun x y => by
    obtain ⟨K₁, α₁, rfl⟩ := intCompactCohomology_exists_of ∅ k x; obtain ⟨K₂, α₂, rfl⟩ := intCompactCohomology_exists_of ∅ k y
    have hK : K₁ = K₂ := Subtype.ext (le_antisymm (K₁.2.2.trans (Set.empty_subset _)) (K₂.2.2.trans (Set.empty_subset _)))
    subst hK
    have hsub : Subsingleton (IntTopRelCohomology ↥(∅ : Set M) (uCompl ∅ K₁) k) := ⟨fun a b =>
      Quotient.inductionOn₂' a b fun _ _ => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun σ =>
        ((TopCat.of ↥(∅ : Set M)).toSSetObjEquiv (op ⦋k⦌) σ (stdSimplexZeroVertex k)).2.elim))⟩
    rw [Subsingleton.elim α₁ α₂]⟩
  have hcod : Subsingleton (IntZHomology ↥(∅ : Set M) ((d : ℤ) - k)) := by
    cases h : ((d : ℤ) - k) with
    | ofNat n =>
      exact (intZHomologyOfNatEquiv ↥(∅ : Set M) n).toEquiv.subsingleton_congr.mpr
        ⟨fun x y => Quotient.inductionOn₂' x y fun _ _ => congrArg (intHomologyMk _ n)
          (Subtype.ext (Finsupp.ext fun σ => ((TopCat.of ↥(∅ : Set M)).toSSetObjEquiv (op ⦋n⦌) σ (stdSimplexZeroVertex n)).2.elim))⟩
    | negSucc n => exact intZHomologyNeg_subsingleton _ n
  exact ⟨Function.injective_of_subsingleton _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
