/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.HomologyModelBridge
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PoincareDualityCap

/-!
# Simplicial Mod-2 Universal Coefficients and Five-Lemma Pair Isomorphism

This module provides simplicial-level universal coefficients and relative cohomology
isomorphism tools over `ZMod 2`:

1. **Simplicial pair maps:** `subRestrictHom`, `relCohMapSSet`, `relHomMapSSet`.
2. **Universal coefficients:** `ssetCohomologyEquivDual : Cohomology S k ≃ₗ Dual (Homology S k)`
   and `ssetRelCohomologyEquivDual : RelCohomology S A k ≃ₗ Dual (RelHomology S A k)`.
3. **Five-lemma relative cohomology isomorphism and duality:**
   `relCohMapSSet_bijective_of_homology_bijective`,
   `relHomMapSSet_surjective_of_coh_injective`, and `ssetHomology_bijective_of_isIso`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

lemma zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  calc a = (a + b) + b := by rw [add_assoc, Mod2CapProduct.zmod2_add_self, add_zero]
    _ = b := by rw [h, zero_add]

lemma zmod2_add_eq_add_swap {a b c d : ZMod 2} (h : a + b = c + d) : a + c = b + d := by
  have h1 : (a + b) + (b + c) = (c + d) + (b + c) := congrArg (· + (b + c)) h
  calc a + c = a + ((b + b) + c) := by rw [Mod2CapProduct.zmod2_add_self, zero_add]
    _ = (a + b) + (b + c) := by ring
    _ = (c + d) + (b + c) := h1
    _ = (c + c) + (b + d) := by ring
    _ = b + d := by rw [Mod2CapProduct.zmod2_add_self, zero_add]

lemma ssetChainMap_id (S : SSet.{0}) (n : ℕ) (c : Mod2CapProduct.Mod2Chain S n) :
    Mod2CapProduct.chainMap (𝟙 S) n c = c := by
  change Finsupp.mapDomain (fun x ↦ x) c = c; exact Finsupp.mapDomain_id

lemma ssetChainMap_comp {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ)
    (c : Mod2CapProduct.Mod2Chain S₁ n) :
    Mod2CapProduct.chainMap (f ≫ g) n c =
      Mod2CapProduct.chainMap g n (Mod2CapProduct.chainMap f n c) :=
  Finsupp.induction_linear c (by simp) (fun _ _ ha hb ↦ by simp [ha, hb]) fun σ r ↦ by
    change Finsupp.mapDomain _ (Finsupp.single σ r) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single σ r))
    simp [Finsupp.mapDomain_single]

/-- Relative cochains vanishing on `A ⊔ B` are the intersection of those vanishing on `A` and `B`. -/
lemma relCochains_sup_eq {S : SSet.{0}} (A B : S.Subcomplex) (n : ℕ) :
    Mod2CapProduct.relCochains S (A ⊔ B) n =
      Mod2CapProduct.relCochains S A n ⊓ Mod2CapProduct.relCochains S B n := by
  ext α; constructor
  · intro h; refine ⟨funext fun ⟨σ, hσ⟩ ↦ congrFun h ⟨σ, Or.inl hσ⟩,
      funext fun ⟨σ, hσ⟩ ↦ congrFun h ⟨σ, Or.inr hσ⟩⟩
  · rintro ⟨hA, hB⟩; funext ⟨σ, hσ⟩
    exact hσ.elim (fun h ↦ congrFun hA ⟨σ, h⟩) (fun h ↦ congrFun hB ⟨σ, h⟩)

private def relToAbsTop (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Mod2CapProduct.RelCohomology S A n →ₗ[ZMod 2] Mod2CapProduct.Cohomology S n :=
  Submodule.mapQ (Mod2CapProduct.relCoboundaries S A n) (Mod2CapProduct.coboundaries S n)
    (LinearMap.id.restrict fun _ hα ↦ hα.2)
    (by
      cases n with
      | zero => simp [Mod2CapProduct.relCoboundaries, Mod2CapProduct.coboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; exact ⟨β.1, rfl⟩)

/-- Restriction of a simplicial pair morphism `(S₁, A₁) → (S₂, A₂)` to subcomplexes `A₁ → A₂`. -/
def subRestrictHom {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) :
    (A₁ : SSet.{0}) ⟶ (A₂ : SSet.{0}) where
  app m := TypeCat.ofHom fun σ ↦ ⟨f.app m σ.1, hf m σ.1 σ.2⟩
  naturality _ _ g := by
    ext ⟨σ, hσ⟩; apply Subtype.ext; exact ConcreteCategory.congr_hom (f.naturality g) σ

/-- Induced map on simplicial relative cohomology for a pair morphism `(S₁, A₁) → (S₂, A₂)`. -/
def relCohMapSSet {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) :
    Mod2CapProduct.RelCohomology S₂ A₂ n →ₗ[ZMod 2] Mod2CapProduct.RelCohomology S₁ A₁ n :=
  Submodule.mapQ (Mod2CapProduct.relCoboundaries S₂ A₂ n) (Mod2CapProduct.relCoboundaries S₁ A₁ n)
    ((Mod2CapProduct.cochainMap f n).restrict fun α hα ↦
      ⟨funext fun ⟨σ, hσ⟩ ↦ congrFun hα.1 ⟨f.app _ σ, hf _ σ hσ⟩, by
        change Mod2CapProduct.coboundary S₁ n (Mod2CapProduct.cochainMap f n α) = 0
        rw [← Mod2CapProduct.cochainMap_coboundary,
          show Mod2CapProduct.coboundary S₂ n α = 0 from hα.2, map_zero]⟩)
    (by
      cases n with
      | zero => simp [Mod2CapProduct.relCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        exact ⟨⟨Mod2CapProduct.cochainMap f k β.1,
          funext fun ⟨σ, hσ⟩ ↦ congrFun β.2 ⟨f.app _ σ, hf _ σ hσ⟩⟩,
          Subtype.ext (Mod2CapProduct.cochainMap_coboundary f k β.1).symm⟩)

/-- Induced map on simplicial relative homology for a pair morphism `(S₁, A₁) → (S₂, A₂)`. -/
def relHomMapSSet {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂) {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (n : ℕ) :
    Mod2CapProduct.RelHomology S₁ A₁ n →ₗ[ZMod 2] Mod2CapProduct.RelHomology S₂ A₂ n :=
  have hsub : ∀ k c, c ∈ Mod2CapProduct.subcomplexChains S₁ A₁ k →
      Mod2CapProduct.chainMap f k c ∈ Mod2CapProduct.subcomplexChains S₂ A₂ k := by
    rintro k _ ⟨w, rfl⟩
    refine ⟨Mod2CapProduct.chainMap (subRestrictHom f hf) k w, ?_⟩
    rw [← ssetChainMap_comp, ← ssetChainMap_comp]; rfl
  Submodule.mapQ (Mod2CapProduct.relBoundaries S₁ A₁ n) (Mod2CapProduct.relBoundaries S₂ A₂ n)
    ((Mod2CapProduct.chainMap f n).restrict fun c hc ↦ by
      cases n with
      | zero => trivial
      | succ m =>
        have hbd : Mod2CapProduct.boundary S₂ m (Mod2CapProduct.chainMap f (m + 1) c) =
            Mod2CapProduct.chainMap f m (Mod2CapProduct.boundary S₁ m c) :=
          (Mod2CapProduct.chainMap_boundary f m c).symm
        change Mod2CapProduct.boundary S₂ m (Mod2CapProduct.chainMap f (m + 1) c) ∈
          Mod2CapProduct.subcomplexChains S₂ A₂ m
        rw [hbd]; exact hsub m _ hc)
    (sup_le
      (by rintro _ ⟨w, rfl⟩
          exact Submodule.mem_sup_left ⟨Mod2CapProduct.chainMap f (n + 1) w,
            Subtype.ext (Mod2CapProduct.chainMap_boundary f n w).symm⟩)
      (by rintro _ ⟨w, rfl⟩
          obtain ⟨w', hw'⟩ := hsub n _ ⟨w, rfl⟩
          exact Submodule.mem_sup_right ⟨w', Subtype.ext hw'⟩))

private lemma kronecker_eq_linear (S : SSet.{0}) (k : ℕ)
    (ψ : Mod2CapProduct.Mod2Chain S k →ₗ[ZMod 2] ZMod 2) (c : Mod2CapProduct.Mod2Chain S k) :
    Mod2CapProduct.kronecker S k (fun σ ↦ ψ (Mod2CapProduct.simplexChain S σ)) c = ψ c :=
  Finsupp.induction_linear c (by simp) (fun _ _ ha hb ↦ by simp [ha, hb]) fun σ r ↦ by
    rw [show Finsupp.single σ r = r • Mod2CapProduct.simplexChain S σ by
      simp [Mod2CapProduct.simplexChain, Finsupp.smul_single], map_smul, map_smul,
      Mod2CapProduct.kronecker_simplexChain, smul_eq_mul, mul_comm]

/-- Universal Coefficient Equivalence `Cohomology S k ≃ₗ Dual (Homology S k)` on any `S : SSet.{0}`. -/
def ssetCohomologyEquivDual (S : SSet.{0}) (k : ℕ) :
    Mod2CapProduct.Cohomology S k ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Mod2CapProduct.Homology S k) :=
  LinearEquiv.ofBijective (Mod2CapProduct.homologyKronecker S k)
    ⟨kronecker_injective S k, fun φ ↦ by
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (φ.comp (Mod2CapProduct.homologyMk S k))
      let α : Mod2CapProduct.Mod2Cochain S k := fun σ ↦ ψ (Mod2CapProduct.simplexChain S σ)
      have hcoc : α ∈ Mod2CapProduct.cocycles S k := funext fun σ ↦ by
        rw [← Mod2CapProduct.kronecker_simplexChain S (k + 1) (Mod2CapProduct.coboundary S k α) σ,
          Mod2CapProduct.kronecker_coboundary, kronecker_eq_linear]
        have hbd : Mod2CapProduct.boundary S k (Mod2CapProduct.simplexChain S σ) ∈
            Mod2CapProduct.cycles S k := by
          cases k with | zero => trivial | succ m => exact Mod2CapProduct.boundary_boundary S m _
        have h1 := LinearMap.congr_fun hψ ⟨_, hbd⟩
        dsimp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
        have h0 : Mod2CapProduct.homologyMk S k ⟨_, hbd⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨Mod2CapProduct.simplexChain S σ, rfl⟩
        change ψ _ = 0; rw [h1, h0, map_zero]
      refine ⟨Mod2CapProduct.cohomologyMk S k ⟨α, hcoc⟩, LinearMap.ext fun z ↦
        Quotient.inductionOn' z fun z ↦ ?_⟩
      change Mod2CapProduct.kronecker S k α z.1 = φ (Mod2CapProduct.homologyMk S k z)
      rw [kronecker_eq_linear]; exact LinearMap.congr_fun hψ z⟩

/-- Universal Coefficient Equivalence `RelCohomology S A k ≃ₗ Dual (RelHomology S A k)`. -/
def ssetRelCohomologyEquivDual (S : SSet.{0}) (A : S.Subcomplex) (k : ℕ) :
    Mod2CapProduct.RelCohomology S A k ≃ₗ[ZMod 2]
      Module.Dual (ZMod 2) (Mod2CapProduct.RelHomology S A k) :=
  LinearEquiv.ofBijective (Mod2CapProduct.relKronecker S A k)
    ⟨relKronecker_injective S A k, fun φ ↦ by
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (φ.comp (Mod2CapProduct.relHomologyMk S A k))
      let α : Mod2CapProduct.Mod2Cochain S k := fun σ ↦ ψ (Mod2CapProduct.simplexChain S σ)
      have hrel : α ∈ Mod2CapProduct.relCochains S A k := funext fun ⟨σ, hσ⟩ ↦ by
        have hι : Mod2CapProduct.chainMap A.ι k (Mod2CapProduct.simplexChain (A : SSet.{0}) ⟨σ, hσ⟩) =
            Mod2CapProduct.simplexChain S σ := Finsupp.mapDomain_single
        have hmem : Mod2CapProduct.simplexChain S σ ∈ Mod2CapProduct.relCycles S A k :=
          hι ▸ Mod2CapProduct.chainMap_ι_mem_relCycles S A k
            (Mod2CapProduct.simplexChain (A : SSet.{0}) ⟨σ, hσ⟩)
        have h1 := LinearMap.congr_fun hψ ⟨_, hmem⟩
        dsimp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
        have h0 : Mod2CapProduct.relHomologyMk S A k ⟨_, hmem⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right
            ⟨Mod2CapProduct.simplexChain _ ⟨σ, hσ⟩, Subtype.ext hι⟩)
        change ψ (Mod2CapProduct.simplexChain S σ) = 0; rw [h1, h0, map_zero]
      have hcoc : α ∈ Mod2CapProduct.cocycles S k := funext fun σ ↦ by
        rw [← Mod2CapProduct.kronecker_simplexChain S (k + 1) (Mod2CapProduct.coboundary S k α) σ,
          Mod2CapProduct.kronecker_coboundary, kronecker_eq_linear]
        have hbd := Mod2CapProduct.boundary_mem_relCycles S A k (Mod2CapProduct.simplexChain S σ)
        have h1 := LinearMap.congr_fun hψ ⟨Mod2CapProduct.boundary S k (Mod2CapProduct.simplexChain S σ), hbd⟩
        dsimp only [LinearMap.comp_apply, Submodule.coe_subtype] at h1
        have h0 : Mod2CapProduct.relHomologyMk S A k ⟨_, hbd⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_left ⟨Mod2CapProduct.simplexChain S σ, rfl⟩)
        change ψ _ = 0; rw [h1, h0, map_zero]
      refine ⟨Mod2CapProduct.relCohomologyMk S A k ⟨α, hrel, hcoc⟩, LinearMap.ext fun z ↦
        Quotient.inductionOn' z fun z ↦ ?_⟩
      change Mod2CapProduct.kronecker S k α z.1 = φ (Mod2CapProduct.relHomologyMk S A k z)
      rw [kronecker_eq_linear]; exact LinearMap.congr_fun hψ z⟩

private lemma pairLES_exact_abs (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (Mod2CapProduct.cohomologyMap A.ι n) = LinearMap.range (relToAbsTop S A n) := by
  ext x; refine Quotient.inductionOn' x fun α ↦ ?_; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hα; change Mod2CapProduct.cohomologyMk (A : SSet.{0}) n _ = 0 at hα
    rw [Mod2CapProduct.cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hα
    cases n with
    | zero =>
      have h0 : (⟨Mod2CapProduct.cochainMap A.ι 0 α.1, _⟩ : Mod2CapProduct.cocycles (A : SSet.{0}) 0) = 0 := hα
      exact ⟨Mod2CapProduct.relCohomologyMk S A 0 ⟨α.1, congrArg Subtype.val h0, α.2⟩, rfl⟩
    | succ k =>
      rcases hα with ⟨γ, hγ⟩
      have hγ' : Mod2CapProduct.coboundary (A : SSet.{0}) k γ = Mod2CapProduct.cochainMap A.ι (k + 1) α.1 :=
        congrArg Subtype.val hγ
      let β := α.1 + Mod2CapProduct.coboundary S k (Mod2CapProduct.extendZero S A k γ)
      have hβr : β ∈ Mod2CapProduct.relCochains S A (k + 1) := by
        change Mod2CapProduct.cochainMap A.ι (k + 1) β = 0
        rw [map_add, Mod2CapProduct.cochainMap_coboundary, Mod2CapProduct.cochainMap_extendZero, hγ']
        funext σ; exact Mod2CapProduct.zmod2_add_self _
      have hβc : β ∈ Mod2CapProduct.cocycles S (k + 1) := by
        change Mod2CapProduct.coboundary S (k + 1) β = 0
        rw [map_add, show Mod2CapProduct.coboundary S (k + 1) α.1 = 0 from α.2,
          Mod2CapProduct.coboundary_coboundary, add_zero]
      refine ⟨Mod2CapProduct.relCohomologyMk S A (k + 1) ⟨β, hβr, hβc⟩, ?_⟩
      change Mod2CapProduct.cohomologyMk S (k + 1) ⟨β, hβc⟩ = Mod2CapProduct.cohomologyMk S (k + 1) α
      rw [← sub_eq_zero, ← map_sub, Mod2CapProduct.cohomologyMk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      refine ⟨Mod2CapProduct.extendZero S A k γ, Subtype.ext (funext fun σ ↦ ?_)⟩
      change Mod2CapProduct.coboundary S k (Mod2CapProduct.extendZero S A k γ) σ =
        (α.1 σ + Mod2CapProduct.coboundary S k (Mod2CapProduct.extendZero S A k γ) σ) - α.1 σ
      rw [Mod2CapProduct.zmod2_sub_eq_add, add_comm (α.1 σ), add_assoc,
        Mod2CapProduct.zmod2_add_self, add_zero]
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun β hβ ↦ ?_) hy; rw [← hβ]
    change Mod2CapProduct.cohomologyMk (A : SSet.{0}) n _ = 0
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    convert Submodule.zero_mem (Mod2CapProduct.coboundaries (A : SSet.{0}) n)
    exact Subtype.ext β.2.1

private lemma pairLES_exact_sub (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (Mod2CapProduct.coboundaryConnect S A n) =
      LinearMap.range (Mod2CapProduct.cohomologyMap A.ι n) := by
  ext y; refine Quotient.inductionOn' y fun γ ↦ ?_; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hγ; rcases (Submodule.Quotient.mk_eq_zero _).mp hγ with ⟨β, hβ⟩
    have hβ' : Mod2CapProduct.coboundary S n β.1 =
        Mod2CapProduct.coboundary S n (Mod2CapProduct.extendZero S A n γ.1) := congrArg Subtype.val hβ
    let α := Mod2CapProduct.extendZero S A n γ.1 + β.1
    have hα : α ∈ Mod2CapProduct.cocycles S n := by
      change Mod2CapProduct.coboundary S n α = 0; rw [map_add, hβ']; funext σ; exact Mod2CapProduct.zmod2_add_self _
    refine ⟨Mod2CapProduct.cohomologyMk S n ⟨α, hα⟩, ?_⟩
    change Mod2CapProduct.cohomologyMk (A : SSet.{0}) n _ = Mod2CapProduct.cohomologyMk (A : SSet.{0}) n γ
    congr 1; apply Subtype.ext
    change Mod2CapProduct.cochainMap A.ι n (Mod2CapProduct.extendZero S A n γ.1 + β.1) = γ.1
    rw [map_add, Mod2CapProduct.cochainMap_extendZero, show Mod2CapProduct.cochainMap A.ι n β.1 = 0 from β.2, add_zero]
  · rintro ⟨x, hx⟩; refine Quotient.inductionOn' x (fun α hα ↦ ?_) hx; rw [← hα]
    have hdiff : Mod2CapProduct.extendZero S A n (Mod2CapProduct.cochainMap A.ι n α.1) + α.1 ∈
        Mod2CapProduct.relCochains S A n := by
      change Mod2CapProduct.cochainMap A.ι n _ = 0
      rw [map_add, Mod2CapProduct.cochainMap_extendZero]; funext σ; exact Mod2CapProduct.zmod2_add_self _
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext ?_⟩
    change Mod2CapProduct.coboundary S n
        (Mod2CapProduct.extendZero S A n (Mod2CapProduct.cochainMap A.ι n α.1) + α.1) =
      Mod2CapProduct.coboundary S n (Mod2CapProduct.extendZero S A n (Mod2CapProduct.cochainMap A.ι n α.1))
    rw [map_add, show Mod2CapProduct.coboundary S n α.1 = 0 from α.2, add_zero]

private lemma pairLES_exact_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (relToAbsTop S A (n + 1)) =
      LinearMap.range (Mod2CapProduct.coboundaryConnect S A n) := by
  ext z; refine Quotient.inductionOn' z fun α ↦ ?_; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hα; rcases (Submodule.Quotient.mk_eq_zero _).mp hα with ⟨β, hβ⟩
    have hβ' : Mod2CapProduct.coboundary S n β = α.1 := congrArg Subtype.val hβ
    let γ := Mod2CapProduct.cochainMap A.ι n β
    have hγ : γ ∈ Mod2CapProduct.cocycles (A : SSet.{0}) n := by
      change Mod2CapProduct.coboundary (A : SSet.{0}) n γ = 0
      rw [← Mod2CapProduct.cochainMap_coboundary, hβ']; exact α.2.1
    refine ⟨Mod2CapProduct.cohomologyMk (A : SSet.{0}) n ⟨γ, hγ⟩, ?_⟩
    change Mod2CapProduct.relCohomologyMk S A (n + 1) _ = Mod2CapProduct.relCohomologyMk S A (n + 1) α
    rw [← sub_eq_zero, ← map_sub, Mod2CapProduct.relCohomologyMk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hdiff : Mod2CapProduct.extendZero S A n γ + β ∈ Mod2CapProduct.relCochains S A n := by
      change Mod2CapProduct.cochainMap A.ι n _ = 0
      rw [map_add, Mod2CapProduct.cochainMap_extendZero]; funext σ; exact Mod2CapProduct.zmod2_add_self _
    refine ⟨⟨_, hdiff⟩, Subtype.ext (funext fun σ ↦ ?_)⟩
    change Mod2CapProduct.coboundary S n (Mod2CapProduct.extendZero S A n γ + β) σ =
      Mod2CapProduct.coboundary S n (Mod2CapProduct.extendZero S A n γ) σ - α.1 σ
    rw [map_add, Pi.add_apply, hβ', Mod2CapProduct.zmod2_sub_eq_add]
  · rintro ⟨y, hy⟩; refine Quotient.inductionOn' y (fun γ hγ ↦ ?_) hy; rw [← hγ]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨Mod2CapProduct.extendZero S A n γ.1, rfl⟩

/-- Five-lemma relative cohomology isomorphism for a simplicial pair map `(S₁, A₁) → (S₂, A₂)`
whose underlying maps `S₁ → S₂` and `A₁ → A₂` induce bijections on `Homology`. -/
lemma relCohMapSSet_bijective_of_homology_bijective {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂)
    {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m)
    (hS : ∀ k, Function.Bijective (Mod2CapProduct.homologyMap f k))
    (hA : ∀ k, Function.Bijective (Mod2CapProduct.homologyMap (subRestrictHom f hf) k)) (k : ℕ) :
    Function.Bijective (relCohMapSSet f hf k) := by
  have hCohBi : ∀ {T₁ T₂ : SSet.{0}} (g : T₁ ⟶ T₂) (m : ℕ),
      Function.Bijective (Mod2CapProduct.homologyMap g m) →
      Function.Bijective (Mod2CapProduct.cohomologyMap g m) := fun {T₁ T₂} g m hg ↦
    bijective_of_conj (ssetCohomologyEquivDual T₂ m).toEquiv (ssetCohomologyEquivDual T₁ m).toEquiv
      (fun α ↦ LinearMap.ext fun z ↦ Quotient.inductionOn' α fun α ↦ Quotient.inductionOn' z fun z ↦
        (Mod2CapProduct.kronecker_chainMap g m α.1 z.1).symm)
      (LinearEquiv.ofBijective (Mod2CapProduct.homologyMap g m) hg).dualMap.bijective
  have hδNat : ∀ m y, relCohMapSSet f hf (m + 1) (Mod2CapProduct.coboundaryConnect S₂ A₂ m y) =
      Mod2CapProduct.coboundaryConnect S₁ A₁ m (Mod2CapProduct.cohomologyMap (subRestrictHom f hf) m y) := by
    intro m y; refine Quotient.inductionOn' y fun γ ↦ ?_
    change Mod2CapProduct.relCohomologyMk S₁ A₁ (m + 1) _ = Mod2CapProduct.relCohomologyMk S₁ A₁ (m + 1) _
    rw [← sub_eq_zero, ← map_sub, Mod2CapProduct.relCohomologyMk, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hdiff : Mod2CapProduct.cochainMap f m (Mod2CapProduct.extendZero S₂ A₂ m γ.1) +
        Mod2CapProduct.extendZero S₁ A₁ m (Mod2CapProduct.cochainMap (subRestrictHom f hf) m γ.1) ∈
        Mod2CapProduct.relCochains S₁ A₁ m := funext fun ⟨σ, hσ⟩ ↦ by
      have h1 : Mod2CapProduct.extendZero S₂ A₂ m γ.1 (f.app (op ⦋m⦌) σ) =
          γ.1 ⟨f.app (op ⦋m⦌) σ, hf _ σ hσ⟩ := by
        unfold Mod2CapProduct.extendZero; exact dif_pos (hf _ σ hσ)
      have h2 : Mod2CapProduct.extendZero S₁ A₁ m (Mod2CapProduct.cochainMap (subRestrictHom f hf) m γ.1) σ =
          γ.1 ⟨f.app (op ⦋m⦌) σ, hf _ σ hσ⟩ := by
        unfold Mod2CapProduct.extendZero; exact dif_pos hσ
      change Mod2CapProduct.extendZero S₂ A₂ m γ.1 (f.app (op ⦋m⦌) σ) +
        Mod2CapProduct.extendZero S₁ A₁ m (Mod2CapProduct.cochainMap (subRestrictHom f hf) m γ.1) σ = 0
      rw [h1, h2]; exact Mod2CapProduct.zmod2_add_self _
    refine ⟨⟨_, hdiff⟩, Subtype.ext (funext fun σ ↦ ?_)⟩
    change Mod2CapProduct.coboundary S₁ m
        (Mod2CapProduct.cochainMap f m (Mod2CapProduct.extendZero S₂ A₂ m γ.1) +
         Mod2CapProduct.extendZero S₁ A₁ m (Mod2CapProduct.cochainMap (subRestrictHom f hf) m γ.1)) σ =
      Mod2CapProduct.cochainMap f (m + 1) (Mod2CapProduct.coboundary S₂ m (Mod2CapProduct.extendZero S₂ A₂ m γ.1)) σ -
        Mod2CapProduct.coboundary S₁ m (Mod2CapProduct.extendZero S₁ A₁ m (Mod2CapProduct.cochainMap (subRestrictHom f hf) m γ.1)) σ
    rw [map_add, Pi.add_apply, Mod2CapProduct.cochainMap_coboundary, Mod2CapProduct.zmod2_sub_eq_add]
  cases k with
  | zero =>
    have hInj : ∀ (S : SSet.{0}) (A : S.Subcomplex), LinearMap.ker (relToAbsTop S A 0) = ⊥ := fun S A ↦
      LinearMap.ker_eq_bot.mpr (by
        rw [injective_iff_map_eq_zero]; intro x hx; refine Quotient.inductionOn' x (fun α hα ↦ ?_) hx
        have h0 : (⟨α.1, α.2.2⟩ : Mod2CapProduct.cocycles S 0) = 0 := (Submodule.Quotient.mk_eq_zero _).mp hα
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (congrArg Subtype.val h0 : α.1 = 0)))
    exact fiveLemma (0 : PUnit.{1} →ₗ[ZMod 2] PUnit.{1}) (0 : PUnit.{1} →ₗ[ZMod 2] _) (relToAbsTop S₂ A₂ 0)
      (Mod2CapProduct.cohomologyMap A₂.ι 0) (0 : PUnit.{1} →ₗ[ZMod 2] PUnit.{1}) (0 : PUnit.{1} →ₗ[ZMod 2] _)
      (relToAbsTop S₁ A₁ 0) (Mod2CapProduct.cohomologyMap A₁.ι 0)
      0 0 (relCohMapSSet f hf 0) (Mod2CapProduct.cohomologyMap f 0)
      (Mod2CapProduct.cohomologyMap (subRestrictHom f hf) 0)
      (fun _ ↦ rfl) (fun _ ↦ (map_zero _).symm) (fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl)
      (fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl)
      (by ext u; exact ⟨fun _ ↦ ⟨(), rfl⟩, fun _ ↦ rfl⟩)
      (by rw [hInj S₂ A₂, LinearMap.range_zero]) (pairLES_exact_abs S₂ A₂ 0)
      (by ext u; exact ⟨fun _ ↦ ⟨(), rfl⟩, fun _ ↦ rfl⟩)
      (by rw [hInj S₁ A₁, LinearMap.range_zero]) (pairLES_exact_abs S₁ A₁ 0)
      ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨(), rfl⟩⟩ ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨(), rfl⟩⟩
      (hCohBi f 0 (hS 0)) (hCohBi (subRestrictHom f hf) 0 (hA 0))
  | succ m =>
    exact fiveLemma
      (Mod2CapProduct.cohomologyMap A₂.ι m) (Mod2CapProduct.coboundaryConnect S₂ A₂ m)
      (relToAbsTop S₂ A₂ (m + 1)) (Mod2CapProduct.cohomologyMap A₂.ι (m + 1))
      (Mod2CapProduct.cohomologyMap A₁.ι m) (Mod2CapProduct.coboundaryConnect S₁ A₁ m)
      (relToAbsTop S₁ A₁ (m + 1)) (Mod2CapProduct.cohomologyMap A₁.ι (m + 1))
      (Mod2CapProduct.cohomologyMap f m) (Mod2CapProduct.cohomologyMap (subRestrictHom f hf) m)
      (relCohMapSSet f hf (m + 1)) (Mod2CapProduct.cohomologyMap f (m + 1))
      (Mod2CapProduct.cohomologyMap (subRestrictHom f hf) (m + 1))
      (fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl) (hδNat m)
      (fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl) (fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl)
      (pairLES_exact_sub S₂ A₂ m) (pairLES_exact_rel S₂ A₂ m) (pairLES_exact_abs S₂ A₂ (m + 1))
      (pairLES_exact_sub S₁ A₁ m) (pairLES_exact_rel S₁ A₁ m) (pairLES_exact_abs S₁ A₁ (m + 1))
      (hCohBi f m (hS m)) (hCohBi (subRestrictHom f hf) m (hA m))
      (hCohBi f (m + 1) (hS (m + 1))) (hCohBi (subRestrictHom f hf) (m + 1) (hA (m + 1)))

/-- Dualizing injectivity of `relCohMapSSet` yields surjectivity on `RelHomology`. -/
lemma relHomMapSSet_surjective_of_coh_injective {S₁ S₂ : SSet.{0}} (f : S₁ ⟶ S₂)
    {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (hf : ∀ m (σ : S₁.obj m), σ ∈ A₁.obj m → f.app m σ ∈ A₂.obj m) (k : ℕ)
    (hinj : Function.Injective (relCohMapSSet f hf k)) :
    Function.Surjective (relHomMapSSet f hf k) := by
  intro y; by_contra hy
  let V := LinearMap.range (relHomMapSSet f hf k)
  let qy : Mod2CapProduct.RelHomology S₂ A₂ k ⧸ V := V.mkQ y
  have hqy : qy ≠ 0 := by
    intro h; exact hy ((Submodule.Quotient.mk_eq_zero V).mp h)
  let g := LinearMap.toSpanSingleton (ZMod 2) (Mod2CapProduct.RelHomology S₂ A₂ k ⧸ V) qy
  have hginj : Function.Injective g := (injective_iff_map_eq_zero g).mpr fun r hr ↦
    (smul_eq_zero.mp hr).resolve_right hqy
  obtain ⟨ψ₀, hψ₀⟩ := LinearMap.exists_extend (LinearEquiv.ofInjective g hginj).symm.toLinearMap
  have hψy : ψ₀ qy = 1 := by
    have h1 := LinearMap.congr_fun hψ₀ ⟨qy, ⟨1, one_smul _ _⟩⟩
    exact h1.trans ((LinearEquiv.ofInjective g hginj).symm_apply_eq.mpr
      (Subtype.ext (one_smul _ _).symm))
  let φ : Module.Dual (ZMod 2) (Mod2CapProduct.RelHomology S₂ A₂ k) := ψ₀.comp V.mkQ
  have hφ0 : ∀ x, φ (relHomMapSSet f hf k x) = 0 := fun x ↦ by
    change ψ₀ (V.mkQ (relHomMapSSet f hf k x)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr ⟨x, rfl⟩, map_zero]
  let α := (ssetRelCohomologyEquivDual S₂ A₂ k).symm φ
  have hα0 : relCohMapSSet f hf k α = 0 := by
    apply (ssetRelCohomologyEquivDual S₁ A₁ k).injective; rw [map_zero]; refine LinearMap.ext fun x ↦ ?_
    have hαφ : Mod2CapProduct.relKronecker S₂ A₂ k α = φ :=
      (ssetRelCohomologyEquivDual S₂ A₂ k).apply_symm_apply φ
    refine Quotient.inductionOn' α (fun β hβ ↦ Quotient.inductionOn' x fun z ↦ ?_) hαφ
    have hK : Mod2CapProduct.relKronecker S₁ A₁ k
        (relCohMapSSet f hf k (Mod2CapProduct.relCohomologyMk _ _ k β))
        (Mod2CapProduct.relHomologyMk _ _ k z) =
        Mod2CapProduct.relKronecker S₂ A₂ k (Mod2CapProduct.relCohomologyMk _ _ k β)
          (relHomMapSSet f hf k (Mod2CapProduct.relHomologyMk _ _ k z)) :=
      (Mod2CapProduct.kronecker_chainMap f k β.1 z.1).symm
    change Mod2CapProduct.relKronecker S₁ A₁ k
        (relCohMapSSet f hf k (Mod2CapProduct.relCohomologyMk S₂ A₂ k β))
        (Mod2CapProduct.relHomologyMk S₁ A₁ k z) = 0
    rw [hK, show Mod2CapProduct.relKronecker S₂ A₂ k (Mod2CapProduct.relCohomologyMk S₂ A₂ k β) = φ from hβ]
    exact hφ0 _
  have hφeq : φ = 0 := by
    have := congrArg (ssetRelCohomologyEquivDual S₂ A₂ k) (hinj (hα0.trans (map_zero _).symm))
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  have h10 : (1 : ZMod 2) = 0 := by rw [← hψy]; change φ y = 0; rw [hφeq]; rfl
  exact one_ne_zero h10

/-- Naturality of `Mod2CapProduct.homologyIsoMathlib`: if `SSet.homologyMap g` is an isomorphism,
then `Mod2CapProduct.homologyMap g` is bijective. -/
lemma ssetHomology_bijective_of_isIso {S₁ S₂ : SSet.{0}} (g : S₁ ⟶ S₂) (m : ℕ)
    (hIso : IsIso (SSet.homologyMap g (ModuleCat.of (ZMod 2) (ZMod 2)) m)) :
    Function.Bijective (Mod2CapProduct.homologyMap g m) := by
  let R := ModuleCat.of (ZMod 2) (ZMod 2)
  let Φ : Mod2CapProduct.mod2ChainComplex S₁ ⟶ Mod2CapProduct.mod2ChainComplex S₂ :=
    { f := fun n ↦ ModuleCat.ofHom (Mod2CapProduct.chainMap g n)
      comm' := fun i j hij ↦ by
        have hi : j + 1 = i := hij; subst hi
        dsimp only [Mod2CapProduct.mod2ChainComplex]; rw [ChainComplex.of_d, ChainComplex.of_d]
        exact ModuleCat.hom_ext (LinearMap.ext fun c ↦ (Mod2CapProduct.chainMap_boundary g j c).symm) }
  have hIsoNat : Φ ≫ (Mod2CapProduct.mod2ChainComplexIso S₂).hom =
      (Mod2CapProduct.mod2ChainComplexIso S₁).hom ≫ SSet.chainComplexMap g R := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦
      (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ZMod 2) (S₁ _⦋n⦌)).hom_ext fun σ ↦ ?_
    let ιF (S : SSet.{0}) (x : S _⦋n⦌) : R ⟶ (Mod2CapProduct.mod2ChainComplex S).X n :=
      ModuleCat.ofHom (Finsupp.lsingle x (R := ZMod 2) (M := R))
    have hfac : ∀ (S : SSet.{0}) (x : S _⦋n⦌),
        ιF S x ≫ ((Mod2CapProduct.mod2ChainComplexIso S).hom.f n) = S.ιChainComplex x := fun S x ↦
      IsColimit.comp_coconePointUniqueUpToIso_hom
        (ModuleCat.finsuppCoconeIsColimit (ZMod 2) (ZMod 2) (S _⦋n⦌))
        (S.isColimitChainComplexXCofan R n) ⟨x⟩
    change ιF S₁ σ.as ≫ (Φ.f n ≫ (Mod2CapProduct.mod2ChainComplexIso S₂).hom.f n) =
      ιF S₁ σ.as ≫ ((Mod2CapProduct.mod2ChainComplexIso S₁).hom.f n ≫ (SSet.chainComplexMap g R).f n)
    rw [← Category.assoc, ← Category.assoc, hfac S₁ σ.as, SSet.ι_chainComplexMap_f,
      ← hfac S₂ (g.app _ σ.as)]
    congr 1; exact ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
      change Finsupp.mapDomain _ (Finsupp.single σ.as r) = Finsupp.single _ r
      exact Finsupp.mapDomain_single)
  let H := HomologicalComplex.homologyFunctor (ModuleCat (ZMod 2)) (ComplexShape.down ℕ) m
  have hΦiso : IsIso (H.map Φ) := by
    have h1 : H.map Φ = H.map (Mod2CapProduct.mod2ChainComplexIso S₁).hom ≫
        H.map (SSet.chainComplexMap g R) ≫ H.map (Mod2CapProduct.mod2ChainComplexIso S₂).inv := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, ← hIsoNat, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    rw [h1]
    have : IsIso (H.map (Mod2CapProduct.mod2ChainComplexIso S₁).hom) :=
      (H.mapIso (Mod2CapProduct.mod2ChainComplexIso S₁)).isIso_hom
    have : IsIso (H.map (Mod2CapProduct.mod2ChainComplexIso S₂).inv) :=
      (H.mapIso (Mod2CapProduct.mod2ChainComplexIso S₂)).isIso_inv
    have : IsIso (H.map (SSet.chainComplexMap g R)) := hIso
    exact IsIso.comp_isIso
  have hprev : (ComplexShape.down ℕ).prev m = m + 1 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)
  have hnext : (ComplexShape.down ℕ).next m = m - 1 := by
    cases m with
    | zero => exact (ComplexShape.down ℕ).next_eq_self 0 (by simp)
    | succ k => exact (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (k + 1) k from rfl)
  have hd_eq : ∀ (S : SSet.{0}) (n : ℕ) (w : Mod2CapProduct.Mod2Chain S (n + 1)),
      ((Mod2CapProduct.mod2ChainComplex S).d (n + 1) n).hom w = Mod2CapProduct.boundary S n w := fun S n w ↦ by
    have hd : (Mod2CapProduct.mod2ChainComplex S).d (n + 1) n = ModuleCat.ofHom (Mod2CapProduct.boundary S n) := by
      dsimp [Mod2CapProduct.mod2ChainComplex]; exact ChainComplex.of_d _ _ n
    exact congrArg (fun f : (Mod2CapProduct.mod2ChainComplex S).X (n + 1) ⟶
        (Mod2CapProduct.mod2ChainComplex S).X n ↦ f.hom w) hd
  let eSC (S : SSet.{0}) : ModuleCat.of (ZMod 2) (Mod2CapProduct.Homology S m) ≅
      ((Mod2CapProduct.mod2ChainComplex S).sc' (m + 1) m (m - 1)).moduleCatLeftHomologyData.H := by
    let SC := (Mod2CapProduct.mod2ChainComplex S).sc' (m + 1) m (m - 1)
    have hker : LinearMap.ker SC.g.hom = Mod2CapProduct.cycles S m := by
      ext z; cases m with
      | zero =>
        have hg : SC.g = 0 := (Mod2CapProduct.mod2ChainComplex S).shape 0 0 (by simp [ComplexShape.down])
        simp only [LinearMap.mem_ker, hg, ModuleCat.hom_zero, LinearMap.zero_apply, Mod2CapProduct.cycles]
        exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
      | succ k => exact Iff.of_eq (congrArg (· = 0) (hd_eq S k z))
    let eK : Mod2CapProduct.cycles S m ≃ₗ[ZMod 2] LinearMap.ker SC.g.hom := LinearEquiv.ofEq _ _ hker.symm
    have hmap : Submodule.map eK.toLinearMap (Mod2CapProduct.boundaries S m) =
        LinearMap.range SC.moduleCatToCycles := by
      ext ⟨z, hz⟩
      simp only [Submodule.mem_map, Mod2CapProduct.boundaries, LinearMap.mem_range,
        ShortComplex.moduleCatToCycles, LinearMap.codRestrict_apply, Subtype.ext_iff, eK]
      constructor
      · rintro ⟨⟨_, _⟩, ⟨w, hw1⟩, hw2⟩
        exact ⟨w, by change ((Mod2CapProduct.mod2ChainComplex S).d (m + 1) m).hom w = z; rw [hd_eq]; exact hw1.trans hw2⟩
      · rintro ⟨w, hw⟩
        have hw' : Mod2CapProduct.boundary S m w = z := by rw [← hd_eq S m w]; exact hw
        exact ⟨⟨Mod2CapProduct.boundary S m w, by
          cases m with | zero => trivial | succ k => exact Mod2CapProduct.boundary_boundary S k w⟩, ⟨w, rfl⟩, hw'⟩
    exact (Submodule.Quotient.equiv _ _ eK hmap).toModuleIso
  let eH (S : SSet.{0}) : ModuleCat.of (ZMod 2) (Mod2CapProduct.Homology S m) ≅
      (Mod2CapProduct.mod2ChainComplex S).homology m :=
    eSC S ≪≫ ((Mod2CapProduct.mod2ChainComplex S).sc' (m + 1) m (m - 1)).moduleCatHomologyIso.symm ≪≫
      ((Mod2CapProduct.mod2ChainComplex S).homologyIsoSc' (m + 1) m (m - 1) hprev hnext).symm
  have hScNat : ((Mod2CapProduct.mod2ChainComplex S₁).homologyIsoSc' (m + 1) m (m - 1) hprev hnext).inv ≫
        HomologicalComplex.homologyMap Φ m =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ (m + 1) m (m - 1)).map Φ) ≫
      ((Mod2CapProduct.mod2ChainComplex S₂).homologyIsoSc' (m + 1) m (m - 1) hprev hnext).inv := by
    change ShortComplex.homologyMap ((Mod2CapProduct.mod2ChainComplex S₁).isoSc' (m + 1) m (m - 1) hprev hnext).inv ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ m).map Φ) =
      ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _ (m + 1) m (m - 1)).map Φ) ≫
        ShortComplex.homologyMap ((Mod2CapProduct.mod2ChainComplex S₂).isoSc' (m + 1) m (m - 1) hprev hnext).inv
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]; rfl
  have hInv : (eH S₁).hom ≫ HomologicalComplex.homologyMap Φ m =
      ModuleCat.ofHom (Mod2CapProduct.homologyMap g m) ≫ (eH S₂).hom := by
    simp only [eH, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hScNat]
    let φSC := (HomologicalComplex.shortComplexFunctor' _ _ (m + 1) m (m - 1)).map Φ
    have hModNat : (eSC S₁).hom ≫
        ((Mod2CapProduct.mod2ChainComplex S₁).sc' (m + 1) m (m - 1)).moduleCatHomologyIso.inv ≫
        ShortComplex.homologyMap φSC =
        ModuleCat.ofHom (Mod2CapProduct.homologyMap g m) ≫ (eSC S₂).hom ≫
        ((Mod2CapProduct.mod2ChainComplex S₂).sc' (m + 1) m (m - 1)).moduleCatHomologyIso.inv := by
      let SC₁ := (Mod2CapProduct.mod2ChainComplex S₁).sc' (m + 1) m (m - 1)
      let SC₂ := (Mod2CapProduct.mod2ChainComplex S₂).sc' (m + 1) m (m - 1)
      let toK (S : SSet.{0}) : ModuleCat.of (ZMod 2) (Mod2CapProduct.cycles S m) ⟶
          ((Mod2CapProduct.mod2ChainComplex S).sc' (m + 1) m (m - 1)).moduleCatLeftHomologyData.K :=
        ModuleCat.ofHom
          { toFun := fun z ↦ ⟨z.1, by
              cases m with
              | zero =>
                change ((Mod2CapProduct.mod2ChainComplex S).d 0 0).hom z.1 = 0
                rw [(Mod2CapProduct.mod2ChainComplex S).shape 0 0 (by simp [ComplexShape.down])]; rfl
              | succ k =>
                change ((Mod2CapProduct.mod2ChainComplex S).d (k + 1) k).hom z.1 = 0
                rw [hd_eq S k z.1]; exact z.2⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hπ : ModuleCat.ofHom (Mod2CapProduct.homologyMk S₁ m) ≫ (eSC S₁).hom =
          toK S₁ ≫ SC₁.moduleCatLeftHomologyData.π := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      have hπ₂ : ModuleCat.ofHom (Mod2CapProduct.homologyMk S₂ m) ≫ (eSC S₂).hom =
          toK S₂ ≫ SC₂.moduleCatLeftHomologyData.π := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      let fCyc : ModuleCat.of (ZMod 2) (Mod2CapProduct.cycles S₁ m) ⟶
          ModuleCat.of (ZMod 2) (Mod2CapProduct.cycles S₂ m) :=
        ModuleCat.ofHom ((Mod2CapProduct.chainMap g m).restrict fun c hc ↦ by
          cases m with
          | zero => trivial
          | succ k =>
            change Mod2CapProduct.boundary S₂ k (Mod2CapProduct.chainMap g (k + 1) c) = 0
            rw [← Mod2CapProduct.chainMap_boundary, hc, map_zero])
      have hmk : ModuleCat.ofHom (Mod2CapProduct.homologyMk S₁ m) ≫
          ModuleCat.ofHom (Mod2CapProduct.homologyMap g m) =
          fCyc ≫ ModuleCat.ofHom (Mod2CapProduct.homologyMk S₂ m) :=
        ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      have hCycSq : toK S₁ ≫ SC₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φSC =
          fCyc ≫ toK S₂ ≫ SC₂.moduleCatCyclesIso.inv := by
        rw [← cancel_mono SC₂.iCycles, Category.assoc, Category.assoc, ShortComplex.cyclesMap_i,
          Category.assoc, Category.assoc, SC₁.moduleCatCyclesIso_inv_iCycles_assoc,
          SC₂.moduleCatCyclesIso_inv_iCycles]
        exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      have hepi : Epi (ModuleCat.ofHom (Mod2CapProduct.homologyMk S₁ m)) :=
        (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
      rw [← cancel_epi (ModuleCat.ofHom (Mod2CapProduct.homologyMk S₁ m))]
      calc ModuleCat.ofHom (Mod2CapProduct.homologyMk S₁ m) ≫ (eSC S₁).hom ≫
            SC₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φSC
          = (ModuleCat.ofHom (Mod2CapProduct.homologyMk S₁ m) ≫ (eSC S₁).hom) ≫
              SC₁.moduleCatHomologyIso.inv ≫ ShortComplex.homologyMap φSC := by rw [Category.assoc]
        _ = toK S₁ ≫ (SC₁.moduleCatLeftHomologyData.π ≫ SC₁.moduleCatHomologyIso.inv) ≫
              ShortComplex.homologyMap φSC := by rw [hπ, Category.assoc, Category.assoc]
        _ = toK S₁ ≫ SC₁.moduleCatCyclesIso.inv ≫ SC₁.homologyπ ≫ ShortComplex.homologyMap φSC := by
              rw [← SC₁.moduleCatCyclesIso_inv_π, Category.assoc]
        _ = (toK S₁ ≫ SC₁.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φSC) ≫ SC₂.homologyπ := by
              rw [ShortComplex.homologyπ_naturality, Category.assoc, Category.assoc]
        _ = fCyc ≫ toK S₂ ≫ (SC₂.moduleCatCyclesIso.inv ≫ SC₂.homologyπ) := by
              rw [hCycSq, Category.assoc, Category.assoc]
        _ = fCyc ≫ (toK S₂ ≫ SC₂.moduleCatLeftHomologyData.π) ≫ SC₂.moduleCatHomologyIso.inv := by
              rw [SC₂.moduleCatCyclesIso_inv_π, Category.assoc]
        _ = (fCyc ≫ ModuleCat.ofHom (Mod2CapProduct.homologyMk S₂ m)) ≫ (eSC S₂).hom ≫
              SC₂.moduleCatHomologyIso.inv := by rw [← hπ₂, Category.assoc, Category.assoc]
        _ = ModuleCat.ofHom (Mod2CapProduct.homologyMk S₁ m) ≫
              ModuleCat.ofHom (Mod2CapProduct.homologyMap g m) ≫ (eSC S₂).hom ≫
              SC₂.moduleCatHomologyIso.inv := by rw [← hmk, Category.assoc]
    exact (reassoc_of% hModNat) _
  have : IsIso (HomologicalComplex.homologyMap Φ m) := hΦiso
  exact bijective_of_conj (eH S₁).toLinearEquiv.toEquiv (eH S₂).toLinearEquiv.toEquiv
    (fun z ↦ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hInv) z).symm)
    (asIso (HomologicalComplex.homologyMap Φ m)).toLinearEquiv.bijective

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
